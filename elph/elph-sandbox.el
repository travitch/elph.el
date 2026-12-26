;;; elph-sandbox.el --- Run the Lean server in a sandbox  -*- lexical-binding: t; -*-

;; Copyright © 2026 Tristan Ravitch

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; `elph-sandbox-mode' makes Eglot run the Lean language server of
;; `elph-mode' buffers confined by the sandbox profile `elph-lean-server',
;; with quicksand.el; see quicksand.el about profiles.  It is the
;; approach of eglot-trx's `eglot-trx-sandbox-mode', for the server of
;; ELPH: whatever command `elph-eglot-contact' names, since all that
;; ELPH starts is a Lean server.  Servers on remote machines, and those
;; Eglot connects to over the network, run as usual.
;;
;; The Lean server runs code of the project: Lake's configuration, which
;; may be a Lean program, and the metaprograms (macros, elaborators,
;; tactics) of the files it elaborates and of their dependencies.  So, by
;; default,
;;
;; - it can only read the project, but for its .lake directory, where
;;   Lake writes what it builds (the imports that are rebuilt when a
;;   file is restarted, those of the dependencies in .lake/packages
;;   included).  It is Emacs that makes the changes that the server
;;   proposes.
;; - it has no access to the network.  It sees the dependencies and
;;   toolchains that were downloaded, but cannot download any: run
;;   "lake update", "lake exe cache get" or the like yourself.
;; - of the home directory, it only sees the toolchains of elan.  What
;;   it writes there, such as caches, goes to a directory of its own for
;;   each project.
;;
;; The project is what project.el says, as for Eglot: the directories
;; that `project-root' and `project-external-roots' return.
;;
;; Eglot runs the command that `eglot--cmd' returns, also when it
;; reconnects, so advising it is enough; the advice of `eglot--connect'
;; tells it which servers are ELPH's.

;;; Code:

(require 'cl-lib)
(require 'eglot)
(require 'project)
(require 'quicksand)

(defgroup elph-sandbox nil
  "Running the Lean language server in a sandbox.
See also the group `quicksand', which confines it."
  :group 'elph
  :link '(emacs-library-link :tag "Source Lisp File" "elph-sandbox.el")
  :prefix "elph-sandbox-")

(defcustom elph-sandbox-profile 'elph-lean-server
  "The sandbox profile of the Lean server with `elph-sandbox-mode'.
To change what the server may do, see `quicksand-profiles'."
  :type 'symbol
  :group 'elph-sandbox
  :risky t)

;; Defined below.
(defvar elph-sandbox-mode)

;;;; Profile

(defun elph-sandbox--packages (project)
  "Return the directory of the dependencies of PROJECT, a list, if any.
That is .lake/packages, where Lake clones them."
  (when-let* ((project)
              (directory (quicksand-project-path ".lake/packages" project))
              ((file-directory-p directory)))
    (list directory)))

(defun elph-sandbox--package-lake-directories (project)
  "Return the .lake directories of the dependencies of PROJECT.
Lake writes what it builds of a dependency there.  Create those that
are missing: Lake cannot, as the dependency's directory can only be
read."
  (cl-loop
   for packages in (elph-sandbox--packages project)
   append
   (cl-loop
    for package in (directory-files packages t "\\`[^.]")
    for lake = (and (file-directory-p package)
                    (quicksand-project-path
                     (expand-file-name ".lake" package) project))
    when lake
    do (unless (file-exists-p lake)
         (make-directory lake))
    and collect lake)))

(quicksand-define-profile 'elph-lean-server
  :base 'general
  ;; Lake runs Lean, which runs a worker for each file; Lake may also
  ;; run git and the toolchain's compiler.
  :capabilities '(subprocesses)
  ;; It proposes changes, but Emacs makes them.
  :project 'read
  :home "elph-lean-server"
  :read '(system program
                 ;; elan's toolchains, and its proxies of lake and lean.
                 (env "ELAN_HOME" "~/.elan")
                 ;; Not to change the code of dependencies, which runs
                 ;; outside of the sandbox, too.  This is not enforced on
                 ;; macOS, where the next line allows writing there.
                 (call elph-sandbox--packages))
  ;; What Lake builds, and its caches; and what it builds of each
  ;; dependency.
  :write '((project ".lake")
           (call elph-sandbox--package-lake-directories))
  :tmp t
  :environment '("HOME" "PATH" "LANG" "LC_ALL" "LC_CTYPE" "USER" "LOGNAME"
                 "TZ"
                 ;; :home changes HOME, where elan is by default.
                 (default "ELAN_HOME" "~/.elan")
                 "ELAN_TOOLCHAIN" "LEAN_PATH" "LEAN_SRC_PATH" "LEAN_SYSROOT"
                 "LAKE" "LAKE_HOME" "LEAN_NUM_THREADS"
                 ;; Downloads would fail anyway; say so to Lake.
                 (offline "LAKE_NO_CACHE=1"))
  ;; The latter is not enforced on macOS.
  :accept '(hidden-files jit))

;;;; Eglot

(defvar elph-sandbox--project nil
  "The project that Eglot is starting a Lean server for, or nil.
It is `none' if that has no project.")

(defun elph-sandbox--external-roots (project)
  "Return the external roots of PROJECT that are on this machine."
  (and project (not (eq project 'none))
       (cl-remove-if #'file-remote-p (project-external-roots project))))

(defun elph-sandbox-command-p (command)
  "Return non-nil if COMMAND, a list of strings, runs in a sandbox.
That is, if it is one that `elph-sandbox-mode' made.  The value is
\(PROFILE . COMMAND), with the command as it would be without the
sandbox."
  (and (consp command) (stringp (car command))
       (get-text-property 0 'elph-sandbox (car command))))

(defun elph-sandbox--check-manifest (directory)
  "Warn if the Lake package in DIRECTORY has no lake-manifest.json.
Lake creates it when it is missing, which it cannot in the sandbox:
it then runs Lean without the package's configuration, and the
modules of the package cannot be imported."
  (when (and (or (file-exists-p (expand-file-name "lakefile.lean" directory))
                 (file-exists-p (expand-file-name "lakefile.toml" directory)))
             (not (file-exists-p
                   (expand-file-name "lake-manifest.json" directory))))
    (display-warning
     'elph-sandbox
     (format-message
      "%s has no lake-manifest.json, which Lake cannot create in the sandbox.  Run `lake update' there, outside of it, then `eglot-reconnect'."
      (abbreviate-file-name (directory-file-name directory))))))

(defun elph-sandbox--eglot-cmd (command)
  "Return the command for Eglot to run the language server COMMAND.
It is in the sandbox if the server is for `elph-mode' buffers on this
machine.  This is advice for the value of `eglot--cmd'."
  (if (or (null elph-sandbox--project)
          (file-remote-p default-directory)
          (eq 'none (quicksand-current-backend)))
      command
    (elph-sandbox--check-manifest default-directory)
    ;; A server that is told about Emacs's process ends when that
    ;; ends; in the sandbox, it seems to have.  See the next function.
    (setq eglot-withhold-process-id t)
    (let ((sandboxed (quicksand-command
                      elph-sandbox-profile command
                      ;; Eglot runs servers in the project's root.
                      :project default-directory
                      :external (elph-sandbox--external-roots
                                 elph-sandbox--project))))
      (cons (propertize (car sandboxed)
                        'elph-sandbox (cons elph-sandbox-profile command))
            (cdr sandboxed)))))

(defun elph-sandbox--elph-modes-p (modes)
  "Return non-nil if MODES, major modes, are those of ELPH."
  (cl-some (lambda (mode) (provided-mode-derived-p mode 'elph-mode)) modes))

(defun elph-sandbox--eglot-connect (connect modes project &rest args)
  "Call CONNECT with MODES, PROJECT and ARGS, noting PROJECT for ELPH.
Also confine changes of `eglot-withhold-process-id'.  This is advice
for `eglot--connect'."
  (let ((eglot-withhold-process-id eglot-withhold-process-id)
        (elph-sandbox--project (and (elph-sandbox--elph-modes-p modes)
                                    (or project 'none))))
    (apply connect modes project args)))

;;;###autoload
(define-minor-mode elph-sandbox-mode
  "Global minor mode to run the Lean language server in a sandbox.
The server of `elph-mode' buffers is then confined by the profile
`elph-sandbox-profile', and \\[quicksand-describe-profile] shows what
it allows.  It can read the project, write only its .lake directory,
and has no access to the network or to the home directory, but for
elan's toolchains.

This is for servers that Eglot starts from now on: use
\\[eglot-reconnect] to restart one.  If the sandbox does not work,
they do not start."
  :global t
  :group 'elph-sandbox
  (if elph-sandbox-mode
      (progn
        (advice-add 'eglot--cmd :filter-return #'elph-sandbox--eglot-cmd)
        (advice-add 'eglot--connect :around #'elph-sandbox--eglot-connect))
    (advice-remove 'eglot--cmd #'elph-sandbox--eglot-cmd)
    (advice-remove 'eglot--connect #'elph-sandbox--eglot-connect)))

(provide 'elph-sandbox)

;;; elph-sandbox.el ends here
