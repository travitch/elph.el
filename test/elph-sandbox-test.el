;;; elph-sandbox-test.el --- Tests of running the Lean server in a sandbox  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; How the server of ELPH buffers, and only that, gets its sandbox; the
;; profile; and the paths of Lake's builds.  No sandbox is run.

;;; Code:

(require 'elph-test-helper
         (expand-file-name "elph-test-helper"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))
(require 'cl-lib)
(require 'elph-sandbox)

(cl-defmethod project-root ((_ (head elph-sandbox-test))) "/p/")
(cl-defmethod project-external-roots ((_ (head elph-sandbox-test)))
  '("/lib/" "/ssh:host:/lib/"))

(defmacro elph-sandbox-test--with-mode (&rest body)
  "Run BODY with `elph-sandbox-mode' on, and restore it afterwards."
  (declare (indent 0))
  `(let ((was-on elph-sandbox-mode))
     (unwind-protect
         (progn (elph-sandbox-mode 1) ,@body)
       (elph-sandbox-mode (if was-on 1 -1)))))

(ert-deftest elph-sandbox-test-command ()
  "The server of ELPH buffers runs in the sandbox, and only that."
  (let ((quicksand-backend 'bwrap)
        (default-directory "/p/")
        (eglot-withhold-process-id nil)
        arguments)
    (cl-letf (((symbol-function 'quicksand-command)
               (lambda (name command &rest args)
                 (setq arguments (cons name args))
                 `("env" "bwrap" ,@command)))
              ((symbol-function 'elph-sandbox--check-manifest) #'ignore))
      (cl-flet ((connect (modes command)
                  ;; What Eglot does: compute the command in the
                  ;; project's root, within `eglot--connect'.
                  (let (result withheld)
                    (elph-sandbox--eglot-connect
                     (lambda (_modes project &rest _)
                       (let ((default-directory (project-root project)))
                         (setq result (eglot--cmd command)
                               withheld eglot-withhold-process-id)))
                     modes '(elph-sandbox-test) 'class command '("lean"))
                    (list result withheld))))
        (elph-sandbox-test--with-mode
          (pcase-let ((`(,command ,withheld)
                       (connect '(elph-mode) '("lake" "serve"))))
            (should (equal command '("env" "bwrap" "lake" "serve")))
            (should (equal (elph-sandbox-command-p command)
                           '(elph-lean-server "lake" "serve")))
            (should withheld)
            (should (equal arguments '(elph-lean-server :project "/p/"
                                                        :external ("/lib/")))))
          ;; Confined to the connection.
          (should-not eglot-withhold-process-id)
          ;; Any command, for ELPH's modes.
          (should (equal (car (connect '(elph-mode) '("lean" "--server")))
                         '("env" "bwrap" "lean" "--server")))
          ;; Servers of other modes.
          (setq arguments nil)
          (pcase-let ((`(,command ,withheld)
                       (connect '(python-mode) '("pylsp"))))
            (should (equal command '("pylsp")))
            (should-not (elph-sandbox-command-p command))
            (should-not withheld)
            (should-not arguments))
          ;; Without a sandbox.
          (let ((quicksand-backend 'none))
            (should (equal (car (connect '(elph-mode) '("lake" "serve")))
                           '("lake" "serve"))))
          ;; Outside of `eglot--connect'.
          (should (equal (eglot--cmd '("lake" "serve")) '("lake" "serve"))))
        ;; Without the mode.
        (should (equal (car (connect '(elph-mode) '("lake" "serve")))
                       '("lake" "serve")))))))

(ert-deftest elph-sandbox-test-remote ()
  "Servers on other machines run as usual."
  (let ((quicksand-backend 'bwrap)
        (elph-sandbox--project '(elph-sandbox-test))
        (default-directory "/ssh:host:/p/"))
    (cl-letf (((symbol-function 'quicksand-command)
               (lambda (&rest _) (ert-fail "Sandboxed"))))
      (should (equal (elph-sandbox--eglot-cmd '("lake" "serve"))
                     '("lake" "serve"))))))

(ert-deftest elph-sandbox-test-no-project ()
  "A server without a project runs in the sandbox, too."
  (let ((quicksand-backend 'bwrap)
        (default-directory "/p/")
        arguments)
    (cl-letf (((symbol-function 'quicksand-command)
               (lambda (_ command &rest args) (setq arguments args) command))
              ((symbol-function 'elph-sandbox--check-manifest) #'ignore))
      (elph-sandbox--eglot-connect
       (lambda (&rest _) (elph-sandbox--eglot-cmd '("lake" "serve")))
       '(elph-mode) nil 'class '("lake" "serve") '("lean"))
      (should (equal arguments '(:project "/p/" :external nil))))))

(ert-deftest elph-sandbox-test-profile ()
  "The profile is valid and has no undue access."
  (let* ((quicksand-profiles nil)
         (profile (quicksand-profile 'elph-lean-server)))
    (should (eq (plist-get profile :project) 'read))
    (should-not (plist-get profile :network))
    (should (plist-get profile :home))
    (should-not (memq 'nested-sandbox (plist-get profile :capabilities)))
    (let ((process-environment (cons "HOME=/h" process-environment)))
      (setenv "ELAN_HOME")
      (should (equal (quicksand--expand-paths
                      (quicksand--resolve-paths
                       (cl-remove-if #'symbolp (plist-get profile :read))
                       nil nil)
                      'bwrap)
                     '("/h/.elan"))))))

(ert-deftest elph-sandbox-test-lake-directories ()
  "Lake can write its builds, but not the sources of dependencies."
  (let* ((project (file-name-as-directory (make-temp-file "elph-sandbox" t)))
         (outside (make-temp-file "elph-sandbox-outside" t))
         (packages (expand-file-name ".lake/packages/" project)))
    (unwind-protect
        (progn
          (should-not (elph-sandbox--packages project))
          (should-not (elph-sandbox--package-lake-directories project))
          (make-directory (expand-file-name "a/.lake" packages) t)
          (make-directory (expand-file-name "b" packages))
          (make-symbolic-link outside (expand-file-name "c" packages))
          (write-region "" nil (expand-file-name "file" packages))
          (should (equal (elph-sandbox--packages project)
                         (list (directory-file-name packages))))
          (should (equal (sort (elph-sandbox--package-lake-directories project)
                               #'string<)
                         (list (expand-file-name "a/.lake" packages)
                               (expand-file-name "b/.lake" packages))))
          ;; Created where it was missing, but not out of the project.
          (should (file-directory-p (expand-file-name "b/.lake" packages)))
          (should-not (file-exists-p (expand-file-name ".lake" outside))))
      (delete-directory project t)
      (delete-directory outside t))))

(ert-deftest elph-sandbox-test-manifest ()
  "A Lake package without its manifest has a warning."
  (let ((directory (make-temp-file "elph-sandbox" t))
        warnings)
    (cl-letf (((symbol-function 'display-warning)
               (lambda (_ message &rest _) (push message warnings))))
      (unwind-protect
          (progn
            (elph-sandbox--check-manifest directory)
            (should-not warnings)
            (write-region "" nil (expand-file-name "lakefile.toml" directory))
            (elph-sandbox--check-manifest directory)
            (should (string-match-p "lake update" (car warnings)))
            (setq warnings nil)
            (write-region "{}" nil
                          (expand-file-name "lake-manifest.json" directory))
            (elph-sandbox--check-manifest directory)
            (should-not warnings))
        (delete-directory directory t)))))

;;; elph-sandbox-test.el ends here
