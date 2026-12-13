;;; elph-test-helper.el --- Shared fixtures for ELPH's tests  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; Builders for the JSON that Lean's RPC methods return (as parsed by
;; Eglot: plists and vectors), a sample of interactive goals, a fake
;; RPC transport, which logs the restarts of files too, and an
;; `elph-eglot-server' without a server.  It also keeps the clearing of
;; the echo area from printing blank lines in batch runs.

;;; Code:

(defconst elph-test-directory
  (file-name-directory (or load-file-name buffer-file-name))
  "Directory of ELPH's tests.")

(add-to-list 'load-path elph-test-directory)
(add-to-list 'load-path (expand-file-name "../elph" elph-test-directory))

;; Eask runs the tests with its own `user-emacs-directory', where
;; `treesit' would not find the grammars that the user installed.  The
;; environment variable ELPH_TEST_GRAMMAR_DIR names a directory to look
;; in first, such as one with a build of the grammar under development.
(with-eval-after-load 'treesit
  (dolist (dir (list (getenv "ELPH_TEST_GRAMMAR_DIR")
                     "~/.emacs.d/tree-sitter"
                     (expand-file-name "emacs/tree-sitter"
                                       (or (getenv "XDG_CONFIG_HOME")
                                           "~/.config"))))
    (when (and dir (file-directory-p dir))
      (add-to-list 'treesit-extra-load-path (expand-file-name dir) t))))

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'elph-rpc)

;; Quiet test output.  Code clears the echo area with `(message nil)'
;; or with a message that formats to the empty string: Quail does when
;; it activates an input method, `tooltip-mode' before each command in
;; the minibuffer tests, ELPH's Loogle commands when they are done.  In
;; batch, where there is no echo area, each such call prints a blank
;; line, hundreds of them over the test suite.  This advice only exists
;; to suppress those blank lines in the test output; other messages,
;; ERT's included, are printed as usual.
(defun elph-test--drop-empty-message (message format &rest args)
  "Call MESSAGE with FORMAT and ARGS, unless it would only print a blank line.
Advice around `message' in batch runs of the test suite, to suppress
the blank lines that clearing the echo area prints there."
  (if (and noninteractive
           (or (null format) (equal (apply #'format-message format args) "")))
      (current-message)
    (apply message format args)))

(advice-add 'message :around #'elph-test--drop-empty-message)

;; Quiet test output, too.  Tests that drive the minibuffer with
;; keyboard macros end them with C-g.  The command loop of the macro
;; reports the quit by ringing the bell and printing "Quit", which batch
;; writes to stdout without a newline, so that the run ends with a line
;; of "QuitQuit...".  The tests bind `command-error-function' to the
;; function below while they run their macros, only to suppress that
;; output; they still see the quit itself.
(defun elph-test-command-error-except-quit (data context caller)
  "Report the error DATA as usual, unless it is a quit.
With CONTEXT and CALLER, it is a `command-error-function' for tests
whose keyboard macros quit on purpose, to keep \"Quit\" out of the test
output.  C-g in the minibuffer signals `minibuffer-quit', a kind of
`quit'."
  (unless (memq 'quit (get (car data) 'error-conditions))
    (command-error-default-function data context caller)))

(defmacro elph-test-with-eglot-server (server &rest body)
  "Run BODY with SERVER bound to an `elph-eglot-server' on a dummy process.
The process is deleted afterwards, without the note that jsonrpc's
sentinel would print about it."
  (declare (indent 1) (debug t))
  (let ((process (make-symbol "process")))
    `(let* ((,process (make-pipe-process :name "elph-test-server" :noquery t))
            (,server (make-instance 'elph-eglot-server :process ,process
                                    :name "elph-test-server")))
       (unwind-protect (progn ,@body)
         (set-process-sentinel ,process #'ignore)
         (delete-process ,process)))))

(defun elph-test-ref (n)
  "Return an RPC reference to object N, in wire format v1."
  (list :__rpcref (number-to-string n)))

(defun elph-test-tag (n pos code &optional diff)
  "Return CODE tagged with object N at subexpression POS and status DIFF."
  (list :tag (vector (append (list :info (elph-test-ref n) :subexprPos pos)
                             (and diff (list :diffStatus diff)))
                     code)))

(defun elph-test-text (string)
  "Return STRING as tagged text."
  (list :text string))

(defun elph-test-append (&rest codes)
  "Return the concatenation of CODES as tagged text."
  (list :append (vconcat codes)))

(defconst elph-test-goals
  (vector
   (list :userName "succ" :goalPrefix "⊢ " :mvarId "m1" :ctx (elph-test-ref 100)
         :isInserted t
         :hyps (vector
                (list :names ["α"] :fvarIds ["f0"] :isType t
                      :type (elph-test-tag 1 "/" (elph-test-text "Type")))
                (list :names ["inst"] :fvarIds ["f1"] :isInstance t
                      :type (elph-test-tag
                             2 "/" (elph-test-append
                                    (elph-test-text "Monad ")
                                    (elph-test-tag 3 "/1" (elph-test-text "m")))))
                (list :names ["x" "y"] :fvarIds ["f2" "f3"]
                      :type (elph-test-tag 4 "/" (elph-test-text "Nat")))
                (list :names ["v"] :fvarIds ["f4"]
                      :type (elph-test-tag 5 "/" (elph-test-text "Nat"))
                      :val (elph-test-tag 6 "/" (elph-test-text "5"))
                      :isRemoved t :isInserted :json-false))
         :type (elph-test-tag
                7 "/" (elph-test-append
                       (elph-test-tag
                        8 "/0/1" (elph-test-append
                                  (elph-test-tag 9 "/0/1/0/1" (elph-test-text "x")
                                                 "wasChanged")
                                  (elph-test-text " +\n    ")
                                  (elph-test-tag 10 "/0/1/1" (elph-test-text "1"))))
                       (elph-test-text " =\n  ")
                       (elph-test-tag 11 "/1" (elph-test-text "y") "willDelete"))))
   ;; A conv goal without case name, hypotheses or optional fields.
   (list :goalPrefix "| " :mvarId "m2" :ctx (elph-test-ref 101) :hyps []
         :type (elph-test-text "a + b")))
  "Interactive goals exercising most of what the renderer handles.
They contain 13 RPC references.")

;;;; Fake RPC transport

;; A transport that records what it is asked to send and lets each
;; test answer requests by hand.

(defconst elph-rpc-test-buffer " *elph-rpc-test*"
  "Name of the buffer that the fake transport serves.")

(defvar elph-rpc-test-log nil
  "What the fake transport was asked to do, most recent first.")

(defvar elph-rpc-test-pending nil
  "Requests awaiting an answer: a list of (METHOD PARAMS SUCCESS ERROR).")

(defvar elph-rpc-test-live t
  "Whether the fake connection is alive.")

(defconst elph-rpc-test-connection (list 'connection)
  "The fake connection.")

(defvar elph-rpc-test-capabilities nil
  "The capabilities of the fake server, a plist.")

(elph-rpc-register-transport
 (elph-rpc-make-transport
  :name 'elph-rpc-test
  :connection (lambda ()
                (and (equal (buffer-name) elph-rpc-test-buffer)
                     elph-rpc-test-connection))
  :live-p (lambda (_) elph-rpc-test-live)
  :position-params (lambda ()
                     (list :textDocument (list :uri "file:///test.lean")
                           :position (list :line (1- (line-number-at-pos))
                                           :character (current-column))))
  :request (lambda (_connection method params success error)
             (let ((r (list method params success error)))
               (setq elph-rpc-test-pending (append elph-rpc-test-pending (list r)))
               (push (list 'request method) elph-rpc-test-log)
               (lambda ()
                 (push (list 'cancel method) elph-rpc-test-log)
                 (setq elph-rpc-test-pending (delq r elph-rpc-test-pending)))))
  :notify (lambda (_connection method params)
            (push (list 'notify method params) elph-rpc-test-log))
  :restart-file (lambda (_connection)
                  (push (list 'restart-file (buffer-name)) elph-rpc-test-log))
  :capability (lambda (_connection keys)
                (let ((value elph-rpc-test-capabilities))
                  (dolist (key keys)
                    (setq value (plist-get value key)))
                  value))))

(defun elph-rpc-test-answer (method &optional result error)
  "Answer the oldest pending request for METHOD with RESULT or ERROR."
  (let ((r (cl-find method elph-rpc-test-pending :key #'car :test #'equal)))
    (setq elph-rpc-test-pending (delq r elph-rpc-test-pending))
    (if error (funcall (nth 3 r) error) (funcall (nth 2 r) result))))

(defun elph-rpc-test-pending-methods ()
  "Return the methods of the pending requests, oldest first."
  (mapcar #'car elph-rpc-test-pending))

(defun elph-rpc-test-pending-param (n key)
  "Return parameter KEY of the Nth pending request."
  (plist-get (nth 1 (nth n elph-rpc-test-pending)) key))

(defun elph-rpc-test-notifications (method)
  "Return the logged notifications for METHOD, most recent first."
  (seq-filter (lambda (e) (and (eq (car e) 'notify) (equal (cadr e) method)))
              elph-rpc-test-log))

(defun elph-rpc-test-restarts ()
  "Return how many restarts of files the fake transport was asked for."
  (cl-count 'restart-file elph-rpc-test-log :key #'car))

(defmacro elph-rpc-test-with-source (&rest body)
  "Run BODY in a fresh buffer that the fake transport serves."
  (declare (indent 0) (debug t))
  `(let ((elph-rpc-test-log nil)
         (elph-rpc-test-pending nil)
         (elph-rpc-test-live t)
         (elph-rpc--sessions nil))
     (unwind-protect
         (with-current-buffer (get-buffer-create elph-rpc-test-buffer)
           ,@body)
       (when (get-buffer elph-rpc-test-buffer)
         (kill-buffer elph-rpc-test-buffer))
       (when (timerp elph-rpc--keep-alive-timer)
         (cancel-timer elph-rpc--keep-alive-timer)
         (setq elph-rpc--keep-alive-timer nil)))))

(provide 'elph-test-helper)

;;; elph-test-helper.el ends here
