;;; elph-eglot-test.el --- Tests of ELPH's Eglot glue  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; The initialization option `hasWidgets' and the handling of
;; published diagnostics, on a `elph-eglot-server' without a server.

;;; Code:

(require 'elph-test-helper
         (expand-file-name "elph-test-helper"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))
(require 'cl-lib)
(require 'elph-eglot)

(defmacro elph-eglot-test-with-server (server &rest body)
  "Run BODY with SERVER bound to a `elph-eglot-server' on a dummy process."
  (declare (indent 1) (debug t))
  (let ((process (make-symbol "process")))
    `(let* ((,process (make-pipe-process :name "elph-eglot-test" :noquery t))
            (,server (make-instance 'elph-eglot-server :process ,process
                                    :name "elph-eglot-test")))
       (unwind-protect (progn ,@body)
         (delete-process ,process)))))

(ert-deftest elph-eglot-test-has-widgets ()
  (elph-eglot-test-with-server server
    (cl-flet ((options (initargs)
                (setf (eglot--saved-initargs server) initargs)
                (eglot-initialization-options server)))
      (let ((elph-rpc-has-widgets t))
        (should (equal (options nil) '(:hasWidgets t)))
        (should (equal (options '(:initializationOptions (:a 1)))
                       '(:a 1 :hasWidgets t)))
        ;; The user's own setting wins.
        (should (equal (options '(:initializationOptions
                                  (:hasWidgets :json-false)))
                       '(:hasWidgets :json-false))))
      (let ((elph-rpc-has-widgets nil))
        (should (equal (options '(:initializationOptions (:a 1))) '(:a 1)))
        (should (hash-table-p (options nil)))))))

(ert-deftest elph-eglot-test-publish-diagnostics ()
  "Trace placeholders are described for Flymake; the hook runs."
  (elph-eglot-test-with-server server
    (let* ((pushed nil) (changed nil)
           (buffer (get-buffer-create " *elph-eglot-test*"))
           (elph-rpc-diagnostics-functions (list (lambda (b) (push b changed))))
           (diagnostics
            (vector (list :range '(:start (:line 0 :character 0)
                                   :end (:line 0 :character 1))
                          :message "(trace)(trace)" :severity 3)
                    (list :range '(:start (:line 1 :character 0)
                                   :end (:line 1 :character 1))
                          :message "ok (trace)" :severity 1))))
      (unwind-protect
          (cl-letf (((symbol-function 'eglot--flymake-handle-push)
                     (lambda (_server _uri diags &rest _) (setq pushed diags)))
                    ((symbol-function 'eglot--find-buffer-visiting)
                     (lambda (_server _path) buffer)))
            (let ((elph-rpc-has-widgets t))
              (eglot-handle-notification server 'textDocument/publishDiagnostics
                                         :uri "file:///x.lean"
                                         :diagnostics diagnostics :version 1)
              (should (equal (mapcar (lambda (d) (plist-get d :message)) pushed)
                             '("[2 traces: expand them in the info view's Messages]"
                               "ok [a trace: expand it in the info view's Messages]")))
              ;; The server's objects are left alone.
              (should (equal (plist-get (aref diagnostics 0) :message)
                             "(trace)(trace)"))
              (should (equal changed (list buffer))))
            (let ((elph-rpc-has-widgets nil))
              (eglot-handle-notification server 'textDocument/publishDiagnostics
                                         :uri "file:///x.lean"
                                         :diagnostics diagnostics :version 2)
              (should (equal (plist-get (aref pushed 0) :message)
                             "(trace)(trace)"))
              (should (equal changed (list buffer buffer)))))
        (kill-buffer buffer)))))

(defvar revert-buffer-preserve-modes)

(defun elph-eglot-test-file-progress (server version &optional line)
  "Have SERVER report progress on VERSION: processing from LINE on, or done."
  (eglot-handle-notification
   server '$/lean/fileProgress
   :textDocument (list :uri "file:///x.lean" :version version)
   :processing (if line
                   (vector (list :range (list :start (list :line line :character 0)
                                              :end (list :line (1+ line) :character 0))
                                 :kind 1))
                 [])))

(ert-deftest elph-eglot-test-progress-after-revert ()
  "Progress on the document that a revert closed is not about the new text.
A revert has Eglot close the document and open it anew.  The worker
of the closed document keeps reporting until it learns of the close,
and these reports reach Emacs after the revert: they must
not move the frontier of the reverted text, which `elph-semantic'
takes as the extent of the server's tokens."
  (elph-eglot-test-with-server server
    (let ((buffer (get-buffer-create " *elph-eglot-test-revert*")))
      (unwind-protect
          (cl-letf (((symbol-function 'eglot--find-buffer-visiting)
                     (lambda (_server _path) buffer))
                    ((symbol-function 'jsonrpc-notify) #'ignore)
                    ((symbol-function 'eglot--current-server-or-lose)
                     (lambda () server))
                    ((symbol-function 'eglot--languageId)
                     (lambda (&rest _) "lean")))
            (with-current-buffer buffer
              (setq buffer-file-name
                    (expand-file-name "x.lean" temporary-file-directory))
              (insert "def a := 1\ndef b := 2\ndef c := 3\ndef d := 4\n")
              ;; The document was edited twice since it was opened.
              (setq eglot--docver 2)
              (elph-eglot-test-file-progress server 2 2)
              (should (= (elph-progress-frontier)
                         (save-excursion (goto-char (point-min))
                                         (forward-line 2) (point))))
              ;; The file changed on disk: revert, as `auto-revert-mode'
              ;; does, with Eglot's hooks.
              (eglot--signal-textDocument/didClose)
              (let ((revert-buffer-preserve-modes t))
                (eglot--after-revert-hook))
              ;; The reopened document goes on from the closed one's
              ;; versions rather than from 0.
              (should (= eglot--docver 3))
              ;; The new worker starts on the reopened document.
              (elph-eglot-test-file-progress server eglot--docver 0)
              (should (= (elph-progress-frontier) (point-min)))
              ;; The old worker finished the closed document just
              ;; before it closed: its report comes in late.
              (elph-eglot-test-file-progress server 2 nil)
              (should (= (elph-progress-frontier) (point-min)))
              (setq buffer-file-name nil)))
        (with-current-buffer buffer (elph-progress-clear))
        (kill-buffer buffer)))))

(ert-deftest elph-eglot-test-progress-after-revert-unedited ()
  "Late progress on a closed document at version 0 is told from the new one's.
The document was not edited before the revert, so the reports of both
workers would be on version 0 if the versions started over.  The revert
does not preserve modes: the local variables are killed between the
close and the reopen."
  (elph-eglot-test-with-server server
    (let ((buffer (get-buffer-create " *elph-eglot-test-revert-0*")))
      (unwind-protect
          (cl-letf (((symbol-function 'eglot--find-buffer-visiting)
                     (lambda (_server _path) buffer))
                    ((symbol-function 'jsonrpc-notify) #'ignore)
                    ((symbol-function 'eglot--current-server-or-lose)
                     (lambda () server))
                    ((symbol-function 'eglot--languageId)
                     (lambda (&rest _) "lean")))
            (with-current-buffer buffer
              (setq buffer-file-name
                    (expand-file-name "x.lean" temporary-file-directory))
              (insert "def a := 1\ndef b := 2\ndef c := 3\ndef d := 4\n")
              (setq eglot--docver 0)
              (elph-eglot-test-file-progress server 0 2)
              (eglot--signal-textDocument/didClose)
              (kill-all-local-variables)
              (eglot--signal-textDocument/didOpen)
              (should (= eglot--docver 1))
              (elph-eglot-test-file-progress server eglot--docver 0)
              (should (= (elph-progress-frontier) (point-min)))
              ;; The old worker's report that it is done comes in late.
              (elph-eglot-test-file-progress server 0 nil)
              (should (= (elph-progress-frontier) (point-min)))
              (setq buffer-file-name nil)))
        (with-current-buffer buffer (elph-progress-clear))
        (kill-buffer buffer)))))

(ert-deftest elph-eglot-test-progress-while-closed ()
  "Progress that comes in while the document is closed is dropped."
  (elph-eglot-test-with-server server
    (let ((buffer (get-buffer-create " *elph-eglot-test-closed*")))
      (unwind-protect
          (cl-letf (((symbol-function 'eglot--find-buffer-visiting)
                     (lambda (_server _path) buffer)))
            (with-current-buffer buffer
              (insert "def a := 1\ndef b := 2\n")
              (setq eglot--docver -1)
              (elph-eglot-test-file-progress server 0 nil)
              (should-not (elph-progress-frontier))))
        (with-current-buffer buffer (elph-progress-clear))
        (kill-buffer buffer)))))

;;; elph-eglot-test.el ends here
