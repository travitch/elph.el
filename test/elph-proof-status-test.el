;;; elph-proof-status-test.el --- Tests of the status of proofs  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; The diagnostics that Lean tags `unsolvedGoals' and
;; `goalsAccomplished': how ELPH records them, keeps the silent ones
;; out of Flymake and the Messages section, and shows them in the
;; Proof section of the info view.

;;; Code:

(require 'elph-test-helper
         (expand-file-name "elph-test-helper"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))
(require 'cl-lib)
(require 'elph-eglot)
(require 'elph-infoview-lean)
(require 'elph-proof-status)

;;;; Fixtures

(defconst elph-proof-status-test-text
  "theorem a (n : Nat) : n + 0 = n := by
  simp

/-- doc -/
@[simp] theorem b : 1 = 1 := rfl

theorem d (n : Nat) : n = n + 0 := by
  induction n with
  | zero => rfl
  | succ k ih => skip
"
  "A Lean buffer with two accepted theorems and one with unsolved goals.")

(defun elph-proof-status-test-range (l1 c1 l2 c2)
  "Return the LSP range from L1:C1 to L2:C2."
  (list :start (list :line l1 :character c1)
        :end (list :line l2 :character c2)))

(defconst elph-proof-status-test-diagnostics
  (vector
   ;; As Lean sends them: the range of a multi-line declaration ends
   ;; where its second line begins, its full range covers it all.
   (list :range (elph-proof-status-test-range 0 0 1 0)
         :fullRange (elph-proof-status-test-range 0 0 1 6)
         :severity 3 :isSilent t :leanTags [2]
         :message "Goals accomplished!")
   ;; After the attribute.
   (list :range (elph-proof-status-test-range 4 8 4 32)
         :fullRange (elph-proof-status-test-range 4 8 4 32)
         :severity 3 :isSilent t :leanTags [2]
         :message "Goals accomplished!")
   (list :range (elph-proof-status-test-range 9 14 9 21)
         :fullRange (elph-proof-status-test-range 9 14 9 21)
         :severity 1 :leanTags [1]
         :message "unsolved goals\ncase succ\nk : Nat\nih : k = k + 0\n⊢ k + 1 = k + 1 + 0")
   (list :range (elph-proof-status-test-range 6 8 6 9)
         :severity 2 :message "declaration uses `sorry'"))
  "Diagnostics as Lean publishes them for `elph-proof-status-test-text'.")

(defmacro elph-proof-status-test-with-buffer (&rest body)
  "Run BODY in a buffer of `elph-proof-status-test-text' with diagnostics."
  (declare (indent 0) (debug t))
  `(with-temp-buffer
     ;; For `elph--command-bounds', which knows comments by syntax.
     (set-syntax-table elph-mode-syntax-table)
     (insert elph-proof-status-test-text)
     (elph-proof-status--on-publish (current-buffer)
                                    elph-proof-status-test-diagnostics)
     ,@body))

(defun elph-proof-status-test-kinds (pos)
  "Return the kinds of status at POS."
  (mapcar (lambda (entry) (plist-get entry :kind))
          (elph-proof-status-at pos)))

(defun elph-proof-status-test-pos (line &optional column)
  "Return the position of LINE (from 0) and COLUMN in the current buffer."
  (save-excursion
    (goto-char (point-min))
    (forward-line line)
    (+ (point) (or column 0))))

;;;; Recording

(ert-deftest elph-proof-status-test-at ()
  "Each declaration gets the status of the diagnostics within it."
  (elph-proof-status-test-with-buffer
    (should (equal (elph-proof-status-test-kinds 1) '(accomplished)))
    ;; Anywhere in the declaration, even below the diagnostic's range.
    (should (equal (elph-proof-status-test-kinds
                    (elph-proof-status-test-pos 1 3))
                   '(accomplished)))
    ;; The doc comment and attribute belong to the declaration.
    (should (equal (elph-proof-status-test-kinds
                    (elph-proof-status-test-pos 3 2))
                   '(accomplished)))
    ;; The unsolved goals are those of the declaration, not of the line.
    (dolist (line '(6 7 8 9))
      (should (equal (elph-proof-status-test-kinds
                      (elph-proof-status-test-pos line))
                     '(unsolved))))
    ;; The extent is the full range, in markers.
    (let ((entry (car (elph-proof-status-at 1))))
      (should (= (plist-get entry :beg) 1))
      (should (= (plist-get entry :end) (elph-proof-status-test-pos 1 6))))))

(ert-deftest elph-proof-status-test-replace ()
  "A publication replaces the previous one."
  (elph-proof-status-test-with-buffer
    (elph-proof-status--on-publish (current-buffer) [])
    (should-not (elph-proof-status-at 1))
    (should-not elph-proof-status--entries)))

(ert-deftest elph-proof-status-test-edit ()
  "An edit drops the status of what it may change, from its declaration on."
  (elph-proof-status-test-with-buffer
    ;; Appending to the last tactic of the first theorem.
    (goto-char (elph-proof-status-test-pos 1 6))
    (insert "_all")
    (should-not (elph-proof-status-at 1))
    (should-not (elph-proof-status-at (elph-proof-status-test-pos 4)))
    (should-not (elph-proof-status-at (elph-proof-status-test-pos 8))))
  (elph-proof-status-test-with-buffer
    ;; An edit in the last declaration leaves those before it alone.
    (goto-char (elph-proof-status-test-pos 8 13))
    (insert " ")
    (should (equal (elph-proof-status-test-kinds 1) '(accomplished)))
    (should (equal (elph-proof-status-test-kinds
                    (elph-proof-status-test-pos 4))
                   '(accomplished)))
    (should-not (elph-proof-status-at (elph-proof-status-test-pos 8))))
  (elph-proof-status-test-with-buffer
    ;; An edit after the last declaration leaves them all alone.
    (goto-char (point-max))
    (insert "\n#check 1\n")
    (should (equal (elph-proof-status-test-kinds 1) '(accomplished)))
    (should (equal (elph-proof-status-test-kinds
                    (elph-proof-status-test-pos 8))
                   '(unsolved)))))

;;;; Eglot

(ert-deftest elph-proof-status-test-capability ()
  "The client announces silent diagnostics as `elph-proof-status' says."
  (elph-test-with-eglot-server server
    (setf (eglot--project server) (cons 'transient default-directory))
    (let ((elph-proof-status t))
      (should (eq (plist-get (plist-get (eglot-client-capabilities server)
                                        :lean)
                             :silentDiagnosticSupport)
                  t)))
    (let ((elph-proof-status nil))
      (should-not (plist-member (plist-get (eglot-client-capabilities server)
                                           :lean)
                                :silentDiagnosticSupport)))
    (should (equal (plist-get (plist-get (eglot-client-capabilities server)
                                         :lean)
                              :rpcWireFormat)
                   "v1"))))

(ert-deftest elph-proof-status-test-publish ()
  "Silent diagnostics are kept from Flymake, but recorded."
  (elph-test-with-eglot-server server
    (let* ((pushed 'none)
           (buffer (get-buffer-create " *elph-proof-status-test*"))
           (elph-rpc-diagnostics-functions nil))
      (unwind-protect
          (progn
            (with-current-buffer buffer
              (insert elph-proof-status-test-text))
            (cl-letf (((symbol-function 'eglot--flymake-handle-push)
                       (lambda (_server _uri diags &rest _)
                         (setq pushed diags)))
                      ((symbol-function 'eglot--find-buffer-visiting)
                       (lambda (_server _path) buffer)))
              (dolist (elph-rpc-has-widgets '(t nil))
                (eglot-handle-notification
                 server 'textDocument/publishDiagnostics
                 :uri "file:///x.lean"
                 :diagnostics elph-proof-status-test-diagnostics :version 1)
                (should (vectorp pushed))
                (should (equal (mapcar (lambda (d) (plist-get d :severity))
                                       pushed)
                               '(1 2)))
                (with-current-buffer buffer
                  (should (equal (mapcar (lambda (entry)
                                           (plist-get entry :kind))
                                         elph-proof-status--entries)
                                 '(accomplished accomplished unsolved)))))))
        (kill-buffer buffer)))))

;;;; Rendering

(ert-deftest elph-proof-status-test-count-goals ()
  (should (eql (elph-infoview-lean--count-goals
                "unsolved goals\ncase a\n⊢ p\n\ncase b\nh : q\n⊢ r")
               2))
  (should (eql (elph-infoview-lean--count-goals "unsolved goals\n| x = y") 1))
  (should-not (elph-infoview-lean--count-goals "unsolved goals"))
  (should-not (elph-infoview-lean--count-goals nil)))

(ert-deftest elph-proof-status-test-render ()
  "The Proof section shows accomplished goals or unsolved ones."
  (elph-proof-status-test-with-buffer
    (let ((elph-infoview-lean-proof-status-marks '("+" . "x")))
      (cl-flet ((render (pos)
                  (goto-char pos)
                  (let (payload)
                    (should-not (elph-infoview-lean--request-proof-status
                                 (lambda (status value)
                                   (should (eq status 'ok))
                                   (setq payload value))))
                    (elph-infoview-lean--render-proof-status payload))))
        (let ((text (render 1)))
          (should (equal text "+ Goals accomplished"))
          (should (eq (get-text-property 0 'face text)
                      'elph-infoview-lean-goals-accomplished)))
        ;; Without a file, the position is no link.
        (let ((text (render (elph-proof-status-test-pos 7))))
          (should (equal text "x 1 unsolved goal at 10:15"))
          (should-not (next-single-property-change
                       0 'elph-infoview-lean-location text)))
        (let ((buffer-file-name "/tmp/x.lean"))
          (let* ((text (render (elph-proof-status-test-pos 7)))
                 (at (string-search "10:15" text)))
            (should (equal (get-text-property at 'elph-infoview-lean-location
                                              text)
                           '("/tmp/x.lean" (:line 9 :character 14))))
            (should (eq (get-text-property at 'keymap text)
                        elph-infoview-lean-location-map))))
        ;; Nothing known: no section.
        (elph-proof-status--on-publish (current-buffer) [])
        (should-not (render 1))))))

(ert-deftest elph-proof-status-test-render-several ()
  "Each place with unsolved goals gets a line."
  (should (equal (elph-infoview-lean--render-proof-status
                  (list (list :kind 'unsolved
                              :position '(:line 1 :character 2) :count 2)
                        (list :kind 'unsolved
                              :position '(:line 4 :character 0))))
                 "✗ 2 unsolved goals at 2:3\n✗ Unsolved goals at 5:1")))

(ert-deftest elph-proof-status-test-messages-silent ()
  "The Messages section leaves silent diagnostics out."
  (let ((result (elph-rpc--make-result
                 :value (vector
                         (list :range (elph-proof-status-test-range 0 0 1 0)
                               :fullRange (elph-proof-status-test-range 0 0 1 6)
                               :severity 3 :isSilent t :leanTags [2]
                               :message '(:text "Goals accomplished!")))
                 :params '(:position (:line 0 :character 0)))))
    (should-not (elph-infoview-lean--render-diagnostics result))))

(ert-deftest elph-proof-status-test-source ()
  "The Proof section comes first by default and follows diagnostics."
  (should (eq (car (cdr (assq 'elph-mode elph-infoview-sources-alist)))
              'lean-proof-status))
  (let (refreshed)
    (cl-letf (((symbol-function 'elph-infoview-refresh-source)
               (lambda (_buffer name) (push name refreshed))))
      (with-temp-buffer
        (elph-infoview-lean--diagnostics-changed (current-buffer))))
    (should (memq 'lean-proof-status refreshed))))

;;; elph-proof-status-test.el ends here
