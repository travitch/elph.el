;;; elph-proof-status.el --- Track which proofs Lean accepted  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Lean tags two kinds of diagnostics for the editor (`leanTags'):
;;
;; - 1, `unsolvedGoals': the error "unsolved goals", on the tactic or
;;   tactic block that left them;
;; - 2, `goalsAccomplished': the information "Goals accomplished!" on a
;;   theorem, or an example of a proposition, whose whole declaration
;;   (its mutual block, if any) elaborated without errors and without
;;   `sorry'.  Lean only sends it to clients that announce the
;;   capability `silentDiagnosticSupport', and marks it `isSilent': it
;;   is not meant to be listed with the other messages.  ELPH's LSP
;;   glue announces it as `elph-proof-status' says, and keeps silent
;;   diagnostics out of Flymake.
;;
;; This file keeps the extents of these diagnostics, as published last
;; for a buffer, in markers.  An edit drops those that reach as far as
;; it, since Lean elaborates the text after an edit anew; the others
;; stay until the server publishes again.  `elph-proof-status-at'
;; tells the status of the declaration around a position, which the
;; info view shows (the source `lean-proof-status').

;;; Code:

(require 'seq)

(require 'elph)
(require 'elph-progress)
(require 'elph-rpc)

(defcustom elph-proof-status t
  "Whether to ask Lean which proofs it accepted.
If non-nil, ELPH's LSP clients announce Lean's capability
`silentDiagnosticSupport', with which the server marks each theorem
that it accepted with a \"Goals accomplished!\" message.  The info
view then shows such proofs as accomplished, as it shows unsolved
goals in any case.  Takes effect when the server is started."
  :type 'boolean
  :group 'elph)

(defconst elph-proof-status--tags
  '((1 . unsolved) (2 . accomplished))
  "Lean's `LeanDiagnosticTag' numbers and their kinds of status.")

(defvar-local elph-proof-status--entries nil
  "The tagged diagnostics that the server published last.
Each is a plist (:kind KIND :beg BEG :end END :diagnostic DIAGNOSTIC):
KIND is `unsolved' or `accomplished', BEG and END are markers at the
extent of the diagnostic (its `fullRange'), and DIAGNOSTIC is the LSP
diagnostic as a plist.")

(defun elph-proof-status--kind (diagnostic)
  "Return the kind of status that DIAGNOSTIC tags, or nil."
  (seq-some (lambda (tag) (cdr (assq tag elph-proof-status--tags)))
            (plist-get diagnostic :leanTags)))

(defun elph-proof-status-silent-p (diagnostic)
  "Return non-nil if DIAGNOSTIC is silent, not meant to be listed.
Lean marks such diagnostics, like \"Goals accomplished!\", `isSilent'."
  (eq (plist-get diagnostic :isSilent) t))

(defun elph-proof-status--position (position)
  "Return the buffer position of POSITION, an LSP position plist.
Positions beyond the end of a line or of the buffer are moved back to
it."
  (goto-char (point-min))
  (if (/= 0 (forward-line (max 0 (or (plist-get position :line) 0))))
      (point-max)
    (elph-progress-forward-utf16 (max 0 (or (plist-get position :character) 0))
                                 (line-end-position))
    (point)))

(defun elph-proof-status--drop (entries)
  "Detach the markers of ENTRIES."
  (dolist (entry entries)
    (set-marker (plist-get entry :beg) nil)
    (set-marker (plist-get entry :end) nil)))

(defun elph-proof-status--after-change (beg _end _length)
  "Forget the status of the text from BEG on, which an edit changed.
An entry that ends at BEG counts, since the edit may extend its text."
  (when elph-proof-status--entries
    (let (keep drop)
      (dolist (entry elph-proof-status--entries)
        (if (>= (plist-get entry :end) beg)
            (push entry drop)
          (push entry keep)))
      (when drop
        (elph-proof-status--drop drop)
        (setq elph-proof-status--entries (nreverse keep))))))

(defun elph-proof-status--on-publish (buffer diagnostics)
  "Record the tagged diagnostics among DIAGNOSTICS of BUFFER.
DIAGNOSTICS is a sequence of LSP diagnostics, as plists, the whole set
of the buffer's; they replace the previous ones.  Meant for
`elph-rpc-publish-diagnostics-functions'."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (add-hook 'after-change-functions #'elph-proof-status--after-change
                nil t)
      (elph-proof-status--drop elph-proof-status--entries)
      (setq elph-proof-status--entries nil)
      (save-excursion
        (save-restriction
          (widen)
          (seq-doseq (diagnostic diagnostics)
            (when-let* ((kind (elph-proof-status--kind diagnostic))
                        (range (or (plist-get diagnostic :fullRange)
                                   (plist-get diagnostic :range))))
              (push (list :kind kind
                          :beg (copy-marker (elph-proof-status--position
                                             (plist-get range :start)))
                          :end (copy-marker (elph-proof-status--position
                                             (plist-get range :end))
                                            t)
                          :diagnostic diagnostic)
                    elph-proof-status--entries)))))
      (setq elph-proof-status--entries
            (sort elph-proof-status--entries
                  :key (lambda (entry)
                         (marker-position (plist-get entry :beg))))))))

(add-hook 'elph-rpc-publish-diagnostics-functions
          #'elph-proof-status--on-publish)

(defun elph-proof-status-at (pos)
  "Return the status of the proofs of the declaration around POS.
The declaration is the top-level command around POS (a `mutual' block
counts as one), or the extent of a diagnostic that covers POS.
Return a list of the entries of `elph-proof-status--entries' within
it, by position: plists (:kind KIND :beg BEG :end END :diagnostic
DIAGNOSTIC), KIND being `unsolved' or `accomplished'.  Lean only
marks a declaration as accomplished without unsolved goals, so both
kinds do not mix."
  (when elph-proof-status--entries
    (pcase-let ((`(,beg . ,end) (elph--command-bounds pos)))
      (seq-filter (lambda (entry)
                    (let ((entry-beg (plist-get entry :beg))
                          (entry-end (plist-get entry :end)))
                      (or (and (<= beg entry-beg) (< entry-beg end))
                          (and (<= entry-beg pos) (<= pos entry-end)))))
                  elph-proof-status--entries))))

(provide 'elph-proof-status)

;;; elph-proof-status.el ends here
