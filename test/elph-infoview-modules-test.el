;;; elph-infoview-modules-test.el --- Tests of the Module hierarchy section  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; The Module hierarchy section of the Lean info view, through the fake
;; RPC transport: rendering of modules, their modifiers and links, the
;; requests and their cache, lazy expansion of modules, what drops the
;; cache, and servers without a module hierarchy.

;;; Code:

(require 'elph-test-helper
         (expand-file-name "elph-test-helper"
                           (file-name-directory
                            (or load-file-name buffer-file-name))))
(require 'cl-lib)
(require 'elph-eglot)
(require 'elph-infoview-lean)

;;;; Fixtures

(defconst elph-test-modules-file
  (expand-file-name "elph-test-helper.el" elph-test-directory)
  "An existing file, which modules with links visit.")

(defun elph-test-module (name &optional file)
  "Return a `LeanModule' NAME whose file is FILE, by default an existing one."
  (list :name name
        :uri (concat "file://" (or file elph-test-modules-file))))

(defun elph-test-import (name &rest kind)
  "Return a `LeanImport' of module NAME; KIND overrides the plain kind."
  (list :module (elph-test-module name)
        :kind (append kind (list :isPrivate :json-false :isAll :json-false
                                 :metaKind "nonMeta"))))

(defconst elph-test-modules-root (elph-test-module "Probe")
  "The module of the test buffer.")

(defconst elph-test-modules-imports
  (vector (elph-test-import "Probe.Base")
          (elph-test-import "Probe.Meta" :isPrivate t :metaKind "meta")
          (elph-test-import "Probe.All" :isAll t :metaKind "full"))
  "The imports of `elph-test-modules-root'.")

(defconst elph-test-modules-imported-by
  (vector (elph-test-import "Probe.Done"))
  "The modules that import `elph-test-modules-root'.")

(defmacro elph-test-with-modules (&rest body)
  "Run BODY in the source buffer of the fake transport, with a module hierarchy.
The server announces `moduleHierarchyProvider'; nothing is cached or
expanded yet, and the fold indicators are ASCII."
  (declare (indent 0) (debug t))
  `(elph-rpc-test-with-source
     (let ((elph-rpc-test-capabilities
            '(:experimental (:moduleHierarchyProvider t)))
           (elph-infoview-lean-modules '(imports imported-by))
           (elph-infoview-lean-modules-limit 50)
           (elph-infoview-lean-trace-indicators '(">" . "v")))
       ,@body)))

(defun elph-test-modules-request ()
  "Call the section's request; return (STATUS PAYLOAD) if it answered at once."
  (let ((answer nil))
    (elph-infoview-lean--request-modules
     (lambda (status payload) (setq answer (list status payload))))
    answer))

(defun elph-test-modules-answer (&optional imports imported-by)
  "Answer the pending requests of the hierarchy of the test buffer.
The module is `elph-test-modules-root', with IMPORTS and IMPORTED-BY,
by default those of the fixtures."
  (elph-rpc-test-answer "$/lean/prepareModuleHierarchy" elph-test-modules-root)
  (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                        (or imports elph-test-modules-imports))
  (elph-rpc-test-answer "$/lean/moduleHierarchy/importedBy"
                        (or imported-by elph-test-modules-imported-by)))

(defconst elph-test-modules-text
  "Probe
Imports:
  > Probe.Base
  > Probe.Meta [private, meta]
  > Probe.All [all, meta + non-meta]
Imported by:
  > Probe.Done"
  "The rendering of the fixtures.")

;;;; Rendering

(ert-deftest elph-infoview-modules-test-modifiers ()
  (should-not (elph-infoview-lean--import-modifiers
               '(:isPrivate :json-false :isAll :json-false :metaKind "nonMeta")))
  (should (equal (elph-infoview-lean--import-modifiers
                  '(:isPrivate t :isAll t :metaKind "meta"))
                 "[private, all, meta]"))
  (should (equal (elph-infoview-lean--import-modifiers
                  '(:isPrivate :json-false :isAll :json-false :metaKind "full"))
                 "[meta + non-meta]")))

(ert-deftest elph-infoview-modules-test-render ()
  "Modules are listed per direction, as links, with their modifiers."
  (elph-test-with-modules
    (should-not (elph-test-modules-request))
    ;; Only the document goes with the first request.
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/prepareModuleHierarchy")))
    (should (equal (nth 1 (car elph-rpc-test-pending))
                   '(:textDocument (:uri "file:///test.lean"))))
    (elph-rpc-test-answer "$/lean/prepareModuleHierarchy" elph-test-modules-root)
    ;; Both directions, about the module.
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports"
                     "$/lean/moduleHierarchy/importedBy")))
    (should (equal (elph-rpc-test-pending-param 0 :module) elph-test-modules-root))
    (let ((answer nil))
      (elph-infoview-lean--request-modules
       (lambda (status payload) (setq answer (list status payload))))
      ;; The importers answer first: the payload is in a fixed order.
      (elph-rpc-test-answer "$/lean/moduleHierarchy/importedBy"
                            elph-test-modules-imported-by)
      (should-not answer)
      (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                            elph-test-modules-imports)
      (pcase-let ((`(,status ,payload) answer))
        (should (eq status 'ok))
        (should (equal payload
                       (list :buffer (current-buffer)
                             :module elph-test-modules-root :serial 0
                             :groups '(imports imported-by)
                             :imports elph-test-modules-imports
                             :imported-by elph-test-modules-imported-by)))
        (let ((s (elph-infoview-lean--render-modules payload)))
          (should (equal (substring-no-properties s) elph-test-modules-text))
          (with-temp-buffer
            (insert s)
            (cl-flet ((prop-at (str prop)
                        (goto-char (point-min))
                        (search-forward str)
                        (get-text-property (match-beginning 0) prop)))
              (should (eq (prop-at "Probe\n" 'face) 'elph-infoview-lean-module))
              (should (eq (prop-at "Imports:" 'face)
                          'elph-infoview-lean-module-heading))
              (should (eq (prop-at "[private, meta]" 'face)
                          'elph-infoview-lean-module-modifiers))
              ;; Names visit their files; TAB there toggles.
              (should (eq (prop-at "Probe.Base" 'face) 'link))
              (should (equal (prop-at "Probe.Base" 'elph-infoview-lean-location)
                             (list elph-test-modules-file
                                   '(:line 0 :character 0))))
              (should (eq (keymap-lookup (prop-at "Probe.Base" 'keymap) "RET")
                          #'elph-infoview-lean-visit-location))
              (should (eq (keymap-lookup (prop-at "Probe.Base" 'keymap) "TAB")
                          #'elph-infoview-lean-toggle-module))
              ;; The rest of the line toggles.
              (should (eq (prop-at "> Probe.Done" 'keymap)
                          elph-infoview-lean-module-map))
              (should (eq (prop-at "[all" 'keymap) elph-infoview-lean-module-map))
              (should (eq (prop-at "> Probe.Done" 'face)
                          'elph-infoview-lean-trace-indicator))
              (let ((node (prop-at "Probe.Done" 'elph-infoview-lean-module-node)))
                (should (eq (plist-get node :direction) 'imported-by))
                (should (equal (plist-get node :path)
                               '(imported-by "Probe" "Probe.Done")))
                (should (= (plist-get node :depth) 1))))))))))

(ert-deftest elph-infoview-modules-test-render-edge-cases ()
  "Modules without a file are no links; an empty hierarchy is no section."
  (let ((elph-infoview-lean-trace-indicators '(">" . "v"))
        (payload (list :buffer nil :module elph-test-modules-root :serial 0
                       :groups '(imports imported-by)
                       :imports (vector (list :module
                                              (elph-test-module
                                               "Gone" "/nonexistent/Gone.lean")
                                              :kind nil))
                       :imported-by [])))
    (let ((s (elph-infoview-lean--render-modules payload)))
      (should (string-search "Imported by: none" s))
      (should-not (get-text-property (string-search "Gone" s)
                                     'elph-infoview-lean-location s))
      (should (eq (get-text-property (string-search "Gone" s) 'face s)
                  'elph-infoview-lean-module)))
    ;; Only the directions asked for.
    (should (equal (substring-no-properties
                    (elph-infoview-lean--render-modules
                     (plist-put (copy-sequence payload) :groups '(imports))))
                   "Probe\nImports:\n  > Gone"))
    ;; No module in any direction asked for: no section.
    (should-not (elph-infoview-lean--render-modules
                 (plist-put (copy-sequence payload) :groups '(imported-by))))
    (should-not (elph-infoview-lean--render-modules
                 (plist-put (copy-sequence payload) :imports [])))
    (should-not (elph-infoview-lean--render-modules nil))))

(ert-deftest elph-infoview-modules-test-visit ()
  "RET on a name visits the module's file."
  (with-temp-buffer
    (insert (elph-infoview-lean--render-modules
             (list :buffer nil :module elph-test-modules-root :serial 0
                   :groups '(imports) :imports elph-test-modules-imports)))
    (goto-char (point-min))
    (search-forward "Probe.Meta")
    (backward-char)
    (let (visited)
      (cl-letf (((symbol-function 'elph-infoview-lean-visit)
                 (lambda (location &rest _) (setq visited location))))
        (call-interactively (keymap-lookup (get-text-property (point) 'keymap)
                                           "RET")))
      (should (equal visited (list elph-test-modules-file
                                   '(:line 0 :character 0)))))))

;;;; Requests and the cache

(ert-deftest elph-infoview-modules-test-cache ()
  "Requests share one fetch, and the answer is cached until invalidated."
  (elph-test-with-modules
    (let ((answers nil))
      (dotimes (i 2)
        (elph-infoview-lean--request-modules
         (lambda (status payload) (push (list i status payload) answers))))
      ;; One fetch for both.
      (should (equal (elph-rpc-test-pending-methods)
                     '("$/lean/prepareModuleHierarchy")))
      ;; A cancelled request is not answered; the fetch goes on.
      (let ((cancel (elph-infoview-lean--request-modules
                     (lambda (&rest _) (push 'cancelled answers)))))
        (funcall cancel))
      (elph-test-modules-answer)
      (should (equal (mapcar #'car answers) '(1 0)))
      (should-not (memq 'cancelled answers))
      ;; Further requests are answered at once, without the server.
      (setq elph-rpc-test-log nil)
      (let ((cached (elph-test-modules-request)))
        (should (equal cached (cdr (car answers))))
        (should-not elph-rpc-test-log))
      ;; Until the cache is dropped.
      (elph-infoview-lean--modules-invalidate (current-buffer))
      (should-not (elph-test-modules-request))
      (should (equal (elph-rpc-test-pending-methods)
                     '("$/lean/prepareModuleHierarchy"))))))

(ert-deftest elph-infoview-modules-test-invalidated-while-fetching ()
  "A fetch outdated meanwhile answers its requests but is not cached."
  (elph-test-with-modules
    (let ((answer nil))
      (elph-infoview-lean--request-modules
       (lambda (status payload) (setq answer (list status payload))))
      (cl-incf elph-infoview-lean--modules-epoch)
      (elph-test-modules-answer)
      (should (eq (car answer) 'ok))
      (should-not (elph-test-modules-request)))))

(ert-deftest elph-infoview-modules-test-no-module ()
  "A server without a module for the buffer: no section, no more requests."
  (elph-test-with-modules
    (elph-test-modules-request)
    (elph-rpc-test-answer "$/lean/prepareModuleHierarchy" nil)
    (should (null elph-rpc-test-pending))
    (should (equal (elph-test-modules-request) '(ok nil)))))

(ert-deftest elph-infoview-modules-test-error ()
  "A failure is reported, and cached until the cache is dropped."
  (elph-test-with-modules
    (let ((answer nil))
      (elph-infoview-lean--request-modules
       (lambda (status payload) (setq answer (list status payload))))
      (elph-rpc-test-answer "$/lean/prepareModuleHierarchy" elph-test-modules-root)
      (elph-rpc-test-answer "$/lean/moduleHierarchy/imports" nil
                            '(:code -32603 :message "boom"))
      (should (equal answer '(error (:code -32603 :message "boom"))))
      ;; The other direction's answer comes too late to matter.
      (elph-rpc-test-answer "$/lean/moduleHierarchy/importedBy" [])
      (should (equal (car answer) 'error))
      (should (equal (elph-test-modules-request)
                     '(error (:code -32603 :message "boom")))))))

(ert-deftest elph-infoview-modules-test-unsupported ()
  "Without the capability, or the option, the section asks nothing."
  (elph-test-with-modules
    (let ((elph-rpc-test-capabilities nil))
      (should (equal (elph-test-modules-request) '(ok nil))))
    (let ((elph-infoview-lean-modules nil))
      (should (equal (elph-test-modules-request) '(ok nil))))
    (should-not elph-rpc-test-log))
  ;; Nor without a server.
  (with-temp-buffer
    (should (equal (elph-test-modules-request) '(ok nil)))))

(ert-deftest elph-infoview-modules-test-one-direction ()
  "With one direction in `elph-infoview-lean-modules', only it is requested."
  (elph-test-with-modules
    (let ((elph-infoview-lean-modules '(imported-by)))
      (elph-test-modules-request)
      (elph-rpc-test-answer "$/lean/prepareModuleHierarchy" elph-test-modules-root)
      (should (equal (elph-rpc-test-pending-methods)
                     '("$/lean/moduleHierarchy/importedBy"))))))

(ert-deftest elph-infoview-modules-test-eglot-supports ()
  "Eglot's transport knows which capability Lean's requests need."
  (let (asked)
    (cl-letf (((symbol-function 'eglot-server-capable)
               (lambda (&rest keys) (push keys asked) nil)))
      (should-not (elph-eglot--supports-p nil "$/lean/moduleHierarchy/imports"))
      (should-not (elph-eglot--supports-p nil "textDocument/hover")))
    (should (equal asked '((:hoverProvider)
                           (:experimental :moduleHierarchyProvider))))))

;;;; Views

(defvar elph-test-view nil
  "The view of the current `elph-test-with-modules-view'.")

(defun elph-test-modules-section ()
  "Return the Module hierarchy section of `elph-test-view'."
  (elph-infoview--section-of elph-test-view 'lean-modules))

(defun elph-test-modules-view-text ()
  "Return the text of the Module hierarchy section of the test view, or nil."
  (with-current-buffer (elph-infoview--view-buffer elph-test-view)
    (when-let* ((region (elph-infoview--region 'lean-modules)))
      (buffer-substring-no-properties (car region) (cdr region)))))

(defun elph-test-modules-fetch ()
  "Have the section of the test view fetched now."
  (elph-infoview--abort (elph-test-modules-section))
  (elph-infoview--fetch elph-test-view (elph-test-modules-section)))

(defun elph-test-modules-toggle (name &optional n)
  "Toggle the Nth module named NAME (default the first) in the test view."
  (with-current-buffer (elph-infoview--view-buffer elph-test-view)
    (goto-char (point-min))
    (search-forward (concat " " name) nil nil n)
    (elph-infoview-lean-toggle-module)))

(defun elph-test-modules-run-timer (section)
  "Run the pending timer of SECTION now; return non-nil if there was one."
  (when-let* ((timer (elph-infoview--section-timer section)))
    (cancel-timer timer)
    (apply (timer--function timer) (timer--args timer))
    t))

(defmacro elph-test-with-modules-view (&rest body)
  "Run BODY with a pinned view of the Module hierarchy of a test buffer.
The section has been fetched and answered with the fixtures."
  (declare (indent 0) (debug t))
  `(elph-test-with-modules
     (insert "import Probe.Base\n\ndef x := 1\n")
     (goto-char (point-max))
     (let* ((elph-infoview-sources-alist '((elph-test-mode lean-modules)))
            (elph-infoview-lean--modules-epoch 0)
            (elph-test-view (elph-infoview--create-view " *elph-test-view*"
                                                        nil)))
       (unwind-protect
           ;; Every buffer has the sources of the view.
           (cl-letf (((symbol-function 'derived-mode-p)
                      (lambda (&rest _) t)))
             (elph-infoview--relocate elph-test-view (current-buffer)
                                      (point))
             (elph-test-modules-fetch)
             (elph-test-modules-answer)
             ,@body)
         (when (buffer-live-p (elph-infoview--view-buffer elph-test-view))
           (kill-buffer (elph-infoview--view-buffer elph-test-view)))))))

(ert-deftest elph-infoview-modules-test-view ()
  "The section shows the hierarchy, after the other sections."
  (should (eq (car (last (cdr (assq 'elph-mode elph-infoview-sources-alist))))
              'lean-modules))
  (should (> (elph-infoview-source-order (elph-infoview--source 'lean-modules))
             (elph-infoview-source-order (elph-infoview--source 'lean-hover))))
  (elph-test-with-modules-view
    (should (equal (elph-test-modules-view-text)
                   (concat "Module hierarchy\n" elph-test-modules-text "\n\n")))
    ;; Moving within the buffer answers from the cache.
    (setq elph-rpc-test-log nil)
    (goto-char (point-min))
    (elph-infoview--relocate elph-test-view (current-buffer) (point))
    (elph-test-modules-run-timer (elph-test-modules-section))
    (should-not elph-rpc-test-log)
    (should-not (elph-infoview--section-pending (elph-test-modules-section)))))

(ert-deftest elph-infoview-modules-test-hidden ()
  "Without a hierarchy, there is no section."
  (elph-test-with-modules
    (let* ((elph-infoview-sources-alist '((elph-test-mode lean-modules)))
           (elph-rpc-test-capabilities nil)
           (elph-test-view (elph-infoview--create-view " *elph-test-view*" nil)))
      (unwind-protect
          (progn
            (cl-letf (((symbol-function 'derived-mode-p) (lambda (&rest _) t)))
              (elph-infoview--relocate elph-test-view (current-buffer) (point)))
            (elph-test-modules-fetch)
            (should-not elph-rpc-test-log)
            (should-not (elph-test-modules-view-text)))
        (kill-buffer (elph-infoview--view-buffer elph-test-view))))))

(ert-deftest elph-infoview-modules-test-expand ()
  "Modules expand in place, their children fetched once."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (should (string-search "  v Probe.Base\n    loading…\n  > Probe.Meta"
                           (elph-test-modules-view-text)))
    ;; In the direction of the module's list, about the module.
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports")))
    (should (equal (elph-rpc-test-pending-param 0 :module)
                   (elph-test-module "Probe.Base")))
    ;; Point stays on the line.
    (with-current-buffer (elph-infoview--view-buffer elph-test-view)
      (should (looking-back "Probe.Base" (line-beginning-position))))
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")
                                  (elph-test-import "Probe.Data")))
    (should (string-search "  v Probe.Base
    > Probe.Util
    > Probe.Data
  > Probe.Meta" (elph-test-modules-view-text)))
    ;; Nested modules expand too, two columns further in.
    (elph-test-modules-toggle "Probe.Util")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports" [])
    (should (string-search "    v Probe.Util\n      none\n    > Probe.Data"
                           (elph-test-modules-view-text)))
    (with-current-buffer (elph-infoview--view-buffer elph-test-view)
      (goto-char (point-min))
      (search-forward "Probe.Data")
      (let ((node (get-text-property (1- (point))
                                     'elph-infoview-lean-module-node)))
        (should (equal (plist-get node :path)
                       '(imports "Probe" "Probe.Base" "Probe.Data")))
        ;; Its line belongs to the children of Probe.Base.
        (should (equal (mapcar (lambda (n) (plist-get (plist-get n :module) :name))
                               (get-text-property
                                (1- (point)) 'elph-infoview-lean-module-children))
                       '("Probe.Base")))))
    ;; Collapsing the outer module hides the inner ones.
    (elph-test-modules-toggle "Probe.Base")
    (should (equal (elph-test-modules-view-text)
                   (concat "Module hierarchy\n" elph-test-modules-text "\n\n")))
    ;; Expanding again needs no request: inner expansions are remembered.
    (elph-test-modules-toggle "Probe.Base")
    (should (null elph-rpc-test-pending))
    (should (string-search "  v Probe.Base
    v Probe.Util
      none
    > Probe.Data
  > Probe.Meta" (elph-test-modules-view-text)))
    ;; The other direction lists the importers of the importer.
    (elph-test-modules-toggle "Probe.Done")
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/importedBy")))
    (should (equal (elph-rpc-test-pending-param 0 :module)
                   (elph-test-module "Probe.Done")))))

(ert-deftest elph-infoview-modules-test-same-module-twice ()
  "One fetch fills every placeholder of the module."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (elph-test-modules-toggle "Probe.Meta")
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports"
                     "$/lean/moduleHierarchy/imports")))
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")))
    (elph-test-modules-toggle "Probe.Util")
    ;; Probe.Util is listed under Probe.Base, expanded; a second
    ;; expansion of Probe.Util elsewhere joins the pending fetch.
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")))
    (elph-test-modules-toggle "Probe.Util" 2)
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports")))
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Init")))
    (should (string-search "  v Probe.Base
    v Probe.Util
      > Init
  v Probe.Meta [private, meta]
    v Probe.Util
      > Init" (elph-test-modules-view-text)))))

(ert-deftest elph-infoview-modules-test-expand-error ()
  "A failed fetch is reported in place; expanding again retries."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports" nil
                          '(:code -32603 :message "boom"))
    (should (string-search "  v Probe.Base\n    error: boom\n"
                           (elph-test-modules-view-text)))
    (elph-test-modules-toggle "Probe.Base")
    (should-not (string-search "boom" (elph-test-modules-view-text)))
    (elph-test-modules-toggle "Probe.Base")
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports")))))

(ert-deftest elph-infoview-modules-test-cycle ()
  "A module reached through itself does not expand."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Done")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/importedBy"
                          (vector (elph-test-import "Probe")))
    (should (string-search "  v Probe.Done\n      Probe (cycle)\n"
                           (elph-test-modules-view-text)))
    (with-current-buffer (elph-infoview--view-buffer elph-test-view)
      (goto-char (point-min))
      (search-forward "Probe (cycle)")
      (should-not (get-text-property (line-beginning-position) 'keymap))
      (let ((inhibit-message t))
        (elph-infoview-lean-toggle-module)))
    (should (null elph-rpc-test-pending))))

(ert-deftest elph-infoview-modules-test-limit ()
  "Beyond the limit, a line stands for the rest, which it lists on demand."
  (elph-test-with-modules
    (let ((elph-infoview-lean-modules-limit 2))
      (let ((s (elph-infoview-lean--render-modules
                (list :buffer (current-buffer) :module elph-test-modules-root
                      :serial 0 :groups '(imports)
                      :imports elph-test-modules-imports))))
        (should (equal (substring-no-properties s)
                       "Probe\nImports:\n  > Probe.Base\n  > Probe.Meta [private, meta]\n  … 1 more")))))
  (elph-test-with-modules-view
    (let ((elph-infoview-lean-modules-limit 1))
      ;; Under an expanded module too.
      (elph-test-modules-toggle "Probe.Base")
      (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                            (vector (elph-test-import "A") (elph-test-import "B")
                                    (elph-test-import "C")))
      (should (string-search "  v Probe.Base\n    > A\n    … 2 more\n  > Probe.Meta"
                             (elph-test-modules-view-text)))
      (with-current-buffer (elph-infoview--view-buffer elph-test-view)
        (goto-char (point-min))
        (search-forward "2 more")
        (should (eq (keymap-lookup (get-text-property (1- (point)) 'keymap) "RET")
                    #'elph-infoview-lean-modules-show-more))
        (elph-infoview-lean-modules-show-more))
      (should (string-search "  v Probe.Base\n    > A\n    > B\n    > C\n  > Probe.Meta"
                             (elph-test-modules-view-text)))
      ;; They belong to Probe.Base: collapsing it removes them.
      (elph-test-modules-toggle "Probe.Base")
      (should-not (string-search "> B" (elph-test-modules-view-text))))))

;;;; Keeping up

(ert-deftest elph-infoview-modules-test-same-answer-keeps-expansion ()
  "An identical hierarchy fetched again leaves the section as it is."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")))
    (let ((shown (elph-test-modules-view-text))
          (content (elph-infoview--section-content (elph-test-modules-section))))
      ;; Saving drops every cache and fetches again.
      (elph-infoview-lean--modules-saved)
      (should (elph-test-modules-run-timer (elph-test-modules-section)))
      (should (equal (elph-rpc-test-pending-methods)
                     '("$/lean/prepareModuleHierarchy")))
      (elph-test-modules-answer)
      (should (eq (elph-infoview--section-content (elph-test-modules-section))
                  content))
      (should (equal (elph-test-modules-view-text) shown)))))

(ert-deftest elph-infoview-modules-test-new-answer-keeps-expansion ()
  "A new hierarchy is rendered anew, expanded modules included."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")))
    ;; A restart forgets everything, the children included.
    (elph-infoview-lean--modules-reset (current-buffer))
    (elph-test-modules-fetch)
    (elph-test-modules-answer (vector (elph-test-import "Probe.Base")
                                      (elph-test-import "Probe.New")))
    (should (string-search "Imports:
  v Probe.Base
    loading…
  > Probe.New" (elph-test-modules-view-text)))
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Other")))
    (should (string-search "  v Probe.Base\n    > Probe.Other\n  > Probe.New"
                           (elph-test-modules-view-text)))))

(ert-deftest elph-infoview-modules-test-refresh-command ()
  "\\`g' fetches everything again, children of expanded modules included."
  (elph-test-with-modules-view
    (elph-test-modules-toggle "Probe.Base")
    (elph-rpc-test-answer "$/lean/moduleHierarchy/imports"
                          (vector (elph-test-import "Probe.Util")))
    (with-current-buffer (elph-infoview--view-buffer elph-test-view)
      (elph-infoview-refresh))
    (should (elph-test-modules-run-timer (elph-test-modules-section)))
    (elph-test-modules-answer)
    ;; The same hierarchy, rendered anew: the children are fetched.
    (should (string-search "  v Probe.Base\n    loading…"
                           (elph-test-modules-view-text)))
    (should (equal (elph-rpc-test-pending-methods)
                   '("$/lean/moduleHierarchy/imports")))))

(ert-deftest elph-infoview-modules-test-relocation ()
  "Coming from another buffer drops the cache; moving within it does not."
  (elph-test-with-modules-view
    (let ((cache (elph-infoview-lean--modules-cache)))
      (elph-infoview--relocate elph-test-view (current-buffer) (point-min))
      (should (eq (elph-infoview-lean--modules-state cache) 'ok))
      (with-temp-buffer
        (elph-infoview--relocate elph-test-view (current-buffer) (point)))
      (elph-infoview--relocate elph-test-view (current-buffer) (point))
      (should-not (elph-infoview-lean--modules-state cache))
      ;; Shallow: the children stay.
      (should (eq (elph-infoview-lean--modules-cache) cache)))))

(ert-deftest elph-infoview-modules-test-visibility ()
  "The following view appearing fetches its buffer's hierarchy again."
  (elph-test-with-modules
    (let ((elph-infoview--following nil)
          (refreshed nil))
      (elph-test-modules-request)
      (elph-test-modules-answer)
      (cl-letf (((symbol-function 'elph-infoview--live-p) (lambda (_) t))
                ((symbol-function 'elph-infoview--location-buffer)
                 (lambda (_) (current-buffer)))
                ((symbol-function 'elph-infoview-refresh-source)
                 (lambda (buffer name) (push (cons buffer name) refreshed))))
        (setq elph-infoview--following 'view)
        (elph-infoview-lean--modules-visibility nil)
        (should-not refreshed)
        (elph-infoview-lean--modules-visibility t))
      (should (equal refreshed (list (cons (current-buffer) 'lean-modules))))
      (should-not (elph-test-modules-request)))))

(ert-deftest elph-infoview-modules-test-header ()
  "The header ends with the last line of `module', `prelude' and imports."
  (with-temp-buffer
    (set-syntax-table elph-mode-syntax-table)
    (insert "/- Copyright -/\nmodule\n\n-- core\npublic import A\nmeta import B\nimport all C\nprivate import D\n\n/-! # Doc -/\nimport E\ndef x := 1\n")
    ;; Comments between the commands do not end the header.
    (goto-char (point-min))
    (search-forward "import E")
    (should (= (elph-infoview-lean--header-end) (point))))
  (with-temp-buffer
    (set-syntax-table elph-mode-syntax-table)
    (insert "def importable := 1\n")
    (should (= (elph-infoview-lean--header-end) (point-min)))))

(ert-deftest elph-infoview-modules-test-header-edit ()
  "Edits of the header refresh once Lean has processed the header again."
  (elph-test-with-modules
    (set-syntax-table elph-mode-syntax-table)
    (insert "import A\n\nimport C\n\ndef x := 1\n")
    (dolist (hook '(before-change-functions after-change-functions))
      (add-hook hook #'elph-infoview-lean--modules-edited nil t))
    (elph-test-modules-request)
    (elph-test-modules-answer)
    (setq elph-infoview-lean--modules-await nil)
    (let ((refreshed 0)
          (frontier nil))
      (cl-letf (((symbol-function 'elph-infoview-refresh-source)
                 (lambda (_buffer name)
                   (when (eq name 'lean-modules) (cl-incf refreshed))))
                ((symbol-function 'elph-progress-frontier)
                 (lambda (&rest _) frontier)))
        ;; Edits after the header do nothing.
        (goto-char (point-max))
        (insert "def y := 2\n")
        (should-not elph-infoview-lean--modules-await)
        (goto-char (point-min))
        (end-of-line)
        (insert ".B")
        (should elph-infoview-lean--modules-await)
        ;; The cache is used until Lean has processed the header.
        (should (elph-test-modules-request))
        (setq frontier (point-min))
        (elph-infoview-lean--modules-progress (current-buffer))
        (should (= refreshed 0))
        (setq frontier (+ (elph-infoview-lean--header-end) 2))
        (elph-infoview-lean--modules-progress (current-buffer))
        (should (= refreshed 1))
        (should-not elph-infoview-lean--modules-await)
        (should-not (elph-test-modules-request))
        ;; Once only.
        (elph-infoview-lean--modules-progress (current-buffer))
        (should (= refreshed 1))
        ;; Deleting the last import, after which the header ends earlier.
        (goto-char (point-min))
        (search-forward "import C")
        (delete-region (line-beginning-position) (1+ (line-end-position)))
        (should (looking-at "\ndef x"))
        (should (< (elph-infoview-lean--header-end) (1- (point))))
        (should elph-infoview-lean--modules-await)))))

(ert-deftest elph-infoview-modules-test-restart ()
  "Restarting the file forgets the hierarchy and awaits the new header."
  (elph-test-with-modules
    (elph-test-modules-request)
    (elph-test-modules-answer)
    (setq elph-infoview-lean--modules-await nil)
    (run-hook-with-args 'elph-restart-file-functions (current-buffer))
    (should elph-infoview-lean--modules-await)
    (should-not (elph-test-modules-request))
    (should (member "$/lean/prepareModuleHierarchy"
                    (elph-rpc-test-pending-methods)))))

(ert-deftest elph-infoview-modules-test-saved-everywhere ()
  "Saving a Lean buffer drops the caches of every buffer."
  (elph-test-with-modules
    (elph-test-modules-request)
    (elph-test-modules-answer)
    (with-temp-buffer
      (elph-infoview-lean--modules-saved))
    (should-not (elph-test-modules-request))))

;;; elph-infoview-modules-test.el ends here
