;;; elph-infoview-lean.el --- Lean proof state in ELPH's info view  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Sources for `elph-infoview' that show Lean's proof state:
;;
;; - `lean-proof-status': whether Lean accomplished the goals of the
;;   declaration around point, or where it left goals unsolved, from
;;   the diagnostics it tags for this (`elph-proof-status'); see the
;;   section "Rendering the status of proofs";
;; - `lean-goal': the tactic state, from Lean's RPC procedure
;;   `Lean.Widget.getInteractiveGoals';
;; - `lean-term-goal': the expected type, from
;;   `Lean.Widget.getInteractiveTermGoal';
;; - `lean-messages': the diagnostics on the line of point, from
;;   `Lean.Widget.getInteractiveDiagnostics', with expandable traces
;;   (`elph-infoview-lean-toggle-trace').  The section is refreshed
;;   whenever the server publishes diagnostics for the buffer;
;; - `lean-hover': the full hover information, from LSP's
;;   `textDocument/hover', its markdown rendered by a markdown mode,
;;   and where the name at point is defined, from
;;   `textDocument/definition';
;; - `lean-modules': the modules that the file imports and those that
;;   import it, each expandable in turn, from Lean's module hierarchy
;;   requests; it does not depend on point and is cached per buffer,
;;   see the section "The module hierarchy".
;;
;; - `lean-subexpr': the term hovered over, or at point, in the view
;;   itself, from `Lean.Widget.InteractiveDiagnostics.infoToInteractive';
;;   see the section "The hovered term".
;;
;; In a view, `i' describes the subexpression at point of a goal,
;; expected type or message (its type and docstring) and `M-.' visits
;; its definition, through Lean's RPC procedures for VS Code's info
;; view; see the section "Information about a subexpression".
;;
;; Calls go through `elph-rpc', whose transport is Eglot
;; (`elph-eglot').  While `elph-infoview-mode' is on, ELPH's ElDoc goal
;; functions are disabled, so that ElDoc only shows the rest (hover,
;; signatures, diagnostics).  Hover is shown by ElDoc only while the
;; info view does not show it: Eglot's hover function in `eldoc-documentation-functions' is replaced by a
;; wrapper that calls it unless the following view, with a Hover
;; section, is visible (see `elph-infoview-lean-hover-shown-p').
;;
;; The goals are rendered from the server's structure, not from text:
;; each goal is its case label, its hypotheses and its target after the
;; goal prefix (`⊢', or `|' in `conv' mode).  The terms are the server's
;; pretty-printed text, with its line breaks and indentation, and with
;; the faces of goal diffs.  Every subexpression that the server tags
;; carries its `SubexprInfo' in the text property
;; `elph-infoview-lean-subexprs'; see `elph-infoview-lean-subexpr-at'.
;; The RPC references in a rendering are released when the section's
;; body is replaced or its view killed.

;;; Code:

(require 'cl-lib)
(require 'compile)
(require 'diff-mode)
(require 'eldoc)
(require 'seq)
(require 'subr-x)

(require 'xref)

(require 'elph)
(require 'elph-infoview)
(require 'elph-progress)
(require 'elph-proof-status)
(require 'elph-rpc)

(declare-function eglot-managed-p "eglot" ())
(declare-function eglot-hover-eldoc-function "eglot" (cb &rest _))
(declare-function elph-eglot-eldoc-fontify "elph-eglot" (string))
(declare-function elph-eglot-configure-when-managed "elph-eglot" ())
(declare-function elph-eglot-eldoc-goal "elph-eglot" (cb &rest _))
(declare-function elph-eglot-eldoc-term-goal "elph-eglot" (cb &rest _))

(defgroup elph-infoview-lean nil
  "Lean proof state in ELPH's info view."
  :group 'elph-infoview
  :prefix "elph-infoview-lean-")

(defcustom elph-infoview-lean-term-goal 'when-no-tactic-state
  "When to show the expected type (Lean's term goal).
`when-no-tactic-state' shows it only where there is no tactic state,
where it is not largely redundant; `always' shows it wherever Lean
reports one."
  :type '(choice (const :tag "Only where there is no tactic state"
                        when-no-tactic-state)
                 (const :tag "Always" always))
  :set (lambda (symbol value)
         (set-default symbol value)
         (when (fboundp 'elph-infoview-lean--define-sources)
           (elph-infoview-lean--define-sources)))
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-highlight-subexpr t
  "Whether to highlight the subexpression at point in an info view.
The innermost subexpression of a goal that the server tagged, which
is what hovering or jumping to a definition from there would be about,
is shown in the face `elph-infoview-lean-subexpr-highlight'."
  :type 'boolean
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-hover t
  "Whether the info view shows hover information in a Hover section.
If non-nil, the following view shows the full hover information at
point, from LSP's `textDocument/hover', and while it is visible ElDoc
does not show hover in the echo area; while it is not, ElDoc shows
hover as usual.  If nil, there is no Hover section and ElDoc always
shows hover.  The section is shown where the info view's sources
include `lean-hover', see `elph-infoview-sources-alist'."
  :type 'boolean
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-hover-definition t
  "Whether the Hover section says where the hovered name is defined.
If non-nil, the section also asks the server for the definition at
point (LSP's `textDocument/definition') and ends with a line giving
its file and line, which \\`RET' or a click visits.  This is the only
place the Hover section shows where a declaration of the current file
or a local variable comes from; for imported declarations, Lean's
hover already names the module."
  :type 'boolean
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-hover-markdown-mode 'auto
  "Major mode that renders the markdown of the Hover section.
If `auto', use `markdown-ts-view-mode' if it and the tree-sitter
grammars `markdown' and `markdown-inline' are available, else
`gfm-view-mode' if the markdown-mode package is installed, else show
the markdown as plain text without the fences of code blocks.  If one
of those two modes, use it if available, else plain text.  If nil,
always plain text.  Any other major mode is used as it is.  Either
way, ```lean code blocks are fontified by `elph-mode' if the Lean
grammar is installed."
  :type '(choice (const :tag "Best available" auto)
                 (const :tag "markdown-ts-view-mode" markdown-ts-view-mode)
                 (const :tag "gfm-view-mode (markdown-mode)" gfm-view-mode)
                 (const :tag "Plain text" nil)
                 (function :tag "Other major mode"))
  :group 'elph-infoview-lean)

;;;; Faces

(defface elph-infoview-lean-case
  '((t :inherit font-lock-keyword-face))
  "Face of the label `case NAME' of a goal."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-goal-prefix
  '((t :inherit font-lock-keyword-face :weight bold))
  "Face of the prefix of a goal's target, such as `⊢'."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-hyp-name
  '((t :inherit font-lock-variable-name-face))
  "Face of the names of a hypothesis."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-instance-name
  '((t :inherit font-lock-builtin-face :slant italic))
  "Face of the names of a hypothesis that is a type-class instance."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-type-name
  '((t :inherit font-lock-type-face))
  "Face of the names of a hypothesis that is a type."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-inserted
  '((t :inherit diff-added))
  "Face of a goal or hypothesis that the previous tactic state lacked.
It applies to the names of a hypothesis, and to the case label and the
prefix of a goal."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-removed
  '((t :inherit diff-removed))
  "Face of a goal or hypothesis that the next tactic state will lack.
It applies to the names of a hypothesis, and to the case label and the
prefix of a goal."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-was-changed
  '((t :inherit diff-refine-added))
  "Face of a subexpression that the last tactic changed."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-was-inserted
  '((t :inherit diff-refine-added))
  "Face of a subexpression that the last tactic inserted."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-was-deleted
  '((t :inherit diff-refine-added))
  "Face of a subexpression that the last tactic deleted."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-will-change
  '((t :inherit diff-refine-removed))
  "Face of a subexpression that the next tactic will change."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-will-insert
  '((t :inherit diff-refine-removed))
  "Face of a subexpression where the next tactic will insert something."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-will-delete
  '((t :inherit diff-refine-removed))
  "Face of a subexpression that the next tactic will delete."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-subexpr-highlight
  '((t :inherit highlight))
  "Face of the subexpression at point; see `elph-infoview-lean-highlight-subexpr'."
  :group 'elph-infoview-lean)

(defconst elph-infoview-lean-diff-faces
  '(("wasChanged" . elph-infoview-lean-was-changed)
    ("willChange" . elph-infoview-lean-will-change)
    ("wasInserted" . elph-infoview-lean-was-inserted)
    ("willInsert" . elph-infoview-lean-will-insert)
    ("wasDeleted" . elph-infoview-lean-was-deleted)
    ("willDelete" . elph-infoview-lean-will-delete))
  "Alist mapping the `diffStatus' of a subexpression to its face.")

;;;; Rendering

;; The text properties of a rendering:
;;
;; - `elph-infoview-lean-subexprs': on the text of each subexpression
;;   that the server tagged, the list of the `SubexprInfo's (JSON plists
;;   with `:info', an RPC reference, `:subexprPos' and `:diffStatus')
;;   of the subexpressions it is part of, innermost first.  Each plist
;;   is a distinct object, so the extent of a subexpression is where it
;;   is `memq' of the property.
;; - `elph-infoview-lean-hyp': on a hypothesis, its JSON plist.
;; - `elph-infoview-lean-goal': on a goal, its JSON plist (with `:ctx').
;; - `elph-infoview-lean-result': on the whole rendering, the
;;   `elph-rpc-result' that holds the references, for further calls with
;;   `elph-rpc-call-at'.

(defun elph-infoview-lean--true-p (value)
  "Return non-nil if VALUE, an optional JSON boolean, is true."
  (eq value t))

(defun elph-infoview-lean--insert-code (code)
  "Insert CODE, a Lean `TaggedText SubexprInfo' as JSON, at point.
The text is the server's, unchanged; see the commentary of this
section for the text properties."
  (cond
   ((stringp (plist-get code :text))
    (insert (plist-get code :text)))
   ((plist-member code :append)
    (mapc #'elph-infoview-lean--insert-code (plist-get code :append)))
   ((plist-member code :tag)
    (let* ((tag (plist-get code :tag))
           (info (aref tag 0))
           (beg (point)))
      (elph-infoview-lean--insert-code (aref tag 1))
      (let ((end (point))
            (pos beg))
        ;; Add INFO as the outermost subexpression of the text, whose
        ;; inner subexpressions were added by the recursive call.
        (while (< pos end)
          (let ((next (next-single-property-change
                       pos 'elph-infoview-lean-subexprs nil end)))
            (put-text-property pos next 'elph-infoview-lean-subexprs
                               (append (get-text-property
                                        pos 'elph-infoview-lean-subexprs)
                                       (list info)))
            (setq pos next)))
        ;; Called as the mouse moves over the text; see
        ;; `elph-infoview-lean--subexpr-help-echo'.
        (put-text-property beg end 'help-echo
                           #'elph-infoview-lean--subexpr-help-echo)
        (when-let* ((face (cdr (assoc (plist-get info :diffStatus)
                                      elph-infoview-lean-diff-faces))))
          ;; Append, so that the faces of inner subexpressions win.
          (add-face-text-property beg end face t)))))
   (t (error "Unknown TaggedText: %S" code))))

(defun elph-infoview-lean--diff-face (object)
  "Return the face of OBJECT, a goal or hypothesis, for its diff status."
  (cond ((elph-infoview-lean--true-p (plist-get object :isInserted))
         'elph-infoview-lean-inserted)
        ((elph-infoview-lean--true-p (plist-get object :isRemoved))
         'elph-infoview-lean-removed)))

(defun elph-infoview-lean--insert-hyp (hyp)
  "Insert HYP, a Lean `InteractiveHypothesisBundle' as JSON, at point."
  (let ((beg (point))
        (name-face (cond ((elph-infoview-lean--true-p
                           (plist-get hyp :isInstance))
                          'elph-infoview-lean-instance-name)
                         ((elph-infoview-lean--true-p (plist-get hyp :isType))
                          'elph-infoview-lean-type-name)
                         (t 'elph-infoview-lean-hyp-name)))
        (diff-face (elph-infoview-lean--diff-face hyp))
        ;; As the server's own `InteractiveGoalCore.pretty'.
        (names (cl-remove "[anonymous]" (append (plist-get hyp :names) nil)
                          :test #'equal)))
    (insert (mapconcat (lambda (name)
                         (propertize name 'face
                                     (if diff-face (list diff-face name-face)
                                       name-face)))
                       names " "))
    (insert (if names " : " ": "))
    (elph-infoview-lean--insert-code (plist-get hyp :type))
    (when-let* ((value (plist-get hyp :val)))
      (insert " := ")
      (elph-infoview-lean--insert-code value))
    (put-text-property beg (point) 'elph-infoview-lean-hyp hyp)))

(defun elph-infoview-lean--insert-goal (goal prefix)
  "Insert GOAL, a Lean interactive goal as JSON, at point.
PREFIX is the prefix of the target if GOAL has no `goalPrefix'."
  (let ((beg (point))
        (diff-face (elph-infoview-lean--diff-face goal)))
    (when-let* ((name (plist-get goal :userName)))
      (insert (propertize (concat "case " name)
                          'face (if diff-face
                                    (list diff-face 'elph-infoview-lean-case)
                                  'elph-infoview-lean-case))
              "\n"))
    (seq-doseq (hyp (plist-get goal :hyps))
      (elph-infoview-lean--insert-hyp hyp)
      (insert "\n"))
    (insert (propertize (or (plist-get goal :goalPrefix) prefix)
                        'face (if diff-face
                                  (list diff-face
                                        'elph-infoview-lean-goal-prefix)
                                'elph-infoview-lean-goal-prefix)))
    (elph-infoview-lean--insert-code (plist-get goal :type))
    (put-text-property beg (point) 'elph-infoview-lean-goal goal)))

(defun elph-infoview-lean-render-goals (goals &optional result)
  "Return GOALS, a list or vector of Lean interactive goals, as a string.
Goals are separated by a blank line.  RESULT, if non-nil, is the
`elph-rpc-result' they come from, recorded in the text."
  (with-temp-buffer
    (let ((first t))
      (seq-doseq (goal goals)
        (unless first (insert "\n\n"))
        (setq first nil)
        (elph-infoview-lean--insert-goal goal "⊢ ")))
    (when result
      (put-text-property (point-min) (point-max)
                         'elph-infoview-lean-result result))
    (buffer-string)))

(defun elph-infoview-lean--render-goals (result)
  "Render the goals of RESULT, from `getInteractiveGoals', or return nil."
  (when-let* ((goals (plist-get (elph-rpc-result-value result) :goals))
              ((not (seq-empty-p goals))))
    (elph-infoview-lean-render-goals goals result)))

(defun elph-infoview-lean--render-term-goal (result)
  "Render the goal of RESULT, from `getInteractiveTermGoal', or return nil."
  (when-let* ((goal (elph-rpc-result-value result)))
    (elph-infoview-lean-render-goals (list goal) result)))

;;;; Rendering messages

;; Lean's messages are `TaggedText MsgEmbed's: text with embedded
;; expressions, goals, widgets and traces, each in a tag whose own
;; text is empty.  Expressions and goals are rendered as above;
;; widgets as their fallback text `alt'; traces as a heading
;;
;;   ▶ [Meta.synthInstance] ✅️ Inhabited Nat
;;
;; on a line of its own, at the column the server laid it out for (its
;; `indent'), followed, while expanded, by its children, each on a new
;; line two columns further in.  The server's layout of the text is
;; kept as it is.
;;
;; The text properties of a rendered message, besides those of
;; expressions and goals:
;;
;; - `elph-infoview-lean-diagnostic': on each diagnostic, its JSON plist.
;; - `elph-infoview-lean-trace': on the heading of a trace (from the
;;   beginning of its line), the trace's JSON plist.  Each trace is a
;;   distinct object, which identifies it.
;; - `elph-infoview-lean-trace-children': on the children of expanded
;;   traces, starting with the newline after the heading, the list of
;;   the traces they belong to, innermost first.  Collapsing a trace
;;   deletes the text that has it in this list.
;; - `elph-infoview-lean-trace-indicator': t on the fold indicator.
;; - `elph-infoview-lean-trace-loading': on the placeholder shown while
;;   the children of a trace are fetched, the trace.

(defcustom elph-infoview-lean-trace-indicators nil
  "Strings marking collapsed and expanded nodes, or nil for the default.
The nodes are the traces of the Messages section and the modules of
the Module hierarchy section.
The value is (COLLAPSED . EXPANDED), two strings of the same width.
The default is (\"▶\" . \"▼\"), or (\">\" . \"v\") where these cannot
be displayed."
  :type '(choice (const :tag "Default" nil)
                 (cons (string :tag "Collapsed") (string :tag "Expanded")))
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-error
  '((t :inherit compilation-error))
  "Face of the severity of an error in the Messages section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-warning
  '((t :inherit compilation-warning))
  "Face of the severity of a warning in the Messages section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-information
  '((t :inherit compilation-info))
  "Face of the severity of an information in the Messages section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-hint
  '((t :inherit shadow))
  "Face of the severity of a hint in the Messages section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-message-position
  '((t :inherit compilation-line-number))
  "Face of the position of a message in the Messages section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-trace-class
  '((t :inherit font-lock-comment-face))
  "Face of the class of a trace, such as `[Meta.synthInstance]'."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-trace-indicator
  '((t :inherit font-lock-builtin-face))
  "Face of the fold indicator of a trace, or of a module."
  :group 'elph-infoview-lean)

(defconst elph-infoview-lean--severities
  '((1 "error" elph-infoview-lean-error)
    (2 "warning" elph-infoview-lean-warning)
    (3 "information" elph-infoview-lean-information)
    (4 "hint" elph-infoview-lean-hint))
  "LSP's diagnostic severities: (NUMBER LABEL FACE).")

(defvar-keymap elph-infoview-lean-trace-map
  :doc "Keymap on the headings of traces in an info view."
  "TAB" #'elph-infoview-lean-toggle-trace
  "RET" #'elph-infoview-lean-toggle-trace
  "<mouse-1>" #'elph-infoview-lean-toggle-trace)

(defun elph-infoview-lean--fold-indicator (expanded)
  "Return the fold indicator of a node, EXPANDED or not, without properties.
See `elph-infoview-lean-trace-indicators'."
  (let ((indicators (or elph-infoview-lean-trace-indicators
                        (if (and (char-displayable-p ?▶)
                                 (char-displayable-p ?▼))
                            '("▶" . "▼")
                          '(">" . "v")))))
    (if expanded (cdr indicators) (car indicators))))

(defun elph-infoview-lean--indicator (expanded)
  "Return the fold indicator of a trace, EXPANDED or not, as a string."
  (propertize (elph-infoview-lean--fold-indicator expanded)
              'face 'elph-infoview-lean-trace-indicator
              'elph-infoview-lean-trace-indicator t))

(defun elph-infoview-lean--trace-lazy-p (trace)
  "Return non-nil if the children of TRACE must be fetched."
  (plist-member (plist-get trace :children) :lazy))

(defun elph-infoview-lean--trace-leaf-p (trace)
  "Return non-nil if TRACE has no children."
  (let ((children (plist-get trace :children)))
    (and (not (plist-member children :lazy))
         (seq-empty-p (plist-get children :strict)))))

(defun elph-infoview-lean--insert-embed (embed)
  "Insert EMBED, a Lean `MsgEmbed' as JSON, at point."
  (cond
   ((plist-member embed :expr)
    (elph-infoview-lean--insert-code (plist-get embed :expr)))
   ((plist-member embed :goal)
    (elph-infoview-lean--insert-goal (plist-get embed :goal) "⊢ "))
   ((plist-member embed :widget)
    ;; The server's fallback for clients without widgets.
    (elph-infoview-lean--insert-message
     (plist-get (plist-get embed :widget) :alt)))
   ((plist-member embed :trace)
    (elph-infoview-lean--insert-trace (plist-get embed :trace)))
   (t (error "Unknown message embed: %S" embed))))

(defun elph-infoview-lean--insert-message (message)
  "Insert MESSAGE, a Lean `InteractiveMessage' as JSON, at point."
  (cond
   ((stringp (plist-get message :text))
    (insert (plist-get message :text)))
   ((plist-member message :append)
    (seq-doseq (part (plist-get message :append))
      (elph-infoview-lean--insert-message part)))
   ((plist-member message :tag)
    ;; The tag's own text is empty.
    (elph-infoview-lean--insert-embed (aref (plist-get message :tag) 0)))
   (t (error "Unknown message: %S" message))))

(defun elph-infoview-lean--add-to-list-property (beg end prop value)
  "Append VALUE to the list in property PROP of the text from BEG to END."
  (let ((pos beg))
    (while (< pos end)
      (let ((next (next-single-property-change pos prop nil end)))
        (put-text-property pos next prop
                           (append (get-text-property pos prop) (list value)))
        (setq pos next)))))

(defun elph-infoview-lean--insert-trace (trace)
  "Insert TRACE, the JSON plist of a trace embed, at point.
Its heading goes on a line of its own, at the column of its `indent';
its children follow if it is expanded, which it is unless `collapsed'
or its children must be fetched."
  (let ((indent (or (plist-get trace :indent) 0))
        (expanded (not (or (elph-infoview-lean--true-p
                            (plist-get trace :collapsed))
                           (elph-infoview-lean--trace-lazy-p trace))))
        (leaf (elph-infoview-lean--trace-leaf-p trace)))
    ;; Traces are not separated by newlines: the server leaves it to
    ;; clients to put each on a line of its own.
    (unless (save-excursion (skip-chars-backward " ") (bolp))
      (insert "\n"))
    (insert (make-string (max 0 (- indent (current-column))) ?\s))
    (let ((beg (line-beginning-position)))
      (insert (if leaf
                  (make-string (string-width (elph-infoview-lean--indicator
                                              nil))
                               ?\s)
                (elph-infoview-lean--indicator expanded))
              " "
              (propertize (format "[%s]" (plist-get trace :cls))
                          'face 'elph-infoview-lean-trace-class)
              " ")
      (elph-infoview-lean--insert-message (plist-get trace :msg))
      (put-text-property beg (point) 'elph-infoview-lean-trace trace)
      (unless leaf
        (add-text-properties beg (point)
                             (list 'keymap elph-infoview-lean-trace-map
                                   'mouse-face 'highlight
                                   'help-echo "mouse-1, RET, TAB: \
expand or collapse this trace"))))
    (when (and expanded (not leaf))
      (elph-infoview-lean--insert-trace-children
       trace (plist-get (plist-get trace :children) :strict)))))

(defun elph-infoview-lean--insert-trace-children (trace children)
  "Insert CHILDREN, a sequence of messages, as the children of TRACE.
Each goes on a new line, two columns further in than TRACE."
  (let ((beg (point))
        (indent (+ 2 (or (plist-get trace :indent) 0))))
    (seq-doseq (child children)
      (insert "\n" (make-string indent ?\s))
      (elph-infoview-lean--insert-message child))
    (elph-infoview-lean--add-to-list-property
     beg (point) 'elph-infoview-lean-trace-children trace)))

(defun elph-infoview-lean--severity (diagnostic)
  "Return (LABEL FACE) for the severity of DIAGNOSTIC."
  (or (cdr (assq (plist-get diagnostic :severity)
                 elph-infoview-lean--severities))
      (list "message" nil)))

(defun elph-infoview-lean--insert-diagnostic (diagnostic)
  "Insert DIAGNOSTIC, a Lean `InteractiveDiagnostic' as JSON, at point.
A header line with its position (1-based line and column, the column
counting UTF-16 code units as LSP does) and severity is followed by the
message."
  (let ((beg (point))
        (start (plist-get (plist-get diagnostic :range) :start))
        (code (plist-get diagnostic :code)))
    (pcase-let ((`(,label ,face) (elph-infoview-lean--severity diagnostic)))
      (insert (propertize (format "%d:%d"
                                  (1+ (plist-get start :line))
                                  (1+ (plist-get start :character)))
                          'face 'elph-infoview-lean-message-position)
              ": "
              (propertize label 'face face)))
    (when (or (stringp code) (numberp code))
      (insert " " (propertize (format "[%s]" code) 'face 'shadow)))
    (insert "\n")
    (elph-infoview-lean--insert-message (plist-get diagnostic :message))
    (put-text-property beg (point) 'elph-infoview-lean-diagnostic diagnostic)))

(defun elph-infoview-lean-diagnostic-on-line-p (diagnostic line)
  "Return non-nil if DIAGNOSTIC concerns LINE, a 0-based line number.
That is, if its `fullRange' (or else its `range') starts on LINE, or
starts before and ends after LINE's beginning.  This is the filter of
the server's `getInteractiveDiagnostics' for a `lineRange' of LINE
alone: a diagnostic about several lines, such as `unsolved goals' of a
whole proof, is on each of them."
  (let* ((range (or (plist-get diagnostic :fullRange)
                    (plist-get diagnostic :range)))
         (first (plist-get (plist-get range :start) :line))
         (end (plist-get range :end))
         (last (if (eql (plist-get end :character) 0)
                   (1- (plist-get end :line))
                 (plist-get end :line))))
    (or (= first line)
        (and (< first line) (<= line last)))))

(defun elph-infoview-lean-render-messages (diagnostics &optional result)
  "Return DIAGNOSTICS, a sequence of interactive diagnostics, as a string.
They are sorted by position and separated by blank lines.  RESULT, if
non-nil, is the `elph-rpc-result' they come from, recorded in the
text."
  (let ((diagnostics
         (sort (append diagnostics nil)
               :key (lambda (diagnostic)
                      (let ((start (plist-get (plist-get diagnostic :range)
                                              :start)))
                        (list (plist-get start :line)
                              (plist-get start :character)
                              (or (plist-get diagnostic :severity) 0)))))))
    (with-temp-buffer
      (let ((first t))
        (dolist (diagnostic diagnostics)
          (unless first (insert "\n\n"))
          (setq first nil)
          (elph-infoview-lean--insert-diagnostic diagnostic)))
      (when result
        (put-text-property (point-min) (point-max)
                           'elph-infoview-lean-result result))
      (buffer-string))))

(defun elph-infoview-lean--render-diagnostics (result)
  "Render the diagnostics of RESULT on its line, or return nil.
RESULT is from `getInteractiveDiagnostics', called at a position
whose line it is about.  Silent diagnostics, such as \"Goals
accomplished!\", are left out; the Proof section shows those."
  (let* ((line (plist-get (plist-get (elph-rpc-result-params result)
                                     :position)
                          :line))
         (diagnostics (seq-filter
                       (lambda (diagnostic)
                         (and (not (elph-proof-status-silent-p diagnostic))
                              (elph-infoview-lean-diagnostic-on-line-p
                               diagnostic line)))
                       (elph-rpc-result-value result))))
    (when diagnostics
      (elph-infoview-lean-render-messages diagnostics result))))

;;;; Rendering hover

;; The contents of an LSP Hover are a MarkupContent ({kind, value},
;; markdown or plaintext), a MarkedString (a markdown string, or
;; {language, value}), or an array of MarkedStrings.  Lean sends
;; markdown: the signature in a ```lean code block, then the docstring.
;; Markdown is rendered by a markdown major mode, see
;; `elph-infoview-lean-hover-markdown-mode': `markdown-ts-view-mode'
;; (built into Emacs 31) if its grammars are installed, else
;; `gfm-view-mode' of the markdown-mode package, else the plain
;; fallback `elph-infoview-lean-format-hover-plain'.  The modes fontify
;; ```lean blocks with `elph-mode' if the Lean grammar is installed;
;; the fallback does so with ELPH's font-lock rules.  Only the visible
;; text is kept, so hidden markup such as fences is not copied along.

(defun elph-infoview-lean--hover-empty-p (contents)
  "Return non-nil if CONTENTS, those of an LSP Hover, show nothing."
  (cond ((stringp contents) (string-blank-p contents))
        ((vectorp contents)
         (seq-every-p #'elph-infoview-lean--hover-empty-p contents))
        ((and (consp contents) (keywordp (car contents)))
         (let ((value (plist-get contents :value)))
           (or (not (stringp value)) (string-blank-p value))))
        (t t)))

(defconst elph-infoview-lean--code-block-regexp
  (rx bol "```" (* blank) (group (* (not (any "`\n")))) "\n"
      (group (*? (* nonl) "\n"))
      "```" (* blank) eol)
  "Regexp matching a fenced code block: group 1 is its language, group 2
its code with the final newline.")

(defun elph-infoview-lean--fontify-lean (code)
  "Return CODE, a string of Lean, fontified by ELPH if possible."
  (if (fboundp 'elph-eglot-eldoc-fontify)
      (elph-eglot-eldoc-fontify code)
    code))

(defun elph-infoview-lean--code-blocks (string &optional strip)
  "Return STRING with the code of its ```lean blocks fontified.
The faces of ELPH's font-lock rules are added before those already
there, such as markdown's.  The fences may be invisible, as Eglot's
formatter leaves them.  If STRIP, remove the fences of every code
block, leaving their code."
  (let ((string (copy-sequence string))
        (start 0)
        (parts nil))
    (while (string-match elph-infoview-lean--code-block-regexp string start)
      (let* ((beg (match-beginning 0))
             (end (match-end 0))
             (code-beg (match-beginning 2))
             (code-end (max code-beg (1- (match-end 2))))
             (lang (downcase (string-trim (match-string 1 string)))))
        (when (and (member lang '("lean" "lean4")) (< code-beg code-end))
          (let ((fontified (elph-infoview-lean--fontify-lean
                            (substring-no-properties string code-beg
                                                     code-end)))
                (pos 0))
            (while (< pos (length fontified))
              (let ((next (next-single-property-change pos 'face fontified
                                                       (length fontified)))
                    (face (get-text-property pos 'face fontified)))
                (when face
                  (add-face-text-property (+ code-beg pos) (+ code-beg next)
                                          face nil string))
                (setq pos next)))))
        (when strip
          (push (substring string start beg) parts)
          (push (substring string code-beg code-end) parts))
        (setq start end)))
    (if strip
        (apply #'concat (nreverse (cons (substring string start) parts)))
      string)))

(defun elph-infoview-lean--format-markup-plain (markup)
  "Return MARKUP, an LSP MarkupContent or MarkedString, as plain text.
Markdown is shown as it is, but for the fences of code blocks."
  (cond
   ((stringp markup) (elph-infoview-lean--code-blocks markup t))
   ((plist-get markup :language)
    (elph-infoview-lean--code-blocks
     (format "```%s\n%s\n```" (plist-get markup :language)
             (or (plist-get markup :value) ""))
     t))
   ((equal (plist-get markup :kind) "plaintext")
    (or (plist-get markup :value) ""))
   (t (elph-infoview-lean--code-blocks (or (plist-get markup :value) "") t))))

(defun elph-infoview-lean-format-hover-plain (contents)
  "Return CONTENTS, those of an LSP Hover, as plain text.
This is the fallback of `elph-infoview-lean-format-hover' without
Eglot's formatter: the server's text, line breaks included, without
the fences of code blocks, the code of ```lean blocks fontified."
  (mapconcat #'elph-infoview-lean--format-markup-plain
             (if (vectorp contents) contents (list contents))
             "\n"))

(defun elph-infoview-lean--markdown-ts-available-p ()
  "Return non-nil if `markdown-ts-view-mode' and its grammars are available."
  (and (require 'markdown-ts-mode nil t)
       (fboundp 'markdown-ts-view-mode)
       (treesit-available-p)
       (treesit-ready-p 'markdown t)
       (treesit-ready-p 'markdown-inline t)))

(defun elph-infoview-lean--markdown-mode-available-p ()
  "Return non-nil if `gfm-view-mode' of the markdown-mode package is available."
  (and (require 'markdown-mode nil t)
       (fboundp 'gfm-view-mode)))

(defun elph-infoview-lean--hover-markdown-mode ()
  "Return the major mode to render hover markdown with, or nil for none.
See `elph-infoview-lean-hover-markdown-mode'."
  (pcase elph-infoview-lean-hover-markdown-mode
    ('auto (cond ((elph-infoview-lean--markdown-ts-available-p)
                  'markdown-ts-view-mode)
                 ((elph-infoview-lean--markdown-mode-available-p)
                  'gfm-view-mode)))
    ('markdown-ts-view-mode (and (elph-infoview-lean--markdown-ts-available-p)
                                 'markdown-ts-view-mode))
    ('gfm-view-mode (and (elph-infoview-lean--markdown-mode-available-p)
                         'gfm-view-mode))
    ((and (pred functionp) mode) mode)))

(defun elph-infoview-lean--lean-code-mode ()
  "Return the mode for fontifying ```lean blocks in markdown, or nil.
That is `elph-mode', unless the Lean grammar is not installed, in
which case the markdown mode's own choice is left alone."
  (and (fboundp 'elph-mode)
       (treesit-available-p)
       (treesit-ready-p elph-language t)
       'elph-mode))

(defvar markdown-ts-code-block-modes)
(defvar markdown-code-lang-modes)
(defvar markdown-fontify-code-blocks-natively)

(defun elph-infoview-lean--visible-string ()
  "Return the text of the current buffer that is not invisible.
Keep its faces and display properties, but none that only make sense
in the current buffer, such as keymaps."
  (let ((pos (point-min))
        (parts nil))
    (while (< pos (point-max))
      (let ((next (next-single-char-property-change pos 'invisible nil
                                                    (point-max))))
        (unless (invisible-p pos)
          (push (buffer-substring pos next) parts))
        (setq pos next)))
    (let ((string (apply #'concat (nreverse parts))))
      (remove-list-of-text-properties
       0 (length string)
       '(invisible keymap local-map mouse-face help-echo follow-link
         fontified font-lock-multiline)
       string)
      string)))

(defun elph-infoview-lean--render-markdown (markdown mode)
  "Return MARKDOWN, a string, rendered by the major mode MODE.
Fenced ```lean blocks are fontified by `elph-mode' if possible.
Return nil if MODE fails."
  (let ((lean-mode (elph-infoview-lean--lean-code-mode)))
    (condition-case nil
        (with-temp-buffer
          (insert markdown)
          (let ((inhibit-message t)
                (message-log-max nil)
                (markdown-ts-code-block-modes
                 (append (and lean-mode `((lean ,lean-mode) (lean4 ,lean-mode)))
                         (bound-and-true-p markdown-ts-code-block-modes)))
                (markdown-code-lang-modes
                 (append (and lean-mode `(("lean" . ,lean-mode)
                                          ("lean4" . ,lean-mode)))
                         (bound-and-true-p markdown-code-lang-modes)))
                (markdown-fontify-code-blocks-natively t))
            (delay-mode-hooks (funcall mode))
            ;; Skip the user's mode hooks, but not the mode's own
            ;; `:after-hook', which `delay-mode-hooks' also defers:
            ;; `markdown-ts-view-mode' enables its markup hiding there.
            (dolist (fun (prog1 (nreverse delayed-after-hook-functions)
                           (setq delayed-after-hook-functions nil)))
              (funcall fun))
            (font-lock-ensure)
            (elph-infoview-lean--visible-string)))
      (error nil))))

(defun elph-infoview-lean--format-markup (markup mode)
  "Return MARKUP, an LSP MarkupContent or MarkedString, as a string.
Render markdown with MODE, a major mode, or as plain text if MODE is
nil or fails.  Plaintext is shown as it is."
  (let ((markdown (cond ((stringp markup) markup)
                        ((plist-get markup :language)
                         (format "```%s\n%s\n```"
                                 (plist-get markup :language)
                                 (or (plist-get markup :value) "")))
                        ((equal (plist-get markup :kind) "plaintext") nil)
                        (t (or (plist-get markup :value) "")))))
    (or (and markdown mode (stringp markdown)
             (elph-infoview-lean--render-markdown markdown mode))
        (elph-infoview-lean--format-markup-plain markup))))

(defun elph-infoview-lean-format-hover (contents)
  "Return CONTENTS, those of an LSP Hover, as a string, or nil if empty.
Markdown is rendered with the mode chosen by
`elph-infoview-lean-hover-markdown-mode', or else as by
`elph-infoview-lean-format-hover-plain', in full, with the server's
line breaks."
  (unless (elph-infoview-lean--hover-empty-p contents)
    (let* ((mode (elph-infoview-lean--hover-markdown-mode))
           (text (string-trim
                  (mapconcat (lambda (markup)
                               (elph-infoview-lean--format-markup markup mode))
                             (if (vectorp contents) contents (list contents))
                             "\n"))))
      (unless (string-empty-p text) text))))

(defun elph-infoview-lean--render-hover (payload)
  "Render PAYLOAD of the Hover section, or return nil.
PAYLOAD is (:hover HOVER :definition DEFINITION): the results of
`textDocument/hover' and `textDocument/definition' at the location.
The definition is shown, after the hover, only along with it."
  (let ((hover (plist-get payload :hover)))
    (when-let* (((and hover (listp hover)))
                (text (elph-infoview-lean-format-hover
                       (plist-get hover :contents))))
      (if-let* ((location (elph-infoview-lean--first-location
                           (plist-get payload :definition))))
          (concat text "\n\n" (elph-infoview-lean--location-line location))
        text))))

(defun elph-infoview-lean--hover-key (payload)
  "Return what identifies the rendering of PAYLOAD of the Hover section."
  (list (plist-get (plist-get payload :hover) :contents)
        (elph-infoview-lean--first-location (plist-get payload :definition))))

;;;; Locations

;; Where a name is defined comes from LSP's `textDocument/definition'
;; for the Hover section and from Lean's `Lean.Widget.getGoToLocation'
;; for the subexpressions of goals and messages; both answer with LSP
;; Locations or LocationLinks.  A location is kept as (FILE POSITION),
;; POSITION being an LSP Position, whose character counts UTF-16 code
;; units.

(defun elph-infoview-lean--location (location)
  "Return (FILE POSITION) for LOCATION, an LSP Location or LocationLink.
Return nil if it is not in a file."
  (when (and location (listp location))
    (let ((uri (or (plist-get location :targetUri)
                   (plist-get location :uri)))
          (range (or (plist-get location :targetSelectionRange)
                     (plist-get location :targetRange)
                     (plist-get location :range))))
      (when-let* ((file (elph-rpc-uri-to-file uri)))
        (list file (or (plist-get range :start) '(:line 0 :character 0)))))))

(defun elph-infoview-lean--first-location (locations)
  "Return the first location of LOCATIONS as (FILE POSITION), or nil.
LOCATIONS is a Location, or a sequence of Locations or LocationLinks,
as LSP's `textDocument/definition' answers."
  (cond ((vectorp locations)
         (seq-some #'elph-infoview-lean--location locations))
        ((and (consp locations) (keywordp (car locations)))
         (elph-infoview-lean--location locations))))

(defun elph-infoview-lean--describe-location (location)
  "Return LOCATION, (FILE POSITION), as FILE:LINE, LINE counting from 1."
  (format "%s:%d" (abbreviate-file-name (car location))
          (1+ (or (plist-get (cadr location) :line) 0))))

(defvar-keymap elph-infoview-lean-location-map
  :doc "Keymap on the locations shown in an info view."
  "RET" #'elph-infoview-lean-visit-location
  "<mouse-1>" #'elph-infoview-lean-visit-location
  "<mouse-2>" #'elph-infoview-lean-visit-location)

(defun elph-infoview-lean--location-line (location)
  "Return the line of the Hover section that shows LOCATION."
  (concat (propertize "Defined at " 'face 'shadow)
          (propertize (elph-infoview-lean--describe-location location)
                      'face 'link
                      'elph-infoview-lean-location location
                      'keymap elph-infoview-lean-location-map
                      'mouse-face 'highlight
                      'help-echo "mouse-1, RET: visit the definition")))

(defun elph-infoview-lean--goto-position (position)
  "Move point to POSITION, an LSP Position, in the current buffer.
Its character counts UTF-16 code units, as LSP's do by default."
  (goto-char (point-min))
  (forward-line (or (plist-get position :line) 0))
  (let ((units (or (plist-get position :character) 0)))
    (while (and (> units 0) (not (eolp)))
      (setq units (- units (if (> (char-after) #xFFFF) 2 1)))
      (forward-char 1))))

(defun elph-infoview-lean--main-window (view)
  "Return a window to visit a location in, from wherever this is called.
Side windows, such as the info view's, are not used: the selected
window is preferred, then that of the source buffer of VIEW (an info
view or nil), then any other."
  (let* ((source (and view (elph-infoview--location-buffer view)))
         (usable (lambda (window)
                   (and (window-live-p window)
                        (not (window-parameter window 'window-side))
                        (not (window-minibuffer-p window))
                        window))))
    (or (funcall usable (selected-window))
        (and source (funcall usable (get-buffer-window source)))
        (seq-find usable (window-list nil 'nomini))
        (selected-window))))

(defun elph-infoview-lean-visit (location &optional view)
  "Visit LOCATION, (FILE POSITION), outside the info view's windows.
The location that VIEW, the current buffer's info view by default,
shows (or point, outside a view) is pushed on the xref marker stack,
so that \\[xref-go-back] returns there."
  (let* ((view (or view elph-infoview--view))
         (marker (and view (elph-infoview--view-marker view)))
         (origin (if (and marker (marker-buffer marker))
                     (copy-marker marker)
                   (point-marker)))
         (buffer (find-file-noselect (car location))))
    (xref-push-marker-stack origin)
    (select-window (elph-infoview-lean--main-window view))
    (pop-to-buffer-same-window buffer)
    (elph-infoview-lean--goto-position (cadr location))))

(defun elph-infoview-lean-visit-location (&optional event)
  "Visit the location at point, or clicked on with a mouse EVENT."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (posn-set-point (event-end event)))
  (elph-infoview-lean-visit
   (or (get-text-property (point) 'elph-infoview-lean-location)
       (user-error "No location here"))))

;;;; Rendering the status of proofs

;; The Proof section tells whether Lean accepted the proofs of the
;; declaration around point, from the diagnostics that Lean tags for
;; this (see `elph-proof-status'): "Goals accomplished" once it has,
;; or each place where goals are left unsolved, which visits it.  It
;; needs no request: the published diagnostics are at hand.

(defface elph-infoview-lean-goals-accomplished
  '((t (:inherit success)))
  "Face for the mark of a declaration whose goals are all accomplished."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-unsolved-goals
  '((t (:inherit error)))
  "Face for the mark of goals that a proof leaves unsolved."
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-proof-status-marks '("✓" . "✗")
  "The marks of the Proof section, as (ACCOMPLISHED . UNSOLVED)."
  :type '(cons (string :tag "Goals accomplished")
               (string :tag "Unsolved goals"))
  :group 'elph-infoview-lean)

(defun elph-infoview-lean--count-goals (message)
  "Return the number of goals in MESSAGE, the text of `unsolved goals'.
Each goal has one target, after `⊢' (or `|' in `conv' mode) at the
beginning of a line.  Return nil if there is none to count."
  (when (stringp message)
    (let ((count 0) (start 0))
      (while (string-match "^[⊢|] " message start)
        (setq count (1+ count) start (match-end 0)))
      (and (> count 0) count))))

(defun elph-infoview-lean--proof-status-payload (entries)
  "Return the payload of the Proof section for ENTRIES, or nil.
ENTRIES are those of `elph-proof-status-at'.  The payload has no
markers, so that two can be compared: a list of plists (:kind KIND
:file FILE :position POSITION :count COUNT), POSITION being the LSP
position where the diagnostic starts and COUNT the number of goals left
unsolved there, or nil."
  (mapcar (lambda (entry)
            (let ((diagnostic (plist-get entry :diagnostic)))
              (list :kind (plist-get entry :kind)
                    :file (buffer-file-name (buffer-base-buffer))
                    :position (plist-get
                               (or (plist-get diagnostic :fullRange)
                                   (plist-get diagnostic :range))
                               :start)
                    :count (and (eq (plist-get entry :kind) 'unsolved)
                                (elph-infoview-lean--count-goals
                                 (plist-get diagnostic :message))))))
          entries))

(defun elph-infoview-lean--request-proof-status (done)
  "Call DONE at once with the status of the proofs around point."
  (funcall done 'ok (elph-infoview-lean--proof-status-payload
                     (elph-proof-status-at (point))))
  nil)

(defun elph-infoview-lean--unsolved-line (status)
  "Return the line of the Proof section for STATUS, unsolved goals."
  (let* ((position (plist-get status :position))
         (where (format "%d:%d" (1+ (plist-get position :line))
                        (1+ (plist-get position :character))))
         (count (plist-get status :count))
         (file (plist-get status :file)))
    (concat (propertize (cdr elph-infoview-lean-proof-status-marks)
                        'face 'elph-infoview-lean-unsolved-goals)
            " "
            (propertize (if (eql count 1) "1 unsolved goal"
                          (if count (format "%d unsolved goals" count)
                            "Unsolved goals"))
                        'face 'elph-infoview-lean-unsolved-goals)
            " at "
            (if file
                (propertize where
                            'face 'link
                            'elph-infoview-lean-location (list file position)
                            'keymap elph-infoview-lean-location-map
                            'mouse-face 'highlight
                            'help-echo "mouse-1, RET: visit the unsolved goals")
              (propertize where 'face 'elph-infoview-lean-message-position)))))

(defun elph-infoview-lean--render-proof-status (payload)
  "Render PAYLOAD, of `elph-infoview-lean--proof-status-payload', or nil.
Unsolved goals are listed, one line each; without them, a declaration
of which Lean accomplished the goals gets one line that says so."
  (let ((unsolved (seq-filter (lambda (status)
                                (eq (plist-get status :kind) 'unsolved))
                              payload)))
    (cond
     (unsolved
      (mapconcat #'elph-infoview-lean--unsolved-line unsolved "\n"))
     ((seq-some (lambda (status) (eq (plist-get status :kind) 'accomplished))
                payload)
      (concat (propertize (car elph-infoview-lean-proof-status-marks)
                          'face 'elph-infoview-lean-goals-accomplished)
              " "
              (propertize "Goals accomplished"
                          'face 'elph-infoview-lean-goals-accomplished))))))

;;;; Expanding and collapsing traces

(defvar elph-infoview-lean--lazy-children
  (make-hash-table :test #'eq :weakness 'key)
  "The fetched children of traces, by trace (a JSON plist).
A value is `pending' while they are fetched, then the
`elph-rpc-result' of `lazyTraceChildrenToInteractive', owned by the
result that holds the reference to the children.")

(defun elph-infoview-lean--trace-heading (&optional pos)
  "Return (TRACE BEG . END) for the heading of a trace at POS, or nil.
POS defaults to point; if there is no heading there, the first one
that starts on its line counts."
  (let* ((pos (or pos (point)))
         (pos (if (get-text-property pos 'elph-infoview-lean-trace) pos
                (save-excursion
                  (goto-char pos)
                  (text-property-not-all (line-beginning-position)
                                         (line-end-position)
                                         'elph-infoview-lean-trace nil)))))
    (when-let* ((pos pos)
                (trace (get-text-property pos 'elph-infoview-lean-trace)))
      (cons trace
            (cons (if (and (> pos (point-min))
                           (eq trace (get-text-property
                                      (1- pos) 'elph-infoview-lean-trace)))
                      (previous-single-property-change
                       pos 'elph-infoview-lean-trace nil (point-min))
                    pos)
                  (next-single-property-change
                   pos 'elph-infoview-lean-trace nil (point-max)))))))

(defun elph-infoview-lean--trace-children-end (trace pos)
  "Return the end of the children of TRACE that start at POS, or nil.
Nil means that TRACE is collapsed."
  (let ((prop 'elph-infoview-lean-trace-children)
        (end pos))
    (while (and (< end (point-max))
                (memq trace (get-text-property end prop)))
      (setq end (next-single-property-change end prop nil (point-max))))
    (and (> end pos) end)))

(defun elph-infoview-lean--set-indicator (beg end expanded)
  "Show the trace whose heading is BEG..END as EXPANDED or not."
  (when-let* ((pos (text-property-any beg end
                                      'elph-infoview-lean-trace-indicator t)))
    (let* ((next (next-single-property-change
                  pos 'elph-infoview-lean-trace-indicator nil end))
           (props (text-properties-at pos))
           (indicator (elph-infoview-lean--indicator expanded)))
      ;; Keep the properties of the heading, but not those of the view.
      (cl-loop for (prop value) on props by #'cddr
               unless (memq prop '(face elph-infoview-section))
               do (put-text-property 0 (length indicator) prop value
                                     indicator))
      (elph-infoview-replace-body-text pos next indicator))))

(defun elph-infoview-lean--children-text (trace children result outer)
  "Return CHILDREN of TRACE rendered for insertion after its heading.
RESULT is the `elph-rpc-result' holding their references.  OUTER is
the list of traces the heading of TRACE is a child of."
  (with-temp-buffer
    (elph-infoview-lean--insert-trace-children trace children)
    (dolist (outer outer)
      (elph-infoview-lean--add-to-list-property
       (point-min) (point-max) 'elph-infoview-lean-trace-children outer))
    (when result
      (put-text-property (point-min) (point-max)
                         'elph-infoview-lean-result result))
    (buffer-string)))

(defun elph-infoview-lean--trace-note (trace note face outer &optional loading)
  "Return NOTE as the provisional children of TRACE, in FACE.
OUTER is as for `elph-infoview-lean--children-text'.  If LOADING, mark
it as the placeholder of children being fetched."
  (let ((text (concat "\n"
                      (make-string (+ 2 (or (plist-get trace :indent) 0)) ?\s)
                      (propertize note 'face face))))
    (put-text-property 0 (length text) 'elph-infoview-lean-trace-children
                       (cons trace outer) text)
    (when loading
      (put-text-property 0 (length text) 'elph-infoview-lean-trace-loading
                         trace text))
    text))

(defun elph-infoview-lean--outer-traces (trace pos)
  "Return the traces that the heading of TRACE at POS is a child of."
  (remq trace (get-text-property pos 'elph-infoview-lean-trace-children)))

(defun elph-infoview-lean--fill-placeholders (trace function)
  "Replace the loading placeholders of TRACE in every view.
FUNCTION is called with the list of outer traces of a placeholder and
returns its replacement."
  (dolist (buffer (buffer-list))
    (when (and (buffer-live-p buffer)
               (eq (buffer-local-value 'major-mode buffer)
                   'elph-infoview-view-mode))
      (with-current-buffer buffer
        (let ((pos (point-min)))
          (while (setq pos (text-property-any
                            pos (point-max)
                            'elph-infoview-lean-trace-loading trace))
            (let ((end (next-single-property-change
                        pos 'elph-infoview-lean-trace-loading nil (point-max)))
                  (outer (cdr (memq trace (get-text-property
                                           pos
                                           'elph-infoview-lean-trace-children)))))
              (unless (elph-infoview-replace-body-text
                       pos end (funcall function outer))
                (setq pos end)))))))))

(defun elph-infoview-lean--fetch-children (trace parent)
  "Fetch the lazy children of TRACE, whose reference PARENT holds.
PARENT is a `elph-rpc-result'.  The children's result is owned by
PARENT, so its references are released along with PARENT's.  The
loading placeholders of TRACE are then replaced in every view."
  (puthash trace 'pending elph-infoview-lean--lazy-children)
  (elph-rpc-call-at
   parent "Lean.Widget.lazyTraceChildrenToInteractive"
   (plist-get (plist-get trace :children) :lazy)
   (lambda (status payload)
     (if (and (eq status 'ok) (elph-rpc-adopt parent payload))
         (progn
           (puthash trace payload elph-infoview-lean--lazy-children)
           (elph-infoview-lean--fill-placeholders
            trace
            (lambda (outer)
              (elph-infoview-lean--children-text
               trace (elph-rpc-result-value payload) payload outer))))
       ;; Failed, or PARENT was disposed of: the trace's section shows
       ;; another payload, and no view should still show the trace.
       (remhash trace elph-infoview-lean--lazy-children)
       (let ((note (if (eq status 'ok) "the trace is gone; refresh (g)"
                     (elph-infoview--error-note status payload))))
         (elph-infoview-lean--fill-placeholders
          trace
          (lambda (outer)
            (elph-infoview-lean--trace-note trace note 'error outer))))))))

(defun elph-infoview-lean-toggle-trace (&optional event)
  "Expand or collapse the trace whose heading is at point or on its line.
With a mouse EVENT, the trace clicked on.  Expanding a trace whose
children the server did not send fetches them; they are shown once
they arrive.  The rest of the view stays as it is."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (posn-set-point (event-end event)))
  (pcase-let* ((`(,trace ,beg . ,end)
                (or (elph-infoview-lean--trace-heading)
                    (user-error "No trace here")))
               (children-end (elph-infoview-lean--trace-children-end
                              trace end))
               (outer (elph-infoview-lean--outer-traces trace beg)))
    (cond
     ((elph-infoview-lean--trace-leaf-p trace)
      (message "This trace has no children"))
     (children-end
      (elph-infoview-replace-body-text end children-end "")
      (elph-infoview-lean--set-indicator beg end nil))
     (t
      (let* ((parent (get-text-property beg 'elph-infoview-lean-result))
             (fetched (gethash trace elph-infoview-lean--lazy-children))
             (text
              (cond
               ((not (elph-infoview-lean--trace-lazy-p trace))
                (elph-infoview-lean--children-text
                 trace (plist-get (plist-get trace :children) :strict)
                 parent outer))
               ((and (elph-rpc-result-p fetched)
                     (elph-rpc-result-live-p fetched))
                (elph-infoview-lean--children-text
                 trace (elph-rpc-result-value fetched) fetched outer))
               ((not (and parent (elph-rpc-result-live-p parent)))
                (elph-infoview-lean--trace-note
                 trace "the RPC session is closed; refresh (g)" 'error
                 outer))
               (t
                (unless (eq fetched 'pending)
                  (setq fetched nil))
                (elph-infoview-lean--trace-note
                 trace "loading…" 'elph-infoview-note outer t)))))
        (elph-infoview-replace-body-text end end text)
        (elph-infoview-lean--set-indicator beg end t)
        ;; Fetch only once the placeholder is in place.
        (when (and (elph-infoview-lean--trace-lazy-p trace)
                   (null fetched)
                   parent (elph-rpc-result-live-p parent))
          (elph-infoview-lean--fetch-children trace parent)))))))

(defun elph-infoview-lean-subexpr-at (&optional pos)
  "Return the innermost tagged subexpression at POS, or nil.
The value is a `SubexprInfo' as a JSON plist; the property
`elph-infoview-lean-result' at POS is the RPC result holding its
references.  POS defaults to point."
  (car (get-text-property (or pos (point)) 'elph-infoview-lean-subexprs)))

(defun elph-infoview-lean-subexpr-bounds (info &optional pos)
  "Return (BEG . END) of the subexpression INFO around POS, or nil.
INFO is as returned by `elph-infoview-lean-subexpr-at'."
  (let ((pos (or pos (point)))
        (prop 'elph-infoview-lean-subexprs))
    (when (memq info (get-text-property pos prop))
      (let ((beg pos) (end pos))
        (while (and (> beg (point-min))
                    (memq info (get-text-property (1- beg) prop)))
          (setq beg (previous-single-property-change beg prop nil
                                                     (point-min))))
        (while (and (< end (point-max))
                    (memq info (get-text-property end prop)))
          (setq end (next-single-property-change end prop nil (point-max))))
        (cons beg end)))))

;;;; Information about a subexpression

;; Every subexpression that the server tagged in a goal, an expected
;; type or a message carries an RPC reference to its elaboration info.
;; Two of Lean's procedures take it, as VS Code's info view uses them
;; when hovering over a subterm and on "Go to Definition":
;;
;; - `Lean.Widget.InteractiveDiagnostics.infoToInteractive' answers
;;   with an `InfoPopup': the subterm with its implicit arguments, its
;;   type and the docstring of its head constant, each optional;
;; - `Lean.Widget.getGoToLocation' answers with LSP LocationLinks to
;;   the definition, declaration or type of the subterm.

(defun elph-infoview-lean--subexpr-context (&optional pos)
  "Return (INFO . RESULT) for the subexpression at POS, or signal an error.
INFO is its `SubexprInfo', RESULT the live `elph-rpc-result' holding
its reference.  POS defaults to point."
  (let* ((pos (or pos (point)))
         (info (or (elph-infoview-lean-subexpr-at pos)
                   (user-error "No expression here")))
         (result (get-text-property pos 'elph-infoview-lean-result)))
    (unless (and result (elph-rpc-result-live-p result))
      (user-error "The RPC session is closed; refresh the view (g)"))
    (cons info result)))

(defun elph-infoview-lean--present-p (value)
  "Return non-nil if VALUE, an optional JSON value, is present."
  (and value (not (eq value :null)) (not (eq value :json-false))))

(defun elph-infoview-lean-format-info-popup (popup)
  "Return POPUP, a Lean `InfoPopup' as JSON, as a string, or nil.
The text is `EXPR : TYPE' (the type alone without the expression),
then the docstring, rendered as the Hover section's markdown."
  (let* ((expr (plist-get popup :exprExplicit))
         (type (plist-get popup :type))
         (doc (plist-get popup :doc))
         (code (with-temp-buffer
                 (when (elph-infoview-lean--present-p expr)
                   (elph-infoview-lean--insert-code expr))
                 (when (elph-infoview-lean--present-p type)
                   (unless (bobp) (insert " : "))
                   (elph-infoview-lean--insert-code type))
                 ;; The references are not kept along with the text.
                 (remove-list-of-text-properties
                  (point-min) (point-max)
                  '(elph-infoview-lean-subexprs help-echo))
                 (buffer-string)))
         (doc (and (stringp doc)
                   (elph-infoview-lean-format-hover
                    (list :kind "markdown" :value doc))))
         (text (string-join (delq nil (list (and (not (string-empty-p code))
                                                 code)
                                            doc))
                            "\n\n")))
    (unless (string-empty-p text) text)))

(defvar elph-infoview-lean--subexpr-cancel nil
  "Canceller of the pending request about a subexpression, or nil.")

(defun elph-infoview-lean--subexpr-call (method params-fn done)
  "Call METHOD about the subexpression at point; DONE gets its value.
PARAMS-FN is a function of the subexpression's `SubexprInfo' that
returns the parameters.  A pending call of an earlier command is
cancelled.  DONE is called with the JSON value of the result, whose
references are released afterwards.  Failures are reported."
  (pcase-let ((`(,info . ,result) (elph-infoview-lean--subexpr-context)))
    (when elph-infoview-lean--subexpr-cancel
      (funcall elph-infoview-lean--subexpr-cancel))
    (setq elph-infoview-lean--subexpr-cancel
          (elph-rpc-call-at
           result method (funcall params-fn info)
           (lambda (status payload)
             (setq elph-infoview-lean--subexpr-cancel nil)
             (if (not (eq status 'ok))
                 (message "%s" (elph-infoview--error-note status payload))
               (unwind-protect
                   (funcall done (elph-rpc-result-value payload))
                 (elph-rpc-dispose payload))))))))

(defun elph-infoview-lean-describe-subexpr ()
  "Describe the subexpression at point in an info view.
Show it with its implicit arguments, its type and the docstring of
its head constant: in the echo area if that fits, else in the buffer
`*elph-subexpr*'.  The subexpression is the innermost one that Lean
tagged, which `elph-infoview-lean-highlight-subexpr' highlights."
  (interactive)
  (elph-infoview-lean--subexpr-call
   "Lean.Widget.InteractiveDiagnostics.infoToInteractive"
   (lambda (info) (plist-get info :info))
   (lambda (popup)
     (if-let* ((text (elph-infoview-lean-format-info-popup popup)))
         (display-message-or-buffer text "*elph-subexpr*")
       (message "No information about this expression")))))

(defun elph-infoview-lean-goto-subexpr (&optional kind)
  "Visit the definition of the subexpression at point in an info view.
KIND is \"definition\" (the default), \"declaration\" or \"type\"; with
a prefix argument, interactively, the definition of its type.  The
location the view shows is pushed on the xref marker stack, so that
\\[xref-go-back] returns there."
  (interactive (list (if current-prefix-arg "type" "definition")))
  (let ((kind (or kind "definition")))
    (elph-infoview-lean--subexpr-call
     "Lean.Widget.getGoToLocation"
     (lambda (info) (list :kind kind :info (plist-get info :info)))
     (let ((view elph-infoview--view))
       (lambda (locations)
         (if-let* ((location (elph-infoview-lean--first-location locations)))
             (elph-infoview-lean-visit location view)
           (message "No %s found" (if (equal kind "type") "type definition"
                                    kind))))))))

(keymap-set elph-infoview-view-mode-map "i"
            #'elph-infoview-lean-describe-subexpr)
(keymap-set elph-infoview-view-mode-map "M-."
            #'elph-infoview-lean-goto-subexpr)

;;;; Highlighting the subexpression at point

(defvar-local elph-infoview-lean--highlight nil
  "Overlay of the highlighted subexpression in an info view, or nil.")

(defun elph-infoview-lean--highlight-at-point ()
  "Highlight the innermost subexpression at point in an info view."
  (elph-infoview-lean--highlight-at (point)))

(defun elph-infoview-lean--highlight-at (pos)
  "Highlight the innermost subexpression at POS in an info view."
  (let ((bounds (and elph-infoview-lean-highlight-subexpr
                     (when-let* ((info (elph-infoview-lean-subexpr-at pos)))
                       (elph-infoview-lean-subexpr-bounds info pos)))))
    (cond
     ((null bounds)
      (when elph-infoview-lean--highlight
        (delete-overlay elph-infoview-lean--highlight)))
     (elph-infoview-lean--highlight
      (move-overlay elph-infoview-lean--highlight (car bounds) (cdr bounds)))
     (t
      (setq elph-infoview-lean--highlight
            (make-overlay (car bounds) (cdr bounds) nil t nil))
      (overlay-put elph-infoview-lean--highlight
                   'face 'elph-infoview-lean-subexpr-highlight)))))

(defun elph-infoview-lean--view-setup ()
  "Set up the highlighting and selection of subexpressions in a view."
  (add-hook 'post-command-hook #'elph-infoview-lean--highlight-at-point nil t)
  (add-hook 'post-command-hook #'elph-infoview-lean--select-at-point nil t))

;;;; The hovered term

;; The section `lean-subexpr' describes the subexpression *selected*
;; in its view, as `elph-infoview-lean-describe-subexpr' does: the one
;; at point after each command in the view, and the one the mouse
;; hovers over in the sections above it, such as the tactic state (see
;; `elph-infoview-lean-select-subexpr-by').  Hovering is noticed
;; through the `help-echo' of tagged text, a function that Emacs calls
;; as the mouse moves and that shows no help.  The
;; selection is kept when point or the mouse leaves the expressions,
;; so that the section can be read, and dropped when the view moves
;; to a new location; once the rendering it comes from is replaced,
;; its references are released and the section disappears at its
;; next query.

(defcustom elph-infoview-lean-select-subexpr-by '(point mouse)
  "What selects the term that the Hovered term section describes.
A list of `point', for the subexpression at point after each command
in an info view, and `mouse', for the subexpression the mouse hovers
over in the sections above the Hovered term section, that is, the
tactic state.  The section is shown where the info view's sources include
`lean-subexpr', see `elph-infoview-sources-alist'."
  :type '(set (const :tag "Point" point) (const :tag "Mouse" mouse))
  :group 'elph-infoview-lean)

(defvar-local elph-infoview-lean--selected nil
  "In a view, the selected subexpression: (INFO . RESULT), or nil.
INFO is its `SubexprInfo', RESULT the `elph-rpc-result' holding it.")

(defun elph-infoview-lean-select-subexpr (pos)
  "Select the subexpression at POS of the current view, if any.
The Hovered term section is then queried about it; selecting the
selected subexpression again does nothing."
  (when-let* ((view elph-infoview--view)
              (info (elph-infoview-lean-subexpr-at pos))
              (result (get-text-property pos 'elph-infoview-lean-result))
              ((not (eq info (car elph-infoview-lean--selected)))))
    (setq elph-infoview-lean--selected (cons info result))
    (elph-infoview-refresh-view-source view 'lean-subexpr)))

(defun elph-infoview-lean--select-at-point ()
  "Select the subexpression at point, per `elph-infoview-lean-select-subexpr-by'."
  (when (memq 'point elph-infoview-lean-select-subexpr-by)
    (elph-infoview-lean-select-subexpr (point))))

(defun elph-infoview-lean--subexpr-help-echo (window _object pos)
  "Select the subexpression the mouse hovers over in WINDOW, at POS.
This is the `help-echo' of tagged text, which Emacs calls as the mouse
moves; it shows no help.  The selection, and the highlighting of the
subexpression, are done from a timer, not from redisplay."
  (when-let* (((memq 'mouse elph-infoview-lean-select-subexpr-by))
              ((window-live-p window))
              ((integer-or-marker-p pos))
              (buffer (window-buffer window))
              ((with-current-buffer buffer
                 (and elph-infoview--view
                      (<= (point-min) pos) (< pos (point-max))
                      (elph-infoview-lean--above-subexpr-section-p pos)
                      (not (eq (elph-infoview-lean-subexpr-at pos)
                               (car elph-infoview-lean--selected)))))))
    (run-with-timer 0 nil
                    (lambda ()
                      (when (buffer-live-p buffer)
                        (with-current-buffer buffer
                          (when (< pos (point-max))
                            (elph-infoview-lean--highlight-at pos)
                            (elph-infoview-lean-select-subexpr pos)))))))
  nil)

(defun elph-infoview-lean--above-subexpr-section-p (pos)
  "Return non-nil if POS is in a section placed above the Hovered term one.
Only those are selected by the mouse: the text of a section below moves
whenever the Hovered term section appears or changes size, and would
slide another term under the mouse, selecting it in turn."
  (when-let* ((name (get-text-property pos 'elph-infoview-section))
              (source (gethash name elph-infoview--sources)))
    (< (elph-infoview-source-order source)
       (elph-infoview-source-order (elph-infoview--source 'lean-subexpr)))))

(defun elph-infoview-lean--relocated (view)
  "Drop the selection of VIEW, which moved; meant for a hook."
  (with-current-buffer (elph-infoview--view-buffer view)
    (setq elph-infoview-lean--selected nil)))

(add-hook 'elph-infoview-relocate-functions #'elph-infoview-lean--relocated)

(defun elph-infoview-lean--request-subexpr (done)
  "Ask about the subexpression selected in the view being queried.
Call DONE with the `elph-rpc-result' of `infoToInteractive', or at
once with nil if nothing is selected or its references are gone."
  (let* ((view elph-infoview-request-view)
         (selected (and (elph-infoview--live-p view)
                        (buffer-local-value 'elph-infoview-lean--selected
                                            (elph-infoview--view-buffer
                                             view)))))
    (if (not (and selected (elph-rpc-result-live-p (cdr selected))))
        (progn (funcall done 'ok nil) nil)
      (elph-rpc-call-at (cdr selected)
                        "Lean.Widget.InteractiveDiagnostics.infoToInteractive"
                        (plist-get (car selected) :info) done))))

(defun elph-infoview-lean--render-subexpr (result)
  "Render RESULT, from `infoToInteractive', or return nil."
  (when result
    (elph-infoview-lean-format-info-popup (elph-rpc-result-value result))))

(add-hook 'elph-infoview-view-mode-hook #'elph-infoview-lean--view-setup)

;;;; The module hierarchy

;; The section `lean-modules' shows where the file stands among the
;; modules of its project: the modules it imports and those that import
;; it, as Lean's VS Code extension does in its "Module Hierarchy" view.
;; Three requests of Lean's (Data/Lsp/Extra.lean, answered by
;; Server/Watchdog.lean), which the server announces with the
;; experimental capability `moduleHierarchyProvider' (since Lean
;; 4.22), give it:
;;
;; - `$/lean/prepareModuleHierarchy', with the document, answers with
;;   its `LeanModule' {name, uri}, or null if the server has no worker
;;   for it;
;; - `$/lean/moduleHierarchy/imports' and `.../importedBy', with a
;;   module, answer with its direct imports, or the modules that
;;   directly import it, each a `LeanImport' {module, kind}, sorted by
;;   name.  The kind has `isPrivate', `isAll' and `metaKind': "nonMeta",
;;   "meta", or "full" for a module imported both with and without
;;   `meta'.  The server leaves out modules it finds no file for, so
;;   every module has a `uri'.
;;
;; Each module is a line of its own: a fold indicator, its name, which
;; visits its file (`elph-infoview-lean-location-map'), and the
;; modifiers of the import.  Expanding a module
;; (`elph-infoview-lean-toggle-module') lists its own imports, or its
;; own importers, below it, fetched on demand, so that the hierarchy
;; can be walked from the file in both directions.  The import graph
;; has no cycles, but a server that is out of date could report one: a
;; module that already is among those it was reached through does not
;; expand.  At most `elph-infoview-lean-modules-limit' modules are
;; listed under one, the rest behind a line that lists them on demand.
;;
;; The hierarchy does not depend on point, so the section does not ask
;; the server at each location: what it fetched is cached per buffer
;; (`elph-infoview-lean--modules'), and a request finds the answer
;; there.  The cache is dropped when the hierarchy may have changed:
;;
;; - when a view moves to the buffer from another, or the following
;;   view appears: another file may have changed meanwhile;
;; - when a Lean buffer is saved (every buffer's cache);
;; - when the file is restarted, or Eglot starts managing the buffer;
;; - once Lean has processed the header of the file after an edit of
;;   the header, or after the file was opened or restarted, as told by
;;   its progress (`elph-infoview-lean--modules-await'): the server
;;   learns a file's imports from its worker, when it has processed the
;;   header;
;; - when the user refreshes a view with `g'.
;;
;; Which modules are expanded is recorded in the source buffer, by
;; path from the file (`elph-infoview-lean--modules-expanded'), so it
;; survives the section being rendered anew, as when the view comes
;; back to the buffer: expanded modules are listed again with their
;; children, from the cache or fetched anew.  A response that renders
;; the same as the shown one leaves the section as it is, expanded
;; modules included; only `g' fetches the children of expanded
;; modules again.
;;
;; The text properties of the section:
;;
;; - `elph-infoview-lean-module-node': on the line of a module, from
;;   its indentation to its end, a plist (:buffer BUFFER :direction
;;   DIRECTION :module MODULE :depth DEPTH :path PATH :cycle CYCLE).
;;   BUFFER is the source buffer, DIRECTION `imports' or `imported-by',
;;   MODULE the `LeanModule', PATH the list of DIRECTION and the names
;;   of the modules from the file's down to this one.  Each line has a
;;   distinct plist, which identifies it.
;; - `elph-infoview-lean-module-children': on the children of expanded
;;   modules, starting with the newline after the module's line, the
;;   list of the modules they belong to, innermost first, as for traces.
;; - `elph-infoview-lean-module-indicator': t on the fold indicator.
;; - `elph-infoview-lean-module-loading': on the placeholder shown
;;   while the children of a module are fetched, the module's node.
;; - `elph-infoview-lean-module-more': on a line standing for the
;;   modules beyond `elph-infoview-lean-modules-limit', from its
;;   newline on, (BUFFER DIRECTION IMPORTS DEPTH PATH) for the rest.

(defcustom elph-infoview-lean-modules '(imports imported-by)
  "What the Module hierarchy section of the info view shows.
A list of `imports', for the modules that the buffer's file imports,
and `imported-by', for the modules that import it, in that order.
Either way, each module expands to its own imports, or importers, in
turn, and its name visits its file.  Nil means no section.

The section needs a server that offers Lean's module hierarchy
requests, Lean 4.22 or later.  It is shown where the info view's
sources include `lean-modules', see `elph-infoview-sources-alist'."
  :type '(set (const :tag "Imports" imports)
              (const :tag "Imported by" imported-by))
  :group 'elph-infoview-lean)

(defcustom elph-infoview-lean-modules-limit 50
  "Most modules listed under one in the Module hierarchy section.
Beyond it, a line \"… N more\" stands for the rest, which \\`RET' or a
click there lists.  Nil means no limit."
  :type '(choice (natnum :tag "At most")
                 (const :tag "No limit" nil))
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-module
  '((t :inherit font-lock-type-face))
  "Face of the name of a module that is not a link to its file.
That is the module of the buffer, at the top of the Module hierarchy
section, and a module whose file does not exist."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-module-heading
  '((t :inherit bold))
  "Face of \"Imports:\" and \"Imported by:\" in the Module hierarchy section."
  :group 'elph-infoview-lean)

(defface elph-infoview-lean-module-modifiers
  '((t :inherit font-lock-keyword-face))
  "Face of the modifiers of an import, such as `[private, meta]'."
  :group 'elph-infoview-lean)

(defconst elph-infoview-lean--module-directions
  '((imports "$/lean/moduleHierarchy/imports" :imports "Imports:")
    (imported-by "$/lean/moduleHierarchy/importedBy" :imported-by
                 "Imported by:"))
  "The directions of the module hierarchy: (DIRECTION METHOD KEY HEADING).
METHOD is the request that lists a module's neighbours that way, KEY
the property of the section's payload that holds the file's, HEADING
heads them in the section.")

(defun elph-infoview-lean--direction (direction)
  "Return (METHOD KEY HEADING) for DIRECTION of the module hierarchy."
  (or (cdr (assq direction elph-infoview-lean--module-directions))
      (error "Unknown direction of the module hierarchy: %S" direction)))

;;;;; The cache

(cl-defstruct (elph-infoview-lean--modules
               (:constructor elph-infoview-lean--make-modules)
               (:copier nil))
  "What the Module hierarchy section knows of one buffer's module.
`epoch' is the `elph-infoview-lean--modules-epoch' it is valid for.
`state' is nil while nothing is known, `pending' while the file's
module and its neighbours are being fetched, `ok' once `value' is the
section's payload, `error' once `value' is the error of the fetch.
`fetch', while pending, is (WAITERS), WAITERS being the functions to
call with the outcome.  `children' maps (DIRECTION . NAME) to the
imports of the module NAME that way, a vector, or to `pending' while
they are fetched."
  epoch state value fetch
  (children (make-hash-table :test #'equal)))

(defvar elph-infoview-lean--modules-epoch 0
  "Number of the generation of the caches of the Module hierarchy section.
Incrementing it drops every buffer's cache at once.")

(defvar-local elph-infoview-lean--modules nil
  "The `elph-infoview-lean--modules' of the buffer, or nil.")

(defvar-local elph-infoview-lean--modules-serial 0
  "Number of the explicit refreshes of the Module hierarchy in the buffer.
It is part of the section's payload, so that a refresh with \\`g'
renders the section anew, fetching the children of expanded modules
again.")

(defvar-local elph-infoview-lean--modules-expanded nil
  "Hash table of the paths of the expanded modules of the buffer, or nil.
See `elph-infoview-lean-module-node' in the commentary of the section
\"The module hierarchy\" for paths.")

(defvar-local elph-infoview-lean--modules-await t
  "Whether the module hierarchy is due once Lean has processed the header.
Set when the buffer is opened or restarted, or its header edited, and
cleared once a progress report of the server shows the header
processed; see `elph-infoview-lean--modules-progress'.")

(defun elph-infoview-lean--modules-cache (&optional buffer)
  "Return the cache of the Module hierarchy of BUFFER, creating it if needed.
BUFFER defaults to the current buffer."
  (with-current-buffer (or buffer (current-buffer))
    (let ((cache elph-infoview-lean--modules))
      (if (and cache (eql (elph-infoview-lean--modules-epoch cache)
                          elph-infoview-lean--modules-epoch))
          cache
        (setq elph-infoview-lean--modules
              (elph-infoview-lean--make-modules
               :epoch elph-infoview-lean--modules-epoch))))))

(defun elph-infoview-lean--modules-invalidate (buffer &optional deep)
  "Have the Module hierarchy of BUFFER fetched again at the next request.
If DEEP, forget the children of its modules too.  A fetch in flight
still answers the requests waiting for it, but is not cached."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (if deep
          (setq elph-infoview-lean--modules nil)
        (when-let* ((cache elph-infoview-lean--modules))
          (setf (elph-infoview-lean--modules-state cache) nil
                (elph-infoview-lean--modules-value cache) nil
                (elph-infoview-lean--modules-fetch cache) nil))))))

(defun elph-infoview-lean--modules-changed (buffer &optional deep)
  "Fetch the Module hierarchy of BUFFER again for the views located there.
DEEP is as for `elph-infoview-lean--modules-invalidate'.  The section
stays as it is until the answer arrives."
  (when (buffer-live-p buffer)
    (elph-infoview-lean--modules-invalidate buffer deep)
    (elph-infoview-refresh-source buffer 'lean-modules)))

(defun elph-infoview-lean--modules-supported-p ()
  "Return non-nil if the server of the current buffer has a module hierarchy.
That is, if it announces the capability `moduleHierarchyProvider', and
the LSP client does not ignore it."
  (and (elph-rpc-lsp-capability :experimental :moduleHierarchyProvider) t))

;;;;; Requesting

(defun elph-infoview-lean--modules-payload (buffer module serial groups results)
  "Return the payload of the Module hierarchy section.
It is (:buffer BUFFER :module MODULE :serial SERIAL :groups GROUPS
KEY IMPORTS...): for each direction of GROUPS, its KEY (see
`elph-infoview-lean--module-directions') and the imports of RESULTS
in the same order, a vector."
  (append (list :buffer buffer :module module :serial serial
                :groups groups)
          (cl-loop for direction in groups
                   for imports in results
                   append (list (nth 1 (elph-infoview-lean--direction
                                        direction))
                                (or imports [])))))

(defun elph-infoview-lean--fetch-modules (cache fetch)
  "Fetch the current buffer's module and its neighbours into CACHE.
FETCH is (WAITERS); each of WAITERS, a function as the DONE of a
source's `:request', is called with the outcome: `ok' and the
section's payload (nil if the server knows no module for the buffer),
or `error' and the error.  WAITERS may change until then.  The outcome
is recorded in CACHE, unless the cache was invalidated meanwhile."
  (let ((buffer (current-buffer))
        (groups (seq-filter (lambda (direction)
                              (memq direction elph-infoview-lean-modules))
                            (mapcar #'car
                                    elph-infoview-lean--module-directions)))
        (serial elph-infoview-lean--modules-serial))
    (setf (elph-infoview-lean--modules-state cache) 'pending
          (elph-infoview-lean--modules-fetch cache) fetch)
    (cl-labels
        ((finish (status value)
           (when (eq (elph-infoview-lean--modules-fetch cache) fetch)
             (setf (elph-infoview-lean--modules-state cache) status
                   (elph-infoview-lean--modules-value cache) value
                   (elph-infoview-lean--modules-fetch cache) nil))
           (let ((waiters (reverse (car fetch))))
             (setcar fetch nil)
             (dolist (done waiters)
               (funcall done status value))))
         (neighbours (module)
           (let* ((results (make-list (length groups) nil))
                  (remaining (length groups))
                  (failed nil))
             (cl-loop
              for direction in groups
              for cell on results
              do (let ((cell cell))
                   (with-current-buffer buffer
                     (elph-rpc-lsp-request
                      (car (elph-infoview-lean--direction direction))
                      (list :module module)
                      (lambda (status value)
                        (unless failed
                          (if (not (eq status 'ok))
                              (progn (setq failed t)
                                     (finish status value))
                            (setcar cell value)
                            (when (zerop (cl-decf remaining))
                              (finish 'ok (elph-infoview-lean--modules-payload
                                           buffer module serial groups
                                           results)))))))))))))
      (elph-rpc-lsp-request
       "$/lean/prepareModuleHierarchy"
       (lambda (position-params)
         (list :textDocument (plist-get position-params :textDocument)))
       (lambda (status module)
         (cond ((not (eq status 'ok)) (finish status module))
               ((not (and module (listp module))) (finish 'ok nil))
               ((not (buffer-live-p buffer))
                (finish 'error "the buffer was killed"))
               ((null groups)
                (finish 'ok (elph-infoview-lean--modules-payload
                             buffer module serial nil nil)))
               (t (neighbours module))))))))

(defun elph-infoview-lean--request-modules (done)
  "Call DONE with the module hierarchy of the current buffer.
From the cache if possible; otherwise fetch it, once for all the
requests made meanwhile.  The request that returns cancels only the
call of DONE, not the fetch, which fills the cache for the next
request.  Without `elph-infoview-lean-modules', or if the server has no
module hierarchy, answer at once with nothing, which hides the section."
  (if (not (and elph-infoview-lean-modules
                (elph-infoview-lean--modules-supported-p)))
      (progn (funcall done 'ok nil) nil)
    (let ((cache (elph-infoview-lean--modules-cache)))
      (pcase (elph-infoview-lean--modules-state cache)
        ('ok (funcall done 'ok (elph-infoview-lean--modules-value cache)) nil)
        ('error (funcall done 'error (elph-infoview-lean--modules-value cache))
                nil)
        (state
         (let ((fetch (or (and (eq state 'pending)
                               (elph-infoview-lean--modules-fetch cache))
                          (list nil)))
               (answered nil))
           (push (lambda (status value)
                   (setq answered t)
                   (funcall done status value))
                 (car fetch))
           (let ((waiter (caar fetch)))
             (unless (eq state 'pending)
               (elph-infoview-lean--fetch-modules cache fetch))
             (unless answered
               (lambda ()
                 (setcar fetch (delq waiter (car fetch))))))))))))

;;;;; Children

(defun elph-infoview-lean--module-key (node)
  "Return (DIRECTION . NAME), the key of the children of NODE."
  (cons (plist-get node :direction)
        (plist-get (plist-get node :module) :name)))

(defun elph-infoview-lean--fetch-module-children (node cache callback)
  "Fetch the children of NODE into CACHE, then call CALLBACK.
CALLBACK gets the children, a vector of imports, or (error . NOTE) if
the fetch failed; failures are not cached, so that expanding NODE again
tries again.  CALLBACK may be called before this returns."
  (let ((key (elph-infoview-lean--module-key node))
        (table (elph-infoview-lean--modules-children cache)))
    (puthash key 'pending table)
    (with-current-buffer (plist-get node :buffer)
      (elph-rpc-lsp-request
       (car (elph-infoview-lean--direction (plist-get node :direction)))
       (list :module (plist-get node :module))
       (lambda (status value)
         (if (eq status 'ok)
             (let ((children (if (vectorp value) value
                               (vconcat value))))
               (puthash key children table)
               (funcall callback children))
           (when (eq (gethash key table) 'pending)
             (remhash key table))
           (funcall callback
                    (cons 'error (elph-infoview--error-note status value)))))))))

(defun elph-infoview-lean--module-children (node)
  "Return the children of NODE: a vector, `pending' or (error . NOTE).
If they are not known, fetch them; once they arrive, they replace the
loading placeholders of NODE's module in every view."
  (let ((buffer (plist-get node :buffer)))
    (if (not (buffer-live-p buffer))
        (cons 'error "the buffer was killed")
      (let* ((cache (elph-infoview-lean--modules-cache buffer))
             (known (gethash (elph-infoview-lean--module-key node)
                             (elph-infoview-lean--modules-children cache))))
        (or known
            (let ((sync t)
                  (result 'pending))
              (elph-infoview-lean--fetch-module-children
               node cache
               (lambda (children)
                 (if sync
                     (setq result children)
                   (elph-infoview-lean--fill-module-placeholders
                    node children))))
              (setq sync nil)
              result))))))

(defun elph-infoview-lean--module-expanded-p (buffer path)
  "Return non-nil if the module at PATH is expanded in BUFFER."
  (and (buffer-live-p buffer)
       (when-let* ((table (buffer-local-value
                           'elph-infoview-lean--modules-expanded buffer)))
         (gethash path table))))

(defun elph-infoview-lean--module-set-expanded (buffer path expanded)
  "Record that the module at PATH is EXPANDED in BUFFER, or not."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (if expanded
          (puthash path t (or elph-infoview-lean--modules-expanded
                              (setq elph-infoview-lean--modules-expanded
                                    (make-hash-table :test #'equal))))
        (when elph-infoview-lean--modules-expanded
          (remhash path elph-infoview-lean--modules-expanded))))))

;;;;; Rendering

(defvar-keymap elph-infoview-lean-module-map
  :doc "Keymap on the lines of modules in the Module hierarchy section."
  "TAB" #'elph-infoview-lean-toggle-module
  "RET" #'elph-infoview-lean-toggle-module
  "<mouse-1>" #'elph-infoview-lean-toggle-module)

(defvar-keymap elph-infoview-lean-module-link-map
  :doc "Keymap on the names of modules in the Module hierarchy section."
  :parent elph-infoview-lean-location-map
  "TAB" #'elph-infoview-lean-toggle-module)

(defvar-keymap elph-infoview-lean-modules-more-map
  :doc "Keymap on the line standing for more modules in the Module hierarchy."
  "RET" #'elph-infoview-lean-modules-show-more
  "<mouse-1>" #'elph-infoview-lean-modules-show-more
  "<mouse-2>" #'elph-infoview-lean-modules-show-more)

(defun elph-infoview-lean--import-modifiers (kind)
  "Return the modifiers of an import of KIND, a `LeanImportKind', or nil.
For example \"[private, meta]\"; nil for a plain public import.  A
module imported both with and without `meta' is \"meta + non-meta\"."
  (let ((words (delq nil
                     (list (and (elph-infoview-lean--true-p
                                 (plist-get kind :isPrivate))
                                "private")
                           (and (elph-infoview-lean--true-p
                                 (plist-get kind :isAll))
                                "all")
                           (pcase (plist-get kind :metaKind)
                             ("meta" "meta")
                             ("full" "meta + non-meta"))))))
    (and words (concat "[" (string-join words ", ") "]"))))

(defun elph-infoview-lean--module-name (module)
  "Return the name of MODULE, a `LeanModule', as a link to its file.
A module without an existing file is not a link."
  (let ((name (or (plist-get module :name) "?"))
        (file (elph-rpc-uri-to-file (plist-get module :uri))))
    (if (and file (file-exists-p file))
        (propertize name
                    'face 'link
                    'elph-infoview-lean-location
                    (list file '(:line 0 :character 0))
                    'keymap elph-infoview-lean-module-link-map
                    'mouse-face 'highlight
                    'help-echo (format "mouse-1, RET: visit %s; TAB: \
expand or collapse" (abbreviate-file-name file)))
      (propertize name 'face 'elph-infoview-lean-module))))

(defun elph-infoview-lean--insert-module-node (buffer direction import
                                                      depth parent-path)
  "Insert the line of IMPORT, a `LeanImport', at point.
BUFFER is the source buffer, DIRECTION that of the hierarchy, DEPTH the
module's depth (1 for the neighbours of the file), PARENT-PATH the path
of the module it is listed under.  If the module is expanded in BUFFER,
its children follow."
  (let* ((module (plist-get import :module))
         (name (plist-get module :name))
         (cycle (and (member name (cdr parent-path)) t))
         (path (append parent-path (list name)))
         (node (list :buffer buffer :direction direction :module module
                     :depth depth :path path :cycle cycle))
         (expanded (and (not cycle)
                        (elph-infoview-lean--module-expanded-p buffer path)))
         (beg (point)))
    (insert (make-string (* 2 depth) ?\s))
    (if cycle
        (insert (make-string (string-width
                              (elph-infoview-lean--fold-indicator nil))
                             ?\s))
      (insert (propertize (elph-infoview-lean--fold-indicator expanded)
                          'face 'elph-infoview-lean-trace-indicator
                          'elph-infoview-lean-module-indicator t
                          'mouse-face 'highlight)))
    (insert " " (elph-infoview-lean--module-name module))
    (when-let* ((modifiers (elph-infoview-lean--import-modifiers
                            (plist-get import :kind))))
      (insert " " (propertize modifiers
                              'face 'elph-infoview-lean-module-modifiers)))
    (when cycle
      (insert " " (propertize "(cycle)" 'face 'shadow)))
    (put-text-property beg (point) 'elph-infoview-lean-module-node node)
    (unless cycle
      ;; The rest of the line toggles; the name keeps its link.
      (let ((pos beg))
        (while (< pos (point))
          (let ((next (next-single-property-change pos 'keymap nil (point))))
            (unless (get-text-property pos 'keymap)
              (add-text-properties
               pos next
               (list 'keymap elph-infoview-lean-module-map
                     'help-echo "mouse-1, RET, TAB: expand or collapse")))
            (setq pos next)))))
    (when expanded
      (elph-infoview-lean--insert-module-children node))))

(defun elph-infoview-lean--insert-module-list (buffer direction imports
                                                      depth path)
  "Insert IMPORTS at DEPTH, each on a new line, under the module at PATH.
BUFFER and DIRECTION are as for `elph-infoview-lean--insert-module-node'.
Beyond `elph-infoview-lean-modules-limit', a line stands for the rest."
  (let* ((count (length imports))
         (limit elph-infoview-lean-modules-limit)
         (shown (if (and limit (> count (max limit 1))) (max limit 1) count)))
    (dotimes (i shown)
      (insert "\n")
      (elph-infoview-lean--insert-module-node buffer direction
                                              (seq-elt imports i) depth path))
    (when (< shown count)
      (let ((beg (point)))
        (insert "\n" (make-string (* 2 depth) ?\s)
                (propertize (format "… %d more" (- count shown))
                            'face 'link
                            'keymap elph-infoview-lean-modules-more-map
                            'mouse-face 'highlight
                            'help-echo "mouse-1, RET: list them"))
        (put-text-property beg (point) 'elph-infoview-lean-module-more
                           (list buffer direction (seq-drop imports shown)
                                 depth path))))))

(defun elph-infoview-lean--insert-module-children (node &optional children)
  "Insert the children of NODE at point, each on a new line.
CHILDREN are as returned by `elph-infoview-lean--module-children',
which gives them by default: while they are fetched, a placeholder
stands for them."
  (let* ((beg (point))
         (depth (1+ (plist-get node :depth)))
         (indent (make-string (* 2 depth) ?\s))
         (children (or children (elph-infoview-lean--module-children node))))
    (pcase children
      ((pred vectorp)
       (if (seq-empty-p children)
           (insert "\n" indent (propertize "none" 'face 'shadow))
         (elph-infoview-lean--insert-module-list
          (plist-get node :buffer) (plist-get node :direction) children
          depth (plist-get node :path))))
      (`(error . ,note)
       (insert "\n" indent (propertize note 'face 'error)))
      (_
       (insert "\n" indent (propertize "loading…" 'face 'elph-infoview-note))
       (put-text-property beg (point) 'elph-infoview-lean-module-loading node)))
    (elph-infoview-lean--add-to-list-property
     beg (point) 'elph-infoview-lean-module-children node)))

(defun elph-infoview-lean--module-text (outer function &rest args)
  "Return the text that FUNCTION inserts when called with ARGS.
It is marked as children of OUTER, a list of nodes, innermost first,
as the text it is inserted into."
  (with-temp-buffer
    (apply function args)
    (dolist (node outer)
      (elph-infoview-lean--add-to-list-property
       (point-min) (point-max) 'elph-infoview-lean-module-children node))
    (buffer-string)))

(defun elph-infoview-lean--render-modules (payload)
  "Render PAYLOAD of the Module hierarchy section, or return nil.
The module of the buffer comes first, then, per direction, its heading
and the modules that way, or \"none\".  Return nil if there is no
module, or no module in any direction."
  (when-let* ((module (plist-get payload :module))
              (groups (plist-get payload :groups))
              ((seq-some (lambda (direction)
                           (not (seq-empty-p
                                 (plist-get payload
                                            (nth 1 (elph-infoview-lean--direction
                                                    direction))))))
                         groups)))
    (let ((buffer (plist-get payload :buffer))
          (name (plist-get module :name)))
      (with-temp-buffer
        (insert (propertize name 'face 'elph-infoview-lean-module))
        (dolist (direction groups)
          (pcase-let ((`(,_method ,key ,heading)
                       (elph-infoview-lean--direction direction)))
            (let ((imports (plist-get payload key)))
              (insert "\n" (propertize heading
                                       'face 'elph-infoview-lean-module-heading))
              (if (seq-empty-p imports)
                  (insert " " (propertize "none" 'face 'shadow))
                (elph-infoview-lean--insert-module-list
                 buffer direction imports 1 (list direction name))))))
        (buffer-string)))))

;;;;; Expanding and collapsing modules

(defun elph-infoview-lean--module-at (&optional pos)
  "Return (NODE BEG . END) for the line of a module at POS, or nil.
POS defaults to point; if it is not on the module's text, the module
of its line counts."
  (let* ((prop 'elph-infoview-lean-module-node)
         (pos (or pos (point)))
         (pos (if (get-text-property pos prop) pos
                (save-excursion
                  (goto-char pos)
                  (text-property-not-all (line-beginning-position)
                                         (line-end-position) prop nil)))))
    (when-let* ((pos pos)
                (node (get-text-property pos prop)))
      (cons node
            (cons (if (and (> pos (point-min))
                           (eq node (get-text-property (1- pos) prop)))
                      (previous-single-property-change pos prop nil
                                                       (point-min))
                    pos)
                  (next-single-property-change pos prop nil (point-max)))))))

(defun elph-infoview-lean--module-children-end (node pos)
  "Return the end of the children of NODE that start at POS, or nil.
Nil means that NODE is collapsed."
  (let ((prop 'elph-infoview-lean-module-children)
        (end pos))
    (while (and (< end (point-max))
                (memq node (get-text-property end prop)))
      (setq end (next-single-property-change end prop nil (point-max))))
    (and (> end pos) end)))

(defun elph-infoview-lean--set-module-indicator (beg end expanded)
  "Show the module whose line is BEG..END as EXPANDED or not."
  (when-let* ((pos (text-property-any beg end
                                      'elph-infoview-lean-module-indicator t)))
    (let* ((next (next-single-property-change
                  pos 'elph-infoview-lean-module-indicator nil end))
           (props (text-properties-at pos))
           (indicator (propertize (elph-infoview-lean--fold-indicator expanded)
                                  'face 'elph-infoview-lean-trace-indicator)))
      ;; Keep the properties of the line, but not those of the view.
      (cl-loop for (prop value) on props by #'cddr
               unless (memq prop '(face elph-infoview-section))
               do (put-text-property 0 (length indicator) prop value
                                     indicator))
      (elph-infoview-replace-body-text pos next indicator))))

(defun elph-infoview-lean--fill-module-placeholders (node children)
  "Replace the placeholders of NODE's module in every view by CHILDREN.
That is, the placeholders of the modules with the same source buffer,
direction and name as NODE.  CHILDREN is a vector of imports or
\(error . NOTE)."
  (let ((buffer (plist-get node :buffer))
        (key (elph-infoview-lean--module-key node))
        (prop 'elph-infoview-lean-module-loading))
    (dolist (view-buffer (buffer-list))
      (when (eq (buffer-local-value 'major-mode view-buffer)
                'elph-infoview-view-mode)
        (with-current-buffer view-buffer
          (let ((pos (point-min)))
            (while (setq pos (text-property-not-all pos (point-max) prop nil))
              (let* ((other (get-text-property pos prop))
                     (end (next-single-property-change pos prop nil
                                                       (point-max)))
                     (text (and (eq (plist-get other :buffer) buffer)
                                (equal (elph-infoview-lean--module-key other)
                                       key)
                                (elph-infoview-lean--module-text
                                 (cdr (memq other
                                            (get-text-property
                                             pos
                                             'elph-infoview-lean-module-children)))
                                 #'elph-infoview-lean--insert-module-children
                                 other children))))
                (setq pos (if (and text
                                   (elph-infoview-replace-body-text pos end text))
                              (+ pos (length text))
                            end))))))))))

(defun elph-infoview-lean-toggle-module (&optional event)
  "Expand or collapse the module on the line of point in an info view.
With a mouse EVENT, the module clicked on.  Expanding a module lists
its own imports, or the modules that import it, depending on where it
is listed, fetching them if needed; collapsing it hides them again.
The source buffer remembers which modules are expanded."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (posn-set-point (event-end event)))
  (pcase-let* ((`(,node ,beg . ,end)
                (or (elph-infoview-lean--module-at)
                    (user-error "No module here")))
               (buffer (plist-get node :buffer))
               (path (plist-get node :path))
               (children-end (elph-infoview-lean--module-children-end
                              node end)))
    (cond
     ((plist-get node :cycle)
      (message "This module is already listed above, as one it is reached \
through"))
     (children-end
      (when (elph-infoview-replace-body-text end children-end "")
        (elph-infoview-lean--set-module-indicator beg end nil)
        (elph-infoview-lean--module-set-expanded buffer path nil)))
     (t
      (elph-infoview-lean--module-set-expanded buffer path t)
      (let ((text (elph-infoview-lean--module-text
                   (get-text-property beg 'elph-infoview-lean-module-children)
                   #'elph-infoview-lean--insert-module-children node)))
        (if (elph-infoview-replace-body-text end end text)
            (elph-infoview-lean--set-module-indicator beg end t)
          (elph-infoview-lean--module-set-expanded buffer path nil)))))))

(defun elph-infoview-lean-modules-show-more (&optional event)
  "List the modules that the line \"… N more\" at point stands for.
With a mouse EVENT, the line clicked on.  They are all listed, whatever
`elph-infoview-lean-modules-limit'."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (posn-set-point (event-end event)))
  (let* ((prop 'elph-infoview-lean-module-more)
         (pos (if (and (not (get-text-property (point) prop))
                       (> (point) (point-min))
                       (get-text-property (1- (point)) prop))
                  (1- (point))
                (point)))
         (more (or (get-text-property pos prop)
                   (user-error "No more modules here")))
         (beg (if (and (> pos (point-min))
                       (eq more (get-text-property (1- pos) prop)))
                  (previous-single-property-change pos prop nil (point-min))
                pos))
         (end (next-single-property-change pos prop nil (point-max))))
    (pcase-let ((`(,buffer ,direction ,imports ,depth ,path) more))
      (elph-infoview-replace-body-text
       beg end
       (let ((elph-infoview-lean-modules-limit nil))
         (elph-infoview-lean--module-text
          (get-text-property beg 'elph-infoview-lean-module-children)
          #'elph-infoview-lean--insert-module-list
          buffer direction imports depth path))))))

;;;;; Keeping up

(defvar-local elph-infoview-lean--modules-location nil
  "In a view, the source buffer it was last located in.")

(defun elph-infoview-lean--modules-relocated (view)
  "Drop the cached hierarchy of VIEW's buffer if VIEW comes from another.
Meant for `elph-infoview-relocate-functions'."
  (when-let* ((buffer (elph-infoview--location-buffer view)))
    (with-current-buffer (elph-infoview--view-buffer view)
      (unless (eq buffer elph-infoview-lean--modules-location)
        (setq elph-infoview-lean--modules-location buffer)
        (elph-infoview-lean--modules-invalidate buffer)))))

(add-hook 'elph-infoview-relocate-functions
          #'elph-infoview-lean--modules-relocated)

(defun elph-infoview-lean--modules-visibility (visible)
  "Fetch the hierarchy of the following view's buffer again if VISIBLE.
Meant for `elph-infoview-following-visibility-functions'."
  (when-let* ((visible)
              (view elph-infoview--following)
              ((elph-infoview--live-p view))
              (buffer (elph-infoview--location-buffer view)))
    (elph-infoview-lean--modules-changed buffer)))

(add-hook 'elph-infoview-following-visibility-functions
          #'elph-infoview-lean--modules-visibility)

(defun elph-infoview-lean--modules-refresh (view)
  "Drop all that is cached about the hierarchy of VIEW's buffer.
Meant for `elph-infoview-refresh-functions': the section is then
rendered anew, and the children of expanded modules fetched again."
  (when-let* ((buffer (elph-infoview--location-buffer view)))
    (with-current-buffer buffer
      (cl-incf elph-infoview-lean--modules-serial))
    (elph-infoview-lean--modules-invalidate buffer t)))

(add-hook 'elph-infoview-refresh-functions #'elph-infoview-lean--modules-refresh)

(defun elph-infoview-lean--modules-saved ()
  "Fetch the module hierarchy of every view's buffer again.
Meant for the buffer-local `after-save-hook' of Lean buffers: saving a
file can change which modules import which."
  (cl-incf elph-infoview-lean--modules-epoch)
  (let ((buffers nil))
    (dolist (view (cons elph-infoview--following elph-infoview--pinned))
      (when-let* (((elph-infoview--live-p view))
                  (buffer (elph-infoview--location-buffer view)))
        (cl-pushnew buffer buffers)))
    (dolist (buffer buffers)
      (elph-infoview-refresh-source buffer 'lean-modules))))

(defconst elph-infoview-lean--header-command-regexp
  (rx (or "module" "prelude"
          (seq (? (or "public" "private") (+ blank))
               (? "meta" (+ blank))
               "import"))
      symbol-end)
  "Regexp matching the beginning of a command of a Lean module header.")

(defun elph-infoview-lean--header-end ()
  "Return the end of the module header of the current buffer.
That is, of the last line of its `module', `prelude' and `import'
commands, which only comments may precede, or the beginning of the
buffer if there is none."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((end (point)))
        (forward-comment (buffer-size))
        (while (looking-at elph-infoview-lean--header-command-regexp)
          (end-of-line)
          (setq end (point))
          (forward-comment (buffer-size)))
        end))))

(defun elph-infoview-lean--modules-edited (beg &rest _)
  "Have the hierarchy fetched again if the edit at BEG touches the header.
Meant for both the buffer-local `before-change-functions' and
`after-change-functions' of Lean buffers: the header before the change
catches deletions of its last lines, the header after it insertions of
new ones.  The hierarchy is fetched once Lean has processed the new
header; see `elph-infoview-lean--modules-progress'."
  (when (<= beg (elph-infoview-lean--header-end))
    (setq elph-infoview-lean--modules-await t)))

(defun elph-infoview-lean--modules-progress (buffer)
  "Fetch the hierarchy of BUFFER again if Lean has processed its header.
Meant for `elph-progress-functions'.  Only while the buffer awaits it:
after its header was edited, or it was opened or restarted."
  (with-current-buffer buffer
    (when-let* ((elph-infoview-lean--modules-await)
                (frontier (elph-progress-frontier))
                ((or (> frontier (elph-infoview-lean--header-end))
                     (= frontier (point-max)))))
      (setq elph-infoview-lean--modules-await nil)
      (elph-infoview-lean--modules-changed buffer))))

(add-hook 'elph-progress-functions #'elph-infoview-lean--modules-progress)

(defun elph-infoview-lean--modules-reset (buffer)
  "Forget all that is cached about the module hierarchy of BUFFER.
For a buffer that Lean is processing anew, as after a restart: the
hierarchy is fetched again at the next request, and again once Lean
has processed the header."
  (when (buffer-live-p buffer)
    (elph-infoview-lean--modules-invalidate buffer t)
    (with-current-buffer buffer
      (setq elph-infoview-lean--modules-await t))))

;;;; Sources

(defun elph-infoview-lean-request (method)
  "Return a source `:request' function that calls Lean's RPC METHOD.
METHOD takes the TextDocumentPositionParams of point as parameters."
  (lambda (done)
    (elph-rpc-call method #'identity done)))

(defun elph-infoview-lean--key (result)
  "Return what identifies the rendering of RESULT, but its references."
  (cons (elph-rpc-result-session-id result)
        (elph-rpc-strip-refs (elph-rpc-result-value result))))

(defun elph-infoview-lean--define-sources ()
  "Register the Lean sources with `elph-infoview'."
  (elph-infoview-define-source
   'lean-proof-status
   :title "Proof"
   :order 5
   :delay 0.1
   :request #'elph-infoview-lean--request-proof-status
   :render #'elph-infoview-lean--render-proof-status
   :key #'identity
   :empty-policy 'hide)
  (elph-infoview-define-source
   'lean-goal
   :title "Tactic state"
   :order 10
   :delay 0.1
   :request (elph-infoview-lean-request "Lean.Widget.getInteractiveGoals")
   :render #'elph-infoview-lean--render-goals
   :key #'elph-infoview-lean--key
   :release #'elph-rpc-dispose
   :retain #'elph-rpc-retain
   ;; A response without goals means the proof is complete here; no
   ;; response means this is not inside a tactic block.
   :describe-empty (lambda (result)
                     (if (elph-rpc-result-value result) "no goals"
                       "none here"))
   :empty-policy 'keep-dimmed)
  (elph-infoview-define-source
   'lean-subexpr
   :title "Hovered term"
   :order 15
   :delay 0.1
   :request #'elph-infoview-lean--request-subexpr
   :render #'elph-infoview-lean--render-subexpr
   :key (lambda (result) (and result (elph-infoview-lean--key result)))
   :release (lambda (result) (when result (elph-rpc-dispose result)))
   :retain (lambda (result) (when result (elph-rpc-retain result)))
   :empty-policy 'hide)
  (elph-infoview-define-source
   'lean-term-goal
   :title "Expected type"
   :order 20
   :delay 0.1
   :request (elph-infoview-lean-request "Lean.Widget.getInteractiveTermGoal")
   :render #'elph-infoview-lean--render-term-goal
   :key #'elph-infoview-lean--key
   :release #'elph-rpc-dispose
   :retain #'elph-rpc-retain
   :empty-policy 'hide
   :suppress-when (and (eq elph-infoview-lean-term-goal
                           'when-no-tactic-state)
                       '(lean-goal)))
  (elph-infoview-define-source
   'lean-messages
   :title "Messages"
   :order 30
   :delay 0.1
   :request #'elph-infoview-lean--request-diagnostics
   :render #'elph-infoview-lean--render-diagnostics
   :key #'elph-infoview-lean--key
   :release #'elph-rpc-dispose
   :retain #'elph-rpc-retain
   :empty-policy 'hide)
  (elph-infoview-define-source
   'lean-hover
   :title "Hover"
   :order 40
   :delay 0.2
   :request #'elph-infoview-lean--request-hover
   :render #'elph-infoview-lean--render-hover
   ;; The same documentation, say at another occurrence of a name, is
   ;; not rendered again.
   :key #'elph-infoview-lean--hover-key
   :empty-policy 'hide)
  (elph-infoview-define-source
   'lean-modules
   :title "Module hierarchy"
   :order 50
   :delay 0.1
   :request #'elph-infoview-lean--request-modules
   :render #'elph-infoview-lean--render-modules
   ;; The same hierarchy, at another location or fetched again, is not
   ;; rendered again: what is expanded stays so.
   :key #'identity
   :empty-policy 'hide))

(defun elph-infoview-lean--request-hover (done)
  "Request the hover information at point, then call DONE.
With `elph-infoview-lean-hover-definition', the definition at point is
requested along with it.  DONE gets (:hover HOVER :definition
DEFINITION) once both have answered; a failure of the definition
request only leaves DEFINITION nil.  Without `elph-infoview-lean-hover',
or if the server does not offer hover (or Eglot ignores it, see
`eglot-ignored-server-capabilities'), answer at once with nothing,
which hides the section."
  (if (not (and elph-infoview-lean-hover
                (elph-rpc-lsp-supports-p "textDocument/hover")))
      (progn (funcall done 'ok nil) nil)
    (let ((hover 'pending)
          (definition
           (if (and elph-infoview-lean-hover-definition
                    (elph-rpc-lsp-supports-p "textDocument/definition"))
               'pending
             nil))
          (finished nil)
          (cancel-hover nil)
          (cancel-definition nil))
      (cl-labels ((finish (status payload)
                    (unless finished
                      (setq finished t)
                      (funcall done status payload)))
                  (cancel ()
                    (setq finished t)
                    (dolist (cancel (list cancel-hover cancel-definition))
                      (when cancel (ignore-errors (funcall cancel)))))
                  (check ()
                    (unless (or (eq hover 'pending) (eq definition 'pending))
                      (finish 'ok (list :hover hover
                                        :definition definition)))))
        (setq cancel-hover
              (elph-rpc-lsp-request
               "textDocument/hover" #'identity
               (lambda (status payload)
                 (if (eq status 'ok)
                     (progn (setq hover payload) (check))
                   (when cancel-definition
                     (ignore-errors (funcall cancel-definition)))
                   (finish status payload)))))
        (when (and (eq definition 'pending) (not finished))
          (setq cancel-definition
                (elph-rpc-lsp-request
                 "textDocument/definition" #'identity
                 (lambda (status payload)
                   (setq definition (and (eq status 'ok) payload))
                   (check)))))
        #'cancel))))

(defun elph-infoview-lean--line-range (position-params)
  "Return the parameters of `getInteractiveDiagnostics' for a line.
The line is that of POSITION-PARAMS, LSP TextDocumentPositionParams."
  (let ((line (plist-get (plist-get position-params :position) :line)))
    (list :lineRange (list :start line :end (1+ line)))))

(defun elph-infoview-lean--request-diagnostics (done)
  "Request the interactive diagnostics on the line of point, then call DONE.
The server answers with the diagnostics it has, without waiting for
the line to be elaborated; see `elph-infoview-lean--diagnostics-changed'
for how the section keeps up."
  (elph-rpc-call "Lean.Widget.getInteractiveDiagnostics"
                 #'elph-infoview-lean--line-range done))

(defun elph-infoview-lean--diagnostics-changed (buffer)
  "Refresh the Messages and Proof sections of the views located in BUFFER.
Called through `elph-rpc-diagnostics-functions' when the server has
published diagnostics for BUFFER or finished processing it."
  (elph-infoview-refresh-source buffer 'lean-messages)
  (elph-infoview-refresh-source buffer 'lean-proof-status))

(add-hook 'elph-rpc-diagnostics-functions
          #'elph-infoview-lean--diagnostics-changed)

(defun elph-infoview-lean--restarted (buffer)
  "Query the views located in BUFFER anew, whose file was restarted.
Meant for `elph-restart-file-functions', after the RPC sessions of
BUFFER have been dropped: the new requests open new sessions with the
server's new worker for the file.  The module hierarchy is fetched
again too, and once more when the new worker has processed the
header."
  (elph-infoview-lean--modules-reset buffer)
  (with-current-buffer buffer
    (elph-infoview-refresh-buffer)))

(add-hook 'elph-restart-file-functions #'elph-infoview-lean--restarted)

(elph-infoview-lean--define-sources)

;;;; ElDoc and language servers

;;;###autoload
(defun elph-infoview-lean-when-managed ()
  "Turn `elph-infoview-mode' on while Eglot manages the buffer.
Meant for `eglot-managed-mode-hook', which runs both when management
starts and when it stops; see `elph-prepare-infoview'."
  (let ((managed (and (fboundp 'eglot-managed-p) (eglot-managed-p))))
    (unless (eq (and managed t) (and elph-infoview-mode t))
      (elph-infoview-mode (if managed 1 -1)))))

;;;;; Hover: in the info view or in the echo area

;; Eglot puts its hover function in the buffer-local
;; `eldoc-documentation-functions' whenever it starts managing a
;; buffer.  While `elph-infoview-mode' is on, ELPH replaces it there,
;; at the same place, by a wrapper that calls it only while the info
;; view does not show hover for point (`elph-infoview-lean-hover-shown-p').
;; The decision is made at each ElDoc run, and again when the answer
;; arrives, so showing or hiding the view needs no change to the hook;
;; only the echo area and ElDoc's memory of its last request are
;; brought up to date then (`elph-infoview-lean--visibility-changed').
;; The replacement is redone each time Eglot (re)starts managing
;; the buffer, after it has added its function again, and undone when
;; `elph-infoview-mode' is turned off.  Other buffers are not affected.

(defun elph-infoview-lean-hover-shown-p ()
  "Return non-nil if the info view shows the hover at point here.
That is, if `elph-infoview-lean-hover' is on, `elph-infoview-mode' is
on in the current buffer, whose info-view sources include `lean-hover',
and the following view is visible (see
`elph-infoview-following-visible-p') and located in this buffer.
Pinned views show other locations, and do not count."
  (and elph-infoview-lean-hover
       (bound-and-true-p elph-infoview-mode)
       (memq 'lean-hover (elph-infoview--buffer-sources))
       (elph-infoview-following-visible-p (current-buffer))
       t))

(defun elph-infoview-lean--hover-eldoc (function callback args)
  "Call FUNCTION, an ElDoc hover function, with CALLBACK and ARGS.
Unless the info view shows hover, in which case return nil: no
documentation.  If the view comes to show it before FUNCTION answers,
the answer is dropped."
  (unless (elph-infoview-lean-hover-shown-p)
    (let ((buffer (current-buffer)))
      (apply function
             (lambda (doc &rest plist)
               (if (and (buffer-live-p buffer)
                        (with-current-buffer buffer
                          (elph-infoview-lean-hover-shown-p)))
                   (funcall callback nil)
                 (apply callback doc plist)))
             args))))

(defun elph-infoview-lean--eglot-managed-p ()
  "Return non-nil if Eglot manages the current buffer."
  (and (fboundp 'eglot-managed-p) (eglot-managed-p)))

(defun elph-infoview-lean-eglot-hover-eldoc (callback &rest args)
  "`eglot-hover-eldoc-function', unless the info view shows hover.
CALLBACK and ARGS are passed on.  See `elph-infoview-lean-hover-shown-p'."
  (when (elph-infoview-lean--eglot-managed-p)
    (elph-infoview-lean--hover-eldoc #'eglot-hover-eldoc-function
                                     callback args)))

(defun elph-infoview-lean--replace-eldoc-function (old new depth)
  "Put NEW in place of OLD in the local `eldoc-documentation-functions'.
NEW takes OLD's position, so that the order of ElDoc's documentation
is kept, and DEPTH, the depth of OLD, for later additions.  Do nothing
if OLD is not there."
  (when (and (local-variable-p 'eldoc-documentation-functions)
             (memq old eldoc-documentation-functions))
    (remove-hook 'eldoc-documentation-functions new t)
    (let ((pos (cl-position old eldoc-documentation-functions)))
      (remove-hook 'eldoc-documentation-functions old t)
      ;; Records NEW's depth, but appends it.
      (add-hook 'eldoc-documentation-functions new depth t)
      (let ((functions (remq new eldoc-documentation-functions)))
        (setq-local eldoc-documentation-functions
                    (append (take pos functions) (list new)
                            (nthcdr pos functions)))))))

(defun elph-infoview-lean--sync-hover-eldoc ()
  "Wrap Eglot's ElDoc hover function per `elph-infoview-mode'.
While the mode is on, `eglot-hover-eldoc-function' in the local
`eldoc-documentation-functions' is replaced by ELPH's wrapper; while
it is off, Eglot's function is put back.  Once Eglot no longer manages
the buffer, the wrapper is removed, as Eglot removed its own function.
90 is the depth with which Eglot adds its function."
  (let ((original #'eglot-hover-eldoc-function)
        (wrapper #'elph-infoview-lean-eglot-hover-eldoc))
    (cond ((not (elph-infoview-lean--eglot-managed-p))
           (remove-hook 'eldoc-documentation-functions wrapper t))
          ((bound-and-true-p elph-infoview-mode)
           (elph-infoview-lean--replace-eldoc-function original wrapper 90))
          (t
           (elph-infoview-lean--replace-eldoc-function wrapper original
                                                       90)))))

(defvar eldoc--last-request-state)

(defun elph-infoview-lean--eldoc-forget-request ()
  "Make ElDoc's next run ask for documentation even if point stayed.
ElDoc does not ask again for the same buffer, text and point; this
uses its internal `eldoc--last-request-state', the only way to make
it."
  (when (boundp 'eldoc--last-request-state)
    (setq eldoc--last-request-state nil)))

(defun elph-infoview-lean--visibility-changed (visible)
  "Bring ElDoc up to date with the following view being VISIBLE or not.
Meant for `elph-infoview-following-visibility-functions'.  The next
ElDoc run asks for documentation again, with or without hover; the
commands that display or hide the view are ElDoc commands, so that
it runs right after them.  When the view appears in front of the
buffer it is located in, ElDoc's last message, which may hold hover,
is cleared from the echo area, and not shown again by ElDoc's
`eldoc-pre-command-refresh-echo-area'."
  (when elph-infoview-lean-hover
    (elph-infoview-lean--eldoc-forget-request)
    (when-let* ((visible)
                (message eldoc-last-message)
                ((with-current-buffer (window-buffer (selected-window))
                   (elph-infoview-lean-hover-shown-p))))
      (setq eldoc-last-message nil)
      (when (equal (current-message) message)
        (funcall eldoc-message-function nil)))))

(add-hook 'elph-infoview-following-visibility-functions
          #'elph-infoview-lean--visibility-changed)

(eldoc-add-command 'elph-infoview-display 'elph-infoview-toggle)

(defun elph-infoview-lean--toggle-eldoc ()
  "Disable ELPH's ElDoc goal functions while `elph-infoview-mode' is on.
Restore them when it is turned off.  Wrap or unwrap Eglot's hover
function; see `elph-infoview-lean--sync-hover-eldoc'."
  (if elph-infoview-mode
      (dolist (f '(elph-eglot-eldoc-goal elph-eglot-eldoc-term-goal))
        (remove-hook 'eldoc-documentation-functions f t))
    (when (elph-infoview-lean--eglot-managed-p)
      (elph-eglot-configure-when-managed)))
  (elph-infoview-lean--sync-hover-eldoc))

(defun elph-infoview-lean--managed ()
  "Set up this buffer when Eglot starts or stops managing it.
Wrap Eglot's ElDoc hover function, which it adds afresh, forget the
module hierarchy, which may come from another server, and refresh the
views."
  (elph-infoview-lean--sync-hover-eldoc)
  (elph-infoview-lean--modules-reset (current-buffer))
  (when elph-infoview-mode
    (elph-infoview-refresh-buffer)))

(defun elph-infoview-lean--mode-hook ()
  "Set up a ELPH buffer when `elph-infoview-mode' is toggled.
Besides ElDoc and Eglot, have saves and edits of the header keep the
Module hierarchy section up to date."
  (when (derived-mode-p 'elph-mode)
    (elph-infoview-lean--toggle-eldoc)
    (if elph-infoview-mode
        (progn
          (add-hook 'eglot-managed-mode-hook #'elph-infoview-lean--managed 90 t)
          (add-hook 'after-save-hook #'elph-infoview-lean--modules-saved nil t)
          (dolist (hook '(before-change-functions after-change-functions))
            (add-hook hook #'elph-infoview-lean--modules-edited nil t)))
      (remove-hook 'eglot-managed-mode-hook #'elph-infoview-lean--managed t)
      (remove-hook 'after-save-hook #'elph-infoview-lean--modules-saved t)
      (dolist (hook '(before-change-functions after-change-functions))
        (remove-hook hook #'elph-infoview-lean--modules-edited t)))))

(add-hook 'elph-infoview-mode-hook #'elph-infoview-lean--mode-hook)

;; Load the Lean sources along with `elph-infoview'.  A form on the
;; cookie's line goes to the autoloads file only.
;;;###autoload (with-eval-after-load 'elph-infoview (require 'elph-infoview-lean))

(provide 'elph-infoview-lean)

;;; elph-infoview-lean.el ends here
