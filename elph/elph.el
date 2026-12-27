;;; elph.el --- Major mode for Lean  -*- lexical-binding: t; -*-

;; Copyright © 2013-2014 Microsoft Corp.
;; Copyright © 2014-2015 Soonho Kong
;; Copyright © 2024 Free Software Foundation, Inc.
;; Copyright © 2025 Mekeor Melire

;; Author: Adam Topaz <topaz@ualberta.ca>
;;         Akira Komamura <akira.komamura@gmail.com>
;;         Bao Zhiyuan <bzy_sustech@foxmail.com>
;;         Daniel Selsam <daniel.selsam@protonmail.com>
;;         Gabriel Ebner <gebner@gebner.org>
;;         Henrik Böving <hargonix@gmail.com>
;;         Hongyu Ouyang <oyhy0214@163.com>
;;         Jakub Bartczuk <bartczukkuba@gmail.com>
;;         Leonardo de Moura <leonardo@microsoft.com>
;;         Mauricio Collares <mauricio@collares.org>
;;         Mekeor Melire <mekeor@posteo.de>
;;         Philip Kaludercic <philipk@posteo.net>
;;         Richard Copley <buster@buster.me.uk>
;;         Sebastian Ullrich <sebasti@nullri.ch>
;;         Siddharth Bhat <siddu.druid@gmail.com>
;;         Simon Hudon <simon.hudon@gmail.com>
;;         Soonho Kong <soonhok@cs.cmu.edu>
;;         Tomáš Skřivan <skrivantomas@seznam.cz>
;;         Wojciech Nawrocki <wjnawrocki@protonmail.com>
;;         Yael Dillies <yael.dillies@gmail.com>
;;         Yury G. Kudryashov <urkud@urkud.name>
;; Keywords: languages
;; Maintainer: Tristan Ravitch
;; Package-Requires: ((emacs "31.1"))
;; SPDX-License-Identifier: Apache-2.0 AND GPL-3.0-only
;; URL: https://codeberg.org/mekeor/nael
;; Version: 0.9.0

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.  To be precise, it is licensed under Apache-2.0,
;; see LICENSE.APACHE2, and sublicensed under GPL3.

;;; Commentary:

;; `elph-mode' is a major mode for the Lean language.  It is based on
;; Emacs' built-in tree-sitter support and thus requires the Lean
;; grammar `tree-sitter-lean-lazy' to be installed.  ELPH offers to install
;; it for you; see `elph-grammar-recipe'.  For more information, read
;; the manual:
;;
;; - As Org file `README.org' in the repository.
;;
;; - After installation, as local Info manual per C-h i d elph RET or
;;   (info "(elph) Top")
;;
;; - As HTML webpage at <https://codeberg.org/mekeor/nael>.

;;; Code:

(require 'jsonrpc)
(require 'project)
(require 'rx)
(require 'seq)
(require 'treesit)

;; Avoid strict loading of optional features, files or dependencies.
(declare-function flymake-goto-next-error "flymake"
                  (&optional n filter interactive))
(declare-function elph-eglot-configure-when-initialized "elph-eglot"
                  (_))
(declare-function elph-eglot-configure-when-managed "elph-eglot" ())
(declare-function elph-infoview-display "elph-infoview" ())
(declare-function elph-infoview-toggle "elph-infoview" ())
(declare-function elph-infoview-pin "elph-infoview" ())
(declare-function elph-infoview-pin-copy "elph-infoview" ())
(declare-function elph-infoview-lean-when-managed "elph-infoview-lean" ())
(autoload 'elph-semantic-fontify-region "elph-semantic")
(autoload 'elph-restart-file "elph-restart" nil t)
(autoload 'elph-loogle "elph-loogle" nil t)
(autoload 'elph-fold-setup-hideshow "elph-fold")
(autoload 'elph-input-help "elph-input" nil t)
(autoload 'elph-input-cape-setup "elph-input")

;; Registering the input method does not load `elph-input' yet:
;; `quail-use-package' does, once the input method is activated.
;;;###autoload
(register-input-method
 "ELPH" "UTF-8" #'quail-use-package "∀"
 "Unicode input for Lean, as in the official Lean plugins."
 "elph-input")

(defgroup elph nil
  "Major mode for Lean."
  :group 'languages
  :link '(emacs-library-link :tag "Source Lisp File" "elph.el")
  :link '(url-link :tag "Website" "https://github.com/travitch/elph")
  :prefix "elph-"
  :tag "ELPH")

;;;; Grammar:

(defconst elph-language 'lean-lazy
  "The tree-sitter language of ELPH: the grammar `tree-sitter-lean-lazy'.

Emacs looks for it in a library called `libtree-sitter-lean-lazy', which
exports the function `tree_sitter_lean_lazy'.  It is not the grammar
`tree-sitter-lean' of earlier versions of ELPH, whose language was
`lean' and whose nodes were unrelated.")

(defcustom elph-grammar-recipe
  '(lean-lazy "https://github.com/travitch/tree-sitter-lean-lazy"
              :commit "f5ff94e3b3c7dbbd0d8efbf788dadb9add57e867")
  "Recipe for installing the Lean tree-sitter grammar.

ELPH appends this to `treesit-language-source-alist', so an entry you
have added there yourself takes precedence.  The revision is pinned on
purpose: tree-sitter grammars rename and restructure nodes between
releases, which silently breaks the font-lock and indentation queries
below.  See `treesit-language-source-alist' for the format."
  :type '(cons symbol (plist :value-type string))
  :group 'elph)

(add-to-list 'treesit-language-source-alist elph-grammar-recipe t)

(defconst elph--grammar-probe
  (concat
   ;; Declarations, their kinds and the fields of their headers.
   "(declaration kind: \"theorem\" name: (identifier) type: (type) "
   "value: (value)) "
   ;; Blocks, which rely on the external scanner.
   "(by (tactic)) (do (item)) (bindings (binding)) (fields (field)) "
   "(bullet) (case) (if consequence: (branch)) "
   ;; Commands whose heads the scanner recognizes.
   "(in_command) (notation kind: \"syntax\") (header)")
  "Query exercising grammar features that ELPH's queries depend upon.

Compiling it is a cheap way to tell a compatible grammar from an
incompatible one, which otherwise manifests as font-lock and
indentation quietly doing nothing.

Add to it whenever a release of the grammar renames a node or field
that ELPH uses, since a probe that does not exercise a construct
cannot report it.")

(defun elph-grammar-ready-p ()
  "Return non-nil when a usable Lean tree-sitter grammar is installed.

Offer to install the grammar per `elph-grammar-recipe' if it is missing,
and warn if the installed grammar is too old for ELPH's queries."
  (and (treesit-ensure-installed elph-language)
       ;; `treesit-ready-p' also rejects buffers that are too large.
       (treesit-ready-p elph-language)
       (or (treesit-query-valid-p elph-language elph--grammar-probe)
           (ignore
            (lwarn 'elph :warning "\
The installed Lean tree-sitter grammar is incompatible with ELPH.  \
Reinstall it with M-x treesit-install-language-grammar RET lean-lazy RET.")))))

;;;; Syntax:

(defvar elph-mode-syntax-table
  (let ((table (make-syntax-table)))
    ;; Parentheses:
    (modify-syntax-entry ?\[ "(]" table)
    (modify-syntax-entry ?\] ")[" table)
    (modify-syntax-entry ?\{ "(}" table)
    (modify-syntax-entry ?\} "){" table)

    ;; Comments:
    (modify-syntax-entry ?/  ". 14nb" table)
    (modify-syntax-entry ?-  ". 123"  table)
    (modify-syntax-entry ?\n ">"      table)

    ;; Words:
    (mapc
     (lambda (character) (modify-syntax-entry character "w" table))
     '(;; Latin characters:
       ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n ?o ?p ?q ?r ?s ?t ?u
       ?v ?w ?x ?y ?z ?A ?B ?C ?D ?E ?F ?G ?H ?I ?J ?K ?L ?M ?N ?O ?P
       ?Q ?R ?S ?T ?U ?V ?W ?X ?Y ?Z
       ;; Digits
       ?0 ?1 ?2 ?3 ?4 ?5 ?6 ?7 ?8 ?9
       ;; Greek (and Coptic) characters:
       ?α ?β ?γ ?δ ?ε ?ζ ?η ?θ ?ι ?κ ;; ?λ
       ?μ ?ν ?ξ ?ο ?π ?ρ ?ς ?σ ?τ ?υ ?φ ?χ ?ψ ?ω ?ϊ ?ϋ ?ό ?ύ ?ώ ?Ϗ ?ϐ
       ?ϑ ?ϒ ?ϓ ?ϔ ?ϕ ?ϖ ?ϗ ?Ϙ ?ϙ ?Ϛ ?ϛ ?Ϝ ?ϝ ?Ϟ ?ϟ ?Ϡ ?ϡ ?Ϣ ?ϣ ?Ϥ ?ϥ
       ?Ϧ ?ϧ ?Ϩ ?ϩ ?Ϫ ?ϫ ?Ϭ ?ϭ ?Ϯ ?ϯ ?ϰ ?ϱ ?ϲ ?ϳ ?ϴ ?ϵ ?϶ ?Ϸ ?ϸ ?Ϲ ?Ϻ
       ?ϻ ?ἀ ?ἁ ?ἂ ?ἃ ?ἄ ?ἅ ?ἆ ?ἇ ?Ἀ ?Ἁ ?Ἂ ?Ἃ ?Ἄ ?Ἅ ?Ἆ ?Ἇ ?ἐ ?ἑ ?ἒ ?ἓ
       ?ἔ ?ἕ ?἖ ?἗ ?Ἐ ?Ἑ ?Ἒ ?Ἓ ?Ἔ ?Ἕ ?἞ ?἟ ?ἠ ?ἡ ?ἢ ?ἣ ?ἤ ?ἥ ?ἦ ?ἧ ?Ἠ
       ?Ἡ ?Ἢ ?Ἣ ?Ἤ ?Ἥ ?Ἦ ?Ἧ ?ἰ ?ἱ ?ἲ ?ἳ ?ἴ ?ἵ ?ἶ ?ἷ ?Ἰ ?Ἱ ?Ἲ ?Ἳ ?Ἴ ?Ἵ
       ?Ἶ ?Ἷ ?ὀ ?ὁ ?ὂ ?ὃ ?ὄ ?ὅ ?὆ ?὇ ?Ὀ ?Ὁ ?Ὂ ?Ὃ ?Ὄ ?Ὅ ?὎ ?὏ ?ὐ ?ὑ ?ὒ
       ?ὓ ?ὔ ?ὕ ?ὖ ?ὗ ?὘ ?Ὑ ?὚ ?Ὓ ?὜ ?Ὕ ?὞ ?Ὗ ?ὠ ?ὡ ?ὢ ?ὣ ?ὤ ?ὥ ?ὦ ?ὧ
       ?Ὠ ?Ὡ ?Ὢ ?Ὣ ?Ὤ ?Ὥ ?Ὦ ?Ὧ ?ὰ ?ά ?ὲ ?έ ?ὴ ?ή ?ὶ ?ί ?ὸ ?ό ?ὺ ?ύ ?ὼ
       ?ώ ?὾ ?὿ ?ᾀ ?ᾁ ?ᾂ ?ᾃ ?ᾄ ?ᾅ ?ᾆ ?ᾇ ?ᾈ ?ᾉ ?ᾊ ?ᾋ ?ᾌ ?ᾍ ?ᾎ ?ᾏ ?ᾐ ?ᾑ
       ?ᾒ ?ᾓ ?ᾔ ?ᾕ ?ᾖ ?ᾗ ?ᾘ ?ᾙ ?ᾚ ?ᾛ ?ᾜ ?ᾝ ?ᾞ ?ᾟ ?ᾠ ?ᾡ ?ᾢ ?ᾣ ?ᾤ ?ᾥ ?ᾦ
       ?ᾧ ?ᾨ ?ᾩ ?ᾪ ?ᾫ ?ᾬ ?ᾭ ?ᾮ ?ᾯ ?ᾰ ?ᾱ ?ᾲ ?ᾳ ?ᾴ ?᾵ ?ᾶ ?ᾷ ?Ᾰ ?Ᾱ ?Ὰ ?Ά
       ?ᾼ ?᾽ ?ι ?᾿ ?῀ ?῁ ?ῂ ?ῃ ?ῄ ?῅ ?ῆ ?ῇ ?Ὲ ?Έ ?Ὴ ?Ή ?ῌ ?῍ ?῎ ?῏ ?ῐ
       ?ῑ ?ῒ ?ΐ ?῔ ?῕ ?ῖ ?ῗ ?Ῐ ?Ῑ ?Ὶ ?Ί ?῜ ?῝ ?῞ ?῟ ?ῠ ?ῡ ?ῢ ?ΰ ?ῤ ?ῥ
       ?ῦ ?ῧ ?Ῠ ?Ῡ ?Ὺ ?Ύ ?Ῥ ?῭ ?΅ ?` ?῰ ?῱ ?ῲ ?ῳ ?ῴ ?῵ ?ῶ ?ῷ ?Ὸ ?Ό ?Ὼ
       ?Ώ ?ῼ ?´ ?῾
       ;; Mathematical characters:
       ?℀ ?℁ ?ℂ ?℃ ?℄ ?℅ ?℆ ?ℇ ?℈ ?℉ ?ℊ ?ℋ ?ℌ ?ℍ ?ℎ ?ℏ ?ℐ ?ℑ ?ℒ ?ℓ ?℔
       ?ℕ ?№ ?℗ ?℘ ?ℙ ?ℚ ?ℛ ?ℜ ?ℝ ?℞ ?℟ ?℠ ?℡ ?™ ?℣ ?ℤ ?℥ ?Ω ?℧ ?ℨ ?℩
       ?K ?Å ?ℬ ?ℭ ?℮ ?ℯ ?ℰ ?ℱ ?Ⅎ ?ℳ ?ℴ ?ℵ ?ℶ ?ℷ ?ℸ ?ℹ ?℺ ?℻ ?ℼ ?ℽ ?ℾ
       ?ℿ ?⅀ ?⅁ ?⅂ ?⅃ ?⅄ ?ⅅ ?ⅆ ?ⅇ ?ⅈ ?ⅉ ?⅊ ?⅋ ?⅌ ?⅍ ?ⅎ ?⅏
       ;; Subscripts:
       ?₁ ?₂ ?₃ ?₄ ?₅ ?₆ ?₇ ?₈ ?₉ ?₀ ?ₐ ?ₑ ?ₒ ?ₓ ?ₔ ?ₕ ?ₖ ?ₗ ?ₘ ?ₙ ?ₚ
       ?ₛ ?ₜ ?' ?_ ?! ??))

    ;; Escaped identifiers, e.g. «foo bar», are symbols, not comments.
    ;; Tree-sitter lexes them as part of an `identifier' node.
    (modify-syntax-entry ?« "_" table)
    (modify-syntax-entry ?» "_" table)

    ;; Operators:
    (mapc
     (lambda (character) (modify-syntax-entry character "." table))
     '(?# ?$ ?% ?& ?* ?+ ?< ?= ?> ?@ ?^ ?| ?~ ?:))

    ;; Whitespace:
    (modify-syntax-entry ?\  " " table)
    (modify-syntax-entry ?\t " " table)

    ;; Strings:
    (modify-syntax-entry ?\" "\"" table)
    (modify-syntax-entry ?\\ "/"  table)

    table)
  "Syntax table used in `elph-mode'.

Tree-sitter does the parsing, but Emacs still consults the syntax table
for `syntax-ppss', paragraph filling, `comment-dwim' and friends.")

;;;; Tokens:

;; The following lists enumerate the anonymous tokens of the Lean
;; tree-sitter grammar, partitioned by role.  They are kept exhaustive
;; on purpose: a token that belongs to no list is a token that never
;; gets fontified.  To regenerate them, partition the entries of
;; `src/node-types.json' whose `named' property is false.
;;
;; The grammar recognizes the structure of commands and of the terms
;; that delimit others, but leaves the rest flat: every other symbol is
;; an `operator' node, and every other word an `identifier', tactic
;; names and Lean's other keywords included; see `elph--word-keywords'.

(defconst elph--keywords
  '("abbrev" "attribute" "axiom" "builtin_initialize" "by" "case" "class"
    "coinductive" "decreasing_by" "def" "deriving" "do" "elab"
    "elab_rules" "else" "end" "example" "export" "extends" "fun" "have"
    "if" "import" "in" "include" "inductive" "infix" "infixl" "infixr"
    "initialize" "instance" "lemma" "let" "local" "macro" "macro_rules"
    "match" "meta" "module" "mut" "mutual" "namespace" "next"
    "noncomputable" "nonrec" "notation" "obtain" "omit" "opaque" "open"
    "partial" "postfix" "prefix" "prelude" "private" "protected" "public"
    "scoped" "section" "set_option" "show" "structure" "syntax"
    "termination_by" "then" "theorem" "universe" "unsafe" "variable"
    "where" "with")
  "Alphabetic keyword tokens of the Lean tree-sitter grammar.

Tactic names are deliberately absent: the grammar does not enumerate
Lean's tactic vocabulary, so `cases', `induction' and the rest arrive as
the first `identifier' of a `tactic' node, not as keyword tokens.  Other
keywords of Lean that the grammar does not know as such are in
`elph--word-keywords'.

The symbolic keywords are in `elph--binder-keywords'.")

(defconst elph--word-keywords
  '("at" "calc" "else" "exists" "for" "forall" "from" "generalizing"
    "haveI" "letI" "only" "rec" "return" "says" "suffices" "then"
    "unless" "using")
  "Keywords of Lean that the grammar parses as identifiers.

These are words that Lean reserves, so an identifier spelled like one
of them is that keyword.  The grammar knows the structure of none of
the constructs they belong to, such as `calc' and the clauses of
tactics: `simp only [h] at h' using h'.")

(defconst elph--binder-keywords
  '("Π" "Σ" "Σ'" "∀" "∀ᵐ" "∃" "∃!" "∃ᵐ" "∏" "∏'" "∐" "∑" "∑'"
    "∫" "∫⁻" "⋀" "⋁" "⋂" "⋃" "⨁" "⨂" "⨅" "⨆" "⨍")
  "Symbolic keywords of Lean, which the grammar parses as operators.

These are binder heads such as `∀' and the big-operator notations,
which Lean spells as prefix keywords rather than operators.  They are
highlighted like keywords, as is the token `λ', but by a feature of
their own, `binder-notation': the Lean server's semantic highlighting
classifies only keywords that begin like an identifier (see
`elph-semantic'), so these stay with tree-sitter.")

(defconst elph--operators
  '(":=" "::" "=>" "←" "↦")
  "Operator tokens of the Lean tree-sitter grammar.

These are only the operators that delimit what the grammar recognizes.
The grammar lexes every other run of symbols, such as `+' or `<|>', as
an `operator' node; see the `operator' font-lock feature.")

(defconst elph--brackets
  '("(" ")" ".{" "@[" "[" "]" "{" "}" "⟨" "⟩" "⦃" "⦄")
  "Bracket tokens of the Lean tree-sitter grammar.")

(defconst elph--delimiters
  '("," "." ":" ";" "|" "·" "•")
  "Delimiter tokens of the Lean tree-sitter grammar.

The dot and the bullets `·' and `•' are tokens only where they focus a
goal; elsewhere, they are operators.")

;;;; Node types:

(defconst elph--declaration-regexp
  (rx bos (or "binding" "declaration" "field" "inductive" "structure")
      eos)
  "Regular expression matching nodes that declare a Lean constant.

These are top-level declarations, of which the field `kind' holds the
keyword, as well as the local definitions of a `where' clause and the
fields of a structure, which have a signature of their own.")

(defconst elph--block-regexp
  (rx bos (or "alternative" "branch" "bullet" "by" "case" "decreasing_by"
              "do" "initialize")
      eos)
  "Regular expression matching indentation-delimited block nodes.

Their elements are their children: tactics, `do' items, or the body of
an alternative.")

(defconst elph--where-regexp
  (rx bos (or "bindings" "fields") eos)
  "Regular expression matching the blocks of `where' clauses.

That is, the fields of a structure and the local definitions of a
declaration.")

(defconst elph--bracket-node-regexp
  (rx bos (or "absolute" "anonymous_constructor" "attributes" "braces"
              "brackets" "explicit_binder" "implicit_binder"
              "instance_binder" "paren" "strict_braces"
              "strict_implicit_binder" "universe_parameters")
      eos)
  "Regular expression matching nodes delimited by a pair of brackets.")

(defconst elph--binder-regexp
  (rx bos (or "explicit_binder" "implicit_binder" "instance_binder"
              "strict_implicit_binder")
      eos)
  "Regular expression matching the binders of a signature.")

(defconst elph--continuation-regexp
  (rx bos (or "binders" "item" "patterns" "tactic" "type" "value") eos)
  "Regular expression matching nodes that may continue onto a new line.

The grammar parses terms as flat sequences of tokens, so the lines
that continue one are the children of these nodes.")

(defconst elph--closer-regexp
  (rx bos (any "])}" "⟩" "⦄") eos)
  "Regular expression matching closing-bracket tokens.")

(defconst elph--text-regexp
  (rx bos (or "comment" "doc_comment" "embedded" "interpolated_string"
              "module_doc" "raw_string" "string" "verso_doc")
      eos)
  "Regular expression matching nodes whose content is prose or text.")

;;;; Font-Lock:

(defvar elph--font-lock-settings
  (treesit-font-lock-rules
   :language elph-language
   :feature 'comment
   '((comment) @font-lock-comment-face
     [(doc_comment) (module_doc) (verso_doc)] @font-lock-doc-face)

   :language elph-language
   :feature 'definition
   '(;; Declarations of functions, theorems and other constants, and
     ;; the local definitions of their `where' clauses.
     (declaration name: (identifier) @font-lock-function-name-face)
     (binding name: (identifier) @font-lock-function-name-face)

     ;; Declarations of types and their constructors.
     (constructor name: (identifier) @font-lock-type-face)
     (inductive name: (identifier) @font-lock-type-face)
     (structure name: (identifier) @font-lock-type-face)

     ;; Structure fields, also in binder form: `(x y : α)'.
     (field name: (identifier) @font-lock-property-name-face)
     (field [(explicit_binder name: (identifier) @font-lock-property-name-face)
             (implicit_binder name: (identifier) @font-lock-property-name-face)
             (instance_binder name: (identifier) @font-lock-property-name-face)
             (strict_implicit_binder
              name: (identifier) @font-lock-property-name-face)])

     ;; Namespaces, sections and modules.
     (end (identifier) @font-lock-type-face)
     (export (identifier) @font-lock-type-face)
     (import (identifier) @font-lock-type-face)
     (namespace (identifier) @font-lock-type-face)
     (open (identifier) @font-lock-type-face)
     (section (identifier) @font-lock-type-face)

     ;; Bindings of local variables, hypotheses and parameters.
     (binders (identifier) @font-lock-variable-name-face)
     (explicit_binder name: (identifier) @font-lock-variable-name-face)
     (implicit_binder name: (identifier) @font-lock-variable-name-face)
     (instance_binder name: (identifier) @font-lock-variable-name-face)
     (obtain patterns: (patterns (identifier) @font-lock-variable-name-face))
     (set_option :anchor (identifier) @font-lock-variable-name-face)
     (strict_implicit_binder
      name: (identifier) @font-lock-variable-name-face)
     (universe (identifier) @font-lock-variable-name-face))

   ;; The features `keyword', `preprocessor', `property' and `variable'
   ;; hold only what the Lean server's semantic highlighting classifies
   ;; too, since `elph-semantic' turns them off where the server has
   ;; elaborated the code.  Whatever the server leaves unclassified is
   ;; in other features: `binder-notation', `warning', `attribute' and
   ;; `argument'.

   :language elph-language
   :feature 'keyword
   `([,@elph--keywords] @font-lock-keyword-face
     (modifier) @font-lock-keyword-face
     ((identifier) @font-lock-keyword-face
      (:match ,(rx bos (regexp (regexp-opt elph--word-keywords)) eos)
              @font-lock-keyword-face))
     ;; Commands that the grammar does not know, such as user-defined
     ;; ones, are an `identifier' followed by tokens.
     (command name: (identifier) @font-lock-keyword-face))

   :language elph-language
   :feature 'binder-notation
   `("λ" @font-lock-keyword-face
     ((operator) @font-lock-keyword-face
      (:match ,(rx bos (regexp (regexp-opt elph--binder-keywords)) eos)
              @font-lock-keyword-face)))

   :language elph-language
   :feature 'warning
   `(;; `sorry' and `admit' leave a hole in a proof, and the rest abort
     ;; or trace at run-time.  These are ordinary identifiers as far as
     ;; the grammar is concerned.
     ((identifier) @font-lock-warning-face
      (:match ,(rx bos (or (seq (or "admit" "sorry") eos)
                           "assert" "dbgTrace" "panic" "unreachable"))
              @font-lock-warning-face)))

   :language elph-language
   :feature 'preprocessor
   ;; Lean's `#'-command namespace is open, so the grammar matches any
   ;; `#foo' as one `hash_name' token rather than enumerating them.
   '((hash_name) @font-lock-preprocessor-face)

   :language elph-language
   :feature 'attribute
   '((attributes :anchor (identifier) @font-lock-preprocessor-face)
     (attribute "[" :anchor (identifier) @font-lock-preprocessor-face))

   :language elph-language
   :feature 'string
   '([(interpolated_string) (raw_string) (string)]
     @font-lock-string-face)

   :language elph-language
   :feature 'number
   '((number) @font-lock-number-face)

   :language elph-language
   :feature 'constant
   `([(char) (dot_identifier)] @font-lock-constant-face
     ((identifier) @font-lock-constant-face
      (:match ,(rx bos (or "true" "false" "True" "False") eos)
              @font-lock-constant-face)))

   :language elph-language
   :feature 'builtin
   '((hole) @font-lock-builtin-face)

   :language elph-language
   :feature 'type
   `(((identifier) @font-lock-type-face
      (:match ,(rx bos (or "Prop" "Sort" "Type") eos)
              @font-lock-type-face))

     ;; Ascribed types of binders, fields and value declarations, where
     ;; they are a single name.  A theorem's "type" is a proposition
     ;; rather than a type, so those are deliberately left out.
     (declaration kind: ["abbrev" "def" "instance" "opaque"]
                  type: (type :anchor (identifier) @font-lock-type-face
                              :anchor))
     (binding type: (type :anchor (identifier) @font-lock-type-face
                          :anchor))
     (constructor type: (type :anchor (identifier) @font-lock-type-face
                              :anchor))
     (field type: (type :anchor (identifier) @font-lock-type-face
                        :anchor))
     (explicit_binder type: (type :anchor (identifier) @font-lock-type-face
                                  :anchor))
     (implicit_binder type: (type :anchor (identifier) @font-lock-type-face
                                  :anchor))
     (strict_implicit_binder
      type: (type :anchor (identifier) @font-lock-type-face :anchor))
     ;; The class of an instance binder, applied or not: `[Monad m]'.
     (instance_binder type: (type :anchor (identifier)
                                  @font-lock-type-face))

     ;; Type classes named by `deriving' and universe levels.
     (deriving (identifier) @font-lock-type-face)
     (universe_parameters (identifier) @font-lock-type-face))

   :language elph-language
   :feature 'function
   ;; Tactic heads: `simp', `omega', `exact?'.  The grammar does not
   ;; enumerate them, so they arrive as the first `identifier' of a
   ;; tactic rather than as keyword tokens.
   '((tactic :anchor (identifier) @font-lock-function-call-face)
     (attribute "]" (identifier) @font-lock-function-call-face))

   :language elph-language
   :feature 'argument
   ;; Named arguments, as in `f (x := 1)'.
   '((paren :anchor (identifier) @font-lock-property-use-face
            :anchor ":="))

   :language elph-language
   :feature 'variable
   '((identifier) @font-lock-variable-use-face)

   :language elph-language
   :feature 'operator
   `([,@elph--operators] @font-lock-operator-face
     (operator) @font-lock-operator-face)

   :language elph-language
   :feature 'bracket
   `([,@elph--brackets] @font-lock-bracket-face)

   :language elph-language
   :feature 'delimiter
   `([,@elph--delimiters] @font-lock-delimiter-face))
  "`treesit-font-lock-settings' for `elph-mode'.")

(defvar elph-font-lock-feature-list
  '((comment definition markdown)
    (attribute binder-notation keyword preprocessor string warning)
    (builtin constant number type)
    (argument bracket delimiter function operator property variable))
  "`treesit-font-lock-feature-list' for `elph-mode'.

With the default `treesit-font-lock-level' of 3, the features of the
fourth list are disabled.  Enable or disable individual features with
`treesit-font-lock-recompute-features'.  The feature `property' has
no rules of its own at present: the grammar lexes a projection such
as `x.foo' as one identifier.

Where the Lean server has elaborated the code, `elph-semantic' turns
off some of these features in favour of the server's semantic
highlighting; see `elph-semantic-treesit-policy'.

The feature `markdown' highlights the Markdown of doc comments; see
`elph-doc-comment-markdown'.")

;;;; Markdown in doc comments:

;; Each doc comment gets a local parser of the `markdown' grammar, and
;; each of its inlines one of `markdown-inline', as in
;; `markdown-ts-mode'.  The parsers see the text of the comment without
;; its delimiters and without the indentation that Lean strips from
;; docstrings, so that an indented docstring does not read as a code
;; block.  The faces are those of `markdown-ts-mode', added to
;; `font-lock-doc-face'.  Where the Lean server highlights a Verso doc
;; comment, `elph-semantic' leaves the feature `markdown' out.

(defcustom elph-doc-comment-markdown t
  "Whether to highlight the Markdown of doc comments.
This needs the tree-sitter grammars `markdown' and `markdown-inline',
which `treesit-install-language-grammar' installs; see
`markdown-ts-mode'.  The change applies to buffers whose mode is
turned on afterwards.  The faces are those of `markdown-ts-mode', in
the feature `markdown' of `elph-font-lock-feature-list'."
  :type 'boolean
  :group 'elph)

(defconst elph-doc-comment-query
  '([(doc_comment) (module_doc)] @doc)
  "Query capturing the doc comments of the Lean grammar.")

(defun elph-doc-comment-text-ranges (node &optional _offset)
  "Return the ranges of the text of the doc comment NODE, a list.
They span the comment without its delimiters, `/--' or `/-!' and
`-/', and without the indentation that Lean removes from docstrings,
as Lean's `String.removeLeadingSpaces' does: the least indentation of
the lines after the first that are not blank is taken off every line,
the first one included.  The ranges include the newlines.  This is a
`:range-fn' for `treesit-range-rules'."
  (save-excursion
    (save-restriction
      (widen)
      (let* ((start (treesit-node-start node))
             (end (treesit-node-end node))
             (beg (min end (+ start 3)))
             (stop (if (and (<= beg (- end 2))
                            (string= (buffer-substring-no-properties
                                      (- end 2) end)
                                     "-/"))
                       (- end 2)
                     end))
             (indent nil)
             (ranges nil)
             (pos beg))
        (goto-char beg)
        (while (search-forward "\n" stop t)
          (let ((bol (point)))
            (skip-chars-forward " \t" stop)
            (unless (or (>= (point) stop) (eolp))
              (setq indent (min (or indent most-positive-fixnum)
                                (- (point) bol))))))
        (setq indent (or indent 0))
        (while pos
          (goto-char pos)
          (skip-chars-forward " \t" (min stop (+ pos indent)))
          (let ((from (point)))
            (if (search-forward "\n" stop t)
                (setq pos (point))
              (goto-char stop)
              (setq pos nil))
            (when (< from (point))
              (push (cons from (point)) ranges))))
        (or (nreverse ranges) (list (cons beg beg)))))))

(defun elph--doc-comment-markdown-p ()
  "Return non-nil if doc comments can get their Markdown highlighted."
  (and elph-doc-comment-markdown
       (treesit-ready-p 'markdown t)
       (treesit-ready-p 'markdown-inline t)))

(defun elph--doc-comment-embed-language (_node)
  "Return `markdown', the language embedded in doc comments.
This stands for the symbol `markdown' as the `:embed' of
`elph--doc-comment-range-settings'.  The symbol itself does not do,
because once the markdown-mode package is loaded it is also a
function, the command `markdown', and Emacs 31 calls an `:embed'
function to get the language; for `:local' rules it does so even for
commands, and so runs `markdown'."
  'markdown)

(defun elph--doc-comment-range-settings ()
  "Return the `treesit-range-settings' for the Markdown of doc comments."
  (treesit-range-rules
   :embed #'elph--doc-comment-embed-language
   :host elph-language
   :local t
   :range-fn #'elph-doc-comment-text-ranges
   elph-doc-comment-query

   :embed 'markdown-inline
   :host 'markdown
   :local t
   '((inline) @markdown-inline)))

(defvar elph--markdown-font-lock-settings
  (treesit-font-lock-rules
   :language 'markdown
   :feature 'markdown
   :override 'prepend
   '(((atx_heading (atx_h1_marker)) @markdown-ts-heading-1)
     ((atx_heading (atx_h2_marker)) @markdown-ts-heading-2)
     ((atx_heading (atx_h3_marker)) @markdown-ts-heading-3)
     ((atx_heading (atx_h4_marker)) @markdown-ts-heading-4)
     ((atx_heading (atx_h5_marker)) @markdown-ts-heading-5)
     ((atx_heading (atx_h6_marker)) @markdown-ts-heading-6)
     ((setext_heading (setext_h1_underline)) @markdown-ts-heading-1)
     ((setext_heading (setext_h2_underline)) @markdown-ts-heading-2)
     (block_quote) @markdown-ts-block-quote
     (code_fence_content) @markdown-ts-code-block
     (indented_code_block) @markdown-ts-indented-code-block
     (thematic_break) @markdown-ts-thematic-break
     (html_block) @markdown-ts-html-block
     (pipe_table) @markdown-ts-table
     (link_reference_definition (link_label) @markdown-ts-link)
     (link_reference_definition (link_destination)
                                @markdown-ts-link-destination)
     (link_reference_definition (link_title) @markdown-ts-link-destination))

   :language 'markdown
   :feature 'markdown
   :override 'prepend
   '([(atx_h1_marker) (atx_h2_marker) (atx_h3_marker) (atx_h4_marker)
      (atx_h5_marker) (atx_h6_marker) (setext_h1_underline)
      (setext_h2_underline) (block_quote_marker)
      (fenced_code_block_delimiter)]
     @markdown-ts-delimiter
     [(list_marker_star) (list_marker_plus) (list_marker_minus)
      (list_marker_dot) (list_marker_parenthesis)]
     @markdown-ts-list-marker
     (info_string (language) @markdown-ts-language-keyword))

   :language 'markdown-inline
   :feature 'markdown
   :override 'prepend
   '((code_span) @markdown-ts-code-span
     (emphasis) @markdown-ts-emphasis
     (strong_emphasis) @markdown-ts-bold
     (strikethrough) @markdown-ts-strikethrough
     (inline_link (link_text) @markdown-ts-link)
     (full_reference_link (link_text) @markdown-ts-link)
     (collapsed_reference_link (link_text) @markdown-ts-link)
     (shortcut_link (link_text) @markdown-ts-link)
     (image (image_description) @markdown-ts-link)
     (link_destination) @markdown-ts-link-destination
     (inline_link (link_title) @markdown-ts-link-destination)
     [(uri_autolink) (email_autolink)] @markdown-ts-link
     (html_tag) @markdown-ts-html-tag
     (latex_block) @markdown-ts-latex)

   :language 'markdown-inline
   :feature 'markdown
   :override 'prepend
   '([(emphasis_delimiter) (code_span_delimiter)] @markdown-ts-delimiter
     (inline_link ["[" "]" "(" ")"] @markdown-ts-delimiter)
     (full_reference_link ["[" "]"] @markdown-ts-delimiter)
     (collapsed_reference_link ["[" "]"] @markdown-ts-delimiter)
     (shortcut_link ["[" "]"] @markdown-ts-delimiter)
     (image ["!" "[" "]" "(" ")"] @markdown-ts-delimiter)))
  "`treesit-font-lock-settings' for the Markdown of doc comments.
They add the faces of `markdown-ts-mode' to `font-lock-doc-face'.")

;;;; Indentation:

(defcustom elph-indent-offset 2
  "Number of spaces for each indentation step in `elph-mode'."
  :type 'natnum
  :safe #'natnump
  :group 'elph)

(defcustom elph-indent-signature-offset 4
  "Number of spaces to indent a declaration's signature by, when wrapped.

Lean's style guide indents the continuation of a wrapped signature twice
as far as the declaration's body, so that the two can be told apart:

  theorem foo (n : Nat) :
      0 < n + 1 := by
    omega

Set this to the value of `elph-indent-offset' to indent both alike."
  :type 'natnum
  :safe #'natnump
  :group 'elph)

(defconst elph--opener-regexp
  (rx (or (seq symbol-start
               (or "by" "do" "else" "from" "then" "where" "with")
               symbol-end)
          "," "(" "[" "{" ":=" "<-" "=>" "←" "↦" "⟨"))
  "Regular expression matching tokens that open a continuation line.

Used by `elph--indent-fallback' only, hence the deliberately small set:
these are the line endings after which Lean code is indented further.")

(defun elph--indent-keep (&rest _)
  "Return nil, which leaves the indentation of the current line alone.

Tree-sitter skips a line whose offset is nil.  This is the right answer
whenever the parse tree cannot tell a genuine continuation line from a
statement that the grammar merely failed to recognize: Lean's whitespace
is significant, so guessing wrong changes what the code means."
  nil)

(defun elph--indent-signature-p (node parent &rest _)
  "Return non-nil if NODE continues the signature of declaration PARENT.
That is a binder, the `:' before the type, the type itself, or what a
structure extends."
  (and (string-match-p elph--declaration-regexp
                       (or (treesit-node-type parent) ""))
       (or (member (treesit-node-field-name node) '("type" "extends"))
           (member (treesit-node-type node) '(":" "extends"))
           (string-match-p elph--binder-regexp (treesit-node-type node)))))

(defconst elph--indent-prefix-regexp
  (rx bos (or "attributes" "doc_comment" "modifier") eos)
  "Regular expression matching nodes that may come before a declaration.")

(defun elph--indent-prefix-p (node parent &rest _)
  "Return non-nil if NODE follows only the prefix of PARENT.

A command, declaration or field begins with its doc comment, attributes
and modifiers, each of which may be on a line of its own, and those
lines and the one that the command proper begins on all share a column:

  /-- Doc. -/
  @[simp]
  private theorem foo : True := trivial"
  (and node
       (not (string-match-p elph--continuation-regexp
                            (or (treesit-node-type parent) "")))
       (treesit-node-prev-sibling node)
       (let ((sibling (treesit-node-prev-sibling node))
             (prefix t))
         (while (and sibling prefix)
           (setq prefix (string-match-p elph--indent-prefix-regexp
                                        (treesit-node-type sibling))
                 sibling (treesit-node-prev-sibling sibling)))
         prefix)))

(defun elph--indent-wrapper-body-p (_node parent &rest _)
  "Return non-nil if PARENT is an `in' form, which qualifies a command.

Such a command is a command in its own right and stays in the column of
the command that qualifies it:

  set_option maxHeartbeats 1000000 in
  theorem foo : True := trivial"
  (equal (treesit-node-type parent) "in_command"))

(defun elph--indent-text-p (node parent bol &rest _)
  "Return non-nil if the line at BOL continues a comment or a string.

A line in the middle of a multi-line comment or string literal has no
NODE of its own, since the enclosing token started earlier; in that case
PARENT is the token itself."
  (let ((node (or node parent (treesit-node-at bol elph-language))))
    (and node
         (string-match-p elph--text-regexp (treesit-node-type node))
         (< (treesit-node-start node) bol))))

(defun elph--indent-blank-p (_node _parent bol &rest _)
  "Return non-nil if the line at BOL holds nothing but whitespace."
  (save-excursion
    (goto-char bol)
    (looking-at-p "[[:blank:]]*$")))

(defconst elph--indent-island-regexp
  (rx bos (or "alternative" "binding" "declaration" "field" "inductive"
              "item" "module" "structure" "tactic")
      eos)
  "Regular expression matching nodes that bound the search for a parse error.

The grammar confines an error to the command, tactic or block item that
it is in, so an error outside one of these says nothing about the
structure within it.  Treating these nodes as islands is what keeps a
single unparsable construct from disabling indentation for a whole
file; see `elph--indent-error-p'.")

(defun elph--indent-error-p (node parent bol &rest _)
  "Return non-nil if the line at BOL lies in a region the parser rejected.

The Lean grammar covers the language approximately — notations and
commands that it does not know may well confuse it — so stretches of
perfectly valid Lean can end up under an ERROR node.  There is no tree
to reason about there, and a wrong guess would cascade down the rest
of the buffer, so such lines are left exactly as their author wrote
them.

Only errors that actually enclose the line count.  The search stops at
the nearest node of `elph--indent-island-regexp', because tree-sitter
recovers from an error by widening the node that contains it: one
misparsed tactic would otherwise leave every line around it
untouched."
  (unless (elph--indent-blank-p node parent bol)
    (let ((node (or node parent))
          (error-node nil))
      (while (and node
                  (not error-node)
                  (not (string-match-p elph--indent-island-regexp
                                       (treesit-node-type node))))
        (if (equal (treesit-node-type node) "ERROR")
            (setq error-node node)
          (setq node (treesit-node-parent node))))
      error-node)))

(defun elph--indent-split-p (node parent &rest _)
  "Return non-nil if NODE is a top-level node that is not the first.

The tree of a command (see `elph--command-nodes') has one command at
its top level, unless the grammar split the command in several, as it
does with one that it does not know: such a line is no command of its
own, but neither does the tree tell how it continues the command."
  (and node
       (elph--indent-toplevel-p node parent)
       (let ((sibling (treesit-node-prev-sibling node t))
             (found nil))
         (while (and sibling (not found))
           (setq found (not (string-match-p elph--text-regexp
                                            (treesit-node-type sibling)))
                 sibling (treesit-node-prev-sibling sibling t)))
         found)))

(defun elph--indent-unknown-p (node parent &rest _)
  "Return non-nil if the line of NODE is in a command that the grammar
does not know, such as a user-defined one or an embedded language.
Its structure is a mystery, so its lines are left as they are."
  (let ((node (or node parent))
        (found nil))
    (while (and node (not found))
      (setq found (member (treesit-node-type node) '("command" "embedded"))
            node (treesit-node-parent node)))
    found))

(defun elph--indent-match-alternatives-p (node parent &rest _)
  "Return non-nil if NODE is the alternatives of a `match' PARENT.
Return `standalone' if the `match' is the first thing on its line,
when the alternatives align with it:

  match n with
  | 0 => 1
  | _ => 2

Otherwise its alternatives may align with it as well as be indented
past the line that it is on, and Lean code does both."
  (and node
       (equal (treesit-node-type node) "alternatives")
       (equal (treesit-node-type parent) "match")
       (if (elph--indent-standalone-p parent) 'standalone t)))

(defun elph--indent-match-standalone-p (node parent &rest rest)
  "Return non-nil if NODE is the alternatives of a `match' that begins a line.
See `elph--indent-match-alternatives-p'."
  (eq (apply #'elph--indent-match-alternatives-p node parent rest)
      'standalone))

(defun elph--indent-toplevel-p (_node parent &rest _)
  "Return non-nil if PARENT encloses the current line at the top level.

That is the case when PARENT is the root of the parse tree, which is
normally a `module'.  A parse error anywhere in the buffer can make the
root an ERROR instead, and can nest further ERROR nodes beneath it, so
ERROR nodes on the way up to the root are stepped over: a command sits in
column zero no matter how badly the text around it parsed."
  (let ((node parent))
    (while (and node
                (treesit-node-parent node)
                (equal (treesit-node-type node) "ERROR"))
      (setq node (treesit-node-parent node)))
    (and node (null (treesit-node-parent node)))))

(defun elph--indent-damaged-p (_node parent &rest _)
  "Return non-nil if PARENT, the construct around the current line, is broken.

A construct with a parse error directly inside it has no structure left
to indent from, because its remaining parts may well have been attached
to the wrong node.  Leave such lines alone, just as `elph--indent-error-p'
does with the error itself."
  (seq-find (lambda (child)
              (or (equal (treesit-node-type child) "ERROR")
                  (treesit-node-check child 'missing)))
            (treesit-node-children parent)))

(defun elph--indent-opens-p ()
  "Return non-nil if the current line ends in a token that opens a block.
See `elph--opener-regexp'."
  (save-excursion
    (goto-char (line-end-position))
    (skip-chars-backward "[:blank:]")
    (looking-back elph--opener-regexp (line-beginning-position))))

(defun elph--indent-fallback (_node _parent bol &rest _)
  "Return the column to indent the line at BOL to, ignoring the parse tree.

Tree-sitter cannot help on an empty line, since there is no node to
anchor against.  Continue the indentation of the previous non-empty
line instead, one step further if that line ends in an opening token."
  (save-excursion
    (goto-char bol)
    (while (and (zerop (forward-line -1))
                (looking-at-p "[[:blank:]]*$")))
    (back-to-indentation)
    (if (elph--indent-opens-p)
        (+ (current-column) elph-indent-offset)
      (current-column))))

(defconst elph--statement-parent-regexp
  (rx bos (or "alternative" "alternatives" "bindings" "branch" "bullet"
              "by" "case" "declaration" "decreasing_by" "do" "fields"
              "in_command" "inductive" "initialize" "item" "module"
              "structure" "tactic" "value")
      eos)
  "Regular expression matching nodes whose children can begin a statement.

A child of such a node that opens a line of its own begins something
new — a command, a structure field, a tactic — rather than continuing a
construct begun on an earlier line, and so is a sound place to indent
from; see `elph--indent-anchor'.

The grammar does not enumerate Lean's tactic vocabulary, but it does
model the blocks around a tactic, so a tactic block is a sequence of
`tactic' nodes.  A `tactic', a `do' item and a `value' belong here
because the terms in them are flat sequences of tokens, any of which
may begin a line of its own and include a nested block.")

(defconst elph--anchor-regexp
  (rx bos (or "alternative" "bindings" "branch" "bullet" "by" "case"
              "decreasing_by" "do" "fields" "match")
      eos)
  "Regular expression matching nodes that set an indentation base.

Unlike the nodes of `elph--statement-parent-regexp', these do so even
when their own parent is in the middle of a construct, because a block
that opens a line indents its contents relative to itself.  That
includes the alternatives of a definition by pattern matching, whose
blocks indent from their `|':

  def f : List Nat → IO Unit
    | [] => pure ()
    | x :: xs => do
      IO.println x
      f xs")

(defun elph--indent-standalone-p (node)
  "Return non-nil if NODE is the first thing on its line.
The bullet that focuses a goal does not count, so that the first
tactic after it is the first thing on its line:

  · simp at h
    exact h"
  (save-excursion
    (goto-char (treesit-node-start node))
    (looking-back (rx bol (* blank) (? (any "·•.") (+ blank)))
                  (line-beginning-position))))

(defun elph--indent-anchor (_node parent &rest _)
  "Return the position of the statement enclosing PARENT.

Like the `standalone-parent' preset, this walks up from PARENT until it
finds a node that begins its own line.  Unlike that preset, it walks on
past a node that merely continues a construct begun on an earlier line,
which is what tells a block's body apart from a wrapped signature:

  theorem foo (n : Nat) :
      0 < n + 1 := by
    omega

The `0 < …' of the signature does begin its own line, yet `omega' is
part of the statement that `theorem' begins, and indents from there."
  (let ((node parent)
        (anchor nil))
    (while (and node (not anchor))
      (when (and (elph--indent-standalone-p node)
                 (or (string-match-p elph--anchor-regexp
                                     (treesit-node-type node))
                     ;; A child of the root always begins a statement,
                     ;; whether the root parsed as a `module' or, after an
                     ;; error, as an ERROR; see `elph--indent-toplevel-p'.
                     (elph--indent-toplevel-p nil (treesit-node-parent node))
                     (string-match-p
                      elph--statement-parent-regexp
                      (or (treesit-node-type (treesit-node-parent node))
                          "module"))))
        (setq anchor (treesit-node-start node)))
      (setq node (treesit-node-parent node)))
    (or anchor (point-min))))

(defconst elph--sequence-regexp
  (rx bos (or "alternative" "alternatives" "bindings" "branch" "bullet"
              "by" "case" "decreasing_by" "do" "fields" "initialize")
      eos)
  "Regular expression matching nodes whose children form a block.

Lean lays such a block out by its first element: every later element
that begins a line has to begin in the very same column (Lean's
`colEq'), however deep the block itself is nested.")

(defun elph--indent-line-head (pos parser)
  "Return the node that begins the line of POS in the tree of PARSER, or nil.
That is the largest node that starts where the line's text does, short
of the root.  A keyword there, such as the `else' of an `if', stands
for the construct it belongs to, so its parent is returned instead."
  (let* ((root (treesit-parser-root-node parser))
         (bol (save-excursion (goto-char pos) (back-to-indentation) (point)))
         (leaf (treesit-node-at bol parser))
         (head (and leaf
                    (= (treesit-node-start leaf) bol)
                    (treesit-parent-while
                     leaf (lambda (node)
                            (and (= (treesit-node-start node) bol)
                                 (not (treesit-node-eq node root))))))))
    (if (and head (not (treesit-node-check head 'named)))
        (treesit-node-parent head)
      head)))

(defun elph--indent-block-anchor (node parent &rest rest)
  "Return where the first element of block PARENT is indented from.

PARENT is a `by' or `do' block, and NODE its first element on a line of
its own.  Lean style indents that one step past the line where the
block opens, if what begins that line also contains the block:

  append_inj h <| Nat.add_right_cancel <| by
    simp at h

  if h : n < l.length then by
    simp_all

Otherwise the line has ended before the block opened, as a wrapped
signature ends with its `:=', and the block belongs to the statement
around it instead; see `elph--indent-anchor':

  theorem foo (n : Nat) :
      0 < n + 1 := by
    omega

If the line begins with the `·' of a focused goal, the step counts from
the tactic after it.  Where the parser could not make sense of what
begins the line, trust the line, and likewise where that is a token
of a term or an item that the grammar leaves flat, as it does with a
`for' loop:

  for x in xs do
    IO.println x

REST is passed on."
  (let* ((head (elph--indent-line-head (treesit-node-start parent)
                                       (treesit-node-parser parent))))
    (if (and head
             (or (equal (treesit-node-type head) "ERROR")
                 (>= (treesit-node-end head) (treesit-node-end parent))
                 ;; Not a `type', since the line is then part of a
                 ;; signature, which the block does not continue.
                 (string-match-p (rx bos (or "item" "tactic" "value") eos)
                                 (or (treesit-node-type
                                      (treesit-node-parent head))
                                     ""))))
        (save-excursion
          ;; Not the start of HEAD, which may be on an earlier line.
          (goto-char (treesit-node-start parent))
          (back-to-indentation)
          (if (looking-at "[·•.][[:blank:]]+")
              (match-end 0)
            (point)))
      (apply #'elph--indent-anchor node parent rest))))

(defun elph--indent-prev-element (node parent &rest _)
  "Return the element of block PARENT before NODE that begins a line, or nil.
PARENT is a node of `elph--sequence-regexp', or a pair of brackets,
where the lines of a term wrapped within align with each other in
whatever column its author chose for the first:

  simp only [foo, bar,
    baz, qux,
    quux]

Comments do not count: they may sit in any column."
  (when (and node parent
             (or (string-match-p elph--sequence-regexp
                                 (treesit-node-type parent))
                 (string-match-p elph--bracket-node-regexp
                                 (treesit-node-type parent))))
    (let ((sibling (treesit-node-prev-sibling node t)))
      (while (and sibling
                  (or (string-match-p elph--text-regexp
                                      (treesit-node-type sibling))
                      (not (elph--indent-standalone-p sibling))))
        (setq sibling (treesit-node-prev-sibling sibling t)))
      sibling)))

(defun elph--indent-prev-element-start (node parent &rest _)
  "Return the start of the `elph--indent-prev-element' of NODE in PARENT."
  (treesit-node-start (elph--indent-prev-element node parent)))

;; Note that the regular expressions of `node-is', `parent-is' and
;; `n-p-gp' are not anchored, so each of them has to anchor itself.

(defvar elph-indent-rules
  `((,elph-language
     ;; Prose is the author's to lay out, not ours.
     (elph--indent-text-p column-0 elph--indent-keep)

     ;; Likewise whatever the parser could not make sense of.
     (elph--indent-error-p column-0 elph--indent-keep)

     ;; An empty line has no node to anchor against.  Anchor at column
     ;; zero and let the offset compute the whole column.
     (elph--indent-blank-p column-0 elph--indent-fallback)

     ;; Any other line that no node begins — one starting in the middle
     ;; of a token, say — is none of our business either.
     (no-node column-0 elph--indent-keep)

     ;; A closing bracket aligns with the line that opened it.
     ((node-is ,elph--closer-regexp) parent-bol 0)

     ;; `then' and `else' align with the `if' they belong to.
     ((node-is ,(rx bos (or "then" "else") eos)) parent-bol 0)

     ;; Commands always start in column zero, error or no error, but a
     ;; command that the grammar split is a mystery.
     (elph--indent-split-p column-0 elph--indent-keep)
     (elph--indent-toplevel-p column-0 0)

     ;; A command qualified by `set_option … in' or `open … in' keeps the
     ;; column of the qualifier rather than indenting under it.
     (elph--indent-wrapper-body-p parent-bol 0)

     ;; Below this point every rule reasons about the shape of the
     ;; parse tree, so stop here if that shape is not to be trusted, or
     ;; if there is none.
     (elph--indent-damaged-p column-0 elph--indent-keep)
     (elph--indent-unknown-p column-0 elph--indent-keep)

     ;; Doc comments, attributes and modifiers sit on the declaration's
     ;; own column, and so does the declaration after them.
     (elph--indent-prefix-p parent-bol 0)

     ;; A `where' clause that opens its own line aligns with the
     ;; declaration it closes over.  A `deriving' clause may as well be
     ;; indented, and Lean code does both.
     ((node-is ,(rx bos "where" eos)) elph--indent-anchor 0)
     ((node-is ,(rx bos "deriving" eos)) column-0 elph--indent-keep)

     ;; The `|' of a `match ... with', or of an `induction'/`cases'
     ;; tactic, aligns with the line that introduces it, whereas the
     ;; equations of a `def' are indented below it.  See
     ;; `elph--indent-match-alternatives-p'.
     (elph--indent-match-standalone-p parent-bol 0)
     (elph--indent-match-alternatives-p column-0 elph--indent-keep)
     ((n-p-gp ,(rx bos "alternative" eos) ,(rx bos "tactic" eos) nil)
      parent-bol 0)

     ;; A block's later elements align with an earlier one on a line of
     ;; its own, which is where Lean requires them to be, wherever the
     ;; block itself starts; see `elph--sequence-regexp'.  Likewise
     ;; the lines of a term wrapped within brackets.
     (elph--indent-prev-element elph--indent-prev-element-start 0)

     ;; The first element of a block: a tactic block (`by'), a monadic
     ;; block (`do'), the branch of an `if', the body of an alternative.
     ;; These usually open at the end of a line, so anchor on that line
     ;; or on the statement around it; see `elph--indent-block-anchor'.
     ((parent-is ,elph--block-regexp)
      elph--indent-block-anchor elph-indent-offset)

     ;; Binders and result types continue a declaration's signature.
     (elph--indent-signature-p
      elph--indent-anchor elph-indent-signature-offset)

     ;; `where' clauses, i.e. structure fields and auxiliary
     ;; definitions.
     ((parent-is ,elph--where-regexp)
      elph--indent-anchor elph-indent-offset)

     ;; Bodies, clauses and constructors of a declaration.
     ((parent-is ,elph--declaration-regexp)
      elph--indent-anchor elph-indent-offset)

     ;; Terms within a pair of brackets.
     ((parent-is ,elph--bracket-node-regexp)
      parent-bol elph-indent-offset)

     ;; Leave continuation lines as they are; see `elph--indent-keep'.
     ((parent-is ,elph--continuation-regexp)
      parent-bol elph--indent-keep)

     (catch-all parent-bol elph-indent-offset)))
  "`treesit-simple-indent-rules' for `elph-mode'.")

;;;;; Commands:

;; Tree-sitter recovers from a parse error by widening the node around
;; it, and the Lean grammar misparses a good deal of valid Lean, so one
;; misparsed declaration can disturb the tree of the ones after it.
;; ELPH therefore indents each line by a parse tree of its top-level
;; command alone, from a parser restricted to the command's extent.
;; Commands are found lexically, by the lines that begin in column 0,
;; so that this works without a Lean server and in code it has not
;; processed yet.

(defconst elph--command-continuation-regexp
  (rx (or "--" "|"
          (seq "/-" (not "-"))
          (seq (or "where" "deriving" "with" "termination_by"
                   "decreasing_by")
               symbol-end)))
  "Regular expression matching column-0 text that does not begin a command.

These are comments other than doc comments, which go with the command
before them, and the clauses that continue a declaration, which may
begin in column 0 too:

  def f : Nat → Nat
  | 0 => 0
  | n + 1 => n")

(defun elph--command-start-p ()
  "Return non-nil if the line at point begins a top-level command.

That is a line that begins in column 0, outside of any comment or
string, with neither a continuation (see
`elph--command-continuation-regexp') nor the declaration of an
attribute line or a doc comment right above it, which begin the
command themselves."
  (save-excursion
    (forward-line 0)
    ;; Not [:space:], which follows the syntax table, where a newline
    ;; ends a comment rather than being whitespace.
    (and (looking-at-p "[^ \t\n]")
         (not (looking-at-p elph--command-continuation-regexp))
         (not (nth 8 (syntax-ppss)))
         (not (and (zerop (forward-line -1))
                   (or (looking-at-p "@\\[")
                       (progn
                         (goto-char (line-end-position))
                         (skip-chars-backward "[:blank:]")
                         (and (looking-back "-/" (line-beginning-position))
                              (when-let* ((comment (nth 8 (syntax-ppss
                                                           (- (point) 2)))))
                                (goto-char comment)
                                (looking-at-p "/--"))))))))))

(defun elph--command-bounds (pos)
  "Return (BEG . END), the extent of the top-level command around POS.
It runs from the line that begins it, see `elph--command-start-p', to
the beginning of the next such line, or the end of the buffer."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char pos)
      (forward-line 0)
      (while (and (not (bobp)) (not (elph--command-start-p)))
        (forward-line -1))
      (let ((beg (point)))
        (forward-line 1)
        (while (and (not (eobp)) (not (elph--command-start-p)))
          (forward-line 1))
        (cons beg (point))))))

(defun elph--command-parser (bounds)
  "Return a Lean parser restricted to BOUNDS, a (BEG . END).
There is one such parser per buffer, tagged `elph-indent' so that
`treesit-parser-list' leaves it out and font-lock never sees it.  It
only reparses when BOUNDS change, so indenting the lines of one command
in turn parses that command once."
  (let ((parser (treesit-parser-create elph-language nil nil 'elph-indent))
        (ranges (list bounds)))
    ;; Emacs does not keep included ranges up to date with edits, so
    ;; set them anew from the command's current extent.
    (unless (equal (treesit-parser-included-ranges parser) ranges)
      (treesit-parser-set-included-ranges parser ranges))
    parser))

(defun elph--command-nodes (bol)
  "Return (NODE . PARENT) for the line at BOL in the tree of its command.
NODE and PARENT are as `treesit-indent-function' takes them, but from
the parser of `elph--command-parser' rather than the buffer's."
  (let* ((parser (elph--command-parser (elph--command-bounds bol)))
         (root (treesit-parser-root-node parser))
         (leaf (treesit-node-at bol parser))
         (node (and leaf
                    (= (treesit-node-start leaf) bol)
                    (treesit-parent-while
                     leaf (lambda (node)
                            (and (= (treesit-node-start node) bol)
                                 (not (treesit-node-eq node root))))))))
    (cons node (if node
                   (treesit-node-parent node)
                 (treesit-node-on bol bol parser)))))

;;;;; Protection:

(defcustom elph-indent-keep-checked t
  "Whether indentation leaves alone the lines that Lean has accepted.

Lean's layout is significant: in code that Lean accepted, every line
is in a column that works, and moving it can change what the code
means, say by moving a tactic into or out of a nested block.  If this
is non-nil, `indent-region', electric indentation and the like leave a
line alone if the Lean server has processed its command without error
and the line has not changed since; see `elph-checked-p'.  An explicit
\\[indent-for-tab-command] on a line still indents it, see
`elph-indent-cycle', and blank lines are indented anyway.

Without a Lean server, nothing is left alone."
  :type 'boolean
  :safe #'booleanp
  :group 'elph)

(declare-function elph-checked-p "elph-checked" (pos beg end))

(defvar elph--indent-explicit nil
  "Non-nil while a command indents the current line explicitly.
`elph-indent-line' binds it for `elph-indent-cycle-commands'.")

(defun elph--indent-protected-p (bol)
  "Return non-nil if the line at BOL is to be left alone.
See `elph-indent-keep-checked'."
  (and elph-indent-keep-checked
       (not elph--indent-explicit)
       (not (elph--indent-blank-p nil nil bol))
       (fboundp 'elph-checked-p)
       (let ((bounds (elph--command-bounds bol)))
         (elph-checked-p (save-excursion (goto-char bol) (line-end-position))
                         (car bounds) (cdr bounds)))))

(defun elph--indent (node parent bol)
  "Return (ANCHOR . OFFSET) for the line at BOL, by `elph-indent-rules'.

This is the `treesit-indent-function' of `elph-mode'.  It returns
(nil . nil), which leaves the line alone, if it is protected (see
`elph-indent-keep-checked').  Otherwise it applies the rules to the
tree of the line's command alone (see `elph--command-nodes'), and
falls back to NODE and PARENT, from the buffer's tree, only if there
is none."
  (if (elph--indent-protected-p bol)
      (cons nil nil)
    (pcase-let ((`(,command-node . ,command-parent) (elph--command-nodes bol)))
      (if command-parent
          (treesit-simple-indent command-node command-parent bol)
        (treesit-simple-indent node parent bol)))))

;;;;; Cycling:

(defcustom elph-indent-cycle t
  "Whether repeating \\[indent-for-tab-command] cycles the indentation.

Lean's layout is significant, and after the last line of a nested
block it is ambiguous which enclosing block the next line belongs to:

  theorem foo : p ∧ q := by
    constructor
    · exact hp
    |              ← column 4 continues the focused goal,
                     column 2 moves on to the next one

Neither the parse tree nor the Lean server can tell, since the line
has not been written yet.  If this is non-nil, the first
\\[indent-for-tab-command] indents as `elph-indent-rules' say, and
each immediately repeated one moves the line on to the next plausible
column, from the deepest to column 0, then wraps around; see
`elph--indent-candidates'."
  :type 'boolean
  :safe #'booleanp
  :group 'elph)

(defcustom elph-indent-cycle-commands '(indent-for-tab-command)
  "Commands whose immediate repetition cycles the indentation.
See `elph-indent-cycle'."
  :type '(repeat symbol)
  :group 'elph)

(defun elph--indent-computed ()
  "Return the column `elph-indent-rules' give the current line, or nil.
Nil means that the rules leave the line alone; see `elph--indent-keep'."
  (pcase (treesit--indent-1)
    (`(,(and anchor (pred integer-or-marker-p))
       . ,(and offset (pred integerp)))
     (save-excursion
       (goto-char anchor)
       (+ (current-column) offset)))))

(defun elph--indent-levels ()
  "Return the columns of the blocks open before the current line.

These are, deepest first: one step past the previous line if that
ends in an opening token (see `elph--opener-regexp'); the column
after the `·' of the previous line, if it focuses a goal; the
previous line's own column; the column of each earlier line that is
indented less than every line after it; and finally column 0.  The
step past an opening token counts from after the `·', if any.  Blank
lines and lines inside or starting with a comment do not count."
  (save-excursion
    (forward-line 0)
    (let ((levels nil)
          (limit nil))
      (while (and (not (eql limit 0))
                  (zerop (forward-line -1)))
        (unless (or (looking-at-p "[[:blank:]]*\\(?:--\\|$\\)")
                    (nth 8 (syntax-ppss)))
          (back-to-indentation)
          (let ((column (current-column)))
            (when (or (null limit) (< column limit))
              (when (null limit)
                ;; The tactics of a focused goal align with the first
                ;; one, after the `·', and a block opened at the end of
                ;; the line goes deeper than that.
                (let ((base (if (looking-at "[·.][[:blank:]]+")
                                (save-excursion (goto-char (match-end 0))
                                                (current-column))
                              column)))
                  (when (elph--indent-opens-p)
                    (push (+ base elph-indent-offset) levels))
                  (unless (= base column)
                    (push base levels))))
              (push column levels)
              (setq limit column)))))
      (unless (eql limit 0)
        (push 0 levels))
      (nreverse levels))))

(defun elph--indent-candidates ()
  "Return the columns the current line may be indented to, in cycle order.
The first is the one `elph-indent-rules' give, or the current column
if they leave the line alone; then come `elph--indent-levels'."
  (delete-dups (cons (or (elph--indent-computed) (current-indentation))
                     (elph--indent-levels))))

(defvar-local elph--indent-cycle-state nil
  "(BOL TICK . CANDIDATES) of the last indentation, or nil.
BOL is the beginning of the line indented, TICK the
`buffer-chars-modified-tick' right after.  Cycling continues only
while both still hold.")

(defun elph--indent-line-to (column)
  "Indent the current line to COLUMN, keeping point on the same text."
  (if (<= (current-column) (current-indentation))
      (indent-line-to column)
    (save-excursion (indent-line-to column))))

(defun elph-indent-line ()
  "Indent the current line; cycle through the candidates on repetition.
This is the `indent-line-function' of `elph-mode'.  See
`elph-indent-cycle'.  The commands of `elph-indent-cycle-commands'
indent even a line that `elph-indent-keep-checked' protects."
  (let* ((elph--indent-explicit
          (memq this-command elph-indent-cycle-commands))
         (bol (line-beginning-position))
         (state elph--indent-cycle-state)
         (candidates
          (if (and elph-indent-cycle
                   state
                   (memq this-command elph-indent-cycle-commands)
                   (eq this-command last-command)
                   (= (nth 0 state) bol)
                   (= (nth 1 state) (buffer-chars-modified-tick)))
              ;; Repeated: the next candidate after the current column.
              (let* ((all (cddr state))
                     (rest (cdr (memql (current-indentation) all))))
                (cons (car (or rest all)) all))
            (let ((all (elph--indent-candidates)))
              (cons (car all) all)))))
    (elph--indent-line-to (car candidates))
    (setq elph--indent-cycle-state
          (cons bol (cons (buffer-chars-modified-tick) (cdr candidates))))
    nil))

;;;; Navigation:

(defconst elph--defun-regexp
  (rx bos (or "declaration" "inductive" "structure") eos)
  "Regular expression matching nodes that `elph-mode' treats as defuns.

These nodes span the declaration together with its doc comment,
attributes and modifiers, all of which belong to the defun.")

(defun elph--named-node-p (node)
  "Return non-nil if NODE is a named node.

Some keyword tokens of the Lean grammar share their type name with the
rule they introduce: both the `namespace' command and the literal
`namespace' that opens it have node type \"namespace\".  Matching node
types by regular expression alone therefore picks up bare keywords as
well."
  (treesit-node-check node 'named))

(defun elph--declaration-kind (node)
  "Return the keyword of the declaration NODE, such as \"theorem\", or nil."
  (when-let* ((kind (treesit-node-child-by-field-name node "kind")))
    (treesit-node-text kind t)))

(defun elph--theorem-p (node)
  "Return non-nil if NODE declares a theorem."
  (member (elph--declaration-kind node) '("lemma" "theorem")))

(defun elph--definition-p (node)
  "Return non-nil if NODE declares a constant other than a theorem.
That excludes examples, which declare nothing."
  (not (member (elph--declaration-kind node) '("example" "lemma" "theorem"))))

(defconst elph--imenu-settings
  `(("Namespace" ,(rx bos (or "namespace" "section") eos)
     elph--named-node-p nil)
    ("Type" ,(rx bos (or "inductive" "structure") eos)
     nil nil)
    ("Theorem" ,(rx bos "declaration" eos)
     elph--theorem-p nil)
    ("Definition" ,(rx bos "declaration" eos)
     elph--definition-p nil))
  "`treesit-simple-imenu-settings' for `elph-mode'.")

(defconst elph--outline-regexp
  (rx bos (or "declaration" "inductive" "namespace" "section" "structure")
      eos)
  "Regular expression matching nodes that `elph-mode' outlines.")

(defun elph-outline-p (node)
  "`treesit-outline-predicate' for `elph-mode'.

Return non-nil if NODE should become a heading of `outline-minor-mode'."
  (and (elph--named-node-p node)
       (string-match-p elph--outline-regexp
                       (treesit-node-type node))))

(defun elph-defun-name (node)
  "`treesit-defun-name-function' for `elph-mode'.

Return the name that NODE declares, as a string, or nil if it declares
none."
  (if-let* ((name (treesit-node-child-by-field-name node "name")))
      (treesit-node-text name t)
    (pcase (treesit-node-type node)
      ;; The name of a namespace or section is its only child.
      ((or "namespace" "section")
       (when-let* ((name (treesit-node-child node 0 t)))
         (treesit-node-text name t)))
      ("declaration"
       (pcase (elph--declaration-kind node)
         ("example" "example")
         ;; An anonymous instance is identified by the class it
         ;; inhabits.
         ("instance"
          (when-let* ((type (treesit-node-child-by-field-name node "type")))
            (string-trim (treesit-node-text type t)))))))))

;;;; Auxiliary Functions and Commands:

(defun elph-comment-insert ()
  "`comment-insert-comment-function' for `elph-mode'."
  (interactive)
  (if (save-excursion (beginning-of-line)
                      (looking-at-p "[[:blank:]]*$"))
      (progn
        ;; Respect users who set `comment-start' to "--".
        (insert comment-start " ")
        ;; Respect users who set `comment-end' to "".
        (unless (length= comment-end 0)
          (save-excursion
            (insert " " comment-end))))
    (end-of-line)
    (unless (looking-back "[[:blank:]]" (1- (point)))
      (insert " "))
    (insert "-- ")))

(defun elph--comment-start-at-point ()
  "Return the start of the comment around point, or nil.
Point counts as in a comment on the opening delimiter too."
  (or (let ((ppss (syntax-ppss)))
        (and (nth 4 ppss) (nth 8 ppss)))
      (and (looking-at-p "/-\\|--") (point))
      (and (eq (char-after) ?-)
           (memq (char-before) '(?/ ?-))
           (1- (point)))))

(defun elph--fill-block-comment (com-beg justify)
  "Fill the paragraph at point of the block comment at COM-BEG.
Maybe JUSTIFY.  Never touch text outside of the comment, nor the
lines that hold nothing but a delimiter."
  (let* ((com-end (save-excursion
                    (goto-char com-beg)
                    (if (forward-comment 1) (point) (point-max))))
         (beg (save-excursion
                (goto-char com-beg)
                (skip-chars-forward "/!-")
                (if (looking-at-p "[[:blank:]]*$")
                    (line-beginning-position 2)
                  com-beg)))
         (end (save-excursion
                (goto-char com-end)
                (when (looking-back "-/" (- (point) 2))
                  (backward-char 2))
                (if (looking-back "^[[:blank:]]*" (line-beginning-position))
                    (max beg (1- (line-beginning-position)))
                  com-end))))
    (save-excursion
      (save-restriction
        (narrow-to-region beg end)
        (goto-char (max beg (min end (point))))
        (let ((par-beg (save-excursion
                         (end-of-line)
                         (if (re-search-backward "^[[:blank:]]*$" nil t)
                             (line-beginning-position 2)
                           (point-min))))
              (par-end (save-excursion
                         (beginning-of-line)
                         (if (re-search-forward "^[[:blank:]]*$" nil t)
                             (max (point-min) (1- (line-beginning-position)))
                           (point-max)))))
          (when (< par-beg par-end)
            (fill-region par-beg par-end justify)))))))

(defun elph-fill-paragraph (&optional justify)
  "Fill comment paragraph at point.  Maybe JUSTIFY.
Outside of comments, do nothing: filling would break Lean code."
  (interactive)
  (let ((com-beg (elph--comment-start-at-point)))
    (cond
     ((null com-beg))
     ((eq (char-after com-beg) ?/)
      (elph--fill-block-comment com-beg justify))
     (t
      ;; `fill-comment-paragraph' fills prefixed comments well, when
      ;; configured correctly.
      (let ((comment-start "--") (comment-end "")
            (comment-start-skip "--+[[:blank:]]*"))
        ;; For some reason, "" is used as fill-prefix by
        ;; `fill-comment-paragraph' when point is at --|.  Avoid
        ;; this misbehavior by moving point forward one char.
        (and (not (eolp))
             (looking-back "--" (max (- (point) 2) (point-min)))
             (forward-char))
        (fill-comment-paragraph justify))))
    ;; Returning non-nil keeps `fill-paragraph' from filling the code
    ;; around the comment by itself.
    t))

;;;; Preparation:

;; Our goal is to avoid loading `elph-eglot' / `eglot' until the user
;; calls one of their autoloaded commands.  We are lucky that
;; `eglot-server-initialized-hook' and `eglot-managed-mode-hook' are
;; initialized to nil, in usual Emacs manner.  Thus, it's fine to call
;; `add-hook' on them, even if they have not been defined as variables
;; yet.

;; We could introduce a hook, with all of the `elph-prepare-*'
;; functions being default members of it, which we could run in the beginning
;; of the definition-body of `elph-mode'.  As mentioned, though, it's
;; uncommon in Emacs to have hooks initialized with non-nil values and
;; some common functions like `add-hook' rely on this practice.  Thus,
;; we use boolean flags instead.

(defcustom elph-input-method "ELPH"
  "Input method of `elph-mode' buffers, or nil for none.

`elph-mode' makes it the buffer's default input method, so that
\\[toggle-input-method] toggles it, and activates it, unless
`elph-input-method-activate' is nil.  The input method \"ELPH\" (see
`elph-input') lets you type \\alpha for α, for example."
  :type '(choice (const :tag "None" nil) mule-input-method-string)
  :group 'elph)

(defcustom elph-input-method-activate t
  "Whether `elph-mode' activates `elph-input-method'.
If nil, \\[toggle-input-method] still activates it."
  :type 'boolean
  :group 'elph)

(defcustom elph-input-capf t
  "Whether `elph-mode' completes abbreviations at point with Cape.

If non-nil and the optional dependency Cape is installed, `elph-mode'
adds `cape-elph' to `completion-at-point-functions'.  It completes the
abbreviations of the input method \"ELPH\", like \\al before point,
and inserts their translations.  See `elph-input-cape-setup'."
  :type 'boolean
  :group 'elph)

(defun elph-prepare-input ()
  "Prepare `elph-input-method' and `elph-input-capf' for `elph-mode'."
  (interactive)
  (when elph-input-method
    (setq-local default-input-method elph-input-method)
    (when elph-input-method-activate
      (activate-input-method elph-input-method)))
  (when elph-input-capf
    (elph-input-cape-setup)))

(defcustom elph-prepare-eglot t
  "Whether `eglot' should be prepared for `elph-mode'."
  :type 'boolean
  :group 'elph)

(defun elph-prepare-eglot ()
  "Prepare `eglot' for `elph-mode'."
  (interactive)
  (when elph-prepare-eglot
    ;; We want to add an entry to `eglot-server-programs' but we want
    ;; to avoid stricly loading `eglot' here.  Unfortunately, Eglot
    ;; doesn't offer any hook that'd be run before it accesses
    ;; `eglot-server-programs'.  We have no choice but
    ;; `with-eval-after-load'.
    (with-eval-after-load 'eglot
      (require 'elph-eglot))
    (add-hook 'eglot-server-initialized-hook
              #'elph-eglot-configure-when-initialized nil 'local)
    (add-hook 'eglot-managed-mode-hook
              #'elph-eglot-configure-when-managed nil 'local)))

(defcustom elph-prepare-infoview t
  "Whether `elph-infoview-mode' should be prepared for `elph-mode'.

If non-nil, the info view shows the proof state instead of ElDoc: it
is turned on whenever Eglot starts managing the buffer, and off when
it stops.  ElDoc keeps showing everything else."
  :type 'boolean
  :group 'elph)

(defun elph-prepare-infoview ()
  "Prepare `elph-infoview-mode' for `elph-mode'."
  (interactive)
  (when elph-prepare-infoview
    (add-hook 'eglot-managed-mode-hook
              #'elph-infoview-lean-when-managed nil 'local)))

;; Let's use the same interface (a configure-function, a
;; prepare-option and -function) for Flymake too because we don't load
;; or invoke it in `elph-mode' itself.

(defun elph-flymake-configure ()
  "Use Flymake to jump to errors."
  (interactive)
  (setq-local next-error-function
              #'flymake-goto-next-error))

(defcustom elph-prepare-flymake t
  "Whether `flymake-mode' should be prepared for `elph-mode'."
  :type 'boolean
  :group 'elph)

(defun elph-prepare-flymake ()
  "Prepare `flymake-mode' for `elph-mode'."
  (interactive)
  (when elph-prepare-flymake
    (add-hook 'flymake-mode-hook
              #'elph-flymake-configure nil 'local)))

;;;; Mode:

(defcustom elph-mode-hook nil
  "Hook run when entering `elph-mode'."
  :options '(eglot-ensure imenu-add-menubar-index elph-infoview-mode)
  :type 'hook
  :group 'elph)

(defvar-keymap elph-mode-map
  "<remap> <display-local-help>" #'eldoc-doc-buffer
  "C-c C-a" #'toggle-input-method
  "C-c C-c" #'project-compile
  "C-c C-e" #'eglot
  "C-c C-k" #'elph-input-help
  "C-c C-l" #'elph-loogle
  "C-c C-p" #'elph-infoview-pin
  "C-c C-r" #'elph-restart-file
  "C-c C-t" #'elph-infoview-toggle
  "C-c M-p" #'elph-infoview-pin-copy
  "C-c C-v" #'elph-infoview-display)

;;;###autoload
(define-derived-mode elph-mode prog-mode "ELPH"
  "Major mode for Lean, powered by tree-sitter.

\\{elph-mode-map}"
  :syntax-table elph-mode-syntax-table
  ;; Preparations:
  (elph-prepare-input)
  (elph-prepare-eglot)
  (elph-prepare-infoview)
  ;; Paragraphs and filling:
  (setq-local paragraph-start
              "[[:blank:]]*$")
  (setq-local paragraph-separate
              "[[:blank:]]*$")
  (setq-local fill-paragraph-function
              #'elph-fill-paragraph)
  ;; Comments:
  (setq-local comment-end
              "-/")
  (setq-local comment-end-skip
              "[[:space:]]*-/")
  (setq-local comment-insert-comment-function
              #'elph-comment-insert)
  (setq-local comment-padding
              1)
  (setq-local comment-quote-nested ;; Comments may be nested.
              nil)
  (setq-local comment-start
              "/-")
  (setq-local comment-start-skip
              "/-[[:space:]]*")
  (setq-local comment-style
              'multi-line)
  (setq-local comment-use-syntax
              t)
  (setq-local parse-sexp-ignore-comments
              t)
  ;; Compile:
  (setq-local compilation-mode-font-lock-keywords
              nil)
  (setq-local compile-command
              "lake build ")
  ;; Flymake:
  (elph-flymake-configure)
  ;; Tree-sitter:
  (when (elph-grammar-ready-p)
    (setq treesit-primary-parser (treesit-parser-create elph-language))
    ;; Font-lock:
    (setq-local treesit-font-lock-settings
                elph--font-lock-settings)
    (setq-local treesit-font-lock-feature-list
                elph-font-lock-feature-list)
    ;; Markdown in doc comments, parsed by local parsers:
    (when (elph--doc-comment-markdown-p)
      ;; For its faces.
      (require 'markdown-ts-mode)
      (setq-local treesit-font-lock-settings
                  (append elph--font-lock-settings
                          elph--markdown-font-lock-settings))
      (setq-local treesit-range-settings
                  (elph--doc-comment-range-settings)))
    ;; Everything but font-lock is about Lean, even within doc
    ;; comments: navigation, things, outlines and so on.
    (setq-local treesit-language-at-point-function
                (lambda (_pos) elph-language))
    ;; Indentation:
    (setq-local treesit-simple-indent-rules
                elph-indent-rules)
    ;; Apply them to each command's own tree, and not at all to the
    ;; lines that Lean has accepted; see `elph--indent'.
    (setq-local treesit-indent-function
                #'elph--indent)
    ;; Lean's whitespace is significant and never tabulated.
    (setq-local indent-tabs-mode nil)
    ;; Navigation:
    (setq-local treesit-defun-type-regexp
                elph--defun-regexp)
    (setq-local treesit-defun-name-function
                #'elph-defun-name)
    (setq-local treesit-thing-settings
                `((,elph-language
                   (list ,elph--bracket-node-regexp)
                   (text ,elph--text-regexp))
                  ;; Doc comments are text all along, even where a
                  ;; function asks for the node at point of their
                  ;; Markdown parsers, as `forward-sentence' does.
                  ;; They have no lists, but must say so: Emacs signals
                  ;; an error if a thing is missing for the language of
                  ;; the node, as in `treesit-show-paren-data'.
                  (markdown (list ,regexp-unmatchable) (text ""))
                  (markdown-inline (list ,regexp-unmatchable) (text ""))))
    ;; Imenu:
    (setq-local treesit-simple-imenu-settings
                elph--imenu-settings)
    ;; Outline:
    (setq-local treesit-outline-predicate
                #'elph-outline-p)
    (treesit-major-mode-setup)
    ;; Indent as tree-sitter says, but let a repeated TAB cycle through
    ;; the enclosing blocks; see `elph-indent-cycle'.
    (setq-local indent-line-function #'elph-indent-line)
    ;; Fontify with tree-sitter as set up above, except where the Lean
    ;; server's semantic highlighting takes over; see `elph-semantic'.
    (setq-local font-lock-defaults
                '( nil nil nil nil
                   (font-lock-fontify-syntactically-function
                    . elph-semantic-fontify-region)))
    ;; Hideshow folds the bodies of theorems; see `elph-fold'.
    (add-hook 'hs-minor-mode-hook #'elph-fold-setup-hideshow nil t)))

;; Lean language specification requires UTF-8 encoding.
(modify-coding-system-alist 'file "\\.lean\\'" 'utf-8)

;;;; Association:

;;;###autoload
(add-to-list 'auto-mode-alist
             (cons "\\.lean\\'" 'elph-mode))

;;;###autoload
(derived-mode-add-parents 'elph-mode '(lean-ts-mode))

(add-to-list 'project-vc-extra-root-markers
             "lakefile.lean")

(add-to-list 'project-vc-extra-root-markers
             "lakefile.toml")

(defvar org-src-lang-modes)
(defvar markdown-code-lang-modes)

(with-eval-after-load 'org-src
  (add-to-list 'org-src-lang-modes
               (cons "lean" 'elph)))

;; If the code that requires `markdown-mode' grows, we will extract it
;; into a new package that depends on it.  But a single expression is
;; not worth a package.
(with-eval-after-load 'markdown-mode
  (add-to-list 'markdown-code-lang-modes
               (cons "lean" 'elph-mode)))

(provide 'elph)

;;; elph.el ends here
