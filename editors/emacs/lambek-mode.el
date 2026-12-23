;;; lambek-mode.el --- Major mode for the Lambek (.lbk / .lbkc) language -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Lambek Contributors

;; Author: Lambek Contributors
;; Version: 0.1.0
;; Package-Requires: ((emacs "27.1"))
;; Keywords: languages, verification
;; URL: https://github.com/lambek-lang/lambek

;; This file is not part of GNU Emacs.

;;; Commentary:

;; Major mode for editing Lambek (.lbk and .lbkc) source files.
;;
;; Lambek uses a stateless, single-line 3-column syntax:
;;   - Column 0:       Runtime code (fn, layout, pack, sig, static, extern)
;;   - Column 1 (#):   Linear capability rail (Memory, Base, IoWait, Pool, ...)
;;   - Column 2 (##):  Erased pSTT logic/proof rail (def, inductive, quotient,
;;                     subobject, theorem, requires, ensures, invariant, ...)
;;   - Comments (//):  Line comments (never confuse with # / ## rails)
;;
;; Features:
;;   - Column-accurate font-lock mirroring LambekLang's 3-column scanner
;;   - Brace- and rail-aware indentation matching `lambek_lang --fmt'
;;   - Imenu navigation for functions, layouts, packs, sigs, statics, specs,
;;     and theorems
;;   - Interactive visual erasure (`C-c C-g' hides/shows `##' specs; `C-c C-r'
;;     hides/shows `#' capabilities; `C-c C-d' dims `##' specs)
;;   - Formatting (`C-c C-f') and verification (`C-c C-v') via `lambek_lang'

;;; Code:

(require 'compile)
(require 'subr-x)

;;;; Customization

(defgroup lambek nil
  "Major mode for editing Lambek (.lbk / .lbkc) files."
  :prefix "lambek-"
  :group 'languages)

(defgroup lambek-faces nil
  "Faces for `lambek-mode'."
  :prefix "lambek-"
  :group 'lambek)

(defcustom lambek-indent-offset 4
  "Number of spaces for each indentation step in `lambek-mode'."
  :type 'integer
  :safe #'integerp
  :group 'lambek)

(defcustom lambek-compiler-command "lambek_lang"
  "Path or command name for the `lambek_lang' executable.
If not found on variable `exec-path', `lambek-mode' also checks
`.lake/build/bin/lambek_lang' relative to the project root."
  :type 'string
  :group 'lambek)

;;;; Faces

(defface lambek-cap-rail-marker-face
  '((t :inherit font-lock-preprocessor-face :weight bold))
  "Face for the single `#' marker opening Column 1 (capability rail)."
  :group 'lambek-faces)

(defface lambek-cap-rail-face
  '((t :inherit font-lock-preprocessor-face))
  "Base face for Column 1 (`#' linear capability rail) content."
  :group 'lambek-faces)

(defface lambek-ghost-rail-marker-face
  '((t :inherit font-lock-doc-face :weight bold))
  "Face for the `##' marker opening Column 2 (erased pSTT rail)."
  :group 'lambek-faces)

(defface lambek-ghost-rail-face
  '((t :inherit shadow))
  "Base face for Column 2 (`##' erased pSTT specification/proof rail) content."
  :group 'lambek-faces)

(defface lambek-ghost-keyword-face
  '((t :inherit font-lock-keyword-face))
  "Face for keywords inside Column 2 (`##' erased logic/proof rail)."
  :group 'lambek-faces)

(defface lambek-tactic-face
  '((t :inherit font-lock-builtin-face))
  "Face for proof justifications/tactics inside Column 2 (`##')."
  :group 'lambek-faces)

(defface lambek-sort-face
  '((t :inherit font-lock-type-face :weight bold))
  "Face for pSTT sorts (Type, LargeType, Proposition, LargeProposition, Inhabited)."
  :group 'lambek-faces)

(defface lambek-region-face
  '((t :inherit font-lock-variable-name-face))
  "Face for `@cell', `@pool', and `@region' tags."
  :group 'lambek-faces)

(defface lambek-permission-face
  '((t :inherit font-lock-constant-face :weight semi-bold))
  "Face for capability permissions and read regimes (Unique, Uninit, Imm)."
  :group 'lambek-faces)

(defface lambek-number-face
  (if (facep 'font-lock-number-face)
      '((t :inherit font-lock-number-face))
    '((t :inherit font-lock-constant-face)))
  "Face for integer literals."
  :group 'lambek-faces)

(defface lambek-operator-face
  (if (facep 'font-lock-operator-face)
      '((t :inherit font-lock-operator-face))
    '((t :inherit font-lock-builtin-face)))
  "Face for multi-character operators (:=, ->, =>, <->, -*, .., etc.)."
  :group 'lambek-faces)

;;;; Syntax Table

(defvar lambek-mode-syntax-table
  (let ((st (make-syntax-table)))
    ;; // starts a line comment; newline ends it.
    (modify-syntax-entry ?/ ". 12" st)
    (modify-syntax-entry ?\n ">" st)
    ;; Strings use double quotes with backslash escapes.
    (modify-syntax-entry ?\" "\"" st)
    (modify-syntax-entry ?\\ "\\" st)
    ;; Symbol and punctuation characters.
    ;; `#' and `##' are code rails, NOT comments.
    ;; `'' is plain punctuation (never a char/string quote).
    ;; `@' and `.' are punctuation so Slice@c and xs.len tokenize cleanly.
    (modify-syntax-entry ?_ "_" st)
    (modify-syntax-entry ?# "." st)
    (modify-syntax-entry ?@ "." st)
    (modify-syntax-entry ?. "." st)
    (modify-syntax-entry ?' "." st)
    (modify-syntax-entry ?: "." st)
    (modify-syntax-entry ?= "." st)
    (modify-syntax-entry ?- "." st)
    (modify-syntax-entry ?+ "." st)
    (modify-syntax-entry ?* "." st)
    (modify-syntax-entry ?% "." st)
    (modify-syntax-entry ?< "." st)
    (modify-syntax-entry ?> "." st)
    (modify-syntax-entry ?! "." st)
    (modify-syntax-entry ?& "." st)
    (modify-syntax-entry ?| "." st)
    (modify-syntax-entry ?^ "." st)
    (modify-syntax-entry ?\; "." st)
    (modify-syntax-entry ?, "." st)
    ;; Paired delimiters.
    (modify-syntax-entry ?\( "()" st)
    (modify-syntax-entry ?\) ")(" st)
    (modify-syntax-entry ?\[ "(]" st)
    (modify-syntax-entry ?\] ")[" st)
    (modify-syntax-entry ?\{ "(}" st)
    (modify-syntax-entry ?\} "){" st)
    st)
  "Syntax table for `lambek-mode'.")

;;;; 3-Column Line Scanner

(defun lambek--line-rails ()
  "Scan the current line into Lambek's 3 lexical columns.
Return a list (COL0-END COL1-BEG COL1-END COL2-BEG COL2-END) where:
- COL0-END is the end position of Column 0 (runtime code).
- COL1-BEG..COL1-END spans Column 1 starting at `#', or nil if absent.
- COL2-BEG..COL2-END spans Column 2 starting at `##', or nil if absent.
String literals (\"...\") and line comments (//...) are respected."
  (let* ((bol (line-beginning-position))
         (eol (line-end-position))
         (p bol)
         (col0-end nil)
         (col1-beg nil)
         (col1-end nil)
         (col2-beg nil)
         (col2-end nil)
         (in-str nil))
    (while (< p eol)
      (let ((ch (char-after p)))
        (cond
         (in-str
          (cond
           ((eq ch ?\\) (setq p (min eol (+ p 2))))
           ((eq ch ?\") (setq in-str nil p (1+ p)))
           (t (setq p (1+ p)))))
         ((eq ch ?\")
          (setq in-str t p (1+ p)))
         ((and (eq ch ?/) (< (1+ p) eol) (eq (char-after (1+ p)) ?/))
          ;; Line comment starts at p; terminates active column.
          (cond
           (col2-beg (setq col2-end p))
           (col1-beg (setq col1-end p))
           (t (setq col0-end p)))
          (setq p eol))
         ((eq ch ?#)
          (if (and (< (1+ p) eol) (eq (char-after (1+ p)) ?#))
              ;; `##' starts Column 2 (if not already in Column 2).
              (if col2-beg
                  (setq p (+ p 2))
                (unless col0-end (setq col0-end p))
                (when (and col1-beg (not col1-end)) (setq col1-end p))
                (setq col2-beg p p (+ p 2)))
            ;; Single `#' starts Column 1 (if currently in Column 0).
            (if (or col1-beg col2-beg)
                (setq p (1+ p))
              (setq col0-end p col1-beg p p (1+ p)))))
         (t (setq p (1+ p))))))
    (unless col0-end (setq col0-end eol))
    (when (and col1-beg (not col1-end)) (setq col1-end eol))
    (when (and col2-beg (not col2-end)) (setq col2-end eol))
    (list col0-end col1-beg col1-end col2-beg col2-end)))

;;;; Font-Lock Column Matchers

(defvar-local lambek--col-beg nil
  "Start position of the active column slice during anchored font-lock.")

(defvar-local lambek--col-end nil
  "End position of the active column slice during anchored font-lock.")

(defun lambek--advance-line (limit)
  "Move to the next line or LIMIT if the current line reaches LIMIT."
  (if (>= (line-end-position) limit)
      (goto-char limit)
    (forward-line 1)))

(defun lambek--match-col0 (limit)
  "Find the next non-blank Column 0 (runtime code) slice before LIMIT."
  (let (found)
    (while (and (not found) (< (point) limit))
      (let* ((rails (lambek--line-rails))
             (beg (point))
             (end (min (nth 0 rails) limit)))
        (if (and (< beg end)
                 (save-excursion
                   (goto-char beg)
                   (skip-chars-forward " \t" end)
                   (< (point) end)))
            (progn
              (setq lambek--col-beg beg
                    lambek--col-end end
                    found t)
              (set-match-data (list beg end))
              (goto-char end))
          (lambek--advance-line limit))))
    found))

(defun lambek--match-col1 (limit)
  "Find the next Column 1 (`#' capability rail) slice before LIMIT.
Match group 1 covers the `#' marker; `lambek--col-beg'..`lambek--col-end'
spans the rail body."
  (let (found)
    (while (and (not found) (< (point) limit))
      (let* ((rails (lambek--line-rails))
             (c1-beg (nth 1 rails))
             (c1-end (nth 2 rails)))
        (if (and c1-beg (>= c1-beg (point)) (< c1-beg limit))
            (let ((marker-end (min (1+ c1-beg) limit))
                  (body-end (min c1-end limit)))
              (setq lambek--col-beg marker-end
                    lambek--col-end body-end
                    found t)
              (set-match-data (list c1-beg body-end c1-beg marker-end))
              (goto-char body-end))
          (lambek--advance-line limit))))
    found))

(defun lambek--match-col2 (limit)
  "Find the next Column 2 (`##' erased pSTT rail) slice before LIMIT.
Match group 1 covers the `##' marker; `lambek--col-beg'..`lambek--col-end'
spans the rail body."
  (let (found)
    (while (and (not found) (< (point) limit))
      (let* ((rails (lambek--line-rails))
             (c2-beg (nth 3 rails))
             (c2-end (nth 4 rails)))
        (if (and c2-beg (>= c2-beg (point)) (< c2-beg limit))
            (let ((marker-end (min (+ c2-beg 2) limit))
                  (body-end (min c2-end limit)))
              (setq lambek--col-beg marker-end
                    lambek--col-end body-end
                    found t)
              (set-match-data (list c2-beg body-end c2-beg marker-end))
              (goto-char body-end))
          (lambek--advance-line limit))))
    found))

(defun lambek--match-to-limit (limit)
  "Match the remaining text from point to LIMIT."
  (when (< (point) limit)
    (set-match-data (list (point) limit))
    (goto-char limit)
    t))

(defun lambek--anchor (matcher &rest subexps)
  "Construct an anchored font-lock rule using MATCHER and SUBEXPS.
The rule is bounded to the active column slice."
  (append (list matcher
                '(progn (goto-char lambek--col-beg) lambek--col-end)
                '(goto-char lambek--col-end))
          subexps))

;;;; Keyword & Token Tables

(defconst lambek--col0-keywords
  '("package" "pub" "fn" "layout" "copy" "pack" "sig" "static" "extern"
    "for" "if" "else" "match" "case" "return" "continue"
    "align" "size" "by" "slots" "nosend" "nosync" "niche_null" "niche_zero"
    "wits" "relocs")
  "Unconditional keywords in Column 0 (runtime code).")

(defconst lambek--col0-types
  '("U8" "U16" "U32" "U64" "Bool" "Unit" "Byte" "NzU64"
    "FnPtr" "Ptr" "Len" "Idx" "Cut" "IsOne" "EqPos" "LtPos" "Align"
    "Slice" "Index"
    "Cell" "Pool" "Pos" "Pack" "Handle" "Region")
  "Built-in runtime types and nominal sorts in Column 0.")

(defconst lambek--col0-builtins
  '("check_index" "alloc_u32_buf" "free_u32_buf" "write_stdout" "slice_get"
    "slt" "sle" "sar" "sext" "div_nz" "rem_nz" "sdiv_nz" "srem_nz"
    "br_nz" "br_div_len" "br_uncons_len" "br_match" "br_open_pack"
    "call_indirect" "push_stack" "pop_stack" "alloc_cell" "free_cell"
    "cast_mem" "uncast_mem" "drop_mem" "cast_pos_val"
    "split_fields" "join_fields" "split_uninit_variant" "join_variant"
    "put_tag" "pad_uninit" "uninit_pad" "ptr_field" "ptr_split" "one_len"
    "load" "store" "put" "take" "mk_pack" "open_pack" "mk_fn_ptr"
    "static_ptr" "static_cap" "drop_imm" "fn_ptr")
  "Built-in runtime and LIR operations in Column 0.")

(defconst lambek--col1-types
  '("Memory" "Base" "IoWait" "Pool" "PoolRo" "Atomic" "Unit"
    "Wand" "PackCap" "TagTok" "Pad" "StackTop" "StackFrame" "Reclaim"
    "Box" "Vec" "Array" "Brand"
    "U8" "U16" "U32" "U64" "Bool" "Byte" "NzU64")
  "Capability constructors and element types in Column 1 (`#').")

(defconst lambek--col1-permissions
  '("Unique" "Uninit" "Imm" "Read" "imm")
  "Capability permission modes and read regimes in Column 1 (`#').")

(defconst lambek--col2-keywords
  '("pub" "def" "inductive" "quotient" "subobject" "theorem"
    "requires" "ensures" "invariant" "decreases" "unreachable"
    "by" "where" "witness" "equivalence" "reflexive" "symmetric" "transitive"
    "forall" "exists" "match" "case" "if" "then" "else"
    "have" "assert" "assume" "obtain" "from" "split" "show"
    "induction" "generalizing" "chain"
    "extern" "lean" "isabelle")
  "Keywords in Column 2 (`##' erased pSTT logic/proof rail).")

(defconst lambek--col2-tactics
  '("auto" "decide" "reflexivity" "symmetry" "unfold" "rewrite" "extensionality")
  "Proof tactics and justifications in Column 2 (`##').")

(defconst lambek--col2-sorts
  '("Type" "LargeType" "Proposition" "LargeProposition" "Inhabited")
  "Universe sorts and type constraints in Column 2 (`##').")

(defconst lambek--col2-types
  '("Nat" "Int" "Sequence" "Option" "Permutation" "Eq" "WorldPerm" "PoolMap"
    "U8" "U16" "U32" "U64" "I8" "I16" "I32" "I64" "Usize" "Bool" "Unit")
  "Built-in logic types in Column 2 (`##').")

(defconst lambek--col2-builtins
  '("result" "old" "value" "put")
  "Built-in specification primitives in Column 2 (`##').")

(defconst lambek--col2-constants
  '("true" "false" "nil" "cons" "succ" "Some" "None")
  "Built-in logic constants and constructors in Column 2 (`##').")

(defconst lambek-font-lock-keywords
  (list
   ;; Column 0: Runtime code (.lbk / .lbkc)
   `(lambek--match-col0
     ;; Declaration names
     ,(lambek--anchor "\\_<package\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_.]*\\)"
                      '(1 'font-lock-constant-face))
     ,(lambek--anchor "\\_<fn\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-function-name-face))
     ,(lambek--anchor "\\_<\\(?:layout\\|pack\\|sig\\)\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-type-face))
     ,(lambek--anchor "\\_<static\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-variable-name-face))
     ;; Contextual clause keywords (avoid clashing with local vars like `bytes'/`tag')
     ,(lambek--anchor "\\_<by\\_>[ \t]+\\(\\_<\\(?:unit\\|tag\\|niche_null\\|niche_zero\\)\\_>\\)"
                      '(1 'font-lock-keyword-face))
     ,(lambek--anchor "\\_<\\(at\\)\\_>[ \t]+[0-9]+\\_>"
                      '(1 'font-lock-keyword-face))
     ,(lambek--anchor "=[ \t]*\\(\\_<bytes\\_>\\)[ \t]*\""
                      '(1 'font-lock-keyword-face))
     ,(lambek--anchor ")[ \t]*\\(\\_<zero\\_>\\)[ \t]*("
                      '(1 'font-lock-keyword-face))
     ,(lambek--anchor "\\_<\\(stack\\)\\_>[ \t]+[0-9]+\\_>"
                      '(1 'font-lock-keyword-face))
     ;; Match arm constructors
     ,(lambek--anchor "\\_<case\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-constant-face))
     ;; Unconditional keywords
     ,(lambek--anchor (regexp-opt lambek--col0-keywords 'symbols)
                      '(0 'font-lock-keyword-face))
     ;; Built-in types and nominal sorts (before pack arm constructors so `U32(x)' stays a type)
     ,(lambek--anchor (regexp-opt lambek--col0-types 'symbols)
                      '(0 'font-lock-type-face))
     ;; Region / cell / pool owner tags (@c, @r, @static)
     ,(lambek--anchor "@[A-Za-z_][A-Za-z0-9_]*"
                      '(0 'lambek-region-face))
     ;; User-defined types in `: Type', `-> Type', and `[Type...]' positions
     ,(lambek--anchor ":[ \t]*\\([A-Z][A-Za-z0-9_]*\\)\\_>"
                      '(1 'font-lock-type-face))
     ,(lambek--anchor "->[ \t]*(?[ \t]*\\([A-Z][A-Za-z0-9_]*\\)\\_>"
                      '(1 'font-lock-type-face))
     ,(lambek--anchor "\\[[ \t]*\\([A-Z][A-Za-z0-9_]*\\)\\_>"
                      '(1 'font-lock-type-face))
     ;; Layout variant declarations (`Red = 0 {}') and pack arms (`Some[...](...)')
     ,(lambek--anchor "^[ \t]*\\([A-Z][A-Za-z0-9_]*\\)[ \t]*=[ \t]*[0-9]+[ \t]*{"
                      '(1 'font-lock-constant-face))
     ,(lambek--anchor "^[ \t]*\\([A-Z][A-Za-z0-9_]*\\)[ \t]*[\\[(]"
                      '(1 'font-lock-constant-face))
     ;; Built-in runtime and LIR ops
     ,(lambek--anchor (regexp-opt lambek--col0-builtins 'symbols)
                      '(0 'font-lock-builtin-face))
     ;; Booleans and integer literals
     ,(lambek--anchor "\\_<\\(?:true\\|false\\)\\_>"
                      '(0 'font-lock-constant-face))
     ,(lambek--anchor "\\_<[0-9]+\\_>"
                      '(0 'lambek-number-face))
     ;; Multi-character operators
     ,(lambek--anchor ":=\\|->\\|=>\\|\\.\\.\\|==\\|!=\\|<=\\|>=\\|<<\\|>>\\|&&\\|||"
                      '(0 'lambek-operator-face)))

   ;; Column 1: Linear capability rail (`#')
   `(lambek--match-col1
     (1 'lambek-cap-rail-marker-face)
     ,(lambek--anchor (regexp-opt lambek--col1-types 'symbols)
                      '(0 'font-lock-type-face))
     ,(lambek--anchor (regexp-opt lambek--col1-permissions 'symbols)
                      '(0 'lambek-permission-face))
     ,(lambek--anchor "@[A-Za-z_][A-Za-z0-9_]*"
                      '(0 'lambek-region-face))
     ,(lambek--anchor "-\\*\\|->\\|\\.\\."
                      '(0 'lambek-operator-face))
     ,(lambek--anchor "\\_<[0-9]+\\_>"
                      '(0 'lambek-number-face))
     ,(lambek--anchor #'lambek--match-to-limit
                      '(0 'lambek-cap-rail-face append)))

   ;; Column 2: Erased pSTT specification and proof rail (`##')
   `(lambek--match-col2
     (1 'lambek-ghost-rail-marker-face)
     ;; Declaration names (type aliases first so `: Type' / `: LargeType' get type face)
     ,(lambek--anchor "\\_<def\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)\\(?:\\[[^]\n]*\\]\\)?[ \t]*:[ \t]*\\_<\\(?:Large\\)?Type\\_>"
                      '(1 'font-lock-type-face))
     ,(lambek--anchor "\\_<\\(?:inductive\\|quotient\\|subobject\\)\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-type-face))
     ,(lambek--anchor "\\_<\\(?:def\\|theorem\\)\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-function-name-face))
     ;; Named hypotheses and proof bindings (`requires hv:', `have h:', `assume i:', `if hpos:')
     ,(lambek--anchor "\\_<\\(?:requires\\|have\\|assume\\|if\\)\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)[ \t]*:"
                      '(1 'font-lock-variable-name-face))
     ;; Pattern constructors in `case'
     ,(lambek--anchor "\\_<case\\_>[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)"
                      '(1 'font-lock-constant-face))
     ;; Qualified Quotient primitives
     ,(lambek--anchor "\\_<Quotient\\.\\(?:lift\\|sound\\|induction\\)\\_>"
                      '(0 'font-lock-builtin-face))
     ;; Ghost keywords, tactics, sorts, types, builtins, constants
     ,(lambek--anchor (regexp-opt lambek--col2-keywords 'symbols)
                      '(0 'lambek-ghost-keyword-face))
     ,(lambek--anchor (regexp-opt lambek--col2-tactics 'symbols)
                      '(0 'lambek-tactic-face))
     ,(lambek--anchor (regexp-opt lambek--col2-sorts 'symbols)
                      '(0 'lambek-sort-face))
     ,(lambek--anchor (regexp-opt lambek--col2-types 'symbols)
                      '(0 'font-lock-type-face))
     ,(lambek--anchor (regexp-opt lambek--col2-builtins 'symbols)
                      '(0 'font-lock-builtin-face))
     ,(lambek--anchor (regexp-opt lambek--col2-constants 'symbols)
                      '(0 'font-lock-constant-face))
     ,(lambek--anchor "\\_<[0-9]+\\_>"
                      '(0 'lambek-number-face))
     ,(lambek--anchor ":=\\|<->\\|->\\|=>\\|<-\\|-\\*\\|==\\|!=\\|<=\\|>=\\|<<\\|>>\\|&&\\|||"
                      '(0 'lambek-operator-face))
     ,(lambek--anchor #'lambek--match-to-limit
                      '(0 'lambek-ghost-rail-face append))))
  "Font-lock keywords for `lambek-mode'.")

;;;; Indentation

(defun lambek--col0-text ()
  "Return the Column 0 (runtime code) substring of the current line."
  (let ((col0-end (nth 0 (lambek--line-rails))))
    (buffer-substring-no-properties (line-beginning-position) col0-end)))

(defun lambek--runtime-brace-state ()
  "Compute runtime Column 0 brace nesting at the start of the current line.
Return (DEPTH . ENCLOSING-MATCH-P) where DEPTH is the number of open
Column 0 `{' braces above the current line, and ENCLOSING-MATCH-P is
non-nil when the innermost open `{' belongs to a `match' statement."
  (save-excursion
    (let ((target (line-beginning-position))
          (stack nil))
      (goto-char (point-min))
      (while (< (point) target)
        (let* ((bol (line-beginning-position))
               (col0-end (nth 0 (lambek--line-rails)))
               (is-match (save-excursion
                           (goto-char bol)
                           (skip-chars-forward " \t" col0-end)
                           (looking-at "\\_<match\\_>")))
               (p bol)
               (in-str nil))
          (while (< p col0-end)
            (let ((ch (char-after p)))
              (cond
               (in-str
                (cond
                 ((eq ch ?\\) (setq p (min col0-end (+ p 2))))
                 ((eq ch ?\") (setq in-str nil p (1+ p)))
                 (t (setq p (1+ p)))))
               ((eq ch ?\") (setq in-str t p (1+ p)))
               ((eq ch ?\{)
                (push is-match stack)
                (setq p (1+ p)))
               ((eq ch ?\})
                (pop stack)
                (setq p (1+ p)))
               (t (setq p (1+ p))))))
          (forward-line 1)))
      (cons (length stack) (car stack)))))

(defun lambek--prev-nonblank-line-info ()
  "Return info about the previous non-blank line as a plist, or nil.
Keys: `:col0' (trimmed Column 0 text), `:indent' (current indentation),
`:col2-col' (column of `##' if present, else nil)."
  (save-excursion
    (let (info)
      (while (and (not info) (= (forward-line -1) 0))
        (unless (looking-at-p "^[ \t]*$")
          (let* ((rails (lambek--line-rails))
                 (bol (line-beginning-position))
                 (col0-end (nth 0 rails))
                 (col2-beg (nth 3 rails))
                 (col0 (string-trim (buffer-substring-no-properties bol col0-end)))
                 (col2-col (when col2-beg
                             (save-excursion
                               (goto-char col2-beg)
                               (current-column)))))
            (setq info (list :col0 col0
                             :indent (current-indentation)
                             :col2-col col2-col)))))
      info)))

(defun lambek--calculate-indent ()
  "Calculate the target indentation column for the current line."
  (save-excursion
    (back-to-indentation)
    (let* ((state (lambek--runtime-brace-state))
           (depth (car state))
           (in-match (cdr state)))
      (cond
       ;; Pure `##' line: align inline rail continuations, fn contracts, or top-level decls.
       ((looking-at-p "##")
        (let ((prev (lambek--prev-nonblank-line-info)))
          (cond
           ;; Previous line had runtime code AND an inline `##': align directly under it.
           ((and prev (not (string-empty-p (plist-get prev :col0)))
                 (plist-get prev :col2-col))
            (plist-get prev :col2-col))
           ;; Previous line was an indented `##' (e.g. fn contract or loop continuation): keep alignment.
           ((and prev (string-empty-p (plist-get prev :col0))
                 (plist-get prev :col2-col)
                 (> (plist-get prev :col2-col) 0))
            (plist-get prev :col2-col))
           ;; Right after a `fn' header (before `{') at depth 0: indent contract rail.
           ((and (= depth 0) prev
                 (string-match-p "^\\(?:pub[ \t]+\\)?fn\\_>" (plist-get prev :col0))
                 (not (string-suffix-p "{" (plist-get prev :col0))))
            lambek-indent-offset)
           ;; Top-level `##' declaration starts at column 0.
           ((= depth 0) 0)
           ;; Fallback inside a runtime block.
           (t (* depth lambek-indent-offset)))))
       ;; Closing brace dedents one level.
       ((looking-at-p "}")
        (* (max 0 (1- depth)) lambek-indent-offset))
       ;; `case' inside `match { ... }' aligns with the enclosing `match'.
       ((and in-match (looking-at-p "\\_<case\\_>"))
        (* (max 0 (1- depth)) lambek-indent-offset))
       ;; Standard runtime line.
       (t (* depth lambek-indent-offset))))))

(defun lambek-indent-line ()
  "Indent the current line according to Lambek's layout and rail conventions."
  (interactive)
  (let ((target (lambek--calculate-indent))
        (offset (- (point) (save-excursion (back-to-indentation) (point)))))
    (indent-line-to target)
    (when (> offset 0)
      (forward-char offset))))

;;;; Imenu

(defconst lambek-imenu-generic-expression
  '(("Functions" "^[ \t]*\\(?:pub[ \t]+\\)?fn[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Externs" "^[ \t]*extern[ \t]+\\(?:\"[^\"]*\"[ \t]+\\)?fn[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Layouts" "^[ \t]*layout[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Packs" "^[ \t]*\\(?:copy[ \t]+\\)?pack[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Signatures" "^[ \t]*sig[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Statics" "^[ \t]*static[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Theorems" "^##[ \t]+\\(?:pub[ \t]+\\)?theorem[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1)
    ("Specs" "^##[ \t]+\\(?:pub[ \t]+\\)?\\(?:def\\|inductive\\|quotient\\|subobject\\)[ \t]+\\([A-Za-z_][A-Za-z0-9_]*\\)" 1))
  "Imenu generic expressions for `lambek-mode'.")

;;;; Interactive Visual Erasure & Dimming

(defvar-local lambek--hide-ghost nil
  "Non-nil when Column 2 (`##' specs/proofs) is visually erased in this buffer.")

(defvar-local lambek--hide-cap nil
  "Non-nil when Column 1 (`#' capabilities) is visually erased in this buffer.")

(defvar-local lambek--dim-ghost nil
  "Non-nil when Column 2 (`##' specs/proofs) is visually dimmed in this buffer.")

(defvar-local lambek--rail-overlays nil
  "Active overlays managing visual erasure or dimming in this buffer.")

(defun lambek--update-mode-name ()
  "Refresh `mode-name' to reflect active visual erasure/dimming states."
  (let (tags)
    (when lambek--hide-cap (push "-#" tags))
    (when lambek--hide-ghost (push "-##" tags))
    (when (and lambek--dim-ghost (not lambek--hide-ghost)) (push "dim##" tags))
    (setq mode-name
          (if tags
              (format "Lambek[%s]" (mapconcat #'identity (nreverse tags) ","))
            "Lambek"))
    (force-mode-line-update)))

(defun lambek--clear-rail-overlays ()
  "Delete all visual erasure and dimming overlays in the current buffer."
  (mapc #'delete-overlay lambek--rail-overlays)
  (setq lambek--rail-overlays nil))

(defun lambek--add-rail-overlay (beg end prop val)
  "Create a tracked rail overlay over BEG..END with property PROP set to VAL."
  (when (< beg end)
    (let ((ov (make-overlay beg end nil t nil)))
      (overlay-put ov prop val)
      (overlay-put ov 'evaporate t)
      (push ov lambek--rail-overlays))))

(defun lambek--refresh-rail-overlays (&optional _beg _end _len)
  "Rebuild visual erasure and dimming overlays across the current buffer."
  (lambek--clear-rail-overlays)
  (when (or lambek--hide-ghost lambek--hide-cap lambek--dim-ghost)
    (save-excursion
      (save-restriction
        (widen)
        (goto-char (point-min))
        (while (not (eobp))
          (let* ((rails (lambek--line-rails))
                 (bol (line-beginning-position))
                 (eol (line-end-position))
                 (next-bol (min (point-max) (1+ eol)))
                 (col0-end (nth 0 rails))
                 (c1-beg (nth 1 rails))
                 (c1-end (nth 2 rails))
                 (c2-beg (nth 3 rails))
                 (c2-end (nth 4 rails))
                 (has-code (save-excursion
                             (goto-char bol)
                             (skip-chars-forward " \t" col0-end)
                             (< (point) col0-end)))
                 (has-comment (cond
                               (c2-end (< c2-end eol))
                               (c1-end (< c1-end eol))
                               (t (< col0-end eol)))))
            ;; Column 2 (`##') hide or dim
            (when c2-beg
              (cond
               (lambek--hide-ghost
                (if (and (not has-code) (not c1-beg) (not has-comment))
                    ;; Pure `##' line: hide the whole line including trailing newline.
                    (lambek--add-rail-overlay bol next-bol 'invisible 'lambek-ghost)
                  ;; Inline `##' rail: hide preceding spaces through end of Column 2.
                  (let ((hide-beg (save-excursion
                                    (goto-char c2-beg)
                                    (skip-chars-backward " \t" bol)
                                    (point))))
                    (lambek--add-rail-overlay hide-beg c2-end 'invisible 'lambek-ghost))))
               (lambek--dim-ghost
                (lambek--add-rail-overlay c2-beg c2-end 'face 'shadow))))
            ;; Column 1 (`#') hide
            (when (and lambek--hide-cap c1-beg)
              (if (and (not has-code) (not c2-beg) (not has-comment))
                  (lambek--add-rail-overlay bol next-bol 'invisible 'lambek-cap)
                (let ((hide-beg (save-excursion
                                  (goto-char c1-beg)
                                  (skip-chars-backward " \t" bol)
                                  (point))))
                  (lambek--add-rail-overlay hide-beg c1-end 'invisible 'lambek-cap)))))
          (forward-line 1)))))
  (lambek--update-mode-name))

(defun lambek-toggle-ghost-visibility ()
  "Toggle visual erasure of Column 2 (`##' specs and proofs) in this buffer.
Buffer contents are never modified; hiding is implemented via overlays."
  (interactive)
  (setq lambek--hide-ghost (not lambek--hide-ghost))
  (if lambek--hide-ghost
      (add-to-invisibility-spec 'lambek-ghost)
    (remove-from-invisibility-spec 'lambek-ghost))
  (lambek--refresh-rail-overlays)
  (message "Lambek ## ghost rail %s" (if lambek--hide-ghost "hidden (erased view)" "visible")))

(defun lambek-toggle-cap-visibility ()
  "Toggle visual erasure of Column 1 (`#' capability rail) in this buffer.
Buffer contents are never modified; hiding is implemented via overlays."
  (interactive)
  (setq lambek--hide-cap (not lambek--hide-cap))
  (if lambek--hide-cap
      (add-to-invisibility-spec 'lambek-cap)
    (remove-from-invisibility-spec 'lambek-cap))
  (lambek--refresh-rail-overlays)
  (message "Lambek # capability rail %s" (if lambek--hide-cap "hidden (erased view)" "visible")))

(defun lambek-toggle-ghost-dimming ()
  "Toggle dimming of Column 2 (`##' specs and proofs) using the `shadow' face."
  (interactive)
  (setq lambek--dim-ghost (not lambek--dim-ghost))
  (lambek--refresh-rail-overlays)
  (message "Lambek ## ghost rail dimming %s" (if lambek--dim-ghost "enabled" "disabled")))

;;;; Compiler & Formatter Commands

(defun lambek--resolve-compiler ()
  "Locate the `lambek_lang' executable."
  (or (executable-find lambek-compiler-command)
      (let* ((root (locate-dominating-file default-directory "lakefile.lean"))
             (local-bin (and root (expand-file-name ".lake/build/bin/lambek_lang" root))))
        (when (and local-bin (file-executable-p local-bin))
          local-bin))
      (user-error "Cannot find `%s' on PATH or in .lake/build/bin/" lambek-compiler-command)))

(defun lambek-check-buffer ()
  "Run `lambek_lang --check-spec --check-erasure' on the current buffer's file."
  (interactive)
  (unless buffer-file-name
    (user-error "Buffer is not visiting a file"))
  (when (buffer-modified-p)
    (save-buffer))
  (let ((cmd (format "%s %s --check-spec --check-erasure"
                     (shell-quote-argument (lambek--resolve-compiler))
                     (shell-quote-argument buffer-file-name))))
    (compile cmd)))

(defun lambek-format-buffer (&optional expand)
  "Format the current buffer using `lambek_lang --fmt clean'.
With prefix argument EXPAND, run `--fmt expand' instead."
  (interactive "P")
  (let* ((compiler (lambek--resolve-compiler))
         (mode (if expand "expand" "clean"))
         (ext (if (and buffer-file-name (string-suffix-p ".lbkc" buffer-file-name))
                  ".lbkc"
                ".lbk"))
         (tmp (make-temp-file "lambek-fmt-" nil ext))
         (out-buf (generate-new-buffer " *lambek-fmt*"))
         (err-buf (generate-new-buffer " *lambek-fmt-err*")))
    (unwind-protect
        (progn
          (write-region (point-min) (point-max) tmp nil 'silent)
          (let ((status (call-process compiler nil (list out-buf err-buf) nil
                                      tmp "--fmt" mode)))
            (if (eq status 0)
                (let ((pos (point))
                      (win-start (window-start)))
                  (if (fboundp 'replace-region-contents)
                      (replace-region-contents (point-min) (point-max) out-buf)
                    (erase-buffer)
                    (insert-buffer-substring out-buf))
                  (goto-char (min pos (point-max)))
                  (set-window-start (selected-window) (min win-start (point-max)))
                  (message "Formatted buffer with lambek_lang --fmt %s" mode))
              (user-error "Formatting failed (`lambek_lang --fmt %s'): %s"
                          mode
                          (with-current-buffer err-buf
                            (string-trim (buffer-string)))))))
      (when (file-exists-p tmp) (delete-file tmp))
      (kill-buffer out-buf)
      (kill-buffer err-buf))))

;;;; Keymap & Mode Definition

(defvar lambek-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "C-c C-g") #'lambek-toggle-ghost-visibility)
    (define-key map (kbd "C-c C-r") #'lambek-toggle-cap-visibility)
    (define-key map (kbd "C-c C-d") #'lambek-toggle-ghost-dimming)
    (define-key map (kbd "C-c C-f") #'lambek-format-buffer)
    (define-key map (kbd "C-c C-v") #'lambek-check-buffer)
    map)
  "Keymap for `lambek-mode'.")

;;;###autoload
(define-derived-mode lambek-mode prog-mode "Lambek"
  "Major mode for editing Lambek (.lbk and .lbkc) files.

\\{lambek-mode-map}"
  :syntax-table lambek-mode-syntax-table
  :group 'lambek
  (setq-local comment-start "// ")
  (setq-local comment-end "")
  (setq-local comment-start-skip "//+[ \t]*")
  (setq-local indent-line-function #'lambek-indent-line)
  (setq-local indent-tabs-mode nil)
  (setq-local font-lock-defaults '(lambek-font-lock-keywords nil nil nil nil))
  (setq-local imenu-generic-expression lambek-imenu-generic-expression)
  (setq-local electric-indent-chars
              (append '(?\{ ?\}) electric-indent-chars))
  (add-hook 'after-change-functions #'lambek--refresh-rail-overlays nil t))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.lbkc?\\'" . lambek-mode))

(provide 'lambek-mode)

;;; lambek-mode.el ends here
