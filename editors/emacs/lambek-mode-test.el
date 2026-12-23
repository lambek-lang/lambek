;;; lambek-mode-test.el --- ERT tests for lambek-mode -*- lexical-binding: t; -*-

;;; Commentary:
;; Run with:
;;   emacs -Q --batch -L editors/emacs -l lambek-mode-test.el -f ert-run-tests-batch-and-exit

;;; Code:

(require 'cl-lib)
(require 'ert)
(require 'imenu)
(require 'lambek-mode)

(defconst lambek-test--dir
  (file-name-directory (or load-file-name buffer-file-name))
  "Directory containing `lambek-mode-test.el'.")

(defun lambek-test--face-list (face)
  "Normalize FACE text property to a list of face symbols."
  (cond
   ((null face) nil)
   ((listp face) face)
   (t (list face))))

(defun lambek-test--has-face-p (pos face)
  "Return non-nil if position POS has FACE applied."
  (memq face (lambek-test--face-list (get-text-property pos 'face))))

(defun lambek-test--fontify (text)
  "Insert TEXT into a temp `lambek-mode' buffer, fontify it, and return buffer."
  (let ((buf (generate-new-buffer " *lambek-test*")))
    (with-current-buffer buf
      (insert text)
      (lambek-mode)
      (font-lock-ensure))
    buf))

(defmacro lambek-test--with-fontified (text &rest body)
  "Run BODY in a temporary fontified `lambek-mode' buffer containing TEXT."
  (declare (indent 1))
  `(let ((buf (lambek-test--fontify ,text)))
     (unwind-protect
         (with-current-buffer buf
           ,@body)
       (kill-buffer buf))))

(defun lambek-test--pos-of (needle &optional occurrence)
  "Find start position of NEEDLE in current buffer (1-indexed OCCURRENCE)."
  (save-excursion
    (let ((case-fold-search nil)
          (n (or occurrence 1)))
      (goto-char (point-min))
      (dotimes (_ n)
        (unless (search-forward needle nil t)
          (ert-fail (format "Could not find %S (occurrence %d)" needle n))))
      (match-beginning 0))))

;;;; 3-Column Separation Tests

(ert-deftest lambek-test-three-columns-single-line ()
  "Column 0, Column 1 (#), Column 2 (##), and // comments stay strictly separated."
  (lambek-test--with-fontified
      "case Some(p) =>  # b, m  ## requires true  // note # not cap ## not ghost\n"
    ;; Column 0
    (should (lambek-test--has-face-p (lambek-test--pos-of "case") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Some") 'font-lock-constant-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "=>") 'lambek-operator-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "case") 'lambek-cap-rail-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "case") 'lambek-ghost-rail-face))
    ;; Column 1 (#)
    (should (lambek-test--has-face-p (lambek-test--pos-of "# b") 'lambek-cap-rail-marker-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "b, m") 'lambek-cap-rail-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "b, m") 'lambek-ghost-rail-face))
    ;; Column 2 (##)
    (should (lambek-test--has-face-p (lambek-test--pos-of "## requires") 'lambek-ghost-rail-marker-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "requires") 'lambek-ghost-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "requires") 'lambek-ghost-rail-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "true") 'font-lock-constant-face))
    ;; Line comment (//)
    (let ((cpos (lambek-test--pos-of "// note")))
      (should (lambek-test--has-face-p cpos 'font-lock-comment-delimiter-face))
      (should (lambek-test--has-face-p (+ cpos 3) 'font-lock-comment-face))
      (should (lambek-test--has-face-p (lambek-test--pos-of "# not cap") 'font-lock-comment-face))
      (should-not (lambek-test--has-face-p (lambek-test--pos-of "# not cap") 'lambek-cap-rail-marker-face))
      (should (lambek-test--has-face-p (lambek-test--pos-of "## not ghost") 'font-lock-comment-face))
      (should-not (lambek-test--has-face-p (lambek-test--pos-of "## not ghost") 'lambek-ghost-rail-marker-face)))))

(ert-deftest lambek-test-strings-protect-rails ()
  "Strings containing #, ##, //, and escaped quotes do not trigger rails or comments."
  (lambek-test--with-fontified
      "n := write_stdout(\"a # b ## c // d \\\"# still str\\\"\\n\")  # w\n"
    (should (lambek-test--has-face-p (lambek-test--pos-of "write_stdout") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "# b") 'font-lock-string-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "# b") 'lambek-cap-rail-marker-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "## c") 'font-lock-string-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "## c") 'lambek-ghost-rail-marker-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "// d") 'font-lock-string-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "// d") 'font-lock-comment-face))
    ;; Real trailing `# w' rail after string closes
    (should (lambek-test--has-face-p (lambek-test--pos-of "# w") 'lambek-cap-rail-marker-face))
    (should (lambek-test--has-face-p (+ 2 (lambek-test--pos-of "# w")) 'lambek-cap-rail-face))))

(ert-deftest lambek-test-column-keyword-isolation ()
  "Runtime identifiers like `quotient', `result', `bytes', `tag' are not mis-highlighted."
  (lambek-test--with-fontified
      (concat
       "fn quotient(x: U64, y: U64) -> (U64, U64) {\n"
       "    (bytes, raw, al) := push_stack(16, 8)  # top -> top, frame, mem\n"
       "    (tag, slot) := mk_pack[EitherU64, Right](42)\n"
       "    result := load(q, oq)  # m\n"
       "    return (result, tag)\n"
       "}\n")
    ;; `quotient' is a runtime fn name, NOT a ghost keyword
    (should (lambek-test--has-face-p (lambek-test--pos-of "quotient") 'font-lock-function-name-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "quotient") 'lambek-ghost-keyword-face))
    ;; `bytes' and `tag' as local vars are NOT highlighted as clause keywords
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "bytes") 'font-lock-keyword-face))
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "tag,") 'font-lock-keyword-face))
    ;; `result' in Column 0 is a normal variable, NOT a ghost builtin
    (should-not (lambek-test--has-face-p (lambek-test--pos-of "result :=") 'font-lock-builtin-face))
    ;; `push_stack', `mk_pack', `load' ARE runtime builtins
    (should (lambek-test--has-face-p (lambek-test--pos-of "push_stack") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "mk_pack") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "load") 'font-lock-builtin-face))
    ;; Capability rail `->' and tokens
    (should (lambek-test--has-face-p (lambek-test--pos-of "# top") 'lambek-cap-rail-marker-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "-> top") 'lambek-operator-face))))

(ert-deftest lambek-test-runtime-decls-and-regions ()
  "Test layout, pack, sig, static, extern, @region, and contextual clauses."
  (lambek-test--with-fontified
      (concat
       "package lir_data\n"
       "sig UnaryU64(x: U64) -> U64\n"
       "layout Color align 1 size 1 by tag U8 at 0 {\n"
       "    Red = 0 {}\n"
       "}\n"
       "pack OptBox by niche_null(0) slots 1 {\n"
       "    Some[c: Cell, lo: Pos](p: Ptr@c[U64, lo..hi]) zero(one: IsOne[8, lo..hi])  # m: Memory@c[Unique; U64, lo..hi]\n"
       "}\n"
       "static Vtable align 8 : FnBox = bytes \"00\" relocs (fn_ptr(0, add5))\n"
       "extern \"sysv\" fn ext_f(x: U64) -> U64 stack 16\n")
    (should (lambek-test--has-face-p (lambek-test--pos-of "lir_data") 'font-lock-constant-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "UnaryU64") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Color") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "tag U8") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "at 0") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Red") 'font-lock-constant-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "OptBox") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "niche_null") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Some[") 'font-lock-constant-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "@c[U64") 'lambek-region-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "zero(one") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Memory") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Unique") 'lambek-permission-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "@c[Unique") 'lambek-region-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Vtable") 'font-lock-variable-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "FnBox") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "bytes \"00\"") 'font-lock-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "\"sysv\"") 'font-lock-string-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "ext_f") 'font-lock-function-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "stack 16") 'font-lock-keyword-face))))

(ert-deftest lambek-test-pstt-ghost-declarations ()
  "Test unified 5-keyword pSTT ## syntax: def, inductive, quotient, subobject, theorem."
  (lambek-test--with-fontified
      (concat
       "## def HProp: LargeType := WorldPerm -> Proposition\n"
       "## def ValidForest(xs: Sequence[U32]): Proposition :=\n"
       "##     forall (i: Nat) i < xs.len -> xs[i].toNat < xs.len\n"
       "## inductive Order { Less, Equal, Greater }\n"
       "## pub quotient Bag[T] := Sequence[T] by Permutation[T] {\n"
       "##     equivalence perm_is_equiv\n"
       "## }\n"
       "## subobject Pos: Type := Nat where (n) => (n > 0) { witness positive }\n"
       "## theorem ok[T: Inhabited](x: T)\n"
       "##     requires hx: x == x\n"
       "##     ensures result == old(value(m))\n"
       "## {\n"
       "##     have h: x == x by reflexivity\n"
       "##     show x == x by auto\n"
       "##     extern lean \"Cert.ok\"\n"
       "## }\n")
    ;; Type alias def vs prop def
    (should (lambek-test--has-face-p (lambek-test--pos-of "HProp") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "LargeType") 'lambek-sort-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "WorldPerm") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Proposition") 'lambek-sort-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "ValidForest") 'font-lock-function-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "forall") 'lambek-ghost-keyword-face))
    ;; inductive / quotient / subobject
    (should (lambek-test--has-face-p (lambek-test--pos-of "Order") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Bag") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "equivalence") 'lambek-ghost-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "subobject") 'lambek-ghost-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Pos") 'font-lock-type-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Type :=") 'lambek-sort-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "where") 'lambek-ghost-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "witness") 'lambek-ghost-keyword-face))
    ;; theorem, hypothesis labels, tactics, ghost builtins, extern string
    (should (lambek-test--has-face-p (lambek-test--pos-of "ok[T") 'font-lock-function-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "Inhabited") 'lambek-sort-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "hx:") 'font-lock-variable-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "result") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "old") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "value") 'font-lock-builtin-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "h: x") 'font-lock-variable-name-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "reflexivity") 'lambek-tactic-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "auto") 'lambek-tactic-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "extern lean") 'lambek-ghost-keyword-face))
    (should (lambek-test--has-face-p (lambek-test--pos-of "\"Cert.ok\"") 'font-lock-string-face))))

;;;; Indentation Tests

(ert-deftest lambek-test-indentation ()
  "Verify indentation for fn contracts, loop ## continuations, match/case, and braces."
  (let ((expected
         (concat
          "package demo\n"
          "\n"
          "## def Valid(n: Nat): Proposition :=\n"
          "##     n >= 0\n"
          "\n"
          "pub fn f(p: Slice@c[U32], n: U64) -> U64  # m: Memory@c[Unique; U32]\n"
          "    ## requires n.toNat == value(m).len\n"
          "    ## ensures result.toNat <= n.toNat\n"
          "{\n"
          "    for j := 0 {  ## invariant j.toNat <= n.toNat\n"
          "                  ## decreases n.toNat - j.toNat\n"
          "        match check_index(j, p) {\n"
          "        case Some(i) =>\n"
          "            p[i] = U32(j)  # m\n"
          "            continue(j := j + 1)\n"
          "        case None =>  ## unreachable by auto\n"
          "            return 0\n"
          "        }\n"
          "    }\n"
          "}\n")))
    (with-temp-buffer
      (insert (replace-regexp-in-string "^[ \t]+" "" expected))
      (lambek-mode)
      (goto-char (point-min))
      (while (not (eobp))
        (unless (looking-at-p "^$")
          (lambek-indent-line))
        (forward-line 1))
      (should (equal (buffer-string) expected)))))

;;;; Imenu & Visual Erasure Tests

(ert-deftest lambek-test-imenu ()
  "Imenu indexes functions, layouts, packs, sigs, statics, specs, and theorems."
  (lambek-test--with-fontified
      (concat
       "package p\n"
       "## def Pos: Type := Nat\n"
       "## subobject NonZero: Type := Nat where (n) => n > 0\n"
       "## theorem trivial ensures true { show true by decide }\n"
       "sig S(x: U64) -> U64\n"
       "layout L align 8 size 8 { x: U64 at 0 }\n"
       "copy pack P by unit slots 1 { Mk(x: U64) }\n"
       "static V align 8 : U64 = bytes \"00\"\n"
       "extern \"sysv\" fn ext_g(x: U64) -> U64\n"
       "pub fn main() -> U64 { return 0 }\n")
    (let ((idx (imenu--make-index-alist t)))
      (should (assoc "main" (cdr (assoc "Functions" idx))))
      (should (assoc "ext_g" (cdr (assoc "Externs" idx))))
      (should (assoc "L" (cdr (assoc "Layouts" idx))))
      (should (assoc "P" (cdr (assoc "Packs" idx))))
      (should (assoc "S" (cdr (assoc "Signatures" idx))))
      (should (assoc "V" (cdr (assoc "Statics" idx))))
      (should (assoc "trivial" (cdr (assoc "Theorems" idx))))
      (should (assoc "Pos" (cdr (assoc "Specs" idx))))
      (should (assoc "NonZero" (cdr (assoc "Specs" idx)))))))

(ert-deftest lambek-test-visual-erasure-overlays ()
  "Toggling ghost and capability visibility adds/removes invisibility overlays cleanly."
  (lambek-test--with-fontified
      (concat
       "## def Triv: Proposition := true\n"
       "pub fn main() -> U64  # w: IoWait\n"
       "    ## ensures result == 0\n"
       "{\n"
       "    return 0\n"
       "}\n")
    ;; Initially everything visible
    (should-not (invisible-p (lambek-test--pos-of "## def")))
    (should-not (invisible-p (lambek-test--pos-of "# w")))
    ;; Hide ## ghost rail
    (lambek-toggle-ghost-visibility)
    (should (invisible-p (lambek-test--pos-of "## def")))
    (should (invisible-p (lambek-test--pos-of "## ensures")))
    (should-not (invisible-p (lambek-test--pos-of "pub fn")))
    (should-not (invisible-p (lambek-test--pos-of "# w")))
    (should (equal mode-name "Lambek[-##]"))
    ;; Hide # capability rail too
    (lambek-toggle-cap-visibility)
    (should (invisible-p (lambek-test--pos-of "# w")))
    (should (invisible-p (lambek-test--pos-of "## def")))
    (should-not (invisible-p (lambek-test--pos-of "pub fn")))
    (should (equal mode-name "Lambek[-#,-##]"))
    ;; Restore both
    (lambek-toggle-ghost-visibility)
    (lambek-toggle-cap-visibility)
    (should-not (invisible-p (lambek-test--pos-of "## def")))
    (should-not (invisible-p (lambek-test--pos-of "# w")))
    ;; Dim ## ghost rail
    (lambek-toggle-ghost-dimming)
    (should (equal mode-name "Lambek[dim##]"))
    (should (cl-some (lambda (ov) (eq (overlay-get ov 'face) 'shadow))
                     (overlays-at (lambek-test--pos-of "## def"))))
    (lambek-toggle-ghost-dimming)
    (should (equal mode-name "Lambek"))
    (should (null lambek--rail-overlays))))

(ert-deftest lambek-test-smoke-all-examples ()
  "Fontifying and indenting every repository .lbk/.lbkc example succeeds cleanly."
  (let* ((examples-dir (expand-file-name "../../examples" lambek-test--dir))
         (files (directory-files-recursively examples-dir "\\.lbkc?\\'")))
    (should (> (length files) 0))
    (dolist (file files)
      (with-temp-buffer
        (insert-file-contents file)
        (let ((original (buffer-string)))
          (lambek-mode)
          (font-lock-ensure)
          (should (eq major-mode 'lambek-mode))
          (goto-char (point-min))
          (while (not (eobp))
            (unless (looking-at-p "^$")
              (lambek-indent-line))
            (forward-line 1))
          (should (equal (buffer-string) original)))))))

(provide 'lambek-mode-test)

;;; lambek-mode-test.el ends here
