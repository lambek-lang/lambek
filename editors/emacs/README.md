# lambek-mode (Emacs)

Major mode for editing Lambek (`.lbk` and `.lbkc`) files in GNU Emacs 27.1+.

## Highlights

- **Column-accurate 3-column syntax highlighting** mirroring `LambekLang/Lexer.lean`:
  - **Column 0** (runtime code): `fn`, `layout`, `copy pack`, `sig`, `static`, `extern`, control flow, built-in types, LIR ops, `@region` tags, contextual clauses (`at N`, `by tag`/`unit`/`niche_null`/`niche_zero`, `zero(...)`, `= bytes "..."`, `stack N`).
  - **Column 1** (`#` linear capability rail): distinct `#` marker, capability types (`Memory`, `Base`, `IoWait`, `Pool`, `PoolRo`, `Atomic`), permissions (`Unique`, `Uninit`, `Imm`), `@cell`/`@pool` tags, and transitions (`->`, `-*`).
  - **Column 2** (`##` erased pSTT logic/proof rail): distinct `##` marker, unified 5-keyword declarations (`def`, `inductive`, `quotient`, `subobject`, `theorem`), contracts (`requires`, `ensures`, `invariant`, `decreases`, `unreachable`), sorts (`Type`, `LargeType`, `Proposition`, `LargeProposition`, `Inhabited`), proof steps, tactics, and `extern lean`/`isabelle`.
  - **Line comments** (`//`): never confused with `#` or `##` rails, and `#`/`##`/`//` inside `"..."` strings are protected.
- **Rail- and brace-aware indentation** (`lambek-indent-offset`, default `4`), aligning `case` with `match`, indenting `fn` `## requires`/`## ensures` rails, and aligning multi-line inline `##` continuations.
- **Imenu support** (`M-x imenu`) for Functions, Externs, Layouts, Packs, Signatures, Statics, Theorems, and Specs.
- **Interactive visual erasure & dimming** (pure overlays; never edits buffer text).

## Installation

### Manual (`load-path`)

Add to your `init.el`:

```elisp
(add-to-list 'load-path "/path/to/lambek/editors/emacs")
(require 'lambek-mode)
```

### `use-package` (Emacs 29+)

```elisp
(use-package lambek-mode
  :load-path "/path/to/lambek/editors/emacs"
  :mode "\\.lbkc?\\'")
```

## Keybindings

| Key | Command | Description |
| --- | --- | --- |
| `C-c C-g` | `lambek-toggle-ghost-visibility` | Hide/show `##` erased logic rail (live spec erasure) |
| `C-c C-r` | `lambek-toggle-cap-visibility` | Hide/show `#` capability rail (live cap erasure) |
| `C-c C-d` | `lambek-toggle-ghost-dimming` | Dim/undim `##` rail with `shadow` face |
| `C-c C-f` | `lambek-format-buffer` | Format with `lambek_lang --fmt clean` (`C-u` for `expand`) |
| `C-c C-v` | `lambek-check-buffer` | Verify with `lambek_lang --check-spec --check-erasure` |

## Customizing Faces

Run `M-x customize-group RET lambek-faces RET`, or override faces in your `init.el`.
For example, to tint the `#` and `##` rails as subtle colored columns:

```elisp
(custom-set-faces
 '(lambek-cap-rail-face   ((t :inherit font-lock-preprocessor-face)))
 '(lambek-ghost-rail-face ((t :inherit shadow :slant italic))))
```

## Running Tests

From the repository root:

```sh
emacs -Q --batch --eval '(setq byte-compile-error-on-warn t)' \
  -L editors/emacs -f batch-byte-compile editors/emacs/lambek-mode.el
emacs -Q --batch -L editors/emacs -l lambek-mode-test.el \
  -f ert-run-tests-batch-and-exit
```
