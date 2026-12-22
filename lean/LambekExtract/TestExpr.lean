import LambekSpec.Syntax

namespace LambekExtract
open LambekSpec

/-- Count matching instructions or control nodes directly in the extracted tree. -/
def countNodes (test : Expr → Bool) (e : Expr) : Nat :=
  (test e).toNat + match e with
  | .step _ k | .call _ _ _ _ _ _ _ k | .threadJoin _ _ _ _ _ k
  | .loop _ _ _ _ _ _ k => countNodes test k
  | .jp _ _ _ _ body k => countNodes test body + countNodes test k
  | .branch _ arms => (arms.map (countNodes test)).sum
  | _ => 0

end LambekExtract
