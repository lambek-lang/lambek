import LambekLang.PSTT.ToKexp

/-! Print the same closed-universe CIC fragment as ToKexp. Explicit
applications, raw Nat literals and recursors keep Lean's elaborator from
introducing typeclass operations or auxiliary match definitions into a
declaration whose body is part of the link interface. -/
namespace LambekLang.PSTT.VC
open Lean

def freeName (x : FVarId) : String :=
  match x.name with
  | .str `T s => if s.toList.head?.any Char.isUpper then "_" ++ s else "_ty_" ++ s
  | .str `H s => "_inst_" ++ s
  | .str `v s => "_v_" ++ s
  | n => n.toString

private def level : Level → Res Nat
  | .zero => pure 0
  | .succ u => return (← level u) + 1
  | _ => throw "expected a closed numeral universe in VC"

private def printTerm (depth : Nat) (head : Bool) : Expr → Res String
  | .fvar x => return freeName x
  | .bvar i => do
    unless i < depth do throw "unbound VC index"
    return s!"_b{depth - i - 1}"
  | .sort .zero => pure "Prop"
  | .sort (.succ u) => do
    let l ← level u
    return if l == 0 then "Type" else s!"(Type {l})"
  | .const n us => do
    let levels ← us.mapM level
    let suffix := if levels.isEmpty then "" else ".{" ++ String.intercalate ", " (levels.map toString) ++ "}"
    return "@" ++ n.toString ++ suffix
  | .lit (.natVal n) => return s!"(nat_lit {n})"
  | .app f x => do
    let app := s!"{← printTerm depth true f} {← printTerm depth false x}"
    return if head then app else "(" ++ app ++ ")"
  | .lam _ t b .default => return s!"(fun (_b{depth} : {← printTerm depth false t}) => {← printTerm (depth+1) false b})"
  | .forallE _ t b .default => return s!"(∀ (_b{depth} : {← printTerm depth false t}), {← printTerm (depth+1) false b})"
  | .letE _ t v b _ =>
    return s!"(let _b{depth} : {← printTerm depth false t} := {← printTerm depth false v}; {← printTerm (depth+1) false b})"
  | .mdata _ e => printTerm depth false e
  | _ => throw "unsupported CIC expression in VC"

def leanTerm (depth : Nat) := printTerm depth false

end LambekLang.PSTT.VC
