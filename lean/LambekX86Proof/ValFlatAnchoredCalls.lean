import LambekX86Proof.ValFlatAnchoredSpan

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

def callsOut : MSSAExpr → Bool
  | .step op _ => runtimeCall .x86_64 op
  | .call .. | .exit .. => true
  | _ => false

namespace NeedsProof

theorem step (r : Needs) (op : MSSAInstr) (has : r.calls = true ∨ runtimeCall .x86_64 op = true) :
    (r.step .x86_64 op).calls = true := by
  cases op <;> try exact Bool.or_eq_true_iff.mpr has
  all_goals
    try exact has.resolve_right (fun h => nomatch h)
  case fence kind => cases kind <;> first | rfl | exact Bool.or_eq_true_iff.mpr has | exact has.resolve_right (fun h => nomatch h)
  case unop op _ _ => cases op <;> first | exact Bool.or_eq_true_iff.mpr has | exact has.resolve_right (fun h => nomatch h)
  case divConst _ _ _ _ sign _ _ => cases sign <;> first | exact Bool.or_eq_true_iff.mpr has | exact has.resolve_right (fun h => nomatch h)

variable (cs : Classes) (h : Homes)

mutual
theorem tree (env : Scope) (r : Needs) (e : MSSAExpr) (has : r.calls = true) :
    (needsIn .x86_64 env cs h r e).calls = true := by
  cases e <;> try exact has
  case tailCall k xs a => cases k <;> first | rfl | exact has
  case exit => rfl
  all_goals rw [needsIn]
  case step op n => exact tree env _ n (step r op (.inl has))
  case call k xs ds a n => exact tree env _ n rfl
  case spawn fn xs d y z => exact tree env _ z (tree env _ y rfl)
  case join _ _ n => exact tree env _ n rfl
  case jp _ _ b n => exact tree _ _ n (tree env r b has)
  case loop _ _ b => exact tree _ _ b has
  case branch q es => exact arms env r es has
  case ret xs a => unfold Needs.ret; split <;> exact has

theorem arms (env : Scope) (r : Needs) (es : List MSSAExpr) (has : r.calls = true) :
    (armNeeds .x86_64 env cs h r es).calls = true := by
  cases es with
  | nil => exact has
  | cons e es => rw [armNeeds]; exact arms env _ es (tree env r e has)
end

theorem inside {e b : MSSAExpr} (path : Inside e b) (calls : callsOut e = true)
    (env : Scope) (r : Needs) : (needsIn .x86_64 env cs h r b).calls = true := by
  induction path generalizing r env with
  | here =>
    cases e <;> try contradiction
    case step op n => rw [needsIn]; exact tree cs h env _ n (step r op (.inr calls))
    case call => rw [needsIn]; exact tree cs h _ _ _ rfl
    case exit => rfl
  | step _ ih | call _ ih | join _ ih | loop _ ih | jpRight _ ih | spawnRight _ ih =>
    rw [needsIn]; exact ih _ _
  | jpLeft _ ih | spawnLeft _ ih => rw [needsIn]; exact tree cs h _ _ _ (ih _ _)
  | arm mem _ ih =>
    rw [needsIn]
    induction mem generalizing r with
    | head => rw [armNeeds]; exact arms cs h _ _ _ (ih _ _)
    | tail _ _ rest => rw [armNeeds]; exact rest _

end NeedsProof

theorem callLink {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {e : MSSAExpr}
    (arch : m.arch = .x86_64) (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (path : Inside e fn.body) (has : callsOut e = true) : fr.link = true := by
  have req : (requirements m fn).calls = true := by
    unfold requirements needs
    rw [arch]
    exact NeedsProof.inside _ _ path has _ _
  rw [arch] at plan
  rw [frameLink plan,req]
  rfl

end LambekX86Proof.Flat.Stitch
