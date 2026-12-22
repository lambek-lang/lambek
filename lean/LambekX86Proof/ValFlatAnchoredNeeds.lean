import LambekX86Proof.ValFlatAnchoredColour

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower

namespace ColourGrowth

theorem step (r : Needs) (i : MSSAInstr) : ColourGrowth r.stack (r.step .x86_64 i).stack := by
  cases i <;> try exact refl _
  case stackAlloc k n a d => exact (reserveColour k n a r.stack).1
  case fence kind => cases kind <;> exact refl _
  case unop op _ _ => cases op <;> exact refl _
  case divConst _ _ _ _ sign _ _ => cases sign <;> exact refl _

variable (cs : RegAlloc.Classes) (h : RegAlloc.Homes)

mutual
theorem tree (env : Scope) (r : Needs) (e : MSSAExpr) :
    ColourGrowth r.stack (needsIn .x86_64 env cs h r e).stack := by
  cases e <;> try exact refl _
  case tailCall k xs a => cases k <;> exact refl _
  all_goals rw [needsIn]
  case step i n => exact (step r i).trans (tree env _ n)
  case call k xs ds a n => apply trans _ (tree env _ n); exact refl _
  case spawn fn xs y l n =>
    apply trans _ (tree env _ n)
    apply trans _ (tree env _ l)
    exact refl _
  case join _ _ n => apply trans _ (tree env _ n); exact refl _
  case jp _ _ b n => exact (tree env _ b).trans (tree _ _ n)
  case loop _ _ b => apply trans _ (tree _ _ b); exact refl _
  case branch q es => exact arms env r es
  case ret xs a => unfold Needs.ret; split <;> exact refl _

theorem arms (env : Scope) (r : Needs) (es : List MSSAExpr) :
    ColourGrowth r.stack (armNeeds .x86_64 env cs h r es).stack := by
  cases es with
  | nil => rw [armNeeds]; exact refl _
  | cons e es => rw [armNeeds]; exact (tree env r e).trans (arms env _ es)
end

theorem inside {k n a d : Nat} {next e : MSSAExpr}
    (path : Inside (.step (.stackAlloc k n a d) next) e) (env : Scope) (r : Needs) :
    Covers (needsIn .x86_64 env cs h r e).stack k n a := by
  induction path generalizing env r with
  | here =>
    rw [needsIn]
    exact (tree ..).grow _ _ _ (reserveColour k n a r.stack).2.1
  | step _ ih | call _ ih | join _ ih | loop _ ih | jpRight _ ih | spawnRight _ ih =>
    rw [needsIn]; exact ih _ _
  | jpLeft _ ih | spawnLeft _ ih => rw [needsIn]; exact (tree ..).grow _ _ _ (ih _ _)
  | arm mem _ ih =>
    rw [needsIn]
    induction mem generalizing r with
    | head => rw [armNeeds]; exact (arms ..).grow _ _ _ (ih env r)
    | tail _ _ rest => rw [armNeeds]; exact rest _

end ColourGrowth

variable {m : MSSAProg} {fn : MSSAFunc}

theorem stackColours (arch : m.arch = .x86_64) (fn : MSSAFunc) :
    ((requirements m fn).stack.map Prod.fst).Nodup := by
  unfold requirements needs
  rw [arch]
  exact (ColourGrowth.tree ..).unique (List.nodup_nil)

theorem stackCovers {k n a d next} (arch : m.arch = .x86_64)
    (path : Inside (.step (.stackAlloc k n a d) next) fn.body) :
    Covers (requirements m fn).stack k n a := by
  unfold requirements needs
  rw [arch]
  exact ColourGrowth.inside _ _ path _ _

end LambekX86Proof.Flat.Stitch
