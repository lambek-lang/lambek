import LambekX86Proof.ValMachFrame

/-! Ghost instructions either edit capabilities, produce one erased
witness, or retype a register without changing its representation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekSpec.Verify

inductive GhostKind where
  | silent
  | proof (d : VReg)
  | copy (src d : VReg)

def kind : GhostOp → GhostKind
  | .castPosVal d _ i _ | .castMem _ d i .. | .uncastMem d i _ | .deposit d _ i .. => .copy i d
  | .alignWeaken d .. | .alignStep d .. => .proof d
  | _ => .silent

def GhostOK (x y : Ctx) : GhostKind → Prop
  | .silent => Frame x y
  | .proof d => ∃ ty, Defines x y d ty ∧ ty.isZeroSlot = true
  | .copy i d => ∃ src ty, x.val i = some src ∧ Defines x y d ty ∧ ty.isZeroSlot = src.isZeroSlot

variable {x y : Ctx} {p : Env} {op : GhostOp}

theorem castMemory {t d ptr i j proofs}
    (run : Verify.castMem p x t d ptr i j proofs = some y) :
    GhostOK x y (.copy ptr d) := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  all_goals
    try obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,v,run⟩ := option_bind_some run
      exact ⟨_,_,get,((Defines.bind v).before (Frame.take tk)).after (Frame.bind run),rfl⟩
    · obtain ⟨_,v,run⟩ := option_bind_some run
      exact ⟨_,_,get,((Defines.bind v).before (Frame.take tk)).after (Frame.bind run),rfl⟩

theorem ghostOK (run : Verify.ghost p x op = some y) : GhostOK x y (kind op) := by
  cases op <;> rw [Verify.ghost.eq_def] at run
  case castPosVal =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨src,get,run⟩ := option_bind_some run
    obtain ⟨ty,cast,run⟩ := option_bind_some run
    refine ⟨src,ty,get,Defines.bind run,?_⟩
    cases src <;> cases cast <;> rfl
  case castPosCap =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take tk).trans (Frame.bind run)
  case alignWeaken | alignStep =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    try
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact ⟨_,Defines.bind run,rfl⟩
  case memSplit | reclaimSplit => exact Frame.divide run
  case joinMem | joinReclaim => exact Frame.appendMem run
  case dupImm =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take tk).trans (Frame.binds run)
  case splitCap =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take tk).trans (Frame.binds run)
  case joinCap =>
    obtain ⟨⟨_,_⟩,a,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,b,run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take a).trans ((Frame.take b).trans (Frame.bind run))
  case dropImm =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact Frame.take tk
  case splitFields | splitUninitVariant => exact Frame.splitFields run
  case joinFields | joinVariant => exact Frame.joinFields run
  case dropTag | padUninit | uninitPad | dropMem | emptyMem | poolDestroy | redeem =>
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take tk).trans (Frame.bind run)
  case reclaimUninit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Frame.take tk).trans (Frame.bind run)
  case castMem => exact castMemory run
  case uncastMem d r caps =>
    cases caps with
    | some pair =>
      cases pair
      exact castMemory run
    | none =>
      obtain ⟨_,get,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      exact ⟨_,_,get,Defines.bind run,rfl⟩
  case brandNew r d =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    have h : Frame x {x with names := x.names.addNom .brand r} := ⟨rfl,rfl⟩
    exact h.trans (Frame.bind run)
  case dropBrand =>
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    cases run
    exact Frame.take tk
  case poolNew =>
    obtain ⟨_,fr,run⟩ := option_bind_some run
    exact (Frame.fresh fr).trans (Frame.bind run)
  case staticCap => exact Frame.bind run
  case deposit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,check,run⟩ := option_bind_some run
    have get := of_decide_eq_true (guarded check)
    rw [Ctx.val,(Frame.take tk).vs] at get
    split at run
    all_goals
      try split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,v,run⟩ := option_bind_some run
      exact ⟨_,_,get,((Defines.bind v).before (Frame.take tk)).after (Frame.bind run),rfl⟩
  case promoteAtomic | demoteAtomic => exact Frame.phase run

theorem GhostOK.grows {k} (ok : GhostOK x y k) :
    x.vs.size ≤ y.vs.size ∧ ValMach.targets y = ValMach.targets x := by
  cases k with
  | silent =>
    change Frame x y at ok
    exact ⟨by rw [ok.vs]; exact Nat.le_refl _,ok.control⟩
  | proof => obtain ⟨_,h,_⟩ := ok; exact ⟨h.grow,h.control⟩
  | copy => obtain ⟨_,_,_,h,_⟩ := ok; exact ⟨h.grow,h.control⟩

end LambekX86Proof.ValMach
