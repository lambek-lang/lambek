import LambekX86Proof.ValFlatAnchoredAssignments
import LambekX86Proof.ValFlatAnchoredReload
import LambekX86Proof.ValFlatTemplatesCtrlDispatchCmp

/-! Reloads realize the operand registers of the current point. -/
namespace LambekX86Proof.Flat.Stitch.Hint.Assignments
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {fp : Footprint} {v : V} {s : MSSACore} {a b : IntRegs}
  {c : NativeLower.Ctx} {pt : Point} {x : Nat}
  (asgn : Assignments c pt)
  (regs : RegsRel fp v a s c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn)

include asgn regs

theorem reload : Mem.Inputs fp v a s c c.ins := by
  intro u g mem
  obtain ⟨hit,no,⟨r,rfl,good,_⟩,_⟩ := asgn.inputs.assigned _ _ mem
  obtain ⟨val,w,loc,find,bits,home,atLoc⟩ := regs u (List.mem_append_left _ hit)
  obtain ⟨word,hw,rfl⟩ := Option.map_eq_some_iff.mp bits
  rw [← asgn.home] at home
  refine ⟨r,word,loc,rfl,fun eq => good.1 (toX86Gpr_injective (s := .rsp) eq),
    ?_,home,fun q h => asgn.immutable u q (h ▸ home),?_,atLoc⟩
  · rw [MSSACore.word,find]
    exact hw
  · rintro g rfl
    simp [regAt,home] at no

variable (loaded : Mem.Loaded s c.ins a b)
include loaded

theorem read (hit : x ∈ pt.uses) : Ctrl.Read c s b.gpr x := by
  have erased := List.mem_eraseDups.mpr hit
  have live : x ∈ pt.liveIn := List.mem_append_left _ erased
  rw [Ctrl.Read]
  cases eq : regAt c.h x with
  | none =>
    obtain ⟨g,found,mem⟩ := asgn.inputs.lookup erased eq
    obtain ⟨r,rfl,good,_⟩ := (asgn.inputs.assigned _ _ mem).2.2.1
    exact ⟨r,by simp [NativeLower.Ctx.reg,eq,found,pure,Except.pure],
      ⟨good.2.1,good.2.2,good.1⟩,loaded.1 _ _ mem⟩
  | some g =>
    obtain ⟨r,rfl,good,_⟩ := asgn.physical _ _ eq
    obtain ⟨val,w,loc,find,bits,home,atLoc⟩ := regs x live
    obtain ⟨word,hw,rfl⟩ := Option.map_eq_some_iff.mp bits
    rw [← asgn.home,resident eq] at home
    cases home
    refine ⟨r,by rw [NativeLower.Ctx.reg,eq]; rfl,⟨good.2.1,good.2.2,good.1⟩,word,?_,?_⟩
    · rw [MSSACore.word,find]
      exact hw
    · rw [loaded.2 _ (asgn.excludes live eq)]
      exact atLoc

theorem alu {i : MSSAInstr} (eq : pt.uses = i.uses) : Alu.Inputs c b.gpr s i := by
  intro u hit
  have use : u ∈ pt.uses := by
    rw [eq]
    unfold Alu.args at hit
    split at hit
    · contradiction
    · exact hit
  obtain ⟨r,ready,free,w,src,phys⟩ := asgn.read regs loaded use
  exact ⟨r,w,ready,⟨free.2.2,free.1,free.2.1⟩,src,phys⟩

theorem condition {q : MachCond} (eq : pt.uses = q.uses) : Ctrl.Reads c s b.gpr q :=
  fun _ hit => asgn.read regs loaded (eq.symm ▸ hit)

end LambekX86Proof.Flat.Stitch.Hint.Assignments
