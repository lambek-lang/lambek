import LambekX86Proof.ValFlatAnchoredLocalFree

/-! Reloads may write a protected register. The stub preserves every
callee-save register, and a final result move writes only its destination. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s t : MSSAState} {entry a b q d : IntRegs} {v y : V}
  {sp x : Nat} {map updated : HeapMap} {op : MSSAInstr} {u : X86Reg}

def Interval (fp : Footprint) (v y : V) (lo hi : Nat) :=
  ∀ {kind la bs}, lo ≤ la → la + List.length bs ≤ hi →
    PointsTo v.kernel.space fp v.mem kind la bs → PointsTo y.kernel.space fp y.mem kind la bs

namespace Hint.PointOK
open Hint

theorem survivesCall (ok : PointOK m c pt) (cross : pt.cross = true)
    (live : x ∈ pt.through) (home : regAt c.h x = some (.x86Gpr u)) :
    CalleeSaved (reg u) := by
  rw [ok.home] at home
  have saved := (checkAlloc_respects_abi ok.alloc ok.member).2 pt ok.site cross x live _ home
  rw [ok.arch] at saved
  change NativeReg.x86Gpr u ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List X86Reg).map
    NativeReg.x86Gpr at saved
  simp only [List.map_cons,List.map_nil,List.mem_cons,NativeReg.x86Gpr.injEq,
    List.not_mem_nil,or_false] at saved
  rcases saved with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [reg,CalleeSaved,
    X86Reg.encoding,Gpr.ofNumber,Gpr.ofBits]

theorem untouchedAcross (ok : PointOK m c pt) (loaded : Mem.Loaded s.toMSSACore c.ins a b)
    (defs : pt.defs = op.defs) (keep : PreservesCallee b q)
    (done : Alu.Assigned c op t.toMSSACore q.gpr d.gpr) (cs : CalleeSaved (reg u))
    (notChanged : NativeReg.x86Gpr u ∉ SW.savedAt c.f.shrinkWrap pt) :
    d.gpr.get (reg u) = a.gpr.get (reg u) := by
  rw [done.2 _ (calleeFree cs) ?_,keep _ cs]
  · apply reloadFrame loaded
    intro hit
    obtain ⟨⟨x,g⟩,mem,eq⟩ := List.mem_map.mp hit
    cases eq
    exact notChanged (ok.protectedReg cs (inputsWritten mem pt))
  intro dest hit r get eq
  cases toX86Gpr_injective eq
  exact notChanged (ok.protectedReg cs (outputsWritten get (defs.symm ▸ hit)))

end Hint.PointOK

theorem Ordinary.across (ok : Ordinary m c pt op) (cross : pt.cross = true)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (loaded : Mem.Loaded s.toMSSACore c.ins a b)
    (keep : PreservesCallee b q) (rsp : (q.gpr.get .rsp).toNat = sp)
    (done : Alu.Assigned c op t.toMSSACore q.gpr d.gpr)
    (cur : Current r c.f c.fr sp updated t y)
    (unchanged : ∀ x ∈ pt.through, t.regs.find? x = s.regs.find? x)
    (bits : KeepsBits s.heap t.heap) (image : KeepsImage s.heap t.heap)
    (frame : Interval r.fp v y sp r.x.rsp) :
    AtPoint r c pt sp entry updated pt.through t d y := by
  obtain ⟨start,low,stop,bounds,_⟩ := Spill.checked r.valid ok.member old.current.area.plan
  have le := bounds.bank.le
  have se := bounds.saves.bank.le
  have he := bounds.hi
  have hi := cur.area.hi
  refine ⟨cur,old.abi,?_,?_,?_,?_⟩
  · rw [done.sp (ok.toAssignments.defs ok.defs),rsp]
  · intro g cs
    have saved := old.saved g cs
    split at saved
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨off,get,read⟩ := saved
      have := (bounds.saves.bank.word _ _ get).2.2
      exact ⟨off,get,frame (Nat.le_add_right ..) (by rw [toBytes8]; omega) read⟩
    rename_i h
    rw [ite_eq_right h]
    exact (ok.untouchedAcross loaded ok.defs keep done cs h).trans saved
  · intro eq
    have pos : 0 < c.f.abi.sretBytes := by
      rcases old.abi with h|h|h <;> first | exact h.2 | rw [eq] at h; contradiction
    have := (bounds.saves.hidden pos).2
    exact frame (Nat.le_add_right ..) (by rw [toBytes8]; omega) (old.hidden eq)
  refine PointThrough ok.toPointOK old.regs unchanged bits.val
    (fun _ imm => immutableRecipe old.current.image image imm) ?_ ?_
  · intro x hit reg home
    have cs := ok.survivesCall cross hit home
    rw [done.2 _ (Hint.calleeFree cs) ?_,keep _ cs]
    · exact ok.preserved loaded hit home
    rw [← ok.defs]
    exact ok.different hit home
  intro i off get z held
  have := (bounds.bank.word i off get).2.2
  exact frame (Nat.le_add_right ..) (by rw [toBytes8]; omega) held

end LambekX86Proof.Flat.Stitch
