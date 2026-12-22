import LambekX86Proof.ValFlatAnchoredRead
import LambekX86Proof.ValFlatAnchoredOutside

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s t : MSSAState} {entry a b d : IntRegs} {v y : V}
  {sp cursor top start low stop lo : Nat} {map : HeapMap} {op : MSSAInstr}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {fp : Footprint}

theorem Area.privateRange (area : Area m fn fr sp cursor top fp v map s)
    (bounds : Spill.Bounds fn fr start low stop)
    (free : Vacant s.heap map lo sp) : Vacant s.heap map lo (sp+stop) := by
  have right := Nat.le_refl (sp+stop)
  intro i b live j held
  rcases area.free _ _ live with out|⟨k,cost,mem⟩
  · have := out.2 _ held
    have gap := free _ _ live _ held
    have := bounds.hi
    omega
  obtain ⟨off,_,get,atLoc,stack,base,_⟩ := area.locals.slot _ _ _ mem
  cases Option.some.inj (atLoc.1.symm.trans live.1)
  have noMap : map i = none := by
    rcases area.heap.cell _ _ live with cell|pending
    · exact Option.not_isSome_iff_eq_none.mp (by simp [cell.dynamic,stack])
    exact pending.1
  rw [noMap] at held
  change b.baseAddr ≤ j ∧ j < b.baseAddr + b.size at held
  have := bounds.locals _ _ get
  exact .inr (Nat.le_trans right (Nat.le_trans (Nat.add_le_add_left this sp) (base ▸ held.1)))

theorem Ordinary.afterHeap (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (loaded : Mem.Loaded s.toMSSACore c.ins a b)
    (out : Alu.Assigned c op t.toMSSACore b.gpr d.gpr)
    (cur : Current r c.f c.fr sp map t y)
    (unchanged : ∀ x ∈ pt.through, t.regs.find? x = s.regs.find? x)
    (bits : KeepsBits s.heap t.heap) (image : KeepsImage s.heap t.heap)
    (writes : Framed r.fp s.heap map v y) :
    AtPoint r c pt sp entry map pt.through t d y := by
  obtain ⟨start,low,stop,bounds,_⟩ := Spill.checked r.valid ok.member old.current.area.plan
  have vacant := old.current.area.privateRange bounds old.current.vacant
  have lowLe := bounds.bank.le
  have startLe := bounds.saves.bank.le
  refine ⟨cur,old.abi,?_,?_,?_,?_⟩
  · rw [out.sp (ok.toAssignments.defs ok.defs),ok.preservedSP loaded,old.rsp]
  · have saved := ok.toPointOK.saved loaded ok.defs out bounds
      (y := v) (fun _ h => h) old.saved
    intro g cs
    specialize saved g cs
    split at saved
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨off,get,read⟩ := saved
      have := (bounds.saves.bank.word _ _ get).2.2
      exact ⟨off,get,writes.keep vacant (by omega) (by rw [toBytes8]; omega) read⟩
    rename_i h
    rw [ite_eq_right h]
    exact saved
  · intro eq
    have pos : 0 < c.f.abi.sretBytes := by
      rcases old.abi with h|h|h <;> first | exact h.2 | rw [eq] at h; contradiction
    have := (bounds.saves.hidden pos).2
    exact writes.keep vacant (by omega) (by rw [toBytes8]; omega) (old.hidden eq)
  refine PointThrough ok.toPointOK old.regs unchanged bits.val
    (fun _ imm => immutableRecipe old.current.image image imm)
    (fun _ hit _ reg => ok.through loaded ok.defs ok.fixedAt out hit reg) ?_
  intro i off get z held
  have := (bounds.bank.word i off get).2.2
  exact writes.keep vacant (by omega) (by rw [toBytes8]; omega) held

theorem throughAll (none : pt.defs = []) : pt.through = pt.liveOut := by
  simp [Point.through,none]

end LambekX86Proof.Flat.Stitch
