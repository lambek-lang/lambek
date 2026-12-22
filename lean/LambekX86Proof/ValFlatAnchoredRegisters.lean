import LambekX86Proof.ValFlatAnchoredStable

namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {m : MSSAProg} {pt : Point} {c : NativeLower.Ctx}
  {x : Nat} {u : X86Reg} {s t : MSSACore} {a b d entry : IntRegs} {op : MSSAInstr}
  {sp start low stop : Nat} {fp : Footprint} {v y : V}

theorem calleeFree (cs : CalleeSaved (reg u)) : reg u ∉ Alu.scratchRegs op := by
  unfold CalleeSaved at cs
  unfold Alu.scratchRegs
  split
  · unfold Alu.temps
    split <;> simp [Alu.divTemps] <;> grind
  · simp
  simp; grind

theorem reloadFrame (loaded : Mem.Loaded s c.ins a b)
    (unwritten : NativeReg.x86Gpr u ∉ (c.ins.map Prod.snd)) :
    b.gpr.get (reg u) = a.gpr.get (reg u) := by
  apply loaded.2
  intro i r hit same
  cases toX86Gpr_injective same
  exact unwritten (List.mem_map.mpr ⟨_,hit,rfl⟩)

namespace PointOK
variable (ok : PointOK m c pt)
include ok

theorem untouched (loaded : Mem.Loaded s c.ins a b) (defs : pt.defs = op.defs)
    (done : Alu.Assigned c op t b.gpr d.gpr) (cs : CalleeSaved (reg u))
    (notChanged : NativeReg.x86Gpr u ∉ SW.savedAt c.f.shrinkWrap pt) :
    d.gpr.get (reg u) = a.gpr.get (reg u) := by
  rw [done.2 _ (calleeFree cs) ?_]
  · apply reloadFrame loaded
    intro hit
    obtain ⟨⟨x,g⟩,mem,eq⟩ := List.mem_map.mp hit
    cases eq
    exact notChanged (ok.protectedReg cs (inputsWritten mem pt))
  intro dest hit r get eq
  cases toX86Gpr_injective eq
  exact notChanged (ok.protectedReg cs (outputsWritten get (defs.symm ▸ hit)))

theorem saved (loaded : Mem.Loaded s c.ins a b) (defs : pt.defs = op.defs)
    (done : Alu.Assigned c op t b.gpr d.gpr)
    (bounds : Spill.Bounds c.f c.fr start low stop)
    (above : Above fp v y (sp+start))
    (old : SavedRel fp v c.fr sp entry a (SW.savedAt c.f.shrinkWrap pt)) :
    SavedRel fp y c.fr sp entry d (SW.savedAt c.f.shrinkWrap pt) := by
  intro r cs
  specialize old r cs
  split at old
  · rename_i h
    obtain ⟨off,get,read⟩ := old
    rw [ite_eq_left h]
    exact ⟨off,get,above (Nat.add_le_add_left (bounds.saves.bank.word _ _ get).1 sp) read⟩
  rename_i h
  rw [ite_eq_right h]
  exact (ok.untouched loaded defs done cs h).trans old

theorem through (loaded : Mem.Loaded s c.ins a b) (defs : pt.defs = op.defs)
    (fixedAt : pt.constraint = fixed .x86_64 op false)
    (done : Alu.Assigned c op t b.gpr d.gpr)
    (hit : x ∈ pt.through) (home : regAt c.h x = some (.x86Gpr u)) :
    d.gpr.get (reg u) = a.gpr.get (reg u) := by
  have good := usable (ok.physical _ _ home)
  rw [done.2 _ (noScratch good fixedAt (ok.avoid hit home)) ?_]
  · exact ok.preserved loaded hit home
  rw [← defs]
  exact ok.different hit home

theorem nextRegs (loaded : Mem.Loaded s c.ins a b) (defs : pt.defs = op.defs)
    (fixedAt : pt.constraint = fixed .x86_64 op false)
    (done : Alu.Assigned c op t b.gpr d.gpr)
    (bounds : Spill.Bounds c.f c.fr start low stop)
    (above : Above fp v y (sp+start))
    (regs : RegsRel fp v a s c.f c.fr sp pt.liveIn)
    (update : Update s op.defs t) (same : t.heap = s.heap) :
    RegsRel fp y d t c.f c.fr sp pt.through := by
  refine PointThrough ok regs ?_ (fun _ _ h => same.symm ▸ h)
    (fun _ h => sameRecipe same h) (fun _ hit _ home => ok.through loaded defs fixedAt done hit home) ?_
  · intro j hit
    apply update.find
    simpa [← defs] using (List.mem_filter.mp hit).2
  intro i off get z
  exact above (Nat.add_le_add_left
    (Nat.le_trans bounds.saves.bank.le (bounds.bank.word _ _ get).1) _)

end PointOK
end LambekX86Proof.Flat.Stitch.Hint
