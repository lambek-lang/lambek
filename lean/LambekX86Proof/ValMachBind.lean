import LambekX86Proof.ValMachBank

/-! Binding fresh ports after a jump. Existing register entries above the
SSA frontier may be overwritten, as happens on the second loop iteration. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

structure Registers (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSACore) : Prop where
  aliases : Aliases c r
  bound : Bound c x
  words : ∃ v, WordEnv r v
  tracked : Tracked x c r
  origin : Known x c r s
  known : ∀ v, Scoped r x v → Facts c v ∧ Available c v s

variable {x y : Verify.Ctx} {c : Ctx} {r : RawState} {s : MSSACore}
  {d : VReg} {ty : Verify.V} {w : UInt64} {a : RawVal} {ps : ValPorts}

theorem Registers.bank {low} (h : Registers x c r s) (lim : x.vs.size ≤ low) :
    Bank x c r s low low :=
  ⟨h.aliases,h.bound,h.words,lim,Nat.le_refl _,h.origin,fun v sc =>
    ⟨v,.refl ..,h.tracked _ sc,h.known v sc⟩⟩

theorem Bank.registers {low} (h : Bank x c r s low low) : Registers x c r s := by
  have valid (v) (sc : Scoped r x v) : Tracks c v r ∧ Facts c v ∧ Available c v s := by
    obtain ⟨w,fill,ok⟩ := h.known _ sc
    have eq : w = v := by
      funext i
      rcases Nat.lt_or_ge i low with lt|ge
      · exact fill.source i lt
      exact fill.future i ge
    rw [← eq]
    exact ok
  exact ⟨h.aliases,h.bound,h.words,fun v sc => (valid v sc).1,h.origin,fun v sc => (valid v sc).2⟩

theorem Registers.change {u : RawState} {t : MSSACore} (h : Registers x c r s)
    (vs : y.vs = x.vs) (raw : u.regs = r.regs) (regs : t.regs = s.regs)
    (heap : t.heap = s.heap) (same : u.heap = r.heap) (stack : u.hwStack = r.hwStack) : Registers y c u t := by
  exact ((h.bank (Nat.le_refl _)).change vs raw regs heap same stack).registers

theorem Registers.bind {vs ws rs ts} {bitsList : List UInt64} (h : Registers x c r s) (params : Parameters c x ps y)
    (fits : Fits ps vs) (pair : Matching (vs.filter (· != .zeroSlot)) ws)
    (bits : List.mapM (mssaBits s.heap) ws = some bitsList)
    (bits' : (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bitsList)
    (raw : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some rs)
    (mach : RawMachine.bindVals s.regs ((ports ps).map Prod.fst) ws = some ts) :
    Registers y (c.bind ((ports ps).map Prod.fst)) {r with regs := rs} {s with regs := ts} := by
  exact ((h.bank params.bounds.1).bind params (Nat.le_refl _) fits pair bits bits' raw mach).registers

end LambekX86Proof.ValMach
