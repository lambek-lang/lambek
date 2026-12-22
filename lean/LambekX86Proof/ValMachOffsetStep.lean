import LambekX86Proof.ValMachScratchStep
import LambekX86Proof.ValMachOffset
import LambekX86Proof.ValMachPartition
import LambekX86Proof.ValMachField

/-! Cover both LEA and explicit multiply/add selection. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {a : MSSAMachine} {s : MSSAState} {c t : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low n d ptr stride lo hi l o : Nat} {w addr : UInt64} {u z : Cursor} {val : RawVal}

def splitPtr (r : RawState) (lo hi l o delta : Nat) :=
  RawMachine.put (RawMachine.put r lo (.ptr l o)) hi (.ptr l (o+delta))

theorem Supply.formAddress
    (h : Supply a s c r x low u.tmp)
    (input : c.reg n < low)
    (idx : ∀ v, Scoped r x v → v (c.reg n) = w)
    (base : ∀ v, Scoped r x v → v (c.reg ptr) = addr)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low)
    (bits : mssaBits r.heap val = some (addr + UInt64.ofNat (stride*w.toNat)))
    (sel : c.offset u ptr n stride d = (t,z)) :
    Supply a s t (RawMachine.put r d val) y low z.tmp := by
  by_cases direct : DirectOffset c n stride
  · obtain ⟨_,eq,mode⟩ := directOffset (p := ptr) (u := u) (d := d) direct
    rw [eq] at sel
    cases sel
    apply h.bind fresh le bound bits
    intro v hv dst real
    obtain ⟨_,b⟩ := real.equations
    apply (mode v _ real.tracked b.facts).op
    rw [base v hv,idx v hv,dst,UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.mul_comm]
  have no := not_or.mp direct
  have none : c.literal (c.reg n) = none := by
    cases e : c.literal (c.reg n) with
    | none => rfl
    | some k => exact False.elim (no.1 (by rw [e]; rfl))
  unfold Ctx.offset at sel
  simp only [none] at sel
  let scale := scaledIndex c (c.reg n) stride
  change (if [1,2,4,8].contains scale.2 then (c.add (.leaAddr (.sib (c.reg ptr) scale.1 scale.2 0) d),u)
    else ((c.add (.aluImm .mul .u64 (.ofNat stride) (c.reg n) u.tmp)).add
      (.alu .add .u64 (c.reg ptr) u.tmp d),{u with tmp := u.tmp+1})) = (t,z) at sel
  rw [ite_eq_right no.2] at sel
  cases sel
  exact h.offset input idx base fresh le bound bits

theorem Supply.partition {b : AllocBlock}
    (h : Supply a s c r x low u.tmp) (al : Aliases c r) (bd : Bound c x)
    (names : Segment x y [lo,hi]) (src : ptr < x.vs.size) (len : n < x.vs.size)
    (raw : r.regs.find? ptr = some (.ptr l o)) (read : RawMachine.word r n = some w)
    (blk : r.heap.getBlock l = some b) (le : o+stride*w.toNat ≤ b.size)
    (bound : y.vs.size ≤ low)
    (sel : (c.add (.movReg (c.reg ptr) lo)).offset u ptr n stride hi = (t,z)) :
    Supply a s t (splitPtr r lo hi l o (stride*w.toNat)) y low z.tmp := by
  obtain ⟨old,bits⟩ := ptrAt (r := r) blk le
  have ids := names.names
  have size := names.size
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids size
  have lt : lo < (frontier hi).vs.size := by rw [frontier_size]; omega
  have first := h.bind (inst := .movReg (c.reg ptr) lo) ids.1 lt
    (by rw [frontier_size]; omega) old (fun _ sc dst _ =>
      (Arithmetic.mov (dst.trans (sc.bits al bd raw old src).symm)).localOp)
  have prev (v) (sc : Scoped (RawMachine.put r lo (.ptr l o)) (frontier hi) v) :=
    (Scoped.put (r := r) (val := .ptr l o) ids.1 lt sc).1
  refine first.formAddress ?_ ?_ ?_ (frontier_size hi).symm (by omega) bound bits sel
  · rw [Ctx.reg,(stable ..).1]
    exact Nat.lt_of_lt_of_le (bd.reg len) h.fits
  · intro v sc
    rw [Ctx.reg,(stable ..).1]
    exact (prev v sc).word al bd read len
  intro v sc
  rw [Ctx.reg,(stable ..).1]
  exact (prev v sc).bits al bd raw old src

end LambekX86Proof.ValMach
