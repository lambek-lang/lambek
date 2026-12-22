import LambekX86Proof.ValMachScratch
import LambekX86Proof.ValMachRemainder
import LambekX86Proof.ValMachOffset

/-! Private arithmetic chains for interval splitting and pointer offsets. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s : MSSAState} {c : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low high i n d j p stride : Nat} {u w : UInt64} {inst : MSSAInstr} {val : RawVal}

theorem Supply.bind (h : Supply a s c r x low high)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low)
    (bits : mssaBits r.heap val = some w)
    (op : ∀ v, Scoped r x v → v d = w → Realized a s c r v → LocalOp a s c r v inst) :
    Supply a s (c.add inst) (RawMachine.put r d val) y low high := by
  refine ⟨bound,h.room,?_⟩
  intro v hv
  obtain ⟨prev,dst⟩ := Scoped.put (r := r) (val := val) fresh le hv
  obtain ⟨z,fill,real⟩ := h.realize v prev
  have eq : z d = w := by
    rw [fill.source d (Nat.lt_of_lt_of_le le bound)]
    rcases dst with hit|rfl
    · exact Option.some.inj (hit.symm.trans bits)
    cases bits
  have ext := real.add (op z (fill.scoped h.fits prev) eq real)
  exact ⟨_,fill,ext.tracked.replace rfl rfl rfl (.refl _),ext.equations,ext.available⟩

theorem Supply.split (h : Supply a s c r x low high)
    (idx : ∀ v, Scoped r x v → v i = u) (len : ∀ v, Scoped r x v → v n = w)
    (lt : u.toNat < w.toNat)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low) :
    Supply a s (c.split high i n d)
      (RawMachine.put r d (RawMachine.num (w.toNat-u.toNat-1))) y low (high+1) := by
  let diff := UInt64.ofNat (w.toNat-u.toNat)
  have size : diff.toNat = w.toNat-u.toNat :=
    uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.toNat_lt)
  have minus : Supply a s (c.add (.alu .sub .u64 n i high)) r x low (high+1) := by
    apply h.scratch diff
    intro v hv dst _
    apply Arithmetic.localOp
    apply Arithmetic.alu
    rw [idx v hv,len v hv,dst]
    unfold diff
    rw [subWord (Nat.le_of_lt lt),UInt64.ofNat_toNat]
  apply minus.bind fresh le bound (w := .ofNat (w.toNat-u.toNat-1)) rfl
  intro v hv dst real
  obtain ⟨_,b⟩ := real.equations
  have eq : v high = diff := by
    have get : (c.add (.alu .sub .u64 n i high)).facts.get high =
        some (.alu .sub .u64 n i high) := by rw [added]; exact Verify.Table.get_put_same ..
    rw [b.facts.alu get]
    rw [idx v hv,len v hv]
    unfold diff
    rw [subWord (Nat.le_of_lt lt),UInt64.ofNat_toNat]
  apply Arithmetic.localOp
  apply Arithmetic.imm
  have positive : 1 ≤ diff.toNat := by rw [size]; omega
  rw [dst,IntWidth.trunc64_u64,eq,← size,subWord positive]
  rfl

theorem Supply.offset (h : Supply a s c r x low high)
    (input : i < low) (idx : ∀ v, Scoped r x v → v i = u) (base : ∀ v, Scoped r x v → v p = w)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low)
    (bits : mssaBits r.heap val = some (w + UInt64.ofNat (stride*u.toNat))) :
    Supply a s ((c.add (.aluImm .mul .u64 (.ofNat stride) i high)).add (.alu .add .u64 p high d))
      (RawMachine.put r d val) y low (high+1) := by
  let off := u * UInt64.ofNat stride
  have scale : Supply a s (c.add (.aluImm .mul .u64 (.ofNat stride) i high)) r x low (high+1) := by
    apply h.scratch off
    intro v hv dst _
    apply Arithmetic.localOp
    apply Arithmetic.imm
    rw [idx v hv,dst,IntWidth.trunc64_u64,immNat,mulWord]
  apply scale.bind fresh le bound bits
  intro v hv dst real
  have eq : v high = off := by
    let ins := MSSAInstr.aluImm .mul .u64 (.ofNat stride) i high
    have get : (c.add ins).facts.get high = some (c.fact ins) := by
      rw [added]; exact Verify.Table.get_put_same ..
    obtain ⟨_,b⟩ := real.equations
    unfold ins at get
    rw [Ctx.fact] at get
    cases lit : c.literal i with
    | none =>
      rw [lit] at get
      rw [(real.tracked.shape get).mul rfl,idx v hv]
    | some k =>
      rw [lit] at get
      have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le input h.room)
      have literal : (c.add ins).literal i = some k := by
        rw [Ctx.literal,added]
        simp only [ins,MSSAInstr.defs,Verify.Table.get_put_ne _ _ ne]
        exact lit
      have same := (b.facts.literal literal).symm.trans (idx v hv)
      unfold off
      rw [← same]
      exact b.facts.literal (by rw [Ctx.literal,get]; rfl)
  apply Arithmetic.localOp
  apply Arithmetic.alu
  rw [eq,base v hv,dst,UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.mul_comm,
    ← addWord,UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.ofNat_toNat]

end LambekX86Proof.ValMach
