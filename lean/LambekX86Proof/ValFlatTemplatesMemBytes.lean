import LambekX86Proof.ValFlatTemplatesLayout
import LambekX86Proof.ValFlatTemplatesRemat

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

/-! Relate the little-endian word interface of MSSA to x86 byte lanes. -/

private theorem bytesNat (n x : Nat) :
    (encodeBytesNat n x).map UInt8.toBitVec =
      (List.range n).map (fun i => BitVec.ofNat 8 (x / 256^i)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [encodeBytesNat, List.range_succ_eq_map, List.map_cons, List.map_cons, ih,
        List.map_map]
    congr 1
    · apply BitVec.eq_of_toNat_eq
      simp only [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', BitVec.toNat_ofNat,
        Nat.pow_zero, Nat.div_one]
      omega
    · simp only [Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.succ_eq_add_one]

theorem bytes (w : IntWidth) (x : UInt64) :
    (encodeWidth w x).map UInt8.toBitVec = Bits.toBytes (x.toBitVec.setWidth (width w).bits) := by
  rw [encodeWidth, bytesNat, Bits.toBytes,
    show (width w).bits / 8 = w.byteWidth by cases w <;> rfl]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  simp only [Bits.lane, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have size : (width w).bits = 8*i + 8 + ((width w).bits - (8*i + 8)) := by
    have : (width w).bits = 8 * w.byteWidth := by cases w <;> rfl
    omega
  rw [size, Nat.pow_add, Nat.pow_add, Nat.mul_assoc,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.pow_mul]

theorem decoded {w : IntWidth} {xs x} (ok : decodeWidth w xs = some x) :
    (x.toBitVec.setWidth (width w).bits).setWidth 64 = x.toBitVec := by
  have enc := encodeWidth_decodeWidth ok
  have eq := decodeWidth_encodeWidth w x
  rw [enc,ok] at eq
  have pow : 256 ^ w.byteWidth = 2 ^ (width w).bits := by cases w <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have h := congrArg UInt64.toNat (Option.some.inj eq)
  rw [IntWidth.trunc64,UInt64.toNat_ofNat',pow] at h
  exact h.symm

/-- RawHeap lookup uses the first entry for a location. The provenance
condition holds when allocation identifiers are unique, including dead cells. -/
def Indexed (h : RawHeap) : Prop :=
  ∀ b ∈ h.blocks, h.getBlock b.loc = some b

theorem resolved {h : RawHeap} {l off : Nat} {b : AllocBlock} {x : UInt64}
    (index : Indexed h) (ptr : resolvePtr h x = some (.ptr l off)) (live : Live h l b) :
    b.baseAddr + off = x.toNat := by
  obtain ⟨c,hit,eq⟩ := Option.bind_eq_some_iff.mp ptr
  cases Option.some.inj eq
  cases Option.some.inj ((index c (List.mem_of_find?_eq_some hit)).symm.trans live.1)
  have covered := List.find?_some hit
  simp only [containsAddr,Bool.and_eq_true,decide_eq_true_eq] at covered
  exact Nat.add_sub_of_le covered.2.1

variable {v : V} {s : MSSACore} {fp : Footprint} {m : HeapMap} {w : IntWidth}
    {x y : UInt64} {g : RawHeap}

theorem loadBytes (heap : HeapRel fp v s.heap m) (index : Indexed s.heap)
    (ok : s.load w x = some y) :
    PointsTo v.kernel.space fp v.mem .read x.toNat
      (Bits.toBytes (y.toBitVec.setWidth (width w).bits)) ∧
    (y.toBitVec.setWidth (width w).bits).setWidth 64 = y.toBitVec := by
  obtain ⟨val,ptr,more⟩ := Option.bind_eq_some_iff.mp ok
  cases val <;> try contradiction
  obtain ⟨xs,read,dec⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b,live,held⟩ := heap.readBytes read
  refine ⟨?_,decoded dec⟩
  rw [resolved index ptr live, ← encodeWidth_decodeWidth dec, bytes] at held
  exact held

theorem storeBytes {l off} (heap : HeapRel fp v s.heap m) (index : Indexed s.heap)
    (apart : v.kernel.space.Apart) (ptr : resolvePtr s.heap x = some (.ptr l off))
    (ok : s.heap.writeBytes l off (encodeWidth w y) = some g) :
    (∃ old, List.length old = (width w).bytes ∧
      PointsTo v.kernel.space fp v.mem .write x.toNat old) ∧
    HeapRel fp {v with mem := v.kernel.space.store v.mem x.toNat (Bits.toBytes (y.toBitVec.setWidth (width w).bits))} g m := by
  obtain ⟨b,live,⟨old,len,held⟩,next⟩ := heap.writeBytes apart ok
  rw [resolved index ptr live] at held next
  rw [bytes] at next
  rw [encodeWidth_length, show w.byteWidth = (width w).bytes by cases w <;> rfl] at len
  exact ⟨⟨old,len,held⟩,next⟩

end LambekX86Proof.Flat.Mem
