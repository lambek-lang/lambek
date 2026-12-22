import LambekX86Proof.RuntimeMap
import LambekX86Proof.RuntimeAlign

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {la loc : Nat} {kind : AccessKind} {bs : List Byte}

variable {size align : U64}

def install (v : V) (p base len : U64) : V :=
  storeAt (storeAt v (p + -16#64) base) (p + -8#64) len

private theorem freshOutside (new : Fresh v y base len) (nz : 0 < len.toNat)
    (held : PointsTo v.kernel.space f v.mem kind la bs) :
    bs = [] ∨ la + bs.length ≤ base.toNat ∨ base.toNat + len.toNat ≤ la := by
  by_cases empty : bs = []
  · exact .inl empty
  right
  have pos := List.length_pos_iff.mpr empty
  have aligned : base.toNat % 4096 = 0 := by
    simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth]
      using new.aligned
  apply Classical.byContradiction
  intro bad
  let k := base.toNat - la
  apply outsideFresh new held k (by unfold k; omega)
  simp only [PageRange.toList, PageRange.of, pageOf, pagesFor, pageBytes, List.mem_range']
  exact ⟨(la+k)/4096 - base.toNat/4096, by unfold k; omega, by unfold k; omega⟩

theorem addressBounds (lo : base.toNat + 16 ≤ ptr.toNat) :
    (ptr + -16#64).toNat + 16 = ptr.toNat ∧ (ptr + -8#64).toNat + 8 = ptr.toNat := by
  unfold Bits.toNat at *
  rw [← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg,
    BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow]; omega),
    BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

structure Allocation (f : Footprint) (v y : V) (ptr base len size align : U64) : Prop where
  header : Header f y ptr base len
  payloadLow : base.toNat + 16 ≤ ptr.toNat
  payloadEnd : ptr.toNat + size.toNat ≤ base.toNat + len.toNat
  aligned : ptr.toNat % align.toNat = 0
  zeroed : ∀ access, access = AccessKind.read ∨ access = .write →
    PointsTo y.kernel.space f y.mem access ptr.toNat (List.replicate size.toNat 0#8)
  frame : ∀ {kind la bs}, PointsTo v.kernel.space f v.mem kind la bs →
    Outside base len la bs.length ∧ PointsTo y.kernel.space f y.mem kind la bs
  heap : HeapReady y
  apart : y.kernel.space.Apart
  silent : y.trace = v.trace
  filter : (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp

theorem installHeader (heap : HeapReady v) (apart : v.kernel.space.Apart)
    (spare : Spare f v) (new : Fresh v y base len) (post : MemoryPost 0 v y)
    (power : align.toNat.isPowerOfTwo) (length : len.toNat = size.toNat + 16 + align.toNat)
    (eq : ptr = payload base align) :
    let a := ptr + -16#64
    let b := ptr + -8#64
    let mid := storeAt y a base
    PointsTo y.kernel.space f y.mem .write a.toNat (List.replicate 8 0#8) ∧
    PointsTo mid.kernel.space f mid.mem .write b.toNat (List.replicate 8 0#8) ∧
    (∀ {kind la bs}, PointsTo v.kernel.space f v.mem kind la bs →
      PointsTo mid.kernel.space f mid.mem kind la bs) ∧
    Allocation f v (install y ptr base len) ptr base len size align := by
  obtain ⟨lo, hi, aligned, word, low⟩ := payload_bounds new power length
  rw [← eq] at lo hi aligned word
  have ⟨first, second⟩ := addressBounds lo
  have pos : 0 < len.toNat := by omega
  have distinct := mapApart heap apart new
  let a := ptr + -16#64
  let b := ptr + -8#64
  let mid := storeAt y a base
  have aWrite := freshZeros (la := a.toNat) (n := 8) heap spare new
    (by unfold a; omega) (by unfold a; omega) (.inr rfl)
  have aRead := freshZeros (la := a.toNat) (n := 8) heap spare new
    (by unfold a; omega) (by unfold a; omega) (.inl rfl)
  have bWrite := freshZeros (la := b.toNat) (n := 8) heap spare new
    (by unfold b; omega) (by unfold b; omega) (.inr rfl)
  have bRead := freshZeros (la := b.toNat) (n := 8) heap spare new
    (by unfold b; omega) (by unfold b; omega) (.inl rfl)
  have left : a.toNat + base.toBytes.length ≤ b.toNat := by
    rw [toBytes8]; unfold a b; omega
  have afterA {kind : AccessKind} {la bs} (held : PointsTo v.kernel.space f v.mem kind la bs) :
      PointsTo mid.kernel.space f mid.mem kind la bs := by
    rcases freshOutside new pos held with rfl|before|after
    · exact .nil
    · exact (mapFrame post (.inl new) held).store_outside distinct (.inl (by unfold a; omega))
    · exact (mapFrame post (.inl new) held).store_outside distinct (.inr (by rw [toBytes8]; unfold a; omega))
  have bw := bWrite.store_outside (more := base.toBytes) distinct (.inr left)
  have br := bRead.store_outside (more := base.toBytes) distinct (.inr left)
  have aStored := aRead.store (bytes := base.toBytes) aWrite distinct (by simp [toBytes8])
  have bStored := br.store (bytes := len.toBytes) bw distinct (by simp [toBytes8])
  simp only [toBytes8, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    at aStored bStored
  have heap' := heap.afterMap post (.inl new)
  refine ⟨aWrite, bw, afterA, ⟨new.nonzero, ?_, new.aligned, new.inside, new.spare,
    ?_, ?_, ?_, ?_, aStored.store_outside distinct (.inl left), bStored⟩, lo, hi, aligned, ?_, ?_,
    storeHeap (storeHeap heap' _ _) _ _, distinct, new.silent, congrArg (·.seccomp) post.task⟩
  · intro zero; rw [zero] at pos; exact Nat.lt_irrefl 0 pos
  · omega
  · omega
  · omega
  · omega
  · intro access perm
    have data := freshZeros (la := ptr.toNat) (n := size.toNat) heap spare new (by omega) hi perm
    exact (data.store_outside distinct (.inr (by rw [toBytes8]; omega))).store_outside distinct
      (.inr (by rw [toBytes8]; omega))
  · intro kind la bs held
    refine ⟨outsideFresh new held, ?_⟩
    rcases freshOutside new pos held with rfl|before|after
    · exact .nil
    · exact (afterA held).store_outside distinct (.inl (by omega))
    · exact (afterA held).store_outside distinct (.inr (by rw [toBytes8]; omega))

end LambekX86Proof.RuntimeWP
