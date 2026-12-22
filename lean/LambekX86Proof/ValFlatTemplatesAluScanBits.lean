import LambekX86Proof.ValFlatTemplatesAluDiv

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

theorem leadSpec : ∃ f : Nat → Nat → Nat, (∀ (w : IntWidth) (x : UInt64),
    evalUnOp .w64 (.clz w) x = w.trunc64 (UInt64.ofNat (f (w.trunc64 x).toNat w.bitWidth))) ∧
    (∀ x, f x 0 = 0) ∧ ∀ x n, f x (n+1) = if x < 2^n then f x n + 1 else 0 := by
  refine ⟨_,fun w x => rfl,fun x => rfl,fun x n => rfl⟩

theorem trailSpec : ∃ f : Nat → Nat → Nat, (∀ (w : IntWidth) (x : UInt64),
    evalUnOp .w64 (.ctz w) x = w.trunc64 (UInt64.ofNat (f w.bitWidth (w.trunc64 x).toNat))) ∧
    (∀ x, f 0 x = 0) ∧ ∀ n x, f (n+1) x = if x % 2 == 0 then f n (x/2) + 1 else 0 := by
  refine ⟨_,fun w x => rfl,fun x => rfl,fun n x => rfl⟩

def firstBit (n x : Nat) := (List.range n).find? x.testBit

theorem firstBit_succ (n x : Nat) :
    firstBit (n+1) x = if x % 2 == 0 then (firstBit n (x/2)).map Nat.succ else some 0 := by
  rw [firstBit,List.range_succ_eq_map,List.find?_cons,Nat.testBit_zero,List.find?_map]
  have h : x.testBit ∘ Nat.succ = (x/2).testBit := funext (Nat.testBit_succ x)
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x with a|a <;> rw [a] <;> rfl

theorem trailFirst (f : Nat → Nat → Nat)
    (step : ∀ n x, f (n+1) x = if x % 2 == 0 then f n (x/2) + 1 else 0)
    (n m x : Nat) (le : n ≤ m) (nz : x ≠ 0) (lt : x < 2^n) :
    firstBit m x = some (f n x) ∧ f n x < n := by
  induction n generalizing m x with
  | zero => simp at lt; contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [step,firstBit_succ]
      split
      · rename_i h
        rw [beq_iff_eq] at h
        rw [Nat.pow_succ] at lt
        obtain ⟨a,b⟩ := ih m (x/2) (by omega) (by omega) (by omega)
        simp [a,b]
      · simp

theorem countFits (w : IntWidth) (n : Nat) (lt : n ≤ w.bitWidth) :
    (w.trunc64 (UInt64.ofNat n)).toBitVec = BitVec.ofNat 64 n := by
  rw [← clip_word]
  apply BitVec.eq_of_toNat_eq
  rw [clip_low,UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_le_of_lt lt (by cases w <;> decide))

def scanCount (lead : Bool) (w : IntWidth) (x : Nat) :=
  if x = 0 then w.bitWidth else if lead then w.bitWidth - 1 - x.log2
  else (firstBit w.bitWidth x).getD w.bitWidth

theorem scanEval (lead : Bool) (w : IntWidth) (x : U64) :
    (evalUnOp .w64 (if lead then .clz w else .ctz w) ⟨x⟩).toBitVec =
      BitVec.ofNat 64 (scanCount lead w (BitVec.toNat (clip w x))) := by
  have eq : BitVec.toNat (clip w x) = (w.trunc64 ⟨x⟩).toNat :=
    congrArg BitVec.toNat (clip_word w ⟨x⟩)
  have bound : BitVec.toNat (clip w x) < 2^w.bitWidth := by
    rw [clip_low]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  cases lead
  · obtain ⟨f,spec,base,step⟩ := trailSpec
    simp only [Bool.false_eq_true,↓reduceIte,spec,← eq,scanCount]
    clear eq
    generalize BitVec.toNat (clip w x) = v at *
    split
    · subst v
      have zero (n : Nat) : f n 0 = n := by
        induction n with
        | zero => exact base _
        | succ n ih => rw [step]; simp [ih]
      rw [zero,countFits w _ (Nat.le_refl _)]
    · rename_i nz
      obtain ⟨a,b⟩ := trailFirst f step _ _ _ (Nat.le_refl _) nz bound
      rw [a,countFits w _ (Nat.le_of_lt b)]; rfl
  · obtain ⟨f,spec,base,step⟩ := leadSpec
    simp only [↓reduceIte,spec,← eq,scanCount]
    clear eq
    generalize BitVec.toNat (clip w x) = v at *
    have rule (n : Nat) (lt : v < 2^n) :
        f v n = if v = 0 then n else n-1-v.log2 := by
      induction n with
      | zero => rw [base]; split <;> simp
      | succ n ih =>
        rw [step]
        split
        · rename_i h
          rw [ih h]
          split
          · rfl
          · rename_i nz; have := (Nat.log2_lt nz).mpr h; omega
        · rename_i h
          have nz : v ≠ 0 := by have := Nat.two_pow_pos n; omega
          rw [ite_eq_right nz,(Nat.log2_eq_iff nz).mpr ⟨by omega,lt⟩]; omega
    rw [rule _ bound,countFits w _ (by split <;> omega)]

def scanWidth (w : IntWidth) := if w = .u64 then IntWidth.u64 else .u32
def scanHalf (lead : Bool) : Insn.Half := if lead then .high else .low

theorem scanIndex (lead : Bool) (w : IntWidth) {m : Nat} (le : w.bitWidth ≤ m)
    (v : BitVec m) (nz : v.toNat ≠ 0) (lt : v.toNat < 2^w.bitWidth) :
    let i := (scanHalf lead).firstSet v
    i < w.bitWidth ∧ scanCount lead w v.toNat = if lead then w.bitWidth - 1 - i else i := by
  cases lead
  · obtain ⟨f,_,_,step⟩ := trailSpec
    obtain ⟨a,b⟩ := trailFirst f step _ _ _ le nz lt
    have e := (trailFirst f step _ _ _ (Nat.le_refl _) nz lt).1
    have low : Insn.Half.low.firstSet v = (firstBit m v.toNat).getD m := by
      rw [Insn.Half.firstSet,Insn.trailingZeros,Bits.onePositions,List.headD_eq_head?_getD,
        List.head?_filter]
      rfl
    simp [scanHalf,low,scanCount,nz,a,b,e]
  · exact ⟨(Nat.log2_lt nz).mpr lt,by simp [scanCount,nz,scanHalf,Insn.Half.firstSet,Bits.toNat]⟩

theorem scanResult (lead : Bool) (w : IntWidth) (v : U64)
    (nz : BitVec.toNat v ≠ 0) (lt : BitVec.toNat v < 2^w.bitWidth) :
    let i := (scanHalf lead).firstSet (v.setWidth (wide (scanWidth w)).bits)
    i < w.bitWidth ∧ scanCount lead w (BitVec.toNat v) = if lead then w.bitWidth - 1 - i else i := by
  have le : w.bitWidth ≤ (wide (scanWidth w)).bits := by cases w <;> decide
  have eq : (v.setWidth (wide (scanWidth w)).bits).toNat = BitVec.toNat v := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) le))]
  have h := scanIndex lead w le (v.setWidth (wide (scanWidth w)).bits) (eq ▸ nz) (by rwa [eq])
  rwa [eq] at h

end LambekX86Proof.Flat.Alu
