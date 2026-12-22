import LambekX86Proof.ValFlatTemplatesAluImm

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {d x : X86Reg} {n : Nat} {w : IntWidth} {op : AluOp}
  {xs : NativeLower.Code}

theorem bin_zero (ok : [.add,.sub,.or,.xor,.shl,.shr,.sar,.rol,.ror].contains op = true)
    (w : IntWidth) (v : U64) : bin op w v 0#64 = clip w v := by
  simp at ok
  have logic (k : Insn.AluOp) (id : k.apply v 0#64 = v) :
      bin (logicOp k) w v 0#64 = clip w v := by rw [bin_logic,id]
  have sh (k) : bin (shiftOp k) w v 0#64 = clip w v := by
    rw [bin_shift,Bits.toNat,BitVec.toNat_zero,Nat.zero_mod,shift_zero]
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact logic .add (BitVec.add_zero _)
  · exact logic .sub (BitVec.sub_zero _)
  · exact logic .or (by simp [Insn.AluOp.apply])
  · exact logic .xor (by simp [Insn.AluOp.apply])
  · exact sh .shl
  · exact sh .shr
  · exact sh .sar
  · exact sh .rol
  · exact sh .ror

theorem Effect.leaImm (t : FileRegs) (d x : X86Reg) (n : Nat) (k : AluOp)
    (ok : k = .add ∨ k = .sub) :
    Effect (native [.x (.leaDisp d x (if k == .add then ISel.signedWord .w64 n
      else -ISel.signedWord .w64 n))]) t
      (t.set (reg d) (bin k .u64 (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  rcases ok with rfl|rfl
  · have a := Effect.lea t d x (ISel.signedWord .w64 n)
    rw [imm_bits,signed64] at a
    rw [bin,evalAdd]; exact a
  · have a := Effect.lea t d x (-ISel.signedWord .w64 n)
    rw [imm_bits,BitVec.ofInt_neg,signed64,← BitVec.sub_eq_add_neg] at a
    rw [bin,evalSub]; exact a

theorem Effect.doShift (t : FileRegs) (d x : X86Reg) (k : ShiftImmOp)
    (h : w = .u32 ∨ w = .u64) (bound : n < 2^w.bitWidth) :
    Effect (native (if n % w.bitWidth == 0 then Alu.move d x ++ Alu.post w d else
      Alu.move d x ++ [.xv (NativeLower.xshiftImm k w d n h)])) t
      (t.set (reg d) (bin (shiftOp k) w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  rw [bin_shift,Bits.toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)))]
  split
  · rename_i eq; rw [Nat.eq_of_beq_eq_true eq,shift_zero]
    exact (Effect.move t d x).withPost w
  exact Effect.shiftPre t d x k h n

private theorem fromGuard {p : Prop} [Decidable p] {x : NativeLower.Code}
    (eq : (do guard p; pure x : Option NativeLower.Code) = some xs) :
    p ∧ x = xs := by
  by_cases h : p <;> simp [guard,h] at eq ⊢
  · exact eq
  · contradiction

theorem Effect.xaluImm (t : FileRegs) (bound : n < 2^w.bitWidth)
    (ok : NativeLower.xaluImm op w d x n = some xs) :
    Effect (native xs) t (t.set (reg d) (bin op w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  unfold NativeLower.xaluImm at ok
  rw [show (if d == x then [] else NativeLower.intel [.movReg d x]) = Alu.move d x by rfl,
    show (if w == .u64 then [] else NativeLower.intel [.unop (.trunc w) d d]) = Alu.post w d
      by rfl] at ok
  split at ok
  · rename_i zero
    obtain ⟨eq,ops⟩ := Bool.and_eq_true_iff.mp zero
    cases Nat.eq_of_beq_eq_true eq
    cases Option.some.inj ok
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,bin_zero ops]
    exact (Effect.move t d x).withPost w
  split at ok
  · rename_i mul; cases eq_of_beq mul
    split at ok
    · rename_i one; cases Nat.eq_of_beq_eq_true one; cases Option.some.inj ok
      rw [bin_mul,show BitVec.ofNat 64 1 = 1#64 by rfl,BitVec.mul_one]
      exact (Effect.move t d x).withPost w
    split at ok
    · rename_i pow
      have a := Effect.powerMul t d x pow bound
      cases w <;> simp only [beq_self_eq_true,↓reduceIte,Bool.true_or,Bool.or_true,
        List.append_nil] at ok a <;> cases Option.some.inj ok <;> exact a
    split at ok
    · rename_i scale
      obtain ⟨⟨eq,sc⟩,_⟩ := (show (_ ∧ _) ∧ _ by simpa only [Bool.and_eq_true] using scale)
      cases eq_of_beq eq; cases Option.some.inj ok
      exact Effect.scaleMul t d x sc
    obtain ⟨fits,rfl⟩ := fromGuard ok
    exact Effect.imulImm t w d x fits
  split at ok
  · rename_i mask
    obtain ⟨eq,lt⟩ := Bool.and_eq_true_iff.mp mask
    cases eq_of_beq eq; cases Option.some.inj ok
    exact Effect.andImm t d x (of_decide_eq_true lt) bound
  cases op <;> simp only [bind,pure,Option.bind_none,Option.bind_some] at ok <;> try contradiction
  case shl | shr | sar | rol | ror =>
    split at ok
    · rename_i h
      first
      | have r := Effect.doShift t d x .shl h bound
        split at ok <;> rename_i eq <;> cases Option.some.inj ok <;>
          simp only [eq,↓reduceIte] at r <;> exact r
      | have r := Effect.doShift t d x .shr h bound
        split at ok <;> rename_i eq <;> cases Option.some.inj ok <;>
          simp only [eq,↓reduceIte] at r <;> exact r
      | have r := Effect.doShift t d x .sar h bound
        split at ok <;> rename_i eq <;> cases Option.some.inj ok <;>
          simp only [eq,↓reduceIte] at r <;> exact r
      | have r := Effect.doShift t d x .rol h bound
        split at ok <;> rename_i eq <;> cases Option.some.inj ok <;>
          simp only [eq,↓reduceIte] at r <;> exact r
      | have r := Effect.doShift t d x .ror h bound
        split at ok <;> rename_i eq <;> cases Option.some.inj ok <;>
          simp only [eq,↓reduceIte] at r <;> exact r
    · contradiction
  all_goals
    simp only [beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,reduceCtorEq,
      or_true,true_or,or_self,and_true,and_false,↓reduceIte] at ok
    repeat split at ok
  all_goals
    try
      rename_i cond _
      obtain ⟨rfl,_⟩ := cond
      cases Option.some.inj ok
      first
      | exact Effect.leaImm t d x n .add (.inl rfl)
      | exact Effect.leaImm t d x n .sub (.inr rfl)
  all_goals
    obtain ⟨fits,rfl⟩ := fromGuard ok
    first | exact Effect.logicImm t .add _ d x fits
          | exact Effect.logicImm t .sub _ d x fits
          | exact Effect.logicImm t .and _ d x fits
          | exact Effect.logicImm t .or _ d x fits
          | exact Effect.logicImm t .xor _ d x fits

end LambekX86Proof.Flat.Alu
