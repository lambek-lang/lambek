import LambekX86Proof.ValFlatTemplatesAluBinary

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

theorem signed_order {n} (x : BitVec n) :
    ((x.toNat ^^^ 2^(n-1) : Nat) : Int) = x.toInt + ((2^(n-1) : Nat) : Int) := by
  cases n with
  | zero => simp [BitVec.of_length_zero]
  | succ n =>
    rw [Nat.succ_sub_one,BitVec.toInt_eq_toNat_cond,Nat.pow_succ]
    have bound := x.isLt
    rw [Nat.pow_succ] at bound
    have split := Nat.mod_add_div (x.toNat ^^^ 2^n) (2^n)
    rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_self,Nat.xor_zero,
      Nat.div_self (Nat.two_pow_pos _)] at split
    have rem := Nat.mod_add_div x.toNat (2^n)
    by_cases h : x.toNat < 2^n
    · rw [Nat.div_eq_of_lt h,show (0 ^^^ 1) = 1 by rfl,Nat.mul_one,Nat.mod_eq_of_lt h] at split
      split <;> omega
    · have eq : x.toNat / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [eq,Nat.xor_self,Nat.mul_zero] at split
      rw [eq,Nat.mul_one] at rem
      split <;> omega

def cmpOp : CondCode → AluOp
  | .lt => .lt | .le => .le | .slt => .slt | .sle => .sle | _ => .eq

theorem cmp_eval (cc : CondCode) (ok : cc ∈ [CondCode.eq,.lt,.le,.slt,.sle])
    (w : IntWidth) (x y : U64) (f : Flags) :
    Bits.ofBool 64 ((cond cc).holds (Insn.compareFlags
      (x.setWidth (width w).bits) (y.setWidth (width w).bits) f)) = bin (cmpOp cc) w x y := by
  rw [width_bits]
  let a := x.setWidth w.bitWidth
  let b := y.setWidth w.bitWidth
  have yes : 1 < 2^w.bitWidth := by cases w <;> decide
  have ax : BitVec.toNat x % 2^w.bitWidth = a.toNat := (BitVec.toNat_setWidth ..).symm
  have by' : BitVec.toNat y % 2^w.bitWidth = b.toNat := (BitVec.toNat_setWidth ..).symm
  have lt : (a.toNat ^^^ 2^(w.bitWidth-1)) < (b.toNat ^^^ 2^(w.bitWidth-1)) ↔ a.toInt < b.toInt := by
    have := signed_order a; have := signed_order b; omega
  have le : (a.toNat ^^^ 2^(w.bitWidth-1)) ≤ (b.toNat ^^^ 2^(w.bitWidth-1)) ↔ a.toInt ≤ b.toInt := by
    have := signed_order a; have := signed_order b; omega
  have less := WpEnv.cmp_slt a b f
  simp only [Insn.Cond.holds,BitVec.slt_eq_decide] at less
  have rem (p : Prop) [Decidable p] :
      (if p then 1 else 0) % 2^w.bitWidth = if p then 1 else 0 := by
    split <;> simp [Nat.mod_eq_of_lt yes]
  change Bits.ofBool 64 ((cond cc).holds (Insn.compareFlags a b f)) = _
  simp at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [bin,cmpOp,evalAluOp,modulus,UInt64.toNat_ofBitVec,ax,by',lt,le,
      UInt64.toBitVec_ofNat',cond,Insn.Cond.holds,less,WpEnv.cmp_zf,WpEnv.cmp_cf,
      Bits.ofBool,Bits.ofNat,beq_iff_eq,BitVec.ult_iff_toNat_lt,Bool.or_eq_true,
      BitVec.toNat_inj,decide_eq_true_eq,rem]
  all_goals
    simp only [← BitVec.toNat_inj (x := a) (y := b),
      show (a.toNat < b.toNat ∨ a.toNat = b.toNat) ↔ a.toNat ≤ b.toNat by omega,
      show (a.toNat = b.toNat ∨ a.toInt < b.toInt) ↔ a.toInt ≤ b.toInt by
        rw [BitVec.toNat_inj,← BitVec.toInt_inj]; omega]

theorem Run.setcc (cc : CondCode) (d : X86Reg) (t : FileRegs) (f : Flags) :
    Run (atoms (LambekBackend.X86.set cc d)) t
      (t.set (reg d) (Bits.ofBool 64 ((cond cc).holds f))) f (fun _ => True) := by
  let val := Bits.ofBool 8 ((cond cc).holds f)
  let u := t.set (reg d) (Bits.splice (t.get (reg d)) 0 val)
  have first : Run (atoms [.setcc cc d]) t u f (· = f) :=
    Run.one (n := (Atom.setcc cc d).bytes.length)
      (ins := .bitOps (.setcc (cond cc) (.reg (.low (reg d))))) (fun _ => rfl)
      fun k => .setcc _ (k _ rfl)
  have more := Effect.extend .u8 u d d
  change Effect _ _ (u.set _ (BitVec.setWidth 64 (BitVec.setWidth 8 (u.get _)))) at more
  unfold u at more
  rw [Table.get_set_self,clip_splice (by decide),set_twice] at more
  have eq : val.setWidth 64 = Bits.ofBool 64 ((cond cc).holds f) := by
    unfold val; cases (cond cc).holds f <;> rfl
  rw [eq] at more
  exact first.seq fun z _ => more z

theorem Effect.compare (cc : CondCode) (ok : cc ∈ [CondCode.eq,.lt,.le,.slt,.sle])
    (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (LambekBackend.X86.compare cc w d x)) t
      (t.set (reg d) (bin (cmpOp cc) w (t.get (reg d)) (t.get (reg x)))) := by
  intro f
  have first : Run (atoms [.rr .cmp w d x]) t t f
      (· = Insn.compareFlags ((t.get (reg d)).setWidth (width w).bits)
        ((t.get (reg x)).setWidth (width w).bits) f) :=
    Run.one (n := (Atom.rr .cmp w d x).bytes.length)
      (ins := .arithmetic (.cmp (width w) (.reg (.low (reg d)) (.reg (.low (reg x))))))
      (fun _ => rfl) fun k => .cmp _ _ (.reg (.low (reg x))) (k _ rfl)
  rw [← cmp_eval cc ok w _ _ f]
  change Run (atoms ([_] ++ LambekBackend.X86.set cc d)) _ _ _ _
  rw [atoms_append]
  exact first.seq (by intro z hz; subst z; exact Run.setcc ..)

end LambekX86Proof.Flat.Alu
