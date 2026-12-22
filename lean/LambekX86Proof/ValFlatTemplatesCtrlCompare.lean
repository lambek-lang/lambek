import LambekX86Proof.ValFlatTemplatesCtrlRoute

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.X86 (Atom)
variable {p : Plan} {x y d : X86Reg} {op : AluOp} {w : IntWidth}

def Free (x : X86Reg) := x ≠ .r10 ∧ x ≠ .r11 ∧ x ≠ .rsp
def immCmp (r : X86Reg) (n : Nat) : NativeLower.Code :=
  [.x (.cmpImm r (ISel.signedWord .w64 n))]

theorem signed_bits (n : Nat) : BitVec.ofInt 64 (ISel.signedWord .w64 n) = BitVec.ofNat 64 n := by
  unfold ISel.signedWord
  split
  · rfl
  · rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,
      show BitVec.ofInt 64 (Int.ofNat WordWidth.w64.maxAddr) = 0#64 by decide,
      BitVec.neg_zero,BitVec.add_zero]
    rfl

theorem disp_bits (n : Int) : (addDisp 0 n).toBitVec = BitVec.ofInt 64 n := by
  cases n with
  | ofNat n => simp [addDisp]; rfl
  | negSucc n =>
    rw [Int.negSucc_eq,BitVec.ofInt_neg]
    apply BitVec.eq_of_toNat_eq
    change (2^64 - (n+1)%2^64)%2^64 = (-(BitVec.ofNat 64 (n+1))).toNat
    rw [BitVec.toNat_neg,BitVec.toNat_ofNat]

theorem cmpReg (x y : X86Reg) (t : FileRegs) (f : Flags) :
    Run (atoms [.rr .cmp .u64 x y]) t t f
      (· = Insn.compareFlags (t.get (reg x)) (t.get (reg y)) f) :=
  Run.one (n := (Atom.rr .cmp .u64 x y).bytes.length)
    (ins := .arithmetic (.cmp .b64 (.reg (.low (reg x)) (.reg (.low (reg y))))))
    (fun _ => rfl) fun k => .cmp _ _ (.reg (.low (reg y))) (k _ rfl)

theorem cmpN (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (ne : x ≠ .r11) :
    Produces p (immCmp x n) t
      (fun z => ∃ f, z = Insn.compareFlags (t.get (reg x)) (BitVec.ofNat 64 n) f) := by
  let m := ISel.signedWord .w64 n
  have eq : p.map (immCmp x n) = [.x (.cmpImm x m)] := rfl
  have lower : LambekBackend.X86.lower none (.cmpImm x m) =
      LambekBackend.X86.plain (if LambekBackend.X86.fits32 m then [.imm .cmp x m]
        else [.movabs .r11 (addDisp 0 m), .rr .cmp .u64 x .r11]) := rfl
  cases h : LambekBackend.X86.fits32 m with
  | true =>
    rw [h,ite_eq_left rfl] at lower
    refine produces_run (u := t) ?_ (.refl _)
    intro f
    rw [eq]
    apply Run.plain _ lower
    exact Run.one (n := (Atom.imm .cmp x m).bytes.length) (ins := cmpI .b64 (reg x) (BitVec.ofInt 64 m))
      (fun _ => rfl) fun k => .cmp _ _ (.imm _) (k _ ⟨f,by rw [← signed_bits]; rfl⟩)
  | false =>
    rw [h,ite_eq_right (by decide)] at lower
    let u := t.set (reg .r11) (BitVec.ofNat 64 n)
    refine produces_run (u := u) ?_ (fun g _ ne => by
      change (t.set .r11 _).get g = _; rw [Table.get_set',ite_eq_right ne])
    intro f
    rw [eq]
    apply Run.plain _ lower
    have load : Effect (atoms [.movabs .r11 (addDisp 0 m)]) t u :=
      Effect.atom (a := .movabs .r11 (addDisp 0 m)) rfl fun _ =>
        Effect.sets (fun _ => rfl) .movImm ((disp_bits m).trans (signed_bits n))
    refine (load f).seq fun g _ => (cmpReg x .r11 u g).weaken ?_
    rintro z rfl
    unfold u
    rw [read_other ne,Table.get_set_self]
    exact ⟨g,rfl⟩

def conv (op : AluOp) (w : IntWidth) (x d : X86Reg) : NativeLower.Code :=
  if w == .u64 then [] else [.x (.unop (if op == .slt || op == .sle then .sext w
    else .trunc w) d x)]
def arg (w : IntWidth) (x d : X86Reg) := if w == .u64 then x else d

theorem operand (op w x d) :
    NativeLower.compareOperand op w (.x86Gpr x) (.x86Gpr d) =
      .ok (conv op w x d,.x86Gpr (arg w x d)) := by cases w <;> rfl

theorem widen64 (op : AluOp) (v : U64) : widen op .u64 v = v := by
  unfold widen
  split
  · change (v.setWidth 64).signExtend 64 = _
    simp
  exact clip64 _

theorem conv_effect (p : Plan) (op : AluOp) (w : IntWidth) (x d : X86Reg) (t : FileRegs) :
    Effect (native (p.map (conv op w x d))) t
      (t.set (reg (arg w x d)) (widen op w (t.get (reg x)))) := by
  by_cases full : w = .u64
  · subst w; rw [widen64]; change Effect (some []) t (t.set (reg x) _)
    rw [set_same]; exact Effect.nil
  simp only [conv,arg,widen,beq_iff_eq,full,↓reduceIte]
  split
  · cases w with
    | u64 => contradiction
    | u8 | u16 | u32 =>
      apply Effect.plain (a := [.rr .sx _ d x]) _ rfl
      apply Effect.atom rfl
      intro n f
      exact Run.one (fun _ => rfl) fun k => .extend _ _ _ (k _ trivial)
  · exact Effect.trunc t w d x

theorem conv_keep (h : d = .r10 ∨ d = .r11) :
    Keeps t (t.set (reg (arg w x d)) (widen op w (t.get (reg x)))) := by
  unfold arg
  split
  · rename_i eq; cases eq_of_beq eq
    rw [widen64,set_same]; exact .refl _
  intro g a b
  rw [Table.get_set',ite_eq_right]
  rcases h with rfl|rfl <;> assumption

theorem conv_read (op w x d) (t : FileRegs) {y : X86Reg} (ne : y ≠ d) :
    (t.set (reg (arg w x d)) (widen op w (t.get (reg x)))).get (reg y) = t.get (reg y) := by
  unfold arg
  split
  · rename_i eq; cases eq_of_beq eq
    rw [widen64,set_same]
  exact read_other ne _ _

def immVal (op : AluOp) (w : IntWidth) (n : Nat) :=
  let m := 2^w.bitWidth
  let v := n%m
  if (op == .slt || op == .sle) && v >= m/2 then v + 2^64 - m else v

theorem immVal_bits (op w n) :
    BitVec.ofNat 64 (immVal op w n) = widen op w (UInt64.ofNat n).toBitVec := by
  have le : w.bitWidth ≤ 64 := by cases w <;> decide
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have small := Nat.mod_lt n (Nat.two_pow_pos w.bitWidth)
  have size : 2^w.bitWidth = 2^(w.bitWidth-1)*2 := by cases w <;> decide
  apply BitVec.eq_of_toNat_eq
  simp only [widen,immVal,clip,UInt64.toBitVec_ofNat',BitVec.toNat_ofNat]
  by_cases h : (op == .slt || op == .sle) = true
  · rw [ite_eq_left h]
    rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth_of_le le,BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le),h,Bool.true_and,decide_eq_true_eq]
    split <;> rw [Nat.mod_eq_of_lt (by omega)] <;> split <;> omega
  · rw [ite_eq_right h]
    simp only [Bool.and_eq_true,h,Bool.false_eq_true,false_and,↓reduceIte,BitVec.toNat_setWidth_of_le le,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]
    exact Nat.mod_eq_of_lt (by omega)

theorem produces_pre {xs ys} {P : Flags → Prop}
    (first : Effect (native (p.map xs)) t u) (keep : Keeps t u)
    (tail : Produces p ys u P) : Produces p (xs ++ ys) t P := by
  intro c i j v Q f s room k
  rw [show p.map (xs ++ ys) = p.map xs ++ p.map ys from List.map_append] at s
  obtain ⟨_,pre,post⟩ := cut s
  have sp := keep .rsp (by decide) (by decide)
  refine first f pre (room _ (.refl _)).code fun f' _ => tail post (by rw [sp]; exact room)
    fun z g y h same mem => k z g y h (keep.trans same) ?_
  rwa [sp] at mem

def falseCC (op : AluOp) (neg : Bool) :=
  if neg then NativeLower.cc op else NativeLower.inverse (NativeLower.cc op)

theorem falseCC_flags {a b : UInt64} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (neg : Bool) (f : Flags) :
    (cond (falseCC op neg)).holds
      (Insn.compareFlags (widen op w a.toBitVec) (widen op w b.toBitVec) f) =
    !(((evalAluOp op w a b).toNat != 0) != neg) := by
  cases neg <;> simp [falseCC,cond_inverse,compare_flags valid]

theorem cmpImm_test {a : UInt64} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (n : Nat) (neg : Bool) (free : Free x) (read : t.get (reg x) = a.toBitVec) :
    Produces p (conv op w x .r10 ++ immCmp (arg w x .r10) (immVal op w n)) t
      (fun f => (cond (falseCC op neg)).holds f =
        !(((evalAluOp op w a (UInt64.ofNat n)).toNat != 0) != neg)) := by
  apply produces_pre (conv_effect p op w x .r10 _) (conv_keep (.inl rfl))
  refine (cmpN p _ _ _ (by unfold arg; split; exact free.2.1; decide)).imp ?_
  rintro z ⟨g,rfl⟩
  rw [Table.get_set_self,read,immVal_bits]
  exact falseCC_flags valid w neg _

theorem cmpReg_test {a b : UInt64} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (neg : Bool) (fx : Free x) (fy : Free y)
    (rx : t.get (reg x) = a.toBitVec) (ry : t.get (reg y) = b.toBitVec) :
    Produces p (conv op w x .r10 ++ conv op w y .r11 ++
      [.x (.cmpReg (arg w x .r10) (arg w y .r11))]) t
      (fun f => (cond (falseCC op neg)).holds f = !(((evalAluOp op w a b).toNat != 0) != neg)) := by
  rw [List.append_assoc]
  apply produces_pre (conv_effect p op w x .r10 _) (conv_keep (.inl rfl))
  apply produces_pre (conv_effect p op w y .r11 _) (conv_keep (.inr rfl))
  refine produces_run (fun f => (Run.plain (p := .cmpReg (arg w x .r10) (arg w y .r11))
    (cmpReg (arg w x .r10) (arg w y .r11) _ f) rfl).weaken ?_) (.refl _)
  rintro z rfl
  rw [Table.get_set_self,conv_read _ _ _ _ _
    (show arg w x .r10 ≠ .r11 by unfold arg; split; exact fx.2.1; decide),
    conv_read _ _ _ _ _ fy.1,ry,Table.get_set_self,rx]
  exact falseCC_flags valid w neg _

theorem testBit (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (bound : n < 64)
    (ok : (UInt8.ofNat n).toNat < 64) :
    Produces p [.xv (.btImm x (UInt8.ofNat n) ok)] t
      (fun f => f.cf = (t.get (reg x)).toNat.testBit n) := by
  apply produces_run (u := t) _ (.refl _)
  intro f
  apply Run.one (n := (encodeVecX86 (.btImm x (UInt8.ofNat n) ok)).length)
    (ins := .bitOps (.bt .b64 (.reg (.low (reg x))) (.imm (Bits.ofNat 64 (UInt8.ofNat n).toNat))))
    (fun _ => rfl)
  intro s m ip K k
  refine .bt _ _ (.imm _) fun g h => k _ ?_
  change g.cf = (t.get (reg x)).bit (((n%256)%2^64%64%2^64)%64) at h
  rw [show ((n%256)%2^64%64%2^64)%64 = n by omega] at h
  exact h

theorem mask_test (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (bound : n < 2^32) :
    Produces p [.xv (.testImm32 x (UInt32.ofNat n))] t
      (fun f => f.zf = ((t.get (reg x)).toNat &&& n == 0)) := by
  apply produces_run (u := t) _ (.refl _)
  intro f
  apply Run.one (n := (encodeVecX86 (.testImm32 x (UInt32.ofNat n))).length)
    (ins := testI (reg x) (UInt32.ofNat n).toBitVec) (fun _ => rfl)
  intro s m ip K k
  refine .test _ _ (.imm _) fun g h _ _ _ => k _ ?_
  change g.zf = (((t.get (reg x)).setWidth 32 &&& BitVec.ofNat 32 n) == 0#32) at h
  rw [h]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    ← Nat.and_mod_two_pow,Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ bound),beq_iff_eq]
  rfl

end Ctrl
end LambekX86Proof.Flat
