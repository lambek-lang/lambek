import LambekX86Proof.ValFlatAnchoredPredicate

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.X86 (Atom)
variable {x y d : X86Reg} {op : AluOp} {w : IntWidth}

theorem compareN (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (ne : x ≠ .r11) :
    Test p (immCmp x n) t
      (fun z => ∃ f, z = Insn.compareFlags (t.get (reg x)) (BitVec.ofNat 64 n) f) := by
  let m := ISel.signedWord .w64 n
  have eq : p.map (immCmp x n) = [.x (.cmpImm x m)] := rfl
  have lower : LambekBackend.X86.lower none (.cmpImm x m) =
      LambekBackend.X86.plain (if LambekBackend.X86.fits32 m then [.imm .cmp x m]
        else [.movabs .r11 (addDisp 0 m), .rr .cmp .u64 x .r11]) := rfl
  cases h : LambekBackend.X86.fits32 m with
  | true =>
    rw [h,ite_eq_left rfl] at lower
    refine pureTest (u := t) ?_ (.refl _)
    intro f
    rw [eq]
    apply Run.plain _ lower
    exact Run.one (n := (Atom.imm .cmp x m).bytes.length) (ins := cmpI .b64 (reg x) (BitVec.ofInt 64 m))
      (fun _ => rfl) fun k => .cmp _ _ (.imm _) (k _ ⟨f,by rw [← signed_bits]; rfl⟩)
  | false =>
    rw [h,ite_eq_right (by decide)] at lower
    let u := t.set (reg .r11) (BitVec.ofNat 64 n)
    refine pureTest (u := u) ?_ (fun g _ ne => by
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

theorem immTest {a : UInt64} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (n : Nat) (neg : Bool) (free : Free x) (read : t.get (reg x) = a.toBitVec) :
    Test p (conv op w x .r10 ++ immCmp (arg w x .r10) (immVal op w n)) t
      (fun f => (cond (falseCC op neg)).holds f =
        !(((evalAluOp op w a (UInt64.ofNat n)).toNat != 0) != neg)) := by
  apply purePre (conv_effect p op w x .r10 _) (conv_keep (.inl rfl))
  refine (compareN p _ _ _ (by unfold arg; split; exact free.2.1; decide)).imp ?_
  rintro z ⟨g,rfl⟩
  rw [Table.get_set_self,read,immVal_bits]
  exact falseCC_flags valid w neg _

theorem regTest {a b : UInt64} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (neg : Bool) (fx : Free x) (fy : Free y)
    (rx : t.get (reg x) = a.toBitVec) (ry : t.get (reg y) = b.toBitVec) :
    Test p (conv op w x .r10 ++ conv op w y .r11 ++
      [.x (.cmpReg (arg w x .r10) (arg w y .r11))]) t
      (fun f => (cond (falseCC op neg)).holds f = !(((evalAluOp op w a b).toNat != 0) != neg)) := by
  rw [List.append_assoc]
  apply purePre (conv_effect p op w x .r10 _) (conv_keep (.inl rfl))
  apply purePre (conv_effect p op w y .r11 _) (conv_keep (.inr rfl))
  refine pureTest (fun f => (Run.plain (p := .cmpReg (arg w x .r10) (arg w y .r11))
    (cmpReg (arg w x .r10) (arg w y .r11) _ f) rfl).weaken ?_) (.refl _)
  rintro z rfl
  rw [Table.get_set_self,conv_read _ _ _ _ _
    (show arg w x .r10 ≠ .r11 by unfold arg; split; exact fx.2.1; decide),
    conv_read _ _ _ _ _ fy.1,ry,Table.get_set_self,rx]
  exact falseCC_flags valid w neg _

theorem bitTest (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (bound : n < 64)
    (ok : (UInt8.ofNat n).toNat < 64) :
    Test p [.xv (.btImm x (UInt8.ofNat n) ok)] t
      (fun f => f.cf = (t.get (reg x)).toNat.testBit n) := by
  apply pureTest (u := t) _ (.refl _)
  intro f
  apply Run.one (n := (encodeVecX86 (.btImm x (UInt8.ofNat n) ok)).length)
    (ins := .bitOps (.bt .b64 (.reg (.low (reg x))) (.imm (Bits.ofNat 64 (UInt8.ofNat n).toNat))))
    (fun _ => rfl)
  intro s m ip K k
  refine .bt _ _ (.imm _) fun g h => k _ ?_
  change g.cf = (t.get (reg x)).bit (((n%256)%2^64%64%2^64)%64) at h
  rw [show ((n%256)%2^64%64%2^64)%64 = n by omega] at h
  exact h

theorem maskTest (p : Plan) (t : FileRegs) (x : X86Reg) (n : Nat) (bound : n < 2^32) :
    Test p [.xv (.testImm32 x (UInt32.ofNat n))] t
      (fun f => f.zf = ((t.get (reg x)).toNat &&& n == 0)) := by
  apply pureTest (u := t) _ (.refl _)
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

end LambekX86Proof.Flat.Stitch.Branch
