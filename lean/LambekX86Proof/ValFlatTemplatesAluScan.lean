import LambekX86Proof.ValFlatTemplatesAluScanBits

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (emit countZeros extend)

theorem Effect.addNat (d : X86Reg) (n : Nat) (t : FileRegs) :
    Effect (atoms [.imm .add d (Int.ofNat n)]) t
      (t.set (reg d) (t.get (reg d) + BitVec.ofNat 64 n)) := by
  apply Effect.atom rfl
  intro _
  refine Effect.sets (fun _ => rfl) (.aluScalar .add .b64 _ (.imm _)) ?_
  change _ + BitVec.ofInt 64 (Int.ofNat n) = _
  rw [Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
  rfl

theorem Run.testSize (w : IntWidth) (t : FileRegs) (d : X86Reg) (f : Flags)
    (lt : BitVec.toNat (t.get (reg d)) < 2^w.bitWidth) :
    Run (atoms [.rr .test (scanWidth w) d d]) t t f
      (fun z => z.zf = decide (BitVec.toNat (t.get (reg d)) = 0)) := by
  apply Run.one (ins := testR (width (scanWidth w)) (reg d) (reg d))
    (n := (Atom.rr .test (scanWidth w) d d).bytes.length) (fun _ => rfl)
  intro s m ip K k
  apply WpEnv.Computes.test _ (reg d) (.reg (.low (reg d)))
  intro _ z hz _ _ _
  apply k z
  let size := (width (scanWidth w)).bits
  let a := (t.get (reg d)).setWidth size
  change z.zf = (a &&& a == 0#size) at hz
  rw [hz,BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_zero,decide_eq_true_eq]
  have le : w.bitWidth ≤ size := by cases w <;> decide
  unfold a
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 2) le))]

def scanAtom (l : Bool) (w : IntWidth) (d : X86Reg) : Atom :=
  if l then .rr .bsr (scanWidth w) d d else .rr .bsf (scanWidth w) d d

def scanTail (l : Bool) (w : IntWidth) (d : X86Reg) : LambekBackend.X86.Code :=
  if l then [.group .neg d,.imm .add d (Int.ofNat (w.bitWidth - 1))] else []

theorem Effect.scan (l : Bool) (w : IntWidth) (t : FileRegs) (d : X86Reg)
    (nz : BitVec.toNat (t.get (reg d)) ≠ 0) (lt : BitVec.toNat (t.get (reg d)) < 2^w.bitWidth) :
    Effect (atoms ([scanAtom l w d] ++ scanTail l w d)) t
      (t.set (reg d) (BitVec.ofNat 64 (scanCount l w (BitVec.toNat (t.get (reg d)))))) := by
  let sz := wide (scanWidth w)
  let v := t.get (reg d)
  let i := (scanHalf l).firstSet (v.setWidth sz.bits)
  obtain ⟨il,eq⟩ := scanResult l w v nz lt
  have le : w.bitWidth ≤ sz.bits := by cases w <;> decide
  have nz' : (v.setWidth sz.bits).toNat ≠ 0 := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 2) le))]
    exact nz
  have write : WpEnv.writeback sz.size v (Bits.ofNat sz.bits i) = BitVec.ofNat 64 i := by
    have small : i < 2^sz.bits := Nat.lt_trans il (by cases w <;> decide)
    have big : (sz.size.bits <ᵇ 32) = false := by cases w <;> decide
    simp only [WpEnv.writeback,big,Bool.false_eq_true,↓reduceIte,Bits.zext,Bits.ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,BitVec.toNat_ofNat]
  have body : Effect (atoms [scanAtom l w d]) t (t.set (reg d) (BitVec.ofNat 64 i)) := by
    rw [← write]
    apply Effect.atom (ins := .bitOps (.scan (scanHalf l) sz (reg d) (.reg (.low (reg d)))))
      (by cases l <;> rfl)
    intro _ _
    exact Run.one (fun _ => rfl) fun k => .scan _ _ _ _ nz' fun _ _ => k _ trivial
  rw [eq]
  cases l
  · exact body
  have a := (body.atomsAppend (Effect.neg d _)).atomsAppend
    (Effect.addNat d (w.bitWidth-1) _)
  have sum : -(BitVec.ofNat 64 i) + BitVec.ofNat 64 (w.bitWidth-1) =
      BitVec.ofNat 64 (w.bitWidth-1-i) := by
    have hi : i < w.bitWidth := il
    rw [BitVec.add_comm,← BitVec.sub_eq_add_neg,BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,
      Nat.sub_add_cancel (by omega)]
  simp only [Table.get_set_self,set_twice,sum] at a
  exact a

def zeroArm (w : IntWidth) (d : X86Reg) := [Atom.imm .add d (Int.ofNat w.bitWidth)]
def scanArm (l : Bool) (w : IntWidth) (d : X86Reg) := [scanAtom l w d] ++ scanTail l w d

theorem scanSizes (l : Bool) (w : IntWidth) (d : X86Reg) :
    (emit (zeroArm w d ++ [.jmpShort (UInt8.ofNat (emit (scanArm l w d)).length)])).length < 128 ∧
    (emit (scanArm l w d)).length < 128 := by
  cases l <;> cases w <;> cases d <;> decide

theorem Effect.countZeros (l : Bool) (w : IntWidth) (d x : X86Reg) (t : FileRegs) :
    Effect (atoms (countZeros l w d x)) t
      (t.set (reg d) (evalUnOp .w64 (if l then .clz w else .ctz w) ⟨t.get (reg x)⟩).toBitVec) := by
  have e : LambekBackend.X86.countZeros l w d x = LambekBackend.X86.extend w d x ++
      ([Atom.rr .test (scanWidth w) d d] ++ arms (zeroArm w d) (scanArm l w d)) := by
    cases l <;> simp [LambekBackend.X86.countZeros,scanWidth,arms,zeroArm,scanArm,scanAtom,scanTail,List.append_assoc]
  rw [e,atoms_append,atoms_append,scanEval]
  intro f
  let v := clip w (t.get (reg x))
  have lt : BitVec.toNat ((t.set (reg d) v).get (reg d)) < 2^w.bitWidth := by
    rw [Table.get_set_self,clip_low]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨a,b⟩ := scanSizes l w d
  refine (Effect.extend w t d x f).seq fun z _ => (Run.testSize w _ d z lt).seq fun flags eq =>
    Run.arms a b (by simp [scanArm]) ?_ ?_
  · intro yes
    have zero := of_decide_eq_true (eq.symm.trans yes)
    rw [Table.get_set_self] at zero
    have h := Effect.addNat d w.bitWidth (t.set (reg d) v)
    rw [Table.get_set_self,set_twice,show v + _ = BitVec.ofNat 64 w.bitWidth from
      (congrArg (· + BitVec.ofNat 64 w.bitWidth) (show v = 0#64 from BitVec.eq_of_toNat_eq zero)).trans
      (BitVec.zero_add _)] at h
    rw [scanCount,ite_eq_left zero]
    exact h
  · intro no
    have h := Effect.scan l w _ d (of_decide_eq_false (eq.symm.trans no)) lt
    rw [Table.get_set_self,set_twice] at h
    exact h

end LambekX86Proof.Flat.Alu
