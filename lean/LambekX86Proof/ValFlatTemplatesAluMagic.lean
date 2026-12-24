import LambekX86Proof.ValFlatTemplatesAluMagicBits

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open NativeLower (literal xshiftImm)

def qcode (m k : UInt64) : NativeLower.Code :=
  if k.toNat == 0 then [.x (.movReg .rax .r10)]
  else literal (.x86Gpr .rax) m.toNat ++ [.xv (.mul64NoPush .r10)] ++
    [.x (.movReg .rax .r10),.x (.alu .sub .u64 .rax .rdx)] ++
    [.xv (.shiftImm .shr .u64 .rax 1)] ++ [.x (.alu .add .u64 .rax .rdx)] ++
    [.xv (xshiftImm .shr .u64 .rax (k.toNat-1) (by decide))]

def remCode (n : Nat) (r : Bool) : NativeLower.Code :=
  if r then literal (.x86Gpr .r11) n ++ [.x (.alu .mul .u64 .rax .r11),
    .x (.alu .sub .u64 .r10 .rax),.x (.movReg .rax .r10)] else []

def divTemps : List Gpr := [.rax,.rdx,.r10,.r11]

theorem Effect.logic64 (op : Insn.AluOp) (t : FileRegs) (d x : X86Reg) :
    Effect (native [.x (.alu (logicOp op) .u64 d x)]) t
      (t.set (reg d) (op.apply (t.get (reg d)) (t.get (reg x)))) := by
  have a := Effect.basic op .u64 t d x
  rw [bin_logic,clip64] at a
  exact a.plain rfl

theorem Effect.mul64 (t : FileRegs) (d x : X86Reg) :
    Effect (native [.x (.alu .mul .u64 d x)]) t
      (t.set (reg d) (t.get (reg d) * t.get (reg x))) := by
  have a := Effect.mul .u64 t d x
  rw [bin_mul,clip64] at a
  exact a.plain rfl

theorem Effect.wideProd (t : FileRegs) :
    Effect (native [.xv (.mul64NoPush .r10)]) t
      ((t.set .rax (prodLow false .u64 (t.get .rax) (t.get .r10))).set .rdx
        (bin .umulhi .u64 (t.get .r10) (t.get .rax))) := by
  have e (x y : U64) : bin .umulhi .u64 y x =
      (Insn.Sign.unsigned.product x y).slice 64 64 := by
    have h := high_bits false .u64 x y
    change BitVec.setWidth 64 ((Insn.Sign.unsigned.product x y).slice 64 64) = _ at h
    rw [BitVec.setWidth_eq] at h
    exact (high_comm false .u64 y x).trans h.symm
  rw [e]
  apply Effect.extra rfl
  intro _ _
  exact Run.one (fun _ => rfl) fun k => .mulWide _ fun _ => k _ trivial

theorem Effect.magicQ (t : FileRegs) (m k : UInt64) (lt : k.toNat ≤ 64) :
    ∃ u, Effect (native (qcode m k)) t u ∧ u.get .rax = Alu.magicQ m k (t.get .r10) ∧
      Framed t u [.rax,.rdx] := by
  unfold qcode Alu.magicQ
  split
  · refine ⟨_,Effect.mov t .rax .r10,Table.get_set_self ..,?_⟩
    intro g ng
    simp at ng
    simp [show reg .rax = Gpr.rax by rfl,Table.get_set',ng.1]
  have mov := Effect.literal t .rax m.toNat
  have ofn : BitVec.ofNat 64 m.toNat = m.toBitVec :=
    (BitVec.ofNat_toNat 64 m.toBitVec).trans (BitVec.setWidth_eq _)
  rw [ofn] at mov
  have a := ((((mov.append (Effect.wideProd _)).append
    ((Effect.mov _ .rax .r10).append (Effect.logic64 .sub _ .rax .rdx))).append
    (Effect.shr64 .rax 1 (by decide) _)).append (Effect.logic64 .add _ .rax .rdx)).append
    (Effect.shr64 .rax (k.toNat-1) (by omega) _)
  simp only [show reg .rax = Gpr.rax by rfl,show reg .rdx = Gpr.rdx by rfl,
    show reg .r10 = Gpr.r10 by rfl,Table.get_set',reduceCtorEq,↓reduceIte,set_twice,
    Insn.AluOp.apply] at a
  refine ⟨_,a,Table.get_set_self ..,?_⟩
  intro g ng
  simp at ng
  simp [Table.get_set',ng.1,ng.2]

theorem Effect.remainder (t : FileRegs) (r : Bool) (a b : U64)
    (num : t.get .r10 = a) (q : t.get .rax = a / b) :
    ∃ u, Effect (native (remCode (BitVec.toNat b) r)) t u ∧
      u.get .rax = quotient r false a b ∧ Framed t u divTemps := by
  cases r
  · exact ⟨t,Effect.nil,q,fun _ _ => rfl⟩
  have mov := Effect.literal t .r11 (BitVec.toNat b)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at mov
  have h := mov.append (((Effect.mul64 _ .rax .r11).append (Effect.logic64 .sub _ .r10 .rax)).append
    (Effect.mov _ .rax .r10))
  simp only [show reg .rax = Gpr.rax by rfl,show reg .r11 = Gpr.r11 by rfl,
    show reg .r10 = Gpr.r10 by rfl,Table.get_set',reduceCtorEq,↓reduceIte,num,q,
    Insn.AluOp.apply,remainder_eq] at h
  refine ⟨_,h,Table.get_set_self ..,?_⟩
  intro g ng
  simp [divTemps] at ng
  simp [Table.get_set',ng.1,ng.2.2.1,ng.2.2.2]

theorem magicBody {d m k : UInt64} {s : Bool} (valid : divConstValid d m k s = true)
    (r : Bool) (x : U64) (t : FileRegs) (num : t.get .r10 = mag s x) :
    ∃ u, Effect (native (qcode m k ++ remCode (ISel.magnitude .w64 s d) r)) t u ∧
      u.get .rax = quotient r false (mag s x) (mag s d.toBitVec) ∧ Framed t u divTemps := by
  have lt : k.toNat ≤ 64 := by
    simp only [divConstValid,validDivConst,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.2
  obtain ⟨y,h,eq,f⟩ := Effect.magicQ t m k lt
  rw [num,magicQ_eq valid] at eq
  obtain ⟨z,a,b,g⟩ := Effect.remainder y r _ _ ((f .r10 (by decide)).trans num) eq
  rw [show ISel.magnitude .w64 s d = _ from mag_eq s d.toBitVec]
  refine ⟨z,h.append a,b,fun reg ng => (g reg ng).trans (f reg ?_)⟩
  simp [divTemps] at ng
  simp [ng.1,ng.2.1]

end LambekX86Proof.Flat.Alu
