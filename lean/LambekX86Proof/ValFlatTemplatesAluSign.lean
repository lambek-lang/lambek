import LambekX86Proof.ValFlatTemplatesAluMagic

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def adjust (x : X86Reg) : NativeLower.Code :=
  [.x (.alu .xor .u64 x .rdx),.x (.alu .sub .u64 x .rdx)]

theorem Effect.adjust (x : X86Reg) (nx : x ≠ .rdx) (t : FileRegs) (b : Bool)
    (mask : t.get .rdx = signBits b) :
    Effect (native (Alu.adjust x)) t (t.set (reg x) (negIf b (t.get (reg x)))) := by
  have a := (Effect.logic64 .xor t x .rdx).append (Effect.logic64 .sub _ x .rdx)
  rw [read_other (Ne.symm nx),Table.get_set_self,set_twice] at a
  change Effect _ t (t.set (reg x) ((t.get (reg x) ^^^ t.get .rdx) - t.get .rdx)) at a
  rw [mask,correctSign] at a
  exact a

def prepare (x : X86Reg) : NativeLower.Code :=
  [.x (.movReg .r10 x)] ++ [.x (.movReg .rdx .r10)] ++ [.xv (.shiftImm .sar .u64 .rdx 63)] ++
    adjust .r10

theorem Effect.prepare (x : X86Reg) (t : FileRegs) :
    ∃ u, Effect (native (Alu.prepare x)) t u ∧ u.get .r10 = mag true (t.get (reg x)) ∧
      u.get .rdx = signBits (BitVec.msb (t.get (reg x))) ∧ Framed t u divTemps := by
  have sh (y : FileRegs) : Effect (native [.xv (.shiftImm .sar .u64 .rdx 63)]) y
      (y.set .rdx (signBits (BitVec.msb (y.get .rdx)))) := by
    rw [← signShift]
    exact Effect.shiftImm .sar .u64 .rdx 63 (by decide) y
  have a := ((Effect.mov t .r10 x).append (Effect.mov _ .rdx .r10)).append (sh _)
  simp only [show reg .r10 = Gpr.r10 by rfl,show reg .rdx = Gpr.rdx by rfl,
    Table.get_set_self,set_twice] at a
  have h := a.append (Effect.adjust .r10 (by decide) _ (BitVec.msb (t.get (reg x))) rfl)
  simp only [show reg .r10 = Gpr.r10 by rfl,Table.get_set',reduceCtorEq,↓reduceIte] at h
  refine ⟨_,h,Table.get_set_self ..,rfl,?_⟩
  intro g ng
  simp [divTemps] at ng
  simp [Table.get_set',ng.2.1,ng.2.2.1]

def invert (flip : Bool) : NativeLower.Code :=
  if flip then [.x (.unop (.bnot .u64) .rdx .rdx)] else []

theorem Effect.invert (t : FileRegs) (flip b : Bool) (mask : t.get .rdx = signBits b) :
    Effect (native (Alu.invert flip)) t (t.set .rdx (signBits (b != flip))) := by
  cases flip
  · rw [show (b != false) = b by simp,← mask,set_same]
    exact Effect.nil
  have h := Effect.bnot .u64 t .rdx .rdx
  rw [clip64,show reg .rdx = Gpr.rdx by rfl,mask,show ~~~signBits b = signBits (b != true) by
    cases b <;> rfl] at h
  exact h.plain rfl

def finishCode (z : X86Reg) : NativeLower.Code :=
  if z = .rax then [] else [.x (.movReg z .rax)]

theorem Effect.finishCode (t : FileRegs) (z : X86Reg) :
    Effect (native (Alu.finishCode z)) t (t.set (reg z) (t.get .rax)) := by
  unfold Alu.finishCode
  split
  · subst z
    rw [show reg .rax = Gpr.rax by rfl,set_same]
    exact Effect.nil
  exact Effect.mov t z .rax

def signPost (flip : Bool) (z : X86Reg) := invert flip ++ adjust .rax ++ finishCode z

theorem Effect.signPost (t : FileRegs) (z : X86Reg) (r : Bool) (x d : U64)
    (v : t.get .rax = quotient r false (mag true x) (mag true d)) :
    ∃ u, Effect (native (Alu.signPost (!r && BitVec.msb d) z))
      (t.set .rdx (signBits (BitVec.msb x))) u ∧
      u.get (reg z) = quotient r true x d ∧ Framed t u (reg z :: divTemps) := by
  have a := Effect.invert (t.set .rdx (signBits (BitVec.msb x))) (!r && BitVec.msb d)
    (BitVec.msb x) rfl
  rw [set_twice] at a
  have h := (a.append (Effect.adjust .rax (by decide) _ (correction r d x) rfl)).append
    (Effect.finishCode _ z)
  simp only [show reg .rax = Gpr.rax by rfl,Table.get_set',reduceCtorEq,↓reduceIte,v,corrected] at h
  refine ⟨_,h,Table.get_set_self ..,?_⟩
  intro g ng
  simp [divTemps] at ng
  simp [Table.get_set',ng.1,ng.2.1,ng.2.2.1]

end LambekX86Proof.Flat.Alu
