import LambekX86Proof.ValFlatTemplatesCtrlSwitch

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {p : Plan} {ls : List Nat} {arm l m h : Nat} {ctx : NativeLower.Ctx}
  {x y : MVReg} {xs : NativeLower.Code} {s : MSSACore} {op : AluOp}
  {w : IntWidth} {neg : Bool} {q : MachCond}


def Read (ctx : NativeLower.Ctx) (s : MSSACore) (t : FileRegs) (x : MVReg) :=
  ∃ r : X86Reg, ctx.reg x = .ok (.x86Gpr r) ∧ Free r ∧
    ∃ value, s.word x = some value ∧ t.get (reg r) = value.toBitVec

def Reads (ctx : NativeLower.Ctx) (s : MSSACore) (t : FileRegs) (q : MachCond) :=
  ∀ x ∈ q.uses, Read ctx s t x

theorem cmpImm_selected (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (ok : AllLabels c p (l::m::ls))
    (eval : evalMachCond s (.cmpImm op x n w neg) = some arm)
    (lower : NativeLower.dispatch ctx (.cmpImm op x n w neg) (l::m::ls) = .ok xs) :
    Selected c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,fr,a,ax,va⟩ := read
  simp only [evalMachCond,ax,bind,Option.bind_some,MachCond.compareArm,guard] at eval
  split at eval
  · rename_i valid
    cases Option.some.inj eval
    have ne : (MachCond.cmpImm op x n w neg == .always) = false := rfl
    simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,arch,
      show NativeLower.aux .x86_64 = .x86Gpr .r10 by rfl,operand,bind,Except.bind,
      branchN_eq arch owner,jump_eq arch owner] at lower
    cases Except.ok.inj lower
    rw [List.append_assoc,List.append_assoc]
    have sel := selected_binary ok (cmpImm_test (p := p) valid w n neg fr va)
    rw [List.append_assoc] at sel
    exact sel
  · contradiction

theorem cmpReg_selected (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (read' : Read ctx s t y) (ok : AllLabels c p (l::m::ls))
    (eval : evalMachCond s (.cmpReg op x y w neg) = some arm)
    (lower : NativeLower.dispatch ctx (.cmpReg op x y w neg) (l::m::ls) = .ok xs) :
    Selected c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,fr,a,ax,va⟩ := read
  obtain ⟨z,ry,fz,b,ay,vb⟩ := read'
  simp only [evalMachCond,ax,ay,bind,Option.bind_some,MachCond.compareArm,guard] at eval
  split at eval
  · rename_i valid
    cases Option.some.inj eval
    have ne : (MachCond.cmpReg op x y w neg == .always) = false := rfl
    simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,ry,arch,
      show NativeLower.aux .x86_64 = .x86Gpr .r10 by rfl,
      show NativeLower.scratch .x86_64 = .x86Gpr .r11 by rfl,operand,bind,Except.bind,
      br_eq arch owner,jump_eq arch owner] at lower
    cases Except.ok.inj lower
    exact selected_binary ok (cmpReg_test valid w neg fr fz va vb)
  · contradiction

theorem three_selected (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (read' : Read ctx s t y) (ok : AllLabels c p (l::m::ls))
    (eval : evalMachCond s (.compare3 x y) = some arm)
    (lower : NativeLower.dispatch ctx (.compare3 x y) (l::m::ls) = .ok xs) :
    Selected c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,_,a,ax,va⟩ := read
  obtain ⟨z,ry,_,b,ay,vb⟩ := read'
  simp only [evalMachCond,ax,ay,bind,Option.bind_some] at eval
  cases Option.some.inj eval
  cases ls with
  | nil => contradiction
  | cons h ls =>
    simp only [NativeLower.dispatch,rx,ry,br_eq arch owner,jump_eq arch owner] at lower
    cases Except.ok.inj lower
    have sel := compare3_selected (t := t) ok r z
    rw [va,vb] at sel
    exact sel

end Ctrl
end LambekX86Proof.Flat
