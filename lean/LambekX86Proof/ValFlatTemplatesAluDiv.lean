import LambekX86Proof.ValFlatTemplatesAluDivBits
import LambekX86Proof.ValFlatTemplatesAluBranch

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (copy divideCore)

theorem Effect.neg (d : X86Reg) (t : FileRegs) :
    Effect (atoms [.group .neg d]) t (t.set (reg d) (-t.get (reg d))) :=
  Effect.atom (a := .group .neg d) rfl fun _ _ =>
    Run.one (fun _ => rfl) fun k => .unary .neg .b64 _ (k _ trivial)

theorem Effect.clear (d : X86Reg) (t : FileRegs) :
    Effect (atoms [.rr .bxor .u32 d d]) t (t.set (reg d) 0#64) :=
  Effect.atom (a := .rr .bxor .u32 d d) rfl fun _ => Effect.sets (fun _ => rfl) .xor32 rfl

def divOut (signed : Bool) (t : FileRegs) :=
  (t.set .rax (quotient false signed (t.get .rax) (t.get .r11))).set .rdx
    (quotient true signed (t.get .rax) (t.get .r11))

theorem divReset (t : FileRegs) (x y z : U64) :
    ((t.set .rdx z).set .rax x).set .rdx y = (t.set .rax x).set .rdx y := by
  apply Table.ext; intro g
  by_cases h : g = .rdx <;> simp [Table.get_set',h]

theorem Effect.udiv (t : FileRegs) (nz : t.get .r11 ≠ 0#64) :
    Effect (atoms (divideCore false)) t (divOut false t) := by
  have div : Effect (atoms [.group .div .r11]) (t.set .rdx 0#64)
      (((t.set .rdx 0#64).set .rax (t.get .rax / t.get .r11)).set .rdx
        (t.get .rax % t.get .r11)) :=
    Effect.atom (a := .group .div .r11) rfl fun _ _ =>
      Run.one (fun _ => rfl) fun k => .div (n := t.get .rax) rfl rfl rfl nz fun _ => k _ trivial
  rw [divReset] at div
  exact (Effect.clear .rdx t).atomsAppend div

theorem Effect.idiv (t : FileRegs) (nz : t.get .r11 ≠ 0#64) (ne : t.get .r11 ≠ -1#64) :
    Effect (atoms [.cqo,.group .idiv .r11]) t (divOut true t) := by
  let z := Bits.sshiftRight (t.get .rax) 64
  have prep : Effect (atoms [.cqo]) t (t.set .rdx z) :=
    Effect.atom (a := .cqo) rfl fun _ _ => Run.one (fun _ => rfl) fun k => .cqo (k _ trivial)
  have div : Effect (atoms [.group .idiv .r11]) (t.set .rdx z)
      (((t.set .rdx z).set .rax ((t.get .rax).sdiv (t.get .r11))).set .rdx
        ((t.get .rax).srem (t.get .r11))) :=
    Effect.atom (a := .group .idiv .r11) rfl fun _ _ =>
      Run.one (fun _ => rfl) fun k => .idiv (n := t.get .rax) rfl rfl rfl
        ⟨nz,fun h => ne h.2⟩ fun _ => k _ trivial
  rw [divReset] at div
  exact prep.atomsAppend div

theorem Effect.divCore (s : Bool) (t : FileRegs) (nz : t.get .r11 ≠ 0#64) :
    Effect (atoms (divideCore s)) t (divOut s t) := by
  cases s
  · exact Effect.udiv t nz
  have test (f : Flags) : Run (atoms [.imm .cmp .r11 (-1)]) t t f
      (fun flags => flags.zf = (t.get .r11 == -1#64)) :=
    Run.one (ins := cmpI .b64 .r11 (-1#64)) (n := (Atom.imm .cmp .r11 (-1)).bytes.length)
      (fun _ => rfl) fun k => .cmp .b64 .r11 (.imm (-1#64)) (k _ (WpEnv.cmp_zf ..))
  change Effect (atoms ([Atom.imm .cmp .r11 (-1)] ++ arms
    [.group .neg .rax,.rr .bxor .u32 .rdx .rdx] [.cqo,.group .idiv .r11])) _ _
  rw [atoms_append]
  intro f
  refine (test f).seq fun flags eq => Run.arms (by decide) (by decide) (by decide) ?_ ?_
  · intro yes
    have e := eq_of_beq (eq.symm.trans yes)
    simp only [divOut,quotient,e,↓reduceIte,Bool.false_eq_true,
      (divMinusOne _).1,(divMinusOne _).2]
    exact (Effect.neg .rax t).atomsAppend (Effect.clear .rdx _)
  · intro no
    exact Effect.idiv t nz (beq_eq_false_iff_ne.mp (eq.symm.trans no))

def divBody (r s : Bool) (d x y : X86Reg) :=
  copy .r11 y ++ copy .rax x ++ divideCore s ++ copy d (if r then .rdx else .rax)

def finalDiv (r s : Bool) (d x y : X86Reg) (t : FileRegs) :=
  let a := t.get (reg x)
  let b := t.get (reg y)
  (((t.set .r11 b).set .rax (quotient false s a b)).set .rdx (quotient true s a b)).set
    (reg d) (quotient r s a b)

theorem Effect.divBody (r s : Bool) (d x y : X86Reg) (t : FileRegs) (hx : x ≠ .r11)
    (nz : t.get (reg y) ≠ 0#64) :
    Effect (atoms (Alu.divBody r s d x y)) t (finalDiv r s d x y t) := by
  have input := (Effect.copy t .r11 y).atomsAppend (Effect.copy _ .rax x)
  rw [read_other hx] at input
  have work := ((input.atomsAppend (Effect.divCore s _ (by
    simp [show reg .rax = Gpr.rax by rfl,show reg .r11 = Gpr.r11 by rfl,Table.get_set',nz]))).atomsAppend
    (Effect.copy _ d (if r then .rdx else .rax)))
  cases r <;> simp only [divOut,show reg .rax = Gpr.rax by rfl,show reg .r11 = Gpr.r11 by rfl,
    show reg .rdx = Gpr.rdx by rfl,Bool.false_eq_true,↓reduceIte,Table.get_set',reduceCtorEq,
    set_twice] at work <;> exact work

theorem Writes.divide (r s : Bool) (d x y : X86Reg) (t : FileRegs)
    (hd : Usable d) (hx : Usable x) (hy : Usable y) (nz : t.get (reg y) ≠ 0#64) :
    Writes (native [.x (.divNz r s d x y)]) t d
      (evalDivNz .w64 r s ⟨t.get (reg x)⟩ ⟨t.get (reg y)⟩).toBitVec := by
  have nd : reg d ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hd.1
  have nx : reg x ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hx.1
  have ny : reg y ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hy.1
  have same : (finalDiv r s d x y t).get .rsp = t.get .rsp := by
    simp [finalDiv,Table.get_set',Ne.symm nd]
  have core (p : U64) : Effect (atoms (divBody r s d x y)) (t.set .rsp p)
      ((finalDiv r s d x y t).set .rsp p) := by
    have a := Effect.divBody r s d x y (t.set .rsp p) hx.2.2 (by simp [Table.get_set',ny,nz])
    simp only [finalDiv,Table.get_set',nx,ny,↓reduceIte,commute (by decide : Gpr.r11 ≠ .rsp),
      commute (by decide : Gpr.rax ≠ .rsp),commute (by decide : Gpr.rdx ≠ .rsp),commute nd] at a
    exact a
  have a := Saves.pair d core same
  have eq : LambekBackend.X86.divide r s d x y = pairCode d (divBody r s d x y) := by
    simp [LambekBackend.X86.divide,divBody,LambekBackend.X86.readReg,
      LambekBackend.X86.tmp,x86ScratchGpr,hd.1,hx.1,hy.1,hx.2.2,pairCode,List.append_assoc,
      show copy d d = [] by simp [copy]]
  let val := quotient r s (t.get (reg x)) (t.get (reg y))
  have out := restore_pair (t := t) (u := finalDiv r s d x y t)
    (target := (t.set .r11 (t.get (reg y))).set (reg d) val)
    (d := d) (by simp [finalDiv,Table.get_set_self,val]) (by
      intro g ng ga gb; simp [finalDiv,Table.get_set',ng,ga,gb])
    (fun h => (read_other (Ne.symm h) _ _).trans rfl)
    (fun h => (read_other (Ne.symm h) _ _).trans rfl)
  rw [out,← eq] at a
  rw [← div_eval]
  refine ⟨_,(a.plain rfl).weaken (by decide),Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1,h.2.2]

end LambekX86Proof.Flat.Alu
