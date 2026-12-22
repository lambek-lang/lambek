import LambekX86Proof.ValFlatTemplatesAluHighBits
import LambekX86Proof.ValFlatTemplatesAluPair

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (copy extend result)

def widen (s : Bool) (w : IntWidth) (d : X86Reg) : LambekBackend.X86.Code :=
  if s then [.rr .sx w d d] else extend w d d

theorem Effect.widen (s : Bool) (w : IntWidth) (ne : w ≠ .u64) (t : FileRegs) (d : X86Reg) :
    Effect (atoms (Alu.widen s w d)) t
      (t.set (reg d) ((mode s).extend 64 ((t.get (reg d)).setWidth w.bitWidth))) := by
  cases s
  · exact Effect.extend w t d d
  cases w <;> try contradiction
  all_goals
    simp only [Alu.widen,↓reduceIte]
    apply Effect.atom rfl
    intro n f
    apply Run.one (fun _ => rfl)
    intro env st ip K k
    apply WpEnv.Computes.extend
    exact k _ trivial

def productCode (s : Bool) (w : IntWidth) : LambekBackend.X86.Code :=
  if w = .u64 then [.group (if s then .imul else .mul) .rdx]
  else widen s w .rax ++ widen s w .rdx ++ [.rr .imul .u64 .rdx .rax] ++
    [.shiftImm .shr .u64 .rdx (UInt8.ofNat w.bitWidth)] ++ LambekBackend.X86.result w .rdx

theorem Effect.highShift (t : FileRegs) (w : IntWidth) (ne : w ≠ .u64) :
    Effect (atoms ([Atom.shiftImm .shr .u64 .rdx (UInt8.ofNat w.bitWidth)] ++ LambekBackend.X86.result w .rdx)) t
      (t.set .rdx (clip w (t.get .rdx >>> w.bitWidth))) := by
  have shift : Effect (atoms [.shiftImm .shr .u64 .rdx (UInt8.ofNat w.bitWidth)]) t
      (t.set .rdx (t.get .rdx >>> w.bitWidth)) := by
    apply Effect.atom rfl
    intro _
    refine Effect.sets (fun _ => rfl) (.shift .shr .b64 .rdx (.imm _)) ?_
    cases w <;> first | contradiction | rfl
  change Effect _ _ (t.set (reg .rdx) _)
  apply Effect.finish (d := .rdx) (w := w) shift
  cases w with
  | u8 | u16 => rfl
  | u64 => contradiction
  | u32 =>
    symm
    apply BitVec.eq_of_toNat_eq
    rw [clip_low]
    exact Nat.mod_eq_of_lt (BitVec.toNat_ushiftRight_lt _ 32 (by decide))

def prodLow (s : Bool) (w : IntWidth) (x y : U64) :=
  if w = .u64 then ((mode s).product x y).slice 0 64
  else (mode s).extend 64 (x.setWidth w.bitWidth)

theorem Effect.product (s : Bool) (w : IntWidth) (t : FileRegs) :
    Effect (atoms (productCode s w)) t
      ((t.set .rax (prodLow s w (t.get .rax) (t.get .rdx))).set .rdx
        (bin (highOp s) w (t.get .rax) (t.get .rdx))) := by
  unfold productCode prodLow
  split
  · subst w
    have h := high_bits s .u64 (t.get .rax) (t.get .rdx)
    change BitVec.setWidth 64 (((mode s).product (t.get .rax) (t.get .rdx)).slice 64 64) = _ at h
    rw [BitVec.setWidth_eq] at h
    rw [← h]
    apply Effect.atom (ins := .arithmetic (.mul (mode s) .b64 (.reg (.low .rdx)) .set))
      (by cases s <;> rfl)
    intro n f
    exact Run.one (fun _ => rfl) fun k => .mulWide _ fun _ => k _ trivial
  rename_i ne
  have m (u : FileRegs) : Effect (atoms [.rr .imul .u64 .rdx .rax]) u
      (u.set .rdx (u.get .rdx * u.get .rax)) :=
    Effect.atom (a := .rr .imul .u64 .rdx .rax) rfl fun _ => Effect.sets (fun _ => rfl) .imul rfl
  have a := (((Effect.widen s w ne t .rax).atomsAppend (Effect.widen s w ne _ .rdx)).atomsAppend
    (m _)).atomsAppend (Effect.highShift _ w ne)
  simp only [show reg .rax = Gpr.rax by rfl,show reg .rdx = Gpr.rdx by rfl,
    Table.get_set',reduceCtorEq,↓reduceIte,set_twice,List.append_assoc] at a
  rw [BitVec.mul_comm,narrow_high s w ne] at a
  simp only [List.append_assoc]; exact a

def highInputs (d s : X86Reg) :=
  if s = .rax then copy .rdx d else copy .rax d ++ copy .rdx s

def sourcePair (d s : X86Reg) (t : FileRegs) : U64 × U64 :=
  if s = .rax then (t.get .rax,t.get (reg d)) else (t.get (reg d),t.get (reg s))

theorem Effect.highInputs (d s : X86Reg) (t : FileRegs) :
    let ab := sourcePair d s t
    Effect (atoms (Alu.highInputs d s)) t ((t.set .rax ab.1).set .rdx ab.2) := by
  unfold Alu.highInputs sourcePair
  split
  · simp only [set_same]
    exact Effect.copy t .rdx d
  rename_i h
  have a := (Effect.copy t .rax d).atomsAppend (Effect.copy _ .rdx s)
  rw [read_other h] at a
  exact a

def highBody (signed : Bool) (w : IntWidth) (d s : X86Reg) :=
  highInputs d s ++ productCode signed w ++ copy d .rdx

def highOut (signed : Bool) (w : IntWidth) (d s : X86Reg) (t : FileRegs) :=
  let ab := sourcePair d s t
  let value := bin (highOp signed) w (t.get (reg d)) (t.get (reg s))
  ((t.set .rax (prodLow signed w ab.1 ab.2)).set .rdx value).set (reg d) value

theorem Effect.highBody (signed : Bool) (w : IntWidth) (d s : X86Reg) (t : FileRegs) :
    Effect (atoms (Alu.highBody signed w d s)) t (highOut signed w d s t) := by
  have a := ((Effect.highInputs d s t).atomsAppend (Effect.product signed w _)).atomsAppend
    (Effect.copy _ d .rdx)
  have collapse (x y z u : U64) :
      (((t.set .rax x).set .rdx y).set .rax z).set .rdx u = (t.set .rax z).set .rdx u := by
    apply Table.ext; intro g
    by_cases h : g = .rax <;> by_cases k : g = .rdx <;> simp [Table.get_set',h,k]
  have eq : bin (highOp signed) w (sourcePair d s t).1 (sourcePair d s t).2 =
      bin (highOp signed) w (t.get (reg d)) (t.get (reg s)) := by
    unfold sourcePair
    split
    · subst s; exact high_comm signed w _ _
    rfl
  simp only [show reg .rdx = Gpr.rdx by rfl,Table.get_set',reduceCtorEq,↓reduceIte,
    collapse,eq] at a
  exact a

theorem Saves.high (signed : Bool) (w : IntWidth) (d s : X86Reg)
    (hd : d ≠ .rsp) (hs : s ≠ .rsp) (t : FileRegs) :
    Saves 16 (atoms (LambekBackend.X86.mulHigh signed w d s)) t
      (t.set (reg d) (bin (highOp signed) w (t.get (reg d)) (t.get (reg s)))) := by
  have nd : reg d ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hd
  have ns : reg s ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hs
  have same : (highOut signed w d s t).get .rsp = t.get .rsp := by
    simp [highOut,Table.get_set',Ne.symm nd]
  have core (p : U64) : Effect (atoms (highBody signed w d s)) (t.set .rsp p)
      ((highOut signed w d s t).set .rsp p) := by
    have a := Effect.highBody signed w d s (t.set .rsp p)
    simp only [highOut,sourcePair,Table.get_set',ns,nd,reduceCtorEq,↓reduceIte,
      commute (by decide : Gpr.rax ≠ .rsp),commute (by decide : Gpr.rdx ≠ .rsp),commute nd] at a
    exact a
  have a := Saves.pair d core same
  have eq : LambekBackend.X86.mulHigh signed w d s = pairCode d (highBody signed w d s) := by
    simp only [LambekBackend.X86.mulHigh,highBody,highInputs,LambekBackend.X86.readReg,
      hd,hs,false_and,↓reduceIte,pairCode,List.nil_append,List.append_nil,
      productCode,widen,List.append_assoc]
    cases signed <;> simp [List.append_assoc]
  rw [eq]
  have out := restore_pair (t := t) (u := highOut signed w d s t)
    (target := t.set (reg d) (bin (highOp signed) w (t.get (reg d)) (t.get (reg s))))
    (d := d) (by simp [highOut,Table.get_set_self]) (by
      intro g ng ga gb; simp [highOut,Table.get_set',ng,ga,gb])
    (fun h => read_other (Ne.symm h) _ _) (fun h => read_other (Ne.symm h) _ _)
  rw [out] at a
  exact a

end LambekX86Proof.Flat.Alu
