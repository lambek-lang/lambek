import LambekX86Proof.ValFlatAnchoredWrap
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Lift the balanced templates to Linux stack accesses. The register
effects and arithmetic facts are the ones proved by Flat.Alu. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom push pop copy extend mov tmp)

variable {xs : LambekBackend.X86.Code} {t u : FileRegs} {n : Nat}

theorem protect_one (d r : X86Reg) (nr : r ≠ .rsp)
    (body : ∀ p : U64, Saves n (atoms xs) (t.set .rsp p) (u.set .rsp p)) (p : U64) :
    Saves (n+8) (atoms (protect d r xs)) (t.set .rsp p) ((restored d r t u).set .rsp p) := by
  have ns : reg r ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp nr
  unfold protect restored
  split
  · exact (body p).weaken (by omega)
  apply Saves.wrap
  · rw [Table.get_set_self,Table.get_set_self]
  · simp [Table.get_set',ns]
  intro q
  rw [set_twice]
  refine ⟨_,body q,Table.get_set_self ..,?_⟩
  intro g h ne
  simp [Table.get_set',h,ne]

theorem Saves.pair (d : X86Reg)
    (body : ∀ p : U64, Effect (atoms xs) (t.set .rsp p) (u.set .rsp p))
    (sp : u.get .rsp = t.get .rsp) :
    Saves 16 (atoms (pairCode d xs)) t (restored d .rax t (restored d .rdx t u)) := by
  rw [pair_protected]
  have run := protect_one d .rax (by decide)
    (protect_one d .rdx (by decide) (fun p => effect (body p) (n := 0))) (t.get .rsp)
  have rsp : (restored d .rax t (restored d .rdx t u)).get .rsp = t.get .rsp := by
    unfold restored
    split <;> split <;> simp [Table.get_set',show reg .rax = Gpr.rax by rfl,
      show reg .rdx = Gpr.rdx by rfl,sp]
  rw [set_same,← rsp,set_same] at run
  exact run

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

theorem Saves.shiftSaved (op : ShiftImmOp) (w : IntWidth) (d s : X86Reg)
    (ne : d ≠ .rcx) (hd : d ≠ .rsp) (hs : s ≠ .rsp) (t : FileRegs) :
    Saves 8 (atoms ([push .rcx] ++ (copy .rcx s ++ mask w ++ [.shift op w d]) ++
      [pop .rcx] ++ extend w d d)) t
      (t.set (reg d) (bin (shiftOp op) w (t.get (reg d)) (t.get (reg s)))) := by
  let val := clRaw op w (t.get (reg d)) (t.get (reg s))
  have dr : reg d ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hd
  have dc : reg d ≠ Gpr.rcx := mt (reg_inj (y := .rcx)).mp ne
  have mid : Saves (0+8) (atoms ([push .rcx] ++ (copy .rcx s ++ mask w ++ [.shift op w d]) ++
      [pop .rcx])) t (t.set (reg d) val) := by
    apply Saves.wrap
    · rw [Table.get_set',ite_eq_right (Ne.symm dr)]
    · exact read_other (Ne.symm ne) _ _
    intro p
    have a := Effect.shiftWork op w d s ne (t.set .rsp p)
    simp only [Table.get_set',ite_eq_right dr,ite_eq_right (show reg s ≠ Gpr.rsp from mt (reg_inj (y := .rsp)).mp hs)] at a
    refine ⟨_,effect a,?_,?_⟩
    · simp [Table.get_set',Ne.symm dr]
    intro g nr nc
    change g ≠ Gpr.rcx at nc
    simp [Table.get_set',nr,nc,val]
  have result := mid.post (Effect.extend w _ d d)
  rw [Table.get_set_self,set_twice] at result
  unfold val at result
  rw [cl_clip] at result
  rw [atoms_append]; exact result

theorem Saves.shiftOther (op : ShiftImmOp) (w : IntWidth) (d s : X86Reg)
    (ne : d ≠ .rcx) (hd : d ≠ .rsp) (hs : s ≠ .rsp) (t : FileRegs) :
    Saves 8 (atoms (LambekBackend.X86.shift op w d s)) t
      (t.set (reg d) (bin (shiftOp op) w (t.get (reg d)) (t.get (reg s)))) := by
  simp only [LambekBackend.X86.shift,ne,hd,hs,LambekBackend.X86.readReg,
    false_and,↓reduceIte,show copy d d = [] by simp [LambekBackend.X86.copy],List.append_nil]
  by_cases sc : s = .rcx
  · subst s
    cases w with
    | u8 => exact Saves.shiftSaved op .u8 d .rcx ne hd hs t
    | u16 => exact Saves.shiftSaved op .u16 d .rcx ne hd hs t
    | u32 =>
      have a := (Effect.shiftCL op .u32 d t (t.get .rcx) rfl).atomsAppend (Effect.extend .u32 _ d d)
      rw [Table.get_set_self,set_twice,cl_clip] at a
      exact effect a
    | u64 =>
      have a := (Effect.shiftCL op .u64 d t (t.get .rcx) rfl).atomsAppend (Effect.extend .u64 _ d d)
      rw [Table.get_set_self,set_twice,cl_clip] at a
      exact effect a
  have a := Saves.shiftSaved op w d s ne hd hs t
  simp only [sc,decide_false,Bool.false_and,Bool.not_false,↓reduceIte,List.append_assoc]
  simp only [List.append_assoc] at a
  cases w <;> exact a

end LambekX86Proof.Flat.Stitch.ScratchAlu
