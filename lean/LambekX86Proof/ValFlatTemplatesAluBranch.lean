import LambekX86Proof.ValFlatTemplatesAluStack

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (emit)
variable {c : Context} {v : V} {i j : Nat} {t u : FileRegs} {f : Flags} {Q : Post}
  {a b : LambekBackend.X86.Code} {ins : Instr} {n : Nat}

theorem Span.sizeOfAtoms (h : Span c (atoms a) i j) : j = i + (emit a).length := by
  induction a generalizing i with
  | nil => exact Span.empty h
  | cons hd tail ih =>
    change Span c (atoms ([hd] ++ tail)) _ _ at h
    rw [atoms_append] at h
    obtain ⟨mid,head,rest⟩ := h.cut
    rw [ih rest]
    cases eq : atom hd with
    | none =>
      obtain ⟨_,bad,_⟩ := head
      simp [atoms,List.mapM_cons,eq] at bad
    | some op =>
      have first : atoms [hd] = some [(hd.bytes.length,.fixed op)] := by
        simp [atoms,List.mapM_cons,eq]
      rw [first] at head
      rw [head.one.2,emit,List.length_append,Nat.add_assoc]

theorem lowAt (checked : At c.view i n ins) (pos : 0 < n)
    (code : RuntimeWP.Code c.view c.base c.fp v) (le : j ≤ i+n) :
    (c.pcAt j).toNat < 2^47 := by
  have bound := code.low
  have len := checked.1
  rw [List.length_take,List.length_drop] at len
  unfold Context.pcAt pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt] <;> omega

theorem shortForward (n : Nat) (lt : n < 128) :
    c.pcAt i + (UInt8.ofNat n).toBitVec.signExtend 64 = c.pcAt (i+n) := by
  have ext : (UInt8.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
    change (BitVec.ofNat 8 n).signExtend 64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,ite_eq_right (by rw [decide_eq_true_eq]; omega)]
    omega
  rw [ext,Context.pcAt,Context.pcAt,pc,pc,Bits.ofNat,Bits.ofNat,← BitVec.ofNat_add]
  simp only [Nat.add_assoc]

theorem jcc_block {delta : UInt8} {target : Nat}
    (span : Span c (atoms [.jne delta]) i j)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (eq : c.pcAt j + delta.toBitVec.signExtend 64 = c.pcAt target)
    (low : (c.pcAt target).toNat < 2^47)
    (taken : f.zf = false → c.wp Q ⟨t,c.pcAt target,f⟩ v)
    (skip : f.zf = true → c.wp Q ⟨t,c.pcAt j,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨ins,rfl⟩ := Span.one (n := 2)
    (ins := .branch (.jcc .notEqual .b64 (delta.toBitVec.signExtend 64))) span
  rw [← eq] at low taken
  refine .compute (ins.fetch code rfl c.ready rfl) fun _ _ _ _ _ =>
    .jccOf (b := !f.zf) rfl low (fun h => taken ?_) (fun h => skip ?_) <;> simpa using h

theorem jmp_block {delta : UInt8} {target : Nat}
    (span : Span c (atoms [.jmpShort delta]) i j)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (eq : c.pcAt j + delta.toBitVec.signExtend 64 = c.pcAt target)
    (low : (c.pcAt target).toNat < 2^47)
    (k : c.wp Q ⟨t,c.pcAt target,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨ins,rfl⟩ := Span.one (n := 2)
    (ins := .branch (.jmp .b64 (delta.toBitVec.signExtend 64))) span
  rw [← eq] at low k
  exact .compute (ins.fetch code rfl c.ready rfl) fun _ _ _ _ _ => .jmp low k

def arms (a b : LambekBackend.X86.Code) :=
  let zero := a ++ [Atom.jmpShort (UInt8.ofNat (emit b).length)]
  [Atom.jne (UInt8.ofNat (emit zero).length)] ++ zero ++ b

theorem Span.lowEnd (h : Span c (atoms a) i j) (ne : a ≠ [])
    (code : RuntimeWP.Code c.view c.base c.fp v) :
    (c.pcAt j).toNat < 2^47 := by
  have decomp : ∃ xs last, a = xs ++ [last] :=
    ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  obtain ⟨xs,last,rfl⟩ := decomp
  rw [atoms_append] at h
  obtain ⟨mid,_,s⟩ := h.cut
  obtain ⟨ts,eq,sl,rfl⟩ := s
  simp only [atoms,List.mapM_cons,List.mapM_nil,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq] at eq
  obtain ⟨_,⟨ins,_,rfl⟩,_,rfl,rfl⟩ := eq
  have mem : FlatSite.mk mid last.bytes.length (.fixed ins) ∈ c.fn.sites := by
    simpa [startOf,place,siteLen] using sl [] last.bytes.length (.fixed ins) [] rfl
  have site : SiteAt c.view c.prog c.base ⟨Table.const 0,c.pcAt mid,.ofBits 0⟩
      ⟨mid,last.bytes.length,.fixed ins⟩ ins :=
    ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,rfl⟩
  simpa [Context.pcAt,startOf,place,siteLen] using siteLow site code

theorem Run.arms (la : (emit (a ++ [.jmpShort (UInt8.ofNat (emit b).length)])).length < 128)
    (lb : (emit b).length < 128) (nonempty : b ≠ [])
    (zero : f.zf = true → Effect (atoms a) t u)
    (other : f.zf = false → Effect (atoms b) t u) :
    Run (atoms (Alu.arms a b)) t u f (fun _ => True) := by
  intro c i j v Q span code k
  unfold Alu.arms at span
  rw [atoms_append,atoms_append] at span
  obtain ⟨next,left,right⟩ := span.cut
  obtain ⟨p,test,arm⟩ := left.cut
  have reach := arm.sizeOfAtoms
  rw [atoms_append] at arm
  obtain ⟨q,body,jump⟩ := arm.cut
  have last := right.lowEnd nonempty code
  have before : (c.pcAt next).toNat < 2^47 := by
    obtain ⟨ins,here⟩ := Span.one (n := 2)
      (ins := .branch (.jmp .b64 ((UInt8.ofNat (emit b).length).toBitVec.signExtend 64))) jump
    exact lowAt ins (by decide) code (Nat.le_of_eq here)
  refine jcc_block test code ((shortForward _ la).trans (congrArg c.pcAt reach.symm))
    before (fun nz => other nz f right code k) ?_
  intro z
  exact zero z f body code fun flags _ => jmp_block jump code
    ((shortForward _ lb).trans (congrArg c.pcAt right.sizeOfAtoms.symm)) last (k flags trivial)

end LambekX86Proof.Flat.Alu
