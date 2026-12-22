import LambekX86Proof.ValFlatTemplatesAluPopBits

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (emit push pop copy)

def popBody : LambekBackend.X86.Code :=
  [.imm .add .rax 1,.mem .lea .u64 .rdx .r11 (-1),.rr .band .u64 .r11 .rdx]

def popLen := (emit popBody).length + 2
def popLoop := popBody ++ [Atom.jne (UInt8.ofNat (256-popLen))]

def popNext (t : FileRegs) :=
  ((t.set .rax (t.get .rax + 1#64)).set .rdx (t.get .r11 - 1#64)).set .r11
    (clearBit (t.get .r11))

theorem Run.popBody (t : FileRegs) (f : Flags) :
    Run (atoms popBody) t (popNext t) f (fun z => z.zf = ((popNext t).get .r11 == 0#64)) := by
  let u := t.set .rax (t.get .rax + 1#64)
  have lea : Effect (atoms [.mem .lea .u64 .rdx .r11 (-1)]) u
      (u.set .rdx (t.get .r11 - 1#64)) := by
    rw [BitVec.sub_eq_add_neg]
    apply Effect.atom rfl
    intro _ _
    exact Run.one (fun _ => rfl) fun k => .leaBase (k _ trivial)
  change Run (atoms (([Atom.imm .add .rax 1] ++ [Atom.mem .lea .u64 .rdx .r11 (-1)]) ++
    [Atom.rr .band .u64 .r11 .rdx])) _ _ _ _
  rw [atoms_append]
  refine (((Effect.addNat .rax 1 t).atomsAppend lea) f).seq fun _ _ => ?_
  exact Run.one (ins := User.alu .and .b64 .r11 .rdx)
    (n := (Atom.rr .band .u64 .r11 .rdx).bytes.length) (fun _ => rfl) fun k =>
      .alu .and .b64 .r11 (.reg (.low .rdx)) fun _ => k _ rfl

theorem loopJump (c : Context) (i : Nat) :
    c.pcAt (i + popLen) + (UInt8.ofNat (256-popLen)).toBitVec.signExtend 64 = c.pcAt i := by
  have eq : (UInt8.ofNat (256-popLen)).toBitVec.signExtend 64 = -BitVec.ofNat 64 popLen := by decide
  rw [eq,Context.pcAt,Context.pcAt,pc,pc,Bits.ofNat,Bits.ofNat,← Nat.add_assoc _ i popLen,
    ← Nat.add_assoc _ _ popLen,BitVec.ofNat_add,BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.add_zero]

theorem Run.popIterate {t z : FileRegs}
    (tail : (popNext t).get .r11 ≠ 0#64 → Effect (atoms popLoop) (popNext t) z)
    (last : (popNext t).get .r11 = 0#64 → z = popNext t) :
    Effect (atoms popLoop) t z := by
  intro f c i j v Q span code k
  have size := span.sizeOfAtoms
  have split := span
  unfold popLoop at split
  rw [atoms_append] at split
  obtain ⟨mid,body,jump⟩ := split.cut
  have low : (c.pcAt i).toNat < 2^47 := by
    change Span _ (atoms ([Atom.imm .add .rax 1] ++
      [Atom.mem .lea .u64 .rdx .r11 (-1),.rr .band .u64 .r11 .rdx])) _ _ at body
    rw [atoms_append] at body
    obtain ⟨_,front,_⟩ := body.cut
    exact lowAt (Span.one (n := (Atom.imm .add .rax 1).bytes.length)
      (ins := opI .add .b64 .rax 1#64) front).1 (by decide) code (Nat.le_add_right ..)
  apply Run.popBody t f body code
  intro f' eq
  have back : c.pcAt j + (UInt8.ofNat (256-popLen)).toBitVec.signExtend 64 = c.pcAt i := by
    rw [size]; exact loopJump c i
  refine jcc_block jump code back low (fun h => tail (beq_eq_false_iff_ne.mp
    (eq.symm.trans h)) f' span code k) ?_
  intro h
  rw [← last (eq_of_beq (eq.symm.trans h))]
  exact k f' trivial

def popTotal (t : FileRegs) :=
  t.get .rax + BitVec.ofNat 64 (countOnes (BitVec.toNat (t.get .r11)) 64)

theorem popTotal_step (t : FileRegs) (nz : BitVec.toNat (t.get .r11) ≠ 0) :
    popTotal (popNext t) = popTotal t := by
  have h := (clearBit_lt _ nz).2
  simp only [popTotal,popNext,Table.get_set',reduceCtorEq,↓reduceIte]
  rw [BitVec.add_assoc,BitVec.add_comm 1#64,← h,BitVec.ofNat_add]

theorem popIter (t : FileRegs) (nz : t.get .r11 ≠ 0#64) :
    ∃ z, Effect (atoms popLoop) t z ∧ z.get .rax = popTotal t ∧ Framed t z [.rax,.rdx,.r11] := by
  generalize he : BitVec.toNat (t.get .r11) = n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    have ne : BitVec.toNat (t.get .r11) ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
    have frame : Framed t (popNext t) [.rax,.rdx,.r11] := by
      intro g ng; simp at ng; simp [popNext,Table.get_set',ng.1,ng.2.1,ng.2.2]
    have sum := popTotal_step t ne
    by_cases zero : (popNext t).get .r11 = 0#64
    · refine ⟨_,Run.popIterate (fun h => False.elim (h zero)) (fun _ => rfl),?_,frame⟩
      rw [← sum,popTotal,zero,show countOnes (BitVec.toNat (0#64)) 64 = 0 by decide]
      exact (BitVec.add_zero _).symm
    · obtain ⟨z,run,eq,rest⟩ := ih _ (he ▸ (clearBit_lt _ ne).1) (popNext t) zero rfl
      exact ⟨z,Run.popIterate (fun _ => run) (fun h => False.elim (zero h)),
        eq.trans sum,fun g ng => (rest g ng).trans (frame g ng)⟩

def popInside :=
  [Atom.rr .bxor .u32 .rax .rax] ++ ([Atom.rr .test .u64 .r11 .r11] ++ arms [] popLoop) ++
    [LambekBackend.X86.mov .r11 .rax]

def weight (t : FileRegs) := BitVec.ofNat 64 (countOnes (BitVec.toNat (t.get .r11)) 64)

theorem popEntry (t : FileRegs) :
    ∃ z, Effect (atoms popInside) t z ∧ z.get .r11 = weight t ∧ z.get .rax = weight t ∧ Framed t z [.rax,.rdx,.r11] := by
  let u := t.set .rax 0#64
  have branch : ∃ z, Effect (atoms ([Atom.rr .test .u64 .r11 .r11] ++ arms [] popLoop)) u z ∧
      z.get .rax = weight t ∧ Framed u z [.rax,.rdx,.r11] := by
    have test (f : Flags) : Run (atoms [.rr .test .u64 .r11 .r11]) u u f
        (fun z => z.zf = (u.get .r11 == 0#64)) := Run.test u .r11 f
    rw [atoms_append]
    by_cases zero : u.get .r11 = 0#64
    · refine ⟨u,?_,?_,fun _ _ => rfl⟩
      · intro f
        refine (test f).seq fun flags eq => Run.arms (by decide) (by decide) (by decide)
          (fun _ => Effect.nil) ?_
        simp [eq,zero]
      · change t.get .r11 = _ at zero
        rw [weight,zero]; rfl
    · obtain ⟨z,run,eq,rest⟩ := popIter u zero
      refine ⟨z,?_,eq.trans (BitVec.zero_add _),rest⟩
      intro f
      refine (test f).seq fun flags hz => Run.arms (by decide) (by decide) (by decide) ?_ (fun _ => run)
      simp [hz,zero]
  obtain ⟨z,run,eq,rest⟩ := branch
  have finish : Effect (atoms [LambekBackend.X86.mov .r11 .rax]) z
      (z.set .r11 (z.get .rax)) := fun f => (Run.mov z .r11 .rax f).weaken fun _ _ => trivial
  refine ⟨_,((Effect.clear .rax t).atomsAppend run).atomsAppend finish,
    (Table.get_set_self ..).trans eq,eq,?_⟩
  intro g h
  have r := rest g h
  simp at h
  simpa [Table.get_set',u,h.1,h.2.2] using r

theorem Saves.popInside (t : FileRegs) :
    Saves 16 (atoms ([push .rax] ++ ([push .rdx] ++ Alu.popInside ++ [pop .rdx]) ++ [pop .rax])) t
      (t.set .r11 (weight t)) := by
  generalize hw : weight t = w
  refine Saves.wrap (n := 8) ?_ ?_ ?_
  · rfl
  · rfl
  intro p
  refine ⟨((t.set .r11 w).set .rsp p).set .rax w,?_,rfl,fun g h ax => by simp [show reg .rax = Gpr.rax by rfl] at ax; simp [Table.get_set',h,ax]⟩
  refine Saves.wrap (n := 0) ?_ ?_ ?_
  · rfl
  · rfl
  intro q
  obtain ⟨z,run,eq,eqA,frame⟩ := popEntry ((t.set .rsp p).set .rsp q)
  have ew : weight ((t.set .rsp p).set .rsp q) = w := by
    unfold weight at hw ⊢
    simp only [Table.get_set',reduceCtorEq,↓reduceIte]; exact hw
  rw [ew] at eq eqA
  refine ⟨z,run.saves,frame .rsp (by decide),?_⟩
  intro g sp dx
  change g ≠ Gpr.rdx at dx
  by_cases ax : g = .rax
  · subst g
    exact eqA
  by_cases tmp : g = .r11
  · subst g; exact eq
  rw [frame g (by simp [ax,dx,tmp])]
  simp [Table.get_set',tmp,sp,ax]

theorem Writes.population (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Writes (native [.x (.unop (.popcnt w) d x)]) t d
      (evalUnOp .w64 (.popcnt w) ⟨t.get (reg x)⟩).toBitVec := by
  have a := Effect.extend w t .r11 x
  have b := Saves.pre a (Saves.popInside _) rfl
  have run := b.post (Effect.copy _ d .r11)
  rw [← atoms_append,← atoms_append] at run
  have eq : LambekBackend.X86.lower none (.unop (.popcnt w) d x) =
      LambekBackend.X86.plain (LambekBackend.X86.extend w .r11 x ++
        ([push .rax] ++ ([push .rdx] ++ Alu.popInside ++ [pop .rdx]) ++ [pop .rax]) ++ copy d .r11) := by
    change LambekBackend.X86.plain (LambekBackend.X86.population w d x) = _
    congr 1
    simp only [LambekBackend.X86.population,List.append_assoc]
    rfl
  have ok := (run.plain eq).weaken (by decide : 16 ≤ headroom)
  simp only [weight,show reg .r11 = Gpr.r11 by rfl,Table.get_set_self,set_twice] at ok
  rw [popEval]
  refine ⟨_,ok,Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1,h.2.2]

end LambekX86Proof.Flat.Alu
