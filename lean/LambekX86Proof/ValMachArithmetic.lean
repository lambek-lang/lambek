import LambekX86Proof.ValMachTyped

/-! Scalar equations hold in every world. A dependency marker still
increments the epoch even when its instruction leaves the state intact. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {v : Values} {c : Ctx} {i : MSSAInstr} {s : MSSAState}

structure Arithmetic (v : Values) (i : MSSAInstr) : Prop where
  fact : ∀ d, i.defs = [d] → Fact v d i
  equation : Equation v false (fun _ => True) i
  event : ∀ a w, Event (model a v) v false w i w
  regular : ∀ mode d, i ≠ .leaAddr mode d

theorem markerEvent (a : MSSAMachine) (v : Values) (s : MSSAState) (k : Nat) (xs ys) :
    Event (model a v) v false ⟨s,k⟩ (.depPreserve xs ys) ⟨s,k+1⟩ := by
  refine ⟨?_,by intro h; contradiction,rfl⟩
  change Emits _ _ _ _ _
  intro t atT _
  refine ⟨_,_,rfl,?_,⟨(fun _ h => nomatch h),fun _ _ h => h⟩,rfl⟩
  rw [List.append_nil]
  exact atT

def finish (s : MSSAState) (c : Ctx) : World := ⟨s,c.epoch⟩

theorem quietEpoch (c : Ctx) (i : MSSAInstr) (zero : (Ctx.barrier i).toNat = 0) :
    (c.add i).epoch = c.epoch + (chain c i).toNat := by
  unfold Ctx.add chain
  dsimp only
  generalize i.defs = ds
  cases yes : (!(i.uses.filter c.dep).isEmpty || ds.any c.dep) <;>
    match ds with
    | [] | _::_::_ => simp only [Ctx.requireOp,zero,Nat.add_zero]; rfl
    | [_] => cases i.pureRemovable <;> simp only [Ctx.requireOp,zero,Nat.add_zero] <;> rfl

def Within (s : MSSAState) (w : World) : Prop :=
  w.state.heap.codeAddrs = s.heap.codeAddrs ∧ w.state.caps = s.caps

theorem Arithmetic.nostack (h : Arithmetic v i) (a : MSSAMachine) (s : MSSAState) (k n align d) : i ≠ .stackAlloc k n align d := by
  intro eq
  cases eq
  have hb := (h.event a ⟨s,0⟩).2.2
  change 0 = 0 + 1 at hb
  contradiction

theorem Arithmetic.obligation {b : MSSAState} (h : Arithmetic v i) :
    Obligation (model a v) v (Within b) c (finish s c) i (finish s (c.add i)) := by
  have hb := (h.event a ⟨s,0⟩).2.2
  change 0 = 0 + (Ctx.barrier i).toNat at hb
  have next := quietEpoch c i ((Nat.zero_add _).symm.trans hb.symm)
  refine ⟨h.fact,h.equation,?_,?_⟩
  · intro delayed
    have no : chain c i = false := by
      simp only [delay,Bool.and_eq_true] at delayed
      simpa using delayed.1.2
    rw [finish,next,no]
    exact ⟨rfl,fun _ _ _ _ => h.event ..⟩
  · intro _
    refine ⟨_,⟨h.event a (finish s c),(fun h => h),fun _ => rfl⟩,?_⟩
    rw [finish,finish,next]
    split
    · rename_i yes
      rw [yes]
      exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩
    · rename_i no
      rw [Bool.eq_false_iff.mpr no]
      rfl

theorem Arithmetic.literal {d k} (eq : v d = k) : Arithmetic v (.movImm k d) := by
  refine ⟨?_,trivial,?_,by intro _ _ he; cases he⟩
  · intro j hd
    cases hd
    refine ⟨?_,?_,by intros; contradiction,by intros; contradiction⟩
    · intro _ h; cases h; rfl
    · intro _ _ h; cases h; exact eq
  · intro m w
    refine ⟨?_,fun _ => rfl,rfl⟩
    apply emitsPut (d := d) rfl
    intro t _ _
    exact ⟨.word k,by rw [eq]; rfl,rfl⟩

theorem Arithmetic.select {d b x y w} (eq : v d = evalSelect w (v b) (v x) (v y)) :
    Arithmetic v (.select w b x y d) := by
  refine ⟨?_,trivial,?_,by intro _ _ he; cases he⟩
  · intro j hd
    cases hd
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro _ h; cases h; rfl
  · intro m z
    refine ⟨?_,fun _ => rfl,rfl⟩
    apply emitsPut (d := d) rfl
    intro t _ inp
    refine ⟨.word (v d),rfl,?_⟩
    change Inputs v _ [b,x,y] at inp
    simp only [stepMSSAInstr,inp b (.head _),inp x (.tail _ (.head _)),
      inp y (.tail _ (.tail _ (.head _))),eq,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem Arithmetic.ptr {d x y} (eq : v d = evalAluOp .eq .u64 (v x) (v y)) :
    Arithmetic v (.ptrEq x y d) := by
  refine ⟨?_,trivial,?_,by intro _ _ he; cases he⟩
  · intro j hd
    cases hd
    refine ⟨?_,by intros; contradiction,?_,by intros; contradiction⟩
    · intro _ h; cases h; rfl
    · intro _ _ _ h; cases h; rw [eq]; exact cmpBit (op := .eq) rfl _ _ _
  · intro m z
    refine ⟨?_,fun _ => rfl,rfl⟩
    apply emitsPut (d := d) rfl
    intro t _ inp
    refine ⟨.word (v d),rfl,?_⟩
    change Inputs v _ [x,y] at inp
    simp only [stepMSSAInstr,inp x (.head _),inp y (.tail _ (.head _)),eq,
      Option.bind_eq_bind,Option.bind_some]
    rfl

theorem Arithmetic.alu {d op w x y} (eq : v d = evalAluOp op w (v x) (v y)) :
    Arithmetic v (.alu op w x y d) := by
  refine ⟨?_,eq,fun _ _ => ⟨eq,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,?_⟩
  · intro _ h; cases h; rfl
  · intro _ _ _ _ _ h; cases h; exact eq

theorem Arithmetic.unop {d op x} (eq : v d = evalUnOp .w64 op (v x)) :
    Arithmetic v (.unop op x d) := by
  refine ⟨?_,eq,fun _ _ => ⟨eq,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  intro _ h; cases h; rfl

theorem Arithmetic.mov {d x} (eq : v d = v x) : Arithmetic v (.movReg x d) := by
  refine ⟨?_,eq,fun _ _ => ⟨eq,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  intro _ h; cases h; rfl

theorem Arithmetic.div {d rem sign x y} (nz : (v y).toNat ≠ 0)
    (eq : v d = evalDivNz .w64 rem sign (v x) (v y)) :
    Arithmetic v (.divNz rem sign x y d) := by
  refine ⟨?_,⟨nz,eq⟩,fun _ _ => ⟨⟨nz,eq⟩,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  intro _ h; cases h; rfl

end LambekX86Proof.ValMach
