import LambekX86Proof.ValFlatPreserveReach

/-! Reachability certificate for the virtual side of a cut. This proof
also covers allocation failure, without imposing a fixed choice stream. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {s t : MSSAState} {a : MSSAMachine}

private structure Unchanged (u w : MSSACore) : Prop where
  id : w.funcId = u.funcId
  joins : w.joins = u.joins
  loop : w.loopTarget = u.loopTarget
  stack : w.callStack = u.callStack
  caps : w.caps = u.caps

private theorem instruction {u w : MSSACore} {i log}
    (step : stepMSSAInstr a u i = some (w,log)) : Unchanged u w := by
  cases i <;> simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at step <;> try contradiction
  all_goals
    repeat (apply Exists.elim step; clear step; intro _ step; obtain ⟨eq,step⟩ := step)
    try obtain ⟨rfl,_⟩ := step
    try exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case stackAlloc =>
    unfold MSSACore.push at eq
    dsimp only at eq
    split at eq
    · cases eq; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := eq
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case allocCell =>
    simp only [MSSACore.alloc,Id.run,pure]
    split <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case stackFree =>
    unfold MSSACore.pop at eq
    split at eq <;> try contradiction
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,_,_,_,_,_,rfl⟩ := eq
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case freeCell =>
    simp only [MSSACore.free,bind,pure,Option.bind_eq_some_iff] at eq
    obtain ⟨_,_,_,_,h⟩ := eq
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case store =>
    split at step <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Located.step (cur : Located a.prog s.toMSSACore) (ok : MSSAStep a s t) :
    Located a.prog t.toMSSACore := by
  unfold MSSAStep stepMSSA at ok
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold MSSACore.transition at h
  split at h
  · rename_i expr
    obtain ⟨⟨u,_⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    obtain ⟨id,joins,loop,stack,caps⟩ := instruction hi
    obtain ⟨fn,mem,identity,site⟩ := cur.current
    have sub := site.here
    rw [expr] at sub
    refine ⟨⟨fn,mem,identity.trans id.symm,?_⟩,?_,caps.trans cur.caps⟩
    · dsimp only
      rw [joins,loop]
      exact ⟨nested (.step .here) sub,site.joins,site.loop⟩
    · dsimp only
      rw [stack]
      exact cur.stack
  obtain ⟨_,hc,rest⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj rest
  exact cur.control hc

theorem Located.star (cur : Located a.prog s.toMSSACore) (steps : MSSAStar a s t) :
    Located a.prog t.toMSSACore := by
  induction steps with
  | refl => exact cur
  | cons step _ ih => exact ih (cur.step step)

theorem Reached.located (path : Reached view l m base t) : Located m t.toMSSACore := by
  obtain ⟨_,init,steps⟩ := path.fixed
  exact Located.star (Located.initial init) steps

theorem Reached.lowered (path : Reached view l m base t)
    (ok : checkFlatX86 view m = true) (layout : flatLayout view m = some l) :
    t.caps = (fun _ => false) ∧ checkScalarExpr m t.expr = true ∧
    ∃ fn ∈ m.funcs, fn.id = t.funcId ∧ Inside t.expr fn.body ∧
      ∃ f ∈ l.funcs, f.native.id = fn.id ∧
        NativeLower.function m (NativeLower.plan m).2 fn (requirements m fn) = .ok f.native ∧
        layoutFunc (view.textBytes.drop view.entryOff).toArray f.start f.native = some f ∧
        f.labels.lookup 0 = some f.start ∧ checkFunc view l f = true := by
  obtain ⟨fn,src,id,site⟩ := path.located.current
  refine ⟨path.located.caps,scalarInside ok src site.here,fn,src,id,site.here,?_⟩
  have member : fn.id ∈ (textOffsets m l).map Prod.fst := by
    rw [(textIds layout).1]
    exact List.mem_map.mpr ⟨_,src,rfl⟩
  obtain ⟨_,hit,eq⟩ := List.mem_map.mp member
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hit
  have dst := List.mem_of_mem_take mem
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed layout
  have here := (placed.lookup dst).2
  exact ⟨f,dst,eq,lowerFunction layout src dst eq,here,(entryLabel here).2,
    (checkFlatX86_checked ok layout).2.2 _ dst⟩

end LambekX86Proof.Flat.Stitch
