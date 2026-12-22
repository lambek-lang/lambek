import LambekX86Proof.ValFlatStitchOrder

namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

namespace Replay

def reset (s : MSSACore) (cs : Stream) : MSSACore := {s with choices := cs}

variable {a : MSSAMachine} {s t : MSSACore} {cs : Stream}

private theorem enter {m k xs} (ok : s.enter m k xs = some t) (cs : Stream) :
    (reset s cs).enter m k xs = some (reset t cs) := by
  cases k <;> simp only [MSSACore.enter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    at ok ⊢ <;> try contradiction
  all_goals
    repeat (obtain ⟨_,eq,ok⟩ := ok; refine ⟨_,eq,?_⟩)
    cases ok
    rfl

private theorem jump {target xs} (ok : s.jump target xs = some t) (cs : Stream) :
    (reset s cs).jump target xs = some (reset t cs) := by
  simp only [MSSACore.jump,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
  obtain ⟨_,vals,_,regs,rfl⟩ := ok
  exact ⟨_,vals,_,regs,rfl⟩

private theorem resume {xs} (ok : s.resume xs = some t) (cs : Stream) :
    (reset s cs).resume xs = some (reset t cs) := by
  simp only [MSSACore.resume,bind,pure,Option.bind_eq_some_iff,
    show (reset s cs).callStack = s.callStack from rfl] at ok ⊢
  obtain ⟨_,guarded,ok⟩ := ok
  refine ⟨_,guarded,?_⟩
  split at ok
  · obtain ⟨_,vals,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.bind_eq_some_iff.mpr ⟨_,vals,rfl⟩
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
    obtain ⟨_,vals,_,regs,rfl⟩ := ok
    exact ⟨_,vals,_,regs,rfl⟩

private theorem control (ok : s.control a = some t) (cs : Stream) :
    (reset s cs).control a = some (reset t cs) := by
  cases expr : s.expr <;> simp only [MSSACore.control,
    show (reset s cs).expr = s.expr from rfl,expr] at ok ⊢ <;> try contradiction
  case call =>
    split at ok <;> try contradiction
    simp only [show (reset s cs).stackUsed = s.stackUsed from rfl]
    split at ok
    · rename_i lt; rw [ite_eq_left lt]; cases ok
      rfl
    · rename_i ge; rw [ite_eq_right ge]; exact enter ok cs
  case tailCall =>
    obtain ⟨_,empty,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_,empty,enter ok cs⟩
  case jp => cases ok; rfl
  case jmp =>
    obtain ⟨⟨_,_⟩,get,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_,get,jump ok cs⟩
  case loop => exact jump ok cs
  case contLoop =>
    obtain ⟨_,get,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_,get,jump ok cs⟩
  case branch =>
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
    obtain ⟨_,eval,_,arm,rfl⟩ := ok
    refine ⟨_,?_,_,arm,rfl⟩
    rename_i q arms
    cases q <;> exact eval
  case ret => exact resume ok cs
  case exit =>
    obtain ⟨_,word,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.bind_eq_some_iff.mpr ⟨_,word,rfl⟩
  case trap => cases ok; rfl

private theorem pop {k} (ok : s.pop k = some t) (cs : Stream) :
    (reset s cs).pop k = some (reset t cs) := by
  simp only [MSSACore.pop,show (reset s cs).stackSlots = s.stackSlots from rfl] at ok ⊢
  split at ok <;> try contradiction
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
  obtain ⟨_,get,_,check,_,free,rfl⟩ := ok
  exact ⟨_,get,_,check,_,free,rfl⟩

private theorem free {x} (ok : s.free x = some t) (cs : Stream) :
    (reset s cs).free x = some (reset t cs) := by
  simp only [MSSACore.free,bind,pure,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨_,val,_,loc,ok⟩ := ok
  refine ⟨_,val,_,loc,?_⟩
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
  obtain ⟨_,get,_,check,_,free,rfl⟩ := ok
  exact ⟨_,get,_,check,_,free,rfl⟩

private theorem push {limit k n al d} (ok : s.push limit k n al d = some t)
    (same : cs s.attempts = s.choice) :
    (reset s cs).push limit k n al d = some (reset t cs) := by
  simp only [MSSACore.push,show (reset s cs).choice = s.choice from same,
    show (reset s cs).stackUsed = s.stackUsed from rfl,
    show (reset s cs).nextAddr = s.nextAddr from rfl] at ok ⊢
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    cases ok
    rfl
  · rename_i h
    rw [ite_eq_right h]
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
    obtain ⟨_,guarded,⟨_,_⟩,alloc,rfl⟩ := ok
    exact ⟨_,guarded,_,alloc,rfl⟩

private theorem alloc (n al minA d : Nat) (same : cs s.attempts = s.choice) :
    (reset s cs).alloc n al minA d = reset (s.alloc n al minA d) cs := by
  simp only [MSSACore.alloc,Id.run,pure,show (reset s cs).choice = s.choice from same,
    show (reset s cs).nextAddr = s.nextAddr from rfl,
    show (reset s cs).heap = s.heap from rfl]
  split <;> first | rfl | split <;> rfl

def UsesChoice : MSSAInstr → Prop
  | .stackAlloc .. | .allocCell .. => True
  | _ => False

private theorem instruction {i log} (step : stepMSSAInstr a s i = some (t,log))
    (same : UsesChoice i → cs s.attempts = s.choice) :
    stepMSSAInstr a (reset s cs) i = some (reset t cs,log) := by
  have addr (x) : evalAddr (reset s cs) x = evalAddr s x := by cases x <;> rfl
  cases i <;> simp only [stepMSSAInstr,addr,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at step ⊢ <;> try contradiction
  all_goals
    repeat (obtain ⟨_,eq,step⟩ := step; refine ⟨_,eq,?_⟩)
    try obtain ⟨rfl,rfl⟩ := step
    try exact ⟨rfl,rfl⟩
  case stackAlloc =>
    obtain ⟨_,ok,rfl,rfl⟩ := step
    exact ⟨_,push ok (same trivial),rfl,rfl⟩
  case stackFree =>
    obtain ⟨_,ok,rfl,rfl⟩ := step
    exact ⟨_,pop ok cs,rfl,rfl⟩
  case freeCell =>
    obtain ⟨_,ok,rfl,rfl⟩ := step
    exact ⟨_,free ok cs,rfl,rfl⟩
  case allocCell => exact ⟨alloc _ _ _ _ (same trivial),rfl⟩
  case store =>
    split at step <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step ⊢
    obtain ⟨_,word,_,store,rfl,rfl⟩ := step
    exact ⟨_,word,_,store,rfl,rfl⟩

def Queries (s : MSSACore) : Prop :=
  ∃ i n, s.expr = .step i n ∧ UsesChoice i

theorem step {u w : MSSAState} (ok : MSSAStep a u w)
    (same : Queries u.toMSSACore → cs u.attempts = u.choice) :
    MSSAStep a (install u cs) (install w cs) := by
  unfold MSSAStep stepMSSA at ok ⊢
  split at ok <;> try contradiction
  rename_i run
  rw [show (install u cs).status = .running from run]
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [MSSACore.transition, show (install u cs).expr = u.expr from rfl] at h ⊢
  split at h
  · rename_i exp
    obtain ⟨⟨_,_⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    have replay := instruction hi (cs := cs) (fun used => same ⟨_,_,exp,used⟩)
    exact Option.map_eq_some_iff.mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,replay,rfl⟩,rfl⟩
  · obtain ⟨_,hc,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    exact Option.map_eq_some_iff.mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,control hc cs,rfl⟩,rfl⟩

end Replay
end LambekX86Proof.Flat.Stitch
