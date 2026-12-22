import LambekX86Proof.ValFlatPreserveFunction

/-! A reachable expression belongs to the current source function. Keep
the same fact for every continuation, including loop targets captured
when a join was defined. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

theorem nested {e b body : MSSAExpr} (part : Inside e b) (whole : Inside b body) :
    Inside e body := by
  induction whole with
  | here => exact part
  | step _ ih => exact .step ih
  | call _ ih => exact .call ih
  | join _ ih => exact .join ih
  | loop _ ih => exact .loop ih
  | jpLeft _ ih => exact .jpLeft ih
  | jpRight _ ih => exact .jpRight ih
  | spawnLeft _ ih => exact .spawnLeft ih
  | spawnRight _ ih => exact .spawnRight ih
  | arm mem _ ih => exact .arm mem ih

def LoopIn (fn : MSSAFunc) (back : MSSALoop) : Prop :=
  ∀ target, back = some target → Inside target.2 fn.body

structure LocalIn (fn : MSSAFunc) (e : MSSAExpr) (js : MSSAJoins) (back : MSSALoop) : Prop where
  here : Inside e fn.body
  joins : ∀ j dst loop, js.find? j = some (dst,loop) →
    Inside dst.2 fn.body ∧ LoopIn fn loop
  loop : LoopIn fn back

def CallerIn (m : MSSAProg) (frame : MSSAFrame) : Prop :=
  ∃ fn ∈ m.funcs, fn.id = frame.funcId ∧ LocalIn fn frame.nextExpr frame.joins frame.loopTarget

structure Located (m : MSSAProg) (s : MSSACore) : Prop where
  current : ∃ fn ∈ m.funcs, fn.id = s.funcId ∧ LocalIn fn s.expr s.joins s.loopTarget
  stack : ∀ f ∈ s.callStack, CallerIn m f
  caps : s.caps = fun _ => false

variable {m : MSSAProg} {s t : MSSACore} {a : MSSAMachine}

theorem LocalIn.start (fn : MSSAFunc) : LocalIn fn fn.body .empty none :=
  ⟨.here,by intros; contradiction,by intro _ h; contradiction⟩

namespace Located

theorem initial {view l base} {u : MSSAState} (init : Initial view l m base u) :
    Located m u.toMSSACore := by
  obtain ⟨_,ok⟩ := init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,fn,found,_,_,_,_,rfl⟩ := ok
  exact ⟨⟨fn,List.mem_of_find?_eq_some found,rfl,.start _⟩,by simp,rfl⟩

private theorem enter {k xs} (ok : s.enter m k xs = some t)
    (stack : ∀ f ∈ s.callStack, CallerIn m f) (caps : s.caps = fun _ => false) :
    Located m t := by
  cases k <;> simp only [MSSACore.enter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    at ok <;> try contradiction
  all_goals
    repeat (apply Exists.elim ok; clear ok; intro _ ok; obtain ⟨found,ok⟩ := ok)
    cases ok
    refine ⟨?_,stack,caps⟩
    rename_i fn hit _ _ _
    have check := List.find?_some hit
    exact ⟨fn,List.mem_of_find?_eq_some hit,eq_of_beq check,.start _⟩


private theorem jump {dst xs} {fn : MSSAFunc} (ok : s.jump dst xs = some t)
    (member : fn ∈ m.funcs) (id : fn.id = s.funcId)
    (site : LocalIn fn dst.2 s.joins s.loopTarget)
    (stack : ∀ f ∈ s.callStack, CallerIn m f) (caps : s.caps = fun _ => false) :
    Located m t := by
  simp only [MSSACore.jump,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact ⟨⟨_,member,id,site⟩,stack,caps⟩

private theorem resume {xs} (cur : Located m s) (ok : s.resume xs = some t) : Located m t := by
  simp only [MSSACore.resume,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj h
    exact ⟨cur.current,cur.stack,cur.caps⟩
  rename_i f fs eq
  have st := cur.stack
  rw [eq] at st
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact ⟨st f (.head _),fun x hx => st x (.tail _ hx),cur.caps⟩

private theorem arm {es : List MSSAExpr} {n : Nat} {e : MSSAExpr}
    (hit : listGet es n = some e) : e ∈ es := by
  induction es generalizing n with
  | nil => contradiction
  | cons x es ih =>
    cases n with
    | zero => cases hit; exact .head _
    | succ n => exact .tail _ (ih (n := n) hit)

theorem control (cur : Located a.prog s) (ok : s.control a = some t) : Located a.prog t := by
  obtain ⟨fn,mem,id,site⟩ := cur.current
  have sub := site.here
  unfold MSSACore.control at ok
  split at ok <;> try contradiction
  case h_1 =>
    rename_i expr
    rw [expr] at sub
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · cases ok; exact ⟨cur.current,cur.stack,cur.caps⟩
    refine enter ok ?_ cur.caps
    intro f h
    rcases List.mem_cons.mp h with rfl|later
    · exact ⟨fn,mem,id,nested (.call .here) sub,site.joins,site.loop⟩
    exact cur.stack _ later
  case h_2 =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact enter ok cur.stack cur.caps
  case h_3 =>
    rename_i j ps body cont expr
    cases ok
    rw [expr] at sub
    refine ⟨⟨fn,mem,id,nested (.jpRight .here) sub,?_,site.loop⟩,cur.stack,cur.caps⟩
    intro k dst back hit
    by_cases same : k = j
    · subst k
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact ⟨nested (.jpLeft .here) sub,site.loop⟩
    rw [SortedMap.find?_insert_ne _ _ same] at hit
    exact site.joins _ _ _ hit
  case h_4 =>
    obtain ⟨⟨_,_⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨body,loop⟩ := site.joins _ _ _ hit
    exact jump ok mem id ⟨body,site.joins,loop⟩ cur.stack cur.caps
  case h_5 =>
    rename_i expr
    rw [expr] at sub
    have body := nested (.loop .here) sub
    exact jump ok mem id ⟨body,site.joins,by rintro _ h; cases h; exact body⟩ cur.stack cur.caps
  case h_6 =>
    obtain ⟨_,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact jump ok mem id ⟨site.loop _ hit,site.joins,site.loop⟩ cur.stack cur.caps
  case h_7 =>
    rename_i expr
    rw [expr] at sub
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,_,hit,rfl⟩ := ok
    exact ⟨⟨fn,mem,id,nested (.arm (arm hit) .here) sub,site.joins,site.loop⟩,cur.stack,cur.caps⟩
  case h_8 => exact resume cur ok
  all_goals
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    repeat obtain ⟨_,_,ok⟩ := ok
    exact ⟨cur.current,cur.stack,cur.caps⟩

end Located
end LambekX86Proof.Flat.Stitch
