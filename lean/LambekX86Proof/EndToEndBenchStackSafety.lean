import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench.Stack
open LambekSpec RawMachine

-- The two pushes can overflow for some placement choices. Instead of
-- ruling that out, characterize the observable results of the straight-line
-- optimized program and exhibit a source execution for its sole return.
private def Result (s : RawState) : Prop :=
  s.ioLog = [] ∧ (∀ v, s.status ≠ .exited v) ∧
    ∀ vs, s.status = .halted vs → vs = [.word 0]

private def Safe (s : RawState) : Prop :=
  ∀ rt limit cs, Result (runRaw stack_align32Opt rt zeroMmio noRawExtern limit cs s)

private theorem terminal {s : RawState} (ok : Result s) (done : s.status ≠ .running) : Safe s := by
  intro rt limit cs
  cases cs with
  | nil => exact ok
  | cons => rw [runRaw]; split <;> first | contradiction | exact ok

private def Live (s : RawState) := s.status = .running ∧ s.ioLog = [] ∧ s.callStack = []

private theorem next {s : RawState} (live : Live s)
    (step : ∀ rt limit c y, transition stack_align32Opt rt zeroMmio noRawExtern limit c s =
        some y → Safe y) : Safe s := by
  intro rt limit cs
  cases cs with
  | nil => simp [Result,runRaw,live.1,live.2.1]
  | cons c cs =>
    rw [runRaw,live.1]
    simp only [stepRaw,live.1]
    cases h : transition stack_align32Opt rt zeroMmio noRawExtern limit c s with
    | none => simp [Result,live.2.1]
    | some y => exact step rt limit c y h rt limit cs

private theorem instruction {s : RawState} {i e} (live : Live s) (pc : s.expr = .step i e)
    (step : ∀ (t : RawFuncTypes) (limit : Nat) (c : RawChoice) (y : RawState),
      (match i with
       | .pure op args d => (evalPure stack_align32Opt.wordWidth t s op args).map (put s d)
       | .mem op => memory stack_align32Opt t limit c s op
       | _ => none) = some y → Safe {y with expr := e})
    (kind : match i with | .pure .. | .mem .. => True | _ => False) : Safe s := by
  apply next live
  intro rt limit c y go
  unfold transition at go
  rw [pc] at go
  cases i <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
    obtain ⟨t,_,z,hit,rfl⟩ := go
    exact step t limit c z hit

private theorem returned {s : RawState} (live : Live s) (pc : s.expr = .ret [8] [] {})
    (reg : s.regs.find? 8 = some (.word 0)) : Safe s := by
  apply next live
  intro rt limit c y go
  simp only [transition,pc,resume,live.2.2,values,List.mapM_cons,List.mapM_nil,reg,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
  obtain ⟨_,_,_,⟨_,rfl,_,rfl,rfl⟩,_,_,rfl⟩ := go
  exact terminal (by simp [Result,live.2.1]) (by simp)

private theorem pop {s : RawState} {r a b d k e} (live : Live s)
    (pc : s.expr = .step (.mem (.popStack r a b d k)) e)
    (cont : ∀ z : RawState, Live z → z.expr = e → z.regs = s.regs → Safe z) : Safe s := by
  refine instruction live pc ?_ trivial
  intro t limit c y go
  change release s r true = some y at go
  simp only [release, Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Bool.not_true, Bool.false_eq_true, ite_false] at go
  obtain ⟨⟨l,off⟩,_,go⟩ := go
  cases off <;> try contradiction
  simp only [Option.bind_eq_some_iff] at go
  obtain ⟨_,_,_,_,_,_,go⟩ := go
  split at go <;> try contradiction
  simp only [Option.bind_eq_some_iff] at go
  obtain ⟨_,_,go⟩ := go
  cases go
  exact cont _ live rfl rfl

private theorem masked (w : IntWidth) (a : Nat) (aligned : a % 32 = 0) :
    evalAluOp .and w (UInt64.ofNat a) 31 = 0 := by
  have zero : ((UInt64.ofNat a).toNat % (256 ^ w.byteWidth)) &&& 31 = 0 := by
    rw [show 31 = 2 ^ 5 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    change (a % 18446744073709551616 % (256 ^ w.byteWidth)) % 32 = 0
    cases w <;> simp only [IntWidth.byteWidth] <;> omega
  unfold evalAluOp
  dsimp only
  rw [show (31 : UInt64).toNat % (256 ^ w.byteWidth) = 31 by cases w <;> decide, zero]
  simp

private theorem pureStep {s : RawState} {op rs d e} (live : Live s)
    (pc : s.expr = .step (.pure op rs d) e)
    (cont : ∀ t v, evalPure .w64 t s op rs = some v →
      ∀ z : RawState, Live z → z.expr = e → z.heap = s.heap →
        z.regs = s.regs.insert d v → Safe z) : Safe s := by
  refine instruction live pc ?_ trivial
  intro t limit c y go
  obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp go
  exact cont t v h _ live rfl rfl rfl

private theorem pushStep {s : RawState} {n a cell lo hi stk len r al top out frame mem e}
    (live : Live s) (pc : s.expr =
      .step (.mem (.pushStack n a cell lo hi stk len r al top out frame mem)) e)
    (cont : ∀ z : RawState, Live z → z.expr = e →
      ∀ base, base % a = 0 → addrNat z r = some base → Safe z)
    (different : r ≠ al) : Safe s := by
  refine instruction live pc ?_ trivial
  intro t limit c y go
  change push _ s limit c n a len r al = some y at go
  unfold push at go
  dsimp only at go
  split at go
  · cases go
    exact terminal (by simp [Result,live.2.1]) (by simp)
  simp only [allocate,RawMachine.bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at go
  obtain ⟨_,⟨⟨l,h⟩,alloc,regs,bound,rfl⟩,rfl⟩ := go
  have found := (RawHeap.alloc_fresh alloc).2.2.2
  unfold RawHeap.allocBlock at alloc
  split at alloc <;> try contradiction
  rename_i fields
  simp only [bindVals,Option.some.injEq] at bound
  subst regs
  refine cont _ live rfl _ fields.2.2.2.1 ?_
  simp [addrNat,ptr,SortedMap.find?_insert_ne _ _ different,SortedMap.find?_insert_same,found,guard]

private theorem program {s : RawState} (live : Live s)
    (pc : s.expr = (stack_align32Opt.funcs.head (by decide)).body) : Safe s := by
  simp only [stack_align32Opt,List.head_cons] at pc
  refine pushStep live pc ?_ (by decide)
  intro x hx ex _ _ _
  refine pushStep hx ex ?_ (by decide)
  intro a ha ea base align ptr4
  apply pureStep ha ea
  intro _ v hv b hb eb heapB regsB
  cases hv
  apply pureStep hb eb
  intro _ v hv c hc ec _ regsC
  have addr4 : addrNat b 4 = some base := by
    simpa [addrNat,ptr,heapB,regsB,SortedMap.find?_insert_ne _ _ (by decide : (4 : Nat) ≠ 6)]
      using ptr4
  simp only [evalPure,addr,addr4,Option.map_some,Option.some.injEq] at hv
  subst v
  apply pureStep hc ec
  intro t v hv d hd ed _ regsD
  simp only [evalPure,word,regsC,regsB,SortedMap.find?_insert_same,
    SortedMap.find?_insert_ne _ _ (by decide : (6 : Nat) ≠ 7),
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hv
  obtain ⟨ty,_,hv⟩ := hv
  split at hv <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hv
  obtain ⟨_,⟨_,rfl,hx⟩,_,⟨_,rfl,hy⟩,rfl⟩ := hv
  cases hx
  cases hy
  apply pop hd ed
  intro f hf ef regsF
  apply pop hf ef
  intro g hg eg regsG
  apply returned hg eg
  rw [regsG,regsF,regsD,SortedMap.find?_insert_same]
  change some (RawVal.word (evalAluOp .and _ (UInt64.ofNat base) 31)) = _
  rw [masked _ _ align]

private theorem result {s} (reach : RawReachable stack_align32Opt s) : Result s := by
  obtain ⟨rt,r,limit,cs,⟨_,_,_,code,addr,_,init⟩,rfl,_,_⟩ := reach
  simp only [initRawState,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at init
  obtain ⟨_,_,f,get,_,_,_,_,rfl⟩ := init
  have lookup : stack_align32Opt.lookupFunc? stack_align32Opt.main =
      some (stack_align32Opt.funcs.head (by decide)) := by decide +kernel
  rw [lookup] at get
  cases get
  exact program ⟨rfl,rfl,rfl⟩ rfl rt limit cs

private def code : List (FuncId × PhysAddr) := [(0, 256)]

private theorem getSome {α : Type} {x : Option α} (d : α) (h : x.isSome = true) :
    x = some (x.getD d) := by cases x <;> first | rfl | contradiction

private def initial : RawState :=
  (initRawState stack_align32 [] code 4096).getD
    {heap := {}, funcId := 0, nextAddr := 0, expr := .ret [] [] {}}

private def types := (RawProgTypes.build stack_align32).getD Verify.Table.nil

private def finalState :=
  runRaw stack_align32 types zeroMmio noRawExtern 4096 (List.replicate 9 {}) initial

private theorem outcome : RawRunOutcome stack_align32 [] 0 := by
  have start : RawStart stack_align32 types initial := by
    refine ⟨by constructor <;> decide +kernel,rfl,?_,code,4096,?_,?_⟩
    · exact getSome _ (by decide +kernel)
    · refine ⟨by decide,by decide,?_,?_⟩
      · intro x mem
        obtain rfl := List.mem_singleton.mp mem
        decide +kernel
      · intro f mem
        simp only [stack_align32,List.mem_singleton] at mem
        subst f
        exact ⟨256,rfl⟩
    · exact getSome _ (by decide +kernel)
  refine ⟨finalState,⟨types,initial,4096,List.replicate 9 {},start,rfl,?_,?_⟩,
    ?_,0,rfl,.inr ⟨[],?_⟩⟩ <;> decide +kernel

theorem transfer {tr status} (ok : MatchesOrResourceAbort stack_align32Opt tr status) :
    MatchesOrResourceAbort stack_align32 tr status := by
  rcases ok with ⟨io,k,⟨s,reach,log,v,lo,out⟩,trace,outBytes,exit⟩ | ⟨abort,s,reach,pre⟩
  · obtain ⟨silent,noExit,ret⟩ := result reach
    rcases out with ex | ⟨rest,h⟩
    · exact False.elim (noExit v ex)
    cases ret _ h
    exact .inl ⟨[],0,outcome,trace,by rw [← log,silent] at outBytes; exact outBytes,
      by rw [← lo] at exit; exact exit⟩
  · obtain ⟨r,path,silent,_⟩ := outcome
    exact .inr ⟨abort,r,path,by rw [silent,← (result reach).1]; exact pre⟩

end LambekX86Proof.EndToEndBench.Stack
