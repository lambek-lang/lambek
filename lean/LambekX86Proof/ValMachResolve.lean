import LambekX86Proof.ValMachPayload

/-! Project a successful concrete call to the raw argument vector. Closure
calls have two extra formal parameters, of which only self occupies a port. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.SoundnessControl

variable {p : Prog} {s : ConcState} {t : ThreadState} {f : Func} {xs : List VReg}
  {vs : List RawVal} {k : CallTarget} {rs : RegEnv} {r : RawState}

inductive Route (p : Prog) (r : RawState) (args : List RawVal) :
    CallTarget → FuncId → List RawVal → Prop where
  | direct {id} : Route p r args (.direct id) id args
  | indirect {id x w} : r.regs.find? x = some (.word w) → RawMachine.codeId r.heap w = some id →
      Route p r args (.indirect x) id args
  | closure {id x l off bs w} : r.regs.find? x = some (.ptr l off) →
      r.heap.readBytes l off p.wordWidth.byteWidth = some bs →
      decodeWidth p.wordWidth.intWidth bs = some w → RawMachine.codeId r.heap w = some id →
      Route p r args (.closure x) id (.ptr l off :: .zeroSlot :: args)

structure Landing (p : Prog) (r : RawState) (k : CallTarget) (xs : List VReg)
    (f : Func) (rs : RegEnv) : Prop where
  lookup : p.lookupFunc? f.id = some f
  args : ∃ args vs, RawMachine.values r xs = some args ∧ Route p r args k f.id vs ∧
    RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some rs

theorem Landing.enter (ok : Landing p r k xs f rs) {stack used} {args}
    (read : RawMachine.values r xs = some args) :
    RawMachine.enter p {r with stackUsed := used,callStack := stack} k args =
      some {r with stackUsed := used,callStack := stack,funcId := f.id,expr := f.body,
                   regs := rs,joins := .empty,joinLoops := .empty,loopTarget := none,hwStack := []} := by
  obtain ⟨_,_,values,path,bind⟩ := ok.args
  rw [read] at values
  cases values
  cases path with
  | direct => rw [RawMachine.enter]; simp only [Option.bind_eq_bind,Option.bind_some,ok.lookup,bind]; rfl
  | indirect hit addr =>
    rw [RawMachine.enter,RawMachine.word]
    simp only [hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def,addr,ok.lookup,bind]
  | closure hit load decode addr =>
    rw [RawMachine.enter,RawMachine.ptr]
    simp only [hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def,load,decode,addr,ok.lookup,bind]

private theorem rawWrites {regs : RegEnv} (len : xs.length = vs.length) :
    RawMachine.bindVals regs xs vs = some (Output.writes regs xs vs) := by
  induction xs generalizing regs vs with
  | nil => cases vs <;> first | rfl | cases len
  | cons x xs ih =>
    cases vs with
    | nil => cases len
    | cons v vs => exact ih (regs := regs.insert x v) (Nat.succ.inj len)

private theorem startRegs {tid u} (ok : Conc.startThread tid f vs = some u) :
    u.funcId = f.id ∧ RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some u.regs := by
  have act := ok
  unfold Conc.startThread ThreadState.bindVals at act
  obtain ⟨_,g,_⟩ := option_bind_some act
  have len := Nat.beq_eq.mp (guarded g)
  unfold Conc.startThread at ok
  dsimp only at ok
  rw [Output.bindVals _ len] at ok
  cases ok
  exact ⟨rfl,rawWrites len⟩

private theorem found {id y} (hit : p.lookupFunc? id = some y) (eq : y.id = f.id)
    (lookup : p.lookupFunc? f.id = some f) : id = f.id ∧ y = f := by
  have same := (Nat.beq_eq.mp (List.find?_some (p := fun g : Func => g.id == id) hit)).symm.trans eq
  rw [same,lookup] at hit
  exact ⟨same,(Option.some.inj hit).symm⟩

theorem landing {d zs} (live : Solo.Live p s t)
    (lookup : p.lookupFunc? f.id = some f)
    (ok : Conc.enter p s.heap t k xs = some (Entry.entered t f zs d)) :
    Landing p (Solo.project s t t.expr) k xs f (Entry.entered t f zs d).regs := by
  refine ⟨lookup,?_⟩
  cases k with
  | extern => cases ok
  | direct id =>
    rw [Conc.enter] at ok
    obtain ⟨_,head,ok⟩ := option_bind_some ok
    cases head
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨args,read,ok⟩ := option_bind_some ok
    obtain ⟨_,pair,ok⟩ := option_bind_some ok
    cases pair
    obtain ⟨_,start,ok⟩ := option_bind_some ok
    obtain ⟨idEq,bind⟩ := startRegs start
    have eq := congrArg ThreadState.funcId (Option.some.inj ok)
    have regs := congrArg (fun u => some (ThreadState.regs u)) (Option.some.inj ok)
    obtain ⟨rfl,rfl⟩ := found get (idEq.symm.trans eq) lookup
    exact ⟨args,args,read,.direct,bind.trans regs⟩
  | indirect x =>
    rw [Conc.enter] at ok
    obtain ⟨w,word,ok⟩ := option_bind_some ok
    obtain ⟨id,addr,ok⟩ := option_bind_some ok
    obtain ⟨_,head,ok⟩ := option_bind_some ok
    cases head
    obtain ⟨v,hit,word⟩ := option_bind_some word
    cases v <;> try contradiction
    cases word
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨args,read,ok⟩ := option_bind_some ok
    obtain ⟨_,pair,ok⟩ := option_bind_some ok
    cases pair
    obtain ⟨_,start,ok⟩ := option_bind_some ok
    obtain ⟨idEq,bind⟩ := startRegs start
    have eq := congrArg ThreadState.funcId (Option.some.inj ok)
    have regs := congrArg (fun u => some (ThreadState.regs u)) (Option.some.inj ok)
    obtain ⟨rfl,rfl⟩ := found get (idEq.symm.trans eq) lookup
    exact ⟨args,args,read,.indirect hit addr,bind.trans regs⟩
  | closure x =>
    rw [Conc.enter] at ok
    obtain ⟨⟨l,o⟩,ptr,ok⟩ := option_bind_some ok
    obtain ⟨v,hit,ptr⟩ := option_bind_some ptr
    cases v <;> try contradiction
    cases ptr
    obtain ⟨bs,load,ok⟩ := option_bind_some ok
    rw [live.read] at load
    obtain ⟨w,decode,ok⟩ := option_bind_some ok
    obtain ⟨id,addr,ok⟩ := option_bind_some ok
    obtain ⟨_,head,ok⟩ := option_bind_some ok
    cases head
    obtain ⟨fn,get,ok⟩ := option_bind_some ok
    obtain ⟨args,read,ok⟩ := option_bind_some ok
    dsimp only at ok
    split at ok <;> try contradiction
    rw [hit] at ok
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at ok
    obtain ⟨_,start,ok⟩ := option_bind_some ok
    obtain ⟨idEq,bind⟩ := startRegs start
    have eq := congrArg ThreadState.funcId (Option.some.inj ok)
    have regs := congrArg (fun u => some (ThreadState.regs u)) (Option.some.inj ok)
    obtain ⟨rfl,rfl⟩ := found get (idEq.symm.trans eq) lookup
    exact ⟨args,_,read,.closure hit load decode addr,bind.trans regs⟩

end LambekX86Proof.ValMach
