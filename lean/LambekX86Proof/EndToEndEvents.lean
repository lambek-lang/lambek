import LambekX86Proof.EndToEndEntry

/-! Relate the optimizer's interleaved observations to the two logs in
the Solo projection. Only a return can halt, and only a stack operation
or an explicit trap can trap. -/
namespace LambekX86Proof.Bridge
open LambekSpec LambekSpec.Passes Conc

def ios : ObsTrace → List UInt64 := List.filterMap fun
  | .io v => some v
  | _ => none

def mmios : ObsTrace → List MmioEvent := List.filterMap fun
  | .mmio v => some v
  | _ => none

structure Logs (s u : ConcState) (ev : ConcAction) : Prop where
  io : u.heap.ioLog.map Prod.snd = s.heap.ioLog.map Prod.snd ++ ios (observeAction ev)
  mmio : u.heap.mmioLog.map Prod.snd = s.heap.mmioLog.map Prod.snd ++ mmios (observeAction ev)

private structure Ordinary (s : ConcState) (z : Change) : Prop where
  logs : Logs s z.1 z.2.2
  status : z.1.status = s.status
  event : z.2.2 ≠ .stackOverflow

private def Post {α : Type} (P : α → Prop) (o : Option α) := ∀ v, o = some v → P v
private theorem bindPost {α β} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (h : ∀ x, Post Q (f x)) : Post Q (o >>= f) := by
  intro v eq
  obtain ⟨_,_,e⟩ := option_bind_some eq
  exact h _ _ e

private theorem retPost {α} {P : α → Prop} {a} (h : P a) : Post P (some a) :=
  fun _ e => Option.some.inj e ▸ h

private theorem failPost {α} {P : α → Prop} : Post P none := fun _ h => nomatch h

local macro "readArg" : tactic => `(tactic| (refine bindPost ?_; intro))
local macro "quietStep" : tactic => `(tactic|
  exact retPost ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro h; cases h⟩)

variable {s : ConcState} {t : ThreadState} {p : Prog} {ft : FuncTypes}
  {c : SchedChoice} {lim : Nat}

private theorem allocated {ww a n k l r d b} :
    Post (Ordinary s) (allocate ww s t a n k l r d b) := by
  unfold allocate ViewHeap.allocBlock
  intro z h
  obtain ⟨_,map,h⟩ := option_bind_some h
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp map
  cases h
  exact ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro e; cases e⟩

private theorem released {r b} : Post (Ordinary s) (free s t r b) := by
  unfold free
  refine bindPost ?_; rintro ⟨l,_|_⟩
  · readArg; readArg
    intro z eq
    obtain ⟨_,map,h⟩ := option_bind_some eq
    clear eq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp map
    revert z
    change Post (Ordinary s) _
    split
    · quietStep
    split
    · readArg; quietStep
    exact failPost
  exact failPost

private theorem stored {r d bs} : Post (Ordinary s) (store s t r d bs) := by
  unfold store
  refine bindPost ?_; rintro ⟨_,_⟩ z h
  obtain ⟨_,map,h⟩ := option_bind_some h
  unfold ViewHeap.writeOrdinary? at map
  split at map <;> try contradiction
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp map
  cases h
  exact ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro e; cases e⟩

private theorem loaded {r ds} : Post (Ordinary s) (load p.wordWidth ft s t r ds) := by
  unfold load
  readArg
  split <;> try exact failPost
  refine bindPost ?_; rintro ⟨_,_⟩
  iterate 4 readArg
  quietStep

private theorem matching {tid r specs} :
    Post (fun z => Ordinary s z.2) (matchArm p ft s t tid r specs) := by
  unfold matchArm
  readArg; split <;> try exact failPost
  readArg; readArg
  refine bindPost ?_; rintro ⟨_,_⟩
  iterate 3 readArg
  dsimp only
  split <;> try exact failPost
  all_goals repeat first | quietStep | readArg

private theorem branching (op : NarrowCond) :
    Post (fun z => Ordinary s z.2) (narrow p ft c s t op) := by
  cases op <;> unfold narrow <;> dsimp only
  case brMatch => exact matching
  case brSpawn =>
    split
    · quietStep
    intro v h
    obtain ⟨_,run,e⟩ := option_bind_some h
    unfold spawn at run
    iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; cases e
    exact ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro e; cases e⟩
  case brAllocCell =>
    readArg; split
    · quietStep
    readArg; split
    · rename_i run; exact retPost (allocated _ run)
    quietStep
  all_goals
    repeat' first | quietStep | readArg | split | exact failPost

structure Facts (s : ConcState) (t : ThreadState) (u : ConcState) (ev : ConcAction) : Prop where
  logs : Logs s u ev
  trapped : u.status = .trapped ↔ ev = .stackOverflow ∨ ∃ k, t.expr = .trap k
  halted : ∀ vs, u.status = .halted vs → ∃ rs ks w, t.expr = .ret rs ks w ∧
    t.callStack = [] ∧ rs.mapM t.regs.find? = some vs

private theorem ordinaryFacts {z : Change} (run : s.status = .running)
    (plain : ∀ k, t.expr ≠ .trap k) (h : Ordinary s z) : Facts s t z.1 z.2.2 := by
  refine ⟨h.logs,⟨?_,?_⟩,?_⟩
  · intro bad; cases (h.status.trans run).symm.trans bad
  · rintro (e|⟨_,e⟩)
    · exact (h.event e).elim
    exact (plain _ e).elim
  intro _ e; cases (h.status.trans run).symm.trans e

private theorem overflowFacts : Facts s t {s with status := .trapped} .stackOverflow :=
  ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,
    ⟨fun _ => .inl rfl,fun _ => rfl⟩,fun _ e => nomatch e⟩

private theorem memoryFacts (op : MemOp) (run : s.status = .running)
    (plain : ∀ k, t.expr ≠ .trap k) {actor} :
    Post (fun z => Facts s t z.1 z.2.2) (memory p ft lim c s actor op) := by
  suffices Post (fun z => Ordinary s z ∨ z = overflow s actor) (memory p ft lim c s actor op) by
    intro z h
    rcases this z h with ok | rfl
    · exact ordinaryFacts run plain ok
    exact overflowFacts
  have normal {o} (h : Post (Ordinary s) o) : Post (fun z => Ordinary s z ∨ z = overflow s actor) o :=
    fun z e => .inl (h z e)
  cases op <;> unfold memory <;> dsimp only
  case pushStack =>
    split
    · exact retPost (.inr rfl)
    exact normal allocated
  all_goals
    apply normal
    repeat' first | exact loaded | exact stored | exact released | quietStep | readArg |
      exact failPost | split

private theorem instruction (i : Instr) {next} (run : s.status = .running)
    (pc : t.expr = .step i next) (safe : Solo.Safe t.expr) :
    Post (fun z => Facts s t z.1 z.2.2) (transition p ft zeroMmio noExtern lim s t c) := by
  have plain : ∀ k, t.expr ≠ .trap k := by intro k; rw [pc]; intro h; cases h
  rw [pc] at safe
  have no := safe.2
  unfold transition
  rw [pc]
  cases i <;> dsimp only
  case mem op => exact memoryFacts op run plain
  all_goals
    intro z eq
    apply ordinaryFacts run plain (z := z)
    revert z
  case pure => readArg; quietStep
  case ghost op =>
    change Post (Ordinary s) (ghost _ _ _ _ _)
    cases op <;> first | cases no | unfold ghost
    all_goals repeat first | quietStep | readArg
  case effect op =>
    change Post (Ordinary s) (effect _ _ _ _ _ _ _)
    cases op <;> first | cases no | unfold effect
    all_goals
      repeat readArg
      refine retPost ⟨⟨?_,?_⟩,rfl,by intro h; cases h⟩ <;>
        simp [ViewHeap.appendIo,ViewHeap.appendMmio,observeAction,ios,mmios]

private theorem transitionFacts (run : s.status = .running) (safe : Solo.Safe t.expr) :
    Post (fun z => Facts s t z.1 z.2.2) (transition p ft zeroMmio noExtern lim s t c) := by
  cases pc : t.expr with
  | step i n => exact instruction i run pc safe
  | trap k =>
    rw [transition,pc]
    exact retPost ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,
      ⟨fun _ => .inr ⟨_,pc⟩,fun _ => rfl⟩,fun _ e => nomatch e⟩
  | exit =>
    rw [transition,pc]; readArg
    refine retPost ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,?_,fun _ e => nomatch e⟩
    simp [pc]
  | ret rs ks w =>
    rw [transition,pc]
    intro z eq
    unfold resume at eq
    obtain ⟨_,_,eq⟩ := option_bind_some eq
    obtain ⟨vs,read,eq⟩ := option_bind_some eq
    split at eq
    · rename_i stack
      cases eq
      refine ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,?_,?_⟩
      · simp [pc]; split <;> simp
      intro xs h
      dsimp only at h
      split at h <;> cases h
      exact ⟨_,_,_,pc,stack,read⟩
    obtain ⟨_,_,eq⟩ := option_bind_some eq
    cases eq
    exact ordinaryFacts run (by simp [pc])
      ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro e; cases e⟩
  | call =>
    rw [transition,pc]
    unfold call
    dsimp only
    split
    · exact retPost overflowFacts
    split
    · readArg; readArg; split
      · exact retPost overflowFacts
      readArg; exact failPost
    readArg
    exact retPost (ordinaryFacts run (by simp [pc])
      ⟨⟨(List.append_nil _).symm,(List.append_nil _).symm⟩,rfl,by intro e; cases e⟩)
  | branch cond es =>
    rw [transition,pc]
    intro z h
    obtain ⟨⟨_,_,_,_⟩,test,h⟩ := option_bind_some h
    obtain ⟨_,_,eq⟩ := option_bind_some h
    cases eq
    obtain ⟨logs,status,ne⟩ := branching cond _ test
    exact ordinaryFacts run (by simp [pc]) ⟨logs,status,ne⟩
  | _ =>
    rw [transition,pc]
    intro z h
    apply ordinaryFacts run (by simp [pc]) (z := z)
    revert z
    all_goals try unfold jump
    all_goals repeat first | quietStep | readArg

theorem facts {ct u ev} (solo : SoloState p s) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? 0 = some t)
    (go : stepConc p ct zeroMmio noExtern lim s c = .ok u ev) : Facts s t u ev.action := by
  obtain ⟨_,hit,_,safe⟩ := solo.thread
  cases hit.symm.trans get
  unfold stepConc at go
  rw [solo.unique_tid ad,get,ad.1] at go
  dsimp only at go
  repeat split at go <;> try contradiction
  rename_i tr
  cases go
  obtain ⟨logs,trap,halt⟩ := transitionFacts ad.1 safe _ tr
  exact ⟨⟨logs.io,logs.mmio⟩,trap,halt⟩

end LambekX86Proof.Bridge
