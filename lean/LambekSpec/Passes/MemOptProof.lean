import LambekSpec.ConcDRF
import LambekSpec.Passes.MemOptConc
import LambekSpec.Passes.StructOptProof

/-!
# Concurrent memory optimization

The optimizer proposes a body for each function. Replay checks source and
destination together, with one symbolic register valuation for both threads.
The source snapshot supplies a typed ghost history. Immutable byte facts
survive every transition. A pending exclusive write survives interference
from other threads and must recover ownership at each local step.

The step index counts target choices. A removed source instruction takes
a finite prefix of source steps without consuming a target choice. Calls
quantify over all later snapshots and all smaller indices. Verification
of both programs supplies safety and the proof reflects stack overflow.
-/

namespace LambekSpec.Passes.MemOptConc
open Conc

/-- Neither the initialization map nor slot provenance can contribute to
a register dependency in an execution starting at the program entry. -/
structure EmptyGhosts (h : ViewHeap) : Prop where
  init : h.sliceInit = .empty
  origins : ∀ k, h.fieldOrigins.find? k = none

variable {ww : WordWidth}
variable {p : Prog} {ts : ProgTypes} {s z : ConcState} {t u : ThreadState} {ft : FuncTypes}
  {mm : MmioOracle} {ext : ExternOracle} {lim : Nat} {c : SchedChoice} {ev : ConcEvent}

namespace EmptyGhosts

theorem initial {args code start caps} (run : initConcState p args code start caps = some s) :
    EmptyGhosts s.heap := by
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,heap,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.initStatic at heap
  unfold Option.map at heap; split at heap <;> cases heap
  exact ⟨rfl,fun _ => rfl⟩

theorem erase {h : ViewHeap} (eg : EmptyGhosts h) (l o n : Nat) :
    EmptyGhosts {h with fieldOrigins := h.fieldOrigins.eraseRange l o n} := by
  refine ⟨eg.init,?_⟩
  rintro ⟨k,i⟩
  change (h.fieldOrigins.eraseRange l o n).lookupSlot .w32 k i 0 = none
  by_cases inside : k = l ∧ o ≤ i ∧ i < o+n
  · obtain ⟨rfl,lo,hi⟩ := inside
    exact FieldOriginMap.lookup_eraseRange_in .w32 _ _ _ _ lo hi
  rw [FieldOriginMap.lookup_eraseRange_out]
  · exact eg.origins _
  intro j hj eq
  cases eq
  exact inside ⟨rfl,Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩

private def Post {α : Type} (P : α → Prop) (o : Option α) := ∀ v, o = some v → P v
private theorem Post.bind {α β} {P : α → Prop} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (h : Post P o) (k : ∀ a, P a → Post Q (f a)) : Post Q (o >>= f) := by
  intro b hit
  obtain ⟨a,get,run⟩ := option_bind_some hit
  exact k a (h a get) b run

private theorem Post.any {α β} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (k : ∀ a, Post Q (f a)) : Post Q (o >>= f) :=
  Post.bind (P := fun _ => True) (fun _ _ => trivial) (fun a _ => k a)

private theorem Post.ret {α} {P : α → Prop} {a} (h : P a) : Post P (some a) :=
  fun _ e => Option.some.inj e ▸ h

private theorem Post.fail {α} {P : α → Prop} : Post P none := fun _ e => nomatch e
local macro "argK" : tactic => `(tactic| (refine Post.any ?_; intro))
local macro "matchK" : tactic => `(tactic| (split <;> try exact Post.fail))

private abbrev Clean (s : ConcState) (ch : Change) := EmptyGhosts ch.1.heap ∧ ch.1.caps = s.caps

private theorem storeClean {r d bs} (eg : EmptyGhosts s.heap) :
    Post (Clean s) (store s t r d bs) := by
  intro out run
  obtain ⟨⟨l,o⟩,_,run⟩ := option_bind_some run
  obtain ⟨⟨h,m⟩,wr,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.writeOrdinary? at wr
  split at wr <;> try contradiction
  unfold ViewHeap.writeOrdinary at wr
  unfold Option.map at wr; split at wr <;> cases wr
  exact ⟨⟨eg.init,(eg.erase l (o+d) bs.length).origins⟩,rfl⟩

private theorem allocated {addr n a len ptr al st} (eg : EmptyGhosts s.heap) :
    Post (Clean s) (allocate ww s t addr n a len ptr al st) := by
  intro out run
  obtain ⟨⟨l,h⟩,ha,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.allocBlock at ha
  generalize s.heap.raw.allocBlock ww addr n a st = raw at ha
  cases raw with
  | none => cases ha
  | some x => cases x; cases ha; exact ⟨⟨eg.init,eg.origins⟩,rfl⟩

private theorem freed {r st} (eg : EmptyGhosts s.heap) :
    Post (Clean s) (free s t r st) := by
  argK; matchK; argK; argK
  intro out run
  obtain ⟨h,hf,run⟩ := option_bind_some run
  unfold ViewHeap.freeBlock at hf
  unfold Option.map at hf; split at hf <;> cases hf
  split at run
  · cases run; exact ⟨⟨eg.init,eg.origins⟩,rfl⟩
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact ⟨⟨eg.init,eg.origins⟩,rfl⟩

private theorem memoryClean (eg : EmptyGhosts s.heap) (op : MemOp) :
    Post (Clean s) (memory p ft lim c s t op) := by
  cases op <;> unfold memory
  case load | take => argK; matchK; (iterate 5 argK); exact Post.ret ⟨eg,rfl⟩
  case put | store => argK; matchK; argK; argK; exact storeClean eg
  case putTag => argK; dsimp; split
                 · exact Post.ret ⟨eg,rfl⟩
                 · exact storeClean eg
  case pushStack => dsimp; split
                    · exact Post.ret ⟨eg,rfl⟩
                    · exact allocated eg
  case popStack | freeCell => exact freed eg
  all_goals repeat first | exact Post.ret ⟨eg,rfl⟩ | argK | matchK

private theorem ghostClean (eg : EmptyGhosts s.heap) (op : GhostOp) :
    Post (Clean s) (ghost ww ft s t op) := by
  cases op <;> unfold ghost
  case promoteAtomic =>
    argK; matchK; argK; argK; argK; matchK
    intro out run
    obtain ⟨⟨_,_,_⟩,ch,run⟩ := option_bind_some run
    cases run
    unfold ViewHeap.promoteAtomic at ch
    iterate 3 (split at ch <;> try contradiction)
    cases ch; exact ⟨⟨eg.init,eg.origins⟩,rfl⟩
  case demoteAtomic =>
    argK; matchK; argK
    intro out run
    obtain ⟨_,ch,run⟩ := option_bind_some run
    cases run
    unfold ViewHeap.demoteAtomic at ch
    unfold Option.map at ch; split at ch <;> cases ch
    exact ⟨⟨eg.init,eg.origins⟩,rfl⟩
  all_goals repeat first | exact Post.ret ⟨eg,rfl⟩ | argK

private theorem observeClean {r ord m ds vs} (eg : EmptyGhosts s.heap) :
    Post (fun ab => EmptyGhosts ab.1.heap ∧ ab.1.caps = s.caps) (observe s t r ord m ds vs) := by
  argK; cases ord <;> exact Post.ret ⟨⟨eg.init,eg.origins⟩,rfl⟩

private theorem mapResult {α β} {a : Option α} {f : α → β} {b} (h : a.map f = some b) :
    ∃ x, f x = b := by
  cases a with
  | none => cases h
  | some x => exact ⟨x,Option.some.inj h⟩

private theorem publishClean {r ord bs} (eg : EmptyGhosts s.heap) :
    Post (fun ab => EmptyGhosts ab.1.heap ∧ ab.1.caps = s.caps) (publish s t r ord bs) := by
  argK; argK; dsimp; matchK
  intro out run
  obtain ⟨⟨_,_⟩,wr,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.writeAtomic at wr
  split at wr <;> try contradiction
  obtain ⟨_,eq⟩ := mapResult wr; cases eq
  exact ⟨⟨eg.init,eg.origins⟩,rfl⟩

private theorem effectClean (eg : EmptyGhosts s.heap) (op : EffectOp) :
    Post (Clean s) (effect ww ft mm c s t op) := by
  cases op <;> unfold effect
  case atomicCas =>
    iterate 5 argK
    refine Post.bind (observeClean eg) ?_; rintro ⟨_,_⟩ h
    dsimp; split
    · exact Post.ret h
    argK; argK; argK
    refine Post.bind (publishClean h.1) ?_; rintro ⟨_,_,_⟩ k; exact Post.ret ⟨k.1,k.2.trans h.2⟩
  case atomicLoad =>
    argK; argK; refine Post.bind (observeClean eg) ?_; rintro ⟨_,_⟩ h; exact Post.ret h
  case atomicStore =>
    argK; argK; refine Post.bind (publishClean eg) ?_; rintro ⟨_,_,_⟩ h; exact Post.ret h
  case atomicRmw =>
    iterate 4 argK
    refine Post.bind (observeClean eg) ?_; rintro ⟨_,_⟩ h
    refine Post.bind (publishClean h.1) ?_; rintro ⟨_,_,_⟩ k; exact Post.ret ⟨k.1,k.2.trans h.2⟩
  case fence kind _ _ _ =>
    argK; argK; argK
    cases kind with
    | mem ord _ => cases ord <;> exact Post.ret ⟨⟨eg.init,eg.origins⟩,rfl⟩
    | _ => exact Post.ret ⟨eg,rfl⟩
  all_goals repeat first | exact Post.ret ⟨⟨eg.init,eg.origins⟩,rfl⟩ | argK

private theorem branchClean (eg : EmptyGhosts s.heap) (op : NarrowCond) :
    Post (fun a => Clean s a.2) (narrow p ft c s t op) := by
  cases op <;> unfold narrow <;> dsimp
  case brMatch _ _ _ _ specs =>
    argK; matchK; (iterate 6 argK)
    rename_i owner _ _ _ _ _ _ _ _
    cases owner <;> cases specs <;> try exact Post.fail
    all_goals repeat first | exact Post.ret ⟨eg,rfl⟩ | argK
  case brSpawn =>
    split
    · exact Post.ret ⟨eg,rfl⟩
    · refine Post.bind (P := Clean s) ?_ (fun _ h => Post.ret h)
      argK; argK; argK; exact Post.ret ⟨eg,rfl⟩
  case brAllocCell =>
    argK; split
    · exact Post.ret ⟨eg,rfl⟩
    argK
    split
    · rename_i h; exact Post.ret (allocated eg _ h)
    · exact Post.ret ⟨eg,rfl⟩
  all_goals repeat first | exact Post.ret ⟨eg,rfl⟩ | argK | matchK

theorem stepCaps (eg : EmptyGhosts s.heap) (wf : ConcStateWf p ts s) (frame : ExternFrame p ts ext)
    (ad : AdmissibleChoice p s c) (step : stepConc p ts mm ext lim s c = .ok z ev) :
    EmptyGhosts z.heap ∧ z.caps = s.caps := by
  obtain ⟨env,g,idx,valid⟩ := wf.model ad.1
  obtain ⟨t,get,_⟩ := ad.2
  obtain ⟨_,ft,act⟩ := SoundnessControl.selectGiven wf ad get idx valid
  rw [Simulation.enabled ad get act.ty] at step
  cases run : transition p ft mm ext lim s t c with
  | none => rw [run] at step; cases step
  | some ch =>
    rw [run] at step
    cases step
    suffices Post (Clean s) (transition p ft mm ext lim s t c) from this ch run
    unfold transition
    cases pc : t.expr with
    | step i next =>
      cases i with
      | mem op => exact memoryClean eg op
      | ghost op => exact ghostClean eg op
      | effect op => exact effectClean eg op
      | pure => argK; exact Post.ret ⟨eg,rfl⟩
    | branch k =>
      refine Post.bind (branchClean eg k) ?_
      rintro ⟨_,_,_,_⟩ h; argK; exact Post.ret h
    | call k rs cs ds es σ q next =>
      unfold call; dsimp
      split
      · exact Post.ret ⟨eg,rfl⟩
      split
      · intro out callRun
        obtain ⟨_,flag,callRun⟩ := option_bind_some callRun
        obtain ⟨_,_,callRun⟩ := option_bind_some callRun
        split at callRun
        · cases callRun; exact ⟨eg,rfl⟩
        obtain ⟨_,args,callRun⟩ := option_bind_some callRun
        obtain ⟨⟨_,_⟩,answer,callRun⟩ := option_bind_some callRun
        obtain ⟨_,_,callRun⟩ := option_bind_some callRun
        cases callRun
        obtain ⟨a,b,_⟩ := frame (SoundnessControl.passed flag) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          idx valid ad get pc args answer
        exact ⟨⟨a.trans eg.init,fun i => (congrArg (fun m : FieldOriginMap => m.find? i) b).trans (eg.origins i)⟩,rfl⟩
      argK; exact Post.ret ⟨eg,rfl⟩
    | ret => argK; argK; split
             · exact Post.ret ⟨eg,rfl⟩
             · argK; exact Post.ret ⟨eg,rfl⟩
    | _ => repeat first | exact Post.ret ⟨eg,rfl⟩ | argK

theorem step (eg : EmptyGhosts s.heap) (wf : ConcStateWf p ts s) (frame : ExternFrame p ts ext)
    (ad : AdmissibleChoice p s c) (step : stepConc p ts mm ext lim s c = .ok z ev) :
    EmptyGhosts z.heap := (eg.stepCaps wf frame ad step).1

theorem reached (eg : EmptyGhosts s.heap) (wf : ConcStateWf p ts s)
    (contract : ExternContract p ts ext) (frame : ExternFrame p ts ext)
    {cs} (legal : AdmissibleSchedule p ts mm ext lim s cs) :
    EmptyGhosts (runSteps p ts mm ext lim s cs).heap := by
  induction cs generalizing s with
  | nil => exact eg
  | cons c cs ih =>
    cases status : s.status with
    | running =>
      have ad := legal [] c cs rfl status
      obtain ⟨_,_,run,next⟩ := stepConc_sound (mmio := mm) (limit := lim) wf contract ad
      rw [runSteps,status,run]
      exact ih (eg.step wf frame ad run) next
        (Execution.tail (a := ⟨p,ts,mm,ext,lim⟩) ad run legal)
    | _ => rw [runSteps,status]; exact eg

theorem grounded {a : Execution} {args code start caps cs}
    (ground : a.Grounded s args code start caps) (legal : a.legal s cs) :
    ConcStateWf a.prog a.types (a.run s cs) ∧ EmptyGhosts (a.run s cs).heap :=
  ⟨ground.runSteps_wf cs legal,
    (initial ground.init).reached ground.wf ground.extContract ground.extFrame legal⟩

theorem loadOne (eg : EmptyGhosts s.heap) {r d v l off n bs ty owner lo hi}
    (tyR : ft.valTy r = some (.ptr ty owner lo hi)) (ptr : t.ptr r = some (l,off))
    (size : ty.byteSize? ww [] = some n)
    (bytes : s.heap.readBytesAtView (t.effView r) l off n = some bs)
    (decode : Conc.decode ww s.heap.raw ty bs = some [v]) :
    load ww ft s t r [d] = some (s,attach (t.set d v) d (t.deps.get r),.ordLoad l off n) := by
  rw [load,tyR,ptr]
  dsimp only [Simulation.someBind]
  rw [size,Simulation.someBind,bytes,Simulation.someBind,decode,Simulation.someBind]
  change some (s,attach (t.set d v) d (((t.deps.get r).join
    ((s.heap.sliceInit.find? (l,slotByteOff ww off 0)).getD .empty)).join
    (((s.heap.fieldOrigins.lookupSlot ww l off 0).map SlotOrigin.originView).getD .empty)),_) = _
  rw [eg.init,FieldOriginMap.lookupSlot,eg.origins]
  change some (s,attach (t.set d v) d (((t.deps.get r).join .empty).join .empty),_) = _
  rw [View.join_empty,View.join_empty]

theorem attachOne (t : ThreadState) (r d v) :
    (attach (t.set d v) d (t.deps.get r)).acqView = t.acqView ∧
    (attach (t.set d v) d (t.deps.get r)).deps.get d = t.deps.get r ∧
    ∀ k, k ≠ d → (attach (t.set d v) d (t.deps.get r)).deps.get k = t.deps.get k := by
  refine ⟨View.absorb (t.deps.get_le r),RegDep.get_set _ _ _ (View.right _ _),?_⟩
  intro k ne
  unfold attach
  dsimp only
  refine (RegDep.get_other ((t.set d v).deps.grow (View.left _ (t.deps.get r))) ne _ (View.right _ _)).trans ?_
  change (t.deps.erase d).get k = _
  rw [RegDep.get,RegDep.erase,SortedMap.find?_erase_ne _ ne]
  rfl

end EmptyGhosts

open Verify SoundnessEffect SoundnessMemPack SoundnessMemPack.Transfer

variable {env : Env} {g g' : ConcGhost} {a : Activation} {w : WorldPerm}
  {l o n r k pid : Nat}

theorem protectDominated {q}
    (valid : ConcGhost.Valid p ts s env g) (path : PoolDominates g.pools pid q)
    (live : PoolLive g.pools pid) (root : PoolProtected g.pools g.globalWorld (.poolCap pid)) :
    PoolLive g.pools q ∧ PoolProtected g.pools g.globalWorld (.poolCap q) := by
  have loans := (valid.heap _ (packLogExt_refl _) valid.history).loans
  induction path with
  | refl => exact ⟨live,root⟩
  | static => exact ⟨.inl rfl,.immOrEmpty loans.staticCap.symm⟩
  | @frozen pid q pe sync get mode mem =>
    have on : pe.alive = true := by
      rcases live with eq | ⟨_,hit,on⟩
      · rw [eq,loans.static] at get; cases get
      cases hit.symm.trans get; exact on
    have entry := loans.entries _ _ get
    rw [mode] at entry
    obtain ⟨elem,m,rd⟩ := entry.2.2.2.2 on q mem
    have member : elem.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,mode]
      exact .tail _ (mem_map_of_mem _ m)
    obtain ⟨_,_,_,_,total⟩ := ConcStateWf.pool_disjoint_world valid get member
    refine ⟨loans.authority q (readNe ⟨_,total⟩ rd),.inPool get on member ?_ ?_ root⟩
    · intro e; rw [e] at rd; cases rd
    · intros; contradiction
  | trans _ _ left right =>
    obtain ⟨mid,protectedMid⟩ := left live root
    exact right mid protectedMid

def Protected (s : ConcState) (g : ConcGhost) (l o : Nat) :=
  (∃ b, s.heap.raw.getBlock l = some b ∧ b.isStatic = true) ∨
    PoolProtected g.pools g.globalWorld (.slot l o)

theorem protectPool {ty v pe sync}
    (valid : ConcGhost.Valid p ts s env g)
    (back : PoolPtrBackedWith p s.heap g.pools g.atoms g.log
      (OwnedEntry p s.heap g.pools g.atoms g.log) pid ⟨l,o,o+n⟩ ty v)
    (get : g.pools.find? pid = some pe) (alive : pe.alive = true) (mode : pe.mode = .ro sync)
    (root : PoolProtected g.pools g.globalWorld (.poolCap pid))
    (lo : o ≤ k) (hi : k < o+n) : Protected s g l k := by
  have dyn := back.dynamic pe get alive
  rw [mode] at dyn
  rcases dyn.2.1 k lo hi with st | ⟨q,owner,path,found,on,slot⟩
  · exact .inl st
  have parent := (protectDominated valid path (.inr ⟨_,get,alive⟩) root).2
  obtain ⟨b,mem,rd⟩ : ∃ b ∈ owner.worlds, (b.lookup (.slot l k)).isReadable = true := by
    rcases slot with ⟨rw,full⟩ | loan
    · refine ⟨owner.rwBytes,?_,?_⟩
      · rw [PoolEntry.worlds,rw]; exact .head _
      · rw [full]; rfl
    exact loan
  refine .inr (.inPool found on mem ?_ ?_ parent)
  · intro eq; rw [eq] at rd; cases rd
  intro _ _ _ _ _ eq; rw [eq] at rd; cases rd

theorem protectImm {b : WorldPerm} {key : Key}
    (fac : Factor b g.globalWorld) (hit : b.lookup key = .imm) :
    PoolProtected g.pools g.globalWorld key := by
  obtain ⟨_,join⟩ := fac
  have atKey := SortedFinMap.op_lookup join key
  rw [hit] at atKey
  exact .immOrEmpty (.inl (perm_op_imm_left atKey))

theorem protectCell {ty cell lo hi}
    (ctx : Context p ts env ft g s t a w) (world : Factor a.frameWorld g.globalWorld)
    (site : Site p ft g s t a r ty (.cell cell) lo hi l o n)
    (cap : a.ctx.cap k = some (.mem ty cell lo hi (.read .imm)))
    (j : Nat) (low : o ≤ j) (high : j < o+n) : Protected s g l j := by
  obtain ⟨_,res,fac⟩ := Phi.hidden (SoundnessEffect.cap_mem cap) ctx.act.resources
  cases res with
  | flat _ bad => cases bad
  | copy sp _ rd _ =>
    cases Option.some.inj (sp.1.symm.trans (site.cell _ rfl))
    apply Or.inr
    apply protectImm (fac.trans world)
    rw [ByteRange.readWorld,ite_eq_right (fun eq : (o == o+n) = true =>
      Nat.ne_of_lt (Nat.lt_add_of_pos_right site.pos) (Nat.beq_eq.mp eq))] at rd
    cases rd
    rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]

theorem protectPointer {ty pool dep lo hi sync}
    (ctx : Context p ts env ft g s t a w) (world : Factor a.frameWorld g.globalWorld)
    (site : Site p ft g s t a r ty (.pool pool dep) lo hi l o n)
    (cap : a.ctx.cap k = some (.poolCap pool .imm (.ro sync)))
    (j : Nat) (low : o ≤ j) (high : j < o+n) : Protected s g l j := by
  obtain ⟨pid,id,live,mode,_⟩ := ctx.act.linked _ _ cap
  obtain ⟨_,_,_,key,_,last,_,back⟩ := site.visible
  cases key.symm.trans id
  cases last.symm.trans site.last
  have ptr := back live
  rcases live with zero | ⟨pe,find,on⟩
  · obtain ⟨blk,hb,_,_,_,st,_⟩ := ptr.block
    exact .inl ⟨blk,hb,st zero⟩
  rcases mode with ⟨zero,_⟩ | ⟨_,get,md⟩
  · rw [zero,ctx.heap.loans.static] at find; cases find
  cases get.symm.trans find
  refine protectPool ctx.valid ptr find on md ?_ low high
  obtain ⟨_,res,fac⟩ := Phi.hidden (SoundnessEffect.cap_mem cap) ctx.act.resources
  cases res with
  | flat den =>
    obtain ⟨_,hit,run⟩ := option_bind_some den
    cases id.symm.trans hit
    cases run
    apply protectImm (fac.trans world)
    rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]

theorem protectedAccess {ty owner lo hi one targets feat dep po x}
    (ctx : Context p ts env ft g s t a w) (world : Factor a.frameWorld g.globalWorld)
    (site : Site p ft g s t a r ty owner lo hi l o n)
    (acc : Verify.access env a.ctx r one k targets feat none false = some (ty,dep,po,x))
    (ro : immutable ft r k = true) :
    ∀ j, o ≤ j → j < o+n → Protected s g l j := by
  obtain ⟨⟨ty',owner',lo',hi'⟩,addr,acc⟩ := option_bind_some acc
  cases (addressInv addr).1.symm.trans site.reg
  obtain ⟨_,_,acc⟩ := option_bind_some acc
  cases owner with
  | cell cell =>
    obtain ⟨u,orig,acc⟩ := option_bind_some acc
    clear orig
    cases u <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    rename_i rm
    obtain ⟨_,check,_⟩ := option_bind_some acc
    have has := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (SoundnessControl.passed check)).1).1
    have get := of_decide_eq_true has
    rw [immutable,site.table,ctx.agree.caps _ _ get] at ro
    cases rm with
    | imm => exact protectCell ctx world site get
    | share => cases ty <;> cases ro
  | pool pr d =>
    have has : ∃ m mode, a.ctx.cap k = some (.poolCap pr m mode) := by
      change (if ty.isCopy env.schema env.packs then _ else _) = _ at acc
      split at acc
      · obtain ⟨_,test,_⟩ := option_bind_some acc
        have ok := SoundnessControl.passed test
        unfold Ctx.pool at ok
        split at ok
        · cases of_decide_eq_true ok; exact ⟨_,_,by assumption⟩
        contradiction
      obtain ⟨_,test,_⟩ := option_bind_some acc
      have ok := SoundnessControl.passed test
      unfold Ctx.poolRo at ok
      split at ok
      · cases of_decide_eq_true ok; exact ⟨_,_,by assumption⟩
      contradiction
    obtain ⟨m,mode,get⟩ := has
    rw [immutable,site.table,ctx.agree.caps _ _ get] at ro
    cases m <;> cases mode <;> first | exact protectPointer ctx world site get | cases ty <;> cases ro

theorem Protected.slot (valid : ConcGhost.Valid p ts s env g) (h : Protected s g l o) :
    PoolProtected g.pools g.globalWorld (.slot l o) := by
  rcases h with ⟨blk,hit,st⟩ | h
  · apply PoolProtected.immOrEmpty
    by_cases empty : g.globalWorld.lookup (.slot l o) = .empty
    · exact .inr empty
    obtain ⟨_,get,_,_,imm⟩ :=
      (valid.heap _ (packLogExt_refl _) valid.history).heap.slots l o empty
    cases hit.symm.trans get
    exact .inl (imm st)
  exact h

theorem noPoolWrite {tid tg pe}
    (valid : ConcGhost.Valid p ts s env g) (atT : g.threads.find? tid = some tg)
    (prot : PoolProtected g.pools g.globalWorld (.slot l o))
    (cap : tg.threadWorld.lookup (.poolCap pid) = .share .one)
    (hit : g.pools.find? pid = some pe) (rw : pe.mode = .rw)
    (wr : pe.rwBytes.lookup (.slot l o) = .share .one) : False := by
  have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,rw]; exact .head _
  cases prot with
  | immOrEmpty h =>
    obtain ⟨_,_,_,_,total⟩ := ConcStateWf.pool_disjoint_world valid hit mem
    have eq := exclusiveAt ⟨_,total⟩ Perm.exclusive_share_one wr
    rcases h with h | h <;> rw [eq] at h <;> cases h
  | @inPool _ q qe w find _ member ne _ parent =>
    by_cases same : pid = q
    · subst q; exact parent.no_thread_share_one valid atT cap
    obtain ⟨_,op⟩ := pair_op Prod.snd (pool_product valid.separated) (pool_member hit mem)
      (pool_member find member) (fun h => same (congrArg Prod.fst h))
    exact exclude_part op (by change PCM.Exclusive (pe.rwBytes.lookup _); rw [wr]
                              exact Perm.exclusive_share_one) ne

theorem noStoreByte {tid tg}
    (valid : ConcGhost.Valid p ts s env g) (atT : g.threads.find? tid = some tg)
    (prot : PoolProtected g.pools g.globalWorld (.slot l o)) :
    ¬ StoreByte g tg.threadWorld l o := by
  rintro (wr | wr | ⟨_,_,cap,hit,_,rw,wr⟩)
  · exact prot.no_thread_share_one valid atT wr
  · exact prot.no_thread_uninit valid atT wr
  exact noPoolWrite valid atT prot cap hit rw wr

theorem readFrame {h h' : RawHeap} {j i bs}
    (wr : h.writeBytes j i bs = some h') (out : Clear (Outside j i bs.length) l o (o+n)) :
    h'.readBytes l o n = h.readBytes l o n := by
  obtain ⟨a,b,edit⟩ := ViewHeap.written wr
  by_cases same : l = j
  · subst j
    have bytes : (b.bytes.drop o).take n = (a.bytes.drop o).take n := by
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take,List.getElem?_take]
      split
      · rename_i lt
        rw [List.getElem?_drop,List.getElem?_drop,← ViewHeap.atIndex,← ViewHeap.atIndex]
        exact edit.outside _ (fun h => out _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt _) ⟨rfl,h⟩)
      rfl
    rw [RawHeap.readBytes,RawHeap.readBytes,edit.get,edit.edit.atKey]
    dsimp only
    rw [edit.alive,edit.sizeEq,edit.len,bytes]
  rw [RawHeap.readBytes,RawHeap.readBytes,edit.edit.other _ same]

structure Cached (s : ConcState) (g : ConcGhost) (l o : Nat) (bs : List UInt8) : Prop where
  pos : 0 < bs.length
  read : s.heap.raw.readBytes l o bs.length = some bs
  slots : ∀ j, o ≤ j → j < o+bs.length → PoolProtected g.pools g.globalWorld (.slot l j)

variable {bs : List UInt8}

theorem readBounds {h : RawHeap} (rd : h.readBytes l o n = some bs) :
    ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ o+n ≤ b.size := by
  unfold RawHeap.readBytes at rd
  split at rd <;> try contradiction
  split at rd <;> try contradiction
  rename_i h
  exact ⟨_,by assumption,h.1,h.2.1⟩

def CannotWrite (g : ConcGhost) (tid l o : Nat) :=
  ∀ tg, g.threads.find? tid = some tg →
    (¬ StoreByte g tg.threadWorld l o) ∧ ∀ d m, tg.threadWorld.lookup (.slot l o) ≠ .atomic d m

theorem unchanged (valid : ConcGhost.Valid p ts s env g) (step : GhostStep p ts s env g c z g' ev)
    (pos : 0 < n) (rd : s.heap.raw.readBytes l o n = some bs)
    (no : Clear (CannotWrite g c.tid) l o (o+n)) : z.heap.raw.readBytes l o n = some bs := by
  obtain ⟨b,hb,_,fit⟩ := readBounds rd
  rcases step.heap.rawChange with ⟨same,_⟩ | ⟨_,_,_,_,_,_,alloc,_⟩ |
    ⟨j,st,act,free,_⟩ | ⟨m,wr,_,kind⟩ | ⟨_,_,same,_⟩
  · rw [same,rd]
  · rw [RawHeap.readBytes,RawHeap.alloc_preserves alloc hb]
    rw [RawHeap.readBytes,hb] at rd; exact rd
  · obtain ⟨_,_,edit⟩ := ViewHeap.free_edit
      (valid.heap _ (packLogExt_refl _) valid.history).heap.geometry free
    by_cases eq : l = j
    · subst j
      obtain ⟨_,_,_,_,_,atT,get,_,_,_,all,_⟩ := step.access.free _ _ act
      cases hb.symm.trans get
      have lt := Nat.lt_add_of_pos_right (n := o) pos
      exact False.elim ((no o (Nat.le_refl _) lt _ atT).1
        (.inr (.inl (all _ (Nat.lt_of_lt_of_le lt fit)))))
    rw [RawHeap.readBytes,edit.other _ eq]; exact rd
  · refine (readFrame wr ?_).trans rd
    intro j low high
    rintro ⟨eq,a,b⟩
    have atom (h : (∃ ord ts, ev.action = .atomicStore l m.off m.bytes.length ord ts) ∨
        (∃ ord rts wts, ev.action = .atomicRmw l m.off m.bytes.length ord rts wts) ∨
        (∃ so fo rts wts, ev.action = .atomicCas l m.off m.bytes.length so fo true rts wts)) :
        False := by
      obtain ⟨_,_,_,atT,all⟩ := step.access.atomicWrite _ _ _ h
      obtain ⟨d,w⟩ := all _ a b
      exact (no j low high _ atT).2 d _ w
    cases act : ev.action <;> rw [act] at kind <;> try contradiction
    case' atomicCas _ _ _ _ _ success _ _ =>
      cases success <;> try contradiction
    all_goals
      obtain ⟨_,loc,off,len⟩ := kind
      rw [← loc,← off,← len,eq] at act
    case ordStore =>
      obtain ⟨_,_,_,_,_,_,atT,_,_,all⟩ := step.access.store _ _ _ _ act
      exact (no j low high _ atT).1 (all _ a b)
    case atomicStore => exact atom (.inl ⟨_,_,act⟩)
    case atomicRmw => exact atom (.inr (.inl ⟨_,_,_,act⟩))
    case atomicCas => exact atom (.inr (.inr ⟨_,_,_,_,act⟩))
  · rw [same,rd]

theorem Cached.internal (cache : Cached s g l o bs)
    (valid : ConcGhost.Valid p ts s env g) (step : GhostStep p ts s env g c z g' ev)
    (run : z.status = .running) : Cached z g' l o bs := by
  obtain ⟨_,get,_⟩ := readBounds cache.read
  have lt := below (valid.heap _ (packLogExt_refl _) valid.history).heap.geometry get
  refine ⟨cache.pos,unchanged valid step cache.pos cache.read ?_,fun j lo hi =>
    (cache.slots j lo hi).of_ghostStep_slot valid step run lt⟩
  intro j lo hi tg hit
  exact ⟨noStoreByte valid hit (cache.slots j lo hi),
    (cache.slots j lo hi).no_thread_atomic_slot valid hit⟩

theorem frameRead {h h' : ViewHeap}
    (a : h.Consistent ww) (b : h'.Consistent ww) (pos : 0 < n)
    (all : ∀ i, i < n → HeapPreservesByte l (o+i) h h') :
    h'.raw.readBytes l o n = h.raw.readBytes l o n := by
  let v := h.maxView.join h'.maxView
  have left : RangeVisible h ⟨l,o,o+n⟩ v := ⟨fun j _ _ => View.left _ _ (l,j)⟩
  have right : RangeVisible h' ⟨l,o,o+n⟩ v := ⟨fun j _ _ => View.right _ _ (l,j)⟩
  rw [← left.read a (Nat.le_refl _) (Nat.le_refl _),← right.read b (Nat.le_refl _) (Nat.le_refl _)]
  exact HeapPreservesByte.readBytesAtView all pos v

structure Owned (s : ConcState) (g : ConcGhost) (tid l o : Nat) (bs : List UInt8) : Prop where
  pos : 0 < bs.length
  read : s.heap.raw.readBytes l o bs.length = some bs
  full : ∃ tg, g.threads.find? tid = some tg ∧
    ∀ j, o ≤ j → j < o+bs.length → tg.threadWorld.lookup (.slot l j) = .share .one

variable {tid : Nat}

theorem Owned.other (own : Owned s g tid l o bs) (valid : ConcGhost.Valid p ts s env g)
    (ne : tid ≠ c.tid) : Clear (CannotWrite g c.tid) l o (o+bs.length) := by
  obtain ⟨tg,atT,all⟩ := own.full
  intro j lo hi a atA
  have full : PCM.Exclusive (tg.threadWorld.lookup (.slot l j)) := by
    rw [all _ lo hi]; exact Perm.exclusive_share_one
  have absent : a.threadWorld.lookup (.slot l j) = .empty := by
    by_cases empty : a.threadWorld.lookup (.slot l j) = .empty
    · exact empty
    exact False.elim (ne (thread_unique valid.separated atT atA full empty))
  constructor
  · rintro (wr | wr | ⟨_,pe,_,pool,_,rw,wr⟩)
    · rw [absent] at wr; cases wr
    · rw [absent] at wr; cases wr
    have member : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,rw]; exact .head _
    obtain ⟨_,op⟩ := thread_pool_op valid.separated atT pool member
    exact exclude_part op full (by rw [wr]; intro bad; cases bad)
  intros; rw [absent]; intro bad; cases bad

theorem Owned.internal (own : Owned s g tid l o bs) (valid : ConcGhost.Valid p ts s env g)
    (step : GhostStep p ts s env g c z g' ev) (ne : tid ≠ c.tid)
    (thread : s.threads.find? tid = some t) (active : t.completed = none) :
    Owned z g' tid l o bs := by
  have same := (step.other _ ne (by
    intro eq
    have miss := (step.handles.spawn _ eq).2.2.1
    rw [thread] at miss; cases miss) (by
    intro eq
    obtain ⟨_,_,_,_,get,done,_⟩ := step.handles.join _ eq
    cases get.symm.trans thread; exact done active)).1
  refine ⟨own.pos,unchanged valid step own.pos own.read (own.other valid ne),?_⟩
  rw [same]; exact own.full

structure Future (c : SchedChoice) (s : ConcState) (g : ConcGhost) (z : ConcState) (g' : ConcGhost) : Prop where
  cache : ∀ {l o bs}, Cached s g l o bs → Cached z g' l o bs
  caps : z.caps = s.caps
  other : ∀ {tid t l o bs}, tid ≠ c.tid → s.threads.find? tid = some t → t.completed = none →
    Owned s g tid l o bs → Owned z g' tid l o bs

theorem cachedExtern {id rs cs ds es σ q next args vals}
    (valid : ConcGhost.Valid p ts s env g) (idx : Verify.index p = some env)
    (frame : ExternFrame p ts ext) (flag : p.hasExtern = true)
    (ad : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (pc : t.expr = .call (.extern id) rs cs ds es σ q next)
    (argv : rs.mapM t.regs.find? = some args)
    (answer : ext id args s.heap = some (vals,z.heap)) (caps : z.caps = s.caps)
    (step : stepConc p ts mm ext lim s c = .ok z ev) (run : z.status = .running) :
    ∃ g', ConcGhost.Valid p ts z env g' ∧ Future c s g z g' := by
  obtain ⟨_,_,_,_,same,post⟩ :=
    frame flag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx valid ad get pc argv answer
  obtain ⟨g',ok,other,_,protect⟩ := post _ _ _ _ step run
  refine ⟨_,ok,?_,caps,?_⟩
  case refine_2 =>
    rintro tid _ l o bs ne _ _ ⟨pos,rd,tg,hit,full⟩
    refine ⟨pos,?_,tg,(other tid ne).trans hit,full⟩
    have heap := valid.heap _ (packLogExt_refl _) valid.history
    refine (frameRead heap.consistent (ok.heap _ (packLogExt_refl _) ok.history).consistent
      pos ?_).trans rd
    intro i hi
    apply same
    refine .inr (.inr ⟨tid,tg,ne,hit,?_⟩)
    rw [full _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)]
    intro bad; cases bad
  intro l o bs cache
  obtain ⟨b,hb,on,_⟩ := readBounds cache.read
  have heap := valid.heap _ (packLogExt_refl _) valid.history
  have lt := below heap.heap.geometry hb
  refine ⟨cache.pos,?_,fun j lo hi => protect _ lt (cache.slots j lo hi)⟩
  refine (frameRead heap.consistent (ok.heap _ (packLogExt_refl _) ok.history).consistent
    cache.pos ?_).trans cache.read
  exact fun i hi => same l _ (.inl ⟨⟨b,hb,on⟩,cache.slots _ (Nat.le_add_right ..)
    (Nat.add_lt_add_left hi _)⟩)

structure History (p : Prog) (ts : ProgTypes) (env : Env) (s : ConcState) (g : ConcGhost) : Prop where
  wf : ConcStateWf p ts s
  index : Verify.index p = some env
  valid : ConcGhost.Valid p ts s env g
  empty : EmptyGhosts s.heap

theorem History.step (hist : History p ts env s g) (frame : ExternFrame p ts ext)
    (ad : AdmissibleChoice p s c) (step : stepConc p ts mm ext lim s c = .ok z ev)
    (run : z.status = .running) : ∃ g', History p ts env z g' ∧ Future c s g z g' := by
  obtain ⟨t,get,_⟩ := ad.2
  obtain ⟨empty,caps⟩ := hist.empty.stepCaps hist.wf frame ad step
  suffices ∃ g', ConcGhost.Valid p ts z env g' ∧ Future c s g z g' by
    obtain ⟨g',ok,cache⟩ := this
    exact ⟨g',⟨⟨hist.wf.verified,hist.wf.collected,(by rw [run]; intro eq; cases eq),
      fun _ => ⟨_,_,hist.index,ok⟩⟩,hist.index,ok,empty⟩,cache⟩
  have inside (h : ∀ i rs cs ds es σ q e, t.expr ≠ .call (.extern i) rs cs ds es σ q e) :
      ∃ g', ConcGhost.Valid p ts z env g' ∧ Future c s g z g' := by
    obtain ⟨_,_,g',eq,ghost⟩ := stepConc_ghost_nonExtern (mmio := mm) (limit := lim) (ext := ext)
      hist.wf.verified hist.wf.collected hist.index hist.valid ad get h
    cases eq.symm.trans step
    exact ⟨_,ghost.valid' run,fun cache => cache.internal hist.valid ghost run,caps,
      fun ne thread active own => own.internal hist.valid ghost ne thread active⟩
  cases pc : t.expr <;> try solve | apply inside; intros; rw [pc]; intro bad; cases bad
  rename_i target rs cs ds es σ q e
  cases target <;> try solve | apply inside; intros; rw [pc]; intro bad; cases bad
  obtain ⟨_,ft,act⟩ := SoundnessControl.selectGiven hist.wf ad get hist.index hist.valid
  have tr := step
  rw [Simulation.enabled ad get act.ty] at tr
  cases exec : transition p ft mm ext lim s t c with
  | none => rw [exec] at tr; cases tr
  | some ch =>
    rw [exec] at tr; cases tr
    rw [transition,pc] at exec
    dsimp only [call] at exec
    split at exec
    · cases exec; cases run
    obtain ⟨_,flag,exec⟩ := option_bind_some exec
    obtain ⟨_,_,exec⟩ := option_bind_some exec
    split at exec
    · cases exec; cases run
    obtain ⟨_,args,exec⟩ := option_bind_some exec
    obtain ⟨⟨_,_⟩,answer,exec⟩ := option_bind_some exec
    obtain ⟨_,_,exec⟩ := option_bind_some exec
    cases exec
    exact cachedExtern hist.valid hist.index frame (SoundnessControl.passed flag) ad get pc
      args answer caps step run

theorem History.load {one targets feat d next}
    (hist : History p ts env s g) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (table : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.mem (.load r one k targets feat [d] none)) next)
    (ro : immutable ft r k = true) :
    ∃ l o rep align owner lo hi bs v,
      ft.valTy r = some (.ptr (.bits rep align) owner lo hi) ∧ t.ptr r = some (l,o) ∧
      bs.length = rep.byteSize ∧ Cached s g l o bs ∧
      s.heap.readBytesAtView (t.effView r) l o rep.byteSize = some bs ∧
      Conc.decode p.wordWidth s.heap.raw (.bits rep align) bs = some [v] ∧
      Conc.load p.wordWidth ft s t r [d] = some (s,attach (t.set d v) d (t.deps.get r),.ordLoad l o rep.byteSize) := by
  obtain ⟨tg,_,act⟩ := SoundnessControl.selectGiven hist.wf ad get hist.index hist.valid
  cases act.ty.symm.trans table
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨y,edge,_,_⟩ := trace.step_inv
  have ctx : Context p ts env _ g s t tg.toActivation tg.threadWorld :=
    ⟨hist.valid,hist.index,schema_ok hist.wf hist.index,act.act,trace.agrees,act.thread.views,
      hist.wf.collected,act.ty⟩
  obtain ⟨rest,_,sum⟩ := option_bind_some act.prod
  obtain ⟨_,_,_,_,total⟩ := ConcStateWf.thread_disjoint_world hist.valid act.ghost
  obtain ⟨⟨ty,dep,po,x⟩,acc,out⟩ := option_bind_some
    (show Verify.memory env tg.ctx (.load r one k targets feat [d] none) = some y from edge)
  obtain ⟨_,_,_,owner,lo,hi,l,o,n,site,_,_,_,_,res,el,seen,_⟩ := loadSource ctx ⟨rest,sum⟩ acc
  have slots := protectedAccess ctx (Factor.trans ⟨_,sum⟩ ⟨_,total⟩) site acc ro
  cases ty with
  | data | pack => contradiction
  | bits rep align =>
    have sz : rep.byteSize = n := Option.some.inj site.size
    subst n
    have le : (if dep then t.effView r else t.curView).le (t.effView r) := by
      split
      · exact View.refl _
      exact View.left _ _
    have eq := (seen.mono le).read ctx.heap.consistent (off := o) (n := rep.byteSize)
      (Nat.le_refl _) (Nat.le_refl _)
    have ex : ∃ bs, s.heap.raw.readBytes l o rep.byteSize = some bs := by
      cases res
      cases el with
      | bits read => exact ⟨_,read⟩
    obtain ⟨bs,rd⟩ := ex
    have len := readSize rd
    obtain ⟨v,decode,_⟩ := decodeBits tg.inst p g s.heap.raw len align
    refine ⟨_,_,_,_,_,_,_,_,v,site.table,site.ptr,len,?_,eq.trans rd,decode,
      hist.empty.loadOne site.table site.ptr rfl (eq.trans rd) decode⟩
    exact ⟨len.symm ▸ site.pos,by rw [len]; exact rd,
      fun j low high => (slots j low (by rw [len] at high; exact high)).slot hist.valid⟩

theorem bitsRoundTrip {raw raw' : RawHeap} {rep align v i pools log}
    (sat : ConcValSat p raw pools log i (.bits rep) v)
    (enc : Conc.encode p.wordWidth raw (.bits rep align) [v] = some bs) :
    bs.length = rep.byteSize ∧ Conc.decode ww raw' (.bits rep align) bs = some [v] := by
  cases rep <;> cases v <;> try contradiction
  case int.word w x =>
    cases enc
    have small : x.toNat < 256 ^ w.byteWidth := by
      have eq : 256 ^ w.byteWidth = 2 ^ w.bitWidth := by cases w <;> rfl
      rw [eq]; exact sat
    have len : (encodeWidth w x).length = (BitsRep.int w).byteSize := encodeWidth_length ..
    refine ⟨len,?_⟩
    rw [Conc.decode,len,nat_beq_self]
    · change some [RawVal.word (UInt64.ofNat (decodeBytesNat (encodeWidth w x)))] = _
      rw [encodeWidth,decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt small,UInt64.ofNat_toNat]
    · intros; contradiction
  case float.word w x =>
    cases enc
    have small : x.toNat < 256 ^ w.byteWidth := sat
    have len : (encodeBytesNat w.byteWidth x.toNat).length = (BitsRep.float w).byteSize :=
      encodeBytesNat_length ..
    refine ⟨len,?_⟩
    rw [Conc.decode,len,nat_beq_self]
    · change some [RawVal.word (UInt64.ofNat (decodeBytesNat (encodeBytesNat w.byteWidth x.toNat)))] = _
      rw [decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt small,UInt64.ofNat_toNat]
    · intros; contradiction
  case vec.vec =>
    rw [Conc.encode] at enc
    obtain ⟨_,check,done⟩ := option_bind_some enc
    obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (SoundnessControl.passed check)
    cases of_decide_eq_true eq
    cases done
    have wf := wfVec_iff.mp ok
    exact ⟨encodeSimdBytes_length wf,by rw [Conc.decode,decode_encode_simd wf]; rfl⟩

/-- Recover the full byte permission at a use from the actual checked
capability, independently of the allocation or call that produced it. -/
theorem fullCell {ty cell lo hi}
    (ctx : Context p ts env ft g s t a w) (fac : Factor a.frameWorld w)
    (site : Site p ft g s t a r ty (.cell cell) lo hi l o n)
    (cap : a.ctx.cap k = some (.mem ty cell lo hi Verify.full)) :
    RangeVisible s.heap ⟨l,o,o+n⟩ t.curView ∧
    ∀ j, o ≤ j → j < o+n → w.lookup (.slot l j) = .share .one := by
  obtain ⟨_,res,sub⟩ := Phi.hidden (SoundnessEffect.cap_mem cap) ctx.act.resources
  have framed := sub.trans fac
  obtain ⟨_,_,_,_,_,_,seen,rd,op⟩ :=
    readCell site (worldFactor framed ctx.views.readable.toWorldVisible) res
  cases Option.some.inj (rd.symm.trans (fullRead _ _ _ site.pos))
  refine ⟨seen,?_⟩
  intro j low high
  apply exclusiveAt (framed.parts op).1 Perm.exclusive_share_one
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]

theorem readCellAccess {one targets feat out ty dep po x}
    (ctx : Context p ts env ft g s t a w)
    (run : Verify.access env a.ctx r one k targets feat out false = some (ty,dep,po,x))
    (ex : exclusive ft r k = true) :
    ∃ cell lo hi l o n, Site p ft g s t a r ty (.cell cell) lo hi l o n ∧
      a.ctx.cap k = some (.mem ty cell lo hi Verify.full) := by
  cases out with
  | some dst =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,atR,tk,_⟩ := mutate ctx run
    exact ⟨_,_,_,_,_,_,atR,(Ctx.take_inv tk).1⟩
  | none =>
    obtain ⟨⟨ty',owner,lo,hi⟩,addr,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨l,o,n,atR⟩ := site ctx addr
    rw [exclusive,atR.table] at ex
    cases owner with
    | pool => cases ty' <;> cases ex
    | cell =>
      obtain ⟨u,orig,run⟩ := option_bind_some run
      clear orig
      cases u <;> try contradiction
      rename_i _ _ _ _ m
      cases m <;> try contradiction
      obtain ⟨_,check,eq⟩ := option_bind_some run
      cases eq
      have get := of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (SoundnessControl.passed check)).1).1
      rw [ctx.agree.caps _ _ get] at ex
      split at ex <;> try contradiction
      rename_i _ hit
      cases hit
      exact ⟨_,_,_,_,_,_,atR,get⟩

def readOp (r one k : Nat) (out : Option Nat) (targets : List Nat) (feat : Option Nat)
    (d : Nat) : MemOp :=
  match out with
  | none => .load r one k targets feat [d] none
  | some dst => .take r one k dst targets feat [d] none

theorem History.forward {one out targets feat d next rep align owner lo hi v}
    (hist : History p ts env s g) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (table : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.mem (readOp r one k out targets feat d)) next)
    (ex : exclusive ft r k = true)
    (tyR : ft.valTy r = some (.ptr (.bits rep align) owner lo hi))
    (ptr : t.ptr r = some (l,o)) (rd : s.heap.raw.readBytes l o rep.byteSize = some bs)
    (decode : Conc.decode p.wordWidth s.heap.raw (.bits rep align) bs = some [v]) :
    s.heap.readBytesAtView (t.effView r) l o rep.byteSize = some bs ∧
    Owned s g c.tid l o bs ∧
    Conc.load p.wordWidth ft s t r [d] = some (s,attach (t.set d v) d (t.deps.get r),.ordLoad l o rep.byteSize) := by
  obtain ⟨tg,_,act⟩ := SoundnessControl.selectGiven hist.wf ad get hist.index hist.valid
  cases act.ty.symm.trans table
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨y,edge,_,_⟩ := trace.step_inv
  have ctx : Context p ts env _ g s t tg.toActivation tg.threadWorld :=
    ⟨hist.valid,hist.index,schema_ok hist.wf hist.index,act.act,trace.agrees,act.thread.views,
      hist.wf.collected,act.ty⟩
  obtain ⟨rest,_,sum⟩ := option_bind_some act.prod
  obtain ⟨ty,dep,po,x,acc⟩ : ∃ ty dep po x,
      Verify.access env tg.ctx r one k targets feat out false = some (ty,dep,po,x) := by
    cases out <;> obtain ⟨⟨_,_,_,_⟩,acc,_⟩ := option_bind_some edge <;> exact ⟨_,_,_,_,acc⟩
  obtain ⟨_,_,_,_,_,n,atR,cap⟩ := readCellAccess ctx acc ex
  cases atR.table.symm.trans tyR
  cases atR.ptr.symm.trans ptr
  have size := Option.some.inj atR.size
  cases size
  obtain ⟨seen,full⟩ := fullCell ctx ⟨rest,sum⟩ atR cap
  have eq := (seen.mono (View.left _ (t.deps.get r))).read ctx.heap.consistent
    (off := o) (n := rep.byteSize) (Nat.le_refl _) (Nat.le_refl _)
  have len := readSize rd
  refine ⟨eq.trans rd,⟨?_,?_,tg,act.ghost,?_⟩,hist.empty.loadOne tyR ptr rfl (eq.trans rd) decode⟩
  · rw [len]; exact atR.pos
  · rw [len]; exact rd
  rw [len]; exact full

def writeOp (r one k : Nat) (out : Option Nat) (targets : List Nat) (feat : Option Nat)
    (v : Nat) : MemOp :=
  match out with
  | none => .store r one k targets feat [v]
  | some dst => .put r one k dst targets feat [v] none

theorem History.written {one out targets feat v next}
    (hist : History p ts env s g) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (table : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.mem (writeOp r one k out targets feat v)) next)
    (ex : exclusive ft r (out.getD k) = true) :
    ∃ l o rep align owner lo hi bs val h m,
      ft.valTy r = some (.ptr (.bits rep align) owner lo hi) ∧ t.ptr r = some (l,o) ∧
      t.regs.find? v = some val ∧ bs.length = rep.byteSize ∧
      RawHeap.readBytes (ViewHeap.raw h) l o rep.byteSize = some bs ∧
      (∀ ww raw, Conc.decode ww raw (.bits rep align) bs = some [val]) ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (writeOp r one k out targets feat v) =
        some ({s with heap := h},t.wrote (MemMsg.stamp m),
          .ordStore l o rep.byteSize m.ts)) := by
  obtain ⟨tg,_,act⟩ := SoundnessControl.selectGiven hist.wf ad get hist.index hist.valid
  cases act.ty.symm.trans table
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨y,edge,_,_⟩ := trace.step_inv
  have ctx : Context p ts env _ g s t tg.toActivation tg.threadWorld :=
    ⟨hist.valid,hist.index,schema_ok hist.wf hist.index,act.act,trace.agrees,act.thread.views,
      hist.wf.collected,act.ty⟩
  obtain ⟨rest,_,sum⟩ := option_bind_some act.prod
  obtain ⟨_,_,_,_,total⟩ := ConcStateWf.thread_disjoint_world hist.valid act.ghost
  have fac : Factor tg.frameWorld g.globalWorld := Factor.trans ⟨rest,sum⟩ ⟨_,total⟩
  obtain ⟨ty,dep,po,x,acc,inp⟩ : ∃ ty dep po x,
      Verify.access env tg.ctx r one k targets feat out true = some (ty,dep,po,x) ∧
      dataIn env x ty [v] none = some y := by
    cases out <;> obtain ⟨⟨_,_,_,_⟩,acc,inp⟩ := option_bind_some edge <;> exact ⟨_,_,_,_,acc,inp⟩
  obtain ⟨owner,lo,hi,l,o,n,atR,dst,same⟩ : ∃ owner lo hi l o n,
      Site p _ g s t tg.toActivation r ty owner lo hi l o n ∧ Writable s l o n ∧
      ∀ j, x.val j = tg.ctx.val j := by
    cases out with
    | none =>
      obtain ⟨rfl,_,_,_,_,_,_,_,_,atR,dst,_⟩ := storeSite ctx fac acc
      exact ⟨_,_,_,_,_,_,atR,dst,fun _ => rfl⟩
    | some dst =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,atR,tk,bind⟩ := mutate ctx acc
      refine ⟨_,_,_,_,_,_,atR,(putSite ctx fac atR tk).1,?_⟩
      intro j
      rw [Ctx.val,(Ctx.bindC_inv bind).2.2.1,Ctx.take_preserves_vs tk]; rfl
  rw [exclusive,atR.table] at ex
  cases ty with
  | data | pack => contradiction
  | bits rep align =>
    have sz : rep.byteSize = n := Option.some.inj atR.size
    subst n
    obtain ⟨_,gd,_⟩ := option_bind_some inp
    have args := (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2
    obtain ⟨_,hit,reg⟩ := argAt args (j := 0) rfl
    cases hit
    rw [same] at reg
    obtain ⟨val,read,sat,_⟩ := ctx.act.regsSat _ _ reg
    obtain ⟨bs,encode,len⟩ := encodeBits sat align
    obtain ⟨h,m,_,rd,run⟩ := writeAt ctx atR dst
      (show [v].mapM t.regs.find? = some [val] from by rw [mapM_cons,read]; rfl) encode len
    refine ⟨_,_,_,_,_,_,_,_,_,h,m,atR.table,atR.ptr,read,len,rd,
      fun _ _ => (bitsRoundTrip sat encode).2,?_⟩
    intro limit choice
    cases out <;> exact run

namespace Prefix
open TypeReplay

/-- Value slots outside the output vector are unchanged. Linear slots
may disappear, but an observed live slot had to be live on entry. -/
structure Back (x y : Ctx) (vs cs : List Nat) : Prop where
  val : ∀ i, i ∉ vs → y.val i = x.val i
  cap : ∀ i, i ∉ cs → ∀ u, y.cap i = some u → x.cap i = some u

variable {x y z₀ : Ctx} {vs ds cs ks : List Nat} {i j : Nat}

theorem Back.refl (x : Ctx) : Back x x [] [] := ⟨fun _ _ => rfl,fun _ _ _ h => h⟩

theorem Back.weaken (h : Back x y vs cs) (a : ∀ i, i ∈ vs → i ∈ ds)
    (b : ∀ i, i ∈ cs → i ∈ ks) : Back x y ds ks :=
  ⟨fun i n => h.val i (fun m => n (a i m)),fun i n => h.cap i (fun m => n (b i m))⟩

theorem Back.trans (h : Back x y vs cs) (g : Back y z₀ ds ks) :
    Back x z₀ (vs ++ ds) (cs ++ ks) := by
  constructor
  · intro i ne
    exact (g.val i (fun m => ne (List.mem_append_right _ m))).trans
      (h.val i (fun m => ne (List.mem_append_left _ m)))
  intro i ne u hit
  exact h.cap i (fun m => ne (List.mem_append_left _ m)) _
    (g.cap i (fun m => ne (List.mem_append_right _ m)) _ hit)

theorem Back.fresh {q} (h : x.fresh q = some y) : Back x y [] [] := by
  rw [(Ctx.fresh_inv h).2.2]
  exact ⟨fun _ _ => rfl,fun _ _ _ h => h⟩

theorem Back.bindV {v} (h : x.bindV i v = some y) : Back x y [i] [] := by
  refine ⟨fun _ ne => Ctx.bindV_val_ne h (fun e => ne (e ▸ List.mem_cons_self)),?_⟩
  intro j _ u get
  rw [Ctx.cap,(Ctx.bindV_inv h).2.2.1,(Ctx.bindV_inv h).2.2.2.1] at get
  exact get

theorem Back.bindC {u} (h : x.bindC i u = some y) : Back x y [] [i] := by
  constructor
  · intros; rw [Ctx.val,(Ctx.bindC_inv h).2.2.1]; rfl
  intro j ne v get
  rw [Ctx.bindC_cap_ne h (fun e => ne (e ▸ List.mem_cons_self))] at get
  exact get

theorem Back.take {u} (h : x.take i = some (u,y)) : Back x y [] [] := by
  constructor
  · intros; rw [Ctx.val,Ctx.take_preserves_vs h]; rfl
  intro j _ v get
  by_cases eq : j = i
  · subst j; rw [Ctx.take_cap_same h] at get; cases get
  rw [Ctx.take_cap_ne h eq] at get
  exact get

theorem Back.bindVs {ts} (h : x.bindVs vs ts = some y) : Back x y vs [] := by
  obtain ⟨_,_,a,b,all⟩ := Ctx.bindVs_inv h
  constructor
  · intro i ne
    rw [all]
    cases hit : (vs.zip ts).lookup i with
    | none => rfl
    | some v => exact False.elim (ne (List.of_mem_zip (StructOpt.lookupMem hit)).1)
  intro j _ u get
  rw [Ctx.cap,a,b] at get
  exact get

theorem Back.bindCs {us} (h : x.bindCs cs us = some y) : Back x y [] cs := by
  obtain ⟨_,gd,run⟩ := option_bind_some h
  clear h gd
  have h := run
  clear run
  induction cs generalizing us x with
  | nil => cases h; exact .refl _
  | cons i cs ih =>
    cases us with
    | nil => cases h; exact (Back.refl _).weaken (fun _ m => m) (fun _ m => nomatch m)
    | cons u us =>
      rw [List.zip_cons_cons,List.foldlM_cons] at h
      obtain ⟨_,bind,h⟩ := option_bind_some h
      exact (Back.bindC bind).trans (ih h)

theorem Back.consume {us} (h : x.consume cs us = some y) : Back x y [] [] := by
  obtain ⟨_,gd,run⟩ := option_bind_some h
  clear h gd
  have h := run
  clear run
  induction cs generalizing us x with
  | nil => cases h; exact .refl _
  | cons i cs ih =>
    cases us with
    | nil => cases h; exact .refl _
    | cons u us =>
      rw [List.zip_cons_cons,List.foldlM_cons] at h
      obtain ⟨_,use,h⟩ := option_bind_some h
      obtain ⟨⟨_,_⟩,tk,use⟩ := option_bind_some use
      obtain ⟨_,_,use⟩ := option_bind_some use
      cases use
      exact (Back.take tk).trans (ih h)

theorem slotsBack {pid ps pv dep owner} {i : Nat}
    (h : (vs.zipIdx i).foldlM
        (fun a (r,j) => a.bindV r (.packSlot pid ps pv j dep owner)) x = some y) :
    Back x y vs [] := by
  induction vs generalizing x i with
  | nil => cases h; exact .refl _
  | cons r rs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at h
    obtain ⟨_,b,e⟩ := option_bind_some h
    exact (Back.bindV b).trans (ih e)

theorem Back.packOut {pd pid ps pv tag tok dep owner}
    (h : Verify.packOut x pd pid ps pv tag vs tok dep owner = some y) :
    Back x y (tag.toList ++ vs) tok.toList := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨a,fr,h⟩ := option_bind_some h
  obtain ⟨b,tags,h⟩ := option_bind_some h
  obtain ⟨d,slots,h⟩ := option_bind_some h
  have t : Back a b tag.toList [] := by
    cases tag with
    | none => cases tags; exact .refl _
    | some =>
      rw [Option.toList_some,List.foldlM_cons] at tags
      obtain ⟨_,op,eq⟩ := option_bind_some tags
      cases eq; exact .bindV op
  have s : Back b d vs [] := by
    exact slotsBack slots
  have c : Back d y [] tok.toList := by
    cases tok with
    | none => cases h; exact .refl _
    | some =>
      rw [Option.toList_some,List.foldlM_cons] at h
      obtain ⟨_,op,eq⟩ := option_bind_some h
      cases eq; exact .bindC op
  have res := (((Back.fresh fr).trans t).trans s).trans c
  rw [List.append_nil] at res
  exact res

theorem Back.packIn {pd k ps pv tag slots tok ds owner}
    (run : Verify.packIn x pd k ps pv tag slots tok = some (ds,owner,y)) : Back x y [] [] := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag k ps pv o)))
        SoundnessMemPack.Opening.slotDeps x k ps pv slots o >>= SoundnessMemPack.Opening.afterSlots x pd k ps pv tok o)
          = some (ds,owner,y)) : Back x y [] [] := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      cases tok with
      | none => cases bind; exact .refl _
      | some d =>
        rw [Option.toList_some,List.foldlM_cons] at bind
        obtain ⟨_,u,out⟩ := option_bind_some bind
        cases out
        exact .take (Ctx.useC_iff.mp u)
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact .refl _
  cases tag with
  | some d =>
    dsimp only at run
    cases get : x.val d <;> rw [get] at run <;> try cases run
    rename_i v
    cases v <;> try cases run
    rename_i _ _ _ o
    cases o with
    | own => exact later .own run
    | ro r => cases tok <;> exact later (.ro r) run
  | none =>
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some d =>
        dsimp only at run
        cases get : x.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : x.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run

theorem Back.dataOut {t ds pk dep owner}
    (run : Verify.dataOut env x t ds pk dep owner = some y) :
    Back x y ds (pk.bind Prod.snd).toList := by
  unfold Verify.dataOut at run
  split at run <;> try contradiction
  · exact Back.bindVs run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.packOut (tag := none) run

theorem Back.openPack {k ps pv q slots tok vs zs cs}
    (run : Verify.memory env x (.openPack k ps pv q slots tok vs zs cs) = some y) :
    Back x y (vs ++ zs) cs := by
  rw [Verify.memory] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨⟨_,o,_⟩,pk,run⟩ := option_bind_some run
  cases o <;> dsimp only at run
  case own =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,z,run⟩ := option_bind_some run
    have b := ((((Back.packIn pk).trans (.fresh fr)).trans (.bindVs v)).trans (.bindVs z)).trans (.bindCs run)
    rw [List.append_nil] at b
    exact b
  case ro =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,z,run⟩ := option_bind_some run
    have b := ((((Back.packIn pk).trans (.fresh fr)).trans (.bindVs v)).trans (.bindVs z)).trans (.bindCs run)
    rw [List.append_nil] at b
    exact b

theorem Back.closure {d sid idx ptr one cap xs}
    (run : Verify.closure env x d sid idx ptr one cap xs = some y) :
    Back x y [d] [] := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 2
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
  iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact Back.bindV run

theorem loadBase {r o k ts f t d po}
    (run : Verify.access env x r o k ts f none false = some (t,d,po,y)) : y = x := by
  obtain ⟨⟨ty,owner,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases owner with
  | cell =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; rfl
  | pool =>
    change (if ty.isCopy env.schema env.packs then _ else _) = _ at run
    split at run <;> obtain ⟨_,_,run⟩ := option_bind_some run <;> cases run <;> rfl

theorem memory {op} (ok : preservesWrite (.mem op) = true)
    (run : Verify.memory env x op = some y) :
    Back x y (Ports.memory op).vals (Ports.memory op).caps := by
  cases op <;> try cases ok
  case openPack => exact Back.openPack run
  all_goals rw [Verify.memory.eq_def] at run
  case load =>
    obtain ⟨⟨_,_,_,_⟩,a,run⟩ := option_bind_some run
    rw [loadBase a] at run
    exact Back.dataOut run
  case mkPack =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,u,run⟩ := option_bind_some run
    exact (Back.consume u).trans (Back.packOut run)
  case splitCut | splitIdxPos =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,f,run⟩ := option_bind_some run
    dsimp only at run
    split at run
    · have b := Back.bindVs run
      have fr := Back.fresh f
      exact ⟨fun i n => (b.val i n).trans (fr.val i (fun m => nomatch m)),
        fun i n t hit => fr.cap i n t (b.cap i n t hit)⟩
    · exact (Back.fresh f).trans (.bindVs run)
  case lenJoin | ptrJoin =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindV run
  case lenBytes =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindV run
  case oneLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    exact Back.bindV run
  case zeroLen =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> first | exact Back.bindV run | contradiction
  case ptrSplit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindVs run
  case ptrField =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindVs run
  case staticPtr =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,f,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Back.fresh f).trans (.bindVs run)
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindV run
  case mkClosure => exact Back.closure run

theorem step {op} (ok : preservesWrite op = true)
    (run : Verify.step env x op = some y) :
    Back x y (Ports.instr op).vals (Ports.instr op).caps := by
  cases op <;> rw [Verify.step] at run
  case pure =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact Back.bindV run
  case mem => exact memory ok run
  case effect op =>
    cases op <;> try cases ok
    all_goals
      obtain ⟨_,_,run⟩ := option_bind_some run
      first | exact Back.bindV run | cases run; exact .refl _
  case ghost op =>
    cases op <;> try cases ok
    case castPosVal =>
      iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
      exact Back.bindV run
    case' uncastMem d r caps => cases caps <;> try cases ok
    all_goals
      rw [Verify.ghost.eq_def] at run
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      try
        obtain ⟨_,_,run⟩ := option_bind_some run
        split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      exact Back.bindV run

def Ready (env : Env) (x : Ctx) (r one k : Nat) :=
  ∃ ty cell lo hi, Verify.address env x r one = some ⟨ty,.cell cell,lo,hi⟩ ∧
    x.cap k = some (.mem ty cell lo hi Verify.full)

theorem ready {one targets feat out ty dep po z}
    (agr : ft.Agrees x) (ex : exclusive ft r k = true)
    (run : Verify.access env x r one k targets feat out false = some (ty,dep,po,z)) :
    Ready env x r one k := by
  obtain ⟨⟨ty',owner,lo,hi⟩,addr,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  rw [exclusive,agr.values _ _ (addressInv addr).1] at ex
  cases owner with
  | pool => cases ty' <;> cases ex
  | cell =>
    cases out with
    | some =>
      obtain ⟨_,take,_⟩ := option_bind_some run
      exact ⟨_,_,_,_,addr,(Ctx.take_inv (Ctx.useC_iff.mp take)).1⟩
    | none =>
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,check,_⟩ := option_bind_some run
      have get := of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (SoundnessControl.passed check)).1).1
      rw [agr.caps _ _ get] at ex
      split at ex <;> try contradiction
      rename_i _ hit
      cases hit
      exact ⟨_,_,_,_,addr,get⟩

/-- A certificate points to the actual use. The lookahead is bounded by the
straight-line suffix and checks all three names against the output ports. -/
inductive Use (r one k : Nat) : Expr → Prop where
  | read {out ts f d e} : Use r one k (.step (.mem (readOp r one k out ts f d)) e)
  | next {op e} : preservesWrite op = true →
      r ∉ (Ports.instr op).vals → one ∉ (Ports.instr op).vals → k ∉ (Ports.instr op).caps →
      Use r one k e → Use r one k (.step op e)

theorem Use.readyAt {one e fn} (use : Use r one k e) (ex : exclusive ft r k = true)
    (tr : CheckedExpr env fn ft x e) : Ready env x r one k := by
  induction use generalizing x with
  | @read out ts f d e =>
    obtain ⟨_,run,_,_⟩ := tr.step_inv
    cases out <;> obtain ⟨⟨_,_,_,_⟩,access,_⟩ := option_bind_some run
    · exact ready (out := none) tr.agrees ex access
    · exact ready (out := some _) tr.agrees ex access
  | next ok nr no nk _ ih =>
    obtain ⟨_,run,_,next⟩ := tr.step_inv
    obtain ⟨_,_,_,_,addr,cap⟩ := ih next
    have old := step ok run
    refine ⟨_,_,_,_,?_,old.cap _ nk _ cap⟩
    unfold Verify.address Ctx.isV at addr
    rw [old.val _ nr,old.val _ no] at addr
    exact addr

theorem ownedAt {one rep align owner lo hi}
    (hist : History p ts env s g) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (table : ts.get t.funcId = some ft)
    (use : Use r one k t.expr) (ex : exclusive ft r k = true)
    (tyR : ft.valTy r = some (.ptr (.bits rep align) owner lo hi))
    (ptr : t.ptr r = some (l,o)) (rd : s.heap.raw.readBytes l o rep.byteSize = some bs) :
    Owned s g c.tid l o bs := by
  obtain ⟨tg,_,act⟩ := SoundnessControl.selectGiven hist.wf ad get hist.index hist.valid
  cases act.ty.symm.trans table
  obtain ⟨_,_,_,_,addr,cap⟩ := use.readyAt ex act.trace
  have ctx : Context p ts env _ g s t tg.toActivation tg.threadWorld :=
    ⟨hist.valid,hist.index,schema_ok hist.wf hist.index,act.act,act.trace.agrees,act.thread.views,
      hist.wf.collected,act.ty⟩
  obtain ⟨rest,_,sum⟩ := option_bind_some act.prod
  obtain ⟨_,_,_,atR⟩ := site ctx addr
  cases atR.table.symm.trans tyR
  cases atR.ptr.symm.trans ptr
  cases Option.some.inj atR.size
  have size := readSize rd
  refine ⟨?_,?_,tg,act.ghost,?_⟩
  · rw [size]; exact atR.pos
  · rw [size]; exact rd
  rw [size]
  exact (fullCell ctx ⟨rest,sum⟩ atR cap).2

private def Raw (s : ConcState) (x : Option Change) : Prop :=
  ∀ out, x = some out → out.1.heap.raw = s.heap.raw

private theorem nextRaw {α} {x : Option α} {f : α → Option Change}
    (h : ∀ a, Raw s (f a)) : Raw s (x >>= f) := by
  intro out run
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact h _ _ run

private theorem noneRaw : Raw s none := fun _ h => nomatch h

private theorem sameRaw {a b d} (h : (ConcState.heap a).raw = s.heap.raw) :
    Raw s (some (a,b,d)) := by
  intro out run; cases run; exact h

theorem raw {op e} (ok : preservesWrite op = true)
    (pc : t.expr = .step op e) : Raw s (transition p ft mm ext lim s t c) := by
  rw [transition,pc]
  cases op
  case pure => exact nextRaw fun _ => sameRaw rfl
  case ghost op =>
    cases op <;> try cases ok
    case' uncastMem d r caps => cases caps <;> try cases ok
    all_goals first | exact sameRaw rfl | exact nextRaw fun _ => sameRaw rfl
  case effect op =>
    cases op <;> try cases ok
    all_goals repeat first | exact sameRaw rfl | refine nextRaw ?_; intro
  case mem op =>
    cases op <;> try cases ok
    all_goals
      unfold Conc.memory
      repeat first | exact sameRaw rfl | (refine nextRaw ?_; intro) | (split <;> try exact noneRaw)
end Prefix

end LambekSpec.Passes.MemOptConc

namespace LambekSpec.Passes.MemOptConc.Replay
open Simulation SoundnessControl
open MemOpt (Check reject accept)
open StructOpt (World Options Pair Match Active Same receive inlineStackOverhead
  Stop plainChoice Pair.active HW Rest flatFrames hwStackBytes
  Data File Holds DepHolds Valuation put assign raiseFile pushVal symbols
  lookupMem Sub image)

/-! ## Simulation indexed by the source history -/

structure Snap where
  state : ConcState
  ghost : ConcGhost

structure Extends (a b : Snap) : Prop where
  cache : ∀ {l o bs}, Cached a.state a.ghost l o bs → Cached b.state b.ghost l o bs
  caps : b.state.caps = a.state.caps

variable {a b d : Snap}

theorem Extends.refl (a : Snap) : Extends a a := ⟨fun h => h,rfl⟩
theorem Extends.trans (h : Extends a b) (k : Extends b d) : Extends a d :=
  ⟨fun cached => k.cache (h.cache cached),k.caps.trans h.caps⟩

def Held (a : Snap) (i l o : Nat) (bs : List UInt8) :=
  Owned a.state a.ghost i l o bs ∧ ∃ t, a.state.threads.find? i = some t ∧ t.completed = none

structure Rely (a b : Snap) (i : Nat) : Prop extends Extends a b where
  own : ∀ {l o bs}, Held a i l o bs → Held b i l o bs

theorem Rely.refl (a : Snap) (i) : Rely a a i := ⟨.refl _,fun h => h⟩
theorem Rely.trans {i} (h : Rely a b i) (k : Rely b d i) : Rely a d i :=
  ⟨h.toExtends.trans k.toExtends,fun own => k.own (h.own own)⟩

abbrev Family := Snap → Pairing

structure Pick (g : World) (o : Options) (R : Family) (a : Snap) (s z : ConcState)
    (t u : ThreadState) (c : SchedChoice) : Prop where
  safe : (g.A o).Safe s
  rel : Match (R a) s z
  src : s.threads.find? c.tid = some t
  dst : z.threads.find? c.tid = some u
  tid : t.tid = c.tid
  tid' : u.tid = c.tid
  left : Active t
  right : Active u
  ad : AdmissibleChoice g.dst z c
  col : collectProgTypes g.src = some g.left
  col' : collectProgTypes g.dst = some g.right
  current : a.state = s
  hist : ∃ env, History g.src g.left env s a.ghost
  frame : ExternFrame g.src g.left o.ext
  target : ConcStateWf g.dst g.right z

def Win (g : World) (o : Options) (R : Nat → Nat → Family) (L B : Nat)
    (ξ : Snap) (s z : ConcState) (c : SchedChoice) :=
  Stop g o s z c ∨
    ∃ v w ev, (∃ i, i ≤ o.budget - L + 1 ∧
      (g.A o).Path s (List.replicate i c) v (observeAction ev.action) ∧
      (i = 0 → B < o.budget ∧ v = s ∧ ∃ x y, s.threads.find? c.tid = some x ∧
        w = install z c.tid y ∧ Pair (R 0 (B+1) ξ) x y)) ∧ (g.A o).Safe v ∧
      (g.B o).step z c = .ok w ev ∧ ev.action ≠ .stackOverflow ∧
      v.status = w.status ∧ v.heap = w.heap ∧
      (v.status = .running → ∃ gh env, History g.src g.left env v gh ∧ Match (R 0 0 ⟨v,gh⟩) v w)

-- L and B count consecutive unmatched source and target steps for
-- this actor. A synchronized edge resets both counters.
def Grade (g : World) (o : Options) : Nat → Nat → Nat → Family
  | 0 => fun _ _ _ _ _ => True
  | n+1 => fun L B ξ t u => Grade g o n L B ξ t u ∧
    ∀ {b s z c}, Rely ξ b t.tid → Pick g o (Grade g o n 0 0) b s z t u c → Win g o (Grade g o n) L B b s z c

abbrev Good (g : World) (o : Options) (n : Nat) := Grade g o n 0 0

variable {L B : Nat}

theorem Grade.relax {g : World} {o : Options} {n i j : Nat} {ξ : Snap} {t u : ThreadState}
    (h : Grade g o n L B ξ t u) (l : i ≤ L) (r : j ≤ B) :
    Grade g o n i j ξ t u := by
  induction n generalizing L B i j ξ t u with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih h.1 l r,?_⟩
    intro b s z c rely pick
    rcases h.2 rely pick with stop | ⟨v,w,ev,⟨k,le,p,dry⟩,post⟩
    · exact .inl stop
    refine .inr ⟨_,_,_,⟨_,by omega,p,?_⟩,post⟩
    intro eq
    obtain ⟨lt,e,x,y,get,install,pair⟩ := dry eq
    exact ⟨by omega,e,_,_,get,install,pair.tid,pair.done,pair.joined,pair.view,
      fun active as => ih (pair.active active as) (Nat.le_refl _) (Nat.succ_le_succ r)⟩

variable {g : World} {o : Options} {n i j : Nat} {s z : ConcState} {t u : ThreadState}
  {c : SchedChoice} {ft ft' : FuncTypes}

theorem Good.down (h : Good g o (n+1) a t u) : Good g o n a t u := h.1

theorem Good.change (h : Good g o n a t u) (k : Rely a b t.tid) : Good g o n b t u := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih h.1,fun e => h.2 (k.trans e)⟩

theorem recvId (t : ThreadState) (as) : (receive t as).tid = t.tid := by
  induction as generalizing t with
  | nil => rfl
  | cons v as ih => exact ih (t.acquire v)

theorem Pick.move (pick : Pick g o (Good g o n) a s z t u c)
    {v gh} (fut : Future c s a.ghost v gh) {left right}
    (sh : Match (Good g o n a) left right)
    (after : ∃ env, History g.src g.left env v gh)
    {x y} (same : v = install left c.tid x) (pair : Pair (Good g o n ⟨v,gh⟩) x y) :
    Match (Good g o n ⟨v,gh⟩) (install left c.tid x) (install right c.tid y) := by
  refine ⟨sh.status,sh.heap,sh.caps,sh.tid,sh.nextAddr,?_⟩
  intro i
  dsimp only [install]
  by_cases eq : i = c.tid
  · subst i; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]; exact .some pair
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  have p := sh.threads i
  generalize l : left.threads.find? i = h, right.threads.find? i = k at p ⊢
  cases p with
  | none => exact .none
  | some p =>
    refine .some ⟨p.tid,p.done,p.joined,p.view,?_⟩
    intro active as
    apply Good.change (p.active active as)
    rename_i w _
    have get : v.threads.find? i = some w := by
      rw [same,install,SortedMap.find?_insert_ne _ _ eq]; exact l
    obtain ⟨env,hist⟩ := after
    have link := hist.valid.threads _ (packLogExt_refl _) i
    unfold ConcGhost.ThreadAt at link
    rw [get] at link
    generalize gh.threads.find? i = th at link
    cases link with
    | some link =>
      rw [recvId,link.1]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [pick.current]; exact fut.cache
      · rw [pick.current]; exact fut.caps
      rintro l o bs ⟨own,_,old,on⟩
      rw [pick.current] at old own
      exact ⟨fut.other eq old on own,_,get,p.done.trans active.1⟩

def Arrived (g : World) (a b : Snap) (v : ConcState) : Prop :=
  b.state = v ∧ (∃ env, History g.src g.left env b.state b.ghost) ∧
  Extends a b ∧ v.status = .running

def Post (g : World) (o : Options) (n : Nat) (a : Snap) (v : ConcState) (x y : ThreadState) :=
  ∀ b, Arrived g a b v → Pair (Good g o n b) x y

theorem Pick.future (p : Pick g o (Good g o n) a s z t u c)
    {v ev} (ad : AdmissibleChoice g.src s c) (step : (g.A o).step s c = .ok v ev)
    (run : v.status = .running) :
    ∃ gh, Arrived g a ⟨v,gh⟩ v ∧ Future c s a.ghost v gh := by
  obtain ⟨_,h⟩ := p.hist
  obtain ⟨gh,next,fut⟩ := h.step p.frame ad step run
  exact ⟨gh,⟨rfl,⟨_,next⟩,⟨by rw [p.current]; exact fut.cache,
    by rw [p.current]; exact fut.caps⟩,run⟩,fut⟩

theorem Pick.sync (pick : Pick g o (Good g o n) a s z t u c)
    (lt : g.left.get t.funcId = some ft) (rt : g.right.get u.funcId = some ft')
    (ad : AdmissibleChoice g.src s c)
    (sim : ∀ v w act, Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c = some (v,w,act) →
      ∃ v' w' act', Conc.transition g.dst ft' o.mm o.ext o.limit z u c = some (v',w',act') ∧
        Match (Good g o n a) v v' ∧ Post g o n a (install v c.tid w) w w' ∧ act' ≠ .stackOverflow ∧ observeAction act = observeAction act') :
    Win g o (Grade g o n) L B a s z c := by
  obtain ⟨r,ev,step,safe⟩ := pick.safe.next ad
  have h := step
  change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _ at h
  rw [enabled ad pick.src lt] at h
  split at h <;> try cases h
  rename_i tr
  obtain ⟨v',w',act',run,rel,pair,ne,obs⟩ := sim _ _ _ tr
  refine .inr ⟨_,install v' c.tid w',⟨c.tid,act'⟩,⟨1,Nat.succ_le_succ (Nat.zero_le _),Execution.Path.single ad step obs,fun e => nomatch e⟩,safe,?_,ne,
    rel.status,rel.heap,?_⟩
  · change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled pick.ad pick.dst rt,run]
  intro status
  obtain ⟨gh,arr,fut⟩ := pick.future ad step status
  obtain ⟨_,his⟩ := arr.2.1
  exact ⟨_,_,his,pick.move fut rel arr.2.1 rfl (pair _ arr)⟩

theorem Pick.choice {R} (h : Pick g o R a s z t u c)
    (trivialStep : ∀ (s : ConcState) (c : SchedChoice), s.status = .running →
      s.threads.find? c.tid = some t → t.tid = c.tid → Active t → AdmissibleChoice g.src s c) :
    AdmissibleChoice g.src s c :=
  trivialStep s c (h.rel.status.trans h.ad.1) h.src h.tid h.left

theorem Win.prefix {v ev} (h : Win g o (Grade g o n) (L+1) 0 b v z c)
    (room : L < o.budget) (ad : AdmissibleChoice g.src s c)
    (st : (g.A o).step s c = .ok v ev) (silent : observeAction ev.action = []) :
    Win g o (Grade g o n) L B a s z c := by
  rcases h with stop | ⟨_,_,_,⟨i,le,steps,_⟩,rest⟩
  · left
    unfold Stop at stop ⊢
    split at stop <;> rename_i eq
    · rw [ite_eq_left eq]; exact stop
    rw [ite_eq_right eq]
    exact (Execution.Path.silent (a := g.A o) (tr := []) ad st silent .nil).prependOverflow stop
  refine .inr ⟨_,_,_,⟨i+1,by omega,?_,fun eq => nomatch eq⟩,rest⟩
  rw [List.replicate_succ]
  exact steps.silent ad st silent

theorem Pick.skip {v act} (room : L < o.budget)
    (pick : Pick g o (Good g o n) a s z t u c)
    (lt : g.left.get t.funcId = some ft) (ad : AdmissibleChoice g.src s c)
    (st : Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c = some (s,v,act))
    (same : Same t v) (tail : ∀ b, Arrived g a b (install s c.tid v) →
       Pair (Grade g o (n+1) (L+1) 0 b) v u) (quiet : observeAction act = [] := by rfl) : Win g o (Grade g o n) L B a s z c := by
  have run : (g.A o).step s c = .ok (install s c.tid v) ⟨c.tid,act⟩ := by
    change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _
    rw [enabled ad pick.src lt,st]
  obtain ⟨_,_,eq,safe⟩ := pick.safe.next ad
  cases eq.symm.trans run
  obtain ⟨gh,arr,fut⟩ := pick.future ad run ad.1
  have p := tail _ arr
  have short : Pair (Good g o n ⟨install s c.tid v,gh⟩) v u :=
    ⟨p.tid,p.done,p.joined,p.view,fun live as => Grade.relax (p.active live as).1 (Nat.zero_le _) (Nat.zero_le _)⟩
  have rel := pick.move fut pick.rel arr.2.1 rfl short
  have restore : install z c.tid u = z := by
    suffices z.threads.insert c.tid u = z.threads by rw [install,this]
    apply SortedMap.ext
    intro i
    by_cases eq : i = c.tid
    · rw [eq,SortedMap.find?_insert_same,pick.dst]
    exact SortedMap.find?_insert_ne _ _ eq
  rw [restore] at rel
  apply Win.prefix (b := ⟨install s c.tid v,gh⟩) _ room ad run quiet
  exact (p.active pick.right []).2 (.refl _ _)
    ⟨safe,rel,SortedMap.find?_insert_same ..,pick.dst,same.1.trans pick.tid,pick.tid',
      ⟨same.2.1.trans pick.left.1,same.2.2.trans pick.left.2⟩,pick.right,pick.ad,
      pick.col,pick.col',rfl,arr.2.1,pick.frame,pick.target⟩

/-! ## Symbolic values and their register dependencies

A write additionally carries the source pointer and capability numbers so
that the lookahead can check the actual operands of the next read. -/

inductive Fact where
  | cache (src dst : Nat) (rep : BitsRep) (align : Bool)
  | write (src dst : Nat) (rep : BitsRep) (align : Bool) (r k : Nat)
  | literal (i : Nat) (v : RawVal)
  | clean (i : Nat)
  | feat (isa : IsaFeat) (has : Bool)
  | test (kind lhs rhs : Nat) (yes : Bool)
  deriving DecidableEq

def Fact.map (f : Nat → Nat) : Fact → Fact
  | .cache i j rep al => .cache (f i) (f j) rep al
  | .write i j rep al r k => .write (f i) (f j) rep al r k
  | .literal i v => .literal (f i) v
  | .clean i => .clean (f i)
  | .feat isa has => .feat isa has
  | .test k i j ok => .test k (f i) (f j) ok

def Fact.stable : Fact → Bool
  | .write .. => false
  | _ => true

def compareWord (k : Nat) (x y : UInt64) : Bool :=
  if k == 0 then x.toNat != 0 else
    if k == 1 then decide (x.toNat < y.toNat) else decide (x.toNat ≤ y.toNat)

def Content (D : Data) (i j : Nat) (rep : BitsRep) (al : Bool)
    (protectedBytes : Nat → Nat → List UInt8 → Prop) :=
  ∃ l off bs, D.val i = .ptr l off ∧ D.dep i = D.dep j ∧
    bs.length = rep.byteSize ∧ protectedBytes l off bs ∧
    ∀ ww raw, Conc.decode ww raw (.bits rep al) bs = some [D.val j]

def Fact.ok (a : Snap) (tid : Nat) (D : Data) : Fact → Prop
  | .cache i j rep al => Content D i j rep al (Cached a.state a.ghost)
  | .write i j rep al _ _ => Content D i j rep al (Held a tid)
  | .literal i v => D.val i = v ∧ D.dep i = .empty
  | .clean i => D.dep i = .empty
  | .feat isa has => a.state.caps isa = has
  | .test k i j has => ∃ x y, D.val i = .word x ∧ D.val j = .word y ∧ compareWord k x y = has

-- A level is invariant when the valuation grows. Odd keys denote the
-- initial parameters beyond the first one, even keys denote later bindings.
def level (depth i : Nat) := 2 * (depth - i) + (2 * (i - depth) - 1)

-- Keep writes in their own bucket so interference can discard them
-- without traversing any of the persistent facts.
def Fact.key (depth : Nat) : Fact → Nat
  | .write .. => 0
  | .feat .. => 1
  | .test _ i .. | .cache i .. | .literal i _ | .clean i => level depth i + 2

abbrev Stamped := Nat × Fact
def materialize (depth : Nat) (p : Stamped) := p.2.map (· + (depth - p.1))

structure Store where
  depth : Nat
  byId : StructOpt.Index (List Stamped)
  past : ∀ k p, p ∈ (byId.lookup k).getD [] → p.1 ≤ depth
  deriving DecidableEq

namespace Store
def empty : Store := ⟨0,.empty,by
  intro k p h
  unfold StructOpt.Index.lookup StructOpt.Index.empty at h
  rw [StructOpt.Index.nilGet] at h; cases h⟩

def raise (s : Store) : Store :=
  ⟨s.depth+1,s.byId,fun k p h => Nat.le_succ_of_le (s.past k p h)⟩

def add (s : Store) (z : Fact) : Store :=
  let p := (s.depth,z)
  let k := z.key s.depth
  ⟨s.depth,s.byId.insert k (p::(s.byId.lookup k).getD []),by
    intro i a h
    by_cases eq : i = k
    · subst i; rw [StructOpt.Index.same] at h
      cases h with
      | head => exact Nat.le_refl _
      | tail _ m => exact s.past _ _ m
    rw [StructOpt.Index.other _ _ eq] at h
    exact s.past _ _ h⟩

def bucket (s : Store) (k : Nat) :=
  ((s.byId.lookup k).getD []).map (materialize s.depth)
def read (s : Store) (i : Nat) := s.bucket (level s.depth i + 2)

instance : Membership Fact Store := ⟨fun s z => z ∈ s.bucket (z.key s.depth)⟩
instance (z : Fact) (s : Store) : Decidable (z ∈ s) :=
  inferInstanceAs (Decidable (z ∈ s.bucket (z.key s.depth)))

def all (s : Store) (f : Fact → Bool) := s.byId.keys.all fun k => (s.bucket k).all f

theorem allOK {s : Store} {f : Fact → Bool} (h : s.all f = true) (z : Fact)
    (m : z ∈ s) : f z = true := by
  let k := z.key s.depth
  change z ∈ s.bucket k at m
  have mem : k ∈ s.byId.keys := by
    cases hit : s.byId.lookup k with
    | some v => exact s.byId.complete _ _ hit
    | none => unfold bucket at m; rw [hit] at m; cases m
  exact allOk (allOk h _ mem) z m

theorem absent {z : Fact} (m : z ∈ empty) : False := by
  change z ∈ empty.bucket (z.key empty.depth) at m
  unfold bucket empty StructOpt.Index.lookup StructOpt.Index.empty at m
  rw [StructOpt.Index.nilGet] at m; cases m

theorem added {s : Store} {z v : Fact} (m : z ∈ s.add v) : z = v ∨ z ∈ s := by
  change z ∈ (s.add v).bucket (z.key (s.add v).depth) at m
  unfold bucket add at m
  dsimp only at m
  by_cases eq : z.key s.depth = v.key s.depth
  · rw [eq,StructOpt.Index.same] at m
    change z ∈ materialize s.depth (s.depth,v)::s.bucket (v.key s.depth) at m
    cases m with
    | head =>
      clear eq
      left
      unfold materialize
      rw [Nat.sub_self]
      cases v <;> rfl
    | tail _ h =>
      right
      change z ∈ s.bucket (z.key s.depth)
      rw [eq]; exact h
  rw [StructOpt.Index.other _ _ eq] at m
  exact .inr m

theorem raised {s : Store} {z : Fact} (m : z ∈ s.raise) :
    ∃ v ∈ s, z = v.map Nat.succ := by
  let k := z.key (s.depth+1)
  change z ∈ ((s.byId.lookup k).getD []).map (materialize (s.depth+1)) at m
  obtain ⟨p,h,eq⟩ := mem_map_elim m
  have e : materialize (s.depth+1) p = (materialize s.depth p).map Nat.succ := by
    unfold materialize
    rw [show s.depth + 1 - p.1 = (s.depth - p.1).succ from Nat.succ_sub (s.past k p h)]
    cases p.2 <;> rfl
  have same : z = (materialize s.depth p).map Nat.succ := eq.symm.trans e
  refine ⟨_,?_,same⟩
  have key : k = (materialize s.depth p).key s.depth := by
    unfold k
    rw [same]
    cases materialize s.depth p <;> try rfl
    all_goals dsimp only [Fact.key,Fact.map,level]
    all_goals rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
  rw [key] at h
  exact mem_map_of_mem _ h

theorem newest (s : Store) (v : Fact) : v ∈ s.add v := by
  change v ∈ (s.add v).bucket (v.key s.depth)
  unfold bucket add
  dsimp only
  rw [StructOpt.Index.same]
  have e : materialize s.depth (s.depth,v) = v := by
    unfold materialize
    rw [Nat.sub_self]
    cases v <;> rfl
  change v ∈ materialize s.depth (s.depth,v) :: s.bucket (v.key s.depth)
  rw [e]
  exact .head _

def filterWrites (s : Store) (f : Fact → Bool) : Store :=
  let ws := ((s.byId.lookup 0).getD []).filter (f ∘ materialize s.depth)
  ⟨s.depth,s.byId.insert 0 ws,by
    intro k p h
    by_cases eq : k = 0
    · subst k
      rw [StructOpt.Index.same] at h
      exact s.past _ _ (List.mem_filter.mp h).1
    rw [StructOpt.Index.other _ _ eq] at h
    exact s.past _ _ h⟩

theorem filtered {s : Store} {z : Fact} {f : Fact → Bool}
    (keep : ∀ a, a.stable = true → f a = true) :
    z ∈ s.filterWrites f ↔ z ∈ s ∧ f z = true := by
  let k := z.key s.depth
  change z ∈ (s.filterWrites f).bucket k ↔ z ∈ s.bucket k ∧ f z = true
  unfold bucket filterWrites
  dsimp only
  by_cases eq : k = 0
  · rw [eq,StructOpt.Index.same]
    change z ∈ List.map _ (List.filter _ _) ↔ _
    rw [← List.filter_map,List.mem_filter]
  rw [StructOpt.Index.other _ _ eq]
  have ok : z.stable = true := by cases z <;> first | rfl | exact False.elim (eq rfl)
  exact ⟨fun h => ⟨h,keep z ok⟩,fun h => h.1⟩

theorem mem_clear {s : Store} {z : Fact} :
    z ∈ s.filterWrites Fact.stable ↔ z ∈ s ∧ z.stable = true :=
  filtered fun _ h => h
end Store

def Valid (a : Snap) (i : Nat) (D : Data) (L : Store) :=
  ∀ z ∈ L, z.ok a i D

variable {D D' : Data} {L : Store} {tid : Nat} {fs gs : Rest}

theorem Valid.raise (h : Valid a tid D L) (v w) :
    Valid a tid (D.push v w) L.raise := by
  intro z mem
  obtain ⟨z,m,rfl⟩ := Store.raised mem
  have ok := h _ m
  cases z <;> exact ok

theorem Valid.change (h : Valid a tid D L) (e : Rely a b tid) : Valid b tid D L := by
  intro z m
  have sat := h z m
  cases z <;> try exact sat
  case feat => rw [Fact.ok,e.caps]; exact sat
  case cache =>
    obtain ⟨_,_,_,x,y,l,c,k⟩ := sat
    exact ⟨_,_,_,x,y,l,e.cache c,k⟩
  case write =>
    obtain ⟨_,_,_,x,y,l,c,k⟩ := sat
    exact ⟨_,_,_,x,y,l,e.own c,k⟩

theorem Valid.stable (h : Valid a tid D L) (e : Extends a b) :
    Valid b tid D (L.filterWrites Fact.stable) := by
  intro z m
  obtain ⟨m,st⟩ := Store.mem_clear.mp m
  have sat := h z m
  cases z <;> try exact sat
  case feat => rw [Fact.ok,e.caps]; exact sat
  case cache =>
    obtain ⟨_,_,_,x,y,l,c,k⟩ := sat
    exact ⟨_,_,_,x,y,l,e.cache c,k⟩
  case write => cases st

structure Point extends StructOpt.Point where
  facts : Store := .empty
  deriving DecidableEq

def Point.file (x : Point) := x.toPoint.file
def Point.withFile (x : Point) (f : File) := {x with toPoint := x.toPoint.withFile f}
def Point.raise (x : Point) : Point := ⟨x.toPoint.raise,x.facts.raise⟩
def Point.write (x : Point) (r : Nat) := x.raise.withFile (put x.raise.file r 0)
def Point.clear (x : Point) := {x with facts := x.facts.filterWrites Fact.stable}
def Point.add (x : Point) (v : Fact) := {x with facts := x.facts.add v}
def many (x : Point) : List Nat → Point
  | [] => x
  | d::ds => many (x.write d) ds

abbrev Real (ww : WordWidth) (D : Data) (x : Point) := StructOpt.Real ww D x.toPoint
abbrev CodeAt := Point × Expr
def plain (x : CodeAt) : StructOpt.CodeAt := (x.1.toPoint,x.2)
abbrev AtPC (ww : WordWidth) (D : Data) (x : CodeAt) := StructOpt.AtPC ww D (plain x)
def Start (f : Func) : CodeAt := (⟨(StructOpt.Start f).1,.empty⟩,f.body)

theorem manyReal (x : Point) (ds) : (many x ds).toPoint = StructOpt.many x.toPoint ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (x.write d)

theorem Valid.bind {x : Point} {vs : List RawVal} {ds : List Nat} {as : List View}
    (h : Valid a tid D x.facts) (len : ds.length = vs.length) (l : ds.length = as.length) :
    Valid a tid (D.bind vs as) (many x ds).facts := by
  induction ds generalizing D x vs as with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs <;> try cases len
    cases as <;> try cases l
    rename_i v vs w ws
    exact ih (x := x.write d) (D := D.push v w) (vs := vs) (as := ws) (h.raise v w) (Nat.succ.inj len) (Nat.succ.inj l)

structure Goal where
  left : CodeAt
  right : CodeAt
  -- Each cyclic assumption needs both a productive source step and
  -- a target transition paying for the finite replay index.
  guarded : Bool := false
  targetPending : Bool := false

def unlock (Γ : List Goal) := Γ.map fun ab => {ab with guarded := false}
def advanceTarget (Γ : List Goal) := Γ.map fun ab => {ab with targetPending := false}

def Stable (g : World) (o : Options) (n : Nat) (a : Snap) : Pairing :=
  fun t u => ∀ b, Extends a b → Good g o n b t u

theorem Stable.atLater {v w} (p : Pair (Stable g o n a) v w) (e : Extends a b) :
    Pair (Good g o n b) v w :=
  ⟨p.tid,p.done,p.joined,p.view,fun live as => p.active live as _ e⟩

def Finished (g : World) (o : Options) (n : Nat) (ξ : Snap) (a b : Conc.Change) :=
  Match (Good g o n ξ) a.1 b.1 ∧ Pair (Stable g o n ξ) a.2.1 b.2.1 ∧ b.2.2 ≠ .stackOverflow ∧ observeAction a.2.2 = observeAction b.2.2

def StackRel (g : World) (o : Options) (n : Nat) (ξ : Snap) (base : Nat) (av : View) (fs gs : Rest) :=
  ∀ {s z : ConcState} {t u : ThreadState} {rs ss : List Nat}, Match (Good g o n ξ) s z →
    t.tid = u.tid → Active t → Active u →
    t.curView = u.curView → t.acqView = u.acqView → t.relView = u.relView → t.storeView = u.storeView → av.le t.acqView →
    t.hwStack = [] → u.hwStack = [] → t.callStack = fs → u.callStack = gs →
    t.stackUsed = base → u.stackUsed = base →
    rs.mapM t.regs.find? = ss.mapM u.regs.find? → rs.map t.deps.get = ss.map u.deps.get →
    Runs (Finished g o n ξ) (Conc.resume g.src.wordWidth s t rs) (Conc.resume g.src.wordWidth z u ss)

variable {ξ η : Snap}

def Suffix (g : World) (o : Options) (n : Nat) (ξ : Snap) (D : Data) (fs gs : Rest) :=
  D.size ≤ o.limit ∧ ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η D.base D.av fs gs

theorem Suffix.grow (h : Suffix g o n ξ D fs gs) (le : D.av.le D'.av)
    (base : D'.base = D.base) (bound : D'.size ≤ o.limit) : Suffix g o n ξ D' fs gs := by
  refine ⟨bound,?_⟩
  rw [base]
  intro η ext m mn s z t u rs ss sh tid a b cv av rv sv acq
  exact h.2 η ext m mn sh tid a b cv av rv sv (View.trans le acq)

theorem Suffix.down (h : Suffix g o (n+1) ξ D fs gs) : Suffix g o n ξ D fs gs :=
  ⟨h.1,fun η e m mn => h.2 η e m (Nat.le_succ_of_le mn)⟩

theorem Suffix.change (h : Suffix g o n ξ D fs gs) (e : Extends ξ η) : Suffix g o n η D fs gs :=
  ⟨h.1,fun _ f => h.2 _ (e.trans f)⟩

theorem Suffix.bind (h : Suffix g o n ξ D fs gs) (vs as) : Suffix g o n ξ (D.bind vs as) fs gs := by
  obtain ⟨size,base,av⟩ := D.bindInfo vs as
  exact h.grow (by rw [av]; exact View.refl _) base (by rw [size]; exact h.1)

def Satisfies (g : World) (o : Options) (n : Nat) (a b : CodeAt) (L B : Nat := 0) :=
  ∀ ⦃m⦄, m ≤ n → ∀ {ξ D t u fs gs}, AtPC g.src.wordWidth D a t fs → AtPC g.src.wordWidth D b u gs →
    Suffix g o m ξ D fs gs → Valid ξ t.tid D a.1.facts → Grade g o m L B ξ t u

variable {Γ : List Goal} {a₁ a₂ b₁ b₂ : CodeAt} {x y : Point} {e f : Expr}
  {rs ss js ds ds' : List Nat} {p : Prog} {ts : ProgTypes}

theorem Satisfies.pair {L B : Nat} (h : Satisfies g o n a₁ b₁ L B) (a : AtPC g.src.wordWidth D a₁ t fs) (b : AtPC g.src.wordWidth D b₁ u gs)
    (suf : Suffix g o n ξ D fs gs) (ok : Valid ξ t.tid D a₁.1.facts) (tid : t.tid = u.tid)
    (done : t.completed = u.completed) (joined : t.joined = u.joined) : Pair (Grade g o n L B ξ) t u := by
  refine ⟨tid,done,joined,a.cv.trans b.cv.symm,?_⟩
  intro act as
  clear act tid done joined
  induction as generalizing D t u with
  | nil => exact h (Nat.le_refl _) a b suf ok
  | cons v as ih =>
    exact ih ⟨a.toReal.acquire v,a.pc⟩ ⟨b.toReal.acquire v,b.pc⟩ (suf.grow (View.left _ _) rfl suf.1) ok

theorem Satisfies.stable (h : Satisfies g o n a₁ b₁) (a : AtPC g.src.wordWidth D a₁ t fs) (b : AtPC g.src.wordWidth D b₁ u gs)
    (suf : Suffix g o n ξ D fs gs) (ok : ∀ η, Extends ξ η → Valid η t.tid D a₁.1.facts)
    (tid : t.tid = u.tid) (done : t.completed = u.completed) (joined : t.joined = u.joined) :
    Pair (Stable g o n ξ) t u :=
  ⟨tid,done,joined,a.cv.trans b.cv.symm,fun live as _ e =>
    (h.pair a b (suf.change e) (ok _ e) tid done joined).active live as⟩

def EntriesOK (g : World) (o : Options) (n : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Satisfies g o n (Start f) (Start d)

def Hyp (g : World) (o : Options) (n L B k : Nat) (Γ : List Goal) :=
  ∀ ab ∈ Γ, Satisfies g o (if ab.targetPending then n.pred else n) ab.left ab.right
    ((if ab.targetPending then 0 else L) + k) ((if ab.guarded then 0 else B) + k)

/-- A finite derivation reserves k units on each side. At a cut the
continuation pays for its body. A guarded backedge starts a new budget
only for the side which has actually made progress. -/
def Bounded (g : World) (Γ : List Goal) (a b : CodeAt) (k : Nat) :=
  ∀ o n L B, L + k ≤ o.budget → B + k ≤ o.budget →
    EntriesOK g o n → Hyp g o (n+1) L B k Γ → Satisfies g o (n+1) a b L B

def Corr (g : World) (Γ : List Goal) (a b : CodeAt) := ∃ k, Bounded g Γ a b k

variable {spent : Nat}

theorem Satisfies.down (h : Satisfies g o (n+1) a₁ b₁ spent B) : Satisfies g o n a₁ b₁ spent B :=
  fun {_} le => h (Nat.le_succ_of_le le)

theorem EntriesOK.down (h : EntriesOK g o (n+1)) : EntriesOK g o n := by
  intro i f get
  obtain ⟨d,x,y,r⟩ := h _ _ get
  exact ⟨d,x,y,r.down⟩

variable {k₀ : Nat}

theorem Satisfies.relax {i j : Nat} (h : Satisfies g o n a₁ b₁ spent B)
    (l : i ≤ spent) (r : j ≤ B) : Satisfies g o n a₁ b₁ i j :=
  fun {_} le {_ _ _ _ _ _} a b suf ok => Grade.relax (h le a b suf ok) l r

theorem Hyp.down (h : Hyp g o (n+1) spent B k₀ Γ) : Hyp g o n spent B k₀ Γ :=
  fun i m {_} le => h i m (Nat.le_trans le (by
    cases i.targetPending
    · exact Nat.le_succ _
    · exact Nat.pred_le _))

theorem Hyp.mono {l r j : Nat} (h : Hyp g o n spent B k₀ Γ)
    (a : j ≤ k₀) (b : l + j ≤ spent + k₀) (c : r + j ≤ B + k₀) : Hyp g o n l r j Γ := by
  intro i m
  exact (h i m).relax (by split <;> omega) (by split <;> omega)

theorem Hyp.left (h : Hyp g o n spent B (k₀+1) Γ) : Hyp g o n (spent+1) 0 k₀ (unlock Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  apply (h j mem).relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Hyp.right (h : Hyp g o (n+1) spent B (k₀+1) Γ) : Hyp g o n 0 (B+1) k₀ (advanceTarget Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  have sat : Satisfies g o n j.left j.right
      ((if j.targetPending then 0 else spent) + (k₀+1)) ((if j.guarded then 0 else B) + (k₀+1)) :=
    fun {_} le => h j mem (Nat.le_trans le (by cases j.targetPending <;> simp))
  apply sat.relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Bounded.mono {j} (h : Bounded g Γ a₁ b₁ k₀) (le : k₀ ≤ j) :
    Bounded g Γ a₁ b₁ j :=
  fun o n spent B l r e hyp => h o n spent B (by omega) (by omega) e (hyp.mono le (by omega) (by omega))

theorem zeroSat : Satisfies g o 0 a₁ b₁ spent B := by
  intro m le ξ D t u fs gs a b suf _
  cases Nat.eq_zero_of_le_zero le
  trivial

theorem later {k} (tail : Bounded g (unlock Γ) a₁ b₁ k) (entries : EntriesOK g o n)
    (hyp : Hyp g o (n+1) spent B k₀ Γ) (small : k ≤ k₀) (room : spent + k₀ ≤ o.budget) :
    Satisfies g o n a₁ b₁ := by
  cases n with
  | zero => exact zeroSat
  | succ n =>
    apply tail o n 0 0 (by omega) (by omega) entries.down
    intro i m
    obtain ⟨j,mem,rfl⟩ := mem_map_elim m
    apply (hyp.down j mem).relax
    · dsimp only; split <;> omega
    · dsimp only; split <;> omega

theorem liftSat (prev : Satisfies g o n a₁ b₁ spent B)
    (step : ∀ {ξ D t u fs gs s z c}, AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs →
      Suffix g o (n+1) ξ D fs gs → Valid ξ t.tid D a₁.1.facts → Pick g o (Good g o n) ξ s z t u c → Win g o (Grade g o n) spent B ξ s z c) :
    Satisfies g o (n+1) a₁ b₁ spent B := by
  intro m le ξ D t u fs gs ht hu suf ok
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst m
    exact ⟨prev (Nat.le_refl _) ht hu suf.down ok,fun rely => step ht hu (suf.change rely.toExtends) (ok.change rely)⟩
  exact prev (Nat.le_of_lt_succ lt) ht hu suf ok

theorem build (step : ∀ {o n spent B ξ D t u fs gs s z c}, spent + k₀ ≤ o.budget → B + k₀ ≤ o.budget → EntriesOK g o n → Hyp g o (n+1) spent B k₀ Γ →
    AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs → Suffix g o (n+1) ξ D fs gs → Valid ξ t.tid D a₁.1.facts →
    Pick g o (Good g o n) ξ s z t u c → Win g o (Grade g o n) spent B ξ s z c) : Bounded g Γ a₁ b₁ k₀ := by
  intro o n spent B hl hr entries hyp
  induction n with
  | zero => exact liftSat zeroSat (step hl hr entries hyp)
  | succ n ih => exact liftSat (ih entries.down hyp.down) (step hl hr entries hyp)

open StructOpt (stripFeat width evalEq readSize movesEq stamps stampsPC)
abbrev Reads (x y : Point) := StructOpt.Reads x.toPoint y.toPoint
abbrev testReads (x y : Point) := StructOpt.testReads x.toPoint y.toPoint

theorem bindReal {vs} (h : Real ww D x t fs) (len : ds.length = vs.length) :
    Real ww (D.sets vs) (many x ds)
      {t with regs := Output.writes t.regs ds vs,deps := Output.clear t.deps ds} fs := by
  unfold Real; rw [manyReal]; exact h.bind len

theorem returnedReal {vs : List RawVal} (h : Real ww D x t fs) (src : RegDep t.acqView)
    (len : ds.length = vs.length) (len' : ds.length = rs.length) :
    Real ww (D.bind vs (rs.map src.get)) (many x ds)
      {t with regs := Output.writes t.regs ds vs,deps := Output.returned src t.deps ds rs} fs := by
  unfold Real; rw [manyReal]; exact h.returned src len len'

structure Both (g : World) (o : Options) (n : Nat) (ξ : Snap) (x y : Point) (t u : ThreadState) : Prop where
  tid : t.tid = u.tid
  done : t.completed = u.completed
  joined : t.joined = u.joined
  real : ∃ D fs gs, Real g.src.wordWidth D x t fs ∧ Real g.src.wordWidth D y u gs ∧ Valid ξ t.tid D x.facts ∧ Suffix g o n ξ D fs gs

structure Along (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point) (t u : ThreadState)
    : Prop extends Both g o n ξ x y t u where
  left : t.expr = e
  right : u.expr = f

variable {v w : ThreadState} {ds' : List Nat}

theorem Along.pc (h : Along g o n ξ e f x y t u) (i j) :
    Along g o n ξ i j x y {t with expr := i} {u with expr := j} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,D,_,_,a.pc _,b.pc _,val,suf⟩,rfl,rfl⟩

theorem Along.view (h : Along g o n ξ e f x y t u) : t.curView = u.curView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.cv.trans b.cv.symm

theorem Along.acq (h : Along g o n ξ e f x y t u) : t.acqView = u.acqView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.av.trans b.av.symm

theorem Along.rel (h : Along g o n ξ e f x y t u) : t.relView = u.relView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.rv.trans b.rv.symm

theorem Along.read (h : Along g o n ξ e f x y t u) (r : Reads x y rs ss) :
    rs.mapM t.regs.find? = ss.mapM u.regs.find? := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact r.same a b

theorem Along.deps (h : Along g o n ξ e f x y t u) (r : Reads x y rs ss) :
    rs.map t.deps.get = ss.map u.deps.get := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  obtain ⟨_,l,r⟩ := r
  exact (a.deps.read l).trans (b.deps.read r).symm

theorem Along.get (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.regs.find? i = u.regs.find? j := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact (r.uncons a b).1

theorem Along.dependency (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.deps.get i = u.deps.get j := (List.cons.inj (h.deps r)).1

theorem Along.eff (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.effView i = u.effView j := by rw [ThreadState.effView,ThreadState.effView,h.view,h.dependency r]

theorem Along.ptr (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.ptr i = u.ptr j := by rw [ThreadState.ptr,ThreadState.ptr,h.get r]

theorem Along.word (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.word i = u.word j := by rw [ThreadState.word,ThreadState.word,h.get r]

theorem Along.nat (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.nat i = u.nat j := by rw [ThreadState.nat,ThreadState.nat,h.word r]

theorem Along.addr (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) (raw) :
    Conc.address raw t i = Conc.address raw u j := by unfold Conc.address; rw [h.ptr r]

theorem Along.acquire (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.acquire v) (u.acquire v) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.acquire v,b.acquire v,val,
    suf.grow (View.left _ _) rfl suf.1⟩,h.left,h.right⟩

theorem Along.stores (h : Along g o n ξ e f x y t u) : t.storeView = u.storeView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  exact a.sv.trans b.sv.symm

theorem Along.advance (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.advance v) (u.advance v) := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := (h.acquire v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv.join v,sv := D.sv,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,congrArg (·.join v) a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,congrArg (·.join v) b.cv,b.av,b.rv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.wrote (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.wrote v) (u.wrote v) := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := (h.advance v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv.join v,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.rv,congrArg (·.join v) a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.rv,congrArg (·.join v) b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.releaseStores (h : Along g o n ξ e f x y t u) :
    Along g o n ξ e f x y {t with relView := t.relView.join t.storeView} {u with relView := u.relView.join u.storeView} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv,rv := D.rv.join D.sv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,(by have eq := congr (congrArg View.join a.rv) a.sv; exact eq),a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,(by have eq := congr (congrArg View.join b.rv) b.sv; exact eq),b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.set (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.write d) (y.write d') (t.set d v) (u.set d' v) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.set _ _,b.set _ _,val.raise _ _,suf⟩,h.left,h.right⟩

theorem Along.number (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.write d) (y.write d') (t.number d v) (u.number d' v) :=
  h.set _ _ _

theorem Along.derive (h : Along g o n ξ e f x y t u) (d d' v) (eq : t.deps.joinDeps rs = u.deps.joinDeps ss) :
    Along g o n ξ e f (x.write d) (y.write d') (t.derived d v rs) (u.derived d' v ss) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.derive _ _ _ eq,b.derive _ _ _ rfl,val.raise _ _,suf⟩,h.left,h.right⟩

theorem Along.bind (h : Along g o n ξ e f x y t u) (len : ds.length = ds'.length) (vs) :
    Runs (Along g o n ξ e f (many x ds) (many y ds')) (t.bindVals ds vs) (u.bindVals ds' vs) := by
  intro v hit
  have l : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := len.symm.trans l
  rw [Output.bindVals _ l] at hit
  cases hit
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨_,Output.bindVals _ l',⟨h.tid,h.done,h.joined,_,_,_,bindReal (x := x) a l,bindReal (x := y) b l',
    Valid.bind (x := x) val l (by rw [List.length_map]; exact l),
    suf.bind _ _⟩,h.left,h.right⟩

theorem Along.finish (h : Along g o n ξ e f x y t u)
    (sat : Satisfies g o n (x.clear,e) (y,f)) {v} : Post g o n ξ v t u := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  intro η arr
  exact sat.pair ⟨a,h.left⟩ ⟨b,h.right⟩ (suf.change arr.2.2.1) (val.stable arr.2.2.1)
    h.tid h.done h.joined

theorem Pick.along (p : Pick g o (Good g o n) ξ s z t u c)
    (a : AtPC g.src.wordWidth D (x,e) t fs) (b : AtPC g.src.wordWidth D (y,f) u gs) (suf : Suffix g o (n+1) ξ D fs gs) (val : Valid ξ t.tid D x.facts) :
    Along g o n ξ e f x y t u :=
  ⟨⟨p.tid.trans p.tid'.symm,p.left.1.trans p.right.1.symm,p.left.2.trans p.right.2.symm,
    _,_,_,a.toReal,b.toReal,val,suf.down⟩,a.pc,b.pc⟩

theorem Along.moves (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) :
    Runs (Along g o n ξ e f (many x ds) (many y ds')) (t.moves ds rs) (u.moves ds' ss) := by
  intro v hit
  have l : ds.length = rs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := (len.symm.trans l).trans read.length
  have deps := h.deps read
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  have rlen := read.length
  obtain ⟨_,p,q⟩ := read
  have v₁ := a.regs.read p
  have v₂ := b.regs.read q
  rw [movesEq v₁ l] at hit
  cases hit
  have left := returnedReal (x := x) a t.deps (l.trans (readSize v₁)) l
  rw [deps] at left
  exact ⟨_,movesEq v₂ l',⟨h.tid,h.done,h.joined,_,_,_,left,
    returnedReal (x := y) b u.deps (l'.trans (readSize v₂)) l',Valid.bind (x := x) val (l.trans (readSize v₁))
      (by rw [List.length_map,← rlen]; exact l),suf.bind _ _⟩,h.left,h.right⟩

theorem Suffix.stamped (suf : Suffix g o n ξ D fs gs) (a i vs) :
    Suffix g o n ξ (D.stamped a i vs) fs gs := by
  induction vs generalizing D i with
  | nil => exact suf
  | cons v vs ih =>
    rw [Data.stamped]
    apply ih
    exact suf.grow (View.left _ _) rfl suf.1

theorem Valid.stamped {x : Point} {vs : List RawVal} (h : Valid ξ tid D x.facts) (a i)
    (len : ds.length = vs.length) : Valid ξ tid (D.stamped a i vs) (many x ds).facts := by
  induction ds generalizing D x vs i with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [Data.stamped]
      apply ih (x := x.write d) _ _ (Nat.succ.inj len)
      exact h.raise _ _

theorem stampReal {vs : List RawVal} (h : Real ww D x t fs) (a i)
    (l : ds.length = vs.length) (d : RegDep t.acqView)
    (ok : ∀ k, k ∉ ds → d.get k = t.deps.get k) :
    Real ww (D.stamped a i vs) (many x ds)
      (stamps ds i a {t with regs := Output.writes t.regs ds vs, deps := d}) fs := by
  unfold Real; rw [manyReal]; exact h.stamped a i l d ok
theorem Along.stamp (h : Along g o n ξ e f x y t u) (l : ds.length = ds'.length)
    {vs} (len : ds.length = vs.length) (a) :
    Along g o n ξ e f (many x ds) (many y ds')
      (stamps ds 0 a {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds})
      (stamps ds' 0 a {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'}) := by
  obtain ⟨D,_,_,p,q,val,suf⟩ := h.real
  have clear {av} (d : RegDep av) (ds : List Nat) (k) (m : k ∉ ds) :
      (Output.clear d ds).get k = d.get k := by
    induction ds generalizing d with
    | nil => rfl
    | cons r ds ih =>
      rw [Output.clear,List.foldl_cons]
      refine (ih (d.erase r) (fun h => m (.tail _ h))).trans ?_
      dsimp only [RegDep.erase,RegDep.get]
      rw [SortedMap.find?_erase_ne _ (show k ≠ r from fun e => m (e ▸ List.mem_cons_self))]
  have ⟨i,pc⟩ := stampsPC {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds} ds 0 a
  have ⟨j,pc'⟩ := stampsPC {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'} ds' 0 a
  exact ⟨⟨i.1.trans (h.tid.trans j.1.symm),i.2.1.trans (h.done.trans j.2.1.symm),
    i.2.2.trans (h.joined.trans j.2.2.symm),_,_,_,stampReal (x := x) p a 0 len _ (clear _ _),
    stampReal (x := y) q a 0 (l.symm.trans len) _ (clear _ _),by rw [i.1]; exact Valid.stamped (x := x) val a 0 len,suf.stamped _ _ _⟩,pc.trans h.left,pc'.trans h.right⟩

def Next (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : Conc.Change) := Match (Good g o n ξ) a.1 b.1 ∧
  Along g o n ξ e f x y a.2.1 b.2.1 ∧ b.2.2 ≠ .stackOverflow ∧ observeAction a.2.2 = observeAction b.2.2

theorem doneStep {act act'} (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (Next g o n ξ e f x y) (some (s,t,act)) (some (z,u,act')) :=
  Runs.pure ⟨sh,h,ne,obs⟩

def exec (p : Prog) (ft : FuncTypes) (mm : MmioOracle) (lim : Nat) (c : SchedChoice)
    (s : ConcState) (t : ThreadState) : Instr → Option Conc.Change
  | .pure op args d => do return (s,t.derived d (← Conc.evalPure p.wordWidth ft s.heap.raw t args op) args,.pure)
  | .ghost op => Conc.ghost p.wordWidth ft s t op
  | .mem op => Conc.memory p ft lim c s t op
  | .effect op => Conc.effect p.wordWidth ft mm c s t op

def demand (p : Prog) (s : ConcState) (t : ThreadState) (c : SchedChoice) : Instr → Prop
  | .effect (.atomicLoad ty ord _ r ..) => c.pickTs = 0 ∨
      (Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord).isSome = true
  | .effect (.atomicCas ty weak succ fail _ r _ exp ..) =>
      CasChoice p s t c ty weak succ fail r exp
  | .mem (.pushStack n a ..) =>
      ∀ addr, c.allocAddr = some addr → (s.heap.raw.allocBlock p.wordWidth addr n a true).isSome = true
  | _ => True

variable {i₁ i₂ : Instr} {x' y' : Point}

theorem execEq (pc : t.expr = .step i₁ e) (ft mm ext lim s c) :
    Conc.transition p ft mm ext lim s t c = exec p ft mm lim c s {t with expr := e} i₁ := by
  rw [Conc.transition,pc]
  cases i₁ <;> rfl

theorem stepChoice (pc : t.expr = .step i₁ e) (status : s.status = .running)
    (get : s.threads.find? c.tid = some t) (tid : t.tid = c.tid) (act : Active t) :
    AdmissibleChoice p s c ↔ demand p s t c i₁ := by
  constructor
  · rintro ⟨_,_,hit,_,_,_,ok⟩
    cases hit.symm.trans get
    rw [pc] at ok
    cases i₁ <;> try exact ok
    all_goals rename_i op; cases op <;> exact ok
  intro ok
  refine ⟨status,_,get,tid,act.1,act.2,?_⟩
  rw [pc]
  cases i₁ <;> try exact ok
  all_goals rename_i op; cases op <;> exact ok

def Enable (g : World) (ft ft' : FuncTypes) (x y : Point) (i j : Instr) :=
  ∀ {o n ξ e f t u s z c}, Pick g o (Good g o n) ξ s z t u c → Along g o n ξ e f x y t u →
    g.left.get t.funcId = some ft → g.right.get u.funcId = some ft' →
    demand g.dst z u c j → demand g.src s t c i

def StepSim (g : World) (ft ft' : FuncTypes) (x y x' y' : Point) (i j : Instr) :=
  ∀ {o n ξ e f t u s z c}, Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
    Runs (Next g o n ξ e f x' y') (exec g.src ft o.mm (o.bound g.src.wordWidth) c s t i)
      (exec g.dst ft' o.mm o.limit c z u j)

theorem joinEq (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss) :
    t.deps.joinDeps rs = u.deps.joinDeps ss := by
  have eq := h.deps read
  clear read
  induction rs generalizing ss with
  | nil => cases ss <;> first | rfl | cases eq
  | cons r rs ih =>
    cases ss with
    | nil => cases eq
    | cons i ss => rw [RegDep.joinDeps,RegDep.joinDeps,(List.cons.inj eq).1,ih (List.cons.inj eq).2]

theorem Valid.add {z : Fact} (h : Valid ξ tid D L) (ok : z.ok ξ tid D) :
    Valid ξ tid D (L.add z) := by
  intro w m
  rcases Store.added m with rfl | m
  · exact ok
  exact h _ m

def cleanArgs (x : Point) (rs : List Nat) := rs.all fun r =>
  match x.file.lookup r with
  | none => false
  | some i => decide (Fact.clean i ∈ x.facts)

def pureDest (x : Point) (rs : List Nat) (d : Nat) :=
  if cleanArgs x rs then (x.write d).add (.clean 0) else x.write d

theorem cleanDeps (a : Real ww D x t fs) (ok : Valid ξ t.tid D x.facts) (h : cleanArgs x rs = true) :
    t.deps.joinDeps rs = .empty := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp h
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i idx get
    have dep : D.dep idx = .empty := ok _ (of_decide_eq_true hit)
    rw [RegDep.joinDeps,ih rest,a.deps _ _ get,dep,View.join_empty]

theorem Along.pureDest (h : Along g o n ξ e f x y t u) (d d' v)
    (eq : t.deps.joinDeps rs = u.deps.joinDeps ss) :
    Along g o n ξ e f (pureDest x rs d) (y.write d') (t.derived d v rs) (u.derived d' v ss) := by
  unfold Replay.pureDest
  split
  · rename_i ok
    obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
    have dep := cleanDeps (x := x) a val ok
    exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.derive _ _ _ dep,b.derive _ _ _ (eq.symm.trans dep),
      (val.raise _ .empty).add rfl,suf⟩,h.left,h.right⟩
  exact h.derive _ _ _ eq

theorem pureStep {op op' d d'} (read : Reads x y rs ss) (same : stripFeat op = stripFeat op')
    (ty : width ft op rs = width ft' op' ss) :
    StepSim g ft ft' x y (pureDest x rs d) (y.write d') (.pure op rs d) (.pure op' ss d') := by
  intro o n ξ e f t u s z c sh h
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  dsimp only [exec]
  rw [← g.width,evalEq a b read same ty,sh.heap]
  apply Runs.same
  intro _
  exact doneStep sh (h.pureDest _ _ _ (joinEq h read)) (fun bad => nomatch bad)

def misses (r : Nat) (rs : List Nat) := rs.all fun i => !(i == r)

theorem missesNotMem (h : misses i rs = true) : i ∉ rs := by
  intro m
  have ne := allOk h _ m
  change (!Nat.beq i i) = true at ne
  rw [Nat.beq_refl] at ne; contradiction

def checkUse (r k : Nat) : (e : Expr) → Option {one : Nat // Prefix.Use r one k e}
  | .step op e =>
    let direct : Option {one : Nat // Prefix.Use r one k (.step op e)} :=
      match op with
      | .mem (.load i one j _ _ [_] none) =>
        if h : i = r ∧ j = k then some ⟨one,by
          obtain ⟨rfl,rfl⟩ := h; exact .read (out := none)⟩ else none
      | .mem (.take i one j out _ _ [_] none) =>
        if h : i = r ∧ j = k then some ⟨one,by
          obtain ⟨rfl,rfl⟩ := h; exact .read (out := some out)⟩ else none
      | _ => none
    match direct with
    | some a => some a
    | none => do
      if ok : preservesWrite op = true then
        let a ← checkUse r k e
        if h : misses r (Ports.instr op).vals = true ∧ misses a.val (Ports.instr op).vals = true ∧
            misses k (Ports.instr op).caps = true then
          some ⟨a.val,.next ok (missesNotMem h.1) (missesNotMem h.2.1) (missesNotMem h.2.2) a.property⟩
        else none
      else none
  | _ => none

theorem useAd {r one k} (use : Prefix.Use r one k t.expr)
    (get : s.threads.find? c.tid = some t) (tid : t.tid = c.tid) (run : s.status = .running)
    (live : Active t) : AdmissibleChoice p s c := by
  generalize eq : t.expr = e at use
  cases use with
  | @read out _ _ _ _ => apply (stepChoice eq run get tid live).mpr; cases out <;> trivial
  | @next op e ok _ _ _ _ =>
    apply (stepChoice eq run get tid live).mpr
    cases op <;> try trivial
    all_goals rename_i op _ _ _; cases op <;> first | trivial | cases ok

def supported (x : Point) (ft : FuncTypes) (e : Expr) : Fact → Bool
  | .write i _ rep al r k =>
    decide (x.file.lookup r = some i) && exclusive ft r k &&
    (match ft.valTy r with
    | some (.ptr (.bits b a) ..) => decide (b = rep ∧ a = al)
    | _ => false) && (checkUse r k e).isSome
  | _ => true

def refresh (x : Point) (ft : FuncTypes) (e : Expr) :=
  {x with facts := x.facts.filterWrites (supported x ft e)}

theorem recover {l off bs rep al r k} (h : supported x ft e (.write i j rep al r k) = true)
    (hist : ∃ env, History g.src g.left env ξ.state ξ.ghost)
    (lt : g.left.get x.scope.id = some ft)
    (a : AtPC g.src.wordWidth D (x,e) t fs) (live : Active t)
    (get : ξ.state.threads.find? t.tid = some t) (run : ξ.state.status = .running)
    (ptr : D.val i = .ptr l off) (len : List.length bs = rep.byteSize)
    (rd : ξ.state.heap.raw.readBytes l off bs.length = some bs) : Held ξ t.tid l off bs := by
  obtain ⟨env,hist⟩ := hist
  obtain ⟨h,used⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,ty⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨value,ex⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨one,use⟩ : ∃ one, Prefix.Use r one k e := by
    cases huse : checkUse r k e with
    | none => rw [huse] at used; contradiction
    | some a => exact ⟨a.val,a.property⟩
  have ctx : Prefix.Use r one k t.expr := by rw [a.pc]; exact use
  let c : SchedChoice := {tid := t.tid}
  have ad := useAd (p := g.src) (c := c) ctx get rfl run live
  have table : g.left.get t.funcId = some ft := by rw [a.id]; exact lt
  have p : t.ptr r = some (l,off) := by
    rw [ThreadState.ptr,a.regs.get (of_decide_eq_true value),ptr]; rfl
  split at ty <;> try contradiction
  rename_i tyR
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ty
  rw [len] at rd
  exact ⟨Prefix.ownedAt hist ad get table ctx ex tyR p rd,_,get,live.1⟩

theorem Along.resume (h : Along g o n ξ e f x y t u) {v : ConcState}
    (lt : g.left.get x.scope.id = some ft)
    (raw : v.heap.raw = ξ.state.heap.raw)
    (sat : Satisfies g o n (refresh x ft e,e) (y,f) spent B) :
    ∀ η, Arrived g ξ η (install v t.tid t) → Pair (Grade g o n spent B η) t u := by
  obtain ⟨D,fs,gs,a,b,val,suf⟩ := h.real
  intro η arr
  obtain ⟨eq,hist,ext,run⟩ := arr
  refine ⟨h.tid,h.done,h.joined,h.view,?_⟩
  intro live as
  have act : Active t := ⟨h.done.trans live.1,h.joined.trans live.2⟩
  refine (sat.pair ⟨a,h.left⟩ ⟨b,h.right⟩ (suf.change ext) ?_ h.tid h.done h.joined).active live as
  intro z m
  obtain ⟨m,check⟩ := (Store.filtered (f := supported x ft e) (by
    intro z st; cases z <;> first | rfl | cases st)).mp m
  cases z <;> try exact val.stable ext _ (Store.mem_clear.mpr ⟨m,rfl⟩)
  case write =>
    obtain ⟨_,_,_,ptr,dep,len,old,decode⟩ := val _ m
    refine ⟨_,_,_,ptr,dep,len,recover (x := x) check hist lt ⟨a,h.left⟩ act ?_ ?_ ptr len ?_,decode⟩
    · rw [eq,install,SortedMap.find?_insert_same]
    · rw [eq]; exact run
    rw [eq,install]; dsimp only; rw [raw]; exact old.1.read

theorem Arrived.id {v i} (h : Arrived g a b (install v i t)) : t.tid = i := by
  obtain ⟨env,hist⟩ := h.2.1
  have link := hist.valid.threads _ (packLogExt_refl _) i
  unfold ConcGhost.ThreadAt at link
  rw [h.1,install,SortedMap.find?_insert_same] at link
  generalize b.ghost.threads.find? i = x at link
  cases link with
  | some link => exact link.1

def afterStep (g : World) (op : Instr) (x : Point) (e : Expr) :=
  if preservesWrite op then
    match g.left.get x.scope.id with
    | some ft => refresh x ft e
    | none => x.clear
  else x.clear

theorem instrCorr (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (ad : Enable g ft ft' x y i₁ i₂) (sim : StepSim g ft ft' x y x' y' i₁ i₂)
    (tail : Corr g (unlock Γ) (afterStep g i₁ x' e,e) (y',f)) : Corr g Γ (x,.step i₁ e) (y,.step i₂ f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  apply pick.sync l r ((stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    (ad pick h l r ok))
  intro v w act tr
  have src := tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  obtain ⟨⟨_,_,_⟩,run,sh,post,ne⟩ := sim pick.rel (h.pc e f) _ tr

  refine ⟨_,_,_,run,sh,?_,ne⟩
  have sat := later tail entries hyp (Nat.le_refl _) capL
  unfold afterStep at sat
  split at sat
  · rename_i ok
    split at sat
    · rename_i fty table
      have raw := Prefix.raw (ft := ft) ok ht.pc _ src
      rw [← pick.current] at raw
      intro η arr
      have id := arr.id
      rw [← id] at arr
      exact post.resume table raw sat _ arr
    exact post.finish sat
  exact post.finish sat

open CertTransport (Logged)

abbrev TraceGo (g : World) (Γ : List Goal) := ∀ a b, Logged (Corr g Γ a b)
abbrev TraceRecur (g : World) := Bool → ∀ Γ, TraceGo g Γ

abbrev Go (g : World) (Γ : List Goal) := ∀ a b, Check (Corr g Γ a b)

@[inline] def plainGo (go : Go g Γ) : TraceGo g Γ := fun a b => .plain (go a b)

@[inline] def unaryGo (go : TraceGo g Γ) : TraceGo g Γ :=
  fun a b => (go a b).via .unary

@[inline] def leftGo (go : TraceGo g Γ) (i : Nat) : TraceGo g Γ :=
  fun a b => (go a b).via (.left i)

def stepCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Logged (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (sim.along (go (afterStep g i₁ x' e,e) (y',f))).implies fun h => instrCorr lt rt ad h.1 h.2

@[inline] def stepCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Check (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (stepCheckLog (plainGo go) lt rt e f x' y' ad sim).toCheck

theorem Pick.overflow (p : Pick g o (Good g o n) ξ s z t u c)
    (lt : g.left.get t.funcId = some ft) (rt : g.right.get u.funcId = some ft')
    (ad : AdmissibleChoice g.src s c)
    (left : o.large = false → ∃ w, Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c =
      some ({s with status := .trapped},w,.stackOverflow))
    (right : o.large = true → ∃ w, Conc.transition g.dst ft' o.mm o.ext o.limit z u c =
      some ({z with status := .trapped},w,.stackOverflow)) : Win g o (Grade g o n) spent B ξ s z c := by
  left
  unfold Stop
  split
  · rename_i eq
    obtain ⟨w,tr⟩ := right eq
    refine ⟨install {z with status := .trapped} c.tid w,⟨c.tid,.stackOverflow⟩,?_,rfl⟩
    change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled p.ad p.dst rt,tr]
  rename_i eq
  obtain ⟨w,tr⟩ := left (Bool.eq_false_iff.mpr eq)
  refine Execution.quietHit (u := install {s with status := .trapped} c.tid w)
    (ev := ⟨c.tid,.stackOverflow⟩) ad ?_ rfl
  change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _
  rw [enabled ad p.src lt,tr]

theorem Satisfies.restrict {m} (sat : Satisfies g o n a₁ b₁) (le : m ≤ n) : Satisfies g o m a₁ b₁ :=
  fun {_} h => sat (Nat.le_trans h le)

open StructOpt (livePairs slotRead slotBytes clearGrow constStamp
  elem eitherTrue atomicWidth noop noopEq mapSame apart apartOK)
variable {R : Pairing} {s' : ConcState}
theorem Along.release (h : Along g o n ξ e f x y t u) :
    Along g o n ξ e f x y {t with relView := t.curView} {u with relView := u.curView} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with rv := D.cv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.cv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.cv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem barrier (sh : Match R s s') (h : Along g o n ξ e f x y t u) (kind) :
    Match R (Conc.barrier s t kind).1 (Conc.barrier s' u kind).1 ∧
    Along g o n ξ e f x y (Conc.barrier s t kind).2 (Conc.barrier s' u kind).2 := by
  let v := if Verify.gaining kind then t.advance t.acqView else t
  let w := if Verify.gaining kind then u.advance u.acqView else u
  have mid : Along g o n ξ e f x y v w := by
    unfold v w
    rw [h.acq]
    split
    · exact h.advance _
    exact h
  have glob : Match R
      {s with threads := broadcast (live s.threads.entries) v.curView s.threads}
      {s' with threads := broadcast (live s'.threads.entries) w.curView s'.threads} ∧
      Along g o n ξ e f x y
        {v.advance (combined (live s.threads.entries) v.curView) with
          relView := (v.advance (combined (live s.threads.entries) v.curView)).curView}
        {w.advance (combined (live s'.threads.entries) w.curView) with
          relView := (w.advance (combined (live s'.threads.entries) w.curView)).curView} := by
    rw [mid.view,(livePairs sh).combine]
    exact ⟨(livePairs sh).send _ sh,(mid.advance _).release⟩
  have seq {g₁ g' : ViewHeap} (he : g₁ = g') :
      Match R {s with heap := {g₁ with scFenceView := (v.advance g₁.scFenceView).curView}}
        {s' with heap := {g' with scFenceView := (w.advance g'.scFenceView).curView}} ∧
      Along g o n ξ e f x y
        {v.advance g₁.scFenceView with relView := (v.advance g₁.scFenceView).curView}
        {w.advance g'.scFenceView with relView := (w.advance g'.scFenceView).curView} := by
    subst g'
    refine ⟨?_,(mid.advance _).release⟩
    rw [(mid.advance g₁.scFenceView).view]
    exact sh.memory _
  cases kind <;> first | exact glob | exact ⟨sh,mid⟩ | skip
  rename_i ord _
  cases ord <;> first | exact ⟨sh,mid⟩ | exact ⟨sh,mid.release⟩ | exact seq sh.heap | exact ⟨sh,mid.releaseStores⟩

theorem Along.pick (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) (heap k ts ord) :
    Conc.pick heap t i k ts ord = Conc.pick heap u j k ts ord := by
  unfold Conc.pick
  rw [h.ptr r,h.eff r]

def Observed (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState) :=
  Match (Good g o n ξ) a.1 b.1 ∧ Along g o n ξ e f x y a.2 b.2

theorem observeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (_r : Reads x y [i] [j]) (len : ds.length = ds'.length) (ord msg vs) :
    Runs (Observed g o n ξ e f (many x ds) (many y ds')) (Conc.observe s t i ord msg ds vs)
      (Conc.observe z u j ord msg ds' vs) := by
  unfold Conc.observe
  let a := msg.stamp
  have mid := h.advance a
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  have size' := len.symm.trans size
  obtain ⟨w,bind',post⟩ := mid.bind len vs v bind
  dsimp only
  unfold a at bind'
  rw [bind',Simulation.someBind]
  cases ord <;> cases run
  all_goals first
    | exact ⟨_,rfl,sh,post.advance _⟩
    | skip
  case seqCst =>
    rw [sh.heap]
    refine ⟨_,rfl,?_,post.advance _⟩
    exact sh.memory _
  all_goals
    rw [Output.bindVals _ size] at bind
    rw [Output.bindVals _ size'] at bind'
    cases bind; cases bind'
    refine ⟨_,rfl,sh,?_⟩
    dsimp only [ThreadState.acquire]
    rw [clearGrow,clearGrow,constStamp _ _ _ 0,constStamp _ _ _ 0]
    exact (mid.acquire _).stamp len size _

def Published (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState × MemMsg) :=
  Match (Good g o n ξ) a.1 b.1 ∧ Along g o n ξ e f x y a.2.1 b.2.1

theorem publishEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (r : Reads x y [i] [j]) (ord bs) :
    Runs (Published g o n ξ e f x y) (Conc.publish s t i ord bs) (Conc.publish z u j ord bs) := by
  unfold Conc.publish
  rw [h.ptr r,sh.heap,h.tid]
  apply Runs.same; rintro ⟨l,off⟩
  apply Runs.same; intro ph
  let sc := decide (ord = SyncOrder.seqCst)
  let v := if sc then t.advance z.heap.scFenceView else t
  let w := if sc then u.advance z.heap.scFenceView else u
  have mid : Along g o n ξ e f x y v w := by
    unfold v w; split
    · exact h.advance _
    exact h
  have cur := mid.view
  have rel := mid.rel
  unfold v w sc at cur rel
  dsimp only
  rw [cur,rel]
  split
  · apply Runs.same
    rintro ⟨_,_⟩
    exact Runs.pure ⟨sh.memory _,mid.wrote _⟩
  exact Runs.fail

/-! ## Heap access and hardware stack accounting -/

theorem loadEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (len : ds.length = ds'.length) :
    Runs (Next g o n ξ e f (many x ds) (many y ds')) (Conc.load g.src.wordWidth ft s t i ds)
      (Conc.load g.src.wordWidth ft' z u j ds') := by
  unfold Conc.load
  rw [h.ptr read,sh.heap,h.eff read,h.dependency read]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same
  rintro ⟨l,r⟩
  apply Runs.same; intro _
  apply Runs.same; intro _
  apply Runs.same; intro vs
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ size] at bind
  cases bind; cases run
  rw [Output.bindVals _ (len.symm.trans size)]
  exact ⟨_,rfl,sh,h.stamp len size (fun k =>
    let off := slotByteOff g.src.wordWidth r k
    let init := (z.heap.sliceInit.find? (l,off)).getD .empty
    let origin := ((z.heap.fieldOrigins.lookupSlot g.src.wordWidth l r k).map SlotOrigin.originView).getD .empty
    ((u.deps.get j).join init).join origin),(fun bad => nomatch bad),rfl⟩

theorem storeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (delta bs) :
    Runs (Next g o n ξ e f x y) (Conc.store s t i delta bs) (Conc.store z u j delta bs) := by
  unfold Conc.store
  rw [h.ptr read,h.tid,sh.heap]
  apply Runs.same; rintro ⟨_,_⟩
  apply Runs.same; rintro ⟨_,_⟩
  exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)

theorem writeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (vals : Reads x y rs ss) :
    Runs (Next g o n ξ e f x y) (do
      let .ptr ty .. ← ft.valTy i | none
      Conc.store s t i 0 (← Conc.encode g.src.wordWidth s.heap.raw ty (← rs.mapM t.regs.find?))) (do
      let .ptr ty .. ← ft'.valTy j | none
      Conc.store z u j 0 (← Conc.encode g.src.wordWidth z.heap.raw ty (← ss.mapM u.regs.find?))) := by
  rw [h.read vals,sh.heap]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same; intro _
  apply Runs.same; intro _
  exact storeEq sh h read _ _

theorem Along.foldSet (h : Along g o n ξ e f x y t u) (len : ds.length = ds'.length) (v) :
    Along g o n ξ e f (many x ds) (many y ds')
      (ds.foldl (fun t d => t.set d v) t) (ds'.foldl (fun t d => t.set d v) u) := by
  induction ds generalizing ds' x y t u with
  | nil => cases ds' <;> first | exact h | cases len
  | cons d ds ih =>
    cases ds' with
    | nil => cases len
    | cons d' ds' => exact ih (ds' := ds') (y := y.write d') (u := u.set d' v) (h.set d d' v) (Nat.succ.inj len)

theorem Along.unpack {zs zs' : List Nat} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) (zero : zs.length = zs'.length) :
    Runs (Along g o n ξ e f (many (many x ds) zs) (many (many y ds') zs'))
      (t.unpack rs ds zs) (u.unpack ss ds' zs') := by
  unfold ThreadState.unpack
  rw [len]
  apply Runs.thenRun (h.moves (read.take _) len)
  intro _ _ mid
  exact Runs.pure (mid.foldSet zero _)

theorem Along.move (h : Along g o n ξ e f x y t u) (read : Reads x y [i] [j]) (d d') :
    Runs (Along g o n ξ e f (x.write d) (y.write d')) (t.moves [d] [i]) (u.moves [d'] [j]) :=
  h.moves (ds := [d]) (ds' := [d']) read rfl

theorem Along.split (h : Along g o n ξ e f x y t u) (a b d a' b' d' i k) :
    Along g o n ξ e f (many x [a,b,d]) (many y [a',b',d'])
      (t.splitIndex a b d i k) (u.splitIndex a' b' d' i k) :=
  ((h.number a a' _).set b b' _).number d d' _

theorem Along.field (h : Along g o n ξ e f x y t u) (a b d d' l r fld)
    (eq : t.deps.get i = u.deps.get j) :
    Along g o n ξ e f (many x [a,b]) (many y [d,d'])
      (t.field l r i a b fld) (u.field l r j d d' fld) :=
  (h.derive a d _ (rs := [i]) (ss := [j]) (by dsimp only [RegDep.joinDeps]; rw [eq])).set b d' _

def Point.depth (x : Point) (k : Nat) := {x with toPoint := x.toPoint.depth k}
def Point.push (x : Point) := x.depth (x.scope.hwDepth+1)
def Point.pop (x : Point) := x.depth (x.scope.hwDepth-1)

theorem Along.push (h : Along g o n ξ e f x y t u) (l k) (room : u.stackUsed+k ≤ o.limit) :
    Along g o n ξ e f x.push y.push
      {t with hwStack := (l,k)::t.hwStack,stackUsed := t.stackUsed+k}
      {u with hwStack := (l,k)::u.hwStack,stackUsed := u.stackUsed+k} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  refine ⟨⟨h.tid,h.done,h.joined,_,_,_,a.push _ _,b.push _ _,
    val,suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩
  rw [b.used] at room
  change D.base + (StructOpt.hwStackBytes D.hw+k) ≤ _
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) room

theorem popEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (depth : 0 < y.scope.hwDepth) :
    Runs (Next g o n ξ e f x.pop y.pop) (Conc.free s t i true) (Conc.free z u j true) := by
  unfold Conc.free
  rw [h.ptr read,sh.heap]
  apply Runs.same
  rintro ⟨_,_|_⟩
  case succ => exact Runs.fail
  iterate 3 (apply Runs.same; intro _)
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  have l := a.flat
  have r := b.flat
  cases eq : t.hwStack with
  | nil => exact Runs.fail
  | cons p xs =>
    obtain ⟨k,v⟩ := p
    rw [eq] at l
    cases eq' : u.hwStack with
    | nil => rw [← b.hw,eq'] at depth; cases depth
    | cons p ys =>
      rw [eq'] at r
      cases (List.cons.inj (l.trans r.symm)).1
      dsimp only
      apply Runs.same
      intro _
      refine doneStep (sh.memory _) ⟨⟨h.tid,h.done,h.joined,_,_,_,a.pop eq,b.pop eq',
        val,suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩ (fun bad => nomatch bad)
      apply Nat.le_trans _ suf.1
      change D.base + StructOpt.hwStackBytes D.hw.tail ≤ D.base + StructOpt.hwStackBytes D.hw
      rw [← l]; exact Nat.add_le_add_left (Nat.le_add_right ..) _

def stackDest (x : Point) (a b d : Nat) := ((many x [a,b,d]).add (.clean 1))

theorem Along.stack (h : Along g o n ξ e f x y t u) (a b d a' b' d' l k) :
    Along g o n ξ e f (stackDest x a b d) (many y [a',b',d'])
      (((t.number a k).set b (.ptr l 0)).set d .zeroSlot)
      (((u.number a' k).set b' (.ptr l 0)).set d' .zeroSlot) := by
  obtain ⟨_,_,_,p,q,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,((p.set _ _).set _ _).set _ _,((q.set _ _).set _ _).set _ _,
    (((val.raise _ .empty).raise _ .empty).raise _ .empty).add rfl,suf⟩,h.left,h.right⟩

theorem Along.alloc (h : Along g o n ξ e f x y t u) (a b d a' b' d' l k) :
    Along g o n ξ e f (many x [a,b,d]) (many y [a',b',d'])
      (((t.number a k).set b (.ptr l 0)).set d .zeroSlot)
      (((u.number a' k).set b' (.ptr l 0)).set d' .zeroSlot) :=
  ((h.number a a' _).set b b' _).set d d' _

theorem pushCorr {k al cell lo hi st a b d top ot fr m cell' lo' hi' st' a' b' d' top' ot' fr' m'}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (xs : x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth) (ys : y.stack = [])
    (tail : Corr g (unlock Γ) ((stackDest x a b d).push.clear,e) ((many y [a',b',d']).push,f)) :
    Corr g Γ (x,.step (.mem (.pushStack k al cell lo hi st a b d top ot fr m)) e)
      (y,.step (.mem (.pushStack k al cell' lo' hi' st' a' b' d' top' ot' fr' m')) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  have ad : AdmissibleChoice g.src s c := by
    apply (stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    dsimp only [demand]; rw [pick.rel.heap,g.width]; exact ok
  let addr := c.allocAddr.getD (paddedStackBytes z.nextAddr al)
  let over := fun (used lim : Nat) => (used + paddedStackBytes k al > lim || addr+k ≥ g.src.wordWidth.maxAddr)
  have size := hu.toReal.size ys
  have used : t.stackUsed = u.stackUsed + x.stack.length * callFrameOverhead g.src.wordWidth := by
    rw [size]; exact ht.used
  by_cases hit : over u.stackUsed o.limit = true
  · apply pick.overflow l r ad
    · intro small
      have eq : over t.stackUsed (o.bound g.src.wordWidth) = true := by
        unfold over at hit ⊢
        rw [Options.bound,small,ite_eq_right (by decide : ¬ false = true),used,Nat.add_right_comm]
        rcases eitherTrue.mp hit with a | b
        · exact eitherTrue.mpr (.inl (decide_eq_true
            (Nat.lt_of_lt_of_le (of_decide_eq_true a) (Nat.le_add_right ..))))
        exact eitherTrue.mpr (.inr b)
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left eq,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro _
    rw [execEq hu.pc]
    dsimp only [exec,Conc.memory]
    rw [← g.width,ite_eq_left hit]; exact ⟨_,rfl⟩
  have room : u.stackUsed + paddedStackBytes k al ≤ o.limit :=
    Nat.le_of_not_gt (fun gt => hit (eitherTrue.mpr (.inl (decide_eq_true gt))))
  by_cases left : over t.stackUsed (o.bound g.src.wordWidth) = true
  · apply pick.overflow l r ad
    · intro _
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left left,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro large
    rcases eitherTrue.mp left with a | b
    · have le : t.stackUsed + paddedStackBytes k al ≤ (o.bound g.src.wordWidth) := by
        rw [used,Nat.add_right_comm,Options.bound,ite_eq_left large]
        exact Nat.add_le_add room xs
      exact False.elim (Nat.not_lt_of_ge le (of_decide_eq_true a))
    exact False.elim (hit (eitherTrue.mpr (.inr b)))
  apply pick.sync l r ad
  intro v w act tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  dsimp only [exec,Conc.memory] at tr ⊢
  rw [pick.rel.nextAddr,ite_eq_right left,Conc.allocate,pick.rel.heap,pick.rel.nextAddr] at tr
  rw [← g.width,ite_eq_right hit,Conc.allocate]
  obtain ⟨⟨loc,heap⟩,get,tr⟩ := option_bind_some tr
  cases tr
  rw [get]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,
    (((h.pc e f).stack a b d a' b' d' loc k).push loc _ room).finish (later tail entries hyp (Nat.le_refl _) capL),
    (fun bad => nomatch bad),rfl⟩
def checkGhostLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Logged (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f))
  | .castPosVal d _ i _, .castPosVal d' _ i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .castMem _ d i .., .castMem _ d' i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .uncastMem d i _, .uncastMem d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .deposit d _ i .., .deposit d' _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        rw [h.ptr r1]
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .alignStep d .., .alignStep d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .alignWeaken d .., .alignWeaken d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .promoteAtomic i _ _ _ a, .promoteAtomic i' _ _ _ a' =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap,h.addr r1,h.view,h.tid]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.same; rintro ⟨_,_,_⟩
            exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)
          exact Runs.fail))
    else .reject
  | .demoteAtomic i _ a .., .demoteAtomic i' _ a' .. =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | a,b =>
    if ok : noop a = true ∧ noop b = true then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial) (accept (by
        intro o n ξ e f t u s z c sh h
        rw [exec,exec,noopEq g.src.wordWidth ok.1,noopEq g.dst.wordWidth ok.2]
        exact doneStep sh h (fun bad => nomatch bad)))
    else .reject

@[inline] def checkGhost (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Check (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f)) :=
  fun i j => (checkGhostLog (plainGo go) lt rt e f i j).toCheck

/-! ## Pack construction and elimination -/

def packed (x : Point) (slots vs : List Nat) (tag : Option Nat) :=
  let y := many (many x (slots.take vs.length)) (slots.drop vs.length)
  tag.elim y (fun d => y.write d)

theorem casEnable {ty weak succ fail scope scope' one one' des des' ok ok' cap sync tgt feat pack
    cap' sync' tgt' feat' pack'} (r : Reads x y [i] [j]) (args : Reads x y rs ss)
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) :
    Enable g ft ft' x y
      (.effect (.atomicCas ty weak succ fail scope i one rs des ds ok cap sync tgt feat pack))
      (.effect (.atomicCas ty weak succ fail scope' j one' ss des' ds' ok' cap' sync' tgt' feat' pack')) := by
  intro o n ξ e f t u s z c p h lt rt ad
  rcases ad with zero | ⟨m,get,test⟩
  · exact .inl zero
  refine .inr ⟨m,by rw [p.rel.heap,g.width,h.pick r]; exact get,?_⟩
  intro ts ft₀ old vs col lookup read vals
  cases col.symm.trans p.col
  cases lookup.symm.trans lt
  rw [p.rel.heap,slotRead g.src.wordWidth eq,g.width] at read
  rw [h.read args] at vals
  rw [p.rel.heap,h.eff r,g.width]
  exact test _ _ old vs p.col' rt read vals

theorem preserved (r : Reads x y [i] [j]) (len : ds.length = ds'.length)
    (l : i ∉ ds) (b : j ∉ ds') : Reads (many x ds) (many y ds') [i] [j] := by
  unfold Reads; rw [manyReal,manyReal]; exact r.preserve len l b

theorem casEq {ty exp des exp' des'} (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (r : Reads x y [i] [j]) (args : Reads x y exp exp') (vals : Reads x y des des')
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) (len : ds.length = ds'.length)
    (l : i ∉ ds) (b : j ∉ ds') (c weak succ fail a a') :
    Runs (Next g o n ξ e f ((many x ds).write a) ((many y ds').write a'))
      (Conc.cas g.src.wordWidth ft c s t ty weak succ fail i exp des ds a)
      (Conc.cas g.src.wordWidth ft' c z u ty weak succ fail j exp' des' ds' a') := by
  unfold Conc.cas
  rw [h.ptr r,sh.heap,h.read args,h.read vals,h.eff r]
  apply Runs.same; rintro ⟨_,_⟩
  dsimp only
  rw [h.pick r]
  apply Runs.same; intro m
  rw [slotRead g.src.wordWidth eq]
  iterate 3 (apply Runs.same; intro _)
  apply Runs.thenRun (observeEq sh h r len _ _ _)
  rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
  dsimp only at next mid ⊢
  split
  · exact doneStep next (mid.number _ _ _) (fun bad => nomatch bad)
  rw [next.heap]
  apply Runs.same; intro _
  apply Runs.same; intro _
  rw [slotBytes g.src.wordWidth eq]
  apply Runs.same; intro _
  apply Runs.thenRun (publishEq next mid (preserved r len l b) _ _)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
  exact doneStep post (done.number _ _ _) (fun bad => nomatch bad)

/-! ## Effect validation -/

def checkEffectLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Logged (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f))
  | .ioEmit i _, .ioEmit i' _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [h.word r1,sh.heap,h.tid]
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .mmioLoad d width i _, .mmioLoad d' width' i' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,sh.heap,h.tid]
          apply Runs.same; intro _
          exact doneStep (sh.memory _) (h.set d d' _) (fun bad => nomatch bad)))
    else .reject
  | .mmioStore width i j _, .mmioStore width' i' j' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,h.word r2,sh.heap,h.tid]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | .cpuRelax _, .cpuRelax _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        exact doneStep sh h (fun bad => nomatch bad)))
  | .atomicWaitEq width i .., .atomicWaitEq width' i' .. =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.ptr r1,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh h (fun bad => nomatch bad)))
    else .reject
  | .fence kind _ rs ds, .fence kind' _ rs' ds' =>
    if ok : kind = kind' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨rfl,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          have same : rs.isEmpty = rs'.isEmpty := by
            have l := r1.length
            cases rs <;> cases rs' <;> first | rfl | cases l
          rw [same,h.read r1]
          apply Runs.same; intro _
          obtain ⟨next,mid⟩ := barrier sh h kind
          apply Runs.same; intro _
          apply Runs.thenRun (mid.bind h2 _)
          intro _ _ post
          exact doneStep next post (fun bad => nomatch bad)))
    else .reject
  | .atomicStore ty ord _ i _ vs .., .atomicStore ty' ord' _ i' _ vs' .. =>
    if ok : ty = ty' ∧ ord = ord' ∧ Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,h3⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.read r2,sh.heap]
          apply Runs.same; intro _
          rw [← g.width,slotBytes g.src.wordWidth h3]
          apply Runs.same; intro _
          apply Runs.thenRun (publishEq sh h r1 _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,mid⟩
          exact doneStep post mid (fun bad => nomatch bad)))
    else .reject
  | .atomicRmw op width ord _ i _ j d .., .atomicRmw op' width' ord' _ i' _ j' d' .. =>
    if ok : op = op' ∧ width = width' ∧ ord = ord' ∧ d.toList.length = d'.toList.length ∧ apart i d.toList ∧ apart i' d'.toList then
      stepCheckLog go lt rt e f (many x d.toList) (many y d'.toList) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,rfl,h4,h5,h6⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [sh.heap,h.pick r1,h.word r2]
          apply Runs.same; intro msg
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          rw [mapSame h4]
          apply Runs.thenRun (observeEq sh h r1 h4 _ _ _)
          rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
          apply Runs.thenRun (publishEq next mid (preserved r1 h4 (apartOK h5) (apartOK h6)) _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
          exact doneStep post done (fun bad => nomatch bad)))
    else .reject
  | .atomicLoad ty ord _ i _ _ _ _ _ ds _, .atomicLoad ty' ord' _ i' _ _ _ _ _ ds' _ =>
    if ok : ty = ty' ∧ ord = ord' ∧ ds.length = ds'.length ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      ((testReads x y [i] [i']).along (go ((many x ds).clear,e) (many y ds',f))).implies (by
        rintro ⟨r,tail⟩
        obtain ⟨rfl,rfl,len,eq⟩ := ok
        refine instrCorr lt rt ?_ ?_ tail
        · intro o n ξ e f t u s z c p h _ _ ad
          dsimp only [demand] at ad ⊢
          rw [p.rel.heap,g.width,h.pick r]; exact ad
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [← g.width,sh.heap,h.pick r]
        apply Runs.same; intro m
        rw [slotRead g.src.wordWidth eq]
        apply Runs.same; intro _
        apply Runs.thenRun (observeEq sh h r len _ _ _)
        rintro ⟨_,_⟩ ⟨_,_⟩ ⟨post,mid⟩
        exact doneStep post mid (fun bad => nomatch bad))
    else .reject
  | .atomicCas ty weak succ fail _ i _ exp des ds a .., .atomicCas ty' weak' succ' fail' _ i' _ exp' des' ds' a' .. =>
    if ok : ty = ty' ∧ weak = weak' ∧ succ = succ' ∧ fail = fail' ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty ∧ ds.length = ds'.length ∧ apart i ds ∧ apart i' ds' then
      ((testReads x y [i] [i']).along ((testReads x y exp exp').along ((testReads x y des des').along
        (go (((many x ds).write a).clear,e) ((many y ds').write a',f))))).implies (by
          obtain ⟨rfl,rfl,rfl,rfl,eq,len,l,b⟩ := ok
          rintro ⟨r,vals,rest,tail⟩
          refine instrCorr lt rt (casEnable r vals eq) ?_ tail
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [← g.width]
          exact casEq sh h r vals rest eq len (apartOK l) (apartOK b) c weak succ fail a a')
    else .reject
  | _,_ => .reject

@[inline] def checkEffect (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Check (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f)) :=
  fun i j => (checkEffectLog (plainGo go) lt rt e f i j).toCheck

/-! ## Memory validation -/

def checkMemLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Logged (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f))
  | .load i _ _ _ _ ds _, .load i' _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .take i _ _ _ _ _ ds _, .take i' _ _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .store i _ _ _ _ vs, .store i' _ _ _ _ vs' =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .put i _ _ _ _ _ vs _, .put i' _ _ _ _ _ vs' _ =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .putTag tid k i .., .putTag tid' k' i' .. =>
    if ok : tid = tid' ∧ k = k' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [g.schema,← g.width]
          apply Runs.same; intro cl
          split
          · exact doneStep sh h (fun bad => nomatch bad)
          exact storeEq sh h r1 _ _))
    else .reject
  | .openPack _ _ _ _ rs _ ds zs _, .openPack _ _ _ _ rs' _ ds' zs' _ =>
    if ok : ds.length = ds'.length ∧ zs.length = zs'.length then
      stepCheckLog go lt rt e f (many (many x ds) zs) (many (many y ds') zs') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          apply Runs.thenRun (h.unpack r1 h1 h2)
          intro _ _ mid
          exact doneStep sh mid (fun bad => nomatch bad)))
    else .reject
  | .splitCut a b _ i j, .splitCut a' b' _ i' j' =>
    stepCheckLog go lt rt e f (many x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh ((h.number a a' _).number b b' _) (fun bad => nomatch bad)))
  | .splitIdxPos a b d _ _ i j, .splitIdxPos a' b' d' _ _ i' j' =>
    stepCheckLog go lt rt e f (many x [a,b,d]) (many y [a',b',d']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (h.split a b d a' b' d' _ _) (fun bad => nomatch bad)))
  | .lenJoin d i j, .lenJoin d' i' j' =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .lenBytes d stride i, .lenBytes d' stride' i' =>
    if ok : stride = stride' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.nat r1]
          apply Runs.same; intro _
          exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
    else .reject
  | .oneLen d _, .oneLen d' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .zeroLen d .., .zeroLen d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .mkFnPtr d fn _, .mkFnPtr d' fn' _ =>
    if ok : fn = fn' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [sh.heap]
          apply Runs.same; intro _
          exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
    else .reject
  | .ptrSplit a b stride i j _, .ptrSplit a' b' stride' i' j' _ =>
    if ok : stride = stride' ∧ i ≠ a ∧ i' ≠ a' ∧ j ≠ a ∧ j' ≠ a' then
      stepCheckLog go lt rt e f (many x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2,h3,h4,h5⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,h.nat r2]
          apply Runs.same; rintro ⟨_,_⟩
          have read : Reads (x.write a) (y.write a') [i,j] [i',j'] := StructOpt.Reads.after r1 r2 h2 h3 h4 h5
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          apply Runs.same; intro _
          exact doneStep sh (mid.derive b b' _ (joinEq mid read)) (fun bad => nomatch bad)))
    else .reject
  | .ptrJoin d i _, .ptrJoin d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .mkClosure d _ _ i .., .mkClosure d' _ _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .ptrField d a tid k m i _, .ptrField d' a' tid' k' m' i' _ =>
    if ok : tid = tid' ∧ k = k' ∧ m = m' then
      stepCheckLog go lt rt e f (many x [d,a]) (many y [d',a']) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl,rfl⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,g.schema]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh (h.field d a d' a' _ _ _ (h.dependency r1)) (fun bad => nomatch bad)))
    else .reject
  | .pushStack k al _ _ _ _ a b d .., .pushStack k' al' _ _ _ _ a' b' d' .. =>
    if ok : k = k' ∧ al = al' ∧ x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth ∧
        y.stack = [] then
      (go ((stackDest x a b d).push.clear,e) ((many y [a',b',d']).push,f)).implies (by
        obtain ⟨rfl,rfl,xs,ys⟩ := ok
        exact pushCorr lt rt xs ys)
    else .reject
  | .popStack i .., .popStack i' .. =>
    if ok : 0 < x.scope.hwDepth ∧ 0 < y.scope.hwDepth then
      stepCheckLog go lt rt e f (x.pop) (y.pop) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          exact popEq sh h r1 h2))
    else .reject
  | .freeCell i .., .freeCell i' .. =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        dsimp only [Conc.free]
        rw [h.ptr r1,sh.heap]
        apply Runs.same; rintro ⟨_,_|_⟩
        case succ => exact Runs.fail
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .staticPtr i j _ _ sid, .staticPtr i' j' _ _ sid' =>
    if ok : sid = sid' then
      stepCheckLog go lt rt e f (many x [i,j]) (many y [i',j']) (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          unfold Prog.lookupStatic?
          rw [← g.width,g.statics,g.schema,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh ((h.set i i' _).number j j' _) (fun bad => nomatch bad)))
    else .reject
  | .mkPack pid _ k _ _ tag slots _ vs .., .mkPack pid' _ k' _ _ tag' slots' _ vs' .. =>
    if ok : pid = pid' ∧ k = k' ∧ slots.length = slots'.length ∧ tag.isSome = tag'.isSome then
      stepCheckLog go lt rt e f (packed x slots vs tag) (packed y slots' vs' tag') (by unfold Enable; intros; trivial)
        ((testReads x y vs vs').implies (by
          intro r1
          obtain ⟨rfl,rfl,h3,h4⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          have len := r1.length
          rw [g.packs,len,h3]
          apply Runs.same; intro _
          apply Runs.same; intro _
          have takeLen : (slots.take vs'.length).length = (slots'.take vs'.length).length := by
            rw [List.length_take,List.length_take,h3]
          apply Runs.thenRun (h.moves r1 takeLen)
          intro _ _ mid
          have dropLen : (slots.drop vs'.length).length = (slots'.drop vs'.length).length := by
            rw [List.length_drop,List.length_drop,h3]
          have post := mid.foldSet dropLen (.word 0)
          unfold packed
          rw [len]
          cases tag <;> cases tag' <;> first | cases h4 | skip
          · exact doneStep sh post (fun bad => nomatch bad)
          exact doneStep sh (post.number _ _ _) (fun bad => nomatch bad)))
    else .reject
  | _,_ => .reject

@[inline] def checkMem (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Check (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f)) :=
  fun i j => (checkMemLog (plainGo go) lt rt e f i j).toCheck

/-! ## Calls, returns, thread joins and external calls -/

open StructOpt (save restored restoreEq startBoth started startInfo resumeAt jumpEq
  withStack externalForm Plain)

theorem Stable.post {v w h} (p : Pair (Stable g o n ξ) v w) : Post g o n ξ h v w :=
  fun _ arr => Stable.atLater p arr.2.2.1

theorem emptyStack : StackRel g o n ξ 0 av [] [] := by
  intro s z t u rs ss h tid a b cv _ _ _ _ hw hw' l r _ _ vals _
  unfold Conc.resume
  rw [hw,hw',l,r,vals,tid]
  apply Runs.same
  intro _
  apply Runs.same
  intro _
  exact Runs.pure ⟨h.stop _,⟨rfl,rfl,a.2.trans b.2.symm,cv,fun act => nomatch act.1⟩,(fun bad => nomatch bad),rfl⟩

theorem retCorr {cs w cs' w'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0) (reads : Reads x y rs ss) :
    Corr g Γ (x,.ret rs cs w) (y,.ret ss cs' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR _ _ ht hu suf valid pick
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  have h : Along g o n ξ _ _ x y t u := ⟨⟨pick.tid.trans pick.tid'.symm,
    pick.left.1.trans pick.right.1.symm,pick.left.2.trans pick.right.2.symm,
    D,fs,gs,ht.toReal,hu.toReal,valid,suf.down⟩,ht.pc,hu.pc⟩
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  obtain ⟨⟨_,_,_⟩,run,out⟩ := suf.2 ξ (.refl _) n (Nat.le_succ _) pick.rel h.tid pick.left pick.right
    h.view h.acq h.rel h.stores (by rw [ht.av]; exact View.refl _) a b (ht.toReal.rest xs) (hu.toReal.rest ys)
    (ht.toReal.base xs a) (hu.toReal.base ys b) (h.read reads) (h.deps reads) _ tr
  rw [g.width] at run
  exact ⟨_,_,_,run,out.1,Stable.post out.2.1,out.2.2⟩

theorem Valid.forget (h : Valid ξ tid D L) (e : Extends ξ η) (i) :
    Valid η i D (L.filterWrites Fact.stable) := by
  intro z m
  have ok := h.stable e _ m
  have pos := (Store.mem_clear.mp m).2
  cases z <;> first | exact ok | cases pos

theorem stackCons (a : Real g.src.wordWidth D x t fs) (b : Real g.src.wordWidth D y u gs) (suf : Suffix g o n ξ D fs gs)
    (val : ∀ i, Valid ξ i D x.facts) (xs : x.stack = []) (ys : y.stack = []) (len : ds.length = ds'.length)
    (sat : Satisfies g o n ((many x ds).clear,e) (many y ds',f)) :
    StackRel g o n ξ (D.size + callFrameOverhead g.src.wordWidth) D.av
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
  intro s z v w rs ss sh tid l r cv acq rv sv le hw hw' st st' used used' vals deps
  intro out run
  cases hit : rs.mapM v.regs.find? with
  | none => unfold Conc.resume at run; rw [hw,hit] at run; cases run
  | some vs =>
    rw [restoreEq g.src.wordWidth st hw hit] at run
    split at run
    · rename_i size
      cases run
      have size' := len.symm.trans size
      have lenRs := readSize hit
      have eq := congrArg List.length deps
      rw [List.length_map,List.length_map] at eq
      have x' := a.restore xs le used size (size.trans lenRs.symm) e
      have y' := b.restore ys (by rw [← acq]; exact le) used' size' ((size'.trans lenRs.symm).trans eq) f
      rw [deps,cv,acq,rv,sv] at x'
      have post : Suffix g o n ξ {D with cv := w.curView,av := w.acqView,rv := w.relView,sv := w.storeView} fs gs :=
        suf.grow (by rw [← acq]; exact le) rfl suf.1
      rw [restoreEq g.src.wordWidth st' hw' (vals.symm.trans hit),ite_eq_left size']
      refine ⟨_,rfl,sh,sat.stable ?_ ?_ (post.bind vs (ss.map w.deps.get)) ?_ tid (l.1.trans r.1.symm)
        (l.2.trans r.2.symm),(fun bad => nomatch bad),rfl⟩
      · unfold AtPC plain; dsimp only [Point.clear]; rw [manyReal]; exact x'
      · unfold AtPC plain; dsimp only; rw [manyReal]; exact y'
      intro η ext
      have depsLen : ds.length = (ss.map w.deps.get).length := by
        rw [List.length_map]; exact (size.trans lenRs.symm).trans eq
      change Valid η v.tid _ _
      have h : Valid ξ v.tid {D with cv := w.curView,av := w.acqView,rv := w.relView,sv := w.storeView} x.facts := val _
      have hit := (Valid.bind (x := x) h size depsLen).stable ext
      exact hit
    cases run

theorem startPair (fid next fid' next' : Nat) {vs fn fn' k k' cv av rv av' cv' rv' base}
    (l : Conc.startThread k fn vs = some t) (r : Conc.startThread k' fn' vs = some u)
    (same : fn'.paramVals = fn.paramVals) (tid : k = k')
    (dep : RegDep av) (dep' : RegDep av') (eq : ∀ i, dep.get i = dep'.get i)
    (ec : cv = cv') (ea : av = av') (er : rv = rv')
    (sv : {v : View // v.le cv}) (sv' : {v : View // v.le cv'}) (es : sv.val = sv'.val)
    (size : base ≤ o.limit) (stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η base av fs gs)
    (sat : Satisfies g o n (Start fn) (Start fn')) :
    Pair (Stable g o n ξ) (resumeAt t fs base cv av rv sv dep fid next) (resumeAt u gs base cv' av' rv' sv' dep' fid' next') := by
  subst cv' av' rv'
  have eqs := Subtype.ext es
  subst sv'
  have a := started g.src.wordWidth l fs base cv av rv fid next sv dep dep'.get eq
  have b := started g.src.wordWidth r gs base cv av rv fid' next' sv dep' dep'.get (fun _ => rfl)
  rw [same] at b
  obtain ⟨i,act,_⟩ := startInfo l
  obtain ⟨j,act',_⟩ := startInfo r
  exact sat.stable a b ⟨size,stack⟩ (fun _ _ _ mem => False.elim (Store.absent mem)) (i.trans (tid.trans j.symm))
    (act.1.trans act'.1.symm) (act.2.trans act'.2.symm)

inductive Target (x y : Point) : CallTarget → CallTarget → Prop where
  | direct (k) : Target x y (.direct k) (.direct k)
  | indirect {i j : Nat} : Reads x y [i] [j] → Target x y (.indirect i) (.indirect j)
  | closure {i j : Nat} : Reads x y [i] [j] → Target x y (.closure i) (.closure j)

def testTarget (x y : Point) : (k l : CallTarget) → Check (Target x y k l)
  | .direct i,.direct j => if eq : i = j then accept (by cases eq; exact .direct i) else reject
  | .indirect i,.indirect j => (testReads x y [i] [j]).implies Target.indirect
  | .closure i,.closure j => (testReads x y [i] [j]).implies Target.closure
  | _,_ => reject

variable {k k' : CallTarget}

theorem resolveBoth (h : Along g o n ξ e f x y t u) (target : Target x y k k') (heap) :
    Runs (fun l r => l.1 = r.1 ∧ Option.Rel (fun a b => Reads x y [a] [b]) l.2 r.2)
      (resolve g.src.wordWidth heap t k) (resolve g.src.wordWidth heap u k') := by
  cases target with
  | direct => exact Runs.pure ⟨rfl,.none⟩
  | indirect r =>
    dsimp only [resolve]; rw [h.word r]
    apply Runs.same; intro _
    apply Runs.same; intro _
    exact Runs.pure ⟨rfl,.none⟩
  | closure r =>
    dsimp only [resolve]; rw [h.ptr r,h.eff r]
    apply Runs.same; rintro ⟨_,_⟩
    iterate 3 (apply Runs.same; intro _)
    exact Runs.pure ⟨rfl,.some r⟩

theorem argBoth {l r ps args vs dep} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (self : Option.Rel (fun a b => Reads x y [a] [b]) l r)
    (run : arguments t ps rs args l = some (vs,dep)) :
    ∃ dep', arguments u ps ss args r = some (vs,dep') ∧ ∀ i, dep.get i = dep'.get i := by
  cases self with
  | none => cases run; exact ⟨_,rfl,jumpEq _ (h.deps read)⟩
  | some p =>
    cases ps with
    | nil => cases run
    | cons a ps =>
      cases ps with
      | nil => cases run
      | cons b ps =>
        rw [arguments,h.get p] at run
        obtain ⟨_,get,run⟩ := option_bind_some run
        cases run
        rw [arguments,get]
        refine ⟨_,rfl,jumpEq _ ?_⟩
        rw [List.map_cons,List.map_cons,h.dependency p,h.deps read]

def withStack (t : ThreadState) (fs : Rest) (base : Nat) := {t with callStack := fs,stackUsed := base}

theorem enterBoth {heap base} (h : Along g o n ξ e f x y t u) (target : Target x y k k')
    (read : Reads x y rs ss) (entries : EntriesOK g o n) (size : base ≤ o.limit)
    (stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η base t.acqView fs gs) :
    Runs (fun a b => Pair (Stable g o n ξ) (withStack a fs base) (withStack b gs base) ∧
        a.callStack = t.callStack ∧ b.callStack = u.callStack ∧
        a.stackUsed = t.stackUsed ∧ b.stackUsed = u.stackUsed)
      (Conc.enter g.src heap t k rs) (Conc.enter g.dst heap u k' ss) := by
  rw [enterForm,enterForm,← g.width,h.read read]
  apply Runs.thenRun (resolveBoth h target heap)
  rintro ⟨i,l⟩ ⟨j,r⟩ ⟨eq,self⟩
  change i = j at eq; subst j
  intro v hit
  obtain ⟨fn,get,hit⟩ := option_bind_some hit
  obtain ⟨args,vals,hit⟩ := option_bind_some hit
  obtain ⟨⟨vs,d⟩,arg,hit⟩ := option_bind_some hit
  obtain ⟨a,run,hit⟩ := option_bind_some hit
  cases hit
  obtain ⟨fn',get',same,sat⟩ := entries _ _ get
  obtain ⟨d',arg',eq⟩ := argBoth h read self arg
  rw [h.tid] at run
  obtain ⟨b,run'⟩ := startBoth run same
  have pair := startPair t.nextFrameId (t.nextFrameId+1) u.nextFrameId (u.nextFrameId+1) (fs := fs) (gs := gs) run run' same rfl d d' eq h.view h.acq h.rel
    ⟨_,t.storeBound⟩ ⟨_,u.storeBound⟩ h.stores size stack sat
  -- Frame ids are private to the ghost state.
  dsimp only
  rw [get',Simulation.someBind,same,vals,Simulation.someBind,arg',Simulation.someBind,run']
  refine ⟨_,rfl,?_,rfl,rfl,rfl,rfl⟩
  exact pair

theorem tailCorr {cs cs' σ σ' w w'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0)
    (target : Target x y k k') (reads : Reads x y rs ss) :
    Corr g Γ (x,.tailCall k rs cs σ w) (y,.tailCall k' ss cs' σ' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries _ ht hu suf valid pick
  have h := pick.along ht hu suf valid
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v out act tr
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  rw [Conc.transition,ht.pc,a,pick.rel.heap] at tr
  rw [Conc.transition,hu.pc,b]
  obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have base : D.size = D.base := by
    have flat := ht.flat
    change t.hwStack ++ flatFrames (t.callStack.take x.stack.length) = _ at flat
    rw [xs,a] at flat; rw [Data.size,← flat]; rfl
  have stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η D.base t.acqView fs gs := by
    rw [ht.av]; exact suf.down.2
  obtain ⟨w,run',pair,l,r,i,j⟩ := enterBoth h target reads entries (base ▸ suf.1) stack _ run
  have vEq : withStack out fs D.base = out := by
    unfold withStack; rw [← ht.toReal.rest xs,← l,← ht.toReal.base xs a,← i]
  have wEq : withStack w gs D.base = w := by
    unfold withStack; rw [← hu.toReal.rest ys,← r,← hu.toReal.base ys b,← j]
  rw [vEq,wEq] at pair
  dsimp only [plain]
  rw [run']
  exact ⟨_,_,_,rfl,pick.rel,Stable.post pair,(fun bad => nomatch bad),rfl⟩

theorem callForm (target : Target x y k k') (p ext lim s t rs ds e) :
    Conc.call p ext lim s t k rs ds e =
      (if t.stackUsed + callFrameOverhead p.wordWidth > lim then some (Conc.overflow s t) else do
        let v ← Conc.enter p s.heap t k rs
        return (s,withStack v (save t ds e :: t.callStack) (t.stackUsed+callFrameOverhead p.wordWidth),.call)) := by
  cases target <;> rfl

theorem Target.flip (target : Target x y k k') : Target y x k' k := by
  cases target with
  | direct => exact .direct _
  | indirect r => obtain ⟨_,a,b⟩ := r; exact .indirect ⟨_,b,a⟩
  | closure r => obtain ⟨_,a,b⟩ := r; exact .closure ⟨_,b,a⟩

theorem callCorr {cs cs' σ σ' q q' es es'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (target : Target x y k k') (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) ((many x.clear ds).clear,e) (many y ds',f)) :
    Corr g Γ (x,.call k rs cs ds es σ q e) (y,.call k' ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l := (show g.left.get t.funcId = some ft by rw [ht.id]; exact lt)
  have r := (show g.right.get u.funcId = some ft' by rw [hu.id]; exact rt)
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  by_cases over : D.size + callFrameOverhead g.src.wordWidth > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]
      dsimp only [plain]
      rw [callForm target,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),
        ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]
    dsimp only [plain]
    rw [callForm target.flip,b,← g.width,ite_eq_left over]
    exact ⟨_,rfl⟩
  have room := Nat.le_of_not_gt over
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  dsimp only [plain] at tr
  rw [callForm target,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans room (o.room g.src.wordWidth))),
    pick.rel.heap] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain]
  rw [callForm target.flip,b,← g.width,ite_eq_right over]
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have sat := later tail entries hyp (Nat.le_refl _) capL
  have stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η (D.size + callFrameOverhead g.src.wordWidth) t.acqView
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
    rw [ht.av]
    intro η ext m mn
    exact stackCons (x := x.clear) (y := y) ht.toReal hu.toReal
      ⟨suf.1,fun _ e i im => suf.down.2 _ (ext.trans e) i (Nat.le_trans im mn)⟩
      (fun i => valid.forget ext i)
      xs ys len (sat.restrict mn)
  obtain ⟨_,hit,pair,_⟩ := enterBoth h target reads entries room stack _ run
  rw [hit]
  exact ⟨_,_,_,rfl,pick.rel,Stable.post pair,(fun bad => nomatch bad),rfl⟩

theorem joinCorr {c₁ c₂ ks ls q q'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (r : Reads x y [i] [j])
    (len : ss.length = rs.length) (tail : Corr g (unlock Γ) ((many x rs).clear,e) (many y ss,f)) :
    Corr g Γ (x,.threadJoin i c₁ rs ks q e) (y,.threadJoin j c₂ ss ls q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  obtain ⟨_,_,found,_,_,_,choice⟩ := pick.ad
  cases found.symm.trans pick.dst
  rw [hu.pc] at choice
  obtain ⟨k,child',vs,num,ne,hit,done,free⟩ := choice
  have pair := pick.rel.threads k
  rw [hit] at pair
  generalize get : s.threads.find? k = opt at pair
  cases pair with
  | some pair =>
    rename_i child
    have read := (h.nat r).trans num
    have tid := pick.tid.trans pick.tid'.symm
    have ad : AdmissibleChoice g.src s c := by
      refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
      rw [ht.pc]
      exact ⟨_,_,vs,read,by rw [tid]; exact ne,get,pair.done.trans done,pair.joined.trans free⟩
    apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
    intro v w act tr
    rw [Conc.transition,ht.pc] at tr
    rw [Conc.transition,hu.pc]
    dsimp only [plain] at tr ⊢
    rw [read,Simulation.someBind,get,Simulation.someBind,pair.done,done,pair.joined,tid] at tr
    rw [num,Simulation.someBind,hit,Simulation.someBind,done]
    obtain ⟨_,gd,tr⟩ := option_bind_some tr
    rw [gd]
    obtain ⟨_,foundVs,tr⟩ := option_bind_some tr
    cases foundVs
    obtain ⟨th,bind,tr⟩ := option_bind_some tr
    cases tr
    rw [pair.view] at bind
    obtain ⟨_,run,post⟩ := (h.advance child'.curView).bind len.symm vs _ bind
    rw [Simulation.someBind,Simulation.someBind,run]
    exact ⟨_,_,_,rfl,pick.rel.put k (t := {child with completed := some vs, joined := true})
      (u := {child' with completed := some vs, joined := true})
      ⟨pair.tid,rfl,rfl,pair.view,fun a => nomatch a.2⟩,
      (post.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩

theorem externalCorr {id decl cs cs' σ σ' q q' es es'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (flag : g.src.hasExtern = true) (get : g.src.lookupExtern? id = some decl)
    (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) ((many x ds).clear,e) (many y ds',f)) :
    Corr g Γ (x,.call (.extern id) rs cs ds es σ q e) (y,.call (.extern id) ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  have get' : g.dst.lookupExtern? id = some decl := by unfold Prog.lookupExtern?; rw [← g.ext]; exact get
  have flag' := g.foreign.symm.trans flag
  by_cases over : D.size + callFrameOverhead g.src.wordWidth + decl.stackBytes > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]; dsimp only [plain]
      rw [externalForm flag get,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]; dsimp only [plain]
    rw [externalForm flag' get',b,← g.width,ite_eq_left over]
    exact ⟨_,rfl⟩
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain] at tr ⊢
  rw [externalForm flag get,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt over) (o.room g.src.wordWidth))),
    pick.rel.heap,h.read reads,pick.rel.nextAddr] at tr
  rw [externalForm flag' get',b,← g.width,ite_eq_right over]
  obtain ⟨_,vals,tr⟩ := option_bind_some tr
  obtain ⟨⟨_,_⟩,oracle,tr⟩ := option_bind_some tr
  obtain ⟨_,bind,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨_,run,mid⟩ := h.bind len _ _ bind
  rw [vals,Simulation.someBind,oracle,Simulation.someBind]; dsimp only
  rw [run]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,(mid.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩

open StructOpt (nzKind indexedRead sameAt armSize clearFields matchKind compatible getMem)
def fields (x : Point) : List (Nat × Nat) → Point
  | [] => x
  | (a,b)::ds => fields (many x [a,b]) ds

def dest (x : Point) (k : NarrowCond) (i : Nat) :=
  match k with
  | .brNz _ d | .brLt _ _ d | .brLe _ _ d | .brSpawn _ _ _ _ _ d ..
  | .brAligned _ _ d | .brDivLen _ _ d | .brAdj _ _ _ d =>
    if i == 0 then x.write d else x
  | .brUnconsLen _ _ eq one tail => if i == 0 then x.write eq else many x [one,tail]
  | .brTakeBytes _ _ _ a b | .brPoolCastPod _ _ _ a b =>
    if i == 0 then many x [a,b] else x
  | .brLtIdx _ _ _ _ _ a b d r =>
    let y := many x [a,b,d]
    if i == 1 then y else y.write r
  | .brAllocCell _ _ _ _ _ _ a b d .. => if i == 0 then many x [a,b,d] else x
  | .brMatch _ _ _ _ (.pool arms) => fields x ((listGet arms i).getD [])
  | .brOpenPack _ _ _ _ _ _ arms =>
    match listGet arms i with
    | some a => many (many x a.valDsts) a.zeroWitDsts
    | none => x
  | _ => x

def ArmPost (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (k k' : NarrowCond) (a b : Nat × Conc.Change) :=
  a.1 = b.1 ∧ Next g o n ξ e f (dest x k a.1) (dest y k' b.1) a.2 b.2

def ArmSim (g : World) (ft ft' : FuncTypes) (x y : Point) (k k' : NarrowCond) :=
  ∀ {o n ξ e f t u s z c}, EntriesOK g o n → Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
    Runs (ArmPost g o n ξ e f x y k k') (Conc.narrow g.src ft c s t k) (Conc.narrow g.dst ft' c z u k')

theorem armDone {k k' : NarrowCond} {act act' i} (sh : Match (Good g o n ξ) s z)
    (h : Along g o n ξ e f (dest x k i) (dest y k' i) t u) (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (ArmPost g o n ξ e f x y k k') (some (i,s,t,act)) (some (i,z,u,act')) :=
  Runs.pure ⟨rfl,sh,h,ne,obs⟩

def Arms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (es fs : List Expr) :=
  ∀ i e, listGet es i = some e →
    ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k i).clear,e) (dest y k' i,f)

theorem branchCorr {k k' es fs} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft')
    (rule : ArmSim g ft ft' x y k k') (arms : Arms g Γ x y k k' es fs) :
    Corr g Γ (x,.branch k es) (y,.branch k' fs) := by
  obtain ⟨cost,uniform⟩ := StructOpt.armBound (P := fun i e l =>
    ∃ f, listGet fs i = some f ∧ Bounded g (unlock Γ) ((dest x k i).clear,e) (dest y k' i,f) l)
    (es := es) (by
      intro i e hit
      obtain ⟨f,get,l,p⟩ := arms _ _ hit
      exact ⟨l,f,get,p⟩)
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u ls ms s z c capL capR entries hyp ht hu suf valid pick
  have ad : AdmissibleChoice g.src s c := by
    refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
    rw [ht.pc]; trivial
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain] at tr ⊢
  obtain ⟨⟨i,v,w,ev⟩,hit,tr⟩ := option_bind_some tr
  obtain ⟨e,get,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨⟨j,v',w',ev'⟩,hit',eq,rel,mid,ne⟩ :=
    rule entries pick.rel (pick.along ht hu suf valid) _ hit
  change i = j at eq; subst j
  obtain ⟨_,small,f,get',tail⟩ := uniform _ _ get
  rw [hit',Simulation.someBind]
  dsimp only; rw [get']
  exact ⟨_,_,_,rfl,rel,(mid.pc e f).finish (later tail entries hyp small capL),ne⟩

theorem spawn {fn cs d k l h σ cs' d' k' l' h' σ'} (r : Reads x y rs ss) :
    ArmSim g ft ft' x y (.brSpawn fn rs cs k h d l σ) (.brSpawn fn ss cs' k' h' d' l' σ') := by
  intro o n ξ e f t u s z c entries sh pair
  dsimp only [Conc.narrow]
  rw [sh.tid,← g.width]
  split
  · exact armDone sh pair (fun bad => nomatch bad)
  intro out tr
  obtain ⟨_,create,tr⟩ := option_bind_some tr
  unfold Conc.spawn at create ⊢
  obtain ⟨fn,get,create⟩ := option_bind_some create
  obtain ⟨vs,vals,create⟩ := option_bind_some create
  obtain ⟨child,run,create⟩ := option_bind_some create
  cases create; cases tr
  obtain ⟨fn',get',same,corr⟩ := entries _ _ get
  rw [sh.tid] at run
  obtain ⟨child',run'⟩ := startBoth run same
  have link := startPair (ξ := ξ) 0 1 0 1 (fs := []) (gs := []) run run' same rfl
    (RegDep.empty : RegDep t.curView) (RegDep.empty : RegDep u.curView) (fun _ => rfl)
    pair.view pair.view (rfl : View.empty = View.empty) ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ _ _ => emptyStack) corr
  rw [pair.read r] at vals
  rw [get',Simulation.someBind,vals,Simulation.someBind,run']
  have rel : Match (Good g o n ξ) {s with nextTid := z.nextTid+1} {z with nextTid := z.nextTid+1} :=
    ⟨sh.status,sh.heap,sh.caps,rfl,sh.nextAddr,sh.threads⟩
  rw [sh.tid]
  have init {child k fn} (run : Conc.startThread k fn vs = some child) :
      child.frameId = 0 ∧ child.nextFrameId = 1 ∧ child.callStack = [] ∧
      child.stackUsed = 0 ∧ child.relView = .empty := by
    unfold Conc.startThread at run
    have len : (fn.paramVals.map Prod.fst).length = vs.length := by
      obtain ⟨_,gd,_⟩ := option_bind_some run
      exact Nat.beq_eq.mp (passed gd)
    rw [Output.bindVals _ len] at run
    cases run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,i,j,l⟩ := init run
  obtain ⟨a',b',i',j',l'⟩ := init run'
  refine ⟨_,rfl,rfl,?_,pair.number d d' _,(fun bad => nomatch bad),rfl⟩
  dsimp only
  rw [a,b,i,j,l,a',b',i',j',l']
  exact rel.put _ (Stable.atLater link (.refl _))

theorem packEq {tag tag' : Option Nat} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (disc) :
    Conc.packArm t tag rs disc = Conc.packArm u tag' ss disc := by
  cases disc with
  | unit => rfl
  | tag =>
    have len := tags.length
    cases tag <;> cases tag' <;> first | rfl | exact h.nat tags | cases len
  | nicheZero i | nicheNull i =>
    have rel := indexedRead read i
    dsimp only [Conc.packArm]
    generalize listGet rs i = a, listGet ss i = b at rel ⊢
    cases rel with
    | none => rfl
    | some p =>
      dsimp only [Simulation.someBind]
      first | rw [h.nat p] | rw [h.get p]

theorem openEq {pid p q pv pv' cap cap'} {tag tag' : Option Nat} {as bs : List OpenPackArmSpec} (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (eq : as.map armSize = bs.map armSize) :
    ArmSim g ft ft' x y (.brOpenPack pid p pv tag rs cap as) (.brOpenPack pid q pv' tag' ss cap' bs) := by
  intro o n ξ e f t u s z c _ sh h
  dsimp only [Conc.narrow]
  rw [g.packs]
  apply Runs.same; intro pd
  rw [packEq h read tags]
  apply Runs.same; intro i
  have rel := sameAt eq i
  cases ha : listGet as i <;> cases hb : listGet bs i <;> rw [ha,hb] at rel <;> cases rel <;> try exact Runs.fail
  rename_i size
  ·
    dsimp only [Simulation.someBind]
    apply Runs.thenRun (h.unpack read (congrArg Prod.fst size) (congrArg Prod.snd size))
    intro _ _ mid
    refine Runs.pure ⟨rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]; rw [ha,hb]; exact mid

theorem Along.fieldsEq {as bs : List (Nat × Nat)} (h : Along g o n ξ e f x y t u)
    (eq : t.deps.get i = u.deps.get j) (len : as.length = bs.length)
    (l : clearFields i as = true) (r : clearFields j bs = true) (loc off : Nat) (fs : List FieldLayout) :
    fs.length = as.length →
    Along g o n ξ e f (fields x as) (fields y bs)
      ((as.zip fs).foldl (fun u ((a,b),fld) => u.field loc off i a b fld) t)
      ((bs.zip fs).foldl (fun u ((a,b),fld) => u.field loc off j a b fld) u) := by
  intro size
  have stable (v : ThreadState) (k a b : Nat) (fld) (ne : k ≠ a ∧ k ≠ b) :
      (v.field loc off k a b fld).deps.get k = v.deps.get k := by
    dsimp only [ThreadState.field,ThreadState.derived,ThreadState.set]
    have er (d : RegDep v.acqView) : (d.erase b).get k = d.get k := by
      dsimp only [RegDep.get,RegDep.erase]; rw [SortedMap.find?_erase_ne _ ne.2]
    rw [er,RegDep.get_other _ ne.1]
  induction as generalizing x y t u bs fs with
  | nil => cases bs <;> first | exact h | cases len
  | cons p as ih =>
    cases bs with
    | nil => cases len
    | cons q bs =>
      cases fs with
      | nil => cases size
      | cons fld fs =>
        obtain ⟨a,b⟩ := p
        obtain ⟨a',b'⟩ := q
        obtain ⟨l₁,l₂⟩ := Bool.and_eq_true_iff.mp l
        obtain ⟨r₁,r₂⟩ := Bool.and_eq_true_iff.mp r
        exact ih (h.field a b a' b' loc off fld eq)
          ((stable t i a b fld (of_decide_eq_true l₁)).trans
            (eq.trans (stable u j a' b' fld (of_decide_eq_true r₁)).symm))
          (Nat.succ.inj len) l₂ r₂ fs (Nat.succ.inj size)

theorem matchEq {tid one cap specs one' cap' specs'}
    (read : Reads x y [i] [j]) (ty : matchKind ft i = matchKind ft' j)
    (ok : compatible i specs j specs' = true) :
    ArmSim g ft ft' x y (.brMatch tid i one cap specs) (.brMatch tid j one' cap' specs') := by
  intro o n ξ e f t u s z c _ sh h
  dsimp only [Conc.narrow,Conc.matchArm]
  rw [← g.width,g.schema,sh.heap,h.ptr read,h.eff read]
  unfold matchKind at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  rename_i v owner _ _; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty
  case none => cases owner <;> cases ty
  rename_i v; cases v <;> try (cases owner <;> cases ty)
  rename_i v owner' _ _; cases v <;> try (cases owner <;> cases ty)
  cases owner <;> cases owner' <;> cases ty
  all_goals
    dsimp only [Simulation.someBind]
    apply Runs.same; intro _
    apply Runs.same; intro cl
    apply Runs.same; rintro ⟨loc,off⟩
    apply Runs.same; intro _
    apply Runs.same; intro k
    apply Runs.same; intro arm
  · cases specs <;> cases specs' <;> try exact Runs.fail
    all_goals try exact False.elim (Bool.false_ne_true ok)
    rename_i as bs
    have eq : as.length = bs.length := of_decide_eq_true ok
    have hit := sameAt (fn := fun _ => ()) (as := as) (bs := bs)
      (mapSame eq ()) k
    dsimp only
    generalize listGet as k = a, listGet bs k = b at hit ⊢
    cases hit with
    | none => exact Runs.fail
    | some => exact armDone sh h (fun bad => nomatch bad)
  cases specs <;> cases specs' <;> try exact Runs.fail
  all_goals try exact False.elim (Bool.false_ne_true ok)
  rename_i as bs
  obtain ⟨ok,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,l⟩ := Bool.and_eq_true_iff.mp ok
  have hit := sameAt (fn := List.length) (as := as) (bs := bs) (of_decide_eq_true eq) k
  dsimp only
  cases a : listGet as k with
  | none => exact Runs.fail
  | some ds =>
    rw [a] at hit
    cases b : listGet bs k <;> rw [b] at hit <;> cases hit
    rename_i ds' len
    dsimp only [Simulation.someBind]
    rw [len]
    intro out run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    have size := Nat.beq_eq.mp (passed gd)
    rw [gd]
    refine ⟨_,rfl,rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]
    rw [a,b]
    exact h.fieldsEq (h.dependency read) len (allOk l _ (getMem a))
      (allOk r _ (getMem b)) _ _ _ (size.symm.trans len.symm)

/-! ## Validation of narrowing conditions -/

def checkNarrow (g : World) (ft ft' : FuncTypes) (x y : Point) :
    (k k' : NarrowCond) → Check (ArmSim g ft ft' x y k k')
  | .brHasFeat isa _, .brHasFeat isa' _ =>
    if ok : isa = isa' then
      accept (by
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.caps]
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brSwitch i m, .brSwitch i' m' =>
    if ok : m = m' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brSpawn fn rs .., .brSpawn fn' rs' .. =>
    if eq : fn = fn' then (testReads x y rs rs').implies (by cases eq; exact spawn) else reject
  | .brLt i j d, .brLt i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brLe i j d, .brLe i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brUnconsLen i _ a b d, .brUnconsLen i' _ a' b' d' =>
    (testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1]
        apply Runs.same; intro _
        split
        · exact armDone sh (h.set a a' _) (fun bad => nomatch bad)
        exact armDone sh ((h.set b b' _).number d d' _) (fun bad => nomatch bad))
  | .brTakeBytes i k _ a b, .brTakeBytes i' k' _ a' b' =>
    if ok : k = k' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh ((h.set a a' _).number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brLtIdx i j m _ _ a b d r, .brLtIdx i' j' m' _ _ a' b' d' r' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2,h.nat r3]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        split
        · exact armDone sh (h.split a b d a' b' d' _ _) (fun bad => nomatch bad)
        split <;> exact armDone sh ((h.split a b d a' b' d' _ _).number r r' _) (fun bad => nomatch bad))
  | .brAdj i m j d, .brAdj i' m' j' d' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.ptr r1,h.ptr r2,h.nat r3]
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; intro _
        split
        · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brAligned i al d, .brAligned i' al' d' =>
    if ok : al = al' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.heap,h.addr r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brDivLen i stride d, .brDivLen i' stride' d' =>
    if ok : stride = stride' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.number d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brPoolCastPod ty i j a b, .brPoolCastPod ty' i' j' a' b' =>
    if ok : ty = ty' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,g.schema,sh.heap,h.nat r2,h.addr r1]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.thenRun (h.move r1 a a')
            intro _ _ mid
            split
            · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
            exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          split
          · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brNz i d, .brNz i' d' =>
    if ok : nzKind ft i = nzKind ft' i' then
      (testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          unfold nzKind at ok
          cases l : ft.valTy i <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          case bits rep =>
            cases rep <;> try exact Runs.fail
            cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
            rename_i v; cases v <;> try cases ok
            rename_i rep; cases rep <;> try cases ok
            dsimp only [Simulation.someBind]
            apply Runs.thenRun (h.move r1 d d')
            intro _ _ mid
            split
            · exact armDone sh mid (fun bad => nomatch bad)
            exact armDone sh h (fun bad => nomatch bad)
          cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          case bits rep => cases rep <;> cases ok
          dsimp only [Simulation.someBind]
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brOpenPack pid _ _ tag rs _ as, .brOpenPack pid' _ _ tag' rs' _ as' =>
    if ok : pid = pid' ∧ as.map armSize = as'.map armSize then
      ((testReads x y rs rs').both (testReads x y tag.toList tag'.toList)).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2⟩ := ok
          exact openEq r1 r2 h2)
    else reject
  | .brMatch tid i _ _ spec, .brMatch tid' i' _ _ spec' =>
    if ok : tid = tid' ∧ matchKind ft i = matchKind ft' i' ∧ compatible i spec i' spec' = true then
      (testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,h2,h3⟩ := ok
          exact matchEq r1 h2 h3)
    else reject
  | .brAllocCell i j al _ _ _ a b d .., .brAllocCell i' j' al' _ _ _ a' b' d' .. =>
    if ok : al = al' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,h.nat r1,h.nat r2,sh.nextAddr]
          apply Runs.same; intro _
          split
          · exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          unfold Conc.allocate
          rw [sh.heap,sh.nextAddr]
          cases z.heap.allocBlock g.src.wordWidth _ _ _ false with
          | none => exact armDone sh h (fun bad => nomatch bad)
          | some p =>
            obtain ⟨l,heap⟩ := p
            exact armDone (sh.alloc _ _) (h.alloc a b d a' b' d' _ _) (fun bad => nomatch bad))
    else reject
  | _,_ => reject

/-! ## Schedules and program entry -/

/-! Source choices may stutter. A stack overflow on the target must have
an actual corresponding source event, even though its outcome is a trap. -/
open StructOpt (Tables)

structure Running (g : World) (o : Options) (n : Nat) (s z : ConcState) : Prop where
  safe : (g.A o).Safe s
  target : ConcStateWf g.dst g.right z
  model : ∃ gh env, History g.src g.left env s gh ∧ Match (Good g o n ⟨s,gh⟩) s z

/-- The extra per-thread relation records how many target-only steps
have elapsed since source progress. While stuttering only the selected
thread changes. Its successor must satisfy the next, stricter grade. -/
def Credit (g : World) (o : Options) (n : Nat) (s z : ConcState) (d : Execution.Debt) :=
  (g.A o).Safe s ∧ ConcStateWf g.dst g.right z ∧
  ∃ gh env, History g.src g.left env s gh ∧ Match (Good g o n (⟨s,gh⟩ : Snap)) s z ∧
  ∀ i, Option.Rel (Pair (Grade g o n 0 (d i) (⟨s,gh⟩ : Snap))) (s.threads.find? i) (z.threads.find? i)

theorem indexed (tables : Tables g) (small : o.large = false)
    (frame : ExternFrame g.src g.left o.ext) (ext : ExternContract g.dst g.right o.ext) :
    (g.A o).Indexed (g.B o) (o.budget+1) (Credit g o) := by
  intro n s z d c w ev h ad act live
  obtain ⟨safe,target,gh,env,hist,rel,paid⟩ := h
  have won : Win g o (Grade g o n) 0 (d c.tid) (⟨s,gh⟩ : Snap) s z c := by
    have keep := ad
    obtain ⟨_,u,get,tid,done,joined,_⟩ := keep
    have pair := paid c.tid
    rw [get] at pair
    generalize read : s.threads.find? c.tid = th at pair
    cases pair with
    | some pair =>
      exact (pair.active ⟨done,joined⟩ []).2 (.refl _ _)
        ⟨safe,rel.weaken Good.down,read,get,pair.tid.trans tid,tid,
          ⟨pair.done.trans done,pair.joined.trans joined⟩,⟨done,joined⟩,ad,tables.src,tables.dst,
          rfl,⟨env,hist⟩,frame,target⟩
  rcases won with over | ⟨v,w',ev',⟨j,le,path,dry⟩,sf,res,_,status,_,next⟩
  · unfold Stop at over
    rw [small] at over
    exact .inl over
  cases res.symm.trans act
  obtain ⟨_,_,eq,wf⟩ := stepConc_sound (mmio := o.mm) (limit := o.limit) target ext ad
  cases eq.symm.trans act
  have running : v.status = .running := status.trans live
  refine .inr ⟨j,v,le,path,running,?_,?_⟩
  · cases j with
    | succ j =>
      obtain ⟨_,_,his,post⟩ := next running
      exact ⟨sf,wf,_,_,his,post,post.threads⟩
    | zero =>
      obtain ⟨_,rfl,x,y,get,rfl,pair⟩ := dry rfl
      refine ⟨sf,wf,gh,env,hist,(rel.weaken Good.down).pcRight get
        (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _))),?_⟩
      intro i
      by_cases eq : i = c.tid
      · subst i
        rw [get,install,SortedMap.find?_insert_same]
        simp only [Execution.charge,ite_true]
        exact .some pair
      rw [install,SortedMap.find?_insert_ne _ _ eq]
      simp only [Execution.charge,ite_true,ite_eq_right eq]
      have p := paid i
      generalize v.threads.find? i = x', z.threads.find? i = y' at p ⊢
      cases p with
      | none => exact .none
      | some p => exact .some (p.weaken (fun h => h.1))
  intro eq
  subst j
  obtain ⟨lt,rfl,_,_,get,_⟩ := dry rfl
  exact Execution.decreases get (Nat.lt_succ_of_lt lt)

theorem Running.step (tables : Tables g) (h : Running g o (n+1) s z)
    (frame : ExternFrame g.src g.left o.ext) (ad : AdmissibleChoice g.dst z c) :
    ∃ ξ, Win g o (Grade g o n) 0 0 ξ s z c := by
  obtain ⟨gh,env,hist,rel⟩ := h.model
  refine ⟨⟨s,gh⟩,?_⟩
  have keep := ad
  obtain ⟨_,u,get,tid,done,joined,_⟩ := keep
  have pair := rel.threads c.tid
  rw [get] at pair
  generalize read : s.threads.find? c.tid = th at pair
  cases pair with
  | some pair =>
    exact (pair.active ⟨done,joined⟩ []).2 (.refl _ _)
      ⟨h.safe,rel.weaken Good.down,read,get,pair.tid.trans tid,tid,
        ⟨pair.done.trans done,pair.joined.trans joined⟩,⟨done,joined⟩,ad,tables.src,tables.dst,
        rfl,⟨env,hist⟩,frame,h.target⟩

theorem stops {v : ConcState} {cs} (a : Execution) (ne : v.status ≠ .running) :
    a.run v cs = v := by
  cases cs with
  | nil => rfl
  | cons => unfold Execution.run; cases st : v.status <;> first | exact False.elim (ne st) | rw [runSteps,st]

theorem noHit {v : ConcState} {cs} (a : Execution) (ne : v.status ≠ .running) :
    ¬ sourceHitStackOverflow a v cs := by
  intro hit
  cases hit with
  | hit ad | more ad => exact ne ad.1

theorem schedules (tables : Tables g) (small : o.large = false)
    (frame : ExternFrame g.src g.left o.ext) (ext : ExternContract g.dst g.right o.ext)
    {cs : List SchedChoice} (h : Running g o cs.length s z) (legal : (g.B o).legal z cs) :
    (g.A o).Replay (g.B o) s z cs := by
  induction cs generalizing s z with
  | nil =>
    obtain ⟨_,_,_,rel⟩ := h.model
    exact .inr ⟨(fun hit => nomatch hit),[],Execution.nil _ _,rfl,rel.out⟩
  | cons c cs ih =>
    by_cases status : z.status = .running
    · have ad := legal [] c cs rfl status
      obtain ⟨_,won⟩ := h.step tables frame ad
      rcases won with fail | ⟨v,w,ev,⟨_,_,steps,_⟩,sf,act,ne,st,heap,post⟩
      · unfold Stop at fail
        rw [small] at fail
        exact .inl (Execution.OverflowPrefix.weaken fail List.nil_prefix)
      apply Execution.Replay.cons ad act ne steps
      by_cases running : v.status = .running
      · obtain ⟨_,_,eq,wf⟩ := stepConc_sound (mmio := o.mm) (limit := o.limit) h.target ext ad
        cases eq.symm.trans act
        exact ih ⟨sf,wf,post running⟩ (Execution.tail ad act legal)
      apply Execution.Replay.stop _ (fun eq => running (st.trans eq))
      rw [ConcState.outcome,ConcState.outcome,st,heap]
    obtain ⟨_,_,_,rel⟩ := h.model
    exact .stop rel.out status _

def AllEntries (g : World) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Corr g [] (Start f) (Start d)

def Fits (g : World) (K : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start f) (Start d) K

theorem AllEntries.fits (h : AllEntries g) : ∃ K, Fits g K := by
  obtain ⟨K,b⟩ := StructOpt.funcBound (p := g.src) (P := fun f k =>
    ∃ d, g.dst.lookupFunc? f.id = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start f) (Start d) k) (by
        intro f get
        obtain ⟨d,x,y,k,p⟩ := h _ _ get
        exact ⟨k,d,x,y,p⟩)
  refine ⟨K,?_⟩
  intro i f get
  have id : (f.id == i) = true := List.find?_some (p := fun x : Func => x.id == i) get
  have eq : f.id = i := Nat.beq_eq.mp id
  obtain ⟨k,le,d,x,y,p⟩ := b i f get
  exact ⟨d,eq ▸ x,y,p.mono le⟩

theorem entries (o : Options) (all : Fits g o.budget) (n) : EntriesOK g o n := by
  induction n with
  | zero =>
    intro i f get
    obtain ⟨_,x,y,_⟩ := all _ _ get
    exact ⟨_,x,y,zeroSat⟩
  | succ n ih =>
    intro i f get
    obtain ⟨_,x,y,corr⟩ := all _ _ get
    exact ⟨_,x,y,corr o n 0 0 (by omega) (by omega) ih (fun _ m => nomatch m)⟩

variable {args : List RawVal} {code : List (FuncId × PhysAddr)} {addr : PhysAddr}
  {caps : IsaFeat → Bool}

theorem initialPair {fn fn'} (l : Conc.startThread 0 fn args = some t)
    (r : Conc.startThread 0 fn' args = some u) (same : fn'.paramVals = fn.paramVals)
    (sat : Satisfies g o n (Start fn) (Start fn')) : Pair (Good g o n ξ) t u := by
  have a := l
  have b := r
  unfold Conc.startThread at a b
  have len : (fn.paramVals.map Prod.fst).length = args.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some a
    exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ len] at a
  rw [same,Output.bindVals _ len] at b
  cases a; cases b
  let d : RegDep View.empty := Output.clear .empty (fn.paramVals.map Prod.fst)
  apply Stable.atLater (a := ξ) _ (.refl _)
  exact startPair 0 1 0 1 (fs := []) (gs := []) (cv := .empty) (rv := .empty) l r same rfl d d
    (fun _ => rfl) rfl rfl rfl ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ _ _ => emptyStack) sat

theorem init (main : g.dst.main = g.src.main)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (run : initConcState g.src args code addr caps = some s) (o : Options) (n) (all : Fits g o.budget) :
    ∃ z, initConcState g.dst args code addr caps = some z ∧ Match (Good g o n ξ) s z := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,hs,run⟩ := option_bind_some run
  obtain ⟨_,st,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,hit,same,corr⟩ := entries o all n _ _ get
  obtain ⟨_,su⟩ := startBoth st same
  unfold initConcState
  rw [gd,main,hit,heap,hs,Simulation.someBind,Simulation.someBind,Simulation.someBind,su]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k
  dsimp only
  by_cases eq : k = 0
  · subst k
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some (initialPair st su same corr)
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact .none

theorem refineRuns (tables : Tables g) (all : AllEntries g) (iface : EntryInterface g.src g.dst)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (valid : verifyProg g.dst = .ok ())
    (left : initConcState g.src args code addr caps = some s)
    (right : initConcState g.dst args code addr caps = some z)
    (mm ext limit)
    (ground : (Execution.mk g.src g.left mm ext limit).Grounded s args code addr caps) :
    (Execution.mk g.src g.left mm ext limit).Refines ⟨g.dst,g.right,mm,ext,limit⟩ s z := by
  obtain ⟨K,fits⟩ := all.fits
  let o : Options := ⟨mm,ext,limit,false,K⟩
  have same := iface.heap left right
  obtain ⟨f,log,i,w0,w,main,entry⟩ := ground.entry
  obtain ⟨fn,hit,typed⟩ := iface.initEntry main entry
  have codeOK := iface.code ground.addresses
  rw [← same] at codeOK typed
  have oracle : ExternOracleWf g.dst.hasExtern g.dst.externs ext := by
    rw [iface.foreign,iface.externs]
    exact ground.oracleWf
  have target : (g.B o).Grounded z args code addr caps :=
    .of_entry valid tables.dst right codeOK hit typed oracle
  have running : s.status = .running := by
    iterate 4 obtain ⟨_,_,left⟩ := option_bind_some left
    cases left; rfl
  obtain ⟨env,gh,idx,model⟩ := ground.wf.model running
  have rel (n) : Running g o n s z := by
    obtain ⟨_,eq,h⟩ := init (ξ := ⟨s,gh⟩) iface.main heap left o n fits
    cases eq.symm.trans right
    exact ⟨ground.safe limit,target.wf,gh,env,⟨ground.wf,idx,model,EmptyGhosts.initial left⟩,h⟩
  refine Execution.PrefixRefines.limit ?_
    (MemOptConc.Replay.indexed (o := o) tables rfl ground.extFrame target.extContract) ?_ running
  case refine_2 =>
    intro n
    obtain ⟨sf,wf,gh,env,hist,p⟩ := rel n
    exact ⟨sf,wf,gh,env,hist,p,p.threads⟩
  apply Execution.PrefixRefines.ofReplay (target.safe limit)
  intro cs legal
  exact schedules (o := o) (cs := cs) tables rfl ground.extFrame target.extContract (rel _) legal

open StructOpt (Silent coverSound mappings subsumes quiet)

theorem skipLeft {b : StructOpt.CodeAt} (st : Silent g.src g.left (plain a₁) b 0)
    (tail : Corr g (unlock Γ) (⟨b.1,a₁.1.clear.facts⟩,b.2) b₁) : Corr g Γ a₁ b₁ := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o m debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  obtain ⟨ft,v,act,ty,same,hv,_,silent,ch,run⟩ := st.run ht pick.left
  have ad := ch s c (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left
  apply pick.skip (by omega) ty ad (act := act) _ same (quiet := silent)
  · intro η arr
    exact (tail o m (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair hv hu (suf.change arr.2.2.1) (valid.forget arr.2.2.1 _)
      (same.1.trans (pick.tid.trans pick.tid'.symm))
      (same.2.1.trans (pick.left.1.trans pick.right.1.symm))
      (same.2.2.trans (pick.left.2.trans pick.right.2.symm))
  rw [run,ite_eq_right (fun k => k.1 rfl)]

theorem skipRight (st : Silent g.dst g.right (plain b₁) (plain b₂) 0)
    (tail : Corr g (advanceTarget Γ) a₁ b₂) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,tail⟩ := tail
  refine ⟨k+1,?_⟩
  apply build
  intro o n L B ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have post : Satisfies g o n a₁ b₂ 0 (B+1) := by
    cases n with
    | zero => exact zeroSat
    | succ n => exact tail o n 0 (B+1) (by omega) (by omega) entries.down hyp.right
  obtain ⟨ft,v,act,ty,same,hv,ne,silent,_,run⟩ := st.run (D := D) (t := u) (fs := gs) (by rw [← g.width]; exact hu) pick.right
  rw [← g.width] at hv
  have pair := post.pair ht hv suf.down valid
    (pick.tid.trans (same.1.trans pick.tid').symm)
    (pick.left.1.trans (same.2.1.trans pick.right.1).symm)
    (pick.left.2.trans (same.2.2.trans pick.right.2).symm)
  refine .inr ⟨s,install z c.tid v,⟨c.tid,act⟩,
    ⟨0,Nat.zero_le _,Execution.Path.empty silent,fun _ => ⟨by omega,rfl,_,_,pick.src,rfl,pair⟩⟩,
    pick.safe,?_,ne,pick.rel.status,pick.rel.heap,?_⟩
  · change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled pick.ad pick.dst ty,run,ite_eq_right (fun k => k.1 rfl)]
  intro _
  obtain ⟨env,hist⟩ := pick.hist
  refine ⟨ξ.ghost,env,hist,?_⟩
  rw [show (⟨s,ξ.ghost⟩ : Snap) = ξ by rw [← pick.current]]
  exact pick.rel.pcRight pick.src (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _)))

def closed (g : World) (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  let hit := fun pair : Goal =>
    !(pair.guarded || pair.targetPending) && (StructOpt.samePC pair.left.2 a.2 && StructOpt.samePC pair.right.2 b.2) &&
    let σ := mappings pair.left.1.file a.1.file pair.right.1.file b.1.file
    subsumes σ (plain pair.left) (plain a) && subsumes σ (plain pair.right) (plain b) &&
      pair.left.1.facts.all fun z => decide (z.map σ.apply ∈ a.1.facts)
  match found : Γ.find? hit with
  | none => reject
  | some pair => accept (by
    refine ⟨0,?_⟩
    intro o n L B _ _ _ hyp m le ξ D t u fs gs ht hu suf valid
    have mem := List.mem_of_find?_eq_some found
    have ok : hit pair = true := List.find?_some found
    obtain ⟨act,both⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lr,okF⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lr
    have ready := (Bool.and_eq_true_iff.mp act).1
    have delayed : pair.targetPending = false := by
      cases eq : pair.targetPending <;> first | rfl | rw [eq,Bool.or_true] at ready; cases ready
    have paid : pair.guarded = false := by
      cases eq : pair.guarded <;> first | rfl | rw [eq,Bool.true_or] at ready; cases ready
    have q := hyp pair mem
    rw [delayed,paid] at q
    refine q le (coverSound l ht) (coverSound r hu) suf ?_
    intro z m
    have h := valid _ (of_decide_eq_true (Store.allOK okF z m))
    cases z <;> exact h)

theorem cut {a b : CodeAt} (body : Corr g Γ a₁ b₁)
    (tail : Corr g (⟨a₁,b₁,false,false⟩::Γ) a b) : Corr g Γ a b := by
  obtain ⟨l,body⟩ := body
  obtain ⟨r,tail⟩ := tail
  refine ⟨r+l,?_⟩
  intro o n L B a b entries hyp
  apply tail o n L B (by omega) (by omega) entries
  intro i mem
  cases mem with
  | head =>
    exact body o n (L+r) (B+r) (by omega) (by omega) entries (hyp.mono (by omega) (by omega) (by omega))
  | tail _ m => exact hyp.mono (l := L) (r := B) (Nat.le_add_right r l) (by omega) (by omega) _ m

theorem loopCut (body : Corr g (⟨a₁,b₁,true,true⟩::Γ) a₁ b₁) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,body⟩ := body
  refine ⟨k+k,?_⟩
  intro o n L B a b entries hyp
  suffices Satisfies g o (n+1) a₁ b₁ (max L k) (max B k) from
    this.relax (Nat.le_max_left ..) (Nat.le_max_left ..)
  have tail : Hyp g o (n+1) (max L k) (max B k) k Γ :=
    hyp.mono (by omega) (by omega) (by omega)
  clear hyp
  induction n with
  | zero =>
    apply body o 0 _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head => exact zeroSat
    | tail _ m => exact tail _ m
  | succ n ih =>
    apply body o (n+1) _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head =>
      have q := ih entries.down tail.down
      exact q.relax (by dsimp; omega) (by dsimp; omega)
    | tail _ m => exact tail _ m

abbrev Recur (g : World) := Bool → ∀ Γ, Go g Γ

def Halt (g : World) (o : Options) (n : Nat) (ξ : Snap) (v w : Conc.Change) :=
  Match (Good g o n ξ) v.1 w.1 ∧ v.1.status ≠ .running ∧ w.2.2 ≠ .stackOverflow ∧ observeAction v.2.2 = observeAction w.2.2

theorem terminal (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (pl : StructOpt.Plain e = true)
    (sim : ∀ {o n ξ t u s z c}, Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
      Runs (Halt g o n ξ) (Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c)
        (Conc.transition g.dst ft' o.mm o.ext o.limit z u c)) : Corr g Γ (x,e) (y,f) := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR _ _ ht hu suf valid pick
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc pl))
  intro v w act tr
  obtain ⟨⟨_,_,_⟩,run,sh,stop,ne⟩ := sim pick.rel (pick.along ht hu suf valid) _ tr
  exact ⟨_,_,_,run,sh,fun _ arr => False.elim (stop arr.2.2.2),ne⟩

def checkArmsLog (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : TraceGo g (unlock Γ)) (n : Nat) :
    (es fs : List Expr) → Logged (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k (n+i)).clear,e) (dest y k' (n+i),f))
  | [], [] => .plain (accept (fun _ _ h => nomatch h))
  | e::es, f::fs =>
    (((go ((dest x k n).clear,e) (dest y k' n,f)).via (.arm n)).both
      (checkArmsLog g Γ x y k k' go (n+1) es fs)).implies (by
        intro h i a get
        cases i with
        | zero => cases get; exact ⟨_,rfl,h.1⟩
        | succ i =>
          rw [show n + i.succ = n+1+i by rw [Nat.add_comm n 1,Nat.add_assoc,
            Nat.add_comm 1 (n+i),Nat.add_succ]]
          exact h.2 i a get)
  | _,_ => .reject

@[inline] def checkArms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : ∀ a b, Check (Corr g (unlock Γ) a b)) (n : Nat) :
    (es fs : List Expr) → Check (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k (n+i)).clear,e) (dest y k' (n+i),f)) :=
  fun es fs => (checkArmsLog g Γ x y k k' (plainGo go) n es fs).toCheck

def syncCheckLog (g : World) (Γ : List Goal) (x y : Point) (go : TraceGo g (unlock Γ))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .ret rs .., .ret ss .. =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
      Logged.plain <| (testReads x y rs ss).implies (retCorr lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)
    else .reject
  | .step (.pure op rs d) e,.step (.pure op' ss d') f =>
    if ok : stripFeat op = stripFeat op' ∧ width ft op rs = width ft' op' ss then
      stepCheckLog (unaryGo go) lt rt e f (pureDest x rs d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y rs ss).implies fun h => pureStep h ok.1 ok.2)
    else .reject
  | .step (.ghost i) e,.step (.ghost j) f => (checkGhostLog go lt rt e f i j).via .unary
  | .step (.mem i) e,.step (.mem j) f => (checkMemLog go lt rt e f i j).via .unary
  | .step (.effect i) e,.step (.effect j) f => (checkEffectLog go lt rt e f i j).via .unary
  | .exit i _,.exit j _ =>
    Logged.plain <| (testReads x y [i] [j]).implies (by
      intro r
      apply terminal lt rt rfl
      intro o n ξ t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      dsimp only
      rw [h.word r]
      apply Runs.same; intro _
      exact Runs.pure ⟨sh.stop _,(fun bad => nomatch bad),(fun bad => nomatch bad),rfl⟩)
  | .trap _,.trap _ => Logged.plain <| accept (by
      apply terminal lt rt rfl
      intro o n ξ t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      exact Runs.pure ⟨sh.stop _,(fun bad => nomatch bad),(fun bad => nomatch bad),rfl⟩)
  | .tailCall k rs ..,.tailCall l ss .. =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
      Logged.plain <| ((testTarget x y k l).both (testReads x y rs ss)).implies fun h =>
        tailCorr lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 h.1 h.2
    else .reject
  | .call (.extern i) rs _ ds _ _ _ e,.call (.extern j) ss _ ds' _ _ _ f =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ i = j ∧ g.src.hasExtern = true ∧ ds.length = ds'.length then
      match get : g.src.lookupExtern? i with
      | some _ => ((testReads x y rs ss).along (unaryGo go ((many x ds).clear,e) (many y ds',f))).implies (by
          obtain ⟨xs,ys,rfl,flag,len⟩ := ok
          intro h; exact externalCorr lt rt xs ys flag get h.1 len h.2)
      | none => .reject
    else .reject
  | .call k rs _ ds _ _ _ e,.call l ss _ ds' _ _ _ f =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ ds.length = ds'.length then
      ((testTarget x y k l).along ((testReads x y rs ss).along
        (unaryGo go ((many x.clear ds).clear,e) (many y ds',f)))).implies fun h =>
          callCorr lt rt ok.1 ok.2.1 h.1 h.2.1 ok.2.2 h.2.2
    else .reject
  | .branch k es,.branch k' fs =>
    ((checkNarrow g ft ft' x y k k').along (checkArmsLog g Γ x y k k' go 0 es fs)).implies (by
      intro h; apply branchCorr lt rt h.1
      intro i e hit
      have out := h.2 i e hit
      rw [Nat.zero_add] at out; exact out)
  | .threadJoin i _ rs _ _ e,.threadJoin j _ ss _ _ f =>
    if len : ss.length = rs.length then
      ((testReads x y [i] [j]).along (unaryGo go ((many x rs).clear,e) (many y ss,f))).implies
        fun h => joinCorr lt rt h.1 len h.2
    else .reject
  | _,_ => .reject

@[inline] def syncCheck (g : World) (Γ : List Goal) (x y : Point) (go : ∀ a b, Check (Corr g (unlock Γ) a b))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (syncCheckLog g Γ x y (plainGo go) lt rt e f).toCheck

variable {r r' k d₁ d₂ one : Nat} {rep : BitsRep} {al : Bool}

/-! ## Recording and eliminating loads -/

theorem aliasReal (a : Real ww D x t fs) (d : Nat) (eq : t.deps.get r = D.dep j) :
    Real ww D (x.withFile (put x.file d j))
      (Conc.attach (t.set d (D.val j)) d (t.deps.get r)) fs := by
  obtain ⟨av,here,other⟩ := EmptyGhosts.attachOne t r d (D.val j)
  refine ⟨a.id,a.regs.putVal d j,?_,a.cv,av.trans a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩
  intro i l m
  change (put x.file d j).lookup i = some l at m
  unfold put at m
  by_cases ne : i = d
  · subst i; rw [File.setSame] at m; cases m; exact here.trans eq
  rw [File.setOther _ _ ne] at m
  exact (other i ne).trans (a.deps _ _ m)

theorem loadReal (a : Real ww D x t fs) (d : Nat) (v w) (eq : t.deps.get r = w) :
    Real ww (D.push v w) (x.write d) (Conc.attach (t.set d v) d (t.deps.get r)) fs :=
  aliasReal (x := x.raise) (j := 0) (a.raise v w) d eq

theorem ptrRaw {l off} (get : t.ptr r = some (l,off)) : t.regs.find? r = some (.ptr l off) := by
  obtain ⟨v,h,get⟩ := option_bind_some get
  cases v <;> cases get
  exact h

theorem cacheCorr {owner lo hi owner' lo' hi' k' one' targets targets' feat feat'}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (ro : immutable ft r k = true) (ty : ft.valTy r = some (.ptr (.bits rep al) owner lo hi))
    (ty' : ft'.valTy r' = some (.ptr (.bits rep al) owner' lo' hi'))
    (src : x.file.lookup r = some i) (read : Reads x y [r] [r'])
    (tail : Corr g (unlock Γ) (refresh ((x.write d₁).add (.cache (i+1) 0 rep al)) ft e,e) (y.write d₂,f)) :
    Corr g Γ (x,.step (.mem (.load r one k targets feat [d₁] none)) e)
      (y,.step (.mem (.load r' one' k' targets' feat' [d₂] none)) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have ad := (stepChoice (p := g.src) ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr trivial
  obtain ⟨env,hist⟩ := pick.hist
  obtain ⟨loc,off,_,_,_,_,_,bs,v,tab,ptr,len,cache,seen,dec,_⟩ :=
    hist.load ad pick.src l ht.pc ro
  cases ty.symm.trans tab
  have val := Option.some.inj ((ht.regs.get src).symm.trans (ptrRaw ptr))
  have dep := ht.deps _ _ src
  have eg : EmptyGhosts z.heap := by rw [← pick.rel.heap]; exact hist.empty
  have see : z.heap.readBytesAtView (u.effView r') loc off rep.byteSize = some bs := by
    rw [← pick.rel.heap,← h.eff read]; exact seen
  have dr : ∀ ww raw, Conc.decode ww raw (.bits rep al) bs = some [v] := by
    intro ww raw; cases rep <;> exact dec
  apply pick.sync l (ft' := ft') (by rw [hu.id]; exact rt) ad
  intro s' w act tr
  rw [execEq ht.pc] at tr
  dsimp only [exec,Conc.memory] at tr
  rw [hist.empty.loadOne (t := {t with expr := e}) (d := d₁) ty ptr rfl seen dec] at tr
  cases tr
  rw [execEq hu.pc]
  dsimp only [exec,Conc.memory]
  rw [eg.loadOne (t := {u with expr := f}) (d := d₂) ty' ((h.ptr read).symm.trans ptr) rfl see (dr g.dst.wordWidth _)]
  refine ⟨_,_,_,rfl,pick.rel,?_,(fun bad => nomatch bad),rfl⟩
  have ok : Valid ξ t.tid (D.push v (D.dep i))
      ((x.write d₁).add (.cache (i+1) 0 rep al)).facts := by
    refine (valid.raise _ _).add ⟨loc,off,bs,val,rfl,len,?_,dr⟩
    rw [pick.current]; exact cache
  have post : Along g o n ξ e f ((x.write d₁).add (.cache (i+1) 0 rep al)) (y.write d₂)
      (Conc.attach (({t with expr := e} : ThreadState).set d₁ v) d₁ (t.deps.get r))
      (Conc.attach (({u with expr := f} : ThreadState).set d₂ v) d₂ (u.deps.get r')) :=
    ⟨⟨h.tid,h.done,h.joined,D.push v (D.dep i),fs,gs,
      loadReal (x := x) (t := {t with expr := e}) (ht.toReal.pc e) d₁ v _ (r := r) dep,
      loadReal (x := y) (t := {u with expr := f}) (hu.toReal.pc f) d₂ v _ (r := r')
        ((h.dependency read).symm.trans dep),ok,suf.down⟩,rfl,rfl⟩
  have done := post.resume (v := s) lt (by rw [pick.current]) (later tail entries hyp (Nat.le_refl _) capL)
  rw [← pick.tid]
  exact done

def Hit (ft : FuncTypes) (x : Point) (r k : Nat) (out : Option Nat)
    (i j : Nat) (rep : BitsRep) (al : Bool) :=
  (out = none ∧ immutable ft r k = true ∧ Fact.cache i j rep al ∈ x.facts) ∨
  (exclusive ft r k = true ∧ Fact.write i j rep al r k ∈ x.facts)

theorem eliminate {owner lo hi out targets feat}
    (lt : g.left.get x.scope.id = some ft)
    (ty : ft.valTy r = some (.ptr (.bits rep al) owner lo hi))
    (src : x.file.lookup r = some i) (hit : Hit ft x r k out i j rep al)
    (tail : Corr g (unlock Γ) (refresh (x.withFile (put x.file d₁ j)) ft e,e) (y,f)) :
    Corr g Γ (x,.step (.mem (readOp r one k out targets feat d₁)) e) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have ad := (stepChoice (p := g.src) ht.pc (pick.rel.status.trans pick.ad.1)
    pick.src pick.tid pick.left).mpr (by cases out <;> trivial)
  obtain ⟨env,hist⟩ := pick.hist
  have info : ∃ loc off bs, t.ptr r = some (loc,off) ∧ t.deps.get r = D.dep j ∧
      s.heap.readBytesAtView (t.effView r) loc off rep.byteSize = some bs ∧
      Conc.decode g.src.wordWidth s.heap.raw (.bits rep al) bs = some [D.val j] := by
    rcases hit with ⟨rfl,ro,m⟩ | ⟨ex,m⟩
    · obtain ⟨loc,off,bs,ptr,dep,len,old,dec⟩ := valid _ m
      have get : t.ptr r = some (loc,off) := by rw [ThreadState.ptr,ht.regs.get src,ptr]; rfl
      obtain ⟨_,_,_,_,_,_,_,_,_,tab,rd,size,cur,seen,_⟩ := hist.load ad pick.src l ht.pc ro
      cases ty.symm.trans tab
      cases get.symm.trans rd
      have a := old.read
      have b := cur.read
      rw [pick.current,len] at a
      rw [size] at b
      cases a.symm.trans b
      exact ⟨_,_,_,get,(ht.deps _ _ src).trans dep,seen,dec _ _⟩
    obtain ⟨loc,off,bs,ptr,dep,len,old,dec⟩ := valid _ m
    have get : t.ptr r = some (loc,off) := by rw [ThreadState.ptr,ht.regs.get src,ptr]; rfl
    have a := old.1.read
    rw [pick.current,len] at a
    exact ⟨_,_,_,get,(ht.deps _ _ src).trans dep,
      (hist.forward ad pick.src l ht.pc ex ty get a (dec _ _)).1,dec _ _⟩
  obtain ⟨loc,off,bs,ptr,dep,seen,dec⟩ := info
  let w := Conc.attach (({t with expr := e} : ThreadState).set d₁ (D.val j)) d₁ (t.deps.get r)
  have st : Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c =
      some (s,w,.ordLoad loc off rep.byteSize) := by
    rw [execEq ht.pc]
    cases out <;> exact hist.empty.loadOne (t := {t with expr := e}) (d := d₁) ty ptr rfl seen dec
  apply pick.skip (by omega) l ad st ⟨rfl,rfl,rfl⟩
  have post : Along g o (n+1) ξ e f (x.withFile (put x.file d₁ j)) y w u :=
    ⟨⟨pick.tid.trans pick.tid'.symm,pick.left.1.trans pick.right.1.symm,
      pick.left.2.trans pick.right.2.symm,D,fs,gs,
      aliasReal (x := x) (t := {t with expr := e}) (r := r) (ht.toReal.pc e) d₁ dep,
      hu.toReal,valid,suf⟩,rfl,hu.pc⟩
  rw [← pick.tid]
  exact post.resume lt (by rw [pick.current]) (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left)

def writeRun (ww : WordWidth) (ft : FuncTypes) (s : ConcState) (t : ThreadState) (r v : Nat) : Option Conc.Change := do
  let .ptr ty .. ← ft.valTy r | none
  Conc.store s t r 0 (← Conc.encode ww s.heap.raw ty (← [v].mapM t.regs.find?))

theorem writeExec {out targets feat reg lim} :
    exec p ft mm lim c s t (.mem (writeOp r one k out targets feat reg)) = writeRun p.wordWidth ft s t r reg := by
  cases out <;> rfl

theorem writePC {reg v w act} (h : writeRun ww ft s t r reg = some (v,w,act)) (e) :
    writeRun ww ft s {t with expr := e} r reg = some (v,{w with expr := e},act) := by
  obtain ⟨ty,tyR,h⟩ := option_bind_some h
  cases ty <;> try contradiction
  obtain ⟨vs,args,h⟩ := option_bind_some h
  obtain ⟨bs,enc,h⟩ := option_bind_some h
  obtain ⟨⟨l,off⟩,ptr,h⟩ := option_bind_some h
  obtain ⟨⟨heap,m⟩,store,h⟩ := option_bind_some h
  cases h
  rw [writeRun,tyR,Simulation.someBind]
  dsimp only
  rw [args,Simulation.someBind,enc,Simulation.someBind,Conc.store]
  have hit : ({t with expr := e} : ThreadState).ptr r = _ := ptr
  rw [hit,Simulation.someBind]
  dsimp only
  rw [store]; rfl

theorem recordWrite {out : Option Nat} {targets feat reg out' targets' feat' reg' one' k' owner lo hi}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (ex : exclusive ft r (out.getD k) = true)
    (ty : ft.valTy r = some (.ptr (.bits rep al) owner lo hi))
    (src : x.file.lookup r = some i) (arg : x.file.lookup reg = some j)
    (clean : Fact.clean i ∈ x.facts ∧ Fact.clean j ∈ x.facts)
    (use : supported x ft e (.write i j rep al r (out.getD k)) = true)
    (read : Reads x y [r] [r']) (vals : Reads x y [reg] [reg']) (same : elem ft r = elem ft' r')
    (tail : Corr g (unlock Γ) (x.clear.add (.write i j rep al r (out.getD k)),e) (y,f)) :
    Corr g Γ (x,.step (.mem (writeOp r one k out targets feat reg)) e)
      (y,.step (.mem (writeOp r' one' k' out' targets' feat' reg')) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have ad := (stepChoice (p := g.src) ht.pc (pick.rel.status.trans pick.ad.1)
    pick.src pick.tid pick.left).mpr (by cases out <;> trivial)
  obtain ⟨env,hist⟩ := pick.hist
  obtain ⟨loc,off,_,_,_,_,_,bs,val,heap,msg,tab,ptr,get,len,rd,dec,st⟩ :=
    hist.written ad pick.src l ht.pc ex
  cases ty.symm.trans tab
  have run : writeRun g.src.wordWidth ft s t r reg =
      some ({s with heap}, t.wrote msg.stamp,.ordStore loc off rep.byteSize msg.ts) := by
    specialize st (o.bound g.src.wordWidth) c
    cases out <;> exact st
  apply pick.sync l (ft' := ft') (by rw [hu.id]; exact rt) ad
  intro v w act tr
  rw [execEq ht.pc,writeExec,writePC run e] at tr
  cases tr
  rw [execEq hu.pc,writeExec,← g.width]
  obtain ⟨⟨_,_,_⟩,run',sh,post,ne⟩ := writeEq pick.rel (h.pc e f) read same vals _ (writePC run e)
  refine ⟨_,_,_,run',sh,?_,ne⟩
  intro η arr
  obtain ⟨B,ls,ms,a,b,ok,suffix⟩ := post.real
  have vi := Option.some.inj ((a.regs.get src).symm.trans (ptrRaw ptr))
  have vj := Option.some.inj ((a.regs.get arg).symm.trans get)
  have deps : B.dep i = B.dep j := Eq.trans (ok _ clean.1) (Eq.symm (ok _ clean.2))
  have act' : Active ({t.wrote msg.stamp with expr := e}) := pick.left
  refine (later tail entries hyp (Nat.le_refl _) capL).pair ⟨a,post.left⟩ ⟨b,post.right⟩ (suffix.change arr.2.2.1)
    ((ok.stable arr.2.2.1).add ⟨loc,off,bs,vi,deps,len,?_,?_⟩) post.tid post.done post.joined
  · apply recover use arr.2.1 lt ⟨a,post.left⟩ act' _ _ vi len
    · rw [arr.1,install]; dsimp only; rw [len]; exact rd
    · rw [arr.1,arr.id,install,SortedMap.find?_insert_same]
    rw [arr.1]; exact arr.2.2.2
  rw [vj]; exact dec

def findHit (ft : FuncTypes) (x : Point) (r k : Nat) (out : Option Nat)
    (i : Nat) (rep : BitsRep) (al : Bool) : List Fact → Option Nat
  | [] => none
  | .cache _ j _ _ :: zs | .write _ j _ _ _ _ :: zs =>
    if decide (out = none ∧ immutable ft r k = true ∧ Fact.cache i j rep al ∈ x.facts) ||
        decide (exclusive ft r k = true ∧ Fact.write i j rep al r k ∈ x.facts) then some j
    else findHit ft x r k out i rep al zs
  | _::zs => findHit ft x r k out i rep al zs

def checkElimLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (y : Point) (e f : Expr) (r one k : Nat) (out : Option Nat) (ts feat d) :
    Logged (Corr g Γ (x,.step (.mem (readOp r one k out ts feat d)) e) (y,f)) :=
  match ty : ft.valTy r, src : x.file.lookup r with
  | some (.ptr (.bits rep al) ..), some i =>
    match findHit ft x r k out i rep al (x.facts.bucket 0 ++ x.facts.read i) with
    | none => .reject
    | some j =>
      if hit : (out = none ∧ immutable ft r k = true ∧ Fact.cache i j rep al ∈ x.facts) ∨
          (exclusive ft r k = true ∧ Fact.write i j rep al r k ∈ x.facts) then
        (go (refresh (x.withFile (put x.file d j)) ft e,e) (y,f)).implies (eliminate lt ty src hit)
      else .reject
  | _,_ => .reject

@[inline] def checkElim (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (y : Point) (e f : Expr) (r one k : Nat) (out : Option Nat) (ts feat d) :
    Check (Corr g Γ (x,.step (.mem (readOp r one k out ts feat d)) e) (y,f)) :=
  (checkElimLog (plainGo go) lt y e f r one k out ts feat d).toCheck

def checkRecordLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (r one k : Nat) (out : Option Nat)
    (ts feat v r' one' k' out' ts' feat' v') :
    Logged (Corr g Γ (x,.step (.mem (writeOp r one k out ts feat v)) e)
      (y,.step (.mem (writeOp r' one' k' out' ts' feat' v')) f)) :=
  match ty : ft.valTy r, src : x.file.lookup r, arg : x.file.lookup v with
  | some (.ptr (.bits rep al) ..), some i, some j =>
    if ok : exclusive ft r (out.getD k) = true ∧ (Fact.clean i ∈ x.facts ∧ Fact.clean j ∈ x.facts) ∧
        supported x ft e (.write i j rep al r (out.getD k)) = true ∧ elem ft r = elem ft' r' then
      ((testReads x y [r] [r']).along ((testReads x y [v] [v']).along
        (go (x.clear.add (.write i j rep al r (out.getD k)),e) (y,f)))).implies fun h =>
          recordWrite lt rt ok.1 ty src arg ok.2.1 ok.2.2.1 h.1 h.2.1 ok.2.2.2 h.2.2
    else .reject
  | _,_,_ => .reject

@[inline] def checkRecord (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (r one k : Nat) (out : Option Nat)
    (ts feat v r' one' k' out' ts' feat' v') :
    Check (Corr g Γ (x,.step (.mem (writeOp r one k out ts feat v)) e)
      (y,.step (.mem (writeOp r' one' k' out' ts' feat' v')) f)) :=
  (checkRecordLog (plainGo go) lt rt e f r one k out ts feat v r' one' k' out' ts' feat' v').toCheck

def memoryCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .step (.mem (.load r one k ts feat [d] none)) e, f =>
    let hit := checkElimLog (leftGo go 0) lt y e f r one k none ts feat d
    if hit.ok then hit else
    match f with
    | .step (.mem (.load r' one' k' ts' feat' [d'] none)) f =>
      match ty : ft.valTy r, ty' : ft'.valTy r', src : x.file.lookup r with
      | some (.ptr (.bits rep al) ..), some (.ptr (.bits b a) ..), some i =>
        if ok : immutable ft r k = true ∧ rep = b ∧ al = a then
          ((testReads x y [r] [r']).along
            (unaryGo go (refresh ((x.write d).add (.cache (i+1) 0 rep al)) ft e,e) (y.write d',f))).implies (by
              obtain ⟨ro,rfl,rfl⟩ := ok
              intro h
              exact cacheCorr lt rt ro ty ty' src h.1 h.2)
        else .reject
      | _,_,_ => .reject
    | _ => .reject
  | .step (.mem (.take r one k out ts feat [d] none)) e, f =>
    checkElimLog (leftGo go 0) lt y e f r one k (some out) ts feat d
  | .step (.mem (.store r one k ts feat [v])) e, .step (.mem (.store r' one' k' ts' feat' [v'])) f =>
    checkRecordLog (unaryGo go) lt rt e f r one k none ts feat v r' one' k' none ts' feat' v'
  | .step (.mem (.put r one k out ts feat [v] none)) e,
    .step (.mem (.put r' one' k' out' ts' feat' [v'] none)) f =>
    checkRecordLog (unaryGo go) lt rt e f r one k (some out) ts feat v r' one' k' (some out') ts' feat' v'
  | _,_ => .reject

@[inline] def memoryCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (memoryCheckLog (plainGo go) lt rt e f).toCheck

/-! ## Pack scalar replacement

Slots use simultaneous assignments. Padding, tags and unpacked witnesses
introduce literals on the source side while the target valuation shifts.
`Conc.memory` erases capability operands. The verifier checks the linear
transfers on each side, so replay works for arbitrary capability lists. -/

abbrev Pads := List (Nat × RawVal)

def pad (x y : Point) : Pads → Point × Point
  | [] => (x,y)
  | (r,v)::ps => pad ((x.write r).add (.literal 0 v)) y.raise ps

def fill (t : ThreadState) : Pads → ThreadState
  | [] => t
  | (r,v)::ps => fill (t.set r v) ps

theorem Along.padLeft (h : Along g o n ξ e f x y t u) (ps : Pads) :
    Along g o n ξ e f (pad x y ps).1 (pad x y ps).2 (fill t ps) u := by
  induction ps generalizing x y t with
  | nil => exact h
  | cons z ps ih =>
    obtain ⟨r,v⟩ := z
    obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
    exact ih (x := (x.write r).add (.literal 0 v)) (y := y.raise) (t := t.set r v)
      ⟨⟨h.tid,h.done,h.joined,_,_,_,a.set _ _,b.raise _ _,(val.raise _ _).add ⟨rfl,rfl⟩,suf⟩,
        h.left,h.right⟩

theorem padId (x y : Point) (ps : Pads) : (pad x y ps).1.scope.id = x.scope.id := by
  induction ps generalizing x y with
  | nil => rfl
  | cons z ps ih => exact ih ((x.write z.1).add (.literal 0 z.2)) y.raise

theorem fillMap (rs : List Nat) (v : RawVal) (ps : Pads) (t : ThreadState) :
    fill t (rs.map (fun d => (d,v)) ++ ps) = fill (rs.foldl (fun u d => u.set d v) t) ps := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem fillSame (ps : Pads) (t : ThreadState) : Same t (fill t ps) ∧ (fill t ps).expr = t.expr := by
  induction ps generalizing t with
  | nil => exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  | cons z ps ih => exact ih (t.set z.1 z.2)

def leftMove (x : Point) (ds js : List Nat) := x.withFile (assign x.file ds js)

theorem Along.moveLeft (h : Along g o n ξ e f x y t u)
    (read : rs.mapM (fun d => x.file.lookup d) = some js) (len : ds.length = js.length) :
    ∃ v, t.moves ds rs = some v ∧ Same t v ∧ Along g o n ξ e f (leftMove x ds js) y v u := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  obtain ⟨_,run,same,p,_⟩ := a.move read len
  refine ⟨_,run,same,⟨⟨same.1.trans h.tid,same.2.1.trans h.done,same.2.2.trans h.joined,
    _,_,_,p,b,?_,suf⟩,?_,h.right⟩⟩
  · rw [same.1]; exact val
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact h.left

theorem Pick.fullAlong (p : Pick g o (Good g o n) ξ s z t u c)
    (a : AtPC g.src.wordWidth D (x,e) t fs) (b : AtPC g.src.wordWidth D (y,f) u gs) (suf : Suffix g o (n+1) ξ D fs gs)
    (val : Valid ξ t.tid D x.facts) : Along g o (n+1) ξ e f x y t u :=
  ⟨⟨p.tid.trans p.tid'.symm,p.left.1.trans p.right.1.symm,p.left.2.trans p.right.2.symm,
    _,_,_,a.toReal,b.toReal,val,suf⟩,a.pc,b.pc⟩

def packPads (rs : List Nat) (tag : Option Nat) (arm : Nat) : Pads :=
  rs.map (fun d => (d,.word 0)) ++ tag.toList.map (fun d => (d,.word (UInt64.ofNat arm)))

def padTail (g : World) (Γ : List Goal) (x y : Point) (ps : Pads) (ft : FuncTypes) (e f : Expr) :=
  Corr g Γ (refresh (pad x y ps).1 ft e,e) ((pad x y ps).2,f)

theorem packCorr {pid pd params arm pv wit tag tok zs cs}
    (lt : g.left.get x.scope.id = some ft) (get : g.src.packs.lookup? pid = some pd)
    (ok : (ds.length == pd.slotCount && rs.length ≤ pd.slotCount) = true)
    (read : rs.mapM (fun d => x.file.lookup d) = some js)
    (len : (ds.take rs.length).length = js.length)
    (tail : padTail g (unlock Γ) (leftMove x (ds.take rs.length) js) y (packPads (ds.drop rs.length) tag arm) ft e f) :
    Corr g Γ (x,.step (.mem (.mkPack pid params arm pv wit tag ds tok rs zs cs)) e) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have ad := (stepChoice (p := g.src) ht.pc (pick.rel.status.trans pick.ad.1)
    pick.src pick.tid pick.left).mpr trivial
  have h := pick.fullAlong ht hu suf valid
  obtain ⟨v,mv,same,post⟩ := (h.pc e f).moveLeft read len
  let ps := packPads (ds.drop rs.length) tag arm
  have info := fillSame ps v
  have eq : Same t (fill v ps) :=
    ⟨info.1.1.trans same.1,info.1.2.1.trans same.2.1,info.1.2.2.trans same.2.2⟩
  have ref : {u with expr := f} = u := by rw [← h.right]
  rw [ref] at post
  refine pick.skip (by omega) l ad (act := .pure) ?_ eq ?_
  · rw [execEq ht.pc,exec,Conc.memory,get,Simulation.someBind]
    dsimp only
    rw [ok]
    rw [show (guard (true = true) : Option Unit) = some () from rfl,Simulation.someBind]
    rw [mv,Simulation.someBind]
    unfold ps packPads
    rw [fillMap]
    cases tag <;> rfl
  rw [← eq.1.trans pick.tid]
  exact (post.padLeft ps).resume (by rw [padId]; exact lt) (by rw [pick.current]) (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left)

def zeroPads (zs : List Nat) : Pads := zs.map fun d => (d,.zeroSlot)

def Opens (g : World) (ft : FuncTypes) (x : Point) (b e : Expr) (rs ds zs : List Nat) :=
  ∀ {D t fs ξ s c v mm ext lim}, Real g.src.wordWidth D x t fs → Valid ξ t.tid D x.facts → t.expr = b →
    s = ξ.state → t.unpack rs ds zs = some v →
    ∃ act, Conc.transition g.src ft mm ext lim s t c = some (s,{v with expr := e},act) ∧ observeAction act = []

theorem openCorr {zs b} (lt : g.left.get x.scope.id = some ft)
    (allowed : ∀ {s : ConcState} {t : ThreadState} {c : SchedChoice}, t.expr = b → s.status = .running → s.threads.find? c.tid = some t →
      t.tid = c.tid → Active t → AdmissibleChoice g.src s c)
    (run : Opens g ft x b e rs ds zs)
    (read : (rs.take ds.length).mapM (fun d => x.file.lookup d) = some js)
    (len : ds.length = js.length)
    (tail : padTail g (unlock Γ) (leftMove x ds js) y (zeroPads zs) ft e f) :
    Corr g Γ (x,b) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have ad := allowed ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left
  have h := pick.fullAlong ht hu suf valid
  obtain ⟨v,mv,same,post⟩ := h.moveLeft read len
  have un : t.unpack rs ds zs = some (fill v (zeroPads zs)) := by
    rw [ThreadState.unpack,mv,Simulation.someBind]
    have eq := fillMap zs .zeroSlot [] v
    rw [List.append_nil] at eq
    rw [zeroPads,eq]; rfl
  obtain ⟨act,tr,silent⟩ := run (mm := o.mm) (ext := o.ext) (lim := (o.bound g.src.wordWidth)) (c := c)
    ht.toReal valid ht.pc pick.current.symm un
  have info := fillSame (zeroPads zs) v
  have eq : Same t (fill v (zeroPads zs)) :=
    ⟨info.1.1.trans same.1,info.1.2.1.trans same.2.1,info.1.2.2.trans same.2.2⟩
  apply pick.skip (by omega) l ad tr eq (quiet := silent)
  have pp := (post.padLeft (zeroPads zs)).pc e f
  rw [show {u with expr := f} = u by rw [← h.right]] at pp
  rw [← eq.1.trans pick.tid]
  exact pp.resume (by rw [padId]; exact lt) (by rw [pick.current]) (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left)

theorem zeroPc (zs : List Nat) (e : Expr) (a : ThreadState) :
    zs.foldl (fun u d => u.set d .zeroSlot) {a with expr := e} =
      {zs.foldl (fun u d => u.set d .zeroSlot) a with expr := e} := by
  induction zs generalizing a with
  | nil => rfl
  | cons z zs ih => exact ih (a.set z .zeroSlot)

theorem openSimple {pid params pv q tok zs cs} :
    Opens g ft x (.step (.mem (.openPack pid params pv q rs tok ds zs cs)) e) e rs ds zs := by
  intro D t fs ξ s c v mm ext lim _ _ pc _ hit
  rw [execEq pc,exec,Conc.memory]
  obtain ⟨a,mv,hit⟩ := option_bind_some hit
  cases hit
  have mv' : ({t with expr := e} : ThreadState).moves ds (rs.take ds.length) =
      some {a with expr := e} := by
    obtain ⟨_,gd,mv⟩ := option_bind_some mv
    obtain ⟨_,regs,mv⟩ := option_bind_some mv
    cases mv
    rw [ThreadState.moves,gd,Simulation.someBind]
    dsimp only
    rw [regs]; rfl
  rw [ThreadState.unpack,mv',Simulation.someBind]
  rw [zeroPc]; exact ⟨_,rfl,rfl⟩

def literalAt (x : Point) (r : Nat) : Option RawVal := do
  let i ← x.file.lookup r
  (x.facts.read i).findSome? fun z => match z with
    | .literal j v => if i == j then some v else none
    | _ => none

def knownArm (x : Point) (tag : Option Nat) (rs : List Nat) (d : PackDisc) : Option Nat := do
  let word := fun r => do
    let .word w ← literalAt x r | none
    return w.toNat
  match d with
  | .unit => return 0
  | .tag => word (← tag)
  | .nicheZero i => return if (← word (← listGet rs i)) == 0 then 0 else 1
  | .nicheNull i =>
    match ← literalAt x (← listGet rs i) with
    | .word w => guard (w.toNat == 0); return 0
    | .ptr .. => return 1
    | _ => none

theorem literalRead {v} (a : Real ww D x t fs) (ok : Valid ξ t.tid D x.facts)
    (get : literalAt x r = some v) : t.regs.find? r = some v := by
  obtain ⟨i,hit,get⟩ := option_bind_some get
  have found {zs : List Fact} (h : zs.findSome? (fun z => match z with
      | .literal j v => if i == j then some v else none
      | _ => none) = some v) : Fact.literal i v ∈ zs := by
    induction zs with
    | nil => cases h
    | cons z zs ih =>
      cases z <;> try exact .tail _ (ih h)
      rename_i j w
      rw [List.findSome?_cons] at h
      dsimp only at h
      by_cases eq : (i == j) = true
      · rw [ite_eq_left eq] at h
        cases Nat.beq_eq.mp eq; cases h; exact .head _
      rw [ite_eq_right eq] at h
      exact .tail _ (ih h)
  exact (a.regs.get hit).trans (congrArg some (ok (.literal i v) (found get)).1)

theorem knownDisc {tag d} (a : Real ww D x t fs) (ok : Valid ξ t.tid D x.facts)
    (get : knownArm x tag rs d = some i) : Conc.packArm t tag rs d = some i := by
  cases d with
  | unit => exact get
  | tag =>
    obtain ⟨r,h,get⟩ := option_bind_some get
    obtain ⟨v,l,get⟩ := option_bind_some get
    cases v <;> try contradiction
    rw [Conc.packArm,h,Simulation.someBind,ThreadState.nat,ThreadState.word,literalRead a ok l]
    exact get
  | nicheZero =>
    obtain ⟨r,h,get⟩ := option_bind_some get
    obtain ⟨n,num,get⟩ := option_bind_some get
    obtain ⟨v,l,num⟩ := option_bind_some num
    cases v <;> cases num
    rw [Conc.packArm,h,Simulation.someBind,ThreadState.nat,ThreadState.word,literalRead a ok l]
    exact get
  | nicheNull =>
    obtain ⟨r,h,get⟩ := option_bind_some get
    obtain ⟨v,l,get⟩ := option_bind_some get
    rw [Conc.packArm,h,Simulation.someBind,literalRead a ok l,Simulation.someBind]
    exact get

theorem openBranch {pid pd params pv tag tok specs es spec}
    (get : g.src.packs.lookup? pid = some pd) (arm : knownArm x tag rs pd.disc = some i)
    (hit : listGet specs i = some spec) (body : listGet es i = some e) :
    Opens g ft x (.branch (.brOpenPack pid params pv tag rs tok specs) es) e rs
      spec.valDsts spec.zeroWitDsts := by
  intro D t fs ξ s c v mm ext lim a ok pc _ un
  rw [Conc.transition,pc]
  dsimp only [Conc.narrow]
  rw [get,Simulation.someBind,knownDisc a ok arm,Simulation.someBind,
    hit,Simulation.someBind,un,Simulation.someBind]
  rw [show (pure (i,s,v,ConcAction.branch i) : Option (Nat × Conc.Change)) = some _ from rfl,Simulation.someBind]
  dsimp only
  rw [body]; exact ⟨_,rfl,rfl⟩

def padCheckLog (go : TraceGo g (unlock Γ)) (x y : Point) (ps : Pads) (ft : FuncTypes) (e f : Expr) :
    Logged (padTail g (unlock Γ) x y ps ft e f) :=
  go (refresh (pad x y ps).1 ft e,e) ((pad x y ps).2,f)

@[inline] def padCheck (go : Go g (unlock Γ)) (x y : Point) (ps : Pads) (ft : FuncTypes) (e f : Expr) :
    Check (padTail g (unlock Γ) x y ps ft e f) :=
  (padCheckLog (plainGo go) x y ps ft e f).toCheck

def openCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (y : Point) (b e f : Expr) (rs ds zs : List Nat)
    (allowed : ∀ {s : ConcState} {t : ThreadState} {c : SchedChoice}, t.expr = b →
      s.status = .running → s.threads.find? c.tid = some t →
      t.tid = c.tid → Active t → AdmissibleChoice g.src s c)
    (run : Opens g ft x b e rs ds zs) : Logged (Corr g Γ (x,b) (y,f)) :=
  match read : (rs.take ds.length).mapM (fun d => x.file.lookup d) with
  | none => .reject
  | some js =>
    if len : ds.length = js.length then
      (padCheckLog go (leftMove x ds js) y (zeroPads zs) ft e f).implies (openCorr lt allowed run read len)
    else .reject

@[inline] def openCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (y : Point) (b e f : Expr) (rs ds zs : List Nat)
    (allowed : ∀ {s : ConcState} {t : ThreadState} {c : SchedChoice}, t.expr = b →
      s.status = .running → s.threads.find? c.tid = some t →
      t.tid = c.tid → Active t → AdmissibleChoice g.src s c)
    (run : Opens g ft x b e rs ds zs) : Check (Corr g Γ (x,b) (y,f)) :=
  (openCheckLog (plainGo go) lt y b e f rs ds zs allowed run).toCheck

def packCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft) (y : Point) :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .step (.mem (.mkPack pid params arm pv wit tag ds tok rs zs cs)) e, f =>
    match get : g.src.packs.lookup? pid, read : rs.mapM (fun d => x.file.lookup d) with
    | some pd, some js =>
      if ok : (ds.length == pd.slotCount && rs.length ≤ pd.slotCount) = true ∧
          (ds.take rs.length).length = js.length then
        (padCheckLog (leftGo go 0) (leftMove x (ds.take rs.length) js) y (packPads (ds.drop rs.length) tag arm)
          ft e f).implies (packCorr lt get ok.1 read ok.2)
      else .reject
    | _,_ => .reject
  | .step (.mem (.openPack pid params pv q rs tok ds zs cs)) e, f =>
    openCheckLog (leftGo go 0) lt y _ e f rs ds zs (fun pc st get id live =>
      (stepChoice pc st get id live).mpr trivial) openSimple
  | .branch (.brOpenPack pid params pv tag rs tok specs) es, f =>
    match get : g.src.packs.lookup? pid with
    | none => .reject
    | some pd =>
      match arm : knownArm x tag rs pd.disc with
      | none => .reject
      | some i =>
        match hit : listGet specs i, body : listGet es i with
        | some spec, some e =>
          openCheckLog (leftGo go i) lt y _ e f rs spec.valDsts spec.zeroWitDsts (by
            intro s t c pc st get id live
            refine ⟨st,_,get,id,live.1,live.2,?_⟩
            rw [pc]; trivial) (openBranch get arm hit body)
        | _,_ => .reject
  | _,_ => .reject

@[inline] def packCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft) (y : Point) :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (packCheckLog (plainGo go) lt y e f).toCheck

/-! ## Features and dominated comparisons -/

theorem branchAd {k es} (pc : t.expr = .branch k es)
    (pick : Pick g o (Good g o n) ξ s z t u c) : AdmissibleChoice g.src s c := by
  refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
  rw [pc]; trivial

theorem hasFeature {isa k k' k''}
    (rt : g.right.get y.scope.id = some ft') (ty : ft'.capTy k = some (.feat isa))
    (hu : AtPC g.src.wordWidth D (y,.step (.ghost (.dupImm k k' k'')) f) u gs)
    (pick : Pick g o (Good g o n) ξ s z t u c) : s.caps isa = true := by
  obtain ⟨env,gh,idx,model⟩ := pick.target.model pick.ad.1
  obtain ⟨tg,_,act⟩ := selectGiven pick.target pick.ad pick.dst idx model
  have tab : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  cases act.ty.symm.trans tab
  have trace := act.trace
  rw [hu.pc] at trace
  dsimp only [plain] at trace
  obtain ⟨ctx,edge,_,_⟩ := trace.step_inv
  obtain ⟨⟨_,_⟩,tk,_⟩ := option_bind_some edge
  have cap := (Verify.Ctx.take_inv tk).1
  cases (trace.agrees.caps _ _ cap).symm.trans ty
  rw [pick.rel.caps]
  exact ConcStateWf.feat_sound model pick.dst act.ghost pick.right.1 cap

theorem featFold {isa d es}
    (lt : g.left.get x.scope.id = some ft) (get : listGet es i = some e)
    (cond : ∀ {D gs ξ o n} {s z : ConcState} {t u : ThreadState} {c}, AtPC g.src.wordWidth D (y,f) u gs → Valid ξ t.tid D x.facts →
      Pick g o (Good g o n) ξ s z t u c → (if s.caps isa then 0 else 1) = i)
    (tail : Corr g (unlock Γ) (x.clear,e) (y,f)) :
    Corr g Γ (x,.branch (.brHasFeat isa d) es) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  refine pick.skip (by omega) l (branchAd ht.pc pick) (v := {t with expr := e}) (act := .branch i) ?_
    ⟨rfl,rfl,rfl⟩ ?_
  · rw [Conc.transition,ht.pc]
    dsimp only [plain,Conc.narrow]
    rw [cond hu valid pick]
    change (some (i,s,t,ConcAction.branch i) >>= _) = _
    rw [Simulation.someBind]
    dsimp only
    rw [get]; rfl
  intro η arr
  exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨ht.toReal.pc _,rfl⟩ hu (suf.change arr.2.2.1)
    (valid.stable arr.2.2.1) (pick.tid.trans pick.tid'.symm)
    (pick.left.1.trans pick.right.1.symm) (pick.left.2.trans pick.right.2.symm)

def featCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .branch (.brHasFeat isa d) es, .step (.ghost (.dupImm k j l)) f =>
    match get : listGet es 0 with
    | some e =>
      if ty : ft'.capTy k = some (.feat isa) then
        (leftGo go 0 (x.clear,e) (y,.step (.ghost (.dupImm k j l)) f)).implies (featFold lt get (by
          intro D gs ξ o n s z t u c hu _ pick
          rw [hasFeature rt ty hu pick]; rfl))
      else .reject
    | _ => .reject
  | .branch (.brHasFeat isa d) es, f =>
    match get : listGet es 1 with
    | some e =>
      if mem : Fact.feat isa false ∈ x.facts then
        (leftGo go 1 (x.clear,e) (y,f)).implies (featFold lt get (by
          intro D gs ξ o n s z t u c _ valid pick
          have neg : ξ.state.caps isa = false := valid _ mem
          rw [← pick.current,neg]; rfl))
      else .reject
    | _ => .reject
  | _,_ => .reject

@[inline] def featCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (featCheckLog (plainGo go) lt rt e f).toCheck

inductive Question where
  | feat (isa : IsaFeat)
  | cmp (kind i j : Nat)
  deriving DecidableEq

def Question.fact (q : Question) (b : Bool) : Fact :=
  match q with
  | .feat isa => .feat isa b
  | .cmp k i j => .test k i j b

def Query (D : Data) (k i j : Nat) : Option Bool := do
  let .word a := D.val i | none
  let .word b := D.val j | none
  return compareWord k a b

def Question.eval (ξ : Snap) (D : Data) : Question → Option Bool
  | .feat isa => some (ξ.state.caps isa)
  | .cmp k i j => Query D k i j

theorem Question.holds {q : Question} {b : Bool} :
    (q.fact b).ok ξ tid D ↔ q.eval ξ D = some b := by
  cases q with
  | feat => exact ⟨fun h => congrArg some h,fun h => Option.some.inj h⟩
  | cmp k i j =>
    constructor
    · rintro ⟨a,c,h,l,eq⟩
      rw [Question.eval,Query,h,l]
      exact congrArg some eq
    intro h
    change Query D k i j = some b at h
    unfold Query at h
    cases l : D.val i <;> rw [l] at h <;> try contradiction
    cases r : D.val j <;> rw [r] at h <;> try contradiction
    exact ⟨_,_,l,r,Option.some.inj h⟩

def answer (s : ConcState) (t v : ThreadState) (b : Bool) : Nat × Conc.Change :=
  if b then (0,s,v,.branch 0) else (1,s,t,.branch 1)

def Asks (p : Prog) (ft : FuncTypes) (x : Point) (k : NarrowCond) (q : Question) (yes : Point) :=
  yes.facts = x.facts ∧ ∀ {D t fs} {ξ : Snap} {s : ConcState} {c}, Real p.wordWidth D x t fs → ξ.state.caps = s.caps →
    ∃ v, Same t v ∧ Real p.wordWidth D yes v fs ∧ Conc.narrow p ft c s t k = (q.eval ξ D).map (answer s t v)

theorem askFeat {isa d} : Asks p ft x (.brHasFeat isa d) (.feat isa) x := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a eq
  refine ⟨t,⟨rfl,rfl,rfl⟩,a,?_⟩
  rw [Conc.narrow,Question.eval,eq]
  cases s.caps isa <;> rfl

theorem moveOne (a : Real ww D x t fs) (hit : x.file.lookup r = some i) (d : Nat) :
    ∃ v, Same t v ∧ Real ww D (leftMove x [d] [i]) v fs ∧ t.moves [d] [r] = some v := by
  obtain ⟨v,mv,same,rv,_⟩ := a.move (ds := [d]) (rs := [r]) (js := [i])
    (by change (x.file.lookup r >>= fun a => some [a]) = some [i]; rw [hit]; rfl) rfl
  exact ⟨_,same,rv,mv⟩

theorem askNz {d w} (ty : ft.valTy r = some (.bits (.int w))) (hit : x.file.lookup r = some i) :
    Asks p ft x (.brNz r d) (.cmp 0 i i) (leftMove x [d] [i]) := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a _
  obtain ⟨v,same,rv,mv⟩ := moveOne (x := x) a hit d
  refine ⟨_,same,rv,?_⟩
  rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get hit,Question.eval,Query]
  cases D.val i <;> try rfl
  rw [ty,mv]
  rfl

theorem askBound {d r₂} (hit : x.file.lookup r = some i) (arg : x.file.lookup r₂ = some j)
    (strict : Bool) :
    Asks p ft x (if strict then .brLt r r₂ d else .brLe r r₂ d)
      (.cmp (if strict then 1 else 2) i j) (leftMove x [d] [i]) := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a _
  obtain ⟨v,same,rv,mv⟩ := moveOne (x := x) a hit d
  refine ⟨_,same,rv,?_⟩
  cases strict
  · rw [ite_eq_right (by decide : ¬ false = true),Conc.narrow]
    rw [ThreadState.nat,ThreadState.word,a.regs.get hit,
      ThreadState.nat,ThreadState.word,a.regs.get arg,mv,Question.eval,Query]
    cases D.val i <;> try rfl
    cases D.val j <;> rfl
  · rw [ite_eq_left (rfl : true = true),Conc.narrow]
    rw [ThreadState.nat,ThreadState.word,a.regs.get hit,
      ThreadState.nat,ThreadState.word,a.regs.get arg,mv,Question.eval,Query] <;>
    cases D.val i <;> try rfl
    cases D.val j <;> rfl

def dropDst (x : Point) (d : Nat) := x.withFile (x.file.erase d)

theorem dropReal (a : Real ww D x t fs) (d v) : Real ww D (dropDst x d) (t.set d v) fs := by
  refine ⟨a.id,?_,?_,a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩
  · intro r j m
    obtain ⟨m,ne⟩ := File.erased (a := x.file) (d := d) m
    change (t.regs.insert d v).find? r = _
    rw [SortedMap.find?_insert_ne _ _ ne]
    exact a.regs _ _ m
  intro r j m
  obtain ⟨m,ne⟩ := File.erased (a := x.file) (d := d) m
  change (t.deps.erase d).get r = _
  rw [RegDep.get,RegDep.erase,SortedMap.find?_erase_ne _ ne]
  exact a.deps _ _ m

theorem askLength {d stride lo hi} (ty : ft.valTy r = some (.len stride lo hi))
    (hit : x.file.lookup r = some i) :
    Asks p ft x (.brNz r d) (.cmp 0 i i) (dropDst x d) := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a _
  refine ⟨t.set d .zeroSlot,⟨rfl,rfl,rfl⟩,dropReal (x := x) a _ _,?_⟩
  rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get hit,Question.eval,Query,ty]
  cases D.val i <;> rfl

structure Asked (p : Prog) (ft : FuncTypes) (x : Point) (k : NarrowCond) where
  q : Question
  yes : Point
  proof : Asks p ft x k q yes

def ask (p : Prog) (ft : FuncTypes) (x : Point) :
    (k : NarrowCond) → Option (Asked p ft x k)
  | .brHasFeat _ _ => some ⟨_,_,askFeat⟩
  | .brNz r _ =>
    match ty : ft.valTy r, src : x.file.lookup r with
    | some (.bits (.int _)), some _ => some ⟨_,_,askNz ty src⟩
    | some (.len ..),some _ => some ⟨_,_,askLength ty src⟩
    | _,_ => none
  | .brLt r r₂ d =>
    match a : x.file.lookup r, b : x.file.lookup r₂ with
    | some _,some _ => some ⟨_,_,askBound (d := d) a b true⟩
    | _,_ => none
  | .brLe r r₂ d =>
    match a : x.file.lookup r, b : x.file.lookup r₂ with
    | some _,some _ => some ⟨_,_,askBound (d := d) a b false⟩
    | _,_ => none
  | _ => none

theorem jumpBranch {k es v act} (pc : t.expr = .branch k es)
    (narr : Conc.narrow p ft c s t k = some (i,s,v,act)) (get : listGet es i = some e) :
    Conc.transition p ft mm ext lim s t c = some (s,{v with expr := e},act) := by
  rw [Conc.transition,pc]
  dsimp only
  rw [narr,Simulation.someBind]; dsimp only; rw [get]; rfl

theorem askCorr {k k' a b e' f' q}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (left : Asks g.src ft x k q a) (right : Asks g.dst ft' y k' q b)
    (yes : Corr g (unlock Γ) (a.clear.add (q.fact true),e) (b,f))
    (no : Corr g (unlock Γ) (x.clear.add (q.fact false),e') (y,f')) :
    Corr g Γ (x,.branch k [e,e']) (y,.branch k' [f,f']) := by
  obtain ⟨kYes,yes⟩ := yes
  obtain ⟨kNo,no⟩ := no
  refine ⟨kYes+kNo,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  obtain ⟨v,hv,va,sv⟩ := left.2 (ξ := ξ) (c := c) (s := s) ht.toReal (by rw [pick.current])
  obtain ⟨w,hw,wb,zw⟩ := right.2 (ξ := ξ) (c := c) (s := z) (D := D) (t := u) (fs := gs) (by rw [← g.width]; exact hu.toReal)
    (by rw [pick.current,pick.rel.caps])
  rw [← g.width] at wb
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (branchAd ht.pc pick)
  intro v' w' act tr
  cases eq : q.eval ξ D with
  | none =>
    rw [Conc.transition,ht.pc] at tr
    dsimp only [plain] at tr
    rw [sv,eq] at tr; contradiction
  | some bit =>
    rw [eq] at sv zw
    cases bit
    · have l := jumpBranch (mm := o.mm) (ext := o.ext) (lim := (o.bound g.src.wordWidth)) (i := 1)
        (act := .branch 1) (e := e') (v := t) ht.pc sv rfl
      cases l.symm.trans tr
      refine ⟨_,_,_,jumpBranch (i := 1) (act := .branch 1) (e := f') (v := u) hu.pc zw rfl,
        pick.rel,?_,(fun bad => nomatch bad),rfl⟩
      intro η arr
      have learned := valid.add (z := q.fact false) (Question.holds.mpr eq)
      exact (later no entries hyp (by omega) capL).pair ⟨ht.toReal.pc _,rfl⟩ ⟨hu.toReal.pc _,rfl⟩
        (suf.down.change arr.2.2.1) ((valid.stable arr.2.2.1).add
          (learned.stable arr.2.2.1 _ (Store.mem_clear.mpr ⟨Store.newest _ _,by cases q <;> rfl⟩)))
        h.tid h.done h.joined
    have l := jumpBranch (mm := o.mm) (ext := o.ext) (lim := (o.bound g.src.wordWidth)) (i := 0)
      (act := .branch 0) (e := e) (v := v) ht.pc sv rfl
    cases l.symm.trans tr
    refine ⟨_,_,_,jumpBranch (i := 0) (act := .branch 0) (e := f) (v := w) hu.pc zw rfl,
      pick.rel,?_,(fun bad => nomatch bad),rfl⟩
    intro η arr
    have learned := valid.add (z := q.fact true) (Question.holds.mpr eq)
    have ok : Valid η v.tid D (a.clear.add (q.fact true)).facts := by
      unfold Point.add Point.clear
      dsimp only
      rw [left.1,hv.1]
      exact (valid.stable arr.2.2.1).add
        (learned.stable arr.2.2.1 _ (Store.mem_clear.mpr ⟨Store.newest _ _,by cases q <;> rfl⟩))
    exact (later yes entries hyp (by omega) capL).pair ⟨va.pc _,rfl⟩ ⟨wb.pc _,rfl⟩
      (suf.down.change arr.2.2.1) ok (hv.1.trans (h.tid.trans hw.1.symm))
      (hv.2.1.trans (h.done.trans hw.2.1.symm)) (hv.2.2.trans (h.joined.trans hw.2.2.symm))

theorem knownCorr {k a q e'} (lt : g.left.get x.scope.id = some ft)
    (left : Asks g.src ft x k q a) (bit : Bool) (mem : q.fact bit ∈ x.facts)
    (tail : Corr g (unlock Γ) (if bit then (a.clear,e) else (x.clear,e')) (y,f)) :
    Corr g Γ (x,.branch k [e,e']) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  obtain ⟨v,hv,va,sv⟩ := left.2 (ξ := ξ) (c := c) (s := s) ht.toReal (by rw [pick.current])
  have eq := Question.holds.mp (valid _ mem)
  rw [eq] at sv
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  cases bit
  · apply pick.skip (by omega) l (branchAd ht.pc pick)
      (jumpBranch (i := 1) (act := .branch 1) (e := e') (v := t) ht.pc sv rfl) ⟨rfl,rfl,rfl⟩
    intro η arr
    exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨ht.toReal.pc _,rfl⟩ hu (suf.change arr.2.2.1)
      (valid.stable arr.2.2.1) h.tid h.done h.joined
  apply pick.skip (by omega) l (branchAd ht.pc pick)
    (jumpBranch (i := 0) (act := .branch 0) (e := e) (v := v) ht.pc sv rfl) hv
  intro η arr
  have ok : Valid η v.tid D a.clear.facts := by
    unfold Point.clear; dsimp only; rw [left.1,hv.1]; exact valid.stable arr.2.2.1
  exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨va.pc _,rfl⟩ hu (suf.change arr.2.2.1)
    ok (hv.1.trans h.tid) (hv.2.1.trans h.done) (hv.2.2.trans h.joined)

def decisionLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .branch k [e,e'],f =>
    match ask g.src ft x k with
    | none => .reject
    | some a =>
      if hit : a.q.fact true ∈ x.facts then
        ((go (a.yes.clear,e) (y,f)).via (.left 0)).implies (knownCorr lt a.proof true hit)
      else if hit : a.q.fact false ∈ x.facts then
        ((go (x.clear,e') (y,f)).via (.left 1)).implies (knownCorr lt a.proof false hit)
      else match f with
      | .branch k' [f,f'] =>
        match ask g.dst ft' y k' with
        | none => .reject
        | some b =>
          if eq : a.q = b.q then
            (((go (a.yes.clear.add (a.q.fact true),e) (b.yes,f)).via (.arm 0)).both
              ((go (x.clear.add (a.q.fact false),e') (y,f')).via (.arm 1))).implies
              fun h => askCorr lt rt a.proof (eq.symm ▸ b.proof) h.1 h.2
          else .reject
      | _ => .reject
  | _,_ => .reject

@[inline] def decision (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (decisionLog (plainGo go) lt rt e f).toCheck

open Verify (V)
open SoundnessMemPack (argAt)

/-! ## In-scope witnesses

A type table records the types of all definitions, including definitions in
sibling arms. The unused join in the intermediate body makes the verifier
check both operands in the same scope. Its loop arguments recover the two
live values in a single instantiation. -/

def probe (j r w : Nat) (ds : ValPorts) (body next : Expr) :=
  Expr.jp j [] [] {} (.loop [r,w] [] {} ds [] {} body) next

theorem probeValues {a b : V} {j w ds body}
    (rt : g.right.get y.scope.id = some ft')
    (ty : ft'.valTy r = some a) (wit : ft'.valTy w = some b)
    (hu : AtPC g.src.wordWidth D (y,probe j r w ds body f) u gs) (pick : Pick g o (Good g o n) ξ s z t u c) :
    ∃ pools log inst v v', u.regs.find? r = some v ∧ ConcValSat g.dst z.heap.raw pools log inst a v ∧
      u.regs.find? w = some v' ∧ ConcValSat g.dst z.heap.raw pools log inst b v' := by
  obtain ⟨env,gh,idx,model⟩ := pick.target.model pick.ad.1
  obtain ⟨tg,_,act⟩ := selectGiven pick.target pick.ad pick.dst idx model
  have tab : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  cases act.ty.symm.trans tab
  have trace := act.trace
  rw [hu.pc] at trace
  dsimp only [plain,probe] at trace
  obtain ⟨ctx,_,_,_,_,_,bind,_,loop,_⟩ := trace.jp_inv
  obtain ⟨_,_,_,_,ports,_,_,_,done,_⟩ := loop.loop_inv
  obtain ⟨_,transfer,_⟩ := option_bind_some done
  obtain ⟨_,gd,_⟩ := option_bind_some transfer
  have args := (Bool.and_eq_true_iff.mp (passed gd)).2
  have vs : ctx.vs = tg.ctx.vs := by
    obtain ⟨_,fresh,bind⟩ := option_bind_some bind
    obtain ⟨_,_,bind⟩ := option_bind_some bind
    obtain ⟨_,eq,bind⟩ := option_bind_some bind
    cases eq; cases bind
    obtain ⟨_,_,fresh⟩ := option_bind_some fresh
    obtain ⟨_,_,fresh⟩ := option_bind_some fresh
    cases fresh; rfl
  have live {i t} (hit : ft'.valTy i = some t) (m : i ∈ [r,w]) : tg.ctx.val i = some t := by
    have read : ∃ ty, ctx.val i = some ty := by
      generalize ports.vs.map (ExistsWits.substVal {}) = vals at args
      have len := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp args).1
      cases vals with
      | nil => cases len
      | cons h tail =>
        cases tail with
        | nil => cases len
        | cons h' tail =>
          cases m with
          | head => obtain ⟨_,eq,v⟩ := argAt args (j := 0) rfl; cases eq; exact ⟨_,v⟩
          | tail _ m =>
            cases m with
            | head => obtain ⟨_,eq,v⟩ := argAt args (j := 1) rfl; cases eq; exact ⟨_,v⟩
            | tail _ m => cases m
    obtain ⟨v,val⟩ := read
    rw [Verify.Ctx.val,vs] at val
    cases (trace.agrees.values _ _ val).symm.trans hit
    exact val
  obtain ⟨v,get,sat,_⟩ := act.act.regsSat _ _ (live ty (.head _))
  obtain ⟨w,get',sat',_⟩ := act.act.regsSat _ _ (live wit (.tail _ (.head _)))
  exact ⟨gh.pools,gh.log,tg.inst,_,_,get,sat,get',sat'⟩

theorem blockLoc {h : RawHeap} {l b} (get : h.getBlock l = some b) : b.loc = l := by
  unfold RawHeap.getBlock at get
  generalize h.blocks = blocks at get
  induction blocks with
  | nil => cases get
  | cons a bs ih =>
    rw [RawHeap.findBlock] at get
    split at get
    · cases get; assumption
    exact ih get

theorem divides {a b c : Nat} (h : a % b = 0) (k : b % c = 0) : a % c = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero k) (Nat.dvd_of_mod_eq_zero h))

theorem alignedProbe {j w ds body ty cell lo hi b a}
    (rt : g.right.get y.scope.id = some ft')
    (ptr : ft'.valTy r = some (.ptr ty (.cell cell) lo hi))
    (wit : ft'.valTy w = some (.align cell lo b)) (mod : b % a = 0)
    (hu : AtPC g.src.wordWidth D (y,probe j r w ds body f) u gs) (pick : Pick g o (Good g o n) ξ s z t u c) :
    ∃ addr, Conc.address z.heap.raw u r = some addr ∧ addr % a = 0 := by
  obtain ⟨_,_,_,v,v',get,sat,_,proof⟩ := probeValues rt ptr wit hu pick
  cases v <;> try contradiction
  cases v' <;> try contradiction
  obtain ⟨block,_,_,_,atL,own,pos,_,le,bd,_⟩ := sat
  obtain ⟨l,o,loc,off,h,read,_,align⟩ := proof
  cases loc.symm.trans own
  cases off.symm.trans pos
  dsimp only at read align
  rw [blockLoc atL] at read
  cases atL.symm.trans read
  exact ⟨_,SoundnessBranch.addressOf get atL (Nat.le_trans le bd),divides align mod⟩

theorem positiveProbe {j w ds body stride lo hi}
    (rt : g.right.get y.scope.id = some ft')
    (len : ft'.valTy r = some (.len stride lo hi))
    (wit : ft'.valTy w = some (.ltPos lo hi))
    (hu : AtPC g.src.wordWidth D (y,probe j r w ds body f) u gs) (pick : Pick g o (Good g o n) ξ s z t u c) :
    ∃ k, u.nat r = some k ∧ k ≠ 0 := by
  obtain ⟨_,_,_,v,v',get,sat,_,proof⟩ := probeValues rt len wit hu pick
  cases v <;> try contradiction
  cases v' <;> try contradiction
  obtain ⟨a,l,h,_⟩ := sat
  obtain ⟨_,_,l',h',lt⟩ := proof
  cases l.symm.trans l'
  cases h.symm.trans h'
  refine ⟨_,SoundnessBranch.readNat get,?_⟩
  intro eq
  rw [eq,Nat.mul_zero,Nat.add_zero] at lt
  exact Nat.lt_irrefl _ lt

theorem weakenSilent {d w a} (lt : ts.get x.scope.id = some ft) :
    Silent p ts (plain (x,.step (.ghost (.alignWeaken d w a)) e)) (plain (dropDst x d,e)) 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro D t fs h _
  refine ⟨ft,({t with expr := e} : ThreadState).set d .zeroSlot,.ghost,
    by rw [h.id]; exact lt,⟨rfl,rfl,rfl⟩,⟨dropReal (x := x) (h.toReal.pc e) _ _,rfl⟩,
    (fun bad => nomatch bad),rfl,?_,?_⟩
  · intro s c st get tid active
    exact (stepChoice h.pc st get tid active).mpr True.intro
  intro s c mm ext lim
  rw [execEq h.pc,ite_eq_right (fun k => k.1 rfl)]
  rfl

theorem alignedType {ty cell lo hi a d es}
    (lt : g.left.get x.scope.id = some ft)
    (tyR : ft.valTy r = some (.ptr ty (.cell cell) lo hi))
    (ok : a = 1 ∨ (∃ n, ty.align? g.src.wordWidth g.src.schema = some n ∧ n % a = 0))
    (ht : AtPC g.src.wordWidth D (x,.branch (.brAligned r a d) es) t fs)
    (pick : Pick g o (Good g o n) ξ s z t u c) :
    ∃ addr, Conc.address s.heap.raw t r = some addr ∧ addr % a = 0 := by
  obtain ⟨env,hist⟩ := pick.hist
  obtain ⟨tg,_,act⟩ := selectGiven hist.wf (branchAd ht.pc pick) pick.src hist.index hist.valid
  have tab : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  cases act.ty.symm.trans tab
  have trace := act.trace
  rw [ht.pc] at trace
  dsimp only [plain] at trace
  obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
  obtain ⟨v,val,_⟩ := option_bind_some run
  cases (trace.agrees.values _ _ val).symm.trans tyR
  obtain ⟨z,get,sat,_⟩ := act.act.regsSat _ _ val
  cases z <;> try contradiction
  obtain ⟨_,_,_,_,block,_,_,_,le,bd,align,yes,_⟩ := sat
  refine ⟨_,SoundnessBranch.addressOf get block (Nat.le_trans le bd),?_⟩
  rcases ok with rfl | ⟨_,al,mod⟩
  · exact Nat.mod_one _
  cases align.symm.trans al
  exact divides yes mod

def Sure (g : World) (ft : FuncTypes) (x y : Point) (k : NarrowCond) (es : List Expr)
    (f : Expr) (d : Nat) :=
  ∀ {D t u fs gs ξ s z o n c}, AtPC g.src.wordWidth D (x,.branch k es) t fs → AtPC g.src.wordWidth D (y,f) u gs →
    Pick g o (Good g o n) ξ s z t u c →
    Conc.narrow g.src ft c s t k = some (0,s,t.set d .zeroSlot,.branch 0)

theorem sureCorr {k es d} (lt : g.left.get x.scope.id = some ft) (get : listGet es 0 = some e)
    (sure : Sure g ft x y k es f d) (tail : Corr g (unlock Γ) ((dropDst x d).clear,e) (y,f)) :
    Corr g Γ (x,.branch k es) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := pick.along ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  apply pick.skip (by omega) l (branchAd ht.pc pick) (jumpBranch ht.pc (sure ht hu pick) get) ⟨rfl,rfl,rfl⟩
  intro η arr
  exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨(dropReal (x := x) ht.toReal d .zeroSlot).pc _,rfl⟩ hu
    (suf.change arr.2.2.1) (valid.stable arr.2.2.1) h.tid h.done h.joined

theorem sureAligned {a d es}
    (addr : ∀ {D t u fs gs ξ s z o n c}, AtPC g.src.wordWidth D (x,.branch (.brAligned r a d) es) t fs →
      AtPC g.src.wordWidth D (y,f) u gs → Pick g o (Good g o n) ξ s z t u c →
      ∃ addr, Conc.address s.heap.raw t r = some addr ∧ addr % a = 0) :
    Sure g ft x y (.brAligned r a d) es f d := by
  intro D t u fs gs ξ s z o n c ht hu pick
  obtain ⟨_,get,mod⟩ := addr ht hu pick
  rw [Conc.narrow,get,Simulation.someBind]
  dsimp only
  rw [mod]; rfl

theorem surePositive {d es stride lo hi}
    (ty : ft.valTy r = some (.len stride lo hi))
    (nz : ∀ {D t u fs gs ξ s z o n c}, AtPC g.src.wordWidth D (x,.branch (.brNz r d) es) t fs →
      AtPC g.src.wordWidth D (y,f) u gs → Pick g o (Good g o n) ξ s z t u c →
      ∃ k, t.nat r = some k ∧ k ≠ 0) : Sure g ft x y (.brNz r d) es f d := by
  intro D t u fs gs ξ s z o n c ht hu pick
  obtain ⟨m,get,ne⟩ := nz ht hu pick
  rw [Conc.narrow,get,Simulation.someBind,ty,Simulation.someBind]
  cases m with
  | zero => exact False.elim (ne rfl)
  | succ => rfl

def probeCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .branch (.brAligned r a d) (e::_es), .jp j [] [] ⟨[],[],[],[],[]⟩ (.loop [r',w] [] ⟨[],[],[],[],[]⟩ ds [] ⟨[],[],[],[],[]⟩ body) f =>
    match ty : ft'.valTy r', wit : ft'.valTy w with
    | some (.ptr _ (.cell c) l _), some (.align c' l' b) =>
      if ok : c = c' ∧ l = l' ∧ b % a = 0 then
        ((testReads x y [r] [r']).along
          (leftGo go 0 ((dropDst x d).clear,e) (y,probe j r' w ds body f))).implies (by
            obtain ⟨rfl,rfl,mod⟩ := ok
            rintro ⟨read,tail⟩
            apply sureCorr lt rfl _ tail
            apply sureAligned
            intro D t u fs gs ξ s z o n choice ht hu pick
            have ptr := (read.uncons ht.toReal hu.toReal).1
            unfold Conc.address ThreadState.ptr
            rw [ptr,pick.rel.heap]
            exact alignedProbe rt ty wit mod hu pick)
      else .reject
    | _,_ => .reject
  | .branch (.brNz r d) (e::_es), .jp j [] [] ⟨[],[],[],[],[]⟩ (.loop [r',w] [] ⟨[],[],[],[],[]⟩ ds [] ⟨[],[],[],[],[]⟩ body) f =>
    match src : ft.valTy r, ty : ft'.valTy r', wit : ft'.valTy w with
    | some (.len ..),some (.len _ l h),some (.ltPos l' h') =>
      if ok : l = l' ∧ h = h' then
        ((testReads x y [r] [r']).along
          (leftGo go 0 ((dropDst x d).clear,e) (y,probe j r' w ds body f))).implies (by
            obtain ⟨rfl,rfl⟩ := ok
            rintro ⟨read,tail⟩
            apply sureCorr lt rfl _ tail
            apply surePositive src
            intro D t u fs gs ξ s z o n choice ht hu pick
            have value := (read.uncons ht.toReal hu.toReal).1
            unfold ThreadState.nat ThreadState.word
            rw [value]
            exact positiveProbe rt ty wit hu pick)
      else .reject
    | _,_,_ => .reject
  | _,_ => .reject

@[inline] def probeCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (probeCheckLog (plainGo go) lt rt e f).toCheck

def simpleAlignLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft) (y : Point) :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .branch (.brAligned r a d) (e::_es),f =>
    match ty : ft.valTy r with
    | some (.ptr el (.cell _) ..) =>
      let tail := fun (_ : Unit) => leftGo go 0 ((dropDst x d).clear,e) (y,f)
      if one : a = 1 then
        (tail ()).implies (sureCorr lt rfl (sureAligned (fun ht _ => alignedType lt ty (.inl one) ht)))
      else match eq : el.align? g.src.wordWidth g.src.schema with
      | some b =>
        if ok : b % a = 0 then
          (tail ()).implies (sureCorr lt rfl
            (sureAligned (fun ht _ => alignedType lt ty (.inr ⟨b,eq,ok⟩) ht)))
        else .reject
      | none => .reject
    | _ => .reject
  | _,_ => .reject

@[inline] def simpleAlign (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft) (y : Point) :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (simpleAlignLog (plainGo go) lt y e f).toCheck

def replayLog (g : World) (Γ : List Goal) (x y : Point) (go : TraceGo g (unlock Γ))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (e f : Expr) : Logged (Corr g Γ (x,e) (y,f)) :=
  let align := simpleAlignLog (x := x) go lt y e f
  if align.ok then align else
  let branch := decisionLog (x := x) (y := y) go lt rt e f
  if branch.ok then branch else
  let pack := packCheckLog (x := x) go lt y e f
  if pack.ok then pack else
  let step := memoryCheckLog (x := x) (y := y) go lt rt e f
  if step.ok then step else syncCheckLog g Γ x y go lt rt e f

@[inline] def replay (g : World) (Γ : List Goal) (x y : Point) (go : Go g (unlock Γ))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (e f : Expr) : Check (Corr g Γ (x,e) (y,f)) :=
  (replayLog g Γ x y (plainGo go) lt rt e f).toCheck

@[inline] def plainRecur (go : Recur g) : TraceRecur g :=
  fun p Γ => plainGo (go p Γ)

-- Only control transfers can land on a previously certified header.
def followLog (g : World) (go : TraceRecur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Logged (Corr g Γ a b) :=
  match edge with
  | .jmp .. | .loop .. | .contLoop .. | .ret .. =>
    let hit := Logged.plain (closed g Γ a b)
    if hit.ok then hit else go preferRight Γ a b
  | _ => go preferRight Γ a b

@[inline] def follow (g : World) (go : Recur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  (followLog g (plainRecur go) edge preferRight Γ a b).toCheck

def beforeQuietLog (g : World) (go : TraceRecur g) (Γ : List Goal) (x y : Point)
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | e,.step (.ghost (.alignWeaken d _ _)) f =>
    ((go false (advanceTarget Γ)
      (x,e) (dropDst y d,f)).via .right).implies (skipRight (weakenSilent rt))
  | e,f =>
    let proof := probeCheckLog (x := x) (y := y) (go false (unlock Γ)) lt rt e f
    if proof.ok then proof else featCheckLog (x := x) (y := y) (go false (unlock Γ)) lt rt e f

@[inline] def beforeQuiet (g : World) (go : Recur g) (Γ : List Goal) (x y : Point)
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (beforeQuietLog g (plainRecur go) Γ x y lt rt e f).toCheck

def walkLog (g : World) (sync : Bool) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
    let fold : Logged (Corr g Γ a b) := if sync then .reject else
      match lt : g.left.get a.1.scope.id, rt : g.right.get b.1.scope.id with
      | some _,some _ => beforeQuietLog g go Γ a.1 b.1 lt rt a.2 b.2
      | _,_ => .reject
    if fold.ok then fold else
    let r := quiet false g.dst g.right b.1.toPoint b.2
    let l := quiet false g.src g.left a.1.toPoint a.2
    match (if preferRight && r.isSome then none else l),r with
    | some st,_ =>
      if h : st.need = 0 then
        ((followLog g go a.2 true (unlock Γ) (⟨st.out.1,a.1.clear.facts⟩,st.out.2) b).via .quietLeft).implies
          (skipLeft (b := st.out) (by rw [← h]; exact st.proof))
      else .reject
    | none,some st =>
      if h : st.need = 0 then
        ((followLog g go b.2 false (advanceTarget Γ) a (⟨st.out.1,.empty⟩,st.out.2)).via .quietRight).implies
          (skipRight (by rw [← h]; exact st.proof))
      else .reject
    | none,none =>
      match lt : g.left.get a.1.scope.id, rt : g.right.get b.1.scope.id with
      | some _,some _ =>
        if sync then syncCheckLog g Γ a.1 b.1 (go false (unlock Γ)) lt rt a.2 b.2
        else replayLog g Γ a.1 b.1 (go false (unlock Γ)) lt rt a.2 b.2
      | _,_ => .reject

@[inline] def walk (g : World) (sync : Bool) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (walkLog g sync (plainRecur go) preferRight Γ a b).toCheck

def header (x : Point) (ps : ValPorts) (body : Expr) : CodeAt :=
  (many ⟨x.toPoint.atLoop (some (ps.map Prod.fst,body)),x.clear.facts⟩ (ps.map Prod.fst),body)

def boundary (a b : CodeAt) : Option Goal :=
  match a.2, b.2 with
  | .jp i ps _ _ body _, .jp j qs _ _ body' _ =>
    if i == j && ps.length == qs.length then
      some ⟨(many a.1.clear (ps.map Prod.fst),body),(many b.1 (qs.map Prod.fst),body'),false,false⟩
    else none

  | .loop _ _ _ ps _ _ body, .loop _ _ _ qs _ _ body' =>
    if ps.length == qs.length then some ⟨header a.1 ps body,header b.1 qs body',true,true⟩ else none
  | _,_ => none
def checkAtLog (g : World) (sync : Bool) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
  let cycle : Logged (Corr g Γ a b) := match b.2 with
    | .contLoop .. => Logged.plain (closed g Γ a b)
    | _ => .reject
  if cycle.ok then cycle else
  match boundary a b with
  | none =>
    -- Hoisting the first load can separate the two loop binders. At
    -- an unmatched backedge check one trip from the actual pair of PCs.
    -- Neither side has made progress at the point of assumption.
    match b.2 with
    | .contLoop .. =>
      (walkLog g sync go preferRight (⟨a,b,true,true⟩::Γ) a b).implies loopCut
    | _ => walkLog g sync go preferRight Γ a b
  | some h =>
    let body : Logged (Corr g Γ h.left h.right) := if h.guarded then
        (go false (⟨h.left,h.right,true,true⟩::Γ) h.left h.right).implies loopCut
      else go false Γ h.left h.right
    if body.ok then
      ((body.via (.header 1)).both (walkLog g sync go preferRight (⟨h.left,h.right,false,false⟩::Γ) a b)).implies
        (fun pair => cut pair.1 pair.2)
    else .reject

@[inline] def checkAt (g : World) (sync : Bool) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (checkAtLog g sync (plainRecur go) preferRight Γ a b).toCheck

@[noinline] def traceCheck (g : World) (sync : Bool) : Nat → TraceRecur g
  | 0 => fun _ _ _ _ => .reject
  | fuel+1 => fun pref Γ a b =>
    (checkAtLog g sync (traceCheck g sync fuel) pref Γ a b).record

@[noinline] def checkMode (g : World) (sync : Bool) : Nat → Recur g
  | 0 => fun _ _ _ _ => reject
  | fuel+1 => checkAt g sync (checkMode g sync fuel)

def check (g : World) := checkMode g false

open StructOpt (cost)
def checkFuel (f d : Func) : Nat := 16 + 4 * (cost f.body + cost d.body)

def candidate (p : Prog) (phase : Verify.Table Func) (ts : ProgTypes) (env : Verify.Env) (f : Func) : Option Func := do
  let d ← phase.get f.id
  guard (decide (d.body ≠ f.body))
  let _ ← Verify.checkFunc env d
  let ft ← FuncTypes.build env d
  let us := (Verify.Table.nil : ProgTypes).put f.id ft
  let g : World := ⟨p,p,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  guard (check g (checkFuel f d) false [] (Start f) (Start d)).ok
  return d

def editIn (p : Prog) (phase : Verify.Table Func) (env : Option Verify.Env) (ts : Option ProgTypes)
    (f : Func) : Func :=
  let d := (do candidate p phase (← ts) (← env) f).getD f
  {f with body := d.body, numVals := d.numVals, numCaps := d.numCaps, numPacks := d.numPacks}

-- Pass the indexes across the map boundary explicitly so the compiled
-- loop constructs them once for the whole program.
@[noinline] def draftIn (p : Prog) (phase : Prog) (env : Option Verify.Env) (ts : Option ProgTypes) :=
  {p with funcs := p.funcs.map (editIn p (StructOpt.funcIndex phase) env ts)}

open StructOpt (Edits edit batch interface inDraft edit_paramVals draftLookup Report inspect inspected)

-- Check the actual paired bodies. Replaying the optimizer here would repeat
-- the verifier preflight for every function in the program.
def validateIn (g : World) (phase : Edits) (eq : g.dst = batch g.src phase) :
    Report (AllEntries g) :=
  let test := fun (f d : Func) =>
    checkMode g (StructOpt.samePC f.body d.body) (checkFuel f d) false [] (Start f) (Start d)
  ⟨inspect (fun f d => (test f d).ok) (g.src.funcs.zip g.dst.funcs),by
    intro ok i f get
    have mem : (f,edit phase f) ∈ g.src.funcs.zip g.dst.funcs := by
      rw [eq]
      exact inDraft (edit phase) (List.mem_of_find?_eq_some get)
    refine ⟨edit phase f,?_,edit_paramVals ..,(test f (edit phase f)).sound
      (inspected ok f (edit phase f) mem)⟩
    rw [eq]
    exact draftLookup _ get⟩

theorem draft_refines {phase}
    (valid : verifyProg (batch p phase) = .ok ())
    (col : collectProgTypes p = some ts) (col' : collectProgTypes (batch p phase) = some us)
    (test : AllEntries ⟨p,batch p phase,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩) :
    WfProgRefines p (batch p phase) := by
  refine ⟨fun _ => valid,fun _ => interface _ _,?_,?_⟩
  · intro _ args code addr caps s hit
    obtain ⟨K,fits⟩ := test.fits
    obtain ⟨_,run,_⟩ := init (args := args) (code := code) (addr := addr) (caps := caps)
      (ξ := ⟨s,⟨[],.empty,.empty,.empty,.empty,.empty,.empty⟩⟩) rfl rfl hit ⟨zeroMmio,noExtern,0,false,K⟩ 0 fits
    exact ⟨_,_,col',run⟩
  intro _ args code addr caps s t a b mm ext limit x y l r ground
  cases col.symm.trans x
  cases col'.symm.trans y
  exact refineRuns (args := args) (code := code) (addr := addr) (caps := caps)
    ⟨col,col'⟩ test (interface _ _) rfl valid l r mm ext limit ground

-- Check the paired bodies once in the actual destination world. On a
-- rejected pair, restore the original body before retrying. Multiple
-- failures or ill-typed proposals use the isolated per-function preflight.
@[noinline] def attempt (p : Prog) (ts : ProgTypes) (col : collectProgTypes p = some ts)
    (edits : Edits) : Except (Option Func) {q : Prog // WfProgRefines p q} :=
  let q := batch p edits
  if q.funcs = p.funcs then .ok ⟨p,WfProgRefines.refl⟩ else
  match col' : collectProgTypes q with
  | none => .error none
  | some us =>
    let checked := validateIn ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩ edits rfl
    match ok : checked.failed with
    | some f => .error (some f)
    | none =>
      match valid : verifyProg q with
      | .error _ => .error none
      | .ok () => .ok ⟨q,draft_refines valid col col' (checked.sound ok)⟩

@[noinline] def validateDraftIn (phase : Prog) (p : Prog) (src : Option ProgTypes)
    (col : collectProgTypes p = src) : {q : Prog // WfProgRefines p q} :=
  let keep := Subtype.mk p (WfProgRefines.refl (p := p))
  match src with
  | none => keep
  | some ts =>
    let edits := StructOpt.funcIndex phase
    let result := match attempt p ts col edits with
      | .error (some f) => attempt p ts col (edits.put f.id f)
      | other => other
    match result with
    | .ok q => q
    | .error _ =>
      let patch := StructOpt.funcIndex (draftIn p phase (Verify.index p) (some ts))
      (attempt p ts col patch).toOption.getD keep

def validateDraft (phase : Prog) (p : Prog) : {q : Prog // WfProgRefines p q} :=
  validateDraftIn phase p (collectProgTypes p) rfl

-- An intermediate body with evidence joins is never an output candidate.
-- If cleanup fails, replay the plain proposals with local fallback.
def finished (p goal result : Prog) : Bool :=
  (result.funcs.zip (p.funcs.zip goal.funcs)).all fun (d,f,proposed) =>
    decide (d = f) || decide (d = proposed)

/-- Validate the intermediate program and the removal of its evidence joins.
Bodies without witness queries require only the first validation. -/
@[inline] def runWith {α : Type} (p : Prog)
    (finish : Option Prog → {q : Prog // WfProgRefines p q} → α) : α :=
  let proposed := MemOptConc.draft p (probes := true)
  if proposed.funcs = p.funcs then finish none ⟨p,WfProgRefines.refl⟩ else
  let mid := validateDraft proposed p
  if mid.val.funcs = p.funcs then finish none mid else
  let goal := MemOptConc.draft p
  if mid.val.funcs = goal.funcs then finish none mid else
  let result := validateDraft goal mid.val
  if finished p goal result.val then
    finish (some mid.val) ⟨result.val,mid.property.trans result.property⟩
  else finish none (validateDraft goal p)

def run (p : Prog) : {q : Prog // WfProgRefines p q} :=
  runWith p fun _ q => q

end LambekSpec.Passes.MemOptConc.Replay

namespace LambekSpec.Passes

def concMemOptProg (p : Prog) : Prog := (MemOptConc.Replay.run p).val

theorem concMemOptProg_refines {p : Prog} : WfProgRefines p (concMemOptProg p) :=
  (MemOptConc.Replay.run p).property

theorem concMemOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (concMemOptProg p) = .ok () :=
  concMemOptProg_refines.verify h

namespace CertTransport
open MemOptConc.Replay (Start traceCheck checkFuel)

def memoryPhase (p q : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  replay p q plan fun g f d => do
    let r := traceCheck g false (checkFuel f d) false [] (Start f) (Start d)
    r.trail?

def memory (p : Prog) (plan : CertLivePlan) : Option (Prog × CertLivePlan) :=
  MemOptConc.Replay.runWith p fun mid q => do
    let plan ← match mid with
      | none => memoryPhase p q.val plan
      | some m => memoryPhase p m plan >>= memoryPhase m q.val
    return (q.val,plan)

end CertTransport

def transportMemOpt (src : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  if plan.isEmpty then some [] else (CertTransport.memory src plan).map Prod.snd

end LambekSpec.Passes
