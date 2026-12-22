import LambekSpec.Soundness
import LambekSpec.SoundnessProgress
import LambekSpec.ConcDet
import LambekSpec.ProvInv

namespace LambekSpec

variable {ww : WordWidth}

/-- Physical allocation and thread-id headroom along every Det-reachable state from `s`. -/
def DetSpace (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState) : Prop :=
  ∀ y, Det.Path p types limit s y →
    ∀ c, DetChoice c → AdmissibleChoice p y c →
      ∀ t, y.threads.find? c.tid = some t → AllocFit p.wordWidth y t

/-- A finite schedule whose running steps use deterministic choices and are admissible. -/
def DetSchedule (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState)
    (cs : List SchedChoice) : Prop :=
  AdmissibleSchedule p types zeroMmio noExtern limit s cs ∧
  ∀ pre c tail, cs = pre ++ c :: tail →
    (runSteps p types zeroMmio noExtern limit s pre).status = .running → DetChoice c

variable {p : Prog} {types : ProgTypes} {limit : Nat} {s u : ConcState}
  {c : SchedChoice} {cs : List SchedChoice} {ev : ConcEvent}

theorem DetSchedule.trace (sched : DetSchedule p types limit s cs)
    (wf : ConcStateWf p types s) (closed : p.hasExtern = false) :
    DetTraceWf p types limit s cs := by
  induction cs generalizing s with
  | nil => exact .nil
  | cons c cs ih =>
    by_cases run : s.status = .running
    · have choice := sched.1 [] c cs rfl run
      obtain ⟨v,a,step,next⟩ := stepConc_sound (mmio := zeroMmio) (limit := limit) wf
        (ExternContract.closed (ext := noExtern) closed) choice
      refine .cons (sched.2 [] c cs rfl run) choice step (ih ?_ next)
      constructor
      · intro pre d tail eq
        have h := sched.1 (c::pre) d tail (by rw [eq]; rfl)
        rw [runSteps,run,step] at h
        exact h
      intro pre d tail eq
      have h := sched.2 (c::pre) d tail (by rw [eq]; rfl)
      rw [runSteps,run,step] at h
      exact h
    exact .stopped run

namespace Det

open Conc Placement
variable {env : Verify.Env} {g g' : ConcGhost} {t : ThreadState}

private theorem handles (ghost : GhostStep p types s env g c u g' ev)
    (choice : AdmissibleChoice p s c) (live : u.status = .running)
    (localStep : ev.action ≠ .fence .globalExpedited) :
    HandleStep s g c u g' ev := by
  obtain ⟨_,a,hit,_,_,ready,_⟩ := choice
  refine ⟨⟨a,hit,ready⟩,?_,?_,?_,fun m b sp j get held =>
    ghost.handles.keep m b sp j get held live⟩
  · intro i ne sp j
    obtain ⟨gs,ts⟩ := ghost.other i ne sp j
    exact ⟨ts.resolve_right (fun k => localStep k.1),gs⟩
  · intro k eq
    obtain ⟨n,lt,fresh,b,d,_,_,one,two,active,held,_⟩ := ghost.handles.spawn k eq
    exact ⟨n,lt,fresh,b,d,one,two,active,held⟩
  intro k eq
  obtain ⟨b,d,e,_,one,done,two,three,four,empty,_⟩ := ghost.handles.join k eq
  exact ⟨b,d,e,one,done,two,three,four,empty⟩

private theorem joinRight (valid : ConcGhost.Valid p types s env g)
    (ghost : GhostStep p types s env g c u g' ev) (choice : AdmissibleChoice p s c)
    {k} (eq : ev.action = .join k) :
    k < s.nextTid ∧ ∃ tg, g.threads.find? ev.tid = some tg ∧
      tg.threadWorld.lookup (.threadHandle k) = .share .one := by
  obtain ⟨_,_,_,_,hit,_,get,_,_,_,_,_,_,owned⟩ := ghost.handles.join k eq
  have child := valid.threads _ (packLogExt_refl _) k
  unfold ConcGhost.ThreadAt at child
  rw [hit,get] at child
  cases child with
  | some h =>
    obtain ⟨_,_,actor,_⟩ := choice
    have th := valid.threads _ (packLogExt_refl _) c.tid
    unfold ConcGhost.ThreadAt at th
    rw [actor] at th
    cases found : g.threads.find? c.tid <;> rw [found] at th
    · cases th
    rw [ghost.actor]
    exact ⟨h.2.1,_,found,(owned _ found).1⟩

private theorem staticStack {xs next b}
    (ok : ViewHeap.valid ww next xs) (mem : b ∈ xs)
    (st : b.isStatic = true) : b.isStack = false := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨_,_,_,good,_,rest⟩ := (ViewHeap.valid_cons).mp ok
    cases mem with
    | tail _ old => exact ih rest old
    | head =>
      rw [st] at good
      exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp good).2

private theorem staticByte (valid : ConcGhost.Valid p types s env g) {l b blk}
    (hit : s.heap.raw.getBlock l = some blk) (st : blk.isStatic = true) :
    StaticByte s.heap.raw g l b := by
  have heap := (valid.heap _ (packLogExt_refl _) valid.history).heap
  refine ⟨⟨blk,hit,st⟩,?_,?_,?_⟩
  · by_cases eq : g.globalWorld.lookup (.slot l b) = .empty
    · exact .inl eq
    obtain ⟨_,get,_,_,imm⟩ := heap.slots l b eq
    cases hit.symm.trans get
    exact .inr (imm st)
  · by_cases eq : g.globalWorld.lookup (.baseOwn l) = .empty
    · exact eq
    obtain ⟨_,get,_,dyn,_⟩ := heap.bases l eq
    cases hit.symm.trans get
    cases st.symm.trans dyn
  by_cases eq : g.globalWorld.lookup (.stackFrame l) = .empty
  · exact eq
  obtain ⟨_,get,_,stack⟩ := heap.stacks l eq
  cases hit.symm.trans get
  cases stack.symm.trans (staticStack heap.geometry (ViewHeap.located hit).2 st)

private theorem accessRight (valid : ConcGhost.Valid p types s env g)
    (ghost : GhostStep p types s env g c u g' ev) {l b k}
    (byte : actionTouchesByte ev.action l b k) :
    l < s.heap.raw.nextLoc ∧ AccessAllowed s.heap.raw g ev l b k := by
  cases eq : ev.action <;> rw [eq] at byte <;> try cases byte
  case ordLoad loc off n same rest =>
    obtain ⟨lo,hi,rfl⟩ := rest
    subst loc
    obtain ⟨_,lt,_,a,_,_,hit,_,_,auth⟩ := ghost.access.load _ _ _ eq
    refine ⟨lt,a,ghost.actor.symm ▸ hit,?_⟩
    rcases auth b lo hi with direct | ⟨cap,_,get,st⟩ | pool
    · exact .inl direct
    · exact .inr (.inl ⟨cap,staticByte valid get st⟩)
    exact .inr (.inr pool)
  case ordStore loc off n ts same rest =>
    obtain ⟨lo,hi,rfl⟩ := rest
    subst loc
    obtain ⟨_,lt,_,a,_,_,hit,_,_,auth⟩ := ghost.access.store _ _ _ _ eq
    refine ⟨lt,a,ghost.actor.symm ▸ hit,?_⟩
    rw [eq]
    exact auth b lo hi
  case free loc stack =>
    rename_i same kind
    subst loc; subst k
    obtain ⟨lt,_,a,_,_,hit,_,_,own,opp,_,whole⟩ := ghost.access.free _ _ eq
    refine ⟨lt,a,ghost.actor.symm ▸ hit,?_⟩
    rw [eq]
    exact ⟨own,opp,whole⟩

private def Supported (p : Prog) (types : ProgTypes) (x : Det.Image) : Prop :=
  ∀ η : Naming, (∀ l, l < x.st.heap.raw.nextLoc → η.locIso.fwd l = l) →
    (∀ i, i < x.st.nextTid → η.tidIso.fwd i = i) →
    ∀ k, ReadsAs p types η x.st x.labels k (x.get k)

private theorem Supported.actor {x : Det.Image} (old : Supported p types x)
    {k} (hit : x.st.threads.find? k = some t) (lt : k < x.st.nextTid) :
    Old p types x.st t := by
  intro η loc tid
  have h := (old η loc tid (.thread k)).1
  change Option.Rel ((Ren.thread p types).rel η) (x.st.threads.find? k)
    (x.st.threads.find? (η.tidIso.fwd k)) at h
  rw [tid _ lt,hit] at h
  cases h with | some ht => exact ht


/-- The decoder only needs a fixed name supply in a sort it extends. -/
private def Evaluates (p : Prog) (types : ProgTypes) (code : Decoder) (x y : Det.Image)
    (t : ThreadState) : Prop :=
  ∀ η : Naming, η.tidIso.fwd 0 = 0 →
    (∀ i, i < code.staticLimit → η.locIso.fwd i = i) →
    ((code t).dLoc = 1 → η.locIso.fwd x.st.heap.raw.nextLoc = x.st.heap.raw.nextLoc) →
    ((code t).dTid = 1 → η.tidIso.fwd x.st.nextTid = x.st.nextTid) →
    ∀ r, (Ren.thread p types).rel η r t →
    ∀ vs, Operands p types η x.st x.labels (code r).inputs vs →
      (code r).dLoc = (code t).dLoc ∧ (code r).dTid = (code t).dTid ∧
      Record p types x y η r.tid (code r) vs

private theorem fixedOutput {η : Naming} {l i : Nat} {cmd : Command}
    (loc : cmd.dLoc = 1 → η.locIso.fwd l = l) (tid : cmd.dTid = 1 → η.tidIso.fwd i = i)
    (a vs k) :
    cmd.output a (η.locIso.inv l) (η.tidIso.inv i) vs k = cmd.output a l i vs k := by
  cases cmd with
  | ordinary => rfl
  | alloc =>
    have e := η.locIso.left_inv l
    rw [loc rfl] at e
    rw [e]
    rfl
  | spawn =>
    have e := η.tidIso.left_inv i
    rw [tid rfl] at e
    rw [e]
    rfl

private theorem Supported.step {x y : Det.Image} {code : Decoder}
    (old : Supported p types x) (static : code.staticLimit ≤ x.st.heap.raw.nextLoc)
    (zero : 0 < x.st.nextTid) (actor : Old p types x.st t)
    (ex : Execution p types code x y ev t) (eval : Evaluates p types code x y t) :
    Supported p types y := by
  intro η loc tid k
  have fl := fun l h => loc l (Nat.lt_of_lt_of_le h (ex.loc ▸ Nat.le_add_right _ _ :
    x.st.heap.raw.nextLoc ≤ y.st.heap.raw.nextLoc))
  have ft := fun i h => tid i (Nat.lt_of_lt_of_le h (ex.tid ▸ Nat.le_add_right _ _ :
    x.st.nextTid ≤ y.st.nextTid))
  have ops (ks) : Operands p types η x.st x.labels ks (ks.map x.get) := by
    induction ks with
    | nil => trivial
    | cons i _ ih => exact ⟨old η fl ft i,ih⟩
  have base := ex.patchAt k
  have atId : k.atName .id = k := by cases k <;> rfl
  unfold ApplyAt at base
  have first : (code t).dLoc = 1 → η.locIso.fwd x.st.heap.raw.nextLoc = x.st.heap.raw.nextLoc :=
    fun d => loc _ (by rw [ex.loc,d]; exact Nat.lt_succ_self _)
  have second : (code t).dTid = 1 → η.tidIso.fwd x.st.nextTid = x.st.nextTid :=
    fun d => tid _ (by rw [ex.tid,d]; exact Nat.lt_succ_self _)
  have other := (eval η (ft 0 zero) (fun i h => fl i (Nat.lt_of_lt_of_le h static))
    first second t (actor η fl ft) _ (ops _)).2.2.cells k
  rw [fixedOutput first second] at other
  change ApplyAt p types η x y (patch code x t) k at other
  unfold ApplyAt at other
  cases step : patch code x t k <;> rw [step] at base other
  · rw [atId] at base
    change (Ren.cell p types).rel η (y.get k) (y.get (k.atName η))
    rw [base,other]
    exact old η fl ft k
  unfold ReadsAs at base
  rw [atId] at base
  exact (Ren.cell p types).comp ((Ren.cell p types).symm base) other

private theorem stepAddr (wf : ConcStateWf p types s) (en : Enabled p s c) :
    StepAddrFits p.wordWidth s c := by
  intro t hit
  have fit := en.2.2 _ hit
  obtain ⟨env,g,a,ft,act⟩ := SoundnessControl.select wf en.2.1 hit
  have tr := act.trace
  unfold AllocFit at fit
  cases pc : t.expr <;> try trivial
  case step instr next =>
    cases instr <;> try trivial
    case mem op =>
      cases op <;> try trivial
      case pushStack n al cell lo hi stk len ptr align top out frame mem =>
        rw [pc] at tr fit
        obtain ⟨_,edge,_⟩ := tr.step_inv
        rw [Verify.step,Verify.memory] at edge
        obtain ⟨_,_,edge⟩ := option_bind_some edge
        obtain ⟨⟨cap,_⟩,_,edge⟩ := option_bind_some edge
        cases cap <;> try cases edge
        obtain ⟨_,alloc,_⟩ := option_bind_some edge
        obtain ⟨_,guarded,_⟩ := option_bind_some alloc
        have pow : Verify.pow2 al = true := SoundnessControl.passed guarded
        have pos : 0 < al := Nat.pos_of_ne_zero (fun e => by subst al; cases pow)
        have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
        rw [en.1.1]
        exact ⟨Nat.lt_of_lt_of_le heap.positive (SoundnessMemPack.roundUp _ pos),
          Nat.mul_mod_left _ _,fit⟩

private def Named : Expr → Prop
  | .call (.indirect _) .. | .tailCall (.indirect _) ..
  | .call (.closure _) .. | .tailCall (.closure _) .. => False
  | _ => True

/-- A finite stack certificate has a bound for the actual target of every call.
The current certificate algorithm only supplies such bounds for named callees. -/
private theorem named (stack : StackBoundWf p limit s) (en : Enabled p s c)
    (hit : s.threads.find? c.tid = some t) : Named t.expr := by
  obtain ⟨_,_,_,_,all⟩ := stack (by rw [en.2.1.1]; intro bad; cases bad)
  obtain ⟨_,get,_,live,_⟩ := en.2.1.2
  cases hit.symm.trans get
  obtain ⟨ready,_⟩ := all _ _ hit live
  obtain ⟨⟨_,peak,_⟩,_⟩ := ready
  change Prog.peak p _ (t.hwStack.map Prod.snd) t.expr = some _ at peak
  cases pc : t.expr <;> try trivial
  case call target vs cs ds es sub q next =>
    cases target <;> try trivial
    all_goals rw [pc] at peak; cases peak
  case tailCall target vs cs sub w =>
    cases target <;> try trivial
    all_goals rw [pc] at peak; cases peak

private theorem noClosure (stack : StackBoundWf p limit s) (en : Enabled p s c)
    (hit : s.threads.find? c.tid = some t) : closurePtr t = none := by
  have ok := named stack en hit
  unfold closurePtr
  split <;> first | rfl | rename_i pc; rw [pc] at ok; cases ok

private theorem rights (stack : StackBoundWf p limit s) (en : Enabled p s c)
    (hit : s.threads.find? c.tid = some t) (valid : ConcGhost.Valid p types s env g)
    (ghost : GhostStep p types s env g c u g' ev) : Rights p.wordWidth s g ev t := by
  refine ⟨?_,fun _ _ _ => accessRight valid ghost,
    fun _ _ _ eq => (ghost.access.load _ _ _ eq).1,
    fun _ _ _ _ eq => (ghost.access.store _ _ _ _ eq).1,
    fun _ => joinRight valid ghost en.2.1⟩
  intro l o read
  rw [noClosure stack en hit] at read
  cases read


private def UniqueBlocks (bs : List AllocBlock) : Prop :=
  ∀ a ∈ bs, ∀ b ∈ bs, ∀ w,
    a.baseAddr ≤ w → w < a.baseAddr + a.size →
    b.baseAddr ≤ w → w < b.baseAddr + b.size → a.loc = b.loc

private theorem initialUnique {raw : RawHeap} {code start}
    (init : RawHeap.initStaticHeap p code start = some raw) : UniqueBlocks raw.blocks := by
  have ok := (StateWf.initStatics init).heap.geometry
  have all : ∀ b ∈ raw.blocks, b.isStatic = true := by
    unfold RawHeap.initStaticHeap at init
    split at init <;> try contradiction
    rename_i r run
    split at init <;> try contradiction
    cases init
    obtain ⟨_,res,ins⟩ := option_bind_some run
    have st := ViewHeap.reserveStatic _ (by intros; rfl) (by intros; rfl) res
      (fun _ m => nomatch m)
    exact ViewHeap.installStatic _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) ins st
  change ViewHeap.valid p.wordWidth raw.nextLoc raw.blocks at ok
  generalize raw.blocks = bs at all ok ⊢
  have alive {xs n} (wf : ViewHeap.valid p.wordWidth n xs) (st : ∀ b ∈ xs, b.isStatic = true) :
      ∀ b ∈ xs, b.alive = true := by
    induction xs with
    | nil => intro b m; cases m
    | cons x xs ih =>
      obtain ⟨_,_,_,good,_,rest⟩ := (ViewHeap.valid_cons).mp wf
      intro b mem
      cases mem with
      | head =>
        rw [st x (.head _)] at good
        exact (Bool.and_eq_true_iff.mp good).1
      | tail _ m => exact ih rest (fun b h => st b (.tail _ h)) _ m
  have live := alive ok all
  clear all
  induction bs with
  | nil => intro b m; cases m
  | cons x xs ih =>
    obtain ⟨_,_,_,_,sep,rest⟩ := (ViewHeap.valid_cons).mp ok
    have out (b) (m : b ∈ xs) (w : Nat) (lo : x.baseAddr ≤ w)
        (hi : w < x.baseAddr + x.size) (lo' : b.baseAddr ≤ w)
        (hi' : w < b.baseAddr + b.size) : False := by
      have disj := (Bool.and_eq_true_iff.mp (sep _ m)).2
      rw [live x (.head _),live b (.tail _ m),
        decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_le_of_lt lo hi')),
        decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_le_of_lt lo' hi))] at disj
      cases disj
    intro a ma b mb w lo hi lo' hi'
    rcases List.mem_cons.mp ma with rfl | m <;> rcases List.mem_cons.mp mb with rfl | n
    · rfl
    · exact (out _ n w lo hi lo' hi').elim
    · exact (out _ m w lo' hi' lo hi).elim
    exact ih rest (fun b h => live b (.tail _ h)) _ m _ n w lo hi lo' hi'

private theorem oldLocation {h : RawHeap} {l b} (wf : h.wellFormed p.wordWidth = true)
    (get : h.getBlock l = some b) : l < h.nextLoc := by
  obtain ⟨eq,mem⟩ := ViewHeap.located get
  exact eq ▸ (ViewHeap.valid_mem wf mem).1

private theorem fixedBlock {h : RawHeap} {η : Naming} (wf : h.wellFormed p.wordWidth = true)
    (old : ∀ i, i < h.nextLoc → η.locIso.fwd i = i) (l) :
    h.getBlock (η.locIso.fwd l) = h.getBlock l := by
  by_cases lt : l < h.nextLoc
  · rw [old l lt]
  cases hit : h.getBlock l with
  | some b => exact (lt (oldLocation wf hit)).elim
  | none =>
    cases get : h.getBlock (η.locIso.fwd l) with
    | none => rfl
    | some b =>
      have bound := oldLocation wf get
      have eq := congrArg η.locIso.inv (old _ bound)
      rw [η.locIso.left_inv,η.locIso.left_inv] at eq
      exact (lt (eq ▸ bound)).elim

private theorem initByte {h : RawHeap} {m : ByteMap} {η : Naming}
    (wf : h.wellFormed p.wordWidth = true) (tags : RealizesHeap p.wordWidth h m)
    (old : ∀ i, i < h.nextLoc → η.locIso.fwd i = i) (l i) :
    Ren.byte.opt.rel η (m.find? (l,i)) (m.find? (η.locIso.fwd l,i)) := by
  have same := fixedBlock (η := η) wf old l
  have left := tags l i
  have right := tags (η.locIso.fwd l) i
  unfold cell at left right
  rw [same] at right
  cases get : h.getBlock l <;> rw [get] at left right
  · generalize m.find? (l,i) = a at left ⊢
    generalize m.find? (η.locIso.fwd l,i) = b at right ⊢
    cases left; cases right; exact .none
  rw [old _ (oldLocation wf get)]
  generalize m.find? (l,i) = a at left ⊢
  rename_i blk
  dsimp only [Option.bind_some] at left
  generalize blk.bytes[i]?.join = byte at left
  cases left with
  | none => exact .none
  | some label =>
    apply Option.Rel.some
    cases label with
    | raw | null => rfl
    | ptr hit _ _ _ =>
      change ByteVal.ptrByte (.ptr (η.locIso.fwd _) _) _ = _
      rw [old _ (oldLocation wf hit)]


private def entryThread (f : Func) : ThreadState := { tid := 0, funcId := f.id, expr := f.body }

private theorem entryRel {η : Naming} (f : Func) (main : η.tidIso.fwd 0 = 0) :
    (Ren.thread p types).rel η (entryThread f) (entryThread f) := by
  refine ⟨?_,rfl,main,?_,trivial,trivial,?_,?_,?_,?_,trivial⟩
  · intro fn
    dsimp only [Ren.pull,entryThread]
    split <;> exact .none
  · intro fn r
    dsimp only [Ren.pull,entryThread]
    rw [SortedMap.find?_empty,ite_self]
    exact .none
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  intro _ _ _; rfl

private theorem entrySupport {f : Func} {h : RawHeap} {m : ByteMap} {n}
    (ok : h.wellFormed p.wordWidth = true) (tags : RealizesHeap p.wordWidth h m) :
    Supported p types ⟨{heap := {raw := h}, threads := SortedMap.empty.insert 0 (entryThread f), nextAddr := n},m,[]⟩ := by
  intro η loc tid k
  have main := tid 0 Nat.zero_lt_one
  cases k with
  | byte l i => exact ⟨.none,rfl,initByte ok tags loc l i,trivial⟩
  | block l =>
    refine ⟨.none,?_,.none,trivial⟩
    exact congrArg (Option.map fun b => (b.size,b.align,b.isStatic,b.isStack,b.alive))
      (fixedBlock (η := η) ok loc l).symm
  | thread j =>
    refine ⟨?_,rfl,.none,trivial⟩
    change Option.Rel ((Ren.thread p types).rel η)
      ((SortedMap.empty.insert 0 (entryThread f)).find? j)
      ((SortedMap.empty.insert 0 (entryThread f)).find? (η.tidIso.fwd j))
    by_cases zero : j = 0
    · subst j
      rw [main,SortedMap.find?_insert_same]
      exact .some (entryRel f main)
    have ne : η.tidIso.fwd j ≠ 0 := by
      intro eq
      have h := congrArg η.tidIso.inv (eq.trans main.symm)
      rw [η.tidIso.left_inv,η.tidIso.left_inv] at h
      exact zero h
    rw [SortedMap.find?_insert_ne _ _ zero,SortedMap.find?_insert_ne _ _ ne]
    exact .none

private def resultFlags (p : Prog) (t : ThreadState) :=
  ((p.lookupFunc? t.funcId).map (fun f => f.retVals.map ValTy.isThreadId)).getD []

private def Finished (p : Prog) (s : ConcState) (g : ConcGhost) : Prop :=
  ∀ k b d, s.threads.find? k = some b → g.threads.find? k = some d →
    b.completed ≠ none → b.joined = false →
    resultFlags p b = d.rootRet.vals.map ValTy.isThreadId

private structure DetWalkInv (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState)
    (env : Verify.Env) (y : Det.Image) : Prop where
  path : Path p types limit s y.st
  staticLimit : s.heap.raw.nextLoc ≤ y.st.heap.raw.nextLoc
  codeAddrs : y.st.heap.raw.codeAddrs = s.heap.raw.codeAddrs
  statics : y.st.heap.raw.staticLocs = s.heap.raw.staticLocs
  control : Control.Table y.st.threads
  stack : StackBoundWf p limit y.st
  model : Model p types limit y.st
  tags : RealizesHeap p.wordWidth y.st.heap.raw y.labels.1 ∧ RealizesMsgs p.wordWidth y.st.heap.raw y.labels.2 y.st.heap.msgs
  support : Supported p types y
  slices : y.st.heap.sliceInit = .empty
  fence : y.st.heap.scFenceView = .empty
  sc : y.st.heap.scLoc = .empty
  baseline : y.st.caps = fun _ => false
  running : y.st.status = .running →
    ∃ g, ConcGhost.Valid p types y.st env g ∧ Prov.ProvInv p types env y.st g y.labels.1 y.labels.2 ∧
      HandleTree y.st g ∧ NoExit g ∧ Finished p y.st g

private theorem makeModel (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (tree : HandleTree s g) (status : s.status ≠ .stuck) (ctrl : Control.Table s.threads)
    (ph : s.heap.phases = {}) (io : s.heap.ioLog = []) (mmio : s.heap.mmioLog = [])
    (origins : s.heap.fieldOrigins = .empty) (unique : UniqueBlocks s.heap.raw.blocks) :
    Model p types limit s := by
  refine ⟨⟨env,g,idx,valid,tree⟩,status,fun i t hit => (ctrl i t hit).1,ph,io,mmio,
    origins,unique,?_⟩
  intro c en
  obtain ⟨v,a,_,step,ghost⟩ := stepConc_ghost (mmio := zeroMmio) (ext := noExtern)
    (limit := limit) closed.1.1 col idx valid closed.1.2.2.2.2.2.2.1 en.2.1
  exact ⟨v,a,step,ghost.notStuck⟩

private theorem initialInv {f : Func} {code start} (closed : DetClosed p limit)
    (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (init : initConcState p [] code start = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) :
    ∃ env m, Verify.index p = some env ∧ DetWalkInv p types limit s env ⟨s,m,[]⟩ := by
  obtain ⟨f',get,vals,caps⟩ := closed.2.2
  cases Option.some.inj (main.symm.trans get)
  have ctrl := Control.Table.init closed.1 init
  have stack := StackBoundWf.init closed.2.1 init
  cases idx : Verify.index p with
  | none =>
    have ok := closed.1.1
    unfold verifyProg at ok
    rw [idx] at ok
    cases ok
  | some env =>
    have entry : ∃ g m, NoExit g ∧ ConcGhost.Valid p types s env g ∧
        Prov.ProvInv p types env s g m [] := by
      rcases caps with nil | sync
      · exact Prov.ProvInv.init closed.1.1 col idx main quant vals nil init addr
      exact Prov.ProvInv.init_sync closed.1.1 col idx main quant vals sync init addr
    obtain ⟨g,m,no,valid,inv⟩ := entry
    have tree := HandleTree.init g init
    obtain ⟨_,_,init⟩ := option_bind_some init
    obtain ⟨_,entry,init⟩ := option_bind_some init
    cases main.symm.trans entry
    obtain ⟨h,heap,init⟩ := option_bind_some init
    obtain ⟨t,run,init⟩ := option_bind_some init
    have beginThread : startThread 0 f [] = some (entryThread f) := by
      unfold startThread
      rw [vals]
      rfl
    cases beginThread.symm.trans run
    cases init
    unfold ViewHeap.initStatic at heap
    cases raw : RawHeap.initStaticHeap p code start <;> rw [raw] at heap <;> cases heap
    exact ⟨env,m,rfl,.here,Nat.le_refl _,rfl,rfl,ctrl,stack,
      makeModel closed col idx valid tree (by intro h; cases h) ctrl rfl rfl rfl rfl
        (initialUnique raw),
      ⟨inv.realHeap,inv.realMsgs⟩,entrySupport (StateWf.initStatics raw).heap.geometry inv.realHeap,
      rfl,rfl,rfl,rfl,fun _ => ⟨g,valid,inv,tree,no,by
        intro k b d hit _ done
        by_cases eq : k = 0
        · subst k
          rw [SortedMap.find?_insert_same] at hit
          cases hit
          exact (done rfl).elim
        rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_empty] at hit
        cases hit⟩⟩


namespace Fork

private def afterJoin : ThreadState :=
  {(Det.waiting).advance (Det.finished).curView with expr := .ret [] [0] {}}

private def joined : ConcState := {Det.both with
  threads := (((Det.both).threads.insert 1 {Det.finished with joined := true}).insert 0 afterJoin)}

private def done : ConcState := {joined with
  status := .halted [], threads := joined.threads.insert 0 {afterJoin with completed := some []}}

private theorem joinStep {ft} (typed : types.get 0 = some ft) :
    Run forkJoin types 1 (Det.both) {} = .ok joined ⟨0,.join 1⟩ := by
  have tr : transition forkJoin ft zeroMmio noExtern 1 (Det.both) (Det.waiting) {} =
      some ({Det.both with
        threads := (Det.both).threads.insert 1 {Det.finished with joined := true}},afterJoin,.join 1) := by
    unfold transition
    rw [show (Det.waiting).expr = .threadJoin 0 2 [] [] {} (.ret [] [0] {}) from rfl]
    rfl
  have hit : (Det.both).threads.find? 0 = some (Det.waiting) := by
    exact (SortedMap.find?_insert_ne _ _ Nat.zero_ne_one).trans (SortedMap.find?_insert_same ..)
  unfold Run stepConc
  rw [show (Det.both).status = .running from rfl,show SchedChoice.tid {} = 0 from rfl,hit]
  dsimp only
  rw [show (Det.waiting).funcId = 0 from rfl,typed]
  dsimp only
  rw [tr]
  exact congrArg (fun z => StepResult.ok z ⟨0,.join 1⟩) (Eq.refl joined)

private theorem haltStep {ft} (typed : types.get 0 = some ft) :
    Run forkJoin types 1 joined {} = .ok done ⟨0,.ret⟩ := by
  have tr : transition forkJoin ft zeroMmio noExtern 1 joined afterJoin {} =
      some ({joined with status := .halted []},{afterJoin with completed := some []},.ret) := by
    unfold transition
    rw [show afterJoin.expr = .ret [] [0] {} from rfl]
    rfl
  have hit : joined.threads.find? 0 = some afterJoin := SortedMap.find?_insert_same ..
  unfold Run stepConc
  rw [show joined.status = .running from rfl,show SchedChoice.tid {} = 0 from rfl,hit]
  dsimp only
  rw [show afterJoin.funcId = 0 from rfl,typed]
  dsimp only
  rw [tr]
  exact congrArg (fun z => StepResult.ok z ⟨0,.ret⟩) (Eq.refl done)

private inductive Phase : ConcState → Prop
  | start : Phase (Det.initial)
  | fork : Phase (Det.forked)
  | parent : Phase (Det.parentFirst)
  | child : Phase (Det.childFirst)
  | both : Phase (Det.both)
  | join : Phase joined
  | halt : Phase done

private theorem possibilities {x : ConcState} (phase : Phase x)
    (choice : AdmissibleChoice forkJoin x c) :
    match x.threads.find? c.tid with
    | none => False
    | some t => AllocFit forkJoin.wordWidth x t := by
  obtain ⟨_,t,h,_,_,_,_⟩ := choice
  rw [h]
  have small : 1 < forkJoin.wordWidth.maxAddr := by decide
  cases phase <;> cases tid : c.tid with
  | zero =>
    all_goals rw [tid] at h; cases h; first | trivial | exact small
  | succ k =>
    cases k with
    | zero => rw [tid] at h; cases h <;> trivial
    | succ k => rw [tid] at h; cases h


private theorem phaseStep {ft wt} (main : types.get 0 = some ft)
    (work : types.get 1 = some wt) (ph : Phase s) (ctrl : Control.Table s.threads)
    (en : Enabled forkJoin s c) (step : Run forkJoin types 1 s c = .ok u ev) :
    Phase u := by
  have act := en.2.1
  obtain ⟨run,t,get,_,live,_,join⟩ := act
  have det : DetChoice {tid := c.tid} := ⟨rfl,rfl,rfl⟩
  rw [same_actor ctrl en.1 det rfl] at step
  cases tid : c.tid with
  | zero =>
    rw [tid] at step get
    cases ph with
    | start => cases ((Det.forks) main).symm.trans step; exact .fork
    | fork =>
      have hit : (Det.forked).threads.find? 0 = some (Det.nextParent) :=
        SortedMap.find?_insert_same ..
      cases ((Det.parent_step) main rfl hit).symm.trans step
      exact .parent
    | parent =>
      cases get
      obtain ⟨k,child,vs,id,_,hit,complete,_⟩ := join
      cases id
      cases hit
      cases complete
    | child =>
      have hit : (Det.childFirst).threads.find? 0 = some (Det.nextParent) :=
        (SortedMap.find?_insert_ne _ _ Nat.zero_ne_one).trans (SortedMap.find?_insert_same ..)
      cases ((Det.parent_step) main rfl hit).symm.trans step
      exact .both
    | both => cases (joinStep main).symm.trans step; exact .join
    | join => cases (haltStep main).symm.trans step; exact .halt
    | halt => cases run
  | succ k =>
    rw [tid] at step get
    cases k with
    | zero =>
      have ch : (Det.forked).threads.find? 1 = some (Det.child) :=
        (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans (SortedMap.find?_insert_same ..)
      cases ph with
      | fork => cases ((Det.child_step) work rfl ch).symm.trans step; exact .child
      | parent =>
        have hit : (Det.parentFirst).threads.find? 1 = some (Det.child) :=
          (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans ch
        cases ((Det.child_step) work rfl hit).symm.trans step
        exact .both
      | _ => cases get <;> cases live
    | succ k => cases ph <;> cases get

private theorem space {ft wt} (main : types.get 0 = some ft) (work : types.get 1 = some wt) :
    DetSpace forkJoin types 1 (Det.initial) := by
  intro y path c _ choice t hit
  have h : Phase y ∧ Control.Table y.threads := by
    clear hit choice
    induction path with
    | here => exact ⟨.start,Control.Table.init detClosed_spawning_witness.1.1 (Det.init_fork)⟩
    | next _ en step ih => exact ⟨phaseStep main work ih.1 ih.2 en step,
        ih.2.step detClosed_spawning_witness.1.1 step⟩
  have fit := possibilities h.1 choice
  rw [hit] at fit
  exact fit

private theorem addresses : CodeAddrsOk forkJoin (Det.initial).heap.raw.codeAddrs := by
  have small : 16 < forkJoin.wordWidth.maxAddr := by
    have big : 1 < 2 ^ 60 := Nat.one_lt_pow (Nat.succ_ne_zero 59) (Nat.lt_succ_self 1)
    change 2 ^ 4 < 2 ^ (4+60)
    rw [Nat.pow_add]
    have lt := Nat.mul_lt_mul_of_pos_left big (show 0 < 2 ^ 4 by decide)
    rw [Nat.mul_one] at lt
    exact lt
  refine ⟨by decide,by decide,?_,?_⟩
  · intro x mem
    change x ∈ [(0,8),(1,16)] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨Nat.zero_lt_succ _,Nat.lt_trans (show 8 < 16 by decide) small⟩
    cases List.mem_singleton.mp m
    exact ⟨Nat.zero_lt_succ _,small⟩
  intro f mem
  change f ∈ [Det.parent,worker] at mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact ⟨8,rfl⟩
  cases List.mem_singleton.mp m
  exact ⟨16,rfl⟩



def parentFirstSchedule : List SchedChoice := [{},{},{tid := 1},{},{}]
def childFirstSchedule : List SchedChoice := [{},{tid := 1},{},{},{}]

private def Completes (types : ProgTypes) (s : ConcState) (cs : List SchedChoice) :=
  DetSchedule forkJoin types 1 s cs ∧
  (runSteps forkJoin types zeroMmio noExtern 1 s cs).outcome = some (.halted [] [] [])

private theorem prepend {k} (choice : AdmissibleChoice forkJoin s {tid := k})
    (step : Run forkJoin types 1 s {tid := k} = .ok u ev)
    (tail : Completes types u cs) : Completes types s ({tid := k}::cs) := by
  unfold Run at step
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro pre d rest eq
    cases pre with
    | nil => cases eq; exact fun _ => choice
    | cons x pre =>
      cases eq
      dsimp only
      rw [runSteps,choice.1,step]
      exact tail.1.1 pre d rest rfl
  · intro pre d rest eq
    cases pre with
    | nil => cases eq; exact fun _ => ⟨rfl,rfl,rfl⟩
    | cons x pre =>
      cases eq
      rw [runSteps,choice.1,step]
      exact tail.1.2 pre d rest rfl
  rw [runSteps,choice.1,step]
  exact tail.2

private theorem schedules {ft wt} (main : types.get 0 = some ft) (work : types.get 1 = some wt) :
    Completes types (Det.initial) parentFirstSchedule ∧
    Completes types (Det.initial) childFirstSchedule := by
  have terminal : Completes types done [] := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro pre d tail eq; cases pre <;> cases eq
    · intro pre d tail eq; cases pre <;> cases eq
    rw [runSteps]; rfl
  have last := prepend (k := 0) ⟨rfl,afterJoin,SortedMap.find?_insert_same ..,rfl,rfl,rfl,trivial⟩
    (haltStep main) terminal
  have common := prepend (k := 0) ⟨rfl,Det.waiting,
    (SortedMap.find?_insert_ne _ _ Nat.zero_ne_one).trans (SortedMap.find?_insert_same ..),
    rfl,rfl,rfl,1,Det.finished,[],rfl,Nat.succ_ne_zero 0,SortedMap.find?_insert_same ..,rfl,rfl⟩
    (joinStep main) last
  have par : (Det.forked).threads.find? 0 = some (Det.nextParent) := SortedMap.find?_insert_same ..
  have ch : (Det.forked).threads.find? 1 = some (Det.child) :=
    (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans (SortedMap.find?_insert_same ..)
  have par' : (Det.childFirst).threads.find? 0 = some (Det.nextParent) :=
    (SortedMap.find?_insert_ne _ _ Nat.zero_ne_one).trans par
  have ch' : (Det.parentFirst).threads.find? 1 = some (Det.child) :=
    (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans ch
  have init : AdmissibleChoice forkJoin (Det.initial) {} :=
    ⟨rfl,Det.start,SortedMap.find?_insert_same ..,rfl,rfl,rfl,trivial⟩
  constructor
  · exact prepend init ((Det.forks) main)
      (prepend ⟨rfl,_,par,rfl,rfl,rfl,trivial⟩ ((Det.parent_step) main rfl par)
        (prepend ⟨rfl,_,ch',rfl,rfl,rfl,trivial⟩ ((Det.child_step) work rfl ch') common))
  exact prepend init ((Det.forks) main)
    (prepend ⟨rfl,_,ch,rfl,rfl,rfl,trivial⟩ ((Det.child_step) work rfl ch)
      (prepend ⟨rfl,_,par',rfl,rfl,rfl,trivial⟩ ((Det.parent_step) main rfl par') common))

theorem witness :
    ∃ types s, collectProgTypes forkJoin = some types ∧
      initConcState forkJoin [] [(0,8),(1,16)] 4096 = some s ∧
      CodeAddrsOk forkJoin s.heap.raw.codeAddrs ∧ DetSpace forkJoin types 1 s ∧
      DetSchedule forkJoin types 1 s parentFirstSchedule ∧
      DetSchedule forkJoin types 1 s childFirstSchedule ∧
      (runSteps forkJoin types zeroMmio noExtern 1 s parentFirstSchedule).outcome =
        some (.halted [] [] []) ∧
      (runSteps forkJoin types zeroMmio noExtern 1 s childFirstSchedule).outcome =
        some (.halted [] [] []) := by
  have ok := detClosed_spawning_witness.1.1.1
  obtain ⟨types,col⟩ := verifyProg_collectProgTypes ok
  cases idx : Verify.index forkJoin with
  | none => unfold verifyProg at ok; rw [idx] at ok; cases ok
  | some env =>
    obtain ⟨_,_,main,_⟩ := verifyProg_entry_agrees ok col idx (f := Det.parent) (.head _)
    obtain ⟨_,_,work,_⟩ := verifyProg_entry_agrees ok col idx (f := worker) (.tail _ (.head _))
    obtain ⟨left,right⟩ := schedules main work
    exact ⟨types,_,col,Det.init_fork,addresses,space main work,left.1,right.1,left.2,right.2⟩

end Fork


section Return
open SoundnessControl

private theorem mainIndependent {f : Func} (idx : Verify.index p = some env)
    (ok : verifyProg p = .ok ()) (main : p.lookupFunc? p.main = some f) (quant : f.quant = {}) :
    ∀ v ∈ f.retVals, v.isDep = false := by
  have sig := (signatures idx ok).1 p.main f ((Verify.index_functions idx _).trans main)
  obtain ⟨Δ,ext,_,_,vals,_⟩ := Transfer.sigInfo sig
  dsimp only [Verify.signature] at ext vals
  rw [quant] at ext
  have empty : Δ = {} := Option.some.inj (ext.symm.trans (show
    Verify.extend ({} : FuncQuant).universals ({} : FuncQuant).existsQuant = some {} from rfl))
  subst Δ
  intro v mem
  have cl := (Bool.and_eq_true_iff.mp (vals _ mem)).1
  cases v <;> try rfl
  case ptr =>
    have bad := (Bool.and_eq_true_iff.mp cl).2
    cases bad
  case packSlot =>
    cases cl

/-- The outer return retires the implicit stack token. Its postcondition is
the main signature, even if a tail call changed the function at the PC. -/
private theorem mainValid {a : ThreadGhost} {ft : FuncTypes} {f : Func} {rs ks w vs}
    (act : SoundnessControl.Active p types s c t env g a ft)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (id : t.tid = 0)
    (read : rs.mapM t.regs.find? = some vs) :
    ∃ d, ConcGhost.Valid p types
      (install {s with status := .halted vs} c.tid {t with completed := some vs}) env d := by
  obtain ⟨empty,_,b,rd,op,sat⟩ := Transfer.satisfiesAt act expr
  cases read.symm.trans rd
  have fr := act.frames
  rw [root] at fr
  have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at fr <;> first | rfl | cases fr
  have st := act.ret
  rw [nil] at st
  obtain ⟨vals,_,_,strip⟩ := st.2.1 id _ main
  obtain ⟨out,remove,res⟩ := st.1.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [strip,ite_eq_right (by intro h; cases h.1)] at remove
  subst out
  have nodep : ∀ v ∈ a.rootRet.vals, v.isDep = false := by
    rw [vals]
    exact mainIndependent act.idx act.wf.verified main quant
  obtain ⟨j,ex,values,caps,linked,_⟩ := res.toSatisfies nodep
  let bg := {a with retWorld := b,threadWorld := b}
  let u := {t with completed := some vs}
  have body : ThreadBodyWf p types env s g.log g.pools g.atoms u bg := by
    unfold ThreadBodyWf
    change _ ∧ _ ∧ _ ∧ (if t.joined then _ else _)
    rw [act.unjoined]
    exact ⟨root,empty,nil,rfl,j,ex,values,caps,linked,fun _ _ => trivial⟩
  have prod := act.prod
  rw [nil] at prod
  have same : a.frameWorld = a.threadWorld :=
    Option.some.inj ((PCM.op_unit_right _).symm.trans prod)
  have edit := Frame.pop act op
  rw [same] at edit
  have view := act.thread.views
  obtain ⟨_,_,_,valid⟩ := SoundnessControl.Frame.commitValid
    act (show bg.rootRet = a.rootRet from rfl) (show u.joined = false from act.unjoined) rfl (Nat.le_refl _) rfl edit
    ⟨view.release,view.current,view.acquire⟩ act.thread.used body (fun h => nomatch h)
  refine ⟨_,valid.history,valid.separated,valid.atomicWitness,?_,?_⟩
  · intro l ext good
    obtain ⟨⟨a,b⟩,d,e,f,h,i,j,m,n,o,q,r,v,w,feat⟩ := valid.heap l ext good
    exact ⟨⟨a,b⟩,d,e,f,h,i,j,m,n,o,q,r,v,w,feat⟩
  intro l ext k
  have old := valid.threads l ext k
  unfold ConcGhost.ThreadAt at old ⊢
  change Option.Rel _ ((install s c.tid u).threads.find? k) _
  have lift {α β} {R S : α → β → Prop} {x y} (h : Option.Rel R x y) (f : ∀ a b, R a b → S a b) :
      Option.Rel S x y := by
    cases h with
    | none => exact .none
    | some h => exact .some (f _ _ h)
  apply lift old
  rintro r a ⟨tid,lt,⟨view,used,body⟩,handles⟩
  exact ⟨tid,lt,⟨view,used,body⟩,handles⟩
end Return

private theorem UniqueBlocks.replace {xs : List AllocBlock} (ok : UniqueBlocks xs) {b a}
    (mem : b ∈ xs) (id : a.loc = b.loc) (addr : a.baseAddr = b.baseAddr)
    (size : a.size = b.size) : UniqueBlocks (RawHeap.replace a xs) := by
  have old : ∀ x ∈ RawHeap.replace a xs, x = a ∨ x ∈ xs := by
    clear mem ok
    induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro x h
      rw [RawHeap.replace.eq_2] at h
      split at h
      · exact (List.mem_cons.mp h).imp_right (List.Mem.tail _)
      rcases List.mem_cons.mp h with rfl | m
      · exact .inr (.head _)
      exact (ih _ m).imp_right (List.Mem.tail _)
  have project (x) (h : x ∈ RawHeap.replace a xs) :
      ∃ y ∈ xs, x.loc = y.loc ∧ x.baseAddr = y.baseAddr ∧ x.size = y.size := by
    rcases old x h with rfl | m
    · exact ⟨b,mem,id,addr,size⟩
    exact ⟨x,m,rfl,rfl,rfl⟩
  intro x mx y my w
  obtain ⟨u,mu,i,j,k⟩ := project x mx
  obtain ⟨v,mv,r,q,z⟩ := project y my
  rw [i,j,k,r,q,z]
  exact ok _ mu _ mv w

private theorem UniqueBlocks.reserve (model : Model p types limit s)
    {l addr n al stack raw} (bump : s.nextAddr ≤ addr)
    (alloc : s.heap.raw.allocBlock ww addr n al stack = some (l,raw)) :
    UniqueBlocks raw.blocks := by
  obtain ⟨_,g,_,valid,_⟩ := model.valid
  have water := (valid.heap _ (packLogExt_refl _) valid.history).water
  have past (a : AllocBlock) (mem : a ∈ s.heap.raw.blocks) :=
    Nat.le_trans ((Det.water_bound s.heap.raw.blocks 0).2 a mem) (Nat.le_trans water bump)
  unfold RawHeap.allocBlock at alloc
  split at alloc <;> try contradiction
  cases alloc
  intro a ma b mb w lo hi lo' hi'
  rcases List.mem_cons.mp ma with rfl | m <;> rcases List.mem_cons.mp mb with rfl | h
  · rfl
  · exact (Nat.not_lt_of_ge (Nat.le_trans (past _ h) lo) hi').elim
  · exact (Nat.not_lt_of_ge (Nat.le_trans (past _ m) lo') hi).elim
  exact model.unique _ m _ h w lo hi lo' hi'

private theorem eraseEmpty (l o n : Nat) :
    FieldOriginMap.eraseRange .empty l o n = .empty := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FieldOriginMap.eraseRange .empty l o n).erase (l,o+n) = _
    rw [ih]
    rfl

private structure Layout (s u : ConcState) : Prop where
  fixed : Det.fixed s = Det.fixed u
  unique : UniqueBlocks u.heap.raw.blocks
  phases : u.heap.phases = s.heap.phases
  io : u.heap.ioLog = s.heap.ioLog
  mmio : u.heap.mmioLog = s.heap.mmioLog
  origins : u.heap.fieldOrigins = .empty

private theorem layoutStep {z w : ConcState} {a : ConcAction}
    (model : Model p types limit s) (ed : Edit s s t a z w)
    (bump : ∀ l addr n stack, a = .alloc l addr n stack → s.nextAddr ≤ addr) :
    Layout s z := by
  have fixed := (ed.effects model model).shared.1
  cases ed with
  | alloc eq run _ =>
    obtain ⟨⟨_,_⟩,alloc,same⟩ := ViewHeap.mapped run
    cases same
    exact ⟨fixed,UniqueBlocks.reserve model (bump _ _ _ _ rfl) alloc,rfl,rfl,rfl,model.origins⟩
  | free stack run _ =>
    obtain ⟨_,free,rfl⟩ := ViewHeap.mapped run
    refine ⟨fixed,?_,rfl,rfl,rfl,model.origins⟩
    unfold RawHeap.freeBlock at free
    split at free <;> try contradiction
    rename_i blk get
    split at free <;> try contradiction
    cases free
    exact UniqueBlocks.replace model.unique (ViewHeap.located get).2 rfl rfl rfl
  | store run _ =>
    unfold ViewHeap.writeOrdinary? at run
    split at run <;> try contradiction
    obtain ⟨_,write,eq⟩ := ViewHeap.mapped run
    cases eq
    refine ⟨fixed,?_,rfl,rfl,rfl,?_⟩
    · unfold RawHeap.writeBytes at write
      split at write <;> try contradiction
      rename_i blk get
      split at write <;> try contradiction
      cases write
      exact UniqueBlocks.replace model.unique (ViewHeap.located get).2 rfl rfl rfl
    change FieldOriginMap.eraseRange s.heap.fieldOrigins _ _ _ = _
    rw [model.origins,eraseEmpty]
  | _ => exact ⟨fixed,model.unique,rfl,rfl,rfl,model.origins⟩

private theorem writerData {ft : FuncTypes} {h : ViewHeap} {enc bs}
    (safe : Safe t.expr) (get : types.get t.funcId = some ft)
    (spec : Prov.StepEncoding p types t enc)
    (data : Prov.UnaryEdit.Written p ft t h t.expr bs) :
    Local.payload p types t = some (enc.labels p.wordWidth bs) := by
  obtain ⟨_,_,atom,_⟩ := safe
  unfold Local.payload
  rw [get]
  unfold Prov.StepEncoding at spec
  split at spec <;> try contradiction
  all_goals
    rename_i pc
    rw [pc] at data atom ⊢
    try cases atom
  case h_1 | h_2 =>
    obtain ⟨_,ty,vs,get',⟨_,_,_,ptr⟩,regs,rfl⟩ := spec
    cases get.symm.trans get'
    obtain ⟨_,_,_,_,_,a,b,x⟩ := data
    cases ptr.symm.trans a
    cases regs.symm.trans b
    dsimp [Local.storeData]
    rw [ptr]
    dsimp
    rw [regs]
    dsimp
    cases ty with
    | pack => rfl
    | bits rep unaligned =>
      have eq : Conc.encode p.wordWidth {} (.bits rep unaligned) vs = some bs := by
        cases rep <;> cases vs <;> first | exact x | skip
        all_goals rename_i v vs; cases v <;> cases vs <;> exact x
      rw [eq]
      rfl
    | data => cases vs <;> cases x
  obtain ⟨_,a,rfl⟩ := data
  dsimp
  rw [a,spec]
  rfl

private theorem longer {α : Type} {xs : List α} {x} (eq : xs = x::xs) : False :=
  Nat.ne_of_lt (Nat.lt_succ_self xs.length) (congrArg List.length eq)

private theorem editEq {m : ByteMap} {ed : TagEdit} (closed : p.hasExtern = false)
    (run : s.status = .running) (hit : s.threads.find? c.tid = some t)
    (step : Run p types limit s c = .ok u ev) (safe : Safe t.expr)
    (effect : (Footprint.ofAction ev.action).isEffect = false)
    (store : ∀ l o n ts, ev.action = .ordStore l o n ts → u.heap.msgs ≠ s.heap.msgs)
    (spec : Prov.UnaryEdit p types s u m ev ed) :
    ed = edit (Local.writer p types) t ev.action := by
  cases spec with
  | keep _ msgs =>
    cases act : ev.action <;> try rfl
    exact (store _ _ _ _ act msgs).elim
  | alloc act | free act => rw [act]; rfl
  | promote act => rw [act] at effect; cases effect
  | @write r msg enc actor spec pub _ _ msgs =>
    obtain ⟨_,_,tid,get,_,_,_,typed,change⟩ := Prov.UnaryEdit.project closed run step
    cases hit.symm.trans get
    rw [tid,hit] at actor
    cases actor
    rcases change with same | ⟨a,push,kind⟩
    · exact (longer (same.1.symm.trans msgs)).elim
    cases List.cons.inj (push.symm.trans msgs) |>.1
    rcases kind with ⟨_,data,_⟩ | ⟨prom,_⟩
    · have value := writerData safe typed spec data
      cases act : ev.action <;> rw [act] at pub effect <;>
        first | exact False.elim pub | exact Bool.noConfusion effect | skip
      obtain ⟨_,rfl,rfl,_⟩ := pub
      unfold edit Local.writer
      rw [value]
      rfl
    obtain ⟨_,_,atom,_⟩ := safe
    change (match t.expr with | .step (.ghost (.promoteAtomic ..)) _ => True | _ => False) at prom
    split at prom <;> try contradiction
    rename_i pc
    rw [pc] at atom
    cases atom


private def Post {α : Type} (P : α → Prop) (x : Option α) := ∀ v, x = some v → P v

private theorem Post.bind {α β} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (k : ∀ a, Post Q (f a)) : Post Q (o >>= f) := by
  intro b hit
  obtain ⟨a,_,run⟩ := option_bind_some hit
  exact k a b run

private theorem Post.some {α} {P : α → Prop} {a} (h : P a) : Post P (Option.some a) :=
  fun _ e => Option.some.inj e ▸ h

private theorem Post.none {α} {P : α → Prop} : Post P Option.none := fun _ e => nomatch e

private def Physical (s : ConcState) (x : Change) : Prop :=
  match x.2.2 with
  | .spawn k => ∃ child, x.1.threads.find? k = some child ∧ child.completed = none
  | .ordStore .. => x.1.heap.msgs ≠ s.heap.msgs
  | .alloc _ addr .. => s.nextAddr ≤ addr
  | _ => True

local macro "nextArg" : tactic => `(tactic| (refine Post.bind ?_; intro))
local macro "physicalEnd" : tactic =>
  `(tactic| (first | exact Post.some True.intro | exact Post.none))

private theorem physicalStore (r delta bs) : Post (Physical s) (store s t r delta bs) := by
  intro ch h
  obtain ⟨⟨_,_⟩,_,h⟩ := option_bind_some h
  obtain ⟨⟨_,_⟩,write,h⟩ := option_bind_some h
  cases h
  unfold ViewHeap.writeOrdinary? at write
  split at write <;> try contradiction
  obtain ⟨_,_,eq⟩ := ViewHeap.mapped write
  cases eq
  exact fun bad => longer bad.symm

private theorem physicalAlloc (n a len ptr al stack) :
    Post (Physical s) (allocate ww s t (paddedStackBytes s.nextAddr a) n a len ptr al stack) := by
  intro ch run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := option_bind_some run
  cases run
  have raw := ViewHeap.projectRawHeap_allocBlock alloc
  unfold RawHeap.allocBlock at raw
  split at raw <;> try contradiction
  rename_i h
  exact SoundnessMemPack.roundUp _ h.2.2.1

private theorem physicalMem {ft : FuncTypes} (det : DetChoice c) (op : MemOp) :
    Post (Physical s) (memory p ft limit c s t op) := by
  cases op <;> unfold memory
  case load | take =>
    nextArg; split <;> try exact Post.none
    iterate 5 nextArg
    physicalEnd
  case put | store =>
    nextArg; split <;> try exact Post.none
    nextArg; nextArg
    exact physicalStore _ _ _
  case putTag =>
    nextArg; dsimp; split
    · physicalEnd
    exact physicalStore _ _ _
  case pushStack =>
    dsimp; rw [det.1]; split
    · physicalEnd
    exact physicalAlloc _ _ _ _ _ _
  case popStack | freeCell =>
    nextArg; split <;> try exact Post.none
    iterate 3 nextArg
    try physicalEnd
    all_goals dsimp; split <;> try exact Post.none
    all_goals nextArg; physicalEnd
  all_goals repeat first | physicalEnd | nextArg

private theorem physicalBranch {ft : FuncTypes} (det : DetChoice c) (op : NarrowCond) :
    Post (fun x => Physical s x.2) (narrow p ft c s t op) := by
  cases op <;> unfold narrow <;> dsimp
  case brSpawn =>
    split
    · physicalEnd
    intro z h
    obtain ⟨_,hs,h⟩ := option_bind_some h
    unfold Conc.spawn at hs
    iterate 2 obtain ⟨_,_,hs⟩ := option_bind_some hs
    obtain ⟨_,start,hs⟩ := option_bind_some hs
    cases hs; cases h
    exact ⟨_,SortedMap.find?_insert_same ..,(StackProof.started start).2⟩
  case brMatch _ _ _ _ specs =>
    nextArg; split <;> try exact Post.none
    iterate 6 nextArg
    rename_i owner _ _ _ _ _ _ _ _
    cases owner <;> cases specs <;> try exact Post.none
    · nextArg; physicalEnd
    · nextArg; nextArg; physicalEnd
  case brAllocCell =>
    nextArg; split
    · physicalEnd
    nextArg; rw [det.1]; split
    · rename_i hit
      exact Post.some (physicalAlloc _ _ _ _ _ _ _ hit)
    · physicalEnd
  case brNz =>
    nextArg; nextArg; split <;> try exact Post.none
    · nextArg; split <;> physicalEnd
    · split <;> physicalEnd
  case brLtIdx =>
    iterate 3 nextArg
    split <;> physicalEnd
  case brPoolCastPod =>
    iterate 3 nextArg
    split
    case' isFalse => nextArg
    all_goals nextArg; split <;> physicalEnd
  case brUnconsLen => nextArg; split <;> physicalEnd
  all_goals repeat first | physicalEnd | nextArg | (split <;> physicalEnd)

private theorem physical {ft : FuncTypes} (det : DetChoice c) (safe : Safe t.expr) :
    Post (Physical s) (transition p ft zeroMmio noExtern limit s t c) := by
  obtain ⟨io,mmio,atom,_⟩ := safe
  unfold transition
  cases pc : t.expr
  case step instr next =>
    rw [pc] at io mmio atom
    cases instr with
    | effect op => cases op <;> first | cases io | cases mmio | cases atom
    | mem => exact physicalMem det _
    | ghost op =>
      cases op <;> try cases atom
      all_goals repeat first | physicalEnd | nextArg
    | pure => nextArg; physicalEnd
  case branch op arms =>
    intro ch step
    obtain ⟨⟨i,a,b,act⟩,narrowed,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    exact physicalBranch det op _ narrowed
  case call =>
    unfold call
    dsimp; split
    · physicalEnd
    split
    · nextArg; nextArg; split
      · physicalEnd
      nextArg; exact Post.none
    · nextArg; physicalEnd
  case ret =>
    nextArg; nextArg; split
    · physicalEnd
    · nextArg; physicalEnd
  all_goals repeat first | physicalEnd | nextArg

private theorem DetWalkInv.wf {x} (inv : DetWalkInv p types limit s env x)
    (closed : DetClosed p limit) (col : collectProgTypes p = some types) :
    ConcStateWf p types x.st :=
  ⟨closed.1.1,col,inv.model.status,fun _ => by
    obtain ⟨_,_,idx,ok,_⟩ := inv.model.valid
    exact ⟨_,_,idx,ok⟩⟩

private theorem DetWalkInv.facts {x} (inv : DetWalkInv p types limit s env x)
    (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (en : Enabled p x.st c) (hit : x.st.threads.find? c.tid = some t)
    (step : Run p types limit x.st c = .ok u ev) :
    Layout x.st u ∧ (Footprint.ofAction ev.action).isEffect = false ∧
    (∀ l o n ts, ev.action = .ordStore l o n ts → u.heap.msgs ≠ x.st.heap.msgs) ∧
    (∀ k, ev.action = .spawn k → k ≠ c.tid → ∃ b, u.threads.find? k = some b ∧ b.completed = none) ∧
    (u.status ≠ .running → t.tid = 0 ∧ t.callStack = [] ∧
      ∃ rs ks w, t.expr = .ret rs ks w) := by
  obtain ⟨_,valid,_,_,nx,_⟩ := inv.running en.2.1.1
  obtain ⟨_,get,_,live,_⟩ := en.2.1.2
  cases hit.symm.trans get
  have wf := inv.wf closed col
  have clean := conc_trap_free_step closed.2.1 closed.1.2.2.2.2.2.2.1 wf inv.stack en.2.1
    (stepAddr wf en) step
  unfold Run stepConc at step
  rw [en.2.1.1,hit] at step
  dsimp only at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i ft typed
  split at step <;> try contradiction
  rename_i z v a tr
  cases step
  have safe := inv.model.safe _ _ hit
  have allowed : (Footprint.ofAction a).isEffect = false :=
    (Det.allowed safe (fun _ _ => noExit_pc valid nx hit live) _ tr).resolve_right
      (fun z => z.elim clean.2.2 clean.2.1)
  have cmp : Compare p types limit x.st x.st t c :=
    ⟨inv.model,inv.model,unchanged rfl rfl,hit,(inv.model.thread hit).2.2,
      en.2.2 _ hit,en.2.2 _ hit,en.1⟩
  have same : Same x.st x.st :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
  have ed := (cmp.paired ft tr tr (gate_of_same same a)).2.2
  have phys := physical en.1 safe _ tr
  have layout := layoutStep inv.model ed (by
    intro l addr n stack eq
    subst a
    exact phys)
  refine ⟨⟨layout.fixed,layout.unique,layout.phases,layout.io,layout.mmio,layout.origins⟩,
    allowed,?_,?_,?_⟩
  · intro l o n ts eq
    change a = _ at eq
    subst a
    exact phys
  · intro k eq ne
    change a = _ at eq
    subst a
    obtain ⟨b,found,ready⟩ := phys
    exact ⟨_,(SortedMap.find?_insert_ne _ _ ne).trans found,ready⟩
  change z.status ≠ .running → _
  have stopOf {z w : ConcState} {b} (e : Edit x.st x.st t b z w)
      (eff : (Footprint.ofAction b).isEffect = false) :
      z.status ≠ .running → t.tid = 0 ∧ t.callStack = [] ∧
        ∃ rs ks w, t.expr = .ret rs ks w := by
    cases e with
    | ret vs pc root =>
      intro stop
      dsimp only at stop
      split at stop
      · exact ⟨Nat.beq_eq.mp (by assumption),root,_,_,_,pc⟩
      exact (stop rfl).elim
    | stop _ _ bad _ => cases eff.symm.trans bad
    | _ => exact fun stop => (stop en.2.1.1).elim
  exact stopOf ed allowed

private theorem outerReturn {x} {f : Func} (inv : DetWalkInv p types limit s env x)
    (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (en : Enabled p x.st c) (hit : x.st.threads.find? c.tid = some t)
    (step : Run p types limit x.st c = .ok u ev)
    (id : t.tid = 0) (root : t.callStack = []) {rs ks w} (pc : t.expr = .ret rs ks w) :
    u.heap = x.st.heap ∧ ev.action = .ret ∧ ∃ g', ConcGhost.Valid p types u env g' ∧
      HandleTree u g' := by
  obtain ⟨g,valid,_,tree,_⟩ := inv.running en.2.1.1
  obtain ⟨_,ft,act⟩ := SoundnessControl.selectGiven (inv.wf closed col) en.2.1 hit idx valid
  have zero := act.tid.symm.trans id
  have joined := tree.main_ret_exclusive closed.1.1 valid closed.1.2.1
    (zero ▸ hit : x.st.threads.find? 0 = some t) act.live root pc
  obtain ⟨empty,vs,_,read,_⟩ := SoundnessControl.Transfer.satisfiesAt act pc
  obtain ⟨d,final⟩ := mainValid act main quant pc root id read
  have tr : transition p ft zeroMmio noExtern limit x.st t c =
      some ({x.st with status := .halted vs},{t with completed := some vs},.ret) := by
    rw [transition,pc]
    dsimp only
    rw [resume,empty,read,root]
    dsimp only
    rw [id,pc]; rfl
  cases step.symm.trans (act.run tr)
  refine ⟨rfl,rfl,d,final,?_⟩
  intro k b pos found live
  have ne : k ≠ c.tid := by rw [zero]; exact Nat.ne_of_gt pos
  change (x.st.threads.insert c.tid _).find? k = some b at found
  rw [SortedMap.find?_insert_ne _ _ ne] at found
  cases live.symm.trans (joined k b pos found)


private def Decodes (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState)
    (env : Verify.Env) : Prop :=
  ∀ {x c t u ev}, DetWalkInv p types limit s env x → Enabled p x.st c →
    x.st.threads.find? c.tid = some t → Run p types limit x.st c = .ok u ev →
    let code := Local.decoder p types limit s.heap.raw
    let y : Image := ⟨u,update (Local.writer p types) x.labels t ev.action⟩
    Execution p types code x y ev t ∧ Evaluates p types code x y t



private theorem completes {ft : FuncTypes} {z : ConcState} {v e}
    (live : t.completed = none)
    (tr : transition p ft zeroMmio noExtern limit s t c = some (z,v,e)) :
    v.completed = none ∨ t.callStack = [] ∧ ∃ rs ks w, t.expr = .ret rs ks w := by
  unfold transition at tr
  cases pc : t.expr <;> rw [pc] at tr
  case ret =>
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    split at tr
    · exact .inr ⟨by assumption,_,_,_,rfl⟩
    obtain ⟨_,bind,tr⟩ := option_bind_some tr
    cases tr
    exact .inl ((StackProof.bindVals _ bind).2.trans live)
  all_goals left
  case step instr next =>
    cases instr with
    | pure => obtain ⟨_,_,tr⟩ := option_bind_some tr; cases tr; exact live
    | ghost op =>
      have info : (StackProof.Normal) p s {t with expr := next} (z,v,e) := StackProof.ghostNormal op _ tr
      exact info.2.2.1.2.trans live
    | effect op =>
      have info : (StackProof.Normal) p s {t with expr := next} (z,v,e) := StackProof.effectNormal op _ tr
      exact info.2.2.1.2.trans live
    | mem op =>
      have mem : memory p ft limit c s {t with expr := next} op = some (z,v,e) := tr
      suffices (StackProof.Ordinary) op ∨ v.completed = none by
        rcases this with ok | ready
        · exact (StackProof.memNormal op ok _ mem).2.2.1.2.trans live
        exact ready
      cases op <;> first | exact .inl True.intro | right
      case pushStack =>
        unfold memory at mem
        dsimp only at mem
        split at mem
        · cases mem; exact live
        obtain ⟨⟨_,_⟩,_,mem⟩ := option_bind_some mem
        cases mem; exact live
      case popStack =>
        obtain ⟨⟨_,off⟩,_,mem⟩ := option_bind_some mem
        cases off <;> try contradiction
        iterate 3 obtain ⟨_,_,mem⟩ := option_bind_some mem
        dsimp at mem
        split at mem <;> try contradiction
        obtain ⟨_,_,mem⟩ := option_bind_some mem
        cases mem; exact live
  case branch op arms =>
    obtain ⟨⟨_,_,_,_⟩,narrow,tr⟩ := option_bind_some tr
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    cases tr
    exact (StackProof.narrowNormal op _ narrow).2.2.1.2.trans live
  case call =>
    change call _ _ _ _ _ _ _ _ _ = _ at tr
    unfold call at tr
    dsimp at tr
    split at tr
    · cases tr; exact live
    split at tr
    · iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
      split at tr
      · cases tr; exact live
      obtain ⟨_,_,tr⟩ := option_bind_some tr
      obtain ⟨_,bad,_⟩ := option_bind_some tr
      cases bad
    obtain ⟨u,entered,tr⟩ := option_bind_some tr
    cases tr; exact StackProof.enterLive u entered
  case tailCall =>
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    obtain ⟨_,entered,tr⟩ := option_bind_some tr
    cases tr; exact StackProof.enterLive _ entered
  case threadJoin =>
    iterate 4 obtain ⟨_,_,tr⟩ := option_bind_some tr
    obtain ⟨_,bind,tr⟩ := option_bind_some tr
    cases tr
    exact (StackProof.bindVals _ bind).2.trans live
  case exit => obtain ⟨_,_,tr⟩ := option_bind_some tr; cases tr; exact live
  case jp | trap => cases tr; exact live
  case jmp | contLoop =>
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    obtain ⟨_,moves,tr⟩ := option_bind_some tr
    cases tr
    exact (StackProof.moves _ moves).2.trans live
  case loop =>
    obtain ⟨_,moves,tr⟩ := option_bind_some tr
    cases tr
    exact (StackProof.moves _ moves).2.trans live


private theorem Finished.step (old : Finished p s g)
    (ghost : GhostStep p types s env g c u g' ev)
    (effect : (Footprint.ofAction ev.action).isEffect = false)
    (birth : ∀ k, ev.action = .spawn k → k ≠ c.tid → ∃ b, u.threads.find? k = some b ∧ b.completed = none)
    (actor : ∀ b d, u.threads.find? c.tid = some b → g'.threads.find? c.tid = some d →
      b.completed ≠ none → resultFlags p b = d.rootRet.vals.map ValTy.isThreadId) :
    Finished p u g' := by
  intro k b d th gh done free
  by_cases eq : k = c.tid
  · subst k; exact actor b d th gh done
  have sp : ev.action ≠ .spawn k := by
    intro hit
    obtain ⟨_,get,empty⟩ := birth k hit eq
    cases th.symm.trans get
    exact done empty
  have jo : ev.action ≠ .join k := by
    intro hit
    obtain ⟨_,_,_,_,_,_,_,get,_⟩ := ghost.handles.join k hit
    cases th.symm.trans get
    cases free
  obtain ⟨dEq,bEq⟩ := ghost.other k eq sp jo
  have frame := bEq.resolve_right (fun h => by rw [h.1] at effect; cases effect)
  exact old k b d (frame.symm.trans th) (dEq.symm.trans gh) done free

section
open SoundnessControl Prov
private theorem finishChild {x : Image} {a : ThreadGhost} {ft : FuncTypes}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : ProvInv p types env x.st g x.labels.1 x.labels.2)
    (old : Finished p x.st g)
    (step : Run p types limit x.st c = .ok u ev) (live : u.status = .running)
    (effect : (Footprint.ofAction ev.action).isEffect = false)
    (birth : ∀ k, ev.action = .spawn k → k ≠ c.tid → ∃ b, u.threads.find? k = some b ∧ b.completed = none)
    {rs ks wit} (expr : t.expr = .ret rs ks wit) (root : t.callStack = []) (child : 0 < t.tid) :
    ∃ d, GhostStep p types x.st env g c u d ev ∧ Finished p u d ∧
      ProvInv p types env u d x.labels.1 x.labels.2 := by
  obtain ⟨empty,vs,b,rd,op,_,sat⟩ := SoundnessControl.Transfer.returnTags act inv expr
  have fr := act.frames
  rw [root] at fr
  have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at fr <;> first | rfl | cases fr
  have st := act.ret
  have ref := (SoundnessControl.activeTags act inv).2
  rw [nil] at st ref
  obtain ⟨strip,nodep,send⟩ := st.2.2 child
  obtain ⟨out,j,remove,res⟩ := ref.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [strip] at remove
  obtain ⟨⟨ex,vals,caps,lk,_⟩,tags,vt⟩ := res.toCompleted nodep
  have done : RetSatisfiesWith p x.st.heap g.log g.pools g.atoms t.tid t.frameId t.curView
      a.rootRet vs out j := ⟨ex,vals,caps,lk,fun _ _ => trivial⟩
  have commit : SoundnessControl.Committed p types zeroMmio noExtern limit x.st env g c
      {t with completed := some vs} {a with inst := j,retWorld := out,threadWorld := out} :=
    SoundnessControl.childCommit act expr root child empty rd op nil strip send remove done.toSatisfies j
  obtain ⟨_,_,d,run,ghost,heap,pools,atoms,log,th,gh,other⟩ := commit
  cases step.symm.trans run
  have valid := ghost.valid' live
  have frame := SoundnessControl.controlFrame act inv valid heap pools atoms log
  refine ⟨d,ghost,old.step ghost effect birth ?_,?_⟩
  · intro r bg get found _
    cases th.symm.trans get
    cases gh.symm.trans found
    have body := act.thread.body
    unfold ThreadBodyWf at body
    rw [act.live] at body
    change resultFlags p t = _
    rw [resultFlags,body.2.1.func]
    exact st.1.2.1
  apply frame.rebuild act.wf.verified act.idx act.valid valid inv
  intro k tg r hit get
  by_cases eq : k = c.tid
  · subst k
    cases gh.symm.trans hit
    cases th.symm.trans get
    apply Or.inr
    apply SoundnessControl.actorMove valid heap pools atoms log gh th frame
    rw [← act.tid]
    refine ⟨(fun e => nomatch e),?_⟩
    intro _ e _
    cases e
    exact ⟨done,tags,vt⟩
  rcases other _ eq with ⟨te,ge⟩ | ⟨v,hv,done,joined⟩
  · exact .inl ⟨ge.symm.trans hit,te.symm.trans get⟩
  cases hv.symm.trans get
  exact .inr ⟨fun h => (done h).elim,fun _ _ h => by cases joined.symm.trans h⟩
end

private theorem DetWalkInv.next {x} {f : Func} (inv : DetWalkInv p types limit s env x)
    (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (decode : Decodes p types limit s env)
    (en : Enabled p x.st c) (hit : x.st.threads.find? c.tid = some t)
    (step : Run p types limit x.st c = .ok u ev) :
    DetWalkInv p types limit s env ⟨u,update (Local.writer p types) x.labels t ev.action⟩ := by
  obtain ⟨layout,eff,store,birth,stopped⟩ := inv.facts closed col en hit step
  obtain ⟨g,valid,prov,tree,nx,finished⟩ := inv.running en.2.1.1
  have ext := closed.1.2.2.2.2.2.2.1
  obtain ⟨_,_,g',run,ghost,track⟩ := stepConc_prov (mmio := zeroMmio) (ext := noExtern)
    (limit := limit) closed.1.1 col idx valid prov ext en.2.1
  cases step.symm.trans run
  let labels := update (Local.writer p types) x.labels t ev.action
  have record : ∃ d, ConcGhost.Valid p types u env d ∧ HandleTree u d ∧
      (RealizesHeap p.wordWidth u.heap.raw labels.1 ∧ RealizesMsgs p.wordWidth u.heap.raw labels.2 u.heap.msgs) ∧
      (u.status = .running → Prov.ProvInv p types env u d labels.1 labels.2 ∧ NoExit d ∧ Finished p u d) := by
    by_cases live : u.status = .running
    · obtain ⟨ed,next,spec⟩ := track live
      rw [editEq ext en.2.1.1 hit step (inv.model.safe _ _ hit) eff store spec] at next
      have localStep : ev.action ≠ .fence .globalExpedited := by
        intro bad
        rw [bad] at eff
        cases eff
      obtain ⟨a,ft,act⟩ := SoundnessControl.selectGiven (inv.wf closed col) en.2.1 hit idx valid
      have choice : ∃ d, GhostStep p types x.st env g c u d ev ∧ Finished p u d ∧
          Prov.ProvInv p types env u d labels.1 labels.2 := by
        have raw := step
        unfold Run stepConc at raw
        rw [en.2.1.1,hit] at raw
        dsimp only at raw
        split at raw <;> try contradiction
        rw [act.ty] at raw
        dsimp only at raw
        split at raw <;> try contradiction
        rename_i z v e tr
        rcases completes act.live tr with active | ⟨root,rs,ks,w,pc⟩
        · refine ⟨g',ghost,finished.step ghost eff birth ?_,next⟩
          intro b _ get _ done
          cases raw
          rw [SortedMap.find?_insert_same] at get
          cases get
          exact (done active).elim
        obtain ⟨empty,_,_,read,_⟩ := SoundnessControl.Transfer.satisfiesAt act pc
        rw [transition,pc] at tr
        change resume p.wordWidth _ _ _ = _ at tr
        rw [resume,empty,read,root] at tr
        cases tr
        have ret : ev.action = .ret := by cases raw; rfl
        have child : 0 < t.tid := by
          apply Nat.pos_of_ne_zero
          intro zero
          cases raw
          dsimp only at live
          rw [zero] at live
          cases live
        unfold labels
        rw [ret]
        exact finishChild act prov finished step live eff birth pc root child
      obtain ⟨d,gh,results,tags⟩ := choice
      exact ⟨d,gh.valid' live,tree.step (handles gh en.2.1 live localStep),
        ⟨tags.realHeap,tags.realMsgs⟩,fun _ => ⟨tags,gh.noExit nx,results⟩⟩
    obtain ⟨id,root,_,_,_,pc⟩ := stopped live
    obtain ⟨heap,action,d,ok,final⟩ :=
      outerReturn inv closed col idx main quant en hit step id root pc
    refine ⟨d,ok,final,?_,fun h => (live h).elim⟩
    unfold labels
    rw [heap,action]
    exact inv.tags
  obtain ⟨d,ok,final,tags,active⟩ := record
  have ctrl := Control.Table.step closed.1 inv.control step
  have stack := StackBoundWf.step closed.2.1 ext (inv.wf closed col) inv.stack step
  have model := makeModel closed col idx ok final ghost.notStuck ctrl
    (layout.phases.trans inv.model.phases) (layout.io.trans inv.model.io)
    (layout.mmio.trans inv.model.mmio) layout.origins layout.unique
  have lt := (inv.model.thread hit).2.1
  obtain ⟨ex,eval⟩ := decode inv en hit step
  have support := inv.support.step inv.staticLimit (Nat.zero_lt_of_lt lt)
    (inv.support.actor hit lt) ex eval
  obtain ⟨st,rest⟩ := Prod.mk.inj layout.fixed
  obtain ⟨codes,rest⟩ := Prod.mk.inj rest
  obtain ⟨slices,rest⟩ := Prod.mk.inj rest
  obtain ⟨fence,rest⟩ := Prod.mk.inj rest
  obtain ⟨sc,features⟩ := Prod.mk.inj rest
  exact ⟨inv.path.next en step,Nat.le_trans inv.staticLimit ghost.heap.nextLocLe,
    codes.symm.trans inv.codeAddrs,st.symm.trans inv.statics,ctrl,stack,model,tags,support,
    slices.symm.trans inv.slices,fence.symm.trans inv.fence,sc.symm.trans inv.sc,features.symm.trans inv.baseline,
    fun live => ⟨d,ok,(active live).1,final,(active live).2⟩⟩

private theorem DetWalkInv.certified {x} (inv : DetWalkInv p types limit s env x)
    (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (space : DetSpace p types limit s)
    (decode : Decodes p types limit s env) :
    Certified p types limit (Local.decoder p types limit s.heap.raw) (Local.writer p types) x := by
  refine ⟨inv.staticLimit,inv.model,inv.tags,inv.support,?_,?_⟩
  · intro c det choice
    have room := space _ inv.path c det choice
    exact ⟨room,stepAddr (inv.wf closed col) ⟨det,choice,room⟩⟩
  intro live
  obtain ⟨g,valid,_,tree,nx,_⟩ := inv.running live
  refine ⟨env,g,idx,valid,tree,nx,?_⟩
  intro c t z a en hit step
  obtain ⟨_,_,_,run,ghost⟩ := stepConc_ghost (mmio := zeroMmio) (ext := noExtern)
    (limit := limit) closed.1.1 col idx valid closed.1.2.2.2.2.2.2.1 en.2.1
  cases step.symm.trans run
  exact ⟨rights inv.stack en hit valid ghost,(decode inv en hit step).1⟩

private theorem runWf {f : Func} {code start} (closed : DetClosed p limit)
    (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (init : initConcState p [] code start = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (space : DetSpace p types limit s)
    (decode : ∀ env, Verify.index p = some env → Decodes p types limit s env)
    (sched : DetSchedule p types limit s cs) : DetRunWf p types limit s cs := by
  obtain ⟨env,m,idx,entry⟩ := initialInv closed col main quant init addr
  have decode : Decodes p types limit s env := decode env idx
  refine ⟨sched.trace (entry.wf closed col) closed.1.2.2.2.2.2.2.1,(m,[]),?_⟩
  intro y walk
  refine DetWalkInv.certified ?_ closed col idx space decode
  induction walk with
  | here => exact entry
  | next _ en hit step ih => exact ih.next closed col idx main quant decode en hit step


private def Decoded (p : Prog) (types : ProgTypes) (code : Decoder) (x y : Image)
    (ev : ConcEvent) (t : ThreadState) : Prop :=
  Execution p types code x y ev t ∧ Evaluates p types code x y t

variable {η : Naming} {r v w : ThreadState} {x y : Image} {code : Decoder}

private theorem decoded (templates : Templates p types x.st (code t))
    (fit : (code t).dTid = 1 → x.st.nextTid < p.wordWidth.maxAddr)
    (reads : ∀ i ∈ (code t).inputs, Touch p.wordWidth x.st ev t false i)
    (writes : ∀ i v, patch code x t i = some v → Touch p.wordWidth x.st ev t true i)
    (kind : (code t).Kind x.st ev.action)
    (loc : y.st.heap.raw.nextLoc = x.st.heap.raw.nextLoc + (code t).dLoc)
    (tid : y.st.nextTid = x.st.nextTid + (code t).dTid)
    (eval : Evaluates p types code x y t) : Decoded p types code x y ev t :=
  ⟨⟨templates,fit,reads,writes,kind,loc,tid,
    fun η z fixed l i => eval η z fixed (fun _ => l) (fun _ => i)⟩,eval⟩

private def actorImage (x : Image) (k : Nat) (v : ThreadState) (status : ConcStatus) : Image :=
  ⟨{x.st with threads := x.st.threads.insert k v, status},x.labels⟩

private theorem actorCell {status : ConcStatus}
    (rel : (Ren.thread p types).rel η w v) (id : v.tid = t.tid) (i : Place) :
    match Local.actor w i with
    | none => (actorImage x t.tid v status).get (i.atName η) = x.get (i.atName η)
    | some a => ReadsAs p types η (actorImage x t.tid v status).st x.labels i a := by
  have name : η.tidIso.fwd w.tid = t.tid := Eq.trans rel.2.2.1 id
  cases i with
  | block | byte => rfl
  | thread k =>
    unfold Local.actor
    by_cases eq : k = w.tid
    · subst k
      rw [ite_eq_left rfl]
      dsimp only [ReadsAs,actorImage,Place.atName,readCell]
      rw [name,SortedMap.find?_insert_same]
      exact ⟨.some rel,rfl,.none,trivial⟩
    rw [ite_eq_right (fun h => eq (Place.thread.inj h))]
    dsimp only [actorImage,Image.get,Place.atName,readCell]
    rw [SortedMap.find?_insert_ne _ _ (fun h => eq (η.tidIso.injective (h.trans name.symm)))]

private theorem simpleDecoded {status stop} {base : ThreadState} {a : ConcAction}
    (id : v.tid = t.tid)
    (kind : (Local.simple v stop).Kind x.st a)
    (here : code t = Local.simple base stop) (tid : base.tid = v.tid)
    (transfer : ∀ η : Naming, η.tidIso.fwd 0 = 0 →
      (∀ i, i < code.staticLimit → η.locIso.fwd i = i) →
      ∀ r, (Ren.thread p types).rel η r t →
      ∃ w result, code r = Local.simple w result ∧ (Ren.thread p types).rel η w v ∧
        status = stopStatus η result) :
    Decoded p types code x (actorImage x t.tid v status) ⟨t.tid,a⟩ t := by
  apply decoded
  · rw [here]; trivial
  · rw [here]; intro bad; cases bad
  · rw [here]; intro _ bad; cases bad
  · unfold patch
    rw [here]
    intro i b hit
    change Local.actor base i = some b at hit
    unfold Local.actor at hit
    split at hit <;> try contradiction
    rename_i h
    rw [h,tid,id]
    exact .inl rfl
  · rw [here]; exact kind
  · rw [here]; rfl
  · rw [here]; rfl
  intro η zero static _ _ r rel vs _
  obtain ⟨w,result,eq,post,out⟩ := transfer η zero static r rel
  rw [here,eq]
  exact ⟨rfl,rfl,out,actorCell post id⟩


private def flag (types : ProgTypes) (fn : FuncId) (i : VReg) :=
  ((types.get fn).bind (·.valTy i)).any ValTy.isThreadId

private def atFlag (b : Bool) := if b then Ren.word else Ren.val

private abbrev Related (p : Prog) (types : ProgTypes) (η : Naming) (r t : ThreadState) :=
  (Ren.thread p types).rel η r t

private theorem Related.fn (h : Related p types η r t) : r.funcId = t.funcId :=
  congrArg Prod.fst h.2.1

private theorem Related.pc (h : Related p types η r t) : r.expr = t.expr :=
  congrArg (fun z => z.2.2.2.1) h.2.1

private theorem Related.next (h : Related p types η r t) (e : Expr) :
    Related p types η {r with expr := e} {t with expr := e} :=
  by
    have he := congrArg (fun z => (z.1,z.2.1,z.2.2.1,e,z.2.2.2.2)) (show (r.funcId,r.frameId,r.nextFrameId,r.expr,r.joins,r.joinLoops,r.loopTarget,r.stackUsed,r.joined) = (t.funcId,t.frameId,t.nextFrameId,t.expr,t.joins,t.joinLoops,t.loopTarget,t.stackUsed,t.joined) from h.2.1)
    exact ⟨h.1,he,h.2.2⟩

private theorem Related.reg (h : Related p types η r t) (i : VReg) :
    Option.Rel ((atFlag (flag types t.funcId i)).rel η) (r.regs.find? i) (t.regs.find? i) := by
  have regs := h.2.2.2.1 t.funcId i
  dsimp only [Ren.pull] at regs
  rw [ite_eq_left h.fn,ite_eq_left rfl] at regs
  exact regs

private theorem Related.bind (h : Related p types η r t) {i a b}
    (val : (atFlag (flag types t.funcId i)).rel η a b) :
    Related p types η (bindName r i a) (bindName t i b) := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  intro fn j
  dsimp only [Ren.pull,bindName]
  rw [h.fn]
  by_cases fid : t.funcId = fn
  · subst fn
    rw [ite_eq_left rfl,ite_eq_left rfl]
    by_cases eq : j = i
    · subst j
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      exact .some val
    rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
    exact h.reg j
  rw [ite_eq_right fid,ite_eq_right fid]
  exact .none

private def Deps {a b : View} (η : Naming) (d : RegDep a) (e : RegDep b) :=
  (∀ i, Ren.view.rel η (d.get i) (e.get i)) ∧ Ren.view.seq.seq.rel η d.stack e.stack

private theorem Related.deps (h : Related p types η r t) : Deps η r.deps t.deps :=
  h.2.2.2.2.2.2.2.2.2

private theorem viewJoin {a b c d} (l : Ren.view.rel η a b) (h : Ren.view.rel η c d) :
    Ren.view.rel η (a.join c) (b.join d) := by
  intro i j
  change (a.join c).get (i,j) = (b.join d).get (η.locIso.fwd i,j)
  rw [View.get_join,View.get_join]
  rw [show a.get (i,j) = b.get (η.locIso.fwd i,j) from l i j,show c.get (i,j) = d.get (η.locIso.fwd i,j) from h i j]

section
variable {a b : View} {d : RegDep a} {e : RegDep b}

private theorem Deps.join (h : Deps η d e) (rs) :
    Ren.view.rel η (d.joinDeps rs) (e.joinDeps rs) := by
  induction rs with
  | nil => intro _ _; rfl
  | cons i _ ih => exact viewJoin (h.1 i) ih

private theorem Deps.set (h : Deps η d e) (i) {u v} (rel : Ren.view.rel η u v)
    (hu hv) : Deps η (d.set i u hu) (e.set i v hv) := by
  constructor
  · intro j
    by_cases eq : j = i
    · subst j; rw [RegDep.get_set,RegDep.get_set]; exact rel
    rw [RegDep.get_other _ eq,RegDep.get_other _ eq]
    exact h.1 j
  rw [RegDep.stack_set,RegDep.stack_set]
  exact h.2

private theorem Deps.erase (h : Deps η d e) (i) : Deps η (d.erase i) (e.erase i) := by
  refine ⟨?_,h.2⟩
  intro j
  by_cases eq : j = i
  · subst j; rw [RegDep.get_erase,RegDep.get_erase]; intro _ _; rfl
  dsimp only [RegDep.get,RegDep.erase]
  rw [SortedMap.find?_erase_ne _ eq,SortedMap.find?_erase_ne _ eq]
  exact h.1 j
end

private theorem Related.withDeps (h : Related p types η r t)
    {d : RegDep r.acqView} {e : RegDep t.acqView} (dep : Deps η d e) :
    Related p types η {r with deps := d} {t with deps := e} :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,dep⟩

private theorem Related.derived (h : Related p types η r t) {i a b}
    (val : (atFlag (flag types t.funcId i)).rel η a b) (rs) :
    Related p types η (r.derived i a rs) (t.derived i b rs) :=
  (h.bind val).withDeps (h.deps.set i (h.deps.join rs) _ _)

private theorem Related.set (h : Related p types η r t) {i a b}
    (val : (atFlag (flag types t.funcId i)).rel η a b) :
    Related p types η (r.set i a) (t.set i b) :=
  (h.bind val).withDeps (h.deps.erase i)

private theorem Related.advance (h : Related p types η r t) {a b} (view : Ren.view.rel η a b) :
    Related p types η (r.advance a) (t.advance b) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    viewJoin h.2.2.2.2.2.2.1 view,viewJoin h.2.2.2.2.2.2.2.1 view,h.2.2.2.2.2.2.2.2⟩


section
open Verify
variable {ft : FuncTypes} {ctx : Ctx} {rs : List VReg} {vs : List V}

private theorem flagAt {fn i v} (typed : types.get fn = some ft)
    (ag : ft.Agrees ctx) (get : ctx.val i = some v) :
    flag types fn i = v.isThreadId := by
  unfold flag
  rw [typed,Option.bind_some,ag.values _ _ get]
  rfl

private theorem flagsOfArgs {fn} (typed : types.get fn = some ft) (ag : ft.Agrees ctx)
    (ok : ctx.args rs vs = true) :
    rs.map (flag types fn) = vs.map ValTy.isThreadId := by
  induction rs generalizing vs with
  | nil => cases vs <;> first | rfl | cases ok
  | cons i rs ih =>
    cases vs with
    | nil => cases ok
    | cons v vs =>
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.zip_cons_cons,List.all_cons] at all
      obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp all
      have args : ctx.args rs vs = true :=
        Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),tl⟩
      rw [List.map_cons,List.map_cons,flagAt typed ag (i := i) (v := v) (of_decide_eq_true hd),
        ih args]

private theorem flagsOfRead {fn} (typed : types.get fn = some ft) (ag : ft.Agrees ctx)
    (ok : rs.mapM ctx.val = some vs) :
    rs.map (flag types fn) = vs.map ValTy.isThreadId := by
  induction rs generalizing vs with
  | nil => cases ok; rfl
  | cons i rs ih =>
    rw [Verify.mapM_cons] at ok
    obtain ⟨v,hd,ok⟩ := option_bind_some ok
    obtain ⟨_,tl,ok⟩ := option_bind_some ok
    cases ok
    rw [List.map_cons,List.map_cons,flagAt typed ag hd,ih tl]

private theorem pureFlags {fn op v} (typed : types.get fn = some ft) (ag : ft.Agrees ctx)
    (run : pureType env ctx op rs = some v) :
    v.isThreadId = false ∧ (rs.map (flag types fn)).any id = false := by
  cases op <;> unfold pureType at run
  case const =>
    obtain ⟨_,ok,run⟩ := option_bind_some run
    have empty := (Bool.and_eq_true_iff.mp (SoundnessControl.passed ok)).1
    cases run
    cases rs <;> cases empty; exact ⟨rfl,rfl⟩
  case divNz =>
    obtain ⟨_,ok,run⟩ := option_bind_some run
    rw [flagsOfArgs typed ag (SoundnessControl.passed ok)]
    cases run; exact ⟨rfl,rfl⟩
  case simd =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> obtain ⟨_,ok,run⟩ := option_bind_some run
    all_goals
      have args := SoundnessControl.passed ok
      first | rw [flagsOfArgs typed ag args] | rw [flagsOfArgs typed ag (Bool.and_eq_true_iff.mp args).2]
      cases run; exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨_,read,run⟩ := option_bind_some run
    rw [flagsOfRead typed ag read]
    split at run <;> try contradiction
    all_goals
      first
      | (cases run <;> exact ⟨rfl,rfl⟩)
      | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨rfl,rfl⟩)
      | (dsimp only at run; split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;>
          cases eq <;> exact ⟨rfl,rfl⟩)
end


private theorem Related.data (rel : Related p types η r t) {i}
    (flagged : flag types t.funcId i = false) :
    r.regs.find? i = (t.regs.find? i).map η.symm.mapVal := by
  have pair := rel.reg i
  rw [flagged] at pair
  have inv := Ren.val.opt.symm pair
  generalize t.regs.find? i = b at inv ⊢
  generalize r.regs.find? i = a at inv ⊢
  cases inv with
  | none => rfl
  | some h => exact congrArg some (Eq.symm h)

private theorem Related.dataList (rel : Related p types η r t) {rs : List VReg}
    (flags : (rs.map (flag types t.funcId)).any id = false) :
    rs.mapM r.regs.find? = (rs.mapM t.regs.find?).map (List.map η.symm.mapVal) := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [List.map_cons,List.any_cons,Bool.or_eq_false_iff] at flags
    rw [Verify.mapM_cons,Verify.mapM_cons,rel.data flags.1,ih flags.2]
    cases t.regs.find? i <;> cases rs.mapM t.regs.find? <;> rfl

private theorem Related.word (rel : Related p types η r t) {i}
    (flagged : flag types t.funcId i = false) : r.word i = t.word i := by
  unfold ThreadState.word
  rw [rel.data flagged]
  cases t.regs.find? i with
  | none => rfl
  | some v => cases v <;> rfl

private theorem simdNames (η : Naming) (op : SimdOp) (vs : List RawVal) :
    evalSimdOp op (vs.map η.mapVal) = evalSimdOp op vs := by
  cases vs with
  | nil => cases op <;> rfl
  | cons a vs =>
    cases vs with
    | nil => cases op <;> cases a <;> rfl
    | cons b vs =>
      cases vs with
      | nil => cases op <;> cases a <;> cases b <;> rfl
      | cons c cs =>
        cases op <;> cases a <;> cases b <;> try rfl
        cases c <;> cases cs <;> rfl

private theorem mapHit {α β} {a : Option α} {f : α → β} {b} (eq : a.map f = some b) :
    ∃ x, a = some x ∧ f x = b := by
  cases a with
  | none => cases eq
  | some x => exact ⟨x,rfl,Option.some.inj eq⟩

private theorem simdValue {op vs a} (ok : evalSimdOp op vs = some a) (η : Naming) :
    η.mapVal a = a := by
  unfold evalSimdOp at ok
  split at ok <;> try contradiction
  all_goals first | (obtain ⟨_,_,rfl⟩ := mapHit ok; rfl) | (cases ok; rfl)

private theorem pureNames {ft : FuncTypes} {h : RawHeap} {op rs a d next}
    (safe : Safe (.step (.pure op rs d) next)) (rel : Related p types η r t)
    (flags : (rs.map (flag types t.funcId)).any id = false)
    (ok : evalPure p.wordWidth ft h t rs op = some a) (h' : RawHeap) :
    evalPure p.wordWidth ft h' r rs op = some a ∧ η.mapVal a = a := by
  have addr := safe.2.2.2
  cases op <;> try cases addr
  case const =>
    obtain ⟨_,_,eq⟩ := option_bind_some ok
    cases eq; exact ⟨ok,rfl⟩
  case select =>
    cases rs with
    | nil => cases ok
    | cons i rs =>
      cases rs with
      | nil => cases ok
      | cons j rs =>
        cases rs with
        | nil => cases ok
        | cons k rs =>
          cases rs <;> try cases ok
          simp only [List.map_cons,List.any_cons,Bool.or_eq_false_iff,id_eq] at flags
          rw [evalPure,rel.word flags.1,rel.word flags.2.1,rel.word flags.2.2.1]
          refine ⟨ok,?_⟩
          obtain ⟨_,_,ok⟩ := option_bind_some ok
          obtain ⟨_,_,ok⟩ := option_bind_some ok
          obtain ⟨_,_,ok⟩ := option_bind_some ok
          cases ok; rfl
  case simd op _ =>
    obtain ⟨vs,rd,val⟩ := option_bind_some ok
    rw [evalPure,rel.dataList flags,rd]
    exact ⟨(simdNames η.symm op vs).trans val,simdValue val η⟩
  all_goals
    cases rs with
    | nil => cases ok
    | cons i rs =>
      rw [List.map_cons,List.any_cons,Bool.or_eq_false_iff] at flags
      cases rs with
      | nil =>
        first
        | cases ok
        | rw [evalPure,rel.word flags.1]
          obtain ⟨_,_,eq⟩ := option_bind_some ok
          cases eq; exact ⟨ok,rfl⟩
      | cons j rs =>
        cases rs <;> try cases ok
        all_goals
          have second := flags.2
          rw [List.map_cons,List.any_cons,Bool.or_eq_false_iff] at second
          rw [evalPure,rel.word flags.1,rel.word second.1]
          refine ⟨ok,?_⟩
          unfold evalPure at ok
          repeat first | obtain ⟨_,_,ok⟩ := option_bind_some ok | (split at ok <;> try contradiction)
          cases ok; rfl


private def isolatedHeap (h : RawHeap) : RawHeap :=
  {staticLocs := h.staticLocs,codeAddrs := h.codeAddrs}

private theorem pureCode {ft : FuncTypes} {op rs a d next} {h : RawHeap}
    (typed : types.get t.funcId = some ft) (pc : t.expr = .step (.pure op rs d) next)
    (ok : evalPure p.wordWidth ft (isolatedHeap h) t rs op = some a) :
    Local.decoder p types limit h t = Local.simple ({t with expr := next}.derived d a rs) := by
  have tr : transition p ft zeroMmio noExtern limit
      {heap := {raw := isolatedHeap h},threads := .empty,nextAddr := 1} t {tid := t.tid} =
      some ({heap := {raw := isolatedHeap h},threads := .empty,nextAddr := 1},
        {t with expr := next}.derived d a rs,.pure) := by
    rw [transition,pc]
    dsimp only
    rw [ok]
    rfl
  dsimp only [Local.decoder]
  rw [Local.instruction,typed]
  dsimp only
  rw [pc]
  dsimp only [Bind.bind,Option.bind]
  unfold isolatedHeap at tr
  rw [tr]
  rfl

private theorem pureDecoded {ft : FuncTypes} {op rs a d next} {h : RawHeap}
    {f : Func} {ctx : Verify.Ctx}
    (typed : types.get t.funcId = some ft) (pc : t.expr = .step (.pure op rs d) next)
    (trace : TypeReplay.CheckedExpr env f ft ctx t.expr) (safe : Safe t.expr)
    (live : x.st.status = .running)
    (ok : evalPure p.wordWidth ft x.st.heap.raw t rs op = some a) :
    Decoded p types (Local.decoder p types limit h) x
      (actorImage x t.tid ({t with expr := next}.derived d a rs) x.st.status) ⟨t.tid,.pure⟩ t := by
  rw [pc] at trace safe
  obtain ⟨_,edge,tail⟩ := trace.step_inv
  obtain ⟨v,input,bind⟩ := option_bind_some edge
  obtain ⟨output,args⟩ := pureFlags typed trace.agrees input
  have dst := (flagAt typed tail.1 (Verify.Ctx.bindV_val_same bind)).trans output
  have base := (pureNames safe ((Ren.thread p types).refl t) args ok (isolatedHeap h)).1
  refine simpleDecoded rfl ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
    (pureCode typed pc base) rfl ?_
  intro η _ _ r rel
  obtain ⟨val,e⟩ := pureNames safe rel args ok (isolatedHeap h)
  have fn := Related.fn rel
  refine ⟨_,none,pureCode (fn.symm ▸ typed : types.get r.funcId = some ft)
    ((Related.pc rel).trans pc) val,?_,live⟩
  apply Related.derived (Related.next rel next)
  dsimp only
  rw [dst]
  exact e


/-- The mask is indexed by the port list. A thread handle uses the thread
bijection even though the machine stores it in a word register. -/
private def Values (η : Naming) : List Bool → List RawVal → List RawVal → Prop
  | [], [], [] => True
  | f::fs, a::as, b::bs => (atFlag f).rel η a b ∧ Values η fs as bs
  | _,_,_ => False

private theorem Related.read (rel : Related p types η r t) {rs : List VReg} {bs}
    (ok : rs.mapM t.regs.find? = some bs) :
    ∃ vs, rs.mapM r.regs.find? = some vs ∧ Values η (rs.map (flag types t.funcId)) vs bs := by
  induction rs generalizing bs with
  | nil => cases ok; exact ⟨[],rfl,trivial⟩
  | cons i rs ih =>
    rw [Verify.mapM_cons] at ok ⊢
    obtain ⟨b,get,rest⟩ := option_bind_some ok
    obtain ⟨_,read,rest⟩ := option_bind_some rest
    cases rest
    obtain ⟨vs,rd,vec⟩ := ih read
    have pair := rel.reg i
    rw [get] at pair
    cases e : r.regs.find? i <;> rw [e] at pair
    · cases pair
    cases pair with
    | some h => rw [rd]; exact ⟨_,rfl,h,vec⟩

section
variable {fs : List Bool} {as bs : List RawVal}

private theorem Values.size (h : Values η fs as bs) :
    fs.length = as.length ∧ as.length = bs.length := by
  induction fs generalizing as bs with
  | nil => cases as <;> cases bs <;> first | exact ⟨rfl,rfl⟩ | cases h
  | cons f fs ih =>
    cases as <;> cases bs <;> try cases h
    rename_i _ tail
    exact ⟨congrArg Nat.succ (ih tail).1,congrArg Nat.succ (ih tail).2⟩

private theorem Values.atIndex (h : Values η fs as bs) (i : Nat) :
    Option.Rel ((atFlag (fs[i]?.getD false)).rel η) as[i]? bs[i]? := by
  induction fs generalizing as bs i with
  | nil => cases as <;> cases bs <;> first | cases h | skip
           all_goals cases i <;> exact .none
  | cons f fs ih =>
    cases as <;> cases bs <;> try cases h
    rename_i hd tail
    cases i with
    | zero => exact .some hd
    | succ i => exact ih tail i

private theorem Values.plain (h : Values η fs as bs) (none : fs.any id = false) :
    Ren.val.seq.rel η as bs ∧ as.map η.mapVal = bs := by
  induction fs generalizing as bs with
  | nil => cases as <;> cases bs <;> first | exact ⟨trivial,rfl⟩ | cases h
  | cons f fs ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at none
    have eq : f = false := none.1
    subst f
    cases as <;> cases bs <;> try cases h
    rename_i hd tail
    obtain ⟨pair,same⟩ := ih tail none.2
    exact ⟨⟨hd,pair⟩,by rw [List.map_cons,same,show η.mapVal _ = _ from hd]⟩

private theorem Values.returned (h : Values η fs as bs) :
    (Ren.returnedVals fs).rel η as bs := by
  unfold Ren.returnedVals
  split
  · exact ⟨h.size.2,h.atIndex⟩
  rename_i off
  exact (h.plain (Bool.eq_false_iff.mpr off)).1

private theorem Values.bind {ds : List VReg}
    (h : Values η (ds.map (flag types t.funcId)) as bs) (rel : Related p types η r t)
    (bound : t.bindVals ds bs = some v) :
    ∃ w, r.bindVals ds as = some w ∧ Related p types η w v ∧ v.tid = t.tid := by
  induction ds generalizing r t v as bs with
  | nil =>
    cases as <;> cases bs <;> try cases h
    cases bound
    exact ⟨_,rfl,rel,rfl⟩
  | cons i ds ih =>
    cases as <;> cases bs <;> try cases h
    rename_i hd tail
    obtain ⟨_,len,rest⟩ := option_bind_some bound
    have eq := Nat.succ.inj (Nat.beq_eq.mp (SoundnessControl.passed len))
    rename_i a as b bs _ 
    obtain ⟨w,ok,post,id⟩ := ih (t := t.set i b) (v := v) tail (rel.set hd) (by
      unfold ThreadState.bindVals
      rw [eq,nat_beq_self]
      exact rest)
    obtain ⟨_,len,rd⟩ := option_bind_some ok
    have asize := Nat.beq_eq.mp (SoundnessControl.passed len)
    refine ⟨w,?_,post,id⟩
    unfold ThreadState.bindVals
    rw [List.length_cons,List.length_cons,asize,nat_beq_self]
    exact rd
end


private theorem transferFlags {fn ft ctx dest rs ks wit out}
    (typed : types.get fn = some ft) (ag : ft.Agrees ctx)
    (ok : Verify.transfer ctx dest rs ks wit = some out) :
    rs.map (flag types fn) = dest.vs.map ValTy.isThreadId := by
  obtain ⟨_,gd,_⟩ := option_bind_some ok
  have args := (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2
  rw [flagsOfArgs typed ag args]
  generalize dest.vs = xs
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,ih]
    cases v <;> rfl

private theorem Related.finish {f as bs} (rel : Related p types η r t)
    (get : p.lookupFunc? t.funcId = some f)
    (vals : Values η (f.retVals.map ValTy.isThreadId) as bs) :
    Related p types η {r with completed := some as} {t with completed := some bs} := by
  refine ⟨?_,rel.2⟩
  intro fn
  dsimp only [Ren.pull]
  rw [rel.fn]
  by_cases eq : t.funcId = fn
  · subst fn
    rw [ite_eq_left rfl,ite_eq_left rfl,get]
    exact .some vals.returned
  rw [ite_eq_right eq,ite_eq_right eq]
  exact .none

private theorem returnCode {ft : FuncTypes} {rs ks wit vs} {h : RawHeap}
    (typed : types.get t.funcId = some ft) (pc : t.expr = .ret rs ks wit)
    (empty : t.hwStack = []) (root : t.callStack = []) (rd : rs.mapM t.regs.find? = some vs) :
    Local.decoder p types limit h t = Local.simple {t with completed := some vs}
      (if t.tid == 0 then some vs else none) := by
  dsimp only [Local.decoder]
  rw [Local.instruction,typed]
  dsimp only [Bind.bind,Option.bind]
  rw [pc]
  dsimp only
  rw [transition,pc]
  dsimp only
  rw [resume,empty,rd,root]
  rw [pc]; cases eq : t.tid == 0 <;> rfl

private theorem rootDecoded {ft : FuncTypes} {rs ks wit vs} {h : RawHeap} {a : ThreadGhost}
    (obs : MainObservable p) (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .ret rs ks wit) (empty : t.hwStack = []) (root : t.callStack = [])
    (rd : rs.mapM t.regs.find? = some vs) :
    Decoded p types (Local.decoder p types limit h) x
      (actorImage x t.tid {t with completed := some vs}
        (if t.tid == 0 then .halted vs else .running)) ⟨t.tid,.ret⟩ t := by
  obtain ⟨_,check⟩ := act.check
  rw [pc,Verify.verifyExpr] at check
  obtain ⟨_,transfer,_⟩ := option_bind_some check
  have flags : rs.map (flag types t.funcId) = a.func.retVals.map ValTy.isThreadId :=
    transferFlags act.ty act.trace.agrees transfer
  refine simpleDecoded rfl ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
    (returnCode act.ty pc empty root rd) rfl ?_
  intro η zero _ r rel
  obtain ⟨as,read,vals⟩ := Related.read rel rd
  rw [flags] at vals
  have fn := Related.fn rel
  have hw := rel.2.2.2.2.1
  have frames := rel.2.2.2.2.2.1
  dsimp only [Ren.pull] at hw frames
  rw [empty] at hw
  rw [root] at frames
  have hw' : r.hwStack = [] := by cases e : r.hwStack <;> rw [e] at hw <;> first | rfl | cases hw
  have root' : r.callStack = [] := by
    cases e : r.callStack <;> rw [e] at frames <;> first | rfl | cases frames
  have body := act.thread.body
  unfold ThreadBodyWf at body
  rw [act.live] at body
  refine ⟨_,_,returnCode (fn.symm ▸ act.ty : types.get r.funcId = some ft)
    ((Related.pc rel).trans pc) hw' root' read,Related.finish rel body.2.1.func vals,?_⟩
  have name : η.tidIso.fwd r.tid = t.tid := rel.2.2.1
  by_cases main : t.tid = 0
  · have main' := η.tidIso.injective ((name.trans main).trans zero.symm)
    rw [main,main']
    have fr := act.frames
    rw [root] at fr
    have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at fr <;> first | rfl | cases fr
    have st := act.ret
    rw [nil,main] at st
    exact congrArg ConcStatus.halted (vals.plain (obs.flags st)).2.symm
  have other : r.tid ≠ 0 := fun eq => main (name.symm.trans ((congrArg _ eq).trans zero))
  rw [show (t.tid == 0) = false from Bool.eq_false_iff.mpr (fun e => main (Nat.beq_eq.mp e)),
    show (r.tid == 0) = false from Bool.eq_false_iff.mpr (fun e => other (Nat.beq_eq.mp e))]
  rfl


private theorem Values.fromReturned (fs : List Bool) {as bs}
    (size : fs.length = bs.length) (h : (Ren.returnedVals fs).rel η as bs) :
    Values η fs as bs := by
  have indexed : as.length = bs.length ∧ ∀ i : Nat,
      Option.Rel ((atFlag (fs[i]?.getD false)).rel η) as[i]? bs[i]? := by
    unfold Ren.returnedVals at h
    split at h
    · exact h
    rename_i none
    have off := Bool.eq_false_iff.mpr none
    clear none
    induction fs generalizing as bs with
    | nil =>
      cases bs <;> try cases size
      cases as <;> try cases h
      exact ⟨rfl,fun _ => .none⟩
    | cons f fs ih =>
      rw [List.any_cons,Bool.or_eq_false_iff] at off
      have zero : f = false := off.1
      subst f
      cases bs <;> try cases size
      cases as <;> try cases h
      rename_i hd tail
      have next := ih (Nat.succ.inj size) tail off.2
      refine ⟨congrArg Nat.succ next.1,?_⟩
      intro i
      cases i with
      | zero => exact .some hd
      | succ i => exact next.2 i
  clear h
  induction fs generalizing as bs with
  | nil =>
    cases bs <;> try cases size
    cases as <;> first | trivial | cases indexed.1
  | cons f fs ih =>
    cases bs <;> try cases size
    cases as <;> try cases indexed.1
    have head := indexed.2 0
    rw [List.getElem?_cons_zero,List.getElem?_cons_zero,List.getElem?_cons_zero] at head
    cases head with
    | some hd => exact ⟨hd,ih (Nat.succ.inj size) ⟨Nat.succ.inj indexed.1,fun i => indexed.2 (i+1)⟩⟩

private theorem Related.results {bs} (rel : Related p types η r t) (done : t.completed = some bs) :
    ∃ as, r.completed = some as ∧ (Ren.returnedVals (resultFlags p t)).rel η as bs := by
  have h := rel.1 t.funcId
  dsimp only [Ren.pull] at h
  rw [ite_eq_left rel.fn,ite_eq_left rfl,done] at h
  cases eq : r.completed <;> rw [eq] at h
  · cases h
  cases h with | some pair => exact ⟨_,rfl,pair⟩

private theorem Related.retire (rel : Related p types η r t) :
    Related p types η {r with joined := true} {t with joined := true} := by
  refine ⟨rel.1,?_,rel.2.2⟩
  have eq := rel.2.1
  dsimp only [Ren.fixed] at eq ⊢
  repeat rw [Prod.mk.injEq] at eq ⊢
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.1,
    eq.2.2.2.2.2.2.1,eq.2.2.2.2.2.2.2.1,rfl⟩

private theorem Related.ticket (rel : Related p types η r t) {i k}
    (id : flag types t.funcId i = true) (get : t.nat i = some k) :
    ∃ j, r.nat i = some j ∧ η.tidIso.fwd j = k := by
  have regs := rel.reg i
  rw [id] at regs
  unfold ThreadState.nat ThreadState.word at get ⊢
  cases e : t.regs.find? i <;> rw [e] at regs get <;> try contradiction
  cases e' : r.regs.find? i <;> rw [e'] at regs
  · cases regs
  cases regs with
  | some h =>
    rename_i b a
    cases b <;> try contradiction
    cases a <;> try cases h
    cases get
    exact ⟨_,rfl,h⟩


private def twoThreads (x : Image) (k l : Nat) (v child : ThreadState) (next : Nat) : Image :=
  ⟨{x.st with threads := (x.st.threads.insert l child).insert k v, nextTid := next},x.labels⟩

private theorem twoCells {a k j next : Nat} {b d : ThreadState}
    (act : Related p types η w v) (ch : Related p types η b d) (id : v.tid = a)
    (eq : η.tidIso.fwd j = k) (ne : k ≠ a) (i : Place) :
    let y := twoThreads x a k v d next
    match if i = .thread j then some ({thread := some b} : Cell) else Local.actor w i with
    | none => y.get (i.atName η) = x.get (i.atName η)
    | some c => ReadsAs p types η y.st y.labels i c := by
  have name : η.tidIso.fwd w.tid = a := Eq.trans act.2.2.1 id
  cases i with
  | block | byte => rfl
  | thread n =>
    dsimp only [twoThreads,Image.get,ReadsAs,Place.atName,readCell,Local.actor]
    by_cases child : n = j
    · subst n
      rw [ite_eq_left rfl]
      dsimp only [ReadsAs,Place.atName,readCell]
      rw [eq,SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_same]
      exact ⟨.some ch,rfl,.none,trivial⟩
    rw [ite_eq_right (fun h => child (Place.thread.inj h))]
    by_cases actor : n = w.tid
    · subst n
      rw [ite_eq_left rfl]
      dsimp only [ReadsAs,Place.atName,readCell]
      rw [name,SortedMap.find?_insert_same]
      exact ⟨.some act,rfl,.none,trivial⟩
    rw [ite_eq_right (fun h => actor (Place.thread.inj h))]
    dsimp only [Image.get,Place.atName,readCell]
    rw [SortedMap.find?_insert_ne _ _ (fun h => actor (η.tidIso.injective (h.trans name.symm))),
      SortedMap.find?_insert_ne _ _ (fun h => child (η.tidIso.injective (h.trans eq.symm)))]

private def joinCmd (t : ThreadState) (k : Nat) (ds : List VReg) (next : Expr) : Command :=
  .ordinary ⟨[.thread k],fun vs i => do
    let child ← (← vs.head?).thread
    if i = .thread k then return {thread := some {child with joined := true}}
    let u ← (t.advance child.curView).bindVals ds (← child.completed)
    Local.actor {u with expr := next} i,fun _ => none⟩

private theorem joinCode {ft : FuncTypes} {i cap ds cs q next k} {h : RawHeap}
    (typed : types.get t.funcId = some ft) (pc : t.expr = .threadJoin i cap ds cs q next)
    (num : t.nat i = some k) :
    Local.decoder p types limit h t = joinCmd t k ds next := by
  dsimp only [Local.decoder]
  rw [Local.instruction,typed,pc]
  dsimp only [Bind.bind,Option.bind]
  rw [Local.joinOp,num]
  rfl

private theorem joinOutput {k ds next child vs} (b : Cell) (hc : b.thread = some child)
    (done : child.completed = some vs) (bound : (t.advance child.curView).bindVals ds vs = some v)
    (a l n i) :
    (joinCmd t k ds next).output a l n [b] i =
      if i = .thread k then some {thread := some {child with joined := true}}
      else Local.actor {v with expr := next} i := by
  dsimp only [joinCmd,Command.output,Bind.bind,Option.bind,List.head?]
  rw [hc]
  dsimp only
  split
  · rfl
  rw [done]
  dsimp only
  rw [bound]

private theorem joinDecoded {ft : FuncTypes} {i cap ds cs q next k child vs} {h : RawHeap}
    (typed : types.get t.funcId = some ft) (pc : t.expr = .threadJoin i cap ds cs q next)
    (id : flag types t.funcId i = true) (num : t.nat i = some k) (ne : k ≠ t.tid)
    (get : x.st.threads.find? k = some child) (done : child.completed = some vs)
    (flags : ds.map (flag types t.funcId) = resultFlags p child)
    (bound : (t.advance child.curView).bindVals ds vs = some v)
    (live : x.st.status = .running) :
    Decoded p types (Local.decoder p types limit h) x
      (twoThreads x t.tid k {v with expr := next} {child with joined := true} x.st.nextTid)
      ⟨t.tid,.join k⟩ t := by
  have here := joinCode (p := p) (h := h) (limit := limit) typed pc num
  have slot : Slot x.st ⟨t.tid,.join k⟩ k := by
    refine .inr ⟨.inr (.head _),?_⟩
    rintro ⟨_,hit,empty⟩
    cases get.symm.trans hit
    cases done.symm.trans empty
  obtain ⟨_,len,_⟩ := option_bind_some bound
  have size := Nat.beq_eq.mp (SoundnessControl.passed len)
  have length : (resultFlags p child).length = vs.length := by
    rw [← flags,List.length_map]; exact size
  have same := Values.fromReturned _ length ((Ren.returnedVals _).refl vs)
  rw [← flags] at same
  obtain ⟨_,_,_,tid⟩ := Values.bind (t := t.advance child.curView) same ((Ren.thread p types).refl _) bound
  change v.tid = t.tid at tid
  apply decoded
  · rw [here]; trivial
  · rw [here]; intro bad; cases bad
  · rw [here]
    intro i mem
    cases List.mem_singleton.mp mem
    exact slot
  · unfold patch
    rw [here]
    intro j b hit
    change (joinCmd t k ds next).output _ _ _ [x.get (.thread k)] j = some b at hit
    rw [joinOutput _ get done bound] at hit
    unfold Local.actor at hit
    split at hit
    · rename_i eq; rw [eq]; exact slot
    split at hit <;> try contradiction
    rename_i eq
    rw [eq]
    exact .inl tid
  · rw [here]; exact ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
  · rw [here]; rfl
  · rw [here]; rfl
  intro η _ _ _ _ r rel cells ops
  obtain ⟨j,rd,eq⟩ := Related.ticket rel id num
  have cmd := joinCode (p := p) (h := h) (limit := limit)
    ((Related.fn rel).symm ▸ typed : types.get r.funcId = some ft) ((Related.pc rel).trans pc) rd
  rw [cmd] at ops
  rw [here,cmd]
  cases cells with
  | nil => cases ops
  | cons b cells =>
    cases cells with
    | cons => exact False.elim ops.2
    | nil =>
      have atChild : Option.Rel ((Ren.thread p types).rel η) b.thread
          (x.st.threads.find? (η.tidIso.fwd j)) := ops.1.1
      rw [eq,get] at atChild
      cases hc : b.thread <;> rw [hc] at atChild
      · cases atChild
      cases atChild with
      | some ch =>
        obtain ⟨as,ready,values⟩ := Related.results ch done
        have matchVals := Values.fromReturned _ length values
        rw [← flags] at matchVals
        obtain ⟨w,ok,post,_⟩ :=
          Values.bind (t := t.advance child.curView) matchVals (Related.advance rel ch.2.2.2.2.2.2.1) bound
        refine ⟨rfl,rfl,live,?_⟩
        intro index
        rw [joinOutput _ hc ready ok]
        exact twoCells (post.next next) (Related.retire ch) tid eq ne index


section
open SoundnessControl
variable {a b : View} {d d' : RegDep a} {e e' : RegDep b}

private theorem Deps.returned (pair : Deps η d e) (rest : Deps η d' e') (ds rs) :
    Deps η (Output.returned d d' ds rs) (Output.returned e e' ds rs) := by
  induction ds generalizing rs d' e' with
  | nil => exact rest
  | cons i ds ih =>
    cases rs with
    | nil => exact rest
    | cons j rs => exact ih (rest.set i (pair.1 j) _ _) rs

private theorem Deps.jump (pair : Deps η d e) (ds rs) :
    Deps η (d.jump ds rs) (e.jump ds rs) := by
  rw [Entry.jump,Entry.jump]
  exact pair.returned (d' := Entry.startDeps d) (e' := Entry.startDeps e) ⟨fun _ _ _ => rfl,pair.2⟩ ds rs

private def born (f : Func) (_rs : List VReg) (t : ThreadState) (vs : List RawVal)
    (k : Nat) : ThreadState :=
  {tid := k,funcId := f.id,expr := f.body,
    regs := Output.writes .empty (f.paramVals.map Prod.fst) vs,
    storeView := .empty, storeBound := View.bot _, curView := t.curView,acqView := t.curView,deps := .empty}

private theorem Related.born {f : Func} {rs : List VReg} {as bs}
    (rel : Related p types η r t) {k j} (id : η.tidIso.fwd j = k)
    (args : Values η ((f.paramVals.map Prod.fst).map (flag types f.id)) as bs) :
    Related p types η (Det.born f rs r as j) (Det.born f rs t bs k) := by
  obtain ⟨eq,len⟩ := args.size
  rw [List.length_map] at eq
  have start : Related p types η {entryThread f with tid := j} {entryThread f with tid := k} := by
    refine ⟨?_,rfl,id,?_,trivial,trivial,?_,?_,?_,?_,trivial⟩
    · intro fn; dsimp only [Ren.pull,entryThread]; split <;> exact .none
    · intro fn i
      dsimp only [Ren.pull,entryThread]
      rw [SortedMap.find?_empty,ite_self]
      exact .none
    all_goals first | (intro _ _ _; rfl) | (intro _ _; rfl)
  obtain ⟨_,read,post,_⟩ := Values.bind args start (Output.bindVals _ (eq.trans len))
  cases (Output.bindVals _ eq).symm.trans read
  exact ⟨post.1,post.2.1,id,post.2.2.2.1,trivial,trivial,rel.2.2.2.2.2.2.1,
    rel.2.2.2.2.2.2.1,fun _ _ => rfl,⟨fun _ _ _ => rfl,trivial⟩⟩

private theorem spawnCode {ft : FuncTypes} {fn rs cs sync hv dst tok σ next tail} {h : RawHeap}
    {f : Func} {vs}
    (typed : types.get t.funcId = some ft)
    (pc : t.expr = .branch (.brSpawn fn rs cs sync hv dst tok σ) (next::tail))
    (lookup : p.lookupFunc? fn = some f) (rd : rs.mapM t.regs.find? = some vs)
    (len : (f.paramVals.map Prod.fst).length = vs.length) :
    Local.decoder p types limit h t = .spawn (fun k => {t with expr := next}.number dst k)
      (born f rs t vs) := by
  dsimp only [Local.decoder]
  rw [Local.instruction,typed,pc]
  dsimp only [Bind.bind,Option.bind]
  rw [Local.spawnOp,lookup,rd]
  dsimp only [Bind.bind,Option.bind]
  rw [startThread,Output.bindVals _ len]
  rfl
end


private theorem spawnDecoded {ft : FuncTypes} {fn rs cs sync hv dst tok σ next tail} {h : RawHeap}
    {f : Func} {vs}
    (typed : types.get t.funcId = some ft)
    (pc : t.expr = .branch (.brSpawn fn rs cs sync hv dst tok σ) (next::tail))
    (lookup : p.lookupFunc? fn = some f) (rd : rs.mapM t.regs.find? = some vs)
    (len : (f.paramVals.map Prod.fst).length = vs.length)
    (args : rs.map (flag types t.funcId) = (f.paramVals.map Prod.fst).map (flag types f.id))
    (ticket : flag types t.funcId dst = true) (live : x.st.status = .running)
    (old : Old p types x.st t) (lt : t.tid < x.st.nextTid) (fit : x.st.nextTid < p.wordWidth.maxAddr)
    (fresh : x.st.threads.find? x.st.nextTid = none) :
    Decoded p types (Local.decoder p types limit h) x
      (twoThreads x t.tid x.st.nextTid ({t with expr := next}.number dst x.st.nextTid)
        (born f rs t vs x.st.nextTid) (x.st.nextTid+1)) ⟨t.tid,.spawn x.st.nextTid⟩ t := by
  have here := spawnCode (limit := limit) (h := h) typed pc lookup rd len
  have transfer {η : Naming} {r : ThreadState} (rel : Related p types η r t) :
      ∃ zs, rs.mapM r.regs.find? = some zs ∧
        Values η ((f.paramVals.map Prod.fst).map (flag types f.id)) zs vs := by
    rw [← args]; exact rel.read rd
  apply decoded
  · rw [here]
    refine ⟨{t with expr := next,deps := t.deps.erase dst},born f rs t vs 0,dst,?_,?_,
      ticket,fun _ => rfl,fun _ => rfl⟩
    · intro η l k
      have pair : Related p types η t t := old η l k
      exact (pair.next next).withDeps (pair.deps.erase dst)
    intro η l k
    have pair : Related p types η t t := old η l k
    obtain ⟨_,read,vals⟩ := transfer pair
    cases rd.symm.trans read
    exact pair.born (k 0 (Nat.zero_lt_of_lt lt)) vals
  · exact fun _ => fit
  · rw [here]; intro _ bad; cases bad
  · unfold patch
    rw [here]
    intro i b hit
    dsimp only [Command.output] at hit
    split at hit
    · rename_i eq; rw [eq]; exact .inl rfl
    split at hit <;> try contradiction
    rename_i eq
    rw [eq]
    refine .inr ⟨.inl (.head _),?_⟩
    rintro ⟨_,get,_⟩
    cases fresh.symm.trans get
  · rw [here]; rfl
  · rw [here]; rfl
  · rw [here]; rfl
  intro η _ _ _ fixed r rel cells _
  obtain ⟨zs,read,vals⟩ := transfer rel
  have size := vals.size.1
  rw [List.length_map] at size
  have cmd := spawnCode (limit := limit) (h := h)
    ((Related.fn rel).symm ▸ typed : types.get r.funcId = some ft)
    ((Related.pc rel).trans pc) lookup read size
  rw [here] at fixed
  have keep := fixed rfl
  have inv := η.tidIso.left_inv x.st.nextTid
  rw [keep] at inv
  have n : η.tidIso.fwd r.tid = t.tid := rel.2.2.1
  have neq : x.st.nextTid ≠ r.tid := fun eq =>
    (Nat.ne_of_lt lt) (n.symm.trans ((congrArg _ eq.symm).trans keep))
  have parent : Related p types η ({r with expr := next}.number dst x.st.nextTid)
      ({t with expr := next}.number dst x.st.nextTid) := by
    apply Related.set (Related.next rel next)
    dsimp only
    rw [ticket]
    change η.tidIso.fwd (UInt64.ofNat x.st.nextTid).toNat = (UInt64.ofNat x.st.nextTid).toNat
    rw [show (UInt64.ofNat x.st.nextTid).toNat = x.st.nextTid from UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le fit p.wordWidth.maxAddr_le_u64)]
    exact keep
  have child := Related.born (rs := rs) rel keep vals
  rw [cmd,here]
  refine ⟨rfl,rfl,live,?_⟩
  intro i
  have pair := twoCells (x := x) (next := x.st.nextTid+1) parent child
    (show ThreadState.tid ({t with expr := next}.number dst x.st.nextTid) = t.tid from rfl)
    keep (Nat.ne_of_gt lt) i
  rw [inv]
  dsimp only [Command.output]
  unfold Local.actor at pair
  by_cases eq : i = .thread x.st.nextTid
  · subst i
    rw [ite_eq_right (fun h => neq (Place.thread.inj h)),ite_eq_left rfl]
    rw [ite_eq_left rfl] at pair
    exact pair
  rw [ite_eq_right eq] at pair ⊢
  exact pair


section
open Verify
variable {fn : Nat} {ctx out : Ctx}

private def Marked (types : ProgTypes) (fn : FuncId) (x : Ctx) :=
  ∀ i v, x.val i = some v → flag types fn i = v.isThreadId

private theorem Marked.back (ok : Marked types fn out) (eq : out.vs = ctx.vs) :
    Marked types fn ctx := by
  intro i v h
  apply ok
  rw [Ctx.val,eq]
  exact h

private theorem Marked.bind {i v} (ok : Marked types fn out) (edge : ctx.bindV i v = some out) :
    Marked types fn ctx ∧ flag types fn i = v.isThreadId := by
  refine ⟨?_,ok _ _ (Ctx.bindV_val_same edge)⟩
  intro j u get
  have ne : j ≠ i := by
    intro eq
    subst j
    rw [Ctx.val,(Ctx.bindV_inv edge).1,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (Nat.le_refl _)] at get
    cases get
  exact ok _ _ ((Ctx.bindV_val_ne edge ne).trans get)

private theorem Marked.ports {vs : ValPorts} (ok : Marked types fn out)
    (edge : vs.foldlM (fun z (i,t) => z.bindV i t) ctx = some out) :
    Marked types fn ctx ∧
      (vs.map Prod.fst).map (flag types fn) = (vs.map Prod.snd).map ValTy.isThreadId := by
  induction vs generalizing ctx with
  | nil => cases edge; exact ⟨ok,rfl⟩
  | cons kv vs ih =>
    obtain ⟨i,v⟩ := kv
    rw [List.foldlM_cons] at edge
    obtain ⟨_,bind,rest⟩ := option_bind_some edge
    obtain ⟨pre,tail⟩ := ih rest
    obtain ⟨init,head⟩ := pre.bind bind
    exact ⟨init,congr (congrArg List.cons head) tail⟩

private theorem Marked.caps {cs : CapPorts} (ok : Marked types fn out)
    (edge : cs.foldlM (fun z (i,t) => z.bindC i t) ctx = some out) :
    Marked types fn ctx := by
  induction cs generalizing ctx with
  | nil => cases edge; exact ok
  | cons kv cs ih =>
    obtain ⟨i,v⟩ := kv
    rw [List.foldlM_cons] at edge
    obtain ⟨_,bind,rest⟩ := option_bind_some edge
    exact (ih rest).back (Ctx.bindC_inv bind).2.2.1

private theorem Marked.params {vs cs q tc tp} (ok : Marked types fn out)
    (edge : bindPorts env ctx vs cs q tc tp = some out) :
    (vs.map Prod.fst).map (flag types fn) = (vs.map Prod.snd).map ValTy.isThreadId := by
  iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨_,set,edge⟩ := option_bind_some edge
  exact ((ok.caps edge).ports set).2

private theorem parameterFlags {f : Func} (idx : index p = some env)
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (lookup : p.lookupFunc? fn = some f) :
    (f.paramVals.map Prod.fst).map (flag types f.id) =
      (f.paramVals.map Prod.snd).map ValTy.isThreadId := by
  obtain ⟨_,_,typed,⟨_,_,_,ports,top⟩,ag,_⟩ :=
    verifyProg_entry_agrees ver col idx (List.mem_of_find?_eq_some lookup)
  have ok : Marked types f.id _ := fun _ _ get => flagAt typed ag get
  exact (ok.back (Ctx.bindC_inv top).2.2.1).params ports

private theorem moveVals {ks : List Nat}
    (run : ks.foldlM (fun z i => do return (← z.take i).2) ctx = some out) : out.vs = ctx.vs := by
  induction ks generalizing ctx with
  | nil => cases run; rfl
  | cons k ks ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,edge,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,take,edge⟩ := option_bind_some edge
    cases edge
    exact (ih run).trans (Ctx.take_preserves_vs take)

private theorem spawnFlags {ft : FuncTypes} {fn rs cs sync hv dst tok σ arms} {a : ThreadGhost}
    (act : SoundnessControl.Active p types s c t env g a ft)
    (pc : t.expr = .branch (.brSpawn fn rs cs sync hv dst tok σ) arms) :
    flag types t.funcId dst = true ∧ ∃ f, p.lookupFunc? fn = some f ∧
      rs.map (flag types t.funcId) = (f.paramVals.map Prod.fst).map (flag types f.id) := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
  have narrow := run
  obtain ⟨_,spawn,eq⟩ := option_bind_some run
  cases eq
  obtain ⟨sig,ch,tail⟩ := option_bind_some spawn
  iterate 2 obtain ⟨_,_,tail⟩ := option_bind_some tail
  obtain ⟨_,args,tail⟩ := option_bind_some tail
  obtain ⟨_,_,eq⟩ := option_bind_some tail
  cases eq
  obtain ⟨f,look,_,eq,_⟩ := SoundnessBranch.Spawn.child act ch
  subst sig
  obtain ⟨w,y,_,_,sel⟩ := SoundnessControl.Checkpoint.selected (n := 0)
    (a := SoundnessBranch.Spawn.success fn hv dst tok cs σ) trace narrow rfl
  obtain ⟨z,_,moves,vals,_⟩ := activate_inv sel.edge
  have size := moveVals moves
  have blank := sel.space.1.2 dst (.head _)
  have get : y.val dst = some (.threadId hv) := by
    rw [Ctx.val,vals]
    change (z.vs.setIfInBounds dst (some (.threadId hv))).getD dst none = _
    rw [size,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,
      ite_eq_left rfl,ite_eq_left ((Array.getElem?_eq_some_iff.mp blank).elim (fun h _ => h))]
    rfl
  refine ⟨flagAt act.ty sel.trace.agrees get,f,look,?_⟩
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (SoundnessControl.passed args)).1).1
  rw [flagsOfArgs act.ty trace.agrees ok,parameterFlags act.idx act.wf.verified act.wf.collected look]
  exact SoundnessControl.Tail.ids _ σ
end


private def Interprets (p : Prog) (types : ProgTypes) (limit : Nat) (h : RawHeap)
    (x : Image) (t : ThreadState) (ch : Change) : Prop :=
  Decoded p types (Local.decoder p types limit h) x
    ⟨SoundnessControl.install ch.1 t.tid ch.2.1,
      update (Local.writer p types) x.labels t ch.2.2⟩ ⟨t.tid,ch.2.2⟩ t

section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem interpretSpawn {fn rs cs sync hv dst tok σ arms}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .branch (.brSpawn fn rs cs sync hv dst tok σ) arms)
    (en : Enabled p x.st c) (support : Supported p types x)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨ticket,f,look,flags⟩ := spawnFlags act pc
  have fit := en.2.2 _ act.get
  rw [AllocFit,pc] at fit
  change x.st.nextTid < p.wordWidth.maxAddr at fit
  have fresh : x.st.threads.find? x.st.nextTid = none := by
    cases hit : x.st.threads.find? x.st.nextTid with
    | none => rfl
    | some child =>
      have atK := act.valid.threads _ (packLogExt_refl _) x.st.nextTid
      unfold ConcGhost.ThreadAt at atK
      rw [hit] at atK
      cases eq : g.threads.find? x.st.nextTid <;> rw [eq] at atK <;> cases atK
      rename_i pair
      exact False.elim (Nat.lt_irrefl _ pair.2.1)
  have no : ¬ (!c.spawnSuccess || decide (x.st.nextTid ≥ p.wordWidth.maxAddr)) = true := by
    rw [en.1.2.2,decide_eq_false (Nat.not_le_of_lt fit)]
    intro bad; cases bad
  rw [transition,pc] at tr
  obtain ⟨⟨j,s',u,b⟩,narrow,tr⟩ := option_bind_some tr
  rw [Conc.narrow,ite_eq_right no] at narrow
  obtain ⟨_,spawn,eq⟩ := option_bind_some narrow
  rw [Conc.spawn,look] at spawn
  obtain ⟨_,ok,spawn⟩ := option_bind_some spawn
  cases ok
  obtain ⟨vs,rd,spawn⟩ := option_bind_some spawn
  obtain ⟨child,start,spawn⟩ := option_bind_some spawn
  obtain ⟨_,len,_⟩ := option_bind_some start
  have size := Nat.beq_eq.mp (SoundnessControl.passed len)
  rw [startThread,SoundnessControl.Output.bindVals _ size] at start
  cases start
  cases spawn
  cases eq
  obtain ⟨_,arm,tr⟩ := option_bind_some tr
  cases arms <;> try cases arm
  cases tr
  exact spawnDecoded act.ty pc look rd size flags ticket en.2.1.1
    (support.actor act.get act.bound) (act.tid.symm ▸ act.bound) fit fresh

private theorem interpretPure {op rs d next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (safe : Safe t.expr) (pc : t.expr = .step (.pure op rs d) next)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  obtain ⟨_,val,tr⟩ := option_bind_some tr
  cases tr
  exact pureDecoded act.ty pc act.trace safe act.choice.1 val

private theorem interpretRoot {rs ks wit} (obs : MainObservable p)
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .ret rs ks wit) (root : t.callStack = [])
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨empty,_,_,rd,_⟩ := SoundnessControl.Transfer.satisfiesAt act pc
  rw [transition,pc] at tr
  change resume p.wordWidth _ _ _ = _ at tr
  rw [resume,empty,rd,root] at tr
  cases tr
  have eq := rootDecoded (h := h) (limit := limit) obs act pc empty root rd
  unfold Interprets
  dsimp only [SoundnessControl.install]
  rw [empty,root] at eq
  exact eq

private def Compatible (p : Prog) (types : ProgTypes) (t : ThreadState) (s : ConcState)
    (i : Nat) (ds : List VReg) :=
  ∀ k child, t.nat i = some k → s.threads.find? k = some child →
    child.completed ≠ none → ds.map (flag types t.funcId) = resultFlags p child



private theorem Marked.binds {fn ctx out ds vs} (ok : Marked types fn out)
    (edge : Verify.Ctx.bindVs ctx ds vs = some out) :
    ds.map (flag types fn) = vs.map ValTy.isThreadId := by
  obtain ⟨_,gd,run⟩ := option_bind_some edge
  have len := Nat.beq_eq.mp (SoundnessControl.passed gd)
  have eq := (ok.ports run).2
  rw [List.map_fst_zip (Nat.le_of_eq len),List.map_snd_zip (Nat.le_of_eq len.symm)] at eq
  exact eq

private theorem Marked.outputs {fn ctx out sig ds cs σ q} (ok : Marked types fn out)
    (edge : Verify.outputs ctx sig ds cs σ q = some out) :
    ds.map (flag types fn) = sig.retVals.map ValTy.isThreadId := by
  iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨_,vs,edge⟩ := option_bind_some edge
  iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
  exact ((ok.caps edge).binds vs).trans (SoundnessControl.Tail.ids ..)

private theorem compatibleJoin {i cap ds cs q next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .threadJoin i cap ds cs q next) (finished : Finished p x.st g) :
    Compatible p types t x.st i ds := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,_,_,_,take,ty,ch,outs,agree,_⟩ := trace.threadJoin_inv
  obtain ⟨_,_,_,_,done,_,rd,_,vals,_⟩ := SoundnessControl.Join.identify act pc take ty ch
  intro k child num get complete
  cases rd.symm.trans num
  cases done.get.symm.trans get
  rw [finished _ _ _ done.get done.ghost complete done.unjoined,vals]
  exact Marked.outputs (fun _ _ look => flagAt act.ty agree look) outs

private theorem interpretJoin {i cap ds cs q next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .threadJoin i cap ds cs q next)
    (finished : Finished p x.st g)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,_,_,_,take,ty,_⟩ := trace.threadJoin_inv
  have value := of_decide_eq_true ty
  unfold Verify.Ctx.val at value
  rw [Verify.Ctx.take_preserves_vs take] at value
  have id := flagAt act.ty trace.agrees value
  rw [transition,pc] at tr
  obtain ⟨k,num,tr⟩ := option_bind_some tr
  obtain ⟨child,get,tr⟩ := option_bind_some tr
  obtain ⟨_,gd,tr⟩ := option_bind_some tr
  obtain ⟨vs,done,tr⟩ := option_bind_some tr
  obtain ⟨u,bound,tr⟩ := option_bind_some tr
  cases tr
  have ne : k ≠ t.tid := by
    have neq := (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2
    intro eq
    rw [eq] at neq
    change (!(t.tid == t.tid)) = true at neq
    rw [nat_beq_self] at neq; cases neq
  exact joinDecoded act.ty pc id num ne get done
    (compatibleJoin act pc finished k child num get (by rw [done]; intro bad; cases bad)) bound act.choice.1
end


private theorem byTransition (closed : DetClosed p limit) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env)
    (ok : ∀ {x c t g a ft z v e}, DetWalkInv p types limit s env x →
      Enabled p x.st c → SoundnessControl.Active p types x.st c t env g a ft →
      Prov.ProvInv p types env x.st g x.labels.1 x.labels.2 → Finished p x.st g →
      transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e) →
      Interprets p types limit s.heap.raw x t (z,v,e)) : Decodes p types limit s env := by
  intro x c t u ev inv en hit step
  obtain ⟨g,valid,prov,_,_,finished⟩ := inv.running en.2.1.1
  obtain ⟨a,ft,act⟩ := SoundnessControl.selectGiven (inv.wf closed col) en.2.1 hit idx valid
  cases tr : transition p ft zeroMmio noExtern limit x.st t c with
  | none =>
    unfold Run stepConc at step
    rw [en.2.1.1,hit] at step
    dsimp only at step
    split at step <;> try contradiction
    rw [act.ty] at step
    dsimp only at step
    rw [tr] at step; contradiction
  | some ch =>
    obtain ⟨z,v,e⟩ := ch
    cases step.symm.trans (act.run tr)
    have result := ok inv en act prov finished tr
    unfold Interprets at result
    rw [act.tid] at result
    exact result

private theorem Related.moves {ds rs} (rel : Related p types η r t)
    (flags : List.map (flag types t.funcId) ds = rs.map (flag types t.funcId))
    (ok : t.moves ds rs = some v) :
    ∃ w, r.moves ds rs = some w ∧ Related p types η w v ∧ v.tid = t.tid := by
  let write (t : ThreadState) (a : RegEnv) (dr : Nat × Nat) := do
    return a.insert dr.1 (← t.regs.find? dr.2)
  let dep (t : ThreadState) (d : RegDep t.acqView) (dr : Nat × Nat) :=
    d.set dr.1 (t.deps.get dr.2) (t.deps.get_le dr.2)
  have loop (xs ys : List VReg) (matchFlags : xs.map (flag types t.funcId) =
        ys.map (flag types t.funcId)) (a b : RegEnv) (d : RegDep r.acqView) (e : RegDep t.acqView)
      (pair : Related p types η {r with regs := a,deps := d} {t with regs := b,deps := e})
      (out : RegEnv) (run : (xs.zip ys).foldlM (write t) b = some out) :
      ∃ other, (xs.zip ys).foldlM (write r) a = some other ∧
        Related p types η {r with regs := other,deps := (xs.zip ys).foldl (dep r) d}
          {t with regs := out,deps := (xs.zip ys).foldl (dep t) e} := by
    induction xs generalizing a b d e ys with
    | nil => cases run; exact ⟨_,rfl,pair⟩
    | cons i xs ih =>
      cases ys with
      | nil => cases run; exact ⟨_,rfl,pair⟩
      | cons j ys =>
        rw [List.zip_cons_cons,List.foldlM_cons] at run ⊢
        obtain ⟨_,step,run⟩ := option_bind_some run
        obtain ⟨y,get,step⟩ := option_bind_some step
        cases step
        obtain ⟨head,tail⟩ := List.cons.inj matchFlags
        have src := rel.reg j
        rw [← head,get] at src
        cases read : r.regs.find? j <;> rw [read] at src
        · cases src
        cases src with
        | some h =>
          have next := (pair.bind (i := i) h).withDeps (pair.deps.set i (rel.deps.1 j) (r.deps.get_le j) (t.deps.get_le j))
          unfold write
          try dsimp only
          rw [read]
          exact ih _ tail _ _ _ _ next run
  obtain ⟨_,len,rest⟩ := option_bind_some ok
  obtain ⟨_,run,rest⟩ := option_bind_some rest
  cases rest
  obtain ⟨_,read,post⟩ := loop ds rs flags r.regs t.regs r.deps t.deps rel _ run
  refine ⟨_,?_,post,rfl⟩
  unfold ThreadState.moves
  rw [len]
  change ((ds.zip rs).foldlM (write r) r.regs >>= _) = _
  rw [read]
  rfl

private theorem Related.control (rel : Related p types η r t) :
    r.frameId = t.frameId ∧ r.nextFrameId = t.nextFrameId ∧ r.joins = t.joins ∧
    r.joinLoops = t.joinLoops ∧ r.loopTarget = t.loopTarget ∧ r.stackUsed = t.stackUsed ∧
    r.joined = t.joined := by
  have eq := rel.2.1
  dsimp only [Ren.fixed] at eq
  repeat rw [Prod.mk.injEq] at eq
  exact ⟨eq.2.1,eq.2.2.1,eq.2.2.2.2⟩

private theorem Related.loop (rel : Related p types η r t) (target) :
    Related p types η {r with loopTarget := target} {t with loopTarget := target} := by
  refine ⟨rel.1,?_,rel.2.2⟩
  obtain ⟨a,b,c,d,_,e,f⟩ := rel.control
  dsimp only [Ren.fixed]
  rw [rel.fn,a,b,rel.pc,c,d,e,f]


private def isolated (h : RawHeap) : ConcState :=
  {heap := {raw := isolatedHeap h},threads := .empty,nextAddr := 1}

private def Plain (e : Expr) : Prop :=
  match e with
  | .call (.closure _) .. | .tailCall (.closure _) ..
  | .branch (.brSpawn ..) _ | .branch (.brAllocCell ..) _ | .branch (.brMatch ..) _
  | .threadJoin .. => False
  | .step (.mem op) _ => match op with
    | .pushStack .. | .popStack .. | .freeCell .. | .load .. | .take .. | .put .. | .store ..
    | .putTag .. => False
    | _ => True
  | _ => True

private theorem plainCode {ft : FuncTypes} {h : RawHeap} {a}
    (typed : types.get t.funcId = some ft) (plain : Plain t.expr)
    (ok : transition p ft zeroMmio noExtern limit (isolated h) t {tid := t.tid} =
      some (isolated h,v,a)) : Local.decoder p types limit h t = Local.simple v := by
  dsimp only [Local.decoder]
  rw [Local.instruction,typed]
  dsimp only [Bind.bind,Option.bind]
  unfold isolated isolatedHeap at ok
  split <;> try (rename_i pc; rw [pc] at plain; cases plain)
  rw [ok]
  rfl

private theorem plainDecoded {ft : FuncTypes} {h : RawHeap} {a}
    (typed : types.get t.funcId = some ft) (plain : Plain t.expr)
    (live : x.st.status = .running) (id : v.tid = t.tid)
    (kind : (Local.simple v).Kind x.st a) (ed : edit (Local.writer p types) t a = .keep)
    (transfer : ∀ η : Naming, η.tidIso.fwd 0 = 0 →
      (∀ i, i < h.nextLoc → η.locIso.fwd i = i) →
      ∀ r, Related p types η r t →
      ∃ w, transition p ft zeroMmio noExtern limit (isolated h) r {tid := r.tid} =
        some (isolated h,w,a) ∧ Related p types η w v) :
    Interprets p types limit h x t (x.st,v,a) := by
  unfold Interprets
  dsimp only [update]
  rw [ed]
  obtain ⟨w,ok,post⟩ := transfer .id rfl (fun _ _ => rfl) t ((Ren.thread p types).refl _)
  refine simpleDecoded (v := v) (x := x) (t := t) (stop := none) (status := x.st.status)
    id kind (plainCode typed plain ok) post.2.2.1 ?_
  intro η zero static r rel
  obtain ⟨w,run,same⟩ := transfer η zero static r rel
  exact ⟨_,none,plainCode ((Related.fn rel).symm ▸ typed : types.get r.funcId = some ft)
    ((Related.pc rel).symm ▸ plain) run,same,live⟩


section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem targetFlags {f base port target ctx}
    (typed : types.get t.funcId = some ft)
    (tb : TargetBody env f ft base port target ctx) :
    target.1.map (flag types t.funcId) = port.vs.map ValTy.isThreadId := by
  obtain ⟨vs,vals,dsts,seen,_,_,trace,_⟩ := tb
  rw [dsts,vals]
  clear dsts vals
  induction vs with
  | nil => rfl
  | cons kv vs ih =>
    obtain ⟨i,u⟩ := kv
    exact congr (congrArg List.cons (flagAt typed trace.agrees (seen i u (.head _))))
      (ih (fun _ _ m => seen _ _ (.tail _ m)))

private theorem interpretJump {target : JoinTarget} {rs loop}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (plain : Plain t.expr)
    (flags : target.1.map (flag types t.funcId) = rs.map (flag types t.funcId))
    (tr : jump x.st {t with loopTarget := loop} target rs = some (z,v,e))
    (again : ∀ {η r}, Related p types η r t →
      transition p ft zeroMmio noExtern limit (isolated h) r {tid := r.tid} =
      jump (isolated h) {r with loopTarget := loop} target rs) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨u,move,tr⟩ := option_bind_some tr
  cases tr
  have tid : u.tid = t.tid := by
    obtain ⟨_,_,_,tid⟩ := (Related.moves ((Ren.thread p types).refl
      {t with loopTarget := loop}) flags move)
    exact tid
  refine plainDecoded act.ty plain act.choice.1 tid
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  obtain ⟨w,ok,post,_⟩ := (rel.loop loop).moves flags move
  refine ⟨_,?_,post.next target.2⟩
  rw [again rel,jump,ok]
  rfl

private theorem interpretJmp {j rs ks wit}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .jmp j rs ks wit)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨_,run⟩ := act.check
  rw [pc,Verify.verifyExpr] at run
  obtain ⟨port,hit,done⟩ := option_bind_some run
  obtain ⟨_,transfer,_⟩ := option_bind_some done
  obtain ⟨target,saved,_,_,_,get,loop,tb,_⟩ := act.ctrl.lookupJoin hit
  have flags := (targetFlags act.ty tb).trans (transferFlags act.ty act.trace.agrees transfer).symm
  rw [transition,pc] at tr
  dsimp only at tr
  rw [loop,get,← pc] at tr
  refine interpretJump (loop := saved) act (by rw [pc]; trivial) flags tr ?_
  intro η r rel
  rw [transition,rel.pc,pc]
  dsimp only
  rw [rel.control.2.2.1,rel.control.2.2.2.1,loop,get,← pc,← rel.pc]
  rfl

private theorem interpretCont {rs ks wit}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .contLoop rs ks wit)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨_,run⟩ := act.check
  rw [pc,Verify.verifyExpr] at run
  obtain ⟨port,hit,done⟩ := option_bind_some run
  obtain ⟨_,transfer,_⟩ := option_bind_some done
  obtain ⟨target,_,_,_,get,tb,_⟩ := act.ctrl.lookupLoop hit
  have flags := (targetFlags act.ty tb).trans (transferFlags act.ty act.trace.agrees transfer).symm
  rw [transition,pc] at tr
  dsimp only at tr
  rw [get] at tr
  refine interpretJump (loop := t.loopTarget) act (by rw [pc]; trivial) flags tr ?_
  intro η r rel
  rw [transition,rel.pc,pc]
  dsimp only
  rw [← rel.control.2.2.2.2.1]
  conv => lhs; rw [rel.control.2.2.2.2.1,get]
  rw [← pc,← rel.pc]
  rfl

private theorem interpretLoop {rs ks wit ps cs q body}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .loop rs ks wit ps cs q body)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,done,bind,ag,_⟩ := trace.loop_inv
  obtain ⟨_,transfer,_⟩ := option_bind_some done
  have flags := (Marked.params (fun _ _ get => flagAt act.ty ag get) bind).trans
    (transferFlags act.ty trace.agrees transfer).symm
  rw [transition,pc] at tr
  dsimp only at tr
  rw [← pc] at tr
  refine interpretJump (target := (ps.map Prod.fst,body)) (loop := some (ps.map Prod.fst,body))
    act (by rw [pc]; trivial) flags tr ?_
  intro η r rel
  rw [transition,rel.pc,pc]

private theorem interpretJp {j vs cs q body cont}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .jp j vs cs q body cont)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  cases tr
  refine plainDecoded act.ty (by rw [pc]; trivial) act.choice.1 rfl
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  rw [transition,rel.pc,pc]
  refine ⟨_,rfl,rel.1,?_,rel.2.2⟩
  obtain ⟨a,b,c,d,e,f,g⟩ := rel.control
  dsimp only [Ren.fixed]
  rw [rel.fn,a,b,c,d,e,f,g]
end


section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private def entered (t : ThreadState) (f : Func) (rs : List VReg) (vs : List RawVal) :=
  {born f rs t vs t.tid with
    acqView := t.acqView, deps := t.deps.jump (f.paramVals.map Prod.fst) rs,
    frameId := t.nextFrameId,nextFrameId := t.nextFrameId+1,
    callStack := t.callStack,stackUsed := t.stackUsed,relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}

private def frame (t : ThreadState) (ds : List VReg) (next : Expr) : ConcFrame :=
  ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,t.loopTarget,t.hwStack,ds,next⟩

private theorem Related.enter {fn rs ks σ sig fs ctx u} {heap heap' : ViewHeap}
    (act : SoundnessControl.Active p types s c t env g a ft)
    (resolve : Verify.resolve env a.ctx σ (.direct fn) = some (sig,fs))
    (input : Verify.inputs a.ctx sig rs ks σ = some ctx)
    (run : Conc.enter p heap t (.direct fn) rs = some u) (rel : Related p types η r t) :
    u.tid = t.tid ∧ ∃ w, Conc.enter p heap' r (.direct fn) rs = some w ∧ Related p types η w u := by
  obtain ⟨f,get,resolve⟩ := option_bind_some resolve
  cases resolve
  have look := (Verify.index_functions act.idx _).symm.trans get
  obtain ⟨_,gd,_⟩ := option_bind_some input
  have args := (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2
  have same := (flagsOfArgs act.ty act.trace.agrees args).trans (SoundnessControl.Tail.ids ..)
  have flags := same.trans (parameterFlags act.idx act.wf.verified act.wf.collected look).symm
  unfold Conc.enter at run ⊢
  dsimp only [Bind.bind,Option.bind] at run ⊢
  rw [look] at run ⊢
  dsimp only at run ⊢
  obtain ⟨vs,rd,run⟩ := option_bind_some run
  obtain ⟨_,start,run⟩ := option_bind_some run
  obtain ⟨_,len,_⟩ := option_bind_some start
  have size := Nat.beq_eq.mp (SoundnessControl.passed len)
  rw [startThread,SoundnessControl.Output.bindVals _ size] at start
  cases start; cases run
  obtain ⟨as,read,vals⟩ := rel.read rd
  rw [flags] at vals
  have l := vals.size.1
  rw [List.length_map] at l
  have birth := rel.born (rs := rs) (show η.tidIso.fwd r.tid = t.tid from rel.2.2.1) vals
  refine ⟨rfl,entered r f rs as,?_,birth.1,?_,birth.2.2.1,birth.2.2.2.1,trivial,
    rel.2.2.2.2.2.1,rel.2.2.2.2.2.2.1,rel.2.2.2.2.2.2.2.1,rel.2.2.2.2.2.2.2.2.1,
    rel.deps.jump _ _⟩
  · rw [read]
    dsimp only
    rw [startThread,SoundnessControl.Output.bindVals _ l]
    rfl
  dsimp only [Ren.fixed,entered,born]
  rw [rel.control.2.1,rel.control.2.2.2.2.2.1]
  rfl

private theorem Related.frame (rel : Related p types η r t) (ds next) :
    (Ren.frame types).rel η (Det.frame r ds next) (Det.frame t ds next) := by
  refine ⟨?_,rel.2.2.2.1,rel.2.2.2.2.1,rel.2.2.2.2.2.2.2.1,rel.deps⟩
  obtain ⟨a,_,c,d,e,_⟩ := rel.control
  dsimp only [Ren.fixed,Det.frame]
  rw [rel.fn,a,c,d,e]
end


section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private def suspended (ww : WordWidth) (t u : ThreadState) (ds : List VReg) (next : Expr) :=
  {u with callStack := frame t ds next :: t.callStack,stackUsed := t.stackUsed + callFrameOverhead ww}

private theorem Related.push (rel : Related p types η r t) (post : Related p types η w v)
    (ds next) : Related p types η (suspended p.wordWidth r w ds next) (suspended p.wordWidth t v ds next) := by
  refine ⟨post.1,?_,post.2.2.1,post.2.2.2.1,post.2.2.2.2.1,
    ⟨rel.frame ds next,rel.2.2.2.2.2.1⟩,post.2.2.2.2.2.2⟩
  obtain ⟨i,j,k,l,m,_,n⟩ := post.control
  dsimp only [Ren.fixed,suspended]
  rw [post.fn,post.pc,i,j,k,l,m,n,rel.control.2.2.2.2.2.1]

private theorem interpretCall {fn rs ks ds es σ q next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .call (.direct fn) rs ks ds es σ q next)
    (clean : e ≠ .stackOverflow)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,caller,_⟩ := trace.call_inv
  obtain ⟨⟨sig,fs⟩,resolve,caller⟩ := option_bind_some caller
  obtain ⟨_,input,_⟩ := option_bind_some caller
  rw [transition,pc] at tr
  change call p noExtern limit x.st t (.direct fn) rs ds next = _ at tr
  rw [call] at tr
  dsimp only at tr
  split at tr
  · cases tr; exact (clean rfl).elim
  rename_i size
  obtain ⟨u,run,tr⟩ := option_bind_some tr
  cases tr
  have id := (Related.enter (heap' := x.st.heap) act resolve input run
    ((Ren.thread p types).refl t)).1
  refine plainDecoded act.ty (by rw [pc]; trivial) act.choice.1 id
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  obtain ⟨_,w,entered,post⟩ := Related.enter (heap' := (isolated h).heap) act resolve input run rel
  refine ⟨_,?_,rel.push post ds next⟩
  rw [transition,rel.pc,pc]
  change call p noExtern limit (isolated h) r (.direct fn) rs ds next = _
  rw [call]
  dsimp only
  rw [entered,rel.control.2.2.2.2.2.1,ite_eq_right size,← rel.control.2.2.2.2.2.1]
  rfl
  all_goals intro _ bad; cases bad

private theorem interpretTail {fn rs ks σ wit}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .tailCall (.direct fn) rs ks σ wit)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨_,check⟩ := act.check
  rw [pc,Verify.verifyExpr] at check
  obtain ⟨⟨sig,fs⟩,resolve,check⟩ := option_bind_some check
  iterate 2 obtain ⟨_,_,check⟩ := option_bind_some check
  obtain ⟨_,input,_⟩ := option_bind_some check
  rw [transition,pc] at tr
  obtain ⟨_,gd,tr⟩ := option_bind_some tr
  obtain ⟨_,run,tr⟩ := option_bind_some tr
  cases tr
  have id := (Related.enter (heap' := x.st.heap) act resolve input run
    ((Ren.thread p types).refl t)).1
  refine plainDecoded act.ty (by rw [pc]; trivial) act.choice.1 id
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  obtain ⟨_,w,entered,post⟩ := Related.enter (heap' := (isolated h).heap) act resolve input run rel
  have hw : r.hwStack = [] := by
    have same := rel.2.2.2.2.1
    dsimp only [Ren.pull] at same
    have empty := SoundnessControl.passed gd
    cases right : t.hwStack <;> rw [right] at empty same <;> try cases empty
    cases left : r.hwStack <;> rw [left] at same <;> first | rfl | cases same
  refine ⟨w,?_,post⟩
  rw [transition,rel.pc,pc]
  dsimp only
  rw [hw,entered]
  rfl
end


section
open SoundnessControl
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem Related.resume {f g : ConcFrame} {fs gs rs vs zs}
    (rel : Related p types η r t) (active : t.completed = none)
    (fr : (Ren.frame types).rel η g f) (frames : (Ren.frame types).seq.rel η gs fs)
    (vals : Values η (f.outVals.map (flag types f.funcId)) zs vs) :
    Related p types η (Frame.resumed p.wordWidth r g gs rs zs) (Frame.resumed p.wordWidth t f fs rs vs) := by
  have same := fr.1
  dsimp only [Ren.fixed] at same
  repeat rw [Prod.mk.injEq] at same
  obtain ⟨fn,i,j,k,l,out,pc⟩ := same
  have live : r.completed = none := by
    have h := rel.1 t.funcId
    dsimp only [Ren.pull] at h
    rw [ite_eq_left rel.fn,ite_eq_left rfl,active] at h
    cases eq : r.completed <;> rw [eq] at h <;> first | rfl | cases h
  have base : Related p types η (Frame.resumed p.wordWidth r g gs rs []) (Frame.resumed p.wordWidth t f fs rs []) := by
    refine ⟨?_,?_,rel.2.2.1,?_,fr.2.2.1,frames,rel.2.2.2.2.2.2.1,
      viewJoin rel.2.2.2.2.2.2.2.1 fr.2.2.2.1,rel.2.2.2.2.2.2.2.2.1,?_⟩
    · intro fid
      dsimp only [Ren.pull,Frame.resumed]
      rw [live,active,ite_self,ite_self]; exact .none
    · dsimp only [Ren.fixed,Frame.resumed]
      rw [fn,i,j,k,l,pc,rel.control.2.1,rel.control.2.2.2.2.2.1,rel.control.2.2.2.2.2.2]
    · intro fid key
      dsimp only [Ren.pull,Frame.resumed,Output.writes]
      rw [List.zip_nil_right,List.zip_nil_right]
      exact fr.2.1 fid key
    · dsimp only [Frame.resumed]
      rw [out]
      exact Deps.returned (d := r.deps.grow (View.left _ g.savedAcq))
        (e := t.deps.grow (View.left _ f.savedAcq))
        (d' := g.savedDeps.grow (View.right r.acqView _))
        (e' := f.savedDeps.grow (View.right t.acqView _)) rel.deps fr.2.2.2.2 _ _
  obtain ⟨size,len⟩ := vals.size
  rw [List.length_map] at size
  obtain ⟨_,read,post,_⟩ := Values.bind (t := Frame.resumed p.wordWidth t f fs rs []) vals base
    (Output.bindVals _ (size.trans len))
  cases (Output.bindVals _ size).symm.trans read
  refine ⟨base.1,base.2.1,base.2.2.1,?_,base.2.2.2.2⟩
  have regs := post.2.2.2.1
  intro fid key
  specialize regs fid key
  dsimp only [Ren.pull,Frame.resumed,Output.writes] at regs ⊢
  rw [List.zip_nil_right,List.zip_nil_right] at regs
  rw [out]
  exact regs

private theorem interpretRet {rs ks wit}
    (obs : MainObservable p)
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .ret rs ks wit)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  cases stack : t.callStack with
  | nil => exact interpretRoot obs act pc stack tr
  | cons f fs =>
    have frames := act.frames
    have ret := act.ret
    rw [stack] at frames
    cases saved : a.saved <;> rw [saved] at frames ret
    · cases frames
    rename_i fg gs
    obtain ⟨wf,_⟩ := frames
    obtain ⟨_,get,agree⟩ := wf.agreement
    obtain ⟨_,output,_,typesEq,_⟩ := wf.resumedLink
    have dst := Marked.outputs (fun _ _ look => flagAt get agree look) output
    have retFlags : a.func.retVals.map ValTy.isThreadId = fg.expected.vals.map ValTy.isThreadId :=
      ret.1.2.1
    rw [typesEq] at retFlags
    obtain ⟨_,check⟩ := act.check
    rw [pc,Verify.verifyExpr] at check
    obtain ⟨_,edge,_⟩ := option_bind_some check
    have flags := (transferFlags act.ty act.trace.agrees edge).trans (retFlags.trans dst.symm)
    obtain ⟨empty,vs,_,rd,_⟩ := Transfer.satisfiesAt act pc
    have len : f.outVals.length = vs.length := by
      have l := congrArg List.length flags
      rw [List.length_map,List.length_map] at l
      exact l.symm.trans (Verify.mapM_inv rd).1.symm
    rw [Frame.resumeRun pc empty stack rd len] at tr
    cases tr
    refine plainDecoded act.ty (by rw [pc]; trivial) act.choice.1 rfl
      ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
    intro η _ _ r rel
    have fr := rel.2.2.2.2.2.1
    have hw := rel.2.2.2.2.1
    dsimp only [Ren.pull] at fr hw
    rw [stack] at fr
    rw [empty] at hw
    have clear : r.hwStack = [] := by cases eq : r.hwStack <;> rw [eq] at hw <;> first | rfl | cases hw
    cases old : r.callStack <;> rw [old] at fr
    · cases fr
    rename_i b bs
    obtain ⟨frame,tail⟩ := fr
    obtain ⟨zs,read,vals⟩ := rel.read rd
    rw [flags] at vals
    have eq : b.outVals = f.outVals := congrArg (fun z => z.2.2.2.2.2.1) frame.1
    have size := vals.size.1
    rw [List.length_map] at size
    exact ⟨_,Frame.resumeRun (rel.pc.trans pc) clear old read ((congrArg List.length eq).trans size),
      rel.resume act.live frame tail vals⟩
end


private def allocBase (t : ThreadState) (n al len ptr align : Nat) (stack : Bool) :=
  let u := ((t.number len n).set ptr .zeroSlot).set align .zeroSlot
  if stack then {u with stackUsed := u.stackUsed+paddedStackBytes n al} else u

private theorem allocCmd (t : ThreadState) (n al len ptr align : Nat) (stack : Bool) :
    Local.allocateOp t n al len ptr align stack =
      .alloc n al stack (bindBlock (allocBase t n al len ptr align stack) ptr n al stack) := rfl

private theorem allocRun {addr n al len ptr align l stack} {heap : ViewHeap}
    (ne : ptr ≠ align) (alloc : s.heap.allocBlock ww addr n al stack = some (l,heap)) :
    allocate ww s t addr n al len ptr align stack =
      some ({s with heap, nextAddr := max s.nextAddr (addr+n)},
        bindBlock (allocBase t n al len ptr align stack) ptr n al stack l,
        .alloc l addr n stack) := by
  have eq (m : RegEnv) : (((m.insert ptr .zeroSlot).insert align .zeroSlot).insert ptr (.ptr l 0)) =
      (m.insert ptr (.ptr l 0)).insert align .zeroSlot := by
    rw [SortedMap.insert_insert_comm _ (Ne.symm ne),SortedMap.insert_insert_same]
  rw [allocate,alloc]
  cases stack <;> simp only [bindBlock,bindName,allocBase,ThreadState.number,ThreadState.set,
    Bool.false_eq_true,ite_false,ite_true,Bind.bind,Option.bind] <;> simp only [eq] <;> try rfl

private theorem Related.base (rel : Related p types η r t) {len}
    (ok : flag types t.funcId len = false) (n al ptr align stack) :
    Related p types η (allocBase r n al len ptr align stack) (allocBase t n al len ptr align stack) := by
  have first : Related p types η (r.number len n) (t.number len n) :=
    rel.set (by rw [ok]; rfl)
  have second : Related p types η ((r.number len n).set ptr .zeroSlot)
      ((t.number len n).set ptr .zeroSlot) :=
    first.set (by unfold atFlag; split <;> rfl)
  have last : Related p types η (((r.number len n).set ptr .zeroSlot).set align .zeroSlot)
      (((t.number len n).set ptr .zeroSlot).set align .zeroSlot) :=
    second.set (by unfold atFlag; split <;> rfl)
  cases stack
  · exact last
  refine ⟨last.1,?_,last.2.2⟩
  obtain ⟨i,j,k,l,m,n,o⟩ := rel.control
  dsimp only [Ren.fixed,allocBase,ThreadState.set,ThreadState.number,ite_true]
  
  rw [rel.fn,i,j,rel.pc,k,l,m,n,o]
  rfl

private theorem Related.block (rel : Related p types η r t) (ptr n al stack l) :
    Related p types η (bindBlock r ptr n al stack (η.locIso.inv l)) (bindBlock t ptr n al stack l) := by
  have both := rel.bind (i := ptr) (a := .ptr (η.locIso.inv l) 0) (b := .ptr l 0)
    (by unfold atFlag; split <;> exact congrArg (fun k => RawVal.ptr k 0) (η.locIso.right_inv l))
  refine ⟨both.1,both.2.1,both.2.2.1,both.2.2.2.1,?_,both.2.2.2.2.2⟩
  cases stack
  · exact rel.2.2.2.2.1
  exact ⟨⟨η.locIso.right_inv _,rfl⟩,rel.2.2.2.2.1⟩

private theorem allocDecoded {addr n al len ptr align l stack} {heap : ViewHeap} {next : Expr}
    (alloc : x.st.heap.allocBlock p.wordWidth addr n al stack = some (l,heap))
    (ok : flag types t.funcId len = false) (old : Old p types x.st t)
    (live : x.st.status = .running)
    (transfer : ∀ {η r}, Related p types η r t →
      code r = Local.allocateOp {r with expr := next} n al len ptr align stack) :
    Decoded p types code x
      ⟨SoundnessControl.install {x.st with heap,nextAddr := max x.st.nextAddr (addr+n)} t.tid
        (bindBlock (allocBase {t with expr := next} n al len ptr align stack) ptr n al stack l),
        x.labels⟩ ⟨t.tid,.alloc l addr n stack⟩ t := by
  have here := transfer ((Ren.thread p types).refl t)
  obtain ⟨_,eq,inc,get⟩ := ViewHeap.allocBlock_fresh alloc
  subst l
  have msgs : heap.msgs = x.st.heap.msgs := by
    obtain ⟨⟨_,_⟩,_,eq⟩ := ViewHeap.mapped alloc
    cases eq; rfl
  apply decoded
  · rw [here,allocCmd]
    refine ⟨_,ptr,?_,fun _ => rfl⟩
    intro η loc tid
    exact ((Related.next (old η loc tid) next).base ok n al ptr align stack)
  · rw [here,allocCmd]; intro bad; cases bad
  · rw [here,allocCmd]; intro _ bad; cases bad
  · unfold patch
    rw [here,allocCmd]
    intro i b hit
    dsimp only [Command.output] at hit
    split at hit
    · rename_i eq; rw [eq]; exact .inl rfl
    split at hit <;> try contradiction
    rename_i eq; rw [eq]; exact .inr (.head _)
  · rw [here,allocCmd]; exact ⟨addr,rfl⟩
  · rw [here,allocCmd]; exact inc
  · rw [here,allocCmd]; rfl
  intro η _ _ _ _ r rel vs _
  rw [here,transfer rel,allocCmd,allocCmd]
  refine ⟨rfl,rfl,live,?_⟩
  intro i
  have pair := ((Related.next rel next).base ok n al ptr align stack).block ptr n al stack x.st.heap.raw.nextLoc
  cases i with
  | thread k =>
    have id : η.tidIso.fwd r.tid = t.tid := rel.2.2.1
    dsimp only [Command.output,SoundnessControl.install]
    by_cases same : k = r.tid
    · subst k
      rw [ite_eq_left rfl]
      dsimp only [ReadsAs,Place.atName,readCell]
      rw [id,SortedMap.find?_insert_same]
      exact ⟨.some pair,rfl,.none,trivial⟩
    rw [ite_eq_right (fun h => same (Place.thread.inj h))]
    dsimp only [Image.get,Place.atName,readCell]
    rw [SortedMap.find?_insert_ne _ _ (fun h => same (η.tidIso.injective (h.trans id.symm)))]
    rfl
  | block k =>
    dsimp only [Command.output,SoundnessControl.install]
    by_cases same : k = η.locIso.inv x.st.heap.raw.nextLoc
    · subst k
      rw [ite_eq_left rfl]
      dsimp only [ReadsAs,Place.atName,readCell]
      rw [η.locIso.right_inv,get]
      exact ⟨.none,rfl,.none,trivial⟩
    have ne : η.locIso.fwd k ≠ x.st.heap.raw.nextLoc :=
      fun h => same (η.locIso.injective (h.trans (η.locIso.right_inv _).symm))
    have other : heap.raw.getBlock (η.locIso.fwd k) = x.st.heap.raw.getBlock (η.locIso.fwd k) :=
      ViewHeap.alloc_other (ViewHeap.projectRawHeap_allocBlock alloc) ne
    rw [ite_eq_right (fun h => same (Place.block.inj h))]
    dsimp only [Image.get,Place.atName,readCell]
    rw [other]
    rfl
  | byte =>
    dsimp only [Command.output,SoundnessControl.install,Image.get,Place.atName,readCell]
    rw [msgs]
    rfl


section
open Verify SoundnessControl
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem keepPort {ar : Array (Option V)} {ps : ValPorts}
    (sp : Checkpoint.Blank ar ps) {i v} (get : ar.getD i none = some v) :
    (ps.foldl installPort ar).getD i none = some v := by
  induction ps generalizing ar with
  | nil => exact get
  | cons hd ps ih =>
    obtain ⟨k,w⟩ := hd
    have ne : k ≠ i := by
      intro eq
      subst k
      rw [Array.getD_eq_getD_getElem?,sp.2 i (.head _)] at get
      cases get
    apply ih sp.tail
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right ne,
      ← Array.getD_eq_getD_getElem?]
    exact get

private theorem portFlags {fn : Nat} {ar : Array (Option V)} {ps : ValPorts}
    (sp : Checkpoint.Blank ar ps) (ok : ∀ i v, (ps.foldl installPort ar).getD i none = some v →
      flag types fn i = v.isThreadId) :
    (ps.map Prod.fst).map (flag types fn) = (ps.map Prod.snd).map ValTy.isThreadId := by
  induction ps generalizing ar with
  | nil => rfl
  | cons hd ps ih =>
    obtain ⟨k,w⟩ := hd
    have same : (ar.setIfInBounds k (some w)).getD k none = some w := by
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_left rfl,
        ite_eq_left ((Array.getElem?_eq_some_iff.mp (sp.2 k (.head _))).elim (fun h _ => h))]
      rfl
    exact congr (congrArg List.cons (ok _ _ (keepPort sp.tail same))) (ih sp.tail ok)

private theorem pushFlags {n al cell lo hi stk len ptr align top out frame mem next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .step (.mem (.pushStack n al cell lo hi stk len ptr align top out frame mem)) next) :
    ptr ≠ align ∧ flag types t.funcId len = false := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨y,edge,tail⟩ := trace.step_inv
  have mark : Marked types t.funcId y := fun _ _ get => flagAt act.ty tail.1 get
  rw [Verify.step,Verify.memory] at edge
  obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨⟨cap,_⟩,_,edge⟩ := option_bind_some edge
  cases cap <;> try cases edge
  obtain ⟨q,alloc,caps⟩ := option_bind_some edge
  iterate 2 obtain ⟨_,_,alloc⟩ := option_bind_some alloc
  obtain ⟨_,_,caps⟩ := option_bind_some caps
  have flags := ((mark.caps caps).back (ctx := q) rfl).binds alloc
  obtain ⟨_,_,_,b,d,_⟩ := SoundnessMemPack.bindThree alloc
  refine ⟨Nat.ne_of_lt ?_,(List.cons.inj flags).1⟩
  rw [(Ctx.bindV_inv d).1,Ctx.bindV_size b,(Ctx.bindV_inv b).1]
  exact Nat.lt_succ_self _

private theorem interpretPush {n al cell lo hi stk len ptr align top out frame mem next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .step (.mem (.pushStack n al cell lo hi stk len ptr align top out frame mem)) next)
    (support : Supported p types x) (eff : (Footprint.ofAction e).isEffect = false)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨ne,ok⟩ := pushFlags act pc
  rw [transition,pc] at tr
  dsimp only [Conc.memory] at tr
  split at tr
  · cases tr; cases eff
  obtain ⟨⟨l,heap⟩,alloc,_⟩ := option_bind_some tr
  rw [allocRun ne alloc] at tr
  cases tr
  refine allocDecoded (next := next) alloc ok (support.actor act.get act.bound) act.choice.1 ?_
  intro η r rel
  dsimp only [Local.decoder]
  rw [Local.instruction,rel.fn,act.ty]
  dsimp only
  rw [rel.pc,pc]
  rfl
private theorem selectedFlags {fn f ctx arm pre post next}
    (typed : types.get fn = some ft)
    (sel : Checkpoint.Selected env f ft ctx arm pre post next) :
    (arm.vs.map Prod.fst).map (flag types fn) = (arm.vs.map Prod.snd).map ValTy.isThreadId := by
  obtain ⟨_,_,moves,vals,_⟩ := activate_inv sel.edge
  rw [moveVals moves] at vals
  apply portFlags sel.space.1
  intro i v hit
  apply flagAt typed sel.trace.agrees
  rw [Ctx.val,vals]
  exact hit

private theorem cellFlags {size ar minA cell lo hi len ptr al mem base arms}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .branch (.brAllocCell size ar minA cell lo hi len ptr al mem base) arms) :
    ptr ≠ al ∧ flag types t.funcId len = false ∧
      flag types t.funcId size = false ∧ flag types t.funcId ar = false := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
  have narrow := run
  obtain ⟨_,guarded,eq⟩ := option_bind_some run
  cases eq
  obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected (n := 0)
    (a := SoundnessBranch.Alloc.success minA cell lo hi len ptr al mem base) trace narrow rfl
  have fresh := (List.nodup_cons.mp (List.nodup_cons.mp sel.space.1.1).2).1
  obtain ⟨pair,arTy⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  have sizeTy : a.ctx.val size = some .nz := of_decide_eq_true (Bool.and_eq_true_iff.mp pair).2
  have alignTy : a.ctx.val ar = some env.word := of_decide_eq_true arTy
  exact ⟨fun eq => by subst al; exact fresh (.head _),(List.cons.inj (selectedFlags act.ty sel)).1,
    flagAt act.ty trace.agrees sizeTy,flagAt act.ty trace.agrees alignTy⟩

private theorem Related.nat (rel : Related p types η r t) {i}
    (off : flag types t.funcId i = false) : r.nat i = t.nat i :=
  congrArg (Option.map UInt64.toNat) (rel.word off)

private theorem interpretCell {size ar minA cell lo hi len ptr al mem base arms}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .branch (.brAllocCell size ar minA cell lo hi len ptr al mem base) arms)
    (en : Enabled p x.st c) (support : Supported p types x) (model : Model p types limit x.st)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨ne,ok,sz,arTy⟩ := cellFlags act pc
  rw [transition,pc] at tr
  obtain ⟨⟨j,s',u,b⟩,run,tr⟩ := option_bind_some tr
  rw [Conc.narrow,en.1.2.1,en.1.1] at run
  obtain ⟨aln,ra,run⟩ := option_bind_some run
  have cmd {η r} (rel : Related p types η r t) :
      Local.decoder p types limit h r =
        (if !Verify.pow2 aln || aln < minA then
          (do pure (Local.simple {r with expr := ← listGet arms 1} : Command))
        else (do pure (Local.allocateOp {r with expr := ← arms.head?}
          (← t.nat size) aln len ptr al false))).getD (Local.simple r) := by
    dsimp only [Local.decoder]
    rw [Local.instruction,rel.fn,act.ty]
    dsimp only
    rw [rel.pc,pc]
    dsimp only
    rw [rel.nat arTy,ra,rel.nat sz]
    rfl
  simp only [Bool.not_true,Bool.false_or,Option.getD_none] at run
  split at run
  · rename_i fail
    cases run
    obtain ⟨arm,hit,tr⟩ := option_bind_some tr
    cases tr
    have result {η r} (rel : Related p types η r t) :
        Local.decoder p types limit h r = Local.simple {r with expr := arm} := by
      rw [cmd rel,ite_eq_left fail,hit]
      rfl
    refine simpleDecoded rfl ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
      (result ((Ren.thread p types).refl t)) rfl ?_
    intro η _ _ r rel
    exact ⟨_,_,result rel,Related.next rel _,act.choice.1⟩
  rename_i pass
  have pow : Verify.pow2 aln = true := by
    cases val : Verify.pow2 aln
    · rw [val] at pass; exact False.elim (pass rfl)
    · rfl
  have le : minA ≤ aln := Nat.le_of_not_gt fun lt => pass (by rw [decide_eq_true lt,Bool.or_true])
  obtain ⟨n,rd,run⟩ := option_bind_some run
  have fit := en.2.2 _ act.get
  rw [AllocFit,pc] at fit
  obtain ⟨l,heap,alloc⟩ := model.vacant n aln pow (fit n aln rd ra pow le)
  rw [allocRun ne alloc] at run
  cases run
  obtain ⟨next,hit,tr⟩ := option_bind_some tr
  cases arms <;> try cases hit
  cases tr
  refine allocDecoded (next := next) alloc ok (support.actor act.get act.bound) act.choice.1 ?_
  intro η r rel
  rw [cmd rel,ite_eq_right pass,rd]
  rfl

end


private theorem Related.ptr (rel : Related p types η r t) {i l o}
    (read : t.ptr i = some (l,o)) : r.ptr i = some (η.locIso.inv l,o) := by
  obtain ⟨v,hv,eq⟩ := option_bind_some read
  cases v <;> try contradiction
  cases eq
  have pair := (atFlag _).opt.symm (rel.reg i)
  rw [hv] at pair
  cases hr : r.regs.find? i <;> rw [hr] at pair
  · cases pair
  rename_i a
  cases pair with
  | some h =>
    have val : a = .ptr (η.locIso.inv l) o := by
      unfold atFlag at h
      split at h
      · cases a <;> first | exact Eq.symm h | contradiction
      exact Eq.symm h
    rw [ThreadState.ptr,hr,val]
    rfl

private def freeCmd (u : ThreadState) (l : Loc) : Command :=
  .ordinary ⟨[.block l],fun vs i =>
    if i = .block l then do
      let (sz,al,st,sk,_) ← (← vs.head?).block
      return {block := some (sz,al,st,sk,false)}
    else Local.actor u i,fun _ => none⟩

private theorem freeDecoded {heap l stack}
    (model : Model p types limit x.st) (live : x.st.status = .running)
    (freed : x.st.heap.freeBlock l = some heap) (tid : v.tid = t.tid)
    (here : code t = freeCmd v l)
    (transfer : ∀ {η r}, Related p types η r t →
      ∃ w, code r = freeCmd w (η.locIso.inv l) ∧ Related p types η w v) :
    Decoded p types code x
      ⟨SoundnessControl.install {x.st with heap} t.tid v,x.labels⟩ ⟨t.tid,.free l stack⟩ t := by
  obtain ⟨raw,hf,eq⟩ := ViewHeap.mapped freed
  cases eq
  obtain ⟨b,get,ed⟩ := ViewHeap.free_edit model.ok.geometry hf
  apply decoded
  · rw [here]; trivial
  · rw [here]; intro bad; cases bad
  · rw [here]; intro i mem; cases List.mem_singleton.mp mem; exact .inl (.head _)
  · unfold patch
    rw [here]
    intro i a hit
    dsimp only [freeCmd,Command.output,Local.actor] at hit
    split at hit
    · rename_i eq; rw [eq]; exact .inl (.head _)
    split at hit <;> try contradiction
    rename_i eq; rw [eq]; exact .inl tid
  · rw [here]; exact ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
  · rw [here]; exact ViewHeap.Edit.next ed
  · rw [here]; rfl
  intro η _ _ _ _ r rel cells ops
  obtain ⟨w,cmd,pair⟩ := transfer rel
  rw [cmd] at ops
  rw [here,cmd]
  cases cells with
  | nil => cases ops
  | cons a cells =>
    have shape : a.block = (x.st.heap.raw.getBlock (η.locIso.fwd (η.locIso.inv l))).map
        (fun b => (b.size,b.align,b.isStatic,b.isStack,b.alive)) := ops.1.2.1
    rw [η.locIso.right_inv,get] at shape
    refine ⟨rfl,rfl,live,?_⟩
    intro i
    cases i with
    | thread k => exact actorCell (x := x) (t := t) (status := x.st.status) pair tid (.thread k)
    | byte => rfl
    | block k =>
      dsimp only [freeCmd,Command.output]
      by_cases same : k = η.locIso.inv l
      · subst k
        rw [ite_eq_left rfl]
        dsimp only [List.head?,Bind.bind,Option.bind]
        rw [shape]
        dsimp only [ReadsAs,SoundnessControl.install,Place.atName,readCell]
        rw [η.locIso.right_inv,ViewHeap.Edit.atKey ed]
        exact ⟨.none,rfl,.none,trivial⟩
      have ne : η.locIso.fwd k ≠ l :=
        fun h => same (η.locIso.injective (h.trans (η.locIso.right_inv _).symm))
      rw [ite_eq_right (fun h => same (Place.block.inj h))]
      dsimp only [Local.actor,Image.get,SoundnessControl.install,Place.atName,readCell]
      rw [ViewHeap.Edit.other ed _ ne]
      rfl

private theorem Related.pop {l n rest} (rel : Related p types η r t)
    (stack : t.hwStack = (l,n)::rest) :
    ∃ k tail, r.hwStack = (k,n)::tail ∧
      Related p types η {r with hwStack := tail, stackUsed := r.stackUsed-n}
        {t with hwStack := rest, stackUsed := t.stackUsed-n} := by
  have hw := rel.2.2.2.2.1
  dsimp only [Ren.pull] at hw
  rw [stack] at hw
  cases eq : r.hwStack <;> rw [eq] at hw
  · cases hw
  rename_i head tail
  obtain ⟨k,m⟩ := head
  have sz : m = n := hw.1.2
  subst m
  refine ⟨_,_,rfl,rel.1,?_,rel.2.2.1,rel.2.2.2.1,hw.2,rel.2.2.2.2.2⟩
  obtain ⟨a,b,c,d,e,f,g⟩ := rel.control
  dsimp only [Ren.fixed]
  rw [rel.fn,a,b,rel.pc,c,d,e,f,g]


section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem interpretFree {ptr base mem next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .step (.mem (.freeCell ptr base mem)) next)
    (model : Model p types limit x.st)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  obtain ⟨⟨l,o⟩,read,tr⟩ := option_bind_some tr
  cases o <;> try contradiction
  change t.ptr ptr = some (l,0) at read
  iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨heap,free,tr⟩ := option_bind_some tr
  cases tr
  have cmd {r : ThreadState} {k} (fn : r.funcId = t.funcId) (expr : r.expr = t.expr)
      (rd : r.ptr ptr = some (k,0)) :
      Local.decoder p types limit h r = freeCmd {r with expr := next} k := by
    dsimp only [Local.decoder]
    rw [Local.instruction,fn,act.ty]
    dsimp only
    rw [expr,pc,← fn]
    dsimp only [Local.freeOp]
    rw [show ThreadState.ptr {r with expr := next} ptr = some (k,0) from rd]
    rfl
  refine freeDecoded model act.choice.1 free rfl (cmd rfl rfl read) ?_
  intro η r rel
  exact ⟨_,cmd rel.fn rel.pc (rel.ptr read),rel.next _⟩

private theorem interpretPop {ptr i frame mem j next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .step (.mem (.popStack ptr i frame mem j)) next)
    (model : Model p types limit x.st)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  obtain ⟨⟨l,o⟩,read,tr⟩ := option_bind_some tr
  cases o <;> try contradiction
  change t.ptr ptr = some (l,0) at read
  iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨heap,free,tr⟩ := option_bind_some tr
  dsimp only [ite_false,Bool.not_true,Bool.false_eq_true] at tr
  cases hw : t.hwStack with
  | nil => rw [hw] at tr; contradiction
  | cons hd tail =>
    obtain ⟨k,n⟩ := hd
    rw [hw] at tr
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    cases tr
    have cmd {r : ThreadState} {b q rest} (fn : r.funcId = t.funcId) (expr : r.expr = t.expr)
        (rd : r.ptr ptr = some (b,0)) (stack : r.hwStack = (q,n)::rest) :
        Local.decoder p types limit h r =
          freeCmd {r with expr := next,hwStack := rest,stackUsed := r.stackUsed-n} b := by
      dsimp only [Local.decoder]
      rw [Local.instruction,fn,act.ty]
      dsimp only
      rw [expr,pc,← fn]
      dsimp only [Local.freeOp]
      rw [show ThreadState.ptr {r with expr := next} ptr = some (b,0) from rd,stack]
      rfl
    refine freeDecoded model act.choice.1 free rfl (cmd rfl rfl read hw) ?_
    intro η r rel
    obtain ⟨_,_,stack,post⟩ := rel.pop hw
    exact ⟨_,cmd rel.fn rel.pc (rel.ptr read) stack,post.next _⟩
end


private theorem matchesGet {α β} {R : α → β → Prop} {as bs}
    (pairs : ListMatches R as bs) (i : Nat) : Option.Rel R as[i]? bs[i]? := by
  induction i generalizing as bs with
  | zero =>
    cases as <;> cases bs <;> try cases pairs
    · exact .none
    exact .some (by assumption)
  | succ i ih =>
    cases as <;> cases bs <;> first | exact .none | exact ih pairs.2 | cases pairs

private theorem indexOfMem {α} {a : α} {xs : List α} (mem : a ∈ xs) :
    ∃ i : Nat, xs[i]? = some a := by
  induction mem with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨i,get⟩ := ih; exact ⟨i+1,get⟩

private theorem spanPlace {l o n i} (mem : i ∈ Local.span l o n) :
    ∃ j, j < n ∧ i = .byte l (o+j) := by
  obtain ⟨j,hj⟩ := indexOfMem mem
  rw [Local.span,List.getElem?_map] at hj
  obtain ⟨_,hit,eq⟩ := mapHit hj
  obtain ⟨lt,atJ⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_range] at atJ
  rw [List.length_range] at lt
  exact ⟨j,lt,by rw [atJ]; exact eq.symm⟩

private theorem takeLabels {l o n cells ds}
    (ops : Operands p types η x.st x.labels (Local.span (η.locIso.inv l) o n) cells)
    (len : List.length ds = n) (tags : (Prov.Book x.labels.1 x.labels.2).range l o ds) :
    Local.takeBytes cells = some (ds.map (ByteVal.rename η.symm)) := by
  have point (i : Nat) : cells[i]?.bind Cell.byte = ds[i]?.map (ByteVal.rename η.symm) ∧
      (cells[i]? = none ↔ ds[i]? = none) := by
    have pair := matchesGet ops i
    rw [Local.span,List.getElem?_map] at pair
    by_cases lt : i < n
    · rw [List.getElem?_eq_getElem (by rw [List.length_range]; exact lt),
        List.getElem_range,Option.map_some] at pair
      have size : i < ds.length := len.symm ▸ lt
      rw [List.getElem?_eq_getElem size]
      cases he : cells[i]? <;> rw [he] at pair <;> cases pair
      rename_i a read
      have byte : Ren.byte.opt.rel η a.byte
          (x.labels.1.find? (η.locIso.fwd (η.locIso.inv l),o+i)) := read.2.2.1
      rw [η.locIso.right_inv,show x.labels.1.find? (l,o+i) = some ds[i] from
        tags i _ (List.getElem?_eq_getElem size)] at byte
      have back := Ren.byte.opt.symm byte
      cases ha : a.byte <;> rw [ha] at back <;> cases back
      rename_i b val
      exact ⟨by rw [Option.bind_some,ha]; exact congrArg some (Eq.symm val),by simp only [reduceCtorEq]⟩
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_gt lt)] at pair
    rw [List.getElem?_eq_none (l := ds) (by rw [len]; exact Nat.le_of_not_gt lt)]
    cases he : cells[i]? <;> rw [he] at pair <;> cases pair
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩
  clear ops tags len
  induction cells generalizing ds with
  | nil => cases ds <;> first | rfl | cases (point 0).2.mp rfl
  | cons a cells ih =>
    cases ds with
    | nil => cases (point 0).2.mpr rfl
    | cons b ds =>
      have hd : a.byte = some (b.rename η.symm) := (point 0).1
      have tail := ih (ds := ds) (fun i => point (i+1))
      unfold Local.takeBytes at *
      rw [Verify.mapM_cons,hd,tail]
      rfl

private def readCmd (l o n : Nat) (f : List Cell → Option ThreadState) : Command :=
  .ordinary ⟨Local.span l o n,fun vs i => (f vs).bind (fun u => Local.actor u i),fun _ => none⟩

private theorem readDecoded {l o n ds}
    (live : x.st.status = .running) (tid : v.tid = t.tid)
    (length : List.length ds = n) (tags : (Prov.Book x.labels.1 x.labels.2).range l o ds)
    (transfer : ∀ {η r}, Related p types η r t →
      ∃ f, code r = readCmd (η.locIso.inv l) o n f ∧
        ∀ vs, Local.takeBytes vs = some (ds.map (ByteVal.rename η.symm)) →
          ∃ w, f vs = some w ∧ Related p types η w v ∧ w.tid = r.tid) :
    Decoded p types code x (actorImage x t.tid v x.st.status) ⟨t.tid,.ordLoad l o n⟩ t := by
  obtain ⟨f,here,eval⟩ := transfer ((Ren.thread p types).refl t)
  apply decoded
  · rw [here]; trivial
  · rw [here]; intro bad; cases bad
  · rw [here]; intro i mem
    obtain ⟨j,lt,rfl⟩ := spanPlace mem
    exact Or.inl ⟨o,n,.head _,Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩
  · unfold patch
    rw [here]
    intro i a hit
    obtain ⟨w,ok,_,id⟩ := eval _ (takeLabels (x := x)
      (operands_id p types x.st x.labels _) length tags)
    dsimp only [readCmd,Command.output,Command.inputs,Image.get] at hit
    rw [ok] at hit
    change Local.actor w i = some a at hit
    unfold Local.actor at hit
    split at hit <;> try contradiction
    rename_i eq; rw [eq]; exact .inl id
  · rw [here]; exact ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
  · rw [here]; rfl
  · rw [here]; rfl
  intro η _ _ _ _ r rel cells ops
  obtain ⟨f',cmd,ev⟩ := transfer rel
  rw [cmd] at ops
  rw [here,cmd]
  obtain ⟨w,ok,pair,_⟩ := ev _ (takeLabels (x := x) ops length tags)
  refine ⟨rfl,rfl,live,?_⟩
  intro i
  dsimp only [readCmd,Command.output]
  rw [ok]
  exact actorCell pair tid i


private theorem renameRaw (η : Naming) (xs : List UInt8) :
    (xs.map ByteVal.raw).map (ByteVal.rename η) = xs.map ByteVal.raw := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.map_cons,ih]; rfl

private theorem rawRound (xs : List UInt8) : (xs.map ByteVal.raw).mapM Local.raw = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,Verify.mapM_cons,ih]; rfl

private theorem renameSlot {ww : WordWidth} (η : Naming) (rep : SlotRep) (a : RawVal) :
    (Provenance.slot ww rep a).map (ByteVal.rename η) = Provenance.slot ww rep (η.mapVal a) := by
  have ptr (v : RawVal) :
      (Provenance.pointer ww v).map (ByteVal.rename η) = Provenance.pointer ww (η.mapVal v) := by
    unfold Provenance.pointer
    rw [List.map_map]; rfl
  cases rep <;> cases a <;> first | exact ptr _ | exact renameRaw _ _

private theorem renameSlots {ww : WordWidth} (η : Naming) (rs : List SlotRep) (vs : List RawVal) :
    (Provenance.slotData ww rs vs).map (ByteVal.rename η) =
      Provenance.slotData ww rs (vs.map η.mapVal) := by
  induction rs generalizing vs with
  | nil => rfl
  | cons rep rs ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      rw [List.map_cons,Provenance.slotData,Provenance.slotData,List.map_append,renameSlot,ih]

private theorem slotRound {h : RawHeap} {rep x word} (ok : h.slotWord ww rep x = some word)
    (η : Naming) (rs : List SlotRep) (ds : List ByteVal) :
    Local.slots ww (rep::rs) (Provenance.slot ww rep (η.mapVal x) ++ ds) =
      (Local.slots ww rs ds).map (List.cons (η.mapVal x)) := by
  cases rep <;> cases x <;> try cases ok
  case ptr.ptr | optPtr.ptr =>
    rename_i l o
    cases ww
    all_goals change (do pure (RawVal.ptr (η.locIso.fwd l) o :: (← Local.slots _ rs ds))) = _
    all_goals cases Local.slots _ rs ds <;> rfl
  all_goals
    rename_i v
    have bound : v.toNat < ww.maxAddr := by
      have small := RawHeap.slotWord_bound ok
      rw [RawHeap.slotWord] at ok
      split at ok <;> cases ok <;> exact small
    have len : ((encodeWidth ww.intWidth v).map ByteVal.raw).length = ww.byteWidth :=
      (List.length_map _).trans (encodeWidth_length _ _)
    rw [Local.slots]
    change (do
      let w ← decodeWidth ww.intWidth (← (((encodeWidth ww.intWidth v).map ByteVal.raw ++ ds).take ww.byteWidth).mapM Local.raw)
      pure (RawVal.word w :: (← Local.slots ww rs (((encodeWidth ww.intWidth v).map ByteVal.raw ++ ds).drop ww.byteWidth)))) = _
    rw [List.take_left' len,List.drop_left' len,rawRound,Option.bind_eq_bind,Option.bind_some,
      decodeWidth_encodeWidth,WordWidth.trunc64_word bound]
    cases Local.slots ww rs ds <;> rfl
  all_goals intro _ _ _ bad; cases ww <;> cases (List.cons.inj bad).1

private theorem slotsRound {h : RawHeap} {rs vs xs}
    (ok : h.slotBytes ww rs vs = some xs) (η : Naming) :
    Local.slots ww rs (Provenance.slotData ww rs (vs.map η.mapVal)) = some (vs.map η.mapVal) := by
  induction rs generalizing vs xs with
  | nil => cases vs <;> first | rfl | cases ok
  | cons rep rs ih =>
    cases vs with
    | nil => cases ok
    | cons a vs =>
      obtain ⟨_,slot,tail⟩ := option_bind_some ok
      obtain ⟨_,enc,_⟩ := option_bind_some tail
      rw [List.map_cons,Provenance.slotData,slotRound slot,ih enc]
      rfl


section
open Verify
variable {fn : Nat} {ctx out : Ctx}

private theorem Marked.slots {k ps pv dep owner} (ok : Marked types fn out)
    (ds : List Nat) (j : Nat)
    (edge : (ds.zipIdx j).foldlM (fun (y : Ctx) (d,i) =>
      y.bindV d (.packSlot k ps pv i dep owner)) ctx = some out) :
    Marked types fn ctx ∧ (ds.map (flag types fn)).any id = false := by
  induction ds generalizing j ctx with
  | nil => cases edge; exact ⟨ok,rfl⟩
  | cons d ds ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at edge
    obtain ⟨_,bind,tail⟩ := option_bind_some edge
    obtain ⟨pre,rest⟩ := ih _ tail
    obtain ⟨mark,head⟩ := pre.bind bind
    exact ⟨mark,by rw [List.map_cons,List.any_cons,head,rest]; rfl⟩

private theorem Marked.pack {pd k ps pv tag ds tok dep owner}
    (ok : Marked types fn out)
    (run : packOut ctx pd k ps pv tag ds tok dep owner = some out) :
    (ds.map (flag types fn)).any id = false ∧ ∀ i, tag = some i → flag types fn i = false := by
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,tags,run⟩ := option_bind_some run
  obtain ⟨_,slots,run⟩ := option_bind_some run
  have good : ∀ {w}, tok.toList.foldlM (fun (y : Ctx) c => y.bindC c (.packCap k ps pv)) w =
      some out → Marked types fn w := by
    intro w bind
    cases tok
    · cases bind; exact ok
    obtain ⟨_,first,last⟩ := option_bind_some bind
    cases last
    exact ok.back (Ctx.bindC_inv first).2.2.1
  obtain ⟨before,off⟩ := (good run).slots ds 0 slots
  refine ⟨off,?_⟩
  rintro i rfl
  obtain ⟨_,first,last⟩ := option_bind_some tags
  cases last
  exact (before.bind first).2

private theorem Marked.loaded {ty ds pk dep owner}
    (ok : Marked types fn out)
    (run : dataOut env ctx ty ds pk dep owner = some out) :
    (ds.map (flag types fn)).any id = false := by
  cases ty <;> cases pk <;> try contradiction
  · rw [ok.binds run]; rfl
  obtain ⟨_,_,edge⟩ := option_bind_some run
  exact (ok.pack edge).1
end

private theorem valuesMap {flags : List Bool} {bs : List RawVal}
    (off : flags.any id = false) (len : flags.length = bs.length) :
    Values η flags (bs.map η.symm.mapVal) bs := by
  induction flags generalizing bs with
  | nil => cases bs <;> first | trivial | cases len
  | cons f fs ih =>
    cases bs with
    | nil => cases len
    | cons b bs =>
      obtain ⟨eq,tail⟩ := Bool.or_eq_false_iff.mp off
      change f = false at eq
      subst f
      exact ⟨Ren.val.symm (show Ren.val.rel η.symm b (η.symm.mapVal b) from rfl),
        ih tail (Nat.succ.inj len)⟩

private def attached (u : ThreadState) (ds : List Nat) (v : View) :=
  ds.foldl (fun w d => attach w d v) u

private theorem Related.attached {a b : View} (rel : Related p types η r t)
    (view : Ren.view.rel η a b) (ds : List Nat) :
    Related p types η (Det.attached r ds a) (Det.attached t ds b) := by
  induction ds generalizing r t with
  | nil => exact rel
  | cons d ds ih =>
    apply ih (r := attach r d a) (t := attach t d b)
    have grown : Deps η (r.deps.grow (View.left _ a)) (t.deps.grow (View.left _ b)) := rel.deps
    exact ⟨rel.1,rel.2.1,rel.2.2.1,rel.2.2.2.1,rel.2.2.2.2.1,rel.2.2.2.2.2.1,
      rel.2.2.2.2.2.2.1,viewJoin rel.2.2.2.2.2.2.2.1 view,rel.2.2.2.2.2.2.2.2.1,
      grown.set d view (View.right _ _) (View.right _ _)⟩

private theorem attachedTid (ds v) : (attached t ds v).tid = t.tid := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => exact ih (t := attach t d v)

private theorem loadAttach {heap : ViewHeap} (sl : heap.sliceInit = .empty)
    (orig : heap.fieldOrigins = .empty) (ds : List Nat) (l o : Nat) (view : View) (j : Nat) :
    (ds.zipIdx j).foldl (fun a (d,i) =>
      let init := (heap.sliceInit.find? (l,slotByteOff ww o i)).getD .empty
      let origin := ((heap.fieldOrigins.lookupSlot ww l o i).map SlotOrigin.originView).getD .empty
      attach a d ((view.join init).join origin)) t = attached t ds view := by
  induction ds generalizing t j with
  | nil => rfl
  | cons d ds ih =>
    rw [List.zipIdx_cons,List.foldl_cons,ih]
    dsimp only
    rw [sl,orig]
    change attached (attach t d ((view.join .empty).join .empty)) ds view = _
    rw [View.join_empty,View.join_empty]
    rfl


private def loadTags (ww : WordWidth) (h : RawHeap) (ty : Verify.E) (xs : List UInt8)
    (ds : List ByteVal) (vs : List RawVal) : Prop :=
  match ty with
  | .pack _ _ reps => h.slotBytes ww reps vs = some xs ∧ ds = Provenance.slotData ww reps vs
  | .bits .. => ds = xs.map .raw
  | .data .. => False

private theorem loadValues {h : RawHeap} {ty xs ds vs} (tags : loadTags ww h ty xs ds vs)
    (ok : Conc.decode ww h ty xs = some vs) (η : Naming) :
    (match (generalizing := false) ty with
    | .pack _ _ reps => Local.slots ww reps (ds.map (ByteVal.rename η))
    | _ => do Conc.decode ww {} ty (← (ds.map (ByteVal.rename η)).mapM Local.raw)) =
      some (vs.map η.mapVal) := by
  cases ty with
  | data => cases tags
  | pack =>
    obtain ⟨enc,rfl⟩ := tags
    rw [renameSlots]
    exact slotsRound enc η
  | bits b a =>
    change ds = xs.map ByteVal.raw at tags
    subst ds
    rw [renameRaw,rawRound]
    change Conc.decode ww {} (.bits b a) xs = _
    cases b <;> rw [Conc.decode.eq_def] at ok <;>
      obtain ⟨_,gd,ok⟩ := option_bind_some ok <;> cases ok <;>
      exact ok

private theorem loadDecoded {h : RawHeap} {ft : FuncTypes} {ptr regs next}
    {ty own lo hi l o n xs ds vs}
    (cmd : ∀ {η r}, Related p types η r t →
      Local.decoder p types limit h r =
        (Local.loadOp p.wordWidth {r with expr := next} ft ptr regs).getD (Local.simple r))
    (live : x.st.status = .running) (tyEq : ft.valTy ptr = some (.ptr ty own lo hi))
    (ptrEq : t.ptr ptr = some (l,o)) (size : ty.byteSize? p.wordWidth [] = some n)
    (bytes : x.st.heap.raw.readBytes l o n = some xs)
    (labels : (Prov.Book x.labels.1 x.labels.2).range l o ds)
    (tags : loadTags p.wordWidth x.st.heap.raw ty xs ds vs) (ok : Conc.decode p.wordWidth x.st.heap.raw ty xs = some vs)
    (bind : ThreadState.bindVals {t with expr := next} regs vs = some v)
    (off : (regs.map (flag types t.funcId)).any id = false) :
    Decoded p types (Local.decoder p types limit h) x
      (actorImage x t.tid (attached v regs (t.deps.get ptr)) x.st.status)
      ⟨t.tid,.ordLoad l o n⟩ t := by
  have length : ds.length = n := by
    refine Eq.trans ?_ (Provenance.readSize bytes)
    cases ty with
    | data => cases tags
    | bits => exact (congrArg List.length tags).trans (List.length_map _)
    | pack => exact (congrArg List.length tags.2).trans (Provenance.length (Provenance.slotBytes tags.1))
  obtain ⟨_,len,_⟩ := option_bind_some bind
  have count : (regs.map (flag types t.funcId)).length = vs.length :=
    (List.length_map _).trans (Nat.beq_eq.mp (SoundnessControl.passed len))
  have tid : v.tid = t.tid := by
    obtain ⟨_,_,_,id⟩ := Values.bind (t := {t with expr := next})
      (valuesMap off count) ((Ren.thread p types).refl _) bind
    exact id
  refine readDecoded live ((attachedTid _ _).trans tid) length labels ?_
  intro η r rel
  refine ⟨Local.loadResult p.wordWidth {r with expr := next} ty ptr regs,?_,?_⟩
  · rw [cmd rel,Local.loadOp,tyEq]
    dsimp only [Bind.bind,Option.bind]
    rw [show ThreadState.ptr {r with expr := next} ptr = _ from rel.ptr ptrEq,size]
    rfl
  intro cells data
  obtain ⟨w,run,pair,_⟩ := Values.bind (t := {t with expr := next})
    (valuesMap off count) (rel.next next) bind
  refine ⟨attached w regs (r.deps.get ptr),?_,pair.attached (rel.deps.1 ptr) regs,?_⟩
  · rw [Local.loadResult,data,Option.bind_eq_bind,Option.bind_some]
    have dec := loadValues tags ok η.symm
    cases ty <;> dsimp only at dec ⊢
    case pack => rw [dec,Option.bind_eq_bind,Option.bind_some,run]; rfl
    all_goals
      obtain ⟨_,raw,eq⟩ := option_bind_some dec
      rw [raw,Option.bind_eq_bind,Option.bind_some,eq,Option.bind_eq_bind,Option.bind_some,run]
      rfl
  rw [attachedTid]
  exact η.tidIso.injective ((Eq.trans pair.2.2.1 tid).trans (Eq.symm rel.2.2.1))

section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem interpretLoad {ptr regs}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x)
    (prov : Prov.ProvInv p types env x.st g x.labels.1 x.labels.2)
    (pc : (∃ one cap ts feat pk next, t.expr = .step (.mem (.load ptr one cap ts feat regs pk)) next) ∨
      (∃ one cap out ts feat pk next, t.expr = .step (.mem (.take ptr one cap out ts feat regs pk)) next))
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have site := pc
  have trace := act.trace
  rcases pc with ⟨_,_,_,_,_,next,pc⟩ | ⟨_,_,_,_,_,_,next,pc⟩
  all_goals
    rw [pc] at trace
    obtain ⟨out,edge,tail⟩ := trace.step_inv
    have mark : Marked types t.funcId out := fun _ _ get => flagAt act.ty tail.1 get
    obtain ⟨⟨_,_,_,_⟩,_,data⟩ := option_bind_some edge
    have off := mark.loaded data
    rw [transition,pc] at tr
    change Conc.load p.wordWidth ft x.st {t with expr := next} ptr regs = _ at tr
    obtain ⟨ty,tyEq,tr⟩ := option_bind_some tr
    cases ty <;> try contradiction
    rename_i ty own lo hi
    obtain ⟨⟨l,o⟩,ptrEq,tr⟩ := option_bind_some tr
    obtain ⟨n,size,tr⟩ := option_bind_some tr
    obtain ⟨xs,ds,vis,bytes,labels,tags⟩ := Prov.ProvInv.read_load act.wf.verified
      act.wf.collected act.idx act.valid prov act.get act.live act.ty (by
        rcases site with ⟨_,_,_,_,_,_,eq⟩ | ⟨_,_,_,_,_,_,_,eq⟩
        · exact .inl ⟨_,_,_,_,_,_,_,eq⟩
        exact .inr ⟨_,_,_,_,_,_,_,_,eq⟩) tyEq ptrEq size
    obtain ⟨ys,rd,tr⟩ := option_bind_some tr
    have seen := ViewHeap.readBytesAtView_of_caughtUp inv.model.ok vis.caught
    cases rd.symm.trans (seen.trans bytes)
    obtain ⟨vs,ok,tr⟩ := option_bind_some tr
    obtain ⟨u,bind,tr⟩ := option_bind_some tr
    rw [loadAttach inv.slices inv.model.origins] at tr
    cases tr
    refine loadDecoded (next := next) ?_ act.choice.1 tyEq ptrEq size bytes labels ?_ ok bind off
    · intro η r rel
      dsimp only [Local.decoder]
      rw [Local.instruction,rel.fn,act.ty]
      dsimp only
      rw [rel.pc,pc,← rel.fn]
      rfl
    cases ty with
    | bits => exact tags
    | data => cases tags
    | pack =>
      obtain ⟨_,enc,eq,dec⟩ := tags
      cases ok.symm.trans dec
      exact ⟨enc,eq⟩
end

private theorem Related.zero (rel : Related p types η r t) (i) :
    Related p types η (r.set i .zeroSlot) (t.set i .zeroSlot) :=
  rel.set (by unfold atFlag; split <;> rfl)

private theorem Related.field (rel : Related p types η r t) (l o ptr d one f) :
    Related p types η (r.field (η.locIso.inv l) o ptr d one f) (t.field l o ptr d one f) :=
  Related.zero (rel.derived (by
    unfold atFlag; split <;> exact congrArg (fun k => RawVal.ptr k _) (η.locIso.right_inv l)) _) _

private def fields (t : ThreadState) (l o ptr : Nat) (fs : List ((Nat × Nat) × FieldLayout)) :=
  fs.foldl (fun u ((d,one),f) => u.field l o ptr d one f) t

private theorem Related.fieldsRel (rel : Related p types η r t) (l o ptr fs) :
    Related p types η (fields r (η.locIso.inv l) o ptr fs) (fields t l o ptr fs) ∧
    (fields t l o ptr fs).tid = t.tid := by
  induction fs generalizing r t with
  | nil => exact ⟨rel,rfl⟩
  | cons hd _ ih => exact ih (rel.field l o ptr hd.1.1 hd.1.2 hd.2)

private def indexBytes (ww : WordWidth) (disc : DiscSpec) (bs : List ByteVal) : Option Nat :=
  match disc,bs with
  | .nicheZero _,.ptrByte (.ptr ..) _ :: _ => some 1
  | _,_ => do discArm ww disc (← bs.mapM Local.raw)

private theorem indexBytes_eq {disc xs ds i} {h : RawHeap}
    (tags : DiscTags ww h disc xs ds) (read : discArm ww disc xs = some i)
    (len : xs.length = (Verify.discRange ww disc 0).2) (η : Naming) :
    ds.length = xs.length ∧ indexBytes ww disc (ds.map (ByteVal.rename η)) = some i := by
  rcases tags with rfl | ⟨d,l,o,rfl,rfl,enc⟩
  · refine ⟨List.length_map _,?_⟩
    rw [renameRaw]
    have raw := rawRound xs
    cases disc <;> cases xs <;> unfold indexBytes <;> rw [raw] <;> exact read
  rw [(Placement.niche) len,ite_eq_right ((Placement.ByteTagWf.ptrNonzero) enc)] at read
  cases read
  exact ⟨by simpa only [Provenance.slotData,Provenance.slot,List.append_nil] using
    Provenance.length (Provenance.slotBytes enc),by cases ww <;> rfl⟩

private def matchFields (specs : MatchArmSpecs) (i : Nat) (fs : List FieldLayout)
    (ds : List ((Nat × Nat) × FieldLayout)) : Prop :=
  match specs with
  | .cell _ => ds = []
  | .pool ss => ∃ a, listGet ss i = some a ∧ ds = a.zip fs

private theorem matchResult {cl : ContainerLayout} {l o ptr specs arms cells bs i arm next ds}
    (data : Local.takeBytes cells = some bs) (read : indexBytes ww cl.disc bs = some i)
    (sel : listGet cl.arms i = some arm) (dst : listGet arms i = some next)
    (valid : matchFields specs i arm.fields ds) :
    Local.matchResult ww t cl l o ptr specs arms cells =
      some {fields t l o ptr ds with expr := next} := by
  rw [Local.matchResult,data,Option.bind_eq_bind,Option.bind_some]
  unfold indexBytes at read
  dsimp only
  split
  case' h_1 =>
    rename_i disc hd
    rw [hd] at read
    cases read
    rw [Option.bind_eq_bind,Option.bind_some,sel]
  case' h_2 =>
    rename_i bad
    split at read
    · exact False.elim (bad _ _ _ _ _ (by assumption) rfl)
    obtain ⟨_,raw,armEq⟩ := option_bind_some read
    rw [raw,Option.bind_eq_bind,Option.bind_some,armEq,Option.bind_eq_bind,Option.bind_some,sel]
  all_goals
    cases specs with
    | cell =>
      cases valid
      dsimp only
      rw [dst]; rfl
    | pool =>
      obtain ⟨a,ok,rfl⟩ := valid
      dsimp only
      rw [ok]
      dsimp only [Bind.bind,Option.bind,pure]
      rw [dst]; rfl

section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem interpretMatch {k ptr one cap specs arms}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x) (ext : p.hasExtern = false)
    (prov : Prov.ProvInv p types env x.st g x.labels.1 x.labels.2)
    (pc : t.expr = .branch (.brMatch k ptr one cap specs) arms)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨_,_,_,run,ghost⟩ := stepConc_ghost (mmio := zeroMmio) (ext := noExtern)
    (limit := limit) act.wf.verified act.wf.collected act.idx act.valid ext act.choice
  cases run.symm.trans (act.run tr)
  rw [transition,pc] at tr
  obtain ⟨⟨j,y,u,ev⟩,narrowed,tr⟩ := option_bind_some tr
  obtain ⟨next,dst,tr⟩ := option_bind_some tr
  cases tr
  change matchArm p ft x.st t k ptr specs = _ at narrowed
  obtain ⟨ty,tty,narrowed⟩ := option_bind_some narrowed
  cases ty <;> try contradiction
  rename_i ty own lo hi
  cases ty <;> try contradiction
  obtain ⟨_,_,narrowed⟩ := option_bind_some narrowed
  obtain ⟨cl,decl,narrowed⟩ := option_bind_some narrowed
  obtain ⟨⟨l,o⟩,get,narrowed⟩ := option_bind_some narrowed
  obtain ⟨xs,read,narrowed⟩ := option_bind_some narrowed
  obtain ⟨i,disc,narrowed⟩ := option_bind_some narrowed
  obtain ⟨arm,sel,narrowed⟩ := option_bind_some narrowed
  have shape : ∃ fs, matchFields specs i arm.fields fs ∧
      (j,z,u,e) = (i,x.st,fields t l o ptr fs,ConcAction.ordLoad l
        (o+(Verify.discRange p.wordWidth cl.disc 0).1) (Verify.discRange p.wordWidth cl.disc 0).2) := by
    cases own <;> cases specs <;> try contradiction
    · obtain ⟨_,_,eq⟩ := option_bind_some narrowed
      cases eq; exact ⟨[],rfl,rfl⟩
    obtain ⟨ds,ok,narrowed⟩ := option_bind_some narrowed
    obtain ⟨_,_,eq⟩ := option_bind_some narrowed
    cases eq; exact ⟨_,⟨ds,ok,rfl⟩,rfl⟩
  obtain ⟨fs,valid,eq⟩ := shape
  cases eq
  have nz := (ghost.access.load _ _ _ rfl).1
  obtain ⟨ys,ds,vis,bytes,labels,tags⟩ := Prov.ProvInv.read_match act.wf.verified
    act.wf.collected act.idx act.valid prov act.get act.live pc decl get nz
  cases read.symm.trans ((ViewHeap.readBytesAtView_of_caughtUp inv.model.ok vis.caught).trans bytes)
  have discOk := indexBytes_eq tags disc (Provenance.readSize bytes)
  have id := (Related.fieldsRel ((Ren.thread p types).refl t) l o ptr fs).2
  refine readDecoded (v := {fields t l o ptr fs with expr := next}) act.choice.1 id
    ((discOk .id).1.trans (Provenance.readSize bytes)) labels ?_
  intro η r rel
  refine ⟨Local.matchResult p.wordWidth r cl (η.locIso.inv l) o ptr specs arms,?_,?_⟩
  · dsimp only [Local.decoder]
    rw [Local.instruction,rel.fn,act.ty]
    dsimp only
    rw [rel.pc,pc]
    dsimp only
    rw [decl,Option.bind_eq_bind,Option.bind_some,rel.ptr get]
    rfl
  intro cells data
  have pair := ((rel.fieldsRel l o ptr fs).1.next next)
  exact ⟨_,matchResult data (discOk η.symm).2 sel dst valid,pair,
    η.tidIso.injective ((Eq.trans pair.2.2.1 id).trans (Eq.symm rel.2.2.1))⟩
end

private def latest (hs : History) (n : Nat) := hs.foldl (fun m h => max m h.1.ts) n

private theorem latestNames {as bs : History} (rel : Ren.labelledMessage.seq.rel η as bs) (n) :
    latest as n = latest bs n := by
  induction as generalizing bs n with
  | nil => cases bs <;> first | rfl | cases rel
  | cons a as ih =>
    cases bs with
    | nil => cases rel
    | cons b bs =>
      have ts : a.1.ts = b.1.ts := congrArg (fun z => z.2.1) rel.1.2.2.2.1
      unfold latest
      rw [List.foldl_cons,List.foldl_cons,ts]
      exact ih rel.2 _

private theorem latestByte {h : RawHeap} {ms zs} (tags : RealizesMsgs p.wordWidth h zs ms) (l o n) :
    latest ((ms.zip zs).filter (fun m => m.1.covers l o)) n =
      max n ((historyView ms).get (l,o)) := by
  induction ms generalizing zs n with
  | nil => rw [historyView,View.get_empty,Nat.max_zero]; rfl
  | cons m ms ih =>
    cases zs with
    | nil => cases tags
    | cons _ zs =>
      rw [List.zip_cons_cons,List.filter_cons,historyView_cons,View.get_join]
      by_cases cov : m.covers l o = true
      · rw [ite_eq_left cov]
        obtain ⟨eq,lo,hi⟩ := MemMsg.covers_iff.mp cov
        subst l
        rw [MemMsg.stamp,View.get_range_in lo hi]
        exact (ih tags.2 (max n m.ts)).trans (by rw [Nat.max_assoc,Nat.max_comm m.ts])
      rw [ite_eq_right cov,ih tags.2,MemMsg.stamp,View.get_range_out,Nat.max_zero]
      rintro i lo hi eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact cov (MemMsg.covers_iff.mpr ⟨rfl,lo,hi⟩)

private theorem localTime {l o n vs}
    (tags : RealizesMsgs p.wordWidth x.st.heap.raw x.labels.2 x.st.heap.msgs)
    (ops : Operands p types η x.st x.labels (Local.span (η.locIso.inv l) o n) vs) :
    Local.stamp vs = x.st.heap.maxTsRange l o n := by
  suffices ∀ acc, vs.foldl (fun m u => latest u.history m) acc =
      max acc (x.st.heap.maxTsRange l o n) by
    exact (this 0).trans (Nat.zero_max _)
  intro acc
  unfold ViewHeap.maxTsRange
  induction n generalizing o vs acc with
  | zero =>
    cases vs <;> first | exact (Nat.max_zero _).symm | cases ops
  | succ n ih =>
    have span : Local.span (η.locIso.inv l) o (n+1) =
        .byte (η.locIso.inv l) o :: Local.span (η.locIso.inv l) (o+1) n := by
      apply List.ext_getElem?
      intro i
      unfold Local.span
      cases i with
      | zero => rw [List.getElem?_map,List.getElem?_range (Nat.zero_lt_succ _)]; rfl
      | succ i =>
        rw [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_map]
        by_cases lt : i < n
        · rw [List.getElem?_range (Nat.succ_lt_succ lt),List.getElem?_range lt,
            Option.map_some,Option.map_some,Nat.succ_eq_add_one,← Nat.add_assoc,Nat.add_right_comm o i 1]
        have le := Nat.le_of_not_gt lt
        rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.succ_le_succ le),
          List.getElem?_eq_none (by rw [List.length_range]; exact le)]
        rfl
    rw [span] at ops
    cases vs with
    | nil => cases ops
    | cons v vs =>
      have pair : Ren.labelledMessage.seq.rel η v.history
          ((x.st.heap.msgs.zip x.labels.2).filter
            (fun m => m.1.covers (η.locIso.fwd (η.locIso.inv l)) o)) := ops.1.2.2.2
      rw [η.locIso.right_inv] at pair
      rw [List.foldl_cons,latestNames pair,latestByte tags,ih ops.2,View.maxRange,Nat.max_assoc]
      rfl

private theorem spanHistory {l o n vs i}
    (ops : Operands p types η x.st x.labels (Local.span l o n) vs) (lt : i < n) :
    ∃ a, vs[i]? = some a ∧ Ren.labelledMessage.seq.rel η a.history
      ((x.st.heap.msgs.zip x.labels.2).filter (fun m => m.1.covers (η.locIso.fwd l) (o+i))) := by
  have pair := matchesGet ops i
  rw [Local.span,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range]; exact lt),
    List.getElem_range,Option.map_some] at pair
  cases h : vs[i]? <;> rw [h] at pair <;> cases pair
  rename_i a read
  exact ⟨_,rfl,read.2.2.2⟩

private theorem rangeNames {l k o n ts} (eq : η.locIso.fwd l = k) :
    Ren.view.rel η (View.range l o n ts) (View.range k o n ts) := by
  subst k
  intro i j
  change (View.range l o n ts).get (i,j) =
    (View.range (η.locIso.fwd l) o n ts).get (η.locIso.fwd i,j)
  by_cases inside : i = l ∧ o ≤ j ∧ j < o+n
  · obtain ⟨rfl,lo,hi⟩ := inside
    rw [View.get_range_in lo hi,View.get_range_in lo hi]
  rw [View.get_range_out,View.get_range_out]
  · rintro b lo hi h
    obtain ⟨a,rfl⟩ := Prod.mk.inj h
    exact inside ⟨η.locIso.injective a,lo,hi⟩
  rintro b lo hi h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact inside ⟨rfl,lo,hi⟩

private def writeByte (m : MemMsg) (ds : List ByteVal) (vs : List Cell) (k j : Nat) :
    Option Cell := do
  guard (m.covers k j)
  let old ← vs[j-m.off]?
  return {byte := ds[j-m.off]?, history := (m,ds)::old.history}

private theorem writeByteResult {m b : MemMsg} {ds es : List ByteVal} {vs}
    (pair : Ren.labelledMessage.rel η (m,ds) (b,es))
    (size : m.bytes.length = ds.length) (len : ds.length = es.length)
    (bytes : b.bytes.length = es.length)
    (ops : Operands p types η x.st x.labels (Local.span m.loc m.off ds.length) vs)
    (msg : y.st.heap.msgs = b :: x.st.heap.msgs) (zs : y.labels.2 = es :: x.labels.2)
    (tags : y.labels.1 = Provenance.put x.labels.1 b.loc b.off es) (k j : Nat) :
    match writeByte m ds vs k j with
    | none => y.get (.byte (η.locIso.fwd k) j) = x.get (.byte (η.locIso.fwd k) j)
    | some a => ReadsAs p types η y.st y.labels (.byte k j) a := by
  have loc : η.locIso.fwd m.loc = b.loc := pair.1
  have off : m.off = b.off := congrArg Prod.fst pair.2.2.2.1
  dsimp only [ReadsAs,Image.get,Place.atName,readCell]
  rw [msg,zs,tags,List.zip_cons_cons,List.filter_cons]
  have same : b.covers (η.locIso.fwd k) j = m.covers k j := by
    unfold MemMsg.covers
    rw [← loc,← off,bytes,← len,← size]
    simp only [show η.locIso.fwd m.loc = η.locIso.fwd k ↔ m.loc = k from
      ⟨η.locIso.injective,congrArg _⟩]
  rw [same]
  unfold writeByte
  by_cases yes : m.covers k j = true
  · rw [ite_eq_left yes,yes]
    obtain ⟨rfl,lo,hi⟩ := MemMsg.covers_iff.mp yes
    have eq := Nat.add_sub_of_le lo
    have lt : j - m.off < ds.length := by
      rw [← size]; exact Nat.lt_of_add_lt_add_left (eq.symm ▸ hi : m.off+(j-m.off) < _)
    obtain ⟨a,get,old⟩ := spanHistory (x := x) ops lt
    rw [eq] at old
    dsimp only [guard,ite_true,Bind.bind,Option.bind,pure]
    rw [get]
    have atByte := Provenance.inside (m := x.labels.1) (l := b.loc) (o := m.off)
      (ds := es) _ (len ▸ lt)
    rw [eq,off] at atByte
    rw [loc,atByte,off] at *
    exact ⟨.none,rfl,matchesGet (R := Ren.byte.rel η) pair.2.2.2.2 _,pair,old⟩
  rw [ite_eq_right yes]
  have out : η.locIso.fwd k ≠ b.loc ∨ j < b.off ∨ b.off + es.length ≤ j := by
    by_cases ne : η.locIso.fwd k = b.loc
    · by_cases lo : b.off ≤ j
      · exact .inr (.inr (Nat.le_of_not_gt fun hi => yes (same ▸ MemMsg.covers_iff.mpr
          ⟨ne.symm,lo,by rw [bytes]; exact hi⟩)))
      exact .inr (.inl (Nat.lt_of_not_ge lo))
    exact .inl ne
  rw [Provenance.outside out]
  rw [Bool.eq_false_iff.mpr yes]
  rfl

private def paintMsg (l o tid : Nat) (ds : List ByteVal) (pos : 0 < ds.length)
    (vs : List Cell) : MemMsg :=
  ⟨l,o,ds.map (fun d => (Local.raw d).getD 0),by rw [List.length_map]; exact pos,
    Local.stamp vs + 1,Nat.zero_lt_succ _,.empty,false,0,tid⟩

private def paintCmd (t : ThreadState) (_ptr l o : Nat) (ds : List ByteVal)
    (pos : 0 < ds.length) : Command :=
  .ordinary ⟨Local.span l o ds.length,fun vs i =>
    let m := paintMsg l o t.tid ds pos vs
    match i with
    | .byte k j => writeByte m ds vs k j
    | _ => Local.actor (t.wrote m.stamp) i,fun _ => none⟩

private theorem paintOp {ptr l base ds} (get : t.ptr ptr = some (l,base))
    (delta) (pos : 0 < List.length ds) :
    Local.storeOp t ptr delta ds = some (paintCmd t ptr l (base+delta) ds pos) := by
  rw [Local.storeOp,get]
  dsimp only [Bind.bind,Option.bind]
  split
  · rfl
  rename_i bad
  rw [List.length_map] at bad
  contradiction

private theorem paintWrites {ptr l o ds pos ts n} {vs : List Cell} {i a}
    (size : ds.length = n)
    (hit : (paintCmd t ptr l o ds pos).output t.tid x.st.heap.raw.nextLoc x.st.nextTid vs i = some a) :
    Touch p.wordWidth x.st ⟨t.tid,.ordStore l o n ts⟩ t true i := by
  cases i with
  | block => contradiction
  | thread k =>
    change Local.actor _ (.thread k) = some a at hit
    unfold Local.actor at hit
    split at hit <;> try contradiction
    rename_i eq; exact .inl (Place.thread.inj eq)
  | byte k j =>
    change writeByte (paintMsg l o t.tid ds pos vs) ds vs k j = some a at hit
    obtain ⟨_,gd,_⟩ := option_bind_some hit
    obtain ⟨eq,lo,hi⟩ := MemMsg.covers_iff.mp (SoundnessControl.passed gd)
    dsimp only [paintMsg] at eq lo hi
    rw [List.length_map,size] at hi
    subst k
    exact .inl ⟨o,n,.head _,lo,hi⟩

private theorem byteNames (η : Naming) (ds : List ByteVal) :
    Ren.byte.seq.rel η (ds.map (ByteVal.rename η.symm)) ds := by
  induction ds with
  | nil => trivial
  | cons d _ ih => exact ⟨Ren.byte.symm (η := η.symm) (a := d) (b := d.rename η.symm) rfl,ih⟩

private theorem paintBlock {h h' : RawHeap} {l o bs} (write : h.writeBytes l o bs = some h') (k) :
    (h'.getBlock k).map (fun b => (b.size,b.align,b.isStatic,b.isStack,b.alive)) =
    (h.getBlock k).map (fun b => (b.size,b.align,b.isStatic,b.isStack,b.alive)) := by
  have eq := (writtenShape write).2.2.2 k
  cases a : h.getBlock k <;> cases b : h'.getBlock k <;> rw [a,b] at eq <;> try cases eq
  rename_i d f
  have strip (u : AllocBlock) :
      ((shape u).size,(shape u).align,(shape u).isStatic,(shape u).isStack,(shape u).alive) =
        (u.size,u.align,u.isStatic,u.isStack,u.alive) := by unfold shape; split <;> rfl
  rw [Option.map_some,Option.map_some,← strip f,← strip d,Option.some.inj eq]

private theorem paintRecord {ptr l o ds es bs pos} {m : MemMsg} {vs : List Cell}
    (rel : Related p types η r t) (names : Ren.byte.seq.rel η ds es)
    (size : ds.length = es.length) (len : es.length = List.length bs)
    (ops : Operands p types η x.st x.labels (Local.span (η.locIso.inv l) o ds.length) vs)
    (tags : RealizesMsgs p.wordWidth x.st.heap.raw x.labels.2 x.st.heap.msgs)
    (loc : m.loc = l) (off : m.off = o) (bytes : m.bytes = bs) (tid : m.tid = t.tid)
    (ts : m.ts = x.st.heap.maxTsRange l o bs.length + 1)
    (plain : m.relView = .empty) (atom : m.isAtomic = false) (phase : m.phaseId = 0)
    (live : y.st.status = .running)
    (threads : y.st.threads = x.st.threads.insert t.tid (t.wrote m.stamp))
    (write : x.st.heap.raw.writeBytes l o bs = some y.st.heap.raw)
    (msg : y.st.heap.msgs = m :: x.st.heap.msgs) (zs : y.labels.2 = es :: x.labels.2)
    (out : y.labels.1 = Provenance.put x.labels.1 l o es) :
    Record p types x y η r.tid (paintCmd r ptr (η.locIso.inv l) o ds pos) vs := by
  let b := paintMsg (η.locIso.inv l) o r.tid ds pos vs
  have time : b.ts = m.ts := by
    change Local.stamp vs + 1 = _
    rw [localTime (x := x) tags ops,size,len,ts]
  have key : η.locIso.fwd b.loc = m.loc := (η.locIso.right_inv l).trans loc.symm
  have count : b.bytes.length = ds.length := List.length_map _
  have length : m.bytes.length = es.length := (congrArg List.length bytes).trans len.symm
  have pair : Ren.labelledMessage.rel η (b,ds) (m,es) := by
    refine ⟨key,Eq.trans rel.2.2.1 tid.symm,?_,?_,names⟩
    · change Ren.view.rel η View.empty m.relView
      rw [plain]; intro _ _; rfl
    change (o,b.ts,false,0) = (m.off,m.ts,m.isAtomic,m.phaseId)
    rw [off,time,atom,phase]
  have view : Ren.view.rel η b.stamp m.stamp := by
    unfold MemMsg.stamp
    rw [count,size,← length,time,off]
    exact rangeNames key
  refine ⟨live,?_⟩
  intro i
  cases i with
  | byte k j =>
    rw [← loc,← off] at out
    exact writeByteResult pair count size length ops msg zs out k j
  | block k =>
    change readCell y.st y.labels (.block (η.locIso.fwd k)) = _
    dsimp only [readCell,Image.get,Place.atName]
    rw [paintBlock write]
  | thread k =>
    have post : Related p types η (r.wrote b.stamp) (t.wrote m.stamp) := rel.advance view
    have result := actorCell (x := x) (t := t) (status := y.st.status) post rfl (.thread k)
    dsimp only [paintCmd,Command.output,ReadsAs,Image.get,readCell,Place.atName,actorImage] at result ⊢
    rw [threads]
    exact result

private theorem interpretStore {h : RawHeap} {z : ConcState} {e : ConcAction}
    {next ptr delta bs ds}
    (live : x.st.status = .running)
    (tags : RealizesMsgs p.wordWidth x.st.heap.raw x.labels.2 x.st.heap.msgs)
    (size : List.length ds = List.length bs)
    (payload : Local.payload p types t = some ds)
    (cmd : ∀ {η r}, Related p types η r t →
      Local.decoder p types limit h r = (Local.storeOp {r with expr := next} ptr delta
        (ds.map (ByteVal.rename η.symm))).getD (Local.simple r))
    (tr : store x.st {t with expr := next} ptr delta bs = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  obtain ⟨⟨l,base⟩,get,tr⟩ := option_bind_some tr
  obtain ⟨⟨heap,m⟩,put,tr⟩ := option_bind_some tr
  cases tr
  change t.ptr ptr = _ at get
  unfold ViewHeap.writeOrdinary? at put
  split at put <;> try contradiction
  rename_i pos
  obtain ⟨raw,write,eq⟩ := mapHit put
  cases eq
  have positive (η : Naming) : 0 < (ds.map (ByteVal.rename η.symm)).length := by
    rw [List.length_map,size]; exact pos
  have run {η r} (rel : Related p types η r t) :
      Local.decoder p types limit h r = paintCmd {r with expr := next} ptr
        (η.locIso.inv l) (base+delta) _ (positive η) := by
    rw [cmd rel,paintOp (t := {r with expr := next}) (rel.ptr get) delta (positive η)]
    rfl
  have here := run ((Ren.thread p types).refl t)
  unfold Interprets
  apply decoded
  · rw [here]; trivial
  · rw [here]; intro bad; cases bad
  · rw [here]; intro i mem
    obtain ⟨j,lt,rfl⟩ := spanPlace mem
    rw [List.length_map,size] at lt
    exact .inr (.inl ⟨base+delta,bs.length,.head _,Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩)
  · unfold patch
    rw [here]
    intro i a hit
    exact paintWrites (p := p) (x := x) (t := {t with expr := next}) ((List.length_map _).trans size) hit
  · rw [here]; exact ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
  · rw [here]; exact (writtenShape write).2.2.1.symm
  · rw [here]; rfl
  intro η _ _ _ _ r rel vs ops
  rw [run rel] at ops
  rw [here,run rel]
  refine ⟨rfl,rfl,?_⟩
  let msg : MemMsg := ⟨l,base+delta,bs,pos,x.st.heap.maxTsRange l (base+delta) bs.length + 1,
    Nat.zero_lt_succ _,.empty,false,0,t.tid⟩
  have writer : Local.writer p types t = ds := by rw [Local.writer,payload]; rfl
  refine paintRecord (m := msg) (Related.next rel next) (byteNames η ds) (List.length_map _) size ops
    tags rfl rfl rfl rfl rfl rfl rfl rfl live rfl write rfl ?_ ?_
  · change Local.writer p types t :: x.labels.2 = _
    rw [writer]
  change Provenance.put x.labels.1 l (base+delta) (Local.writer p types t) = _
  rw [writer]

section
open Verify
variable {fn : Nat} {ctx out : Ctx}

private theorem Marked.slotInputs {k ps pv slots o bs} (ok : Marked types fn ctx)
    (vals : Prov.CallRows.Opening.slotDeps ctx k ps pv slots o = some bs) :
    (slots.map (flag types fn)).any id = false := by
  unfold Prov.CallRows.Opening.slotDeps at vals
  generalize 0 = j at vals
  induction slots generalizing j bs with
  | nil => rfl
  | cons d slots ih =>
    rw [List.zipIdx_cons,mapM_cons] at vals
    obtain ⟨_,hd,vals⟩ := option_bind_some vals
    obtain ⟨_,tl,_⟩ := option_bind_some vals
    obtain ⟨v,get,hd⟩ := option_bind_some hd
    obtain ⟨_,gd,_⟩ := option_bind_some hd
    have eq := of_decide_eq_true (SoundnessControl.passed gd)
    rw [List.map_cons,List.any_cons,ok _ _ get,eq,ih _ tl]
    rfl

private theorem Marked.packIn {pd k ps pv tag slots tok ds owner} (ok : Marked types fn ctx)
    (run : packIn ctx pd k ps pv tag slots tok = some (ds,owner,out)) :
    (slots.map (flag types fn)).any id = false ∧ ∀ i, tag = some i → flag types fn i = false := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => ctx.isV r (.packTag k ps pv o)))
        Prov.CallRows.Opening.slotDeps ctx k ps pv slots o >>=
          Prov.CallRows.Opening.afterSlots ctx pd k ps pv tok o)
          = some (ds,owner,out)) :
      (slots.map (flag types fn)).any id = false ∧ ∀ i, tag = some i → flag types fn i = false := by
    obtain ⟨_,tg,step⟩ := option_bind_some step
    obtain ⟨bs,vals,_⟩ := option_bind_some step
    constructor
    · exact ok.slotInputs vals
    rintro i rfl
    exact ok _ _ (of_decide_eq_true (SoundnessControl.passed tg))
  cases tag with
  | some d =>
    dsimp only at run
    cases get : ctx.val d <;> rw [get] at run <;> try cases run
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
        cases get : ctx.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : ctx.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run


private theorem Marked.access {ptr one cap ts feat dst ty dep owner} (ok : Marked types fn ctx)
    (run : access env ctx ptr one cap ts feat dst true = some (ty,dep,owner,out)) :
    Marked types fn out := by
  obtain ⟨⟨_,o,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  case some.cell =>
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,bind,eq⟩ := option_bind_some run
    cases eq
    exact ok.back ((Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_inv (Ctx.useC_iff.mp use)).2.2.1).symm
  case none.cell =>
    obtain ⟨c,capEq,run⟩ := option_bind_some run
    cases c <;> try contradiction
    rename_i mode
    cases mode <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq; exact ok
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases eq; exact ok

private theorem storeFlags {ft : FuncTypes} {ptr one cap ts feat dst ty dep owner y rs tok}
    (typed : types.get fn = some ft) (ag : ft.Agrees ctx)
    (edge : access env ctx ptr one cap ts feat dst true = some (ty,dep,owner,y))
    (run : dataIn env y ty rs tok = some out) :
    (rs.map (flag types fn)).any id = false := by
  have ok : Marked types fn ctx := fun _ _ h => flagAt typed ag h
  have mark := ok.access edge
  cases ty with
  | data => contradiction
  | bits =>
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have args := (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2
    obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
    cases rs with
    | nil => rfl
    | cons i rs =>
      cases rs <;> try contradiction
      rw [List.zip_cons_cons,List.all_cons] at all
      have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp all).1
      rw [List.map_cons,List.any_cons,mark _ _ eq]; rfl
  | pack =>
    cases rs <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,pk,_⟩ := option_bind_some run
    exact (mark.packIn pk).1
end

section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem storedData {ptr ty own lo hi rs vs bs}
    (val : ft.valTy ptr = some (.ptr ty own lo hi))
    (off : (rs.map (flag types t.funcId)).any id = false)
    (read : rs.mapM t.regs.find? = some vs) (enc : encode p.wordWidth h ty vs = some bs) :
    ∃ ds, List.length ds = bs.length ∧ Local.storeData p.wordWidth ft t ptr rs = some ds ∧
      ∀ {η r}, Related p types η r t →
        Local.storeData p.wordWidth ft r ptr rs = some (ds.map (ByteVal.rename η.symm)) := by
  cases ty with
  | data => cases vs <;> cases enc
  | pack k ps reps =>
    refine ⟨_,Provenance.length (Provenance.slotBytes enc),?_,?_⟩
    · rw [Local.storeData,val]
      dsimp only [Bind.bind,Option.bind]
      rw [read]; rfl
    intro η r rel
    rw [renameSlots]
    rw [Local.storeData,val]
    dsimp only [Bind.bind,Option.bind]
    rw [rel.dataList off,read]; rfl
  | bits rep unaligned =>
    have raw (η : Naming) : encode p.wordWidth {} (.bits rep unaligned) (vs.map η.mapVal) = some bs := by
      cases rep <;> cases vs <;> try cases enc
      all_goals rename_i a vs; cases vs <;> cases a <;> exact enc
    have same : encode p.wordWidth {} (.bits rep unaligned) vs = some bs := by
      cases rep <;> cases vs <;> first | exact enc | skip
      all_goals rename_i a vs; cases vs <;> cases a <;> exact enc
    refine ⟨bs.map ByteVal.raw,List.length_map _,?_,?_⟩
    · rw [Local.storeData,val]
      dsimp only [Bind.bind,Option.bind]
      rw [read]
      dsimp only [Option.bind]
      rw [same]; rfl
    intro η r rel
    rw [renameRaw]
    rw [Local.storeData,val]
    dsimp only [Bind.bind,Option.bind]
    rw [rel.dataList off,read,Option.map_some]
    dsimp only [Option.bind]
    rw [raw]; rfl

private theorem interpretPut {ptr rs}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x)
    (pc : (∃ one cap ts feat next, t.expr = .step (.mem (.store ptr one cap ts feat rs)) next) ∨
      (∃ one cap out ts feat tok next, t.expr = .step (.mem (.put ptr one cap out ts feat rs tok)) next))
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have trace := act.trace
  rcases pc with ⟨_,_,_,_,next,pc⟩ | ⟨_,_,_,_,_,_,next,pc⟩
  all_goals
    rw [pc] at trace
    obtain ⟨out,edge,_⟩ := trace.step_inv
    obtain ⟨⟨_,_,_,_⟩,access,data⟩ := option_bind_some edge
    have off := storeFlags act.ty trace.agrees access data
    rw [transition,pc] at tr
    obtain ⟨ty,tyEq,tr⟩ := option_bind_some tr
    cases ty <;> try contradiction
    obtain ⟨vs,read,tr⟩ := option_bind_some tr
    obtain ⟨bs,enc,tr⟩ := option_bind_some tr
    obtain ⟨ds,len,raw,other⟩ := storedData (p := p) tyEq off read enc
    refine interpretStore (next := next) (ptr := ptr) (delta := 0) act.choice.1 inv.tags.2 len ?_ ?_ tr
    · rw [Local.payload,act.ty]
      dsimp only
      rw [pc]
      exact raw
    intro η r rel
    dsimp only [Local.decoder]
    rw [Local.instruction,rel.fn,act.ty]
    dsimp only
    rw [rel.pc,pc]
    have pay : Local.payload p types r = some (ds.map (ByteVal.rename η.symm)) := by
      rw [Local.payload,rel.fn,act.ty]
      dsimp only
      rw [rel.pc,pc]
      exact other rel
    dsimp only
    rw [pay]
    rfl

private theorem interpretTag {k i ptr one cap out next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x)
    (pc : t.expr = .step (.mem (.putTag k i ptr one cap out)) next)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  obtain ⟨cl,get,tr⟩ := option_bind_some tr
  let d := Verify.discRange p.wordWidth cl.disc i
  have pay {r : ThreadState} (eq : r.expr = t.expr) (fn : r.funcId = t.funcId) :
      Local.payload p types r = some ((encodeBytesNat d.2 i).map ByteVal.raw) := by
    rw [Local.payload,fn,act.ty]
    dsimp only
    rw [eq,pc]
    dsimp only
    rw [get]; rfl
  dsimp only at tr
  split at tr
  · rename_i empty
    cases tr
    have code {r : ThreadState} (eq : r.expr = t.expr) (fn : r.funcId = t.funcId) :
        Local.decoder p types limit h r = Local.simple {r with expr := next} := by
      dsimp only [Local.decoder]
      rw [Local.instruction,fn,act.ty]
      dsimp only
      rw [eq,pc,← fn]
      dsimp only
      rw [get]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left empty]; rfl
    refine simpleDecoded (x := x) (t := t) (v := {t with expr := next}) (stop := none)
      (status := x.st.status) rfl ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩
      (code rfl rfl) rfl ?_
    intro η _ _ r rel
    exact ⟨_,none,code (Related.pc rel) (Related.fn rel),Related.next rel next,act.choice.1⟩
  rename_i pos
  refine interpretStore (next := next) (ptr := ptr) (delta := d.1) act.choice.1 inv.tags.2
    (List.length_map _) (pay rfl rfl) ?_ tr
  intro η r rel
  dsimp only [Local.decoder]
  rw [Local.instruction,rel.fn,act.ty]
  dsimp only
  rw [rel.pc,pc,← rel.fn]
  dsimp only
  rw [get]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_right pos,pay rel.pc rel.fn,renameRaw]
end

private theorem noneMarked {α} {xs : List α} {f : α → Bool} :
    (xs.map f).any id = false ↔ ∀ i ∈ xs, f i = false := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.map_cons,List.any_cons,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨hd,tl⟩ i mem
      cases mem with
      | head => exact hd
      | tail _ rest => exact tl _ rest
    intro all
    exact ⟨all _ (.head _),fun _ m => all _ (.tail _ m)⟩

private def DataRegs (types : ProgTypes) (fn : FuncId) (rs : List Nat) :=
  (rs.map (flag types fn)).any id = false

private theorem DataRegs.atReg {fn rs} (off : DataRegs types fn rs) {i} (mem : i ∈ rs) :
    flag types fn i = false := noneMarked.mp off _ mem

private theorem DataRegs.sub {fn rs ss} (off : DataRegs types fn rs) (sub : ss ⊆ rs) :
    DataRegs types fn ss := by
  exact noneMarked.mpr (fun _ m => off.atReg (sub m))

private theorem Related.dataMoves (rel : Related p types η r t) {ds rs}
    (dst : DataRegs types t.funcId ds) (src : DataRegs types t.funcId rs)
    (ok : t.moves ds rs = some v) :
    ∃ w, r.moves ds rs = some w ∧ Related p types η w v ∧ v.tid = t.tid := by
  apply rel.moves _ ok
  obtain ⟨_,len,_⟩ := option_bind_some ok
  have masks {xs} (off : DataRegs types t.funcId xs) :
      xs.map (flag types t.funcId) = List.replicate xs.length false := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.length_cons,List.replicate_succ,off.atReg (.head _),
        ih (off.sub (fun _ m => .tail _ m))]
  rw [masks dst,masks src,Nat.beq_eq.mp (SoundnessControl.passed len)]

private theorem Related.number (rel : Related p types η r t) {i} (off : flag types t.funcId i = false)
    (n) : Related p types η (r.number i n) (t.number i n) := rel.set (by rw [off]; rfl)

private theorem Related.split (rel : Related p types η r t) {a b d} (n m)
    (off : flag types t.funcId a = false) (endOff : flag types t.funcId d = false) :
    Related p types η (r.splitIndex a b d n m) (t.splitIndex a b d n m) :=
  ((rel.number off n).zero b).number endOff _

private theorem zeros (zs : List Nat) (p types η) :
    ∀ {w u}, Related p types η w u →
      Related p types η (zs.foldl (fun a z => a.set z .zeroSlot) w)
        (zs.foldl (fun a z => a.set z .zeroSlot) u) ∧
        (zs.foldl (fun a z => a.set z .zeroSlot) u).tid = u.tid := by
  induction zs with
  | nil => intro b d pair; exact ⟨pair,rfl⟩
  | cons i _ ih => intro b d pair; exact ih (Related.zero pair i)

private theorem Related.unpack (rel : Related p types η r t) {rs ds zs}
    (src : DataRegs types t.funcId rs) (dst : DataRegs types t.funcId ds)
    (ok : t.unpack rs ds zs = some v) :
    ∃ w, r.unpack rs ds zs = some w ∧ Related p types η w v ∧ v.tid = t.tid := by
  obtain ⟨u,move,ok⟩ := option_bind_some ok
  cases ok
  obtain ⟨w,run,pair,id⟩ := rel.dataMoves dst (src.sub (List.take_subset _ _)) move
  refine ⟨_,by rw [ThreadState.unpack,run]; rfl,?_⟩
  exact ⟨(zeros zs p types η pair).1,(zeros zs p types η pair).2.trans id⟩

section
open Verify

private theorem armPlain {pd a} (ok : validArm env pd a = true) {v} (mem : v ∈ a.valTypes) :
    v.isThreadId = false := by
  cases v <;> try rfl
  rename_i h
  unfold validArm at ok
  have present {α} {x : Option α} (yes : x.isSome = true) : ∃ v, x = some v := by
    cases x <;> first | exact ⟨_,rfl⟩ | cases yes
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,ext,run⟩ := option_bind_some run
  obtain ⟨_,check,_⟩ := option_bind_some run
  have guardOk := SoundnessControl.passed gd
  simp only [Bool.and_eq_true] at guardOk
  have empty := List.isEmpty_iff.mp guardOk.1.1.1.1
  iterate 2 obtain ⟨_,_,ext⟩ := option_bind_some ext
  cases ext
  have valid := (Bool.and_eq_true_iff.mp (SoundnessControl.allOk (SoundnessControl.passed check)
    _ (List.mem_append_left _ mem))).2
  have closed := (Bool.and_eq_true_iff.mp valid).1
  change (a.existsQuant.handles ++ []).contains h = true at closed
  rw [empty] at closed
  cases closed

private theorem depPlain {v w : V} {d} (ok : depVal d v = some w) (plain : v.isThreadId = false) :
    w.isThreadId = false := by
  unfold depVal at ok
  split at ok <;> try split at ok <;> try contradiction
  all_goals cases ok; first | rfl | exact plain

private theorem armValues {pd a ps wit ds vs zs cs} (valid : validArm env pd a = true)
    (run : armTypes ps a wit ds = some (vs,zs,cs)) :
    (vs.map ValTy.isThreadId).any id = false := by
  have inv := SoundnessMemPack.armInv run
  apply noneMarked.mpr
  intro v hv
  obtain ⟨i,get⟩ := indexOfMem hv
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [inv.count] at lt
  obtain ⟨u,hit,dep⟩ := inv.value _ _ (List.getElem?_eq_getElem lt)
  cases hit.symm.trans get
  apply depPlain dep
  have off := armPlain valid (List.getElem_mem lt)
  generalize a.valTypes[i] = ty at off ⊢
  cases ty <;> first | rfl | cases off

private theorem roPlain {r ps a q ds i v w}
    (ok : Ro.value env r ps a q ds (v,i) = some w) : w.isThreadId = false := by
  cases v <;> try contradiction
  case' ptr _ owner _ _ => cases owner
  all_goals
    dsimp only [Ro.value] at ok
    repeat first | obtain ⟨_,_,ok⟩ := option_bind_some ok | (split at ok <;> try contradiction)
    all_goals repeat first | (split at ok <;> try contradiction) | obtain ⟨_,_,ok⟩ := option_bind_some ok
    all_goals try (split at ok <;> try contradiction)
    all_goals cases ok; rfl

private theorem projected {pd a ps q ds owner vs zs cs} (valid : validArm env pd a = true)
    (run : Prov.CallRows.Opening.projectArm env a ps q ds owner = some (vs,zs,cs)) :
    (vs.map ValTy.isThreadId).any id = false := by
  cases owner with
  | own => obtain ⟨_,_,run⟩ := option_bind_some run; exact armValues valid run
  | ro pool =>
    have pr := roArmTypes_sound (r := pool) (a := a) (ps := ps) (q := q) (ds := ds) run
    apply noneMarked.mpr
    intro v hv
    obtain ⟨i,get⟩ := indexOfMem hv
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [(mapM_inv pr.values).1,List.length_zipIdx] at lt
    obtain ⟨u,hit,dep⟩ := pr.atIndex (List.getElem?_eq_getElem lt)
    cases hit.symm.trans get
    exact roPlain dep
end

private def Replay (p : Prog) (types : ProgTypes) (h : RawHeap) (s z : ConcState)
    (t v : ThreadState) (e : ConcAction) (op : ThreadState → Option Change)
    (kind : ConcAction) :=
  z = s ∧ e = kind ∧ v.tid = t.tid ∧
  ∀ {η r}, Related p types η r t →
    ∃ w, op r = some (isolated h,w,kind) ∧ Related p types η w v

private theorem padded {ds : List Nat} (off : DataRegs types t.funcId ds) (rel : Related p types η r t) :
    Related p types η (ds.foldl (fun u i => u.set i (.word 0)) r)
      (ds.foldl (fun u i => u.set i (.word 0)) t) ∧
    (ds.foldl (fun u i => u.set i (.word 0)) t).tid = t.tid ∧
    (ds.foldl (fun u i => u.set i (.word 0)) t).funcId = t.funcId := by
  induction ds generalizing r t with
  | nil => exact ⟨rel,rfl,rfl⟩
  | cons i ds ih =>
    rw [List.foldl_cons,List.foldl_cons]
    unfold DataRegs at off
    rw [List.map_cons,List.any_cons,Bool.or_eq_false_iff] at off
    exact ih off.2 (rel.set (by rw [show flag types t.funcId i = false from off.1]; rfl))

section
open Verify
variable {ft : FuncTypes} {h : RawHeap} {z : ConcState} {e : ConcAction}
  {ctx out : Ctx}

private def PureMem (p : Prog) (types : ProgTypes) (limit : Nat) (h : RawHeap) (s z : ConcState)
    (t v : ThreadState) (e : ConcAction) (ft : FuncTypes) (op : MemOp) :=
  Replay p types h s z t v e (fun r => Conc.memory p ft limit {tid := r.tid} (isolated h) r op) .pure

private theorem replayPack {k ps i pv wits tag slots tok rs zs cs}
    (idx : index p = some env) (ver : verifyProg p = .ok ())
    (typed : types.get t.funcId = some ft) (ag : ft.Agrees ctx) (mark : Marked types t.funcId out)
    (edge : Verify.memory env ctx (.mkPack k ps i pv wits tag slots tok rs zs cs) = some out)
    (tr : Conc.memory p ft limit c s t (.mkPack k ps i pv wits tag slots tok rs zs cs) = some (z,v,e)) :
    PureMem p types limit h s z t v e ft (.mkPack k ps i pv wits tag slots tok rs zs cs) := by
  obtain ⟨pd,get,edge⟩ := option_bind_some edge
  obtain ⟨arm,sel,edge⟩ := option_bind_some edge
  obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨⟨vals,zeros,caps⟩,proj,edge⟩ := option_bind_some edge
  obtain ⟨_,args,edge⟩ := option_bind_some edge
  obtain ⟨_,_,pack⟩ := option_bind_some edge
  obtain ⟨slotsOff,tagOff⟩ := mark.pack pack
  rw [listGet_eq] at sel
  have valid := (Static.pack_valid idx (SoundnessMemPack.checkedPacks idx ver) get).2 arm
    (List.mem_of_getElem? sel)
  have src : DataRegs types t.funcId rs := by
    unfold DataRegs
    rw [flagsOfArgs typed ag (Bool.and_eq_true_iff.mp (SoundnessControl.passed args)).1]
    exact armValues valid proj
  have off : DataRegs types t.funcId slots := slotsOff
  obtain ⟨_,look,tr⟩ := option_bind_some tr
  obtain ⟨_,guarded,tr⟩ := option_bind_some tr
  obtain ⟨u,move,tr⟩ := option_bind_some tr
  cases tr
  have dst := off.sub (List.take_subset rs.length slots)
  obtain ⟨_,_,_,id⟩ := Related.dataMoves ((Ren.thread p types).refl t) dst src move
  have rest : DataRegs types u.funcId (slots.drop rs.length) := by
    obtain ⟨_,_,m⟩ := option_bind_some move
    obtain ⟨_,_,m⟩ := option_bind_some m
    cases m; exact off.sub (List.drop_subset _ _)
  refine ⟨rfl,rfl,?_,?_⟩
  · have eq := (padded rest ((Ren.thread p types).refl u)).2.1.trans id
    cases tag <;> exact eq
  intro η r rel
  obtain ⟨_,run,pair,_⟩ := rel.dataMoves dst src move
  dsimp only
  refine ⟨_,by rw [Conc.memory,look,Option.bind_eq_bind,Option.bind_some,guarded,
    Option.bind_eq_bind,Option.bind_some,run]; rfl,?_⟩
  obtain ⟨hp,_,fn⟩ := padded rest pair
  cases tag with
  | none => exact hp
  | some d =>
    apply hp.number
    rw [fn]
    obtain ⟨_,_,m⟩ := option_bind_some move
    obtain ⟨_,_,m⟩ := option_bind_some m
    cases m; exact tagOff d rfl

private theorem replayOpen {k ps pv q slots tok ds zs cs}
    (idx : index p = some env) (ver : verifyProg p = .ok ())
    (pre : Marked types t.funcId ctx) (mark : Marked types t.funcId out)
    (edge : Verify.memory env ctx (.openPack k ps pv q slots tok ds zs cs) = some out)
    (tr : Conc.memory p ft limit c s t (.openPack k ps pv q slots tok ds zs cs) = some (z,v,e)) :
    PureMem p types limit h s z t v e ft (.openPack k ps pv q slots tok ds zs cs) := by
  obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,inp,proj,bind⟩ := Prov.CallRows.Opening.openInv edge
  have valid := (Static.pack_valid idx (SoundnessMemPack.checkedPacks idx ver) get).2 arm
    (by rw [arms]; exact .head _)
  have src := (pre.packIn inp).1
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨_,vals,bind⟩ := option_bind_some bind
  obtain ⟨_,zeros,bind⟩ := option_bind_some bind
  obtain ⟨_,_,caps⟩ := option_bind_some bind
  obtain ⟨_,_,zeros⟩ := option_bind_some zeros
  have dst : DataRegs types t.funcId ds := by
    unfold DataRegs
    rw [((mark.caps caps).ports zeros).1.binds vals]
    exact projected valid proj
  obtain ⟨_,unpack,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨_,_,_,id⟩ := Related.unpack ((Ren.thread p types).refl t) src dst unpack
  refine ⟨rfl,rfl,id,?_⟩
  intro η r rel
  obtain ⟨_,run,pair,_⟩ := rel.unpack src dst unpack
  dsimp only
  exact ⟨_,by rw [Conc.memory,run]; rfl,pair⟩
end

private def PtrRegs (ctx : Verify.Ctx) (t : ThreadState) :=
  ∀ {i ty own lo hi}, ctx.val i = some (.ptr ty own lo hi) → ∃ l o, t.ptr i = some (l,o)

private theorem nextPtrs {ft a next} (act : SoundnessControl.Active p types s c t env g a ft) :
    PtrRegs a.ctx {t with expr := next} := by
  intro i ty own lo hi get
  obtain ⟨v,read,sat,_⟩ := act.act.regsSat _ _ get
  cases v <;> try cases sat
  change ∃ l o, t.ptr i = some (l,o)
  rw [ThreadState.ptr,read]
  exact ⟨_,_,rfl⟩

private def copyPtr (t : ThreadState) (d i l o : Nat) :=
  {t with regs := t.regs.insert d (.ptr l o),
          deps := t.deps.set d (t.deps.get i) (t.deps.get_le i)}

private theorem movesPtr {i l o} (get : t.ptr i = some (l,o)) (d) :
    t.moves [d] [i] = some (copyPtr t d i l o) := by
  obtain ⟨a,hit,eq⟩ := option_bind_some get
  cases a <;> try contradiction
  cases eq
  rw [ThreadState.moves,List.zip_cons_cons]
  dsimp only
  rw [List.foldlM_cons]
  dsimp only
  rw [hit]
  rfl

private theorem Related.copyPtr (rel : Related p types η r t) (d i l o) :
    Related p types η (Det.copyPtr r d i (η.locIso.inv l) o) (Det.copyPtr t d i l o) :=
  (rel.bind (by unfold atFlag; split <;>
    exact congrArg (fun k => RawVal.ptr k o) (η.locIso.right_inv l))).withDeps
      (rel.deps.set d (rel.deps.1 i) _ _)

section
open Verify
variable {ft : FuncTypes} {h : RawHeap} {z : ConcState} {e : ConcAction}
  {ctx out : Ctx}

private theorem replayGhost {op next} (safe : Safe (.step (.ghost op) next))
    (ptrs : PtrRegs ctx t) (pre : Marked types t.funcId ctx) (mark : Marked types t.funcId out)
    (edge : Verify.ghost env ctx op = some out)
    (tr : Conc.ghost p.wordWidth ft s t op = some (z,v,e)) :
    Replay p types h s z t v e (fun r => Conc.ghost p.wordWidth ft (isolated h) r op) .ghost := by
  have atom := safe.2.2.1
  cases op <;> try cases atom
  case castPosVal d eq i sym =>
    obtain ⟨⟨_,_⟩,_,edge⟩ := option_bind_some edge
    obtain ⟨val,get,edge⟩ := option_bind_some edge
    obtain ⟨_,cast,bind⟩ := option_bind_some edge
    have same : flag types t.funcId d = flag types t.funcId i := by
      rw [(mark.bind bind).2,pre _ _ get]
      cases val <;> cases cast <;> rfl
    obtain ⟨_,move,tr⟩ := option_bind_some tr
    cases tr
    have flags : [d].map (flag types t.funcId) = [i].map (flag types t.funcId) :=
      congrArg (fun b => [b]) same
    obtain ⟨_,_,_,id⟩ := Related.moves ((Ren.thread p types).refl t) flags move
    refine ⟨rfl,rfl,id,?_⟩
    intro η r rel
    obtain ⟨_,run,pair,_⟩ := rel.moves flags move
    exact ⟨_,by dsimp only [Conc.ghost]; rw [run]; rfl,pair⟩
  case castMem _ d i _ _ _ _ | uncastMem d i _ =>
    have get : ∃ l o, t.ptr i = some (l,o) := by
      try rename_i caps; cases caps
      all_goals
        obtain ⟨val,get,edge⟩ := option_bind_some edge
        cases val <;> try contradiction
        exact ptrs get
    obtain ⟨l,o,get⟩ := get
    rw [Conc.ghost,movesPtr get] at tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    exact ⟨_,by dsimp only [Conc.ghost]; rw [movesPtr (rel.ptr get)]; rfl,rel.copyPtr d i l o⟩
  case deposit d _ i _ _ =>
    obtain ⟨⟨l,o⟩,get,tr⟩ := option_bind_some tr
    rw [movesPtr get] at tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    exact ⟨_,by dsimp only [Conc.ghost]; rw [rel.ptr get,movesPtr (rel.ptr get)]; rfl,rel.copyPtr d i l o⟩
  case alignStep | alignWeaken =>
    cases tr
    exact ⟨rfl,rfl,rfl,fun rel => ⟨_,rfl,Related.zero rel _⟩⟩
  all_goals cases tr; exact ⟨rfl,rfl,rfl,fun rel => ⟨_,rfl,rel⟩⟩
end

section
open Verify
variable {ft : FuncTypes} {h : RawHeap} {z : ConcState} {e : ConcAction}
  {ctx out : Ctx}

private theorem replayLength {op : MemOp}
    (other : match op with
      | .splitCut .. | .splitIdxPos .. | .lenJoin .. | .lenBytes .. | .oneLen .. | .zeroLen .. => True
      | _ => False)
    (pre : Marked types t.funcId ctx) (mark : Marked types t.funcId out)
    (edge : Verify.memory env ctx op = some out)
    (tr : Conc.memory p ft limit c s t op = some (z,v,e)) :
    PureMem p types limit h s z t v e ft op := by
  cases op <;> try cases other
  case splitCut a b _ i n | splitIdxPos a _ b _ _ i n =>
    obtain ⟨ty,get,edge⟩ := option_bind_some edge
    cases ty <;> try contradiction
    obtain ⟨_,gd,edge⟩ := option_bind_some edge
    obtain ⟨_,_,edge⟩ := option_bind_some edge
    have result := mark.binds edge
    have src : flag types t.funcId i = false :=
      pre _ _ (of_decide_eq_true (SoundnessControl.passed gd))
    have len : flag types t.funcId n = false := pre _ _ get
    obtain ⟨j,atI,tr⟩ := option_bind_some tr
    obtain ⟨k,atN,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    refine ⟨_,by dsimp only [Conc.memory]; rw [rel.nat src,rel.nat len,atI,atN]; rfl,?_⟩
    first
    | exact (rel.number (List.cons.inj result).1 _).number
        (List.cons.inj (List.cons.inj result).2).1 _
    | exact rel.split _ _ (List.cons.inj result).1
        (List.cons.inj (List.cons.inj (List.cons.inj result).2).2).1
  case lenJoin d i j =>
    obtain ⟨ty,get,edge⟩ := option_bind_some edge
    cases ty <;> try contradiction
    obtain ⟨ty,get',edge⟩ := option_bind_some edge
    cases ty <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some edge
    obtain ⟨_,ri,tr⟩ := option_bind_some tr
    obtain ⟨_,rj,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    exact ⟨_,by dsimp only [Conc.memory]; rw [rel.nat (pre _ _ get),rel.nat (pre _ _ get'),ri,rj]; rfl,
      rel.number (mark.bind bind).2 _⟩
  case lenBytes =>
    obtain ⟨ty,get,edge⟩ := option_bind_some edge
    cases ty <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some edge
    obtain ⟨_,ri,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    exact ⟨_,by dsimp only [Conc.memory]; rw [rel.nat (pre _ _ get),ri]; rfl,
      rel.number (mark.bind bind).2 _⟩
  case oneLen d _ | zeroLen d _ _ _ =>
    have off : flag types t.funcId d = false := by
      first
      | obtain ⟨_,_,edge⟩ := option_bind_some edge
        obtain ⟨ty,_,edge⟩ := option_bind_some edge
      | obtain ⟨ty,_,edge⟩ := option_bind_some edge
      cases ty <;> try contradiction
      all_goals exact (mark.bind edge).2
    cases tr
    exact ⟨rfl,rfl,rfl,fun rel => ⟨_,rfl,Related.number rel off _⟩⟩

private theorem replayMem {op next} (plain : Plain (.step (.mem op) next))
    (idx : index p = some env) (ver : verifyProg p = .ok ())
    (typed : types.get t.funcId = some ft) (ag : ft.Agrees ctx) (ptrs : PtrRegs ctx t)
    (mark : Marked types t.funcId out)
    (statics : s.heap.raw.staticLocs = h.staticLocs) (codes : s.heap.raw.codeAddrs = h.codeAddrs)
    (bound : ∀ sid l, s.heap.raw.staticLocs.lookup sid = some l → l < h.nextLoc)
    (edge : Verify.memory env ctx op = some out)
    (tr : Conc.memory p ft limit c s t op = some (z,v,e)) :
    z = s ∧ e = .pure ∧ v.tid = t.tid ∧
    ∀ {η r}, (∀ l, l < h.nextLoc → η.locIso.fwd l = l) → Related p types η r t →
      ∃ w, Conc.memory p ft limit {tid := r.tid} (isolated h) r op = some (isolated h,w,.pure) ∧
        Related p types η w v := by
  have pre : Marked types t.funcId ctx := fun _ _ hit => flagAt typed ag hit
  cases op <;> try contradiction
  case mkPack =>
    obtain ⟨u,b,id,run⟩ := replayPack (h := h) idx ver typed ag mark edge tr
    exact ⟨u,b,id,fun _ => run⟩
  case openPack =>
    obtain ⟨u,b,id,run⟩ := replayOpen (h := h) idx ver pre mark edge tr
    exact ⟨u,b,id,fun _ => run⟩
  case splitCut | splitIdxPos | lenJoin | lenBytes | oneLen | zeroLen =>
    obtain ⟨u,b,id,run⟩ := replayLength (h := h) (op := _) (by trivial) pre mark edge tr
    exact ⟨u,b,id,fun _ => run⟩
  case ptrSplit a b stride i n _ =>
    obtain ⟨ty,_,edge⟩ := option_bind_some edge
    cases ty <;> try contradiction
    obtain ⟨_,_,edge⟩ := option_bind_some edge
    obtain ⟨_,part,_⟩ := option_bind_some edge
    obtain ⟨ty,get,part⟩ := option_bind_some part
    cases ty <;> try contradiction
    have len : flag types t.funcId n = false := pre _ _ get
    obtain ⟨⟨l,o⟩,atI,tr⟩ := option_bind_some tr
    rw [movesPtr atI] at tr
    obtain ⟨_,eq,tr⟩ := option_bind_some tr
    cases eq
    obtain ⟨j,read,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r _ rel
    refine ⟨_,?_,(rel.copyPtr a i l o).derived (a := .ptr (η.locIso.inv l) (o+stride*j)) (by
      unfold atFlag; split <;> exact congrArg (fun k => RawVal.ptr k _) (η.locIso.right_inv l)) _⟩
    rw [Conc.memory,rel.ptr atI,movesPtr (rel.ptr atI),rel.nat len,read]; rfl
  case ptrJoin d i _ | mkClosure d _ _ i _ _ _ =>
    have rd : ∃ l o, t.ptr i = some (l,o) := by
      first
      | obtain ⟨ty,get,edge⟩ := option_bind_some edge
        cases ty <;> try contradiction
        exact ptrs get
      | obtain ⟨⟨_,_,_,_⟩,addr,_⟩ := option_bind_some edge
        exact ptrs (SoundnessMemPack.addressInv addr).1
    obtain ⟨l,o,rd⟩ := rd
    rw [Conc.memory,movesPtr rd] at tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r _ rel
    exact ⟨_,by rw [Conc.memory,movesPtr (rel.ptr rd)]; rfl,rel.copyPtr d i l o⟩
  case ptrField =>
    obtain ⟨⟨l,o⟩,rd,tr⟩ := option_bind_some tr
    obtain ⟨_,decl,tr⟩ := option_bind_some tr
    obtain ⟨_,arm,tr⟩ := option_bind_some tr
    obtain ⟨_,field,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r _ rel
    refine ⟨_,?_,rel.field l o _ _ _ _⟩
    rw [Conc.memory,rel.ptr rd]
    dsimp only [Bind.bind,Option.bind]
    rw [decl]
    dsimp only [Option.bind]
    rw [arm]
    dsimp only [Option.bind]
    rw [field]; rfl
  case staticPtr ptr len _ _ sid =>
    iterate 3 obtain ⟨_,_,edge⟩ := option_bind_some edge
    have off : flag types t.funcId len = false := (List.cons.inj (List.cons.inj (mark.binds edge)).2).1
    obtain ⟨_,st,tr⟩ := option_bind_some tr
    obtain ⟨l,loc,tr⟩ := option_bind_some tr
    obtain ⟨_,stride,tr⟩ := option_bind_some tr
    obtain ⟨_,gd,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r fix rel
    have name := fix l (bound _ _ loc)
    rw [statics] at loc
    refine ⟨_,?_,(rel.set (i := ptr) (a := .ptr l 0) (by
      unfold atFlag; split <;> exact congrArg (fun k => RawVal.ptr k 0) name)).number off _⟩
    rw [Conc.memory,st]
    dsimp only [isolated,isolatedHeap,Bind.bind,Option.bind]
    rw [loc]
    dsimp only [Option.bind]
    rw [stride]
    dsimp only [Option.bind]
    rw [gd]; rfl
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
    obtain ⟨_,addr,tr⟩ := option_bind_some tr
    cases tr
    rw [codes] at addr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r _ rel
    exact ⟨_,by dsimp only [Conc.memory,isolated,isolatedHeap]; rw [addr]; rfl,
      rel.number (mark.bind edge).2 _⟩
end

private theorem Related.packArm {tag slots disc i} (rel : Related p types η r t)
    (src : DataRegs types t.funcId slots) (tg : ∀ j, tag = some j → flag types t.funcId j = false)
    (ok : Conc.packArm t tag slots disc = some i) : Conc.packArm r tag slots disc = some i := by
  cases disc with
  | unit => exact ok
  | tag =>
    cases tag with
    | none => contradiction
    | some j => exact (rel.nat (tg j rfl)).trans ok
  | nicheZero =>
    obtain ⟨j,get,rest⟩ := option_bind_some ok
    rw [Conc.packArm,get,Option.bind_eq_bind,Option.bind_some,
      rel.nat (src.atReg (List.mem_of_getElem? ((Verify.listGet_eq ..).symm.trans get)))]
    exact rest
  | nicheNull =>
    obtain ⟨j,get,rest⟩ := option_bind_some ok
    obtain ⟨val,read,last⟩ := option_bind_some rest
    rw [Conc.packArm,get,Option.bind_eq_bind,Option.bind_some,
      rel.data (src.atReg (List.mem_of_getElem? ((Verify.listGet_eq ..).symm.trans get))),read]
    cases val <;> first | exact last | contradiction

section
open Verify SoundnessControl
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem selectedPack {fn f ctx cond arms y ls arm vals zeros caps} {idx : Nat} {spec : OpenPackArmSpec}
    (typed : types.get fn = some ft)
    (trace : TypeReplay.CheckedExpr env f ft ctx (.branch cond arms))
    (run : Verify.narrow env ctx arms.length cond = some (y,ls))
    (hit : ls[idx]? = some arm)
    (len : spec.valDsts.length = List.length vals)
    (bind : armOf (spec.valDsts ++ spec.zeroWitDsts) (vals ++ zeros) spec.capDsts caps
      spec.binders = some arm)
    (off : (vals.map ValTy.isThreadId).any id = false) :
    DataRegs types fn spec.valDsts := by
  obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected trace run ((listGet_eq ..).trans hit)
  have flags := selectedFlags typed sel
  obtain ⟨_,gd,eq⟩ := option_bind_some bind
  cases eq
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed gd)).1
  dsimp only at flags
  rw [List.map_fst_zip (Nat.le_of_eq count),List.map_snd_zip (Nat.le_of_eq count.symm),
    List.map_append,List.map_append] at flags
  have prefixEq := congrArg (List.take spec.valDsts.length) flags
  have left : (spec.valDsts.map (flag types fn)).length = spec.valDsts.length := List.length_map _
  have right : (vals.map ValTy.isThreadId).length = spec.valDsts.length :=
    (List.length_map _).trans len.symm
  rw [← left,List.take_left,left,← right,List.take_left] at prefixEq
  unfold DataRegs
  rw [prefixEq,off]

private def BranchReplay (p : Prog) (types : ProgTypes) (h : RawHeap) (s z : ConcState)
    (t v : ThreadState) (e : ConcAction) (ft : FuncTypes) (op : NarrowCond) (i : Nat) :=
  z = s ∧ e = .branch i ∧ v.tid = t.tid ∧
  ∀ {η r}, Related p types η r t →
    ∃ w, Conc.narrow p ft {tid := r.tid} (isolated h) r op =
      some (i,isolated h,w,.branch i) ∧ Related p types η w v

private theorem replayOpenBranch {k ps pv tag slots tok specs arms i}
    (act : SoundnessControl.Active p types s c t env g a ft)
    (pc : t.expr = .branch (.brOpenPack k ps pv tag slots tok specs) arms)
    (tr : Conc.narrow p ft c s t (.brOpenPack k ps pv tag slots tok specs) = some (i,z,v,e)) :
    BranchReplay p types h s z t v e ft (.brOpenPack k ps pv tag slots tok specs) i := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
  have narrow := run
  obtain ⟨pd,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,_⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run
  cases eq
  have pre : Marked types t.funcId a.ctx := fun _ _ hit => flagAt act.ty trace.agrees hit
  obtain ⟨src,tg⟩ := pre.packIn inp
  obtain ⟨_,decl,tr⟩ := option_bind_some tr
  cases decl.symm.trans ((index_packs act.idx _).symm.trans get)
  obtain ⟨j,disc,tr⟩ := option_bind_some tr
  obtain ⟨spec,atSpec,tr⟩ := option_bind_some tr
  obtain ⟨_,unpack,tr⟩ := option_bind_some tr
  cases tr
  have hit := (listGet_eq ..).symm.trans atSpec
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed gd)).2
  obtain ⟨arm,sel⟩ := SoundnessBranch.sized hit (Nat.le_of_eq count.symm)
  obtain ⟨branch,atArm,step⟩ := (mapM_inv map).2 _ _ (SoundnessBranch.zipIndex sel hit)
  have valid := (Static.pack_valid act.idx (SoundnessMemPack.checkedPacks act.idx act.wf.verified)
    get).2 arm (List.mem_of_getElem? sel)
  let finish := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (Prov.CallRows.Opening.projectArm env arm ps spec.binders deps o >>= finish) =
      some branch := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Prov.CallRows.Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨_,_,_⟩,proj,edge⟩ := option_bind_some norm
  obtain ⟨_,len,bind⟩ := option_bind_some edge
  have dst := selectedPack (spec := spec) act.ty trace narrow atArm
    (Nat.beq_eq.mp (passed len)) bind (projected valid proj)
  obtain ⟨_,_,_,id⟩ := Related.unpack ((Ren.thread p types).refl t) src dst unpack
  refine ⟨rfl,rfl,id,?_⟩
  intro η r rel
  obtain ⟨_,run,pair,_⟩ := rel.unpack src dst unpack
  refine ⟨_,?_,pair⟩
  simp only [Conc.narrow,decl,rel.packArm src tg disc,atSpec,run,Option.bind_eq_bind,Option.bind_some]
  rfl
end

section
open Verify SoundnessControl
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem firstFlag {fn f ctx cond arms y ls d ty}
    (typed : types.get fn = some ft)
    (trace : TypeReplay.CheckedExpr env f ft ctx (.branch cond arms))
    (run : Verify.narrow env ctx arms.length cond = some (y,ls))
    (hit : listGet ls 0 = some {vs := [(d,ty)]}) :
    flag types fn d = ty.isThreadId := by
  obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected trace run hit
  exact (List.cons.inj (selectedFlags typed sel)).1

private def binaryResult (s : ConcState) (t : ThreadState) (b : Bool) (v : ThreadState) :
    Nat × Change :=
  if b then (0,s,v,.branch 0) else (1,s,t,.branch 1)

private theorem testMove {op i d src b}
    (same : flag types t.funcId d = flag types t.funcId src)
    (machine : ∀ {η r} (st : ConcState) (ch : SchedChoice), Related p types η r t →
      Conc.narrow p ft ch st r op = do
        return binaryResult st r b (← r.moves [d] [src]))
    (tr : Conc.narrow p ft c s t op = some (i,z,v,e)) :
    BranchReplay p types h s z t v e ft op i := by
  rw [machine s c ((Ren.thread p types).refl t)] at tr
  obtain ⟨u,move,tr⟩ := option_bind_some tr
  have flags : [d].map (flag types t.funcId) = [src].map (flag types t.funcId) :=
    congrArg (fun b => [b]) same
  obtain ⟨_,_,_,id⟩ := Related.moves ((Ren.thread p types).refl t) flags move
  cases b <;> cases tr
  all_goals
    refine ⟨rfl,rfl,by first | rfl | exact id,?_⟩
    intro η r rel
    obtain ⟨_,run,pair,_⟩ := rel.moves flags move
    rw [machine _ _ rel,run]
    first | exact ⟨_,rfl,rel⟩ | exact ⟨_,rfl,pair⟩

private theorem replayCompare {op arms i}
    (act : SoundnessControl.Active p types s c t env g a ft)
    (pc : t.expr = .branch op arms)
    (kind : match op with | .brNz .. | .brLt .. | .brLe .. => True | _ => False)
    (tr : Conc.narrow p ft c s t op = some (i,z,v,e)) :
    BranchReplay p types h s z t v e ft op i := by
  have trace := act.trace
  rw [pc] at trace
  have pre : Marked types t.funcId a.ctx := fun _ _ hit => flagAt act.ty trace.agrees hit
  cases op <;> try contradiction
  case brNz src d =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    have val := trace.agrees.values _ _ get
    cases ty <;> try contradiction
    case bits rep =>
      cases rep <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      cases run
      have off : flag types t.funcId src = false := pre _ _ get
      have dst := firstFlag (d := d) (ty := .nz) act.ty trace narrow rfl
      obtain ⟨n,read,_⟩ := option_bind_some tr
      refine testMove (b := n != 0) (dst.trans off.symm) ?_ tr
      intro η r st ch rel
      rw [Conc.narrow,rel.nat off,read,val]; rfl
    case len =>
      have off : flag types t.funcId src = false := pre _ _ get
      rw [Conc.narrow,val] at tr
      obtain ⟨n,read,tr⟩ := option_bind_some tr
      dsimp only [Bind.bind,Option.bind] at tr
      split at tr <;> rename_i test <;> cases tr
      all_goals
        refine ⟨rfl,rfl,rfl,?_⟩
        intro η r rel
        rw [Conc.narrow,rel.nat off,read,val]
        dsimp only [Bind.bind,Option.bind]
        first
        | rw [ite_eq_left test]; exact ⟨_,rfl,rel.zero d⟩
        | rw [ite_eq_right test]; exact ⟨_,rfl,rel⟩
  case brLt src len d | brLe src len d =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    rename_i stride lo hi
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    have off : flag types t.funcId src = false := pre _ _ (of_decide_eq_true (passed gd))
    have num : flag types t.funcId len = false := pre _ _ get
    obtain ⟨m,read,tail⟩ := option_bind_some tr
    obtain ⟨n,bound,_⟩ := option_bind_some tail
    first
    | have dst := firstFlag (d := d) (ty := .idx stride lo hi) act.ty trace narrow rfl
      refine testMove (b := decide (m < n)) (dst.trans off.symm) ?_ tr
    | have dst := firstFlag (d := d) (ty := .cut stride lo hi) act.ty trace narrow rfl
      refine testMove (b := decide (m ≤ n)) (dst.trans off.symm) ?_ tr
    intro η r st ch rel
    rw [Conc.narrow,rel.nat off,rel.nat num,read,bound]; rfl
end

section
open Verify SoundnessControl
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem replayBranch {op arms i} (base : s.caps = fun _ => false)
    (act : SoundnessControl.Active p types s c t env g a ft)
    (pc : t.expr = .branch op arms) (safe : Safe t.expr) (plain : Plain t.expr)
    (tr : Conc.narrow p ft c s t op = some (i,z,v,e)) :
    BranchReplay p types h s z t v e ft op i := by
  have addr := safe.2.2.2
  have trace := act.trace
  rw [pc] at trace addr plain
  have pre : Marked types t.funcId a.ctx := fun _ _ hit => flagAt act.ty trace.agrees hit
  cases op <;> try contradiction
  case brOpenPack => exact replayOpenBranch act pc tr
  case brNz | brLt | brLe => exact replayCompare act pc trivial tr
  case brHasFeat =>
    rw [Conc.narrow,base] at tr
    cases tr
    exact ⟨rfl,rfl,rfl,fun rel => ⟨_,rfl,rel⟩⟩
  case brSwitch src _ =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    have off : flag types t.funcId src = false := pre _ _ get
    obtain ⟨_,read,tr⟩ := option_bind_some tr
    cases tr
    refine ⟨rfl,rfl,rfl,?_⟩
    intro η r rel
    exact ⟨_,by rw [Conc.narrow,rel.nat off,read]; rfl,rel⟩
  case brDivLen src stride d =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    rename_i n lo hi
    cases n <;> try contradiction
    rename_i n
    cases n <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    have off : flag types t.funcId src = false := pre _ _ get
    have dst := firstFlag (d := d) (ty := .len stride lo hi) act.ty trace narrow rfl
    obtain ⟨k,read,tr⟩ := option_bind_some tr
    dsimp only at tr
    split at tr <;> rename_i test <;> cases tr
    all_goals
      refine ⟨rfl,rfl,rfl,?_⟩
      intro η r rel
      rw [Conc.narrow,rel.nat off,read]
      dsimp only [Bind.bind,Option.bind]
      first
      | rw [ite_eq_left test]; exact ⟨_,rfl,rel.number dst _⟩
      | rw [ite_eq_right test]; exact ⟨_,rfl,rel⟩
  case brPoolCastPod ty src len d n =>
    have al := ElemTy.align?_of_isAlign1 (ww := p.wordWidth) (schema := p.schema) (Prog.poolCast_align1 addr)
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨v,get,run⟩ := option_bind_some run
    cases v <;> try contradiction
    rename_i u owner lo hi
    cases owner <;> try contradiction
    rename_i pool dep
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨stride,_,run⟩ := option_bind_some run
    cases run
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp (passed gd)
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
    have readLen : a.ctx.val len = some (.len 1 lo hi) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
    have off : flag types t.funcId len = false := pre _ _ readLen
    have srcOff : flag types t.funcId src = false := pre _ _ get
    obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected (n := 0)
      (a := {vs := [(d,.ptr ty (.pool pool dep) lo hi),(n,.len stride lo hi)]}) trace narrow rfl
    have flags := List.cons.inj (selectedFlags act.ty sel)
    have dst : flag types t.funcId d = false := flags.1
    have count : flag types t.funcId n = false := (List.cons.inj flags.2).1
    have same : [d].map (flag types t.funcId) = [src].map (flag types t.funcId) :=
      congrArg (fun b => [b]) (dst.trans srcOff.symm)
    rw [Conc.narrow,al] at tr
    obtain ⟨_,sz,tr⟩ := option_bind_some tr
    dsimp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left (show (1 == 1) = true by rfl)] at tr
    obtain ⟨_,read,tr⟩ := option_bind_some tr
    obtain ⟨u,mv,tr⟩ := option_bind_some tr
    have fn : u.funcId = t.funcId := by
      obtain ⟨_,_,mv⟩ := option_bind_some mv
      obtain ⟨_,_,mv⟩ := option_bind_some mv
      cases mv; rfl
    obtain ⟨_,_,_,id⟩ := Related.moves ((Ren.thread p types).refl t) same mv
    split at tr <;> rename_i test <;> cases tr
    all_goals
      refine ⟨rfl,rfl,by first | rfl | exact id,?_⟩
      intro η r rel
      obtain ⟨_,move,pair,_⟩ := rel.moves same mv
      rw [Conc.narrow,sz,al,rel.nat off,read,move]
      dsimp only [Bind.bind,Option.bind,ite_eq_left (show (1 == 1) = true by rfl)]
      first
      | rw [ite_eq_left test]; exact ⟨_,rfl,pair.number (fn.symm ▸ count) _⟩
      | rw [ite_eq_right test]; exact ⟨_,rfl,rel⟩
  case brTakeBytes src size mid one tail =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    rename_i stride lo hi
    cases stride <;> try contradiction
    rename_i stride; cases stride <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    have off : flag types t.funcId src = false := pre _ _ get
    obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected (n := 0)
      (a := {q := {pos := [mid]},vs := [(one,.isOne size lo (.var mid)),
        (tail,.len 1 (.var mid) hi)],stackPos := if a.ctx.stackPos.contains lo.baseVar ||
          a.ctx.stackPos.contains hi.baseVar then [mid] else []}) trace narrow rfl
    have dst : flag types t.funcId tail = false :=
      (List.cons.inj (List.cons.inj (selectedFlags act.ty sel)).2).1
    obtain ⟨k,read,tr⟩ := option_bind_some tr
    dsimp only at tr
    split at tr <;> rename_i test <;> cases tr
    all_goals
      refine ⟨rfl,rfl,rfl,?_⟩
      intro η r rel
      rw [Conc.narrow,rel.nat off,read]
      dsimp only [Bind.bind,Option.bind]
      first
      | rw [ite_eq_left test]; exact ⟨_,rfl,(rel.zero one).number dst _⟩
      | rw [ite_eq_right test]; exact ⟨_,rfl,rel⟩
  case brUnconsLen src mid eq one tail =>
    obtain ⟨_,_,_,run,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    rename_i stride lo hi
    cases run
    have off : flag types t.funcId src = false := pre _ _ get
    obtain ⟨_,_,_,_,sel⟩ := Checkpoint.selected (n := 1)
      (a := {q := {pos := [mid]},vs := [(one,.isOne stride lo (.var mid)),
        (tail,.len stride (.var mid) hi)],stackPos := if a.ctx.stackPos.contains lo.baseVar ||
          a.ctx.stackPos.contains hi.baseVar then [mid] else []}) trace narrow rfl
    have dst : flag types t.funcId tail = false :=
      (List.cons.inj (List.cons.inj (selectedFlags act.ty sel)).2).1
    obtain ⟨k,read,tr⟩ := option_bind_some tr
    split at tr <;> rename_i test <;> cases tr
    all_goals
      refine ⟨rfl,rfl,rfl,?_⟩
      intro η r rel
      rw [Conc.narrow,rel.nat off,read]
      dsimp only [Bind.bind,Option.bind]
      first
      | rw [ite_eq_left test]; exact ⟨_,rfl,rel.zero eq⟩
      | rw [ite_eq_right test]; exact ⟨_,rfl,(rel.zero one).number dst _⟩
  case brLtIdx src j len m n u one post rem =>
    obtain ⟨_,_,_,run,mid,_⟩ := trace.branch_inv
    have narrow := run
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty <;> try contradiction
    rename_i stride lo hi
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    cases run
    have mark : Marked types t.funcId _ := fun _ _ h => flagAt act.ty mid h
    have flags := mark.binds bind
    have left : flag types t.funcId u = false := (List.cons.inj flags).1
    have right : flag types t.funcId post = false :=
      (List.cons.inj (List.cons.inj (List.cons.inj flags).2).2).1
    have dst := firstFlag (d := rem) (ty := .idx stride (.var n) hi) act.ty trace narrow rfl
    obtain ⟨x₁,x₂⟩ := Bool.and_eq_true_iff.mp (passed gd)
    have off : flag types t.funcId src = false := pre _ _ (of_decide_eq_true x₁)
    have off' : flag types t.funcId j = false := pre _ _ (of_decide_eq_true x₂)
    have size : flag types t.funcId len = false := pre _ _ get
    obtain ⟨aa,read,tr⟩ := option_bind_some tr
    obtain ⟨bb,read',tr⟩ := option_bind_some tr
    obtain ⟨k,bound,tr⟩ := option_bind_some tr
    split at tr <;> rename_i test <;> cases tr
    all_goals
      refine ⟨rfl,rfl,rfl,?_⟩
      intro η r rel
      rw [Conc.narrow,rel.nat off,rel.nat off',rel.nat size,read,read',bound]
      dsimp only [Bind.bind,Option.bind]
      have pair := rel.split (b := one) (min aa bb) k left right
      first
      | rw [ite_eq_left test]; exact ⟨_,rfl,pair⟩
      | rw [ite_eq_right test]; exact ⟨_,rfl,pair.number dst _⟩
end

private theorem staticBound {code start} (init : initConcState p [] code start = some s) :
    ∀ sid l, s.heap.raw.staticLocs.lookup sid = some l → l < s.heap.raw.nextLoc := by
  iterate 2 obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,heap,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  cases init
  obtain ⟨_,raw,eq⟩ := mapHit heap
  cases eq
  exact fun _ _ get => (Prov.Seed.fresh raw _ _ get).1

section
variable {ft : FuncTypes} {a : ThreadGhost} {h : RawHeap} {z : ConcState} {e : ConcAction}

private theorem interpretGhost {op next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .step (.ghost op) next) (safe : Safe t.expr)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  have trace := act.trace
  rw [pc] at safe trace
  obtain ⟨_,edge,ag,_⟩ := trace.step_inv
  rw [transition,pc] at tr
  obtain ⟨rfl,rfl,id,transfer⟩ := replayGhost (p := p) (h := h) (ft := ft) safe
    (nextPtrs (next := next) act) (fun _ _ get => flagAt act.ty trace.agrees get)
    (fun _ _ get => flagAt act.ty ag get) edge tr
  refine plainDecoded act.ty (by rw [pc]; trivial) act.choice.1 id
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  obtain ⟨w,run,pair⟩ := transfer (rel.next next)
  exact ⟨w,by rw [transition,rel.pc,pc]; exact run,pair⟩

private theorem interpretMem {op next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x)
    (bound : ∀ sid l, s.heap.raw.staticLocs.lookup sid = some l → l < s.heap.raw.nextLoc)
    (pc : t.expr = .step (.mem op) next) (plain : Plain t.expr)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit s.heap.raw x t (z,v,e) := by
  have trace := act.trace
  rw [pc] at trace
  obtain ⟨_,edge,ag,_⟩ := trace.step_inv
  rw [transition,pc] at tr
  obtain ⟨rfl,rfl,id,transfer⟩ := replayMem (t := {t with expr := next}) (op := op) (next := next) (limit := limit) (c := c)
    (pc ▸ plain) act.idx act.wf.verified act.ty trace.agrees (nextPtrs (next := next) act)
    (fun _ _ get => flagAt act.ty ag get) inv.statics inv.codeAddrs
    (by rw [inv.statics]; exact bound) edge tr
  refine plainDecoded act.ty plain act.choice.1 id
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ fix r rel
  obtain ⟨w,run,pair⟩ := transfer fix (rel.next next)
  exact ⟨w,by rw [transition,rel.pc,pc]; exact run,pair⟩

private theorem interpretBranch {op arms} (base : x.st.caps = fun _ => false)
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (pc : t.expr = .branch op arms) (safe : Safe t.expr) (plain : Plain t.expr)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit h x t (z,v,e) := by
  rw [transition,pc] at tr
  obtain ⟨⟨i,st,u,ev⟩,run,tr⟩ := option_bind_some tr
  obtain ⟨next,get,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨rfl,rfl,id,transfer⟩ := replayBranch (h := h) base act pc safe plain run
  refine plainDecoded (v := {u with expr := next}) act.ty plain act.choice.1 id
    ⟨fun _ _ _ _ h => (nomatch h),fun _ h => nomatch h⟩ rfl ?_
  intro η _ _ r rel
  obtain ⟨w,step,pair⟩ := transfer rel
  refine ⟨_,?_,pair.next next⟩
  rw [transition,rel.pc,pc]
  dsimp only
  rw [step,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [get]; rfl

private theorem interpretMemory {op next}
    (act : SoundnessControl.Active p types x.st c t env g a ft)
    (inv : DetWalkInv p types limit s env x)
    (prov : Prov.ProvInv p types env x.st g x.labels.1 x.labels.2)
    (bound : ∀ sid l, s.heap.raw.staticLocs.lookup sid = some l → l < s.heap.raw.nextLoc)
    (eff : (Footprint.ofAction e).isEffect = false)
    (pc : t.expr = .step (.mem op) next)
    (tr : transition p ft zeroMmio noExtern limit x.st t c = some (z,v,e)) :
    Interprets p types limit s.heap.raw x t (z,v,e) := by
  cases op
  case load => exact interpretLoad act inv prov (.inl ⟨_,_,_,_,_,_,pc⟩) tr
  case take => exact interpretLoad act inv prov (.inr ⟨_,_,_,_,_,_,_,pc⟩) tr
  case store => exact interpretPut act inv (.inl ⟨_,_,_,_,_,pc⟩) tr
  case put => exact interpretPut act inv (.inr ⟨_,_,_,_,_,_,_,pc⟩) tr
  case putTag => exact interpretTag act inv pc tr
  case pushStack => exact interpretPush act pc inv.support eff tr
  case popStack => exact interpretPop act pc inv.model tr
  case freeCell => exact interpretFree act pc inv.model tr
  all_goals exact interpretMem act inv bound pc (by rw [pc]; trivial) tr
end

private theorem decodes {code start} (closed : DetClosed p limit)
    (col : collectProgTypes p = some types) (init : initConcState p [] code start = some s)
    (idx : Verify.index p = some env) : Decodes p types limit s env := by
  apply byTransition closed col idx
  intro x c t g a ft z v e inv en act prov finished tr
  have safe := inv.model.safe _ _ act.get
  have eff : (Footprint.ofAction e).isEffect = false :=
    (inv.facts closed col en act.get (act.run tr)).2.1
  have ext := closed.1.2.2.2.2.2.2.1
  have calls := named inv.stack en act.get
  cases pc : t.expr
  case step instr next =>
    cases instr with
    | pure => exact interpretPure act safe pc tr
    | mem => exact interpretMemory act inv prov (staticBound init) eff pc tr
    | ghost => exact interpretGhost act pc safe tr
    | effect op =>
      rw [pc] at safe
      obtain ⟨io,mmio,atom,_⟩ := safe
      cases op <;> first | cases io | cases mmio | cases atom
  case branch op arms =>
    cases op
    case brSpawn => exact interpretSpawn act pc en inv.support tr
    case brAllocCell => exact interpretCell act pc en inv.support inv.model tr
    case brMatch => exact interpretMatch act inv ext prov pc tr
    all_goals exact interpretBranch inv.baseline act pc safe (by rw [pc]; trivial) tr
  case call target _ _ _ _ _ _ _ =>
    rw [pc] at calls
    cases target <;> try contradiction
    case direct => exact interpretCall act pc (fun eq => by rw [eq] at eff; cases eff) tr
    rw [transition,pc] at tr
    dsimp only [call] at tr
    split at tr
    · cases tr; cases eff
    rw [ext] at tr
    contradiction
  case tailCall target _ _ _ _ =>
    rw [pc] at calls
    cases target <;> try contradiction
    case direct => exact interpretTail act pc tr
    rw [transition,pc] at tr
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    contradiction
  case ret => exact interpretRet closed.1.2.1 act pc tr
  case threadJoin => exact interpretJoin act pc finished tr
  case jp => exact interpretJp act pc tr
  case jmp => exact interpretJmp act pc tr
  case loop => exact interpretLoop act pc tr
  case contLoop => exact interpretCont act pc tr
  case exit =>
    obtain ⟨_,valid,_,_,nx,_⟩ := inv.running en.2.1.1
    exact (noExit_pc valid nx act.get act.live pc).elim
  case trap =>
    rw [transition,pc] at tr
    cases tr; cases eff

end Det

/-- The verified entry and the space bound certify every reachable instruction,
independently of the finite schedule chosen for the trace. -/
theorem DetSchedule.runWf {f : Func} {code start} (sched : DetSchedule p types limit s cs)
    (closed : DetClosed p limit) (collected : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (init : initConcState p [] code start = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (space : DetSpace p types limit s) :
    DetRunWf p types limit s cs :=
  Det.runWf closed collected main quant init addr space
    (fun _ => Det.decodes closed collected init) sched

/-- Terminal executions of a verified deterministic program agree up to
renaming fresh locations and thread identifiers. -/
theorem par_drf_deterministic_verified {p : Prog} {types : ProgTypes} {limit : Nat}
    {f : Func} {s : ConcState} {code start cs ds} {o₁ o₂ : ConcOutcome}
    (closed : DetClosed p limit) (collected : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = {})
    (init : initConcState p [] code start = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs)
    (space : DetSpace p types limit s)
    (sched₁ : DetSchedule p types limit s cs)
    (sched₂ : DetSchedule p types limit s ds)
    (out₁ : (runSteps p types zeroMmio noExtern limit s cs).outcome = some o₁)
    (out₂ : (runSteps p types zeroMmio noExtern limit s ds).outcome = some o₂) :
    Conc.NamingEquiv o₁ o₂ :=
  par_drf_deterministic_verified_wf closed collected init
    (sched₁.runWf closed collected main quant init addr space)
    (sched₂.runWf closed collected main quant init addr space) out₁ out₂

namespace Det
namespace Fork

/-- After spawning, either the parent's constant or the worker's return
can execute first. Both schedules reach the join and halt. -/
theorem verified :
    ∃ types s o₁ o₂, collectProgTypes forkJoin = some types ∧
      initConcState forkJoin [] [(0,8),(1,16)] 4096 = some s ∧
      DetRunWf forkJoin types 1 s parentFirstSchedule ∧
      DetRunWf forkJoin types 1 s childFirstSchedule ∧
      (runSteps forkJoin types zeroMmio noExtern 1 s parentFirstSchedule).outcome = some o₁ ∧
      (runSteps forkJoin types zeroMmio noExtern 1 s childFirstSchedule).outcome = some o₂ ∧
      Conc.NamingEquiv o₁ o₂ := by
  obtain ⟨types,s,col,init,addr,room,one,two,out₁,out₂⟩ := witness
  have closed := detClosed_spawning_witness.1
  have main : forkJoin.lookupFunc? forkJoin.main = some Det.parent := rfl
  exact ⟨types,s,_,_,col,init,one.runWf closed col main rfl init addr room,
    two.runWf closed col main rfl init addr room,out₁,out₂,
    par_drf_deterministic_verified closed col main rfl init addr room one two out₁ out₂⟩

end Fork

end Det
end LambekSpec
