import LambekSpec.RawFeatures
import LambekSpec.Soundness
import LambekBackend.SeedX86Proof

namespace LambekBackend
open LambekSpec SeedX86

/-- The linker assigns each instruction a unique non-null machine address. -/
structure LinkedCodeImage (q : PhysProg) (code : List (PC × Nat)) : Prop where
  address : ∀ pc i, q.fetch pc = some i →
    ∃ rip, (code.find? fun x => x.1 == pc).map Prod.snd = some rip ∧
      0 < rip ∧ rip < UInt64.size
  injective : ∀ pc pc' i i' rip, q.fetch pc = some i → q.fetch pc' = some i' →
    (code.find? fun x => x.1 == pc).map Prod.snd = some rip →
    (code.find? fun x => x.1 == pc').map Prod.snd = some rip → pc = pc'

/-- The shadow agrees on the live names and carries no other bindings. -/
structure LiveRegs (live : List VReg) (actual clean : RegEnv) : Prop where
  agree : ∀ x ∈ live, clean.find? x = actual.find? x
  domain : ∀ x v, clean.find? x = some v → x ∈ live

inductive LiveFrames : List (List VReg) → List RawFrame → List RawFrame → Prop where
  | nil : LiveFrames [] [] []
  | cons {live rest f fs env gs} : LiveRegs live (RawFrame.regs f) env →
      LiveFrames rest fs gs → LiveFrames (live :: rest) (f :: fs) ({f with regs := env} :: gs)

/-- Only the active register file and the suspended register files are pruned. -/
structure RegBisim (live ssa : List VReg) (saved : List (List VReg))
    (actual clean : RawState) : Prop where
  scope : ∀ x ∈ live, x ∈ ssa
  regs : LiveRegs live actual.regs clean.regs
  frames : LiveFrames saved actual.callStack clean.callStack
  same : {actual with regs := clean.regs, callStack := clean.callStack} = clean

variable {prog : Prog} {q : PhysProg} {types : RawProgTypes} {ct : ProgTypes}
  {sc : ConcState} {r clean : RawState} {s : PhysState} {a : SeedSite}
  {lim : Nat} {choice : RawChoice} {rt : SoloRuntimeContract} {mm : RawMmioOracle}
  {live ssa : List VReg} {saved : List (List VReg)}

/-- The caller's stack pointer at the call instruction is eight bytes
above the return address. For an over-aligned frame the saved base
pointer occupies the word immediately below the entry stack pointer. -/
def entrySP (fn : PhysFunc) (sp : Nat) (bp : UInt64) :=
  if 16 < fn.maxAlign then bp.toNat + 8 else sp + fn.frameBytes

/-- The region from the base of the new frame up to the entry pointer
includes alignment padding and the optional frame-pointer save. -/
def FrameRoom (z : StackRegion) (m : PhysMem) (sp : Nat) (fn : PhysFunc) : Prop :=
  let push := if 16 < fn.maxAlign then 8 else 0
  let base := PhysState.frameSP (sp - push) fn.frameBytes fn.maxAlign
  push + fn.frameBytes ≤ sp ∧ z.contains base (sp - base) ∧
    m.writable base (sp - base) = true

/-- Select the frame by the destination of the raw control transfer.
This check concerns only the space needed by the physical prologue. -/
def TargetRoom (prog : Prog) (q : PhysProg) (z : StackRegion) (r : RawState)
    (m : PhysMem) (sp : Nat) (target : CallTarget) (args : List VReg) : Prop :=
  ∀ vs y fn, RawMachine.values r args = some vs →
    RawMachine.enter prog r target vs = some y →
    (q.funcs.find? fun f => f.id == y.funcId) = some fn → FrameRoom z m sp fn

structure PhysStepBudget (prog : Prog) (q : PhysProg) (lim : Nat) (c : RawChoice)
    (r : RawState) (s : PhysState) (a : SeedSite) (z : StackRegion) : Prop
    extends SufficientBudget prog noRawExtern lim c r s a z where
  callee : ∀ target xs caps ds outs sub fresh next,
    r.expr = .call target xs caps ds outs sub fresh next →
    TargetRoom prog q z r s.mem (s.sp - 8) target xs
  tail : ∀ target xs caps sub wit, r.expr = .tailCall target xs caps sub wit →
    TargetRoom prog q z r s.mem (entrySP a.fn s.sp (s.gprs.get .rbp)) target xs
  incoming : ∀ target xs caps sub wit caller rest fn,
    r.expr = .tailCall target xs caps sub wit → s.callers = caller :: rest →
    (q.funcs.find? fun f => f.id == caller.pc.1) = some fn →
    s.mem.writable (caller.sp+8) fn.frameBytes = true
  pop : ∀ xs caps wit f fs caller rest, r.expr = .ret xs caps wit →
    r.callStack = f :: fs → s.callers = caller :: rest →
    caller.sp + 8 < UInt64.size ∧ s.mem.writable caller.sp 8 = true ∧
      ∀ fn, (q.funcs.find? fun f => f.id == caller.pc.1) = some fn →
        s.mem.writable (caller.sp+8) fn.frameBytes = true

/-- Quantify over prefixes of the actual run. The matching shadow and
physical boundary only index the stack and allocation checks. -/
structure PhysRunBudget (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat)
    (cs : List RawChoice) (r : RawState) (s : PhysState) : Prop where
  entry : ∀ a, EntrySite prog q r a → EntryBudget rt.zone s a.fn
  linked : LinkedCodeImage q s.mem.code
  aligned : s.sp % ArchId.x86_64.stackAlign = 0
  body : ∀ pre c tail, cs = pre ++ c :: tail →
    let y := runRaw prog types mm noRawExtern lim pre r
    ∀ live ssa saved clean u a ft,
      PhysExec q mm rt s (.running u) → RegBisim live ssa saved y clean →
      VerifiedSeedSim rt.zone prog q types clean u a ft →
      PhysStepBudget prog q lim c y u a rt.zone

theorem RegBisim.heap (h : RegBisim live ssa saved r clean) : r.heap = clean.heap :=
  by have eq := congrArg RawState.heap h.same; exact eq

theorem RegBisim.status (h : RegBisim live ssa saved r clean) : r.status = clean.status :=
  by have eq := congrArg RawState.status h.same; exact eq

theorem RegBisim.outcome (h : RegBisim live ssa saved r clean) : r.outcome? = clean.outcome? :=
  by have eq := congrArg RawState.outcome? h.same; exact eq

theorem RegBisim.init {code start} (init : initRawState prog [] code start = some r) :
    RegBisim [] [] [] r r := by
  obtain ⟨_,_,_,_,regs,_,_,_,stack⟩ := initFrames init
  refine ⟨fun _ h => (nomatch h),⟨fun _ _ => rfl,?_⟩,by rw [stack]; exact .nil,rfl⟩
  intro x v get
  rw [regs,SortedMap.find?_empty] at get
  cases get

/-- Solo execution combined with its raw projection. -/
structure SoloSim (prog : Prog) (sc : ConcState) (r : RawState) : Prop where
  solo : SoloState prog sc
  projected : RawEquiv sc r
  baseline : r.caps = fun _ => false

theorem SoloSim.running (sim : SoloSim prog sc r) (run : r.status = .running) :
    sc.status = .running := by
  rw [sim.2.status] at run
  cases st : sc.status <;> rw [st] at run <;> cases run

theorem PhysStepBudget.push_ok {z} (budget : PhysStepBudget prog q lim choice r s a z)
    {n al cell lo hi st len ptr proof top top' frame mem next}
    (expr : r.expr = .step (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) next)
    {addr} (eq : choice.allocAddr = some addr) :
    (r.heap.allocBlock .w64 addr n al true).isSome = true := by
  obtain ⟨_,_,_,_,push,run,_⟩ := budget.push _ _ _ _ _ _ _ _ _ _ _ _ _ _ expr
  unfold RawMachine.push at push
  rw [eq] at push
  dsimp only [Option.getD] at push
  split at push
  · cases push
    cases run
  · obtain ⟨_,alloc,_⟩ := option_bind_some push
    obtain ⟨_,get,_⟩ := option_bind_some alloc
    change r.heap.allocBlock .w64 addr n al true = some _ at get
    rw [get]
    rfl

theorem SoloSim.admissible {z} (sim : SoloSim prog sc r) (run : r.status = .running) (width : prog.wordWidth = .w64)
    (budget : PhysStepBudget prog q lim choice r s a z) :
    AdmissibleChoice prog sc choice.toSolo := by
  obtain ⟨t,get,ready,safe⟩ := sim.1.thread
  have running := sim.running run
  obtain ⟨done,joined⟩ := ready.ready running
  have eq := sim.2
  unfold RawEquiv projectRawState at eq
  rw [get] at eq
  cases eq
  refine ⟨running,t,get,ready.tid,done,joined,?_⟩
  generalize he : t.expr = e at safe budget ⊢
  cases e with
  | threadJoin => cases safe.1
  | step i next =>
    cases i with
    | effect op => cases op <;> first | trivial | cases safe.2
    | mem op =>
      cases op with
      | pushStack => rw [width]; exact fun _ addr => budget.push_ok he addr
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-- The permission flag may be enabled even when no externs are declared.
A verified call would still need an entry in the foreign index. -/
theorem externContract_of_empty {ext} (closed : prog.externs = []) :
    ExternContract prog ct ext := by
  intro _ state c t id rs caps ds dc sub fresh next oracle limit wf allowed get eq
  obtain ⟨env,g,act,ft,active⟩ := SoundnessControl.select wf allowed get
  have trace := active.trace
  rw [eq] at trace
  obtain ⟨_,check,_⟩ := trace.call_inv
  obtain ⟨_,target,_⟩ := option_bind_some check
  rw [Verify.resolve] at target
  obtain ⟨_,_,lookup⟩ := option_bind_some target
  rw [Verify.index_foreign active.idx,Prog.lookupExtern?,closed] at lookup
  cases lookup

/-- Admissibility of thread zero follows from the actual stack allocation.
The other choices in a Solo step do not constrain the scheduler. -/
theorem SoloSim.advance {z} (sim : SoloSim prog sc r) (run : r.status = .running) (width : prog.wordWidth = .w64)
    (wf : ConcStateWf prog ct sc) (closed : prog.externs = [])
    (built : RawProgTypes.build prog = some types)
    (budget : PhysStepBudget prog q lim choice r s a z) (mm : RawMmioOracle) :
    ∃ sc' ev y, stepConc prog ct mm noExtern lim sc choice.toSolo = .ok sc' ev ∧
      stepRaw prog types mm noRawExtern lim choice r = .ok y ∧
      ConcStateWf prog ct sc' ∧ SoloSim prog sc' y := by
  obtain ⟨u,ev,step,wf'⟩ := stepConc_sound (mmio := mm) (limit := lim) wf
    (externContract_of_empty (ext := noExtern) closed) (sim.admissible run width budget)
  have both := stepRaw_solo_sim (collectRawProgTypes_agree wf.collected built)
    sim.1 sim.2 (sim.running run) mm lim choice
  rw [step] at both
  cases raw : stepRaw prog types mm noRawExtern lim choice r <;> rw [raw] at both
  · cases both with
    | ok inv proj => exact ⟨_,_,_,step,rfl,wf',inv,proj,(stepRaw_caps raw).trans sim.baseline⟩
  · cases both

/-- Copy precisely the named bindings. A repeated name has the same value. -/
def restrictToScope (regs : RegEnv) : List VReg → RegEnv
  | [] => .empty
  | x :: xs =>
    let tail := restrictToScope regs xs
    match regs.find? x with
    | none => tail
    | some v => tail.insert x v

theorem restrictToScope.spec (regs : RegEnv) (xs : List VReg) :
    LiveRegs xs regs (restrictToScope regs xs) := by
  induction xs with
  | nil =>
    refine ⟨fun _ h => (nomatch h),?_⟩
    intro x v get
    rw [restrictToScope,SortedMap.find?_empty] at get
    cases get
  | cons x xs ih =>
    rw [restrictToScope]
    cases get : regs.find? x with
    | none =>
      refine ⟨?_,fun j v hit => .tail _ (ih.domain j v hit)⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl | m
      · cases old : (restrictToScope regs xs).find? j with
        | none => exact get.symm
        | some v =>
          have eq := ih.agree j (ih.domain _ _ old)
          rw [old,get] at eq
          cases eq
      · exact ih.agree _ m
    | some v =>
      constructor
      · intro j mem
        cases Nat.decEq j x with
        | isTrue e => subst j; rw [SortedMap.find?_insert_same,get]
        | isFalse ne =>
          rw [SortedMap.find?_insert_ne _ _ ne]
          exact ih.agree j ((List.mem_cons.mp mem).resolve_left ne)
      · intro j w hit
        cases Nat.decEq j x with
        | isTrue e => subst j; exact .head _
        | isFalse ne =>
          rw [SortedMap.find?_insert_ne _ _ ne] at hit
          exact .tail _ (ih.domain _ _ hit)

namespace LiveRegs

variable {actual shadow : RegEnv}

theorem restrict (inv : LiveRegs live actual shadow) {outer : List VReg}
    (subset : ∀ j ∈ outer, j ∈ live) :
    LiveRegs outer actual (restrictToScope shadow outer) := by
  have res := restrictToScope.spec shadow outer
  exact ⟨fun j mem => (res.agree _ mem).trans (inv.agree _ (subset j mem)),res.domain⟩

theorem insert (inv : LiveRegs live actual shadow) (d : VReg) (v : RawVal) :
    LiveRegs (d :: live) (actual.insert d v) (shadow.insert d v) := by
  constructor
  · intro j mem
    cases Nat.decEq j d with
    | isTrue e => subst j; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    | isFalse ne =>
      rw [SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_ne _ _ ne]
      exact inv.agree j ((List.mem_cons.mp mem).resolve_left ne)
  · intro j w hit
    cases Nat.decEq j d with
    | isTrue e => subst j; exact .head _
    | isFalse ne =>
      rw [SortedMap.find?_insert_ne _ _ ne] at hit
      exact .tail _ (inv.domain _ _ hit)

theorem bindVals (inv : LiveRegs live actual shadow) {ds vs env}
    (write : RawMachine.bindVals actual ds vs = some env) :
    ∃ clean, RawMachine.bindVals shadow ds vs = some clean ∧
      LiveRegs (ds.reverse ++ live) env clean := by
  induction ds generalizing live actual shadow vs with
  | nil =>
    cases vs <;> cases write
    exact ⟨_,rfl,inv⟩
  | cons d ds ih =>
    cases vs with
    | nil => cases write
    | cons v vs =>
      rw [List.reverse_cons,List.append_assoc]
      exact ih (inv.insert d v) write

theorem reads (inv : LiveRegs live actual shadow) {args : List VReg}
    (scope : ∀ x ∈ args, x ∈ live) : args.mapM shadow.find? = args.mapM actual.find? := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    rw [Verify.mapM_cons,Verify.mapM_cons,inv.agree x (scope _ (.head _)),
      ih (fun _ m => scope _ (.tail _ m))]

end LiveRegs

namespace Edge

variable {ps : ValPorts} {args outer names : List VReg} {ft : RawFuncTypes}
  {dst mid : Out} {ctx : Scope} {body : Expr} {head : Option (List VReg × Expr)}
  {vs : List RawVal} {env : RegEnv}

private theorem dest_bound {o : Out} (ok : RepsOk o)
    (dense : ∀ j ∈ ps.map Prod.fst, j < o.reps.size) :
    ∀ i ∈ dest o ps, i < o.nextSlot := by
  induction ps with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    intro i hit
    exact (List.mem_append.mp hit).elim (ok.bound (dense p.1 (.head _)) i)
      (ih (fun _ h => dense _ (.tail _ h)) i)

/-- The domain shrinks before installing the parallel assignment. Sources
are read in the old environment, including any loop-local temporaries. -/
structure ScopeChange (o dst : Out) (live outer args : List VReg) (ps : ValPorts) : Prop where
  outerLive : ∀ j ∈ outer, j ∈ live
  argsLive : ∀ j ∈ args, j ∈ live
  shapes : Shapes o args ps
  distinct : (dest o ps).Nodup
  dense : ∀ j ∈ ps.map Prod.fst, j < o.reps.size
  away : ∀ j ∈ outer, j ∉ ps.map Prod.fst → ∀ i ∈ o.words j, i ∉ dest o ps
  slots : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, dst.words j = o.words j ∧ j < dst.reps.size

theorem prunedCopy (b : ControlAt rt.zone prog q clean s a clean.expr)
    (site : VerifiedSite prog a clean.expr) (ok : RepsOk dst)
    (change : ScopeChange a.cursor dst live outer args ps)
    (emit : parallel a.cursor args ps = .ok mid)
    (read : RawMachine.values clean args = some vs)
    (write : RawMachine.bindVals (restrictToScope clean.regs outer) (ps.map Prod.fst) vs = some env)
    (domain : ∀ x v, env.find? x = some v → x ∈ (ps.map Prod.fst).reverse ++ outer)
    (codeAt : AtCode q s (code a.cursor args ps ++ [.jmp (clean.funcId,dst.code.size)])) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Untouched s t ∧
      t.pc = (clean.funcId,dst.code.size) ∧ SeedRegs clean.heap env t.mem dst := by
  obtain ⟨le,ws,rd,transfer⟩ := change.shapes.transfer b.regs read write
  obtain ⟨ex,done,pos,keep⟩ := exec_parallel (mm := mm) (rt := rt) emit codeAt.left rd
    change.distinct le (dest_bound site.reps change.dense)
  let t := writes (writes s (List.range' a.cursor.nextSlot (source a.cursor args).length) ws)
    (dest a.cursor ps) ws
  have frame : Untouched s t := (writes_frame _ _ ws).trans (writes_frame _ _ ws)
  refine ⟨_,ex.trans (step_jmp (codeAt.right pos).head),
    ⟨frame.mem,frame.sp,frame.bp,frame.callers,frame.trace⟩,rfl,?_⟩
  change SeedRegs clean.heap env t.mem dst
  apply ofSlots
  intro j val hit
  obtain ⟨same,lt⟩ := change.slots j (domain j val hit)
  refine ⟨ok.bound lt,?_⟩
  rw [same]
  rcases transfer _ done _ _ hit with ⟨old,no⟩ | ⟨_,slot⟩
  · have res := restrictToScope.spec clean.regs outer
    have mem := res.domain _ _ old
    have prev := (res.agree _ mem).symm.trans old
    obtain ⟨lo,chunk,reads,img⟩ := atSlots b.regs prev
    refine ⟨chunk,?_,img⟩
    have sep := change.away _ mem no
    generalize a.cursor.words j = slots at lo reads sep ⊢
    clear img
    induction reads with
    | nil => exact .nil
    | cons hd _ ih =>
      exact .cons ((keep _ (lo _ (.head _)) (sep _ (.head _))).trans hd)
        (ih (fun _ h => lo _ (.tail _ h)) (fun _ h => sep _ (.tail _ h)))
  · exact slot

/-- Shared landing rule for a named jump and a loop back edge. -/
theorem prunedJump {l : Nat}
    (sim : VerifiedSeedSim rt.zone prog q types clean s a ft)
    (inv : RegBisim live ssa saved r clean)
    (change : ScopeChange a.cursor dst live outer args ps)
    (emit : parallel a.cursor args ps = .ok mid)
    (lo : lower prog a.ctx a.cursor clean.expr = .ok (mid.patch (.jump l)))
    (read : RawMachine.values r args = some vs)
    (write : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some env)
    (cc : ctx.cc = a.ctx.cc) (label : a.layout.labels[l]? = some dst.code.size)
    (site : VerifiedSite prog (a.withScope ctx dst) body)
    (labels : (a.withScope ctx dst).labels prog clean.joins clean.joinLoops head)
    (scope : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, j ∈ names)
    (ssaDst : SSA ft dst names) :
    let y := {r with loopTarget := head, expr := body, regs := env}
    ∃ shadow t, RegBisim ((ps.map Prod.fst).reverse ++ outer) names saved y shadow ∧
      PhysExec q mm rt s (.running t) ∧ Untouched s t ∧
      VerifiedSeedSim rt.zone prog q types shadow t (a.withScope ctx dst) ft ∧
      SSA ft (a.withScope ctx dst).cursor names ∧ shadow.callStack = clean.callStack ∧
      shadow.heap = clean.heap ∧ shadow.hwStack = clean.hwStack := by
  obtain ⟨env',binds,regs⟩ := (inv.regs.restrict change.outerLive).bindVals write
  have shadowRead : RawMachine.values clean args = some vs :=
    (inv.regs.reads change.argsLive).trans read
  have b := sim.control
  obtain ⟨t,run,keep,pos,slots⟩ := prunedCopy (mm := mm) b sim.site site.reps change emit
    shadowRead binds regs.domain (sim.site.jumpCode (out := dst) b emit lo label)
  let shadow := {clean with loopTarget := head, expr := body, regs := env'}
  have same := congrArg (fun u : RawState =>
    {u with loopTarget := head, expr := body, regs := env'}) inv.same
  have here := site.atScope b.linked
  have link := b.linked
  refine ⟨shadow,t,⟨scope,regs,inv.frames,same⟩,run,keep,⟨⟨?_,rfl,?_,pos,here,labels,slots,?_⟩,
    site,sim.built,sim.get⟩,ssaDst,rfl,rfl,rfl⟩
  · exact arrive b cc here labels pos keep slots
  · exact ⟨link.1,link.2.1,link.2.2.1,link.2.2.2.1,link.2.2.2.2.1,cc.trans link.2.2.2.2.2⟩
  · rw [keep.sp]; exact b.cells

end Edge

open ABI

variable {zone : StackRegion}

structure FrameGeom (zone : StackRegion) (fn : PhysFunc) (m : PhysMem) (sp : Nat) (bp parent : UInt64)
    (cs : List PhysCaller) : Prop where
  bound : entrySP fn sp bp < UInt64.size
  link : ∀ c rest, cs = c :: rest → entrySP fn sp bp = c.sp
  ceiling : 16 < fn.maxAlign → bp.toNat + 8 ≤ zone.high
  short : fn.maxAlign ≤ 16 → bp = parent
  tall : 16 < fn.maxAlign → fn.frameBytes ≤ bp.toNat ∧
    sp = PhysState.frameSP bp.toNat fn.frameBytes fn.maxAlign ∧
    m.read bp.toNat .u64 = some parent

namespace FrameGeom
variable {fn : PhysFunc} {m m' : PhysMem} {sp : Nat} {bp parent : UInt64}
  {cs : List PhysCaller} {t : PhysState}

theorem extent (h : FrameGeom zone fn m sp bp parent cs) :
    sp + fn.frameBytes ≤ entrySP fn sp bp := by
  unfold entrySP
  split
  · rename_i high
    obtain ⟨le,eq,_⟩ := h.tall high
    rw [eq]
    exact Nat.le_trans (Nat.le_trans
      (Nat.add_le_add_right (PhysState.frameSP_le _ _ _) _) (Nat.le_of_eq (Nat.sub_add_cancel le)))
      (Nat.le_add_right _ _)
  · exact Nat.le_refl _

theorem transport (h : FrameGeom zone fn m sp bp parent cs)
    (keep : ∀ a, sp + fn.frameBytes ≤ a → m'.read a .u64 = m.read a .u64) :
    FrameGeom zone fn m' sp bp parent cs := by
  refine ⟨h.bound,h.link,h.ceiling,h.short,?_⟩
  intro tall
  obtain ⟨le,eq,rd⟩ := h.tall tall
  refine ⟨le,eq,(keep _ ?_).trans rd⟩
  rw [eq]
  exact Nat.le_trans (Nat.add_le_add_right (PhysState.frameSP_le _ _ _) _)
    (Nat.le_of_eq (Nat.sub_add_cancel le))

theorem leave (h : FrameGeom zone fn s.mem s.sp (s.gprs.get .rbp) parent s.callers) :
    ∃ t, s.advance.leaveFrame fn.frameBytes fn.maxAlign = some t ∧
      t.sp = entrySP fn s.sp (s.gprs.get .rbp) ∧ t.gprs.get .rbp = parent ∧
      t.mem = s.mem ∧ t.callers = s.callers := by
  have bound := h.bound
  unfold entrySP at bound ⊢
  unfold PhysState.leaveFrame
  cases Nat.decLt 16 fn.maxAlign with
  | isFalse low =>
    rw [ite_eq_right low] at bound
    rw [ite_eq_right low,ite_eq_right low]
    dsimp only [guard]
    rw [ite_eq_left (show s.advance.sp + fn.frameBytes < 2^64 from bound)]
    exact ⟨_,rfl,uint64_toNat_ofNat_lt bound,h.short (Nat.le_of_not_lt low),rfl,rfl⟩
  | isTrue high =>
    obtain ⟨le,eq,rd⟩ := h.tall high
    rw [ite_eq_left high] at bound
    rw [ite_eq_left high,ite_eq_left high]
    dsimp only [guard]
    rw [ite_eq_left (show fn.frameBytes ≤ (s.advance.gprs.get .rbp).toNat ∧
        s.advance.sp = PhysState.frameSP (s.advance.gprs.get .rbp).toNat fn.frameBytes fn.maxAlign
        from ⟨le,eq⟩)]
    let u := s.advance.setGpr .rsp (s.gprs.get .rbp)
    change ∃ t, u.pop .rbp = some t ∧ _
    unfold PhysState.pop
    rw [show (guard (u.sp + 8 < 2^64) : Option Unit) = some () from ite_eq_left bound]
    dsimp only [Bind.bind,Option.bind]
    rw [show u.mem.read u.sp .u64 = some parent from rd]
    exact ⟨_,rfl,uint64_toNat_ofNat_lt bound,rfl,rfl,rfl⟩

theorem enterShort (lo : fn.maxAlign ≤ 16) (room : fn.frameBytes ≤ s.sp) :
    FrameGeom zone fn s.mem (UInt64.ofNat (s.sp - fn.frameBytes)).toNat (s.gprs.get .rbp)
      (s.gprs.get .rbp) s.callers ↔ (∀ c rest, s.callers = c :: rest → s.sp = c.sp) := by
  have bound : s.sp < UInt64.size := (s.gprs.get .rsp).toBitVec.isLt
  have eq : entrySP fn (UInt64.ofNat (s.sp - fn.frameBytes)).toNat (s.gprs.get .rbp) = s.sp := by
    rw [entrySP,ite_eq_right (Nat.not_lt_of_ge lo),
      uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound),Nat.sub_add_cancel room]
  exact ⟨fun h => eq ▸ h.link,fun link => ⟨by rw [eq]; exact bound,by rw [eq]; exact link,
    fun high => False.elim (Nat.not_lt_of_ge lo high),fun _ => rfl,
    fun high => False.elim (Nat.not_lt_of_ge lo high)⟩⟩

theorem enterTall (high : 16 < fn.maxAlign) (room : 8 ≤ s.sp)
    (inside : zone.contains (s.sp - 8) 8)
    (link : ∀ c rest, s.callers = c :: rest → s.sp = c.sp)
    (space : fn.frameBytes ≤ (pushed s (s.gprs.get .rbp)).sp) :
    let u := pushed s (s.gprs.get .rbp)
    let v := reserve (u.setGpr .rbp (u.gprs.get .rsp)) fn.frameBytes fn.maxAlign
    FrameGeom zone fn v.mem v.sp (v.gprs.get .rbp) (s.gprs.get .rbp) v.callers := by
  intro u v
  have bound : s.sp < UInt64.size := (s.gprs.get .rsp).toBitVec.isLt
  have eq : entrySP fn v.sp (v.gprs.get .rbp) = s.sp := by
    rw [entrySP,ite_eq_left high]
    change u.sp + 8 = s.sp
    rw [pushed_sp,Nat.sub_add_cancel room]
  refine ⟨by rw [eq]; exact bound,by rw [eq]; exact link,
    ?_,fun low => False.elim (Nat.not_lt_of_ge low high),fun _ => ⟨space,?_,?_⟩⟩
  · intro _
    change u.sp + 8 ≤ zone.high
    rw [pushed_sp]; exact inside.2
  · exact uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (PhysState.frameSP_le u.sp fn.frameBytes fn.maxAlign) (Nat.sub_le _ _))
      (u.gprs.get .rsp).toBitVec.isLt)
  · change u.mem.read u.sp .u64 = _
    rw [pushed_sp]
    change (s.mem.writeSharedBytes _ (encodeLE .u64 (s.gprs.get .rbp))).read _ .u64 = _
    rw [PhysMem.read_writeLE,IntWidth.trunc64_u64]

end FrameGeom

def incomingSize (f : Func) : Nat :=
  let start := ((initial f).patch .enter).ports f.paramVals
  ((f.paramVals.map Prod.fst).foldl (moveOne .entry) (banks start .entry f.cc)).bytes

namespace SeedX86

/-- Distinct dense names do not share suffix words, even for vector ports. -/
def Separate (o : Out) : Prop :=
  ∀ x < o.reps.size, ∀ y < o.reps.size, x ≠ y → ∀ i ∈ o.words x, i ∉ o.words y

end SeedX86

/-- The active lexical environment and the complete function table agree
at every live name, including witnesses with no physical representation. -/
structure LiveScope (x : Verify.Ctx) (ft : RawFuncTypes) (live : List VReg) : Prop where
  names : ∀ j, j ∈ live ↔ ∃ v, x.val j = some v
  agrees : ∀ j v, x.val j = some v → ft.valTy j = some v

open LambekSpec.TypeReplay

/-- Static verification follows the lexical environment at the current
expression. In particular its live set can be smaller than the SSA domain. -/
structure CheckedAt (prog : Prog) (ct : ProgTypes) (src : Func) (ft : RawFuncTypes)
    (live : List VReg) (e : Expr) (env : Verify.Env) (tab : FuncTypes) (x : Verify.Ctx) : Prop where
  index : Verify.index prog = some env
  get : ct.get src.id = some tab
  raw : ft = tab.toRaw
  scope : LiveScope x ft live
  trace : CheckedExpr env src tab x e
  check : ∃ stop, Verify.verifyExpr env src x e = some stop

def WorkBound (prog : Prog) (a : SeedSite) (e : Expr) :=
  ∃ stop, lower prog a.ctx a.cursor e = .ok stop ∧ stop.work ≤ a.layout.work ∧
    stop.incomingBytes = incomingSize a.src

namespace SeedX86

/-- Adding stale runtime join bindings is harmless provided every
lexically visible lookup, including the loop head, stays fixed. -/
structure ScopeExt (src dst : Scope) : Prop where
  cc : dst.cc = src.cc
  head : dst.head = src.head
  lookup : ∀ i value, src.joins.lookup i = some value → dst.joins.lookup i = some value

end SeedX86

/-- A loop destination stores its own representation table. The outer
values and the loop ports keep their word positions along the body. -/
structure LoopAt (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes)
    (env : Verify.Env) (tab : FuncTypes) (a : SeedSite) (x : Verify.Ctx)
    (head : Option (List VReg × Expr)) (live ssa : List VReg)
    (ps : ValPorts) (body : Expr) (outer names : List VReg) (dst : Out) (l : Nat)
    (z : Verify.Ctx) : Prop where
  headEq : head = some (ps.map Prod.fst,body)
  port : ∃ t, x.loop = some t ∧ t.vs = ps.map Prod.snd
  restored : ∃ t, z.loop = some t ∧ t.vs = ps.map Prod.snd
  atHead : a.ctx.head = some (l,ps)
  label : a.layout.labels[l]? = some dst.code.size
  site : VerifiedSite prog (a.withScope a.ctx dst) body
  work : WorkBound prog (a.withScope a.ctx dst) body
  check : CheckedAt prog ct a.src ft ((ps.map Prod.fst).reverse ++ outer) body env tab z
  distinct : (ps.map Prod.fst).Nodup
  typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2
  available : ∀ j ∈ outer, j ∈ live
  known : ∀ j ∈ ps.map Prod.fst, j ∈ ssa
  same : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, dst.words j = a.cursor.words j
  valid : SSA ft dst names
  scope : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, j ∈ names
  separate : Separate dst

structure JoinAt (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes)
    (env : Verify.Env) (tab : FuncTypes) (a : SeedSite) (x : Verify.Ctx)
    (r : RawState) (live ssa : List VReg) (j : JoinId)
    (ps : ValPorts) (body : Expr) (outer names : List VReg) (dst : Out) (l : Nat)
    (z : Verify.Ctx) (src : Scope) (head : Option (List VReg × Expr)) : Prop where
  target : r.joins.find? j = some (ps.map Prod.fst,body)
  loop : r.joinLoops.find? j = some head
  port : ∃ t, x.joins.get j = some t ∧ t.vs = ps.map Prod.snd
  lookup : a.ctx.joins.lookup j = some (l,ps)
  label : a.layout.labels[l]? = some dst.code.size
  original : VerifiedSite prog (a.withScope src dst) body
  work : WorkBound prog (a.withScope src dst) body
  header : a.headOk prog src head
  visible : ScopeExt src {a.ctx with head := src.head}
  check : CheckedAt prog ct a.src ft ((ps.map Prod.fst).reverse ++ outer) body env tab z
  distinct : (ps.map Prod.fst).Nodup
  typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2
  available : ∀ i ∈ outer, i ∈ live
  known : ∀ i ∈ ps.map Prod.fst, i ∈ ssa
  same : ∀ i ∈ (ps.map Prod.fst).reverse ++ outer, dst.words i = a.cursor.words i
  valid : SSA ft dst names
  scope : ∀ i ∈ (ps.map Prod.fst).reverse ++ outer, i ∈ names
  separate : Separate dst

/-- Keep the scope used by lowering even after a jump leaves stale
bindings in the runtime label maps. -/
structure LexicalCode (prog : Prog) (a : SeedSite) (x : Verify.Ctx)
    (r : RawState) (src : Scope) : Prop where
  site : VerifiedSite prog (a.withScope src a.cursor) r.expr
  ext : ScopeExt src a.ctx
  head : a.headOk prog src r.loopTarget
  absent : ∀ j, x.joins.get j = none → src.joins.lookup j = none

structure Further (x z : Verify.Ctx) (live ssa bound names : List VReg) (o dst : Out) : Prop where
  size : x.vs.size ≤ z.vs.size
  grows : ∀ i ∈ live, i ∈ bound
  includes : ∀ i ∈ ssa, i ∈ names
  keeps : ∀ i < x.vs.size, dst.words i = o.words i

/-- Only labels in the original lexical environment must still resolve
to their old expressions and saved loop heads. -/
structure LabelMap (src dst : SeedX86.Scope) (r y : RawState) : Prop where
  cc : dst.cc = src.cc
  lookup : ∀ i value, src.joins.lookup i = some value →
    dst.joins.lookup i = some value ∧ y.joins.find? i = r.joins.find? i ∧
      y.joinLoops.find? i = r.joinLoops.find? i

/-- A lexical path stores a proof of each newly installed target and
the environment from which its body can resume. -/
inductive Paths (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes)
    (env : Verify.Env) (tab : FuncTypes) :
    SeedSite → Verify.Ctx → RawState → List VReg → List VReg → Prop where
  | start {a x r live ssa : _} :
      (∀ j, x.joins.get j = none) → x.loop = none → Paths prog ct ft env tab a x r live ssa
  | move {a x r live ssa ctx post z y bound names : _} :
      Paths prog ct ft env tab a x r live ssa →
      Further x z live ssa bound names a.cursor post →
      LabelMap a.ctx ctx r y → ctx.head = a.ctx.head → y.loopTarget = r.loopTarget →
      z.joins = x.joins → z.loop = x.loop →
      Paths prog ct ft env tab (a.withScope ctx post) z y bound names
  | join {a x r live ssa ctx post z y bound names j port ps body outer full dst l t : _} :
      Paths prog ct ft env tab a x r live ssa →
      Further x z live ssa bound names a.cursor post →
      LabelMap a.ctx ctx r y → ctx.head = a.ctx.head → y.loopTarget = r.loopTarget →
      z.joins = x.joins.put j port → z.loop = x.loop →
      JoinAt prog ct ft env tab (a.withScope ctx post) z y bound names j ps body outer full
        dst l t a.ctx r.loopTarget →
      (∀ i ∈ (ps.map Prod.fst).reverse ++ outer, i < z.vs.size) →
      (∀ i, t.joins.get i = none → a.ctx.joins.lookup i = none) →
      Paths prog ct ft env tab (a.withScope a.ctx dst) t {y with loopTarget := r.loopTarget}
        ((ps.map Prod.fst).reverse ++ outer) full →
      Paths prog ct ft env tab (a.withScope ctx post) z y bound names
  | loop {a x r live ssa ctx post z y bound names ps body outer l : _} :
      Paths prog ct ft env tab a x r live ssa →
      Further x z live ssa bound names a.cursor post →
      LabelMap a.ctx ctx r y → z.joins = x.joins →
      LoopAt prog ct ft env tab (a.withScope ctx post) z y.loopTarget bound names ps body outer
        names post l z →
      (∀ i, z.joins.get i = none → ctx.joins.lookup i = none) →
      (a.withScope ctx post).headOk prog ctx y.loopTarget →
      bound = (ps.map Prod.fst).reverse ++ outer →
      Paths prog ct ft env tab (a.withScope ctx post) z y bound names

structure Positioned (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes) (env : Verify.Env)
    (tab : FuncTypes) (a : SeedSite) (x : Verify.Ctx) (r : RawState)
    (live ssa : List VReg) (src : SeedX86.Scope) : Prop where
  check : CheckedAt prog ct a.src ft live r.expr env tab x
  lex : LexicalCode prog a x r src
  path : Paths prog ct ft env tab (a.withScope src a.cursor) x r live ssa

/-- Pin a suspended frame to the call site which created it. The receive
cursor and the SSA domains belong to that same call. -/
structure CallerAt (zone : StackRegion) (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (h : RawHeap) (m : PhysMem) (f : RawFrame) (c : PhysCaller)
    (live names : List VReg) (site : SeedSite) (ft : RawFuncTypes)
    (target : CallTarget) (args : List VReg) (callee : Callee) (pre post : Out)
    (bp parent : UInt64) (rest : List PhysCaller) : Prop where
  geom : FrameGeom zone site.fn m (c.sp + 8) bp parent rest
  ceiling : c.sp + 8 ≤ zone.high
  inside : zone.contains (c.sp + 8) site.fn.frameBytes
  work : site.layout.work ≤ site.fn.frameBytes
  occupied : ∀ l n, (l,n) ∈ f.hwStack → ∀ b, h.getBlock l = some b →
    c.sp + 8 + site.layout.work ≤ b.baseAddr
  link : site.linked prog q f.funcId
  typed : types.get f.funcId = some ft
  fid : c.pc.1 = f.funcId
  regs : SeedRegs h f.regs {m with privateSpills := c.spills} site.cursor
  cells : SeedCells h (c.sp + 8) site.fn.frameBytes f.hwStack
  labels : site.labels prog f.joins f.joinLoops f.loopTarget
  resolveOK : resolve prog site.cursor target args false = .ok callee
  marshalOK : marshal site.cursor .call callee.cc callee.args = .ok pre
  position : c.pc.2 = (pre.add callee.setup).code.size + 1
  invokeOK : invoke prog site.cursor target args f.outVals = .ok post
  source : ∃ caps outs sub fresh, VerifiedSite prog site
    (.call target args caps f.outVals outs sub fresh f.next)
  next : VerifiedSite prog (site.withScope site.ctx post) f.next
  room : WorkBound prog (site.withScope site.ctx post) f.next
  scope : ∀ j ∈ live, j ∈ names
  ssa : SSA ft site.cursor names
  outputs : ∀ p ∈ f.outVals.zip callee.returns,
    ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2
  distinct : f.outVals.Nodup
  fresh : ∀ i v, f.regs.find? i = some v → i ∉ f.outVals
  disjoint : Separate post
  checked : ∃ ct env tab x src r, collectProgTypes prog = some ct ∧
    Positioned prog ct ft env tab (site.withScope site.ctx post) x r
      (f.outVals.reverse ++ live) (f.outVals.reverse ++ names) src ∧
    r.expr = f.next ∧ r.joins = f.joins ∧ r.joinLoops = f.joinLoops ∧ r.loopTarget = f.loopTarget

/-- The return convention is fixed by the caller, even through a chain
of tail calls with different incoming argument areas. -/
def returnABI (f : Func) : CallConv × List Rep := (f.cc, f.retVals.map valRep)

def calleeABI (callee : Callee) : CallConv × List Rep := (callee.cc, callee.returns.map valRep)

inductive CallerFrames (zone : StackRegion) (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (h : RawHeap) (m : PhysMem) :
    UInt64 → Nat → (CallConv × List Rep) → List (List VReg) → List RawFrame → List PhysCaller → Prop where
  | nil {bp result} : CallerFrames zone prog q types h m bp 0 result [] [] []
  | cons {live names site ft target args callee pre post f fs c cs rest bp parent capacity} :
    CallerAt zone prog q types h m f c live names site ft target args callee pre post bp parent cs →
    capacity ≤ site.layout.work →
    CallerFrames zone prog q types h m parent (incomingSize site.src) (returnABI site.src) rest fs cs →
    CallerFrames zone prog q types h m bp capacity (calleeABI callee) (live :: rest) (f :: fs) (c :: cs)

theorem CallerFrames.lowerBound {result h m fs cs bp capacity base}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs cs)
    (top : ∀ c rest, cs = c :: rest → base ≤ c.sp) :
    ∀ c ∈ cs, base ≤ c.sp := by
  induction frames generalizing base with
  | nil => intro _ hit; cases hit
  | cons frame _ _ ih =>
    intro c hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact top _ _ rfl
    · apply ih _ c rest
      intro k tail eq
      rw [← frame.geom.link k tail eq]
      exact Nat.le_trans (top _ _ rfl) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) frame.geom.extent))

theorem CallerFrames.ordered {result h m fs cs bp capacity c}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs (c :: cs)) :
    ∀ k ∈ c :: cs, c.sp ≤ k.sp :=
  frames.lowerBound (by intro _ _ e; cases e; exact Nat.le_refl _)

theorem CallerFrames.transport {result h h' m m' fs cs bp capacity}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs cs) (stable : StableBlocks h h')
    (keep : ∀ c ∈ cs, ∀ addr, c.sp + 8 ≤ addr → m'.read addr .u64 = m.read addr .u64) :
    CallerFrames zone prog q types h' m' bp capacity result saved fs cs := by
  induction frames with
  | nil => exact .nil
  | cons frame fit _ ih =>
    exact .cons { frame with
      regs := stable.regs frame.regs rfl
      cells := stable.cells frame.cells
      occupied := by
        intro l n mem b get
        obtain ⟨_,eq,_⟩ := frame.cells _ _ mem
        obtain ⟨_,found,base,_⟩ := stable.kept _ _ eq
        rw [get] at found
        cases found
        rw [base]
        exact frame.occupied _ _ mem _ eq
      geom := frame.geom.transport fun a le => keep _ (.head _) a
        (Nat.le_trans (Nat.le_add_right _ _) le) } fit (ih fun c hit => keep c (.tail _ hit))

def ActiveFrames (zone : StackRegion) (prog : Prog) (q : PhysProg) (types : RawProgTypes) (a : SeedSite)
    (h : RawHeap) (s : PhysState) (saved : List (List VReg)) (fs : List RawFrame) : Prop :=
  ∃ bp, FrameGeom zone a.fn s.mem s.sp (s.gprs.get .rbp) bp s.callers ∧
    CallerFrames zone prog q types h s.mem bp (incomingSize a.src) (returnABI a.src) saved fs s.callers

theorem ActiveFrames.untouched {t h fs}
    (frames : ActiveFrames zone prog q types a h s saved fs) (keep : Untouched s t) :
    ActiveFrames zone prog q types a h t saved fs := by
  obtain ⟨bp,geom,rest⟩ := frames
  unfold ActiveFrames
  rw [keep.sp,keep.bp,keep.callers,keep.mem]
  exact ⟨bp,geom.transport (fun _ _ => rfl),rest.transport (.refl _) (fun _ _ _ _ => rfl)⟩

namespace CallerAt
variable {bp parent : UInt64} {older : List PhysCaller}
  {f : RawFrame} {c : PhysCaller} {site : SeedSite} {ft : RawFuncTypes}
  {target : CallTarget} {params : List VReg} {callee : Callee} {pre post : Out}

/-- Restore the exact caller used for the call, preserving the verified
cursor of the continuation. Only this caller's receive code is needed. -/
theorem resume {args caps wit fs cs t u vs xs endS}
    (frame : CallerAt zone prog q types r.heap s.mem f c live ssa site ft target params callee pre post bp parent older)
    (b : ControlAt rt.zone prog q r s a (.ret args caps wit))
    (current : VerifiedSite prog a (.ret args caps wit))
    (built : RawProgTypes.build prog = some types)
    (empty : r.hwStack = []) (raw : r.callStack = f :: fs) (stack : s.callers = c :: cs)
    (send : Send a r s t u args vs (marshalCode a.layout a.cursor .send a.ctx.cc args))
    (base : u.sp = c.sp) (bound : c.sp + 8 < UInt64.size)
    (atC : CodeAt site.fn c.pc.2 xs) (size : post.code.size = c.pc.2 + xs.length)
    (recv : Receive r.heap f.regs site.cursor post f.outVals vs (restore u c cs) endS xs) :
    ∃ y, RawMachine.resume .w64 r vs = some y ∧ PhysExec q mm rt s (.running endS) ∧
      VerifiedSeedSim rt.zone prog q types y endS (site.withScope site.ctx post) ft := by
  obtain ⟨_,_,code⟩ := current.retCode b
  obtain ⟨run,keep,_,fetch⟩ := send.run (mm := mm) (rt := rt) code
  have callers := keep.callers.trans stack
  have stk := keep.stack b.sim.stack
  rw [raw,callers] at stk
  cases stk with
  | cons top rest =>
    obtain ⟨_,_,_,_,_,_,⟨_,rd,addr⟩,_⟩ := top
    have popped := popCaller (mm := mm) (rt := rt) fetch callers base bound rd addr
    let start := restore u c cs
    have atS : AtCode q start xs := by
      refine ⟨site.fn,?_,atC⟩
      change (q.funcs.find? fun fn => fn.id == c.pc.1) = _
      rw [frame.fid]; exact frame.link.2.2.1
    obtain ⟨rx,after,sp,_,pc⟩ := recv.transfers.run (mm := mm) (rt := rt) atS
    obtain ⟨env,binds,rs⟩ := recv.bind ((StableBlocks.refl _).regs frame.regs rfl)
    have height : (restore u c cs).sp = c.sp+8 := by
      change (UInt64.ofNat (u.sp+8)).toNat = _
      rw [base,uint64_toNat_ofNat_lt bound]
    let y := {r with
      funcId := f.funcId, expr := f.next, regs := env, joins := f.joins,
      joinLoops := f.joinLoops, loopTarget := f.loopTarget, hwStack := f.hwStack, callStack := fs,
      stackUsed := r.stackUsed - rawCallFrameOverhead .w64}
    let dst := site.withScope site.ctx post
    have link : dst.linked prog q y.funcId := frame.link
    have here := frame.next.here link
    have pos : endS.pc = (y.funcId,dst.cursor.code.size) := by
      change endS.pc = (f.funcId,post.code.size)
      rw [pc,size,← frame.fid]; rfl
    have cells : SeedCells y.heap endS.sp dst.fn.frameBytes y.hwStack := by
      rw [sp,height]; exact frame.cells
    refine ⟨y,?_,run.trans (popped.trans rx),⟨⟨⟨b.sim.program,b.sim.addresses,
      after.heap ((keep.heap b.sim.heap).spills _),b.sim.running,
      .body dst link pos here frame.labels rs cells,after.stack (rest.spills _),?_,?_⟩,
      rfl,link,pos,here,frame.labels,rs,cells⟩,frame.next,built,frame.typed⟩⟩
    · rw [RawMachine.resume,empty,raw]
      dsimp only [bind,Option.bind]
      rw [binds]; rfl
    · rw [after.trace]; change u.traceRev.reverse.filterMap PhysEvent.io? = r.ioLog
      rw [keep.trace]; exact b.sim.io
    · rw [after.trace]; change u.traceRev.reverse.filterMap PhysEvent.mmio? = r.mmioLog
      rw [keep.trace]; exact b.sim.mmio

end CallerAt

variable {cs : List RawChoice} {y : RawState} {u : PhysState} {ft : RawFuncTypes}
  {o : RawOutcome} {code : List (FuncId × PhysAddr)} {start : PhysAddr}

theorem SoloSim.heap (sim : SoloSim prog sc r) : r.heap = sc.heap.raw := by
  obtain ⟨t,get,_⟩ := sim.1.thread
  have eq := sim.2
  unfold RawEquiv projectRawState at eq
  rw [get] at eq
  cases eq
  rfl

theorem SoloSim.initWf {f : Func}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (collect : collectProgTypes prog = some ct)
    (ic : initConcState prog [] code start = some sc)
    (ir : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = []) :
    ConcStateWf prog ct sc ∧ SoloSim prog sc r := by
  have start := init_solo_sim solo ic ir
  have sim : SoloSim prog sc r := by
    refine ⟨start.1,start.2,?_⟩
    unfold initRawState at ir
    repeat obtain ⟨_,_,ir⟩ := option_bind_some ir
    cases ir; rfl
  rw [sim.heap] at addresses
  exact ⟨initConcState_wf verified collect ic addresses main
    (InitEntryOk.nullary ic quant values caps),sim⟩

theorem RegBisim.result {out}
    (inv : RegBisim live ssa saved r clean) (done : clean.outcome? = some o)
    (result : SeedOutcome clean.heap o out) :
    r.outcome? = some o ∧ SeedOutcome r.heap o out := by
  rw [inv.outcome,inv.heap]
  exact ⟨done,result⟩

/-- At a body boundary the physical prefix includes the entry sequence. -/
def BodyBudget (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat)
    (cs : List RawChoice) (r : RawState) (s : PhysState) : Prop :=
  ∀ pre c tail, cs = pre ++ c :: tail →
    let y := runRaw prog types mm noRawExtern lim pre r
    ∀ live ssa saved clean u a ft,
      PhysExec q mm rt s (.running u) → RegBisim live ssa saved y clean →
      VerifiedSeedSim rt.zone prog q types clean u a ft →
      PhysStepBudget prog q lim c y u a rt.zone

theorem BodyBudget.before (budget : BodyBudget prog q types mm rt lim cs r s)
    (ex : PhysExec q mm rt s (.running u)) : BodyBudget prog q types mm rt lim cs r u :=
  fun pre c tail split _ _ _ _ _ _ _ steps =>
    budget pre c tail split _ _ _ _ _ _ _ (ex.trans steps)

theorem BodyBudget.now (budget : BodyBudget prog q types mm rt lim (choice :: cs) r s)
    (inv : RegBisim live ssa saved r clean)
    (sim : VerifiedSeedSim rt.zone prog q types clean s a ft) :
    PhysStepBudget prog q lim choice r s a rt.zone := by
  have h := budget [] choice cs rfl
  rw [runRaw] at h
  exact h _ _ _ _ _ _ _ (.refl _) inv sim

theorem BodyBudget.next (budget : BodyBudget prog q types mm rt lim (choice :: cs) r s)
    (running : r.status = .running)
    (step : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (ex : PhysExec q mm rt s (.running u)) :
    BodyBudget prog q types mm rt lim cs y u := by
  intro pre c tail split
  have h := (budget.before ex) (choice :: pre) c tail (by rw [split,List.cons_append])
  rw [runRaw,running,step] at h
  exact h

namespace RegBisim
variable (inv : RegBisim live ssa saved r clean)
include inv

theorem expr : r.expr = clean.expr := by
  have h := congrArg RawState.expr inv.same
  exact h
theorem func : r.funcId = clean.funcId := by
  have h := congrArg RawState.funcId inv.same
  exact h
theorem stack : r.hwStack = clean.hwStack := by
  have h := congrArg RawState.hwStack inv.same
  exact h

theorem word {x} (hx : x ∈ live) : RawMachine.word clean x = RawMachine.word r x := by
  unfold RawMachine.word
  rw [inv.regs.agree x hx]

theorem ptr {x} (hx : x ∈ live) : RawMachine.ptr clean x = RawMachine.ptr r x := by
  unfold RawMachine.ptr
  rw [inv.regs.agree x hx]

theorem fresh {xs : List VReg} (free : ∀ x ∈ live, x ∉ xs) :
    ∀ x v, clean.regs.find? x = some v → x ∉ xs :=
  fun x v hit => free x (inv.regs.domain _ v hit)

theorem atExpr (e : Expr) :
    RegBisim live ssa saved {r with expr := e} {clean with expr := e} :=
  ⟨inv.scope,inv.regs,inv.frames,congrArg (fun y : RawState => {y with expr := e}) inv.same⟩

theorem put (d : VReg) (v : RawVal) :
    RegBisim (d :: live) (d :: ssa) saved (RawMachine.put r d v) (RawMachine.put clean d v) := by
  refine ⟨?_,inv.regs.insert d v,inv.frames,congrArg (fun y => RawMachine.put y d v) inv.same⟩
  intro x mem
  exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (inv.scope x))

theorem withStatus (st : RawStatus) :
    RegBisim live ssa saved {r with status := st} {clean with status := st} :=
  ⟨inv.scope,inv.regs,inv.frames,congrArg (fun y : RawState => {y with status := st}) inv.same⟩

theorem bind {ds vs} (eq : RawMachine.bind r ds vs = some y) :
    ∃ shadow, RawMachine.bind clean ds vs = some shadow ∧
      RegBisim (ds.reverse ++ live) (ds.reverse ++ ssa) saved y shadow := by
  unfold RawMachine.bind at eq ⊢
  obtain ⟨env,write,done⟩ := option_bind_some eq
  cases done
  obtain ⟨env',binds,regs⟩ := inv.regs.bindVals write
  rw [binds]
  refine ⟨_,rfl,?_,regs,inv.frames,congrArg (fun u : RawState => {u with regs := env'}) inv.same⟩
  intro x mem
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp_right (inv.scope x))

theorem suspendCall (ds : List VReg) (next : Expr) :
    RegBisim live ssa (live :: saved) (ABI.suspend r ds next) (ABI.suspend clean ds next) := by
  rw [← inv.same]
  exact ⟨inv.scope,inv.regs,LiveFrames.cons (f := ABI.saved r ds next) inv.regs inv.frames,rfl⟩

theorem emptyFrames (empty : clean.callStack = []) : r.callStack = [] := by
  have h := inv.frames
  rw [empty] at h
  generalize r.callStack = fs at h ⊢
  cases h
  rfl

theorem rawStep (sim : VerifiedSeedSim rt.zone prog q types clean s a ft)
    (raw : RawMachine.transition prog types mm noRawExtern lim choice r = some y) :
    stepRaw prog types mm noRawExtern lim choice r = .ok y := by
  rw [stepRaw,inv.status,sim.control.sim.running,raw]

end RegBisim

theorem VerifiedSeedSim.atExpr {e : Expr} {z}
    (sim : VerifiedSeedSim z prog q types clean s a ft) (eq : clean.expr = e) :
    VerifiedSite prog a e ∧ ControlAt z prog q clean s a e := by
  rw [← eq]
  exact ⟨sim.site,sim.control⟩

/-- A terminal step is stated on the unmodified raw execution. -/
def Finishes (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat) (choice : RawChoice)
    (r : RawState) (s : PhysState) : Prop :=
  ∃ y o out, stepRaw prog types mm noRawExtern lim choice r = .ok y ∧
    PhysExec q mm rt s out ∧ y.outcome? = some o ∧ SeedOutcome y.heap o out

namespace RegBisim
variable (inv : RegBisim live ssa saved r clean)
  (sim : VerifiedSeedSim rt.zone prog q types clean s a ft)
include inv sim

theorem finishTrap {cap} (eq : r.expr = .trap cap) :
    Finishes prog q types mm rt lim choice r s := by
  obtain ⟨site,b⟩ := sim.atExpr (inv.expr.symm.trans eq)
  obtain ⟨_,ex,logs⟩ := site.runTrap (mm := mm) (ext := noRawExtern) (lim := lim)
    (choice := choice) b sim.get
  refine ⟨{r with status := .trapped},.trapped clean.ioLog clean.mmioLog,_,inv.rawStep sim ?_,ex,
    (inv.withStatus .trapped).result rfl (.trapped logs.1 logs.2)⟩
  rw [RawMachine.transition,inv.func,sim.get,eq]
  rfl

theorem finishExit {x cap v} (eq : r.expr = .exit x cap) (scope : x ∈ live)
    (read : RawMachine.word r x = some v) (decl : RuntimeDecl q 3 "rt_exit")
    (al : s.sp % ArchId.x86_64.stackAlign = 0) :
    Finishes prog q types mm rt lim choice r s := by
  obtain ⟨site,b⟩ := sim.atExpr (inv.expr.symm.trans eq)
  obtain ⟨_,_,ex,logs⟩ := site.runExit (mm := mm) (ext := noRawExtern) (lim := lim)
    (choice := choice) b sim.get ((inv.word scope).trans read) decl al
  refine ⟨{r with status := .exited v},.exited v clean.ioLog clean.mmioLog,_,inv.rawStep sim ?_,ex,
    (inv.withStatus (.exited v)).result rfl (.exited logs.1 logs.2)⟩
  rw [RawMachine.transition,inv.func,sim.get,eq]
  dsimp only [Bind.bind,Option.bind]
  rw [read]
  rfl

theorem finishReturn {args caps wit t endS vs} (eq : r.expr = .ret args caps wit)
    (scope : ∀ x ∈ args, x ∈ live) (hw : clean.hwStack = []) (main : clean.callStack = [])
    (send : Send a clean s t endS args vs (marshalCode a.layout a.cursor .send a.ctx.cc args)) :
    Finishes prog q types mm rt lim choice r s := by
  obtain ⟨site,b⟩ := sim.atExpr (inv.expr.symm.trans eq)
  obtain ⟨_,ex,logs,res⟩ := site.runMainReturn (mm := mm) (ext := noRawExtern) (lim := lim)
    (choice := choice) b sim.get hw main send
  refine ⟨{r with status := .halted vs},.halted vs clean.ioLog clean.mmioLog,_,inv.rawStep sim ?_,ex,
    (inv.withStatus (.halted vs)).result rfl (.halted res logs.1 logs.2)⟩
  have read : RawMachine.values r args = some vs := (inv.regs.reads scope).symm.trans send.values
  rw [RawMachine.transition,inv.func,sim.get,eq]
  dsimp only [Bind.bind,Option.bind]
  rw [read,sim.control.sim.program.width]
  change RawMachine.resume .w64 r vs = _
  rw [RawMachine.resume,inv.stack,hw,inv.emptyFrames main,inv.func,eq]
  rfl

end RegBisim

def TargetLive (live : List VReg) : CallTarget → Prop
  | .indirect x | .closure x => x ∈ live
  | _ => True

namespace RegBisim
variable (inv : RegBisim live ssa saved r clean)
include inv

theorem used : r.stackUsed = clean.stackUsed := by
  have h := congrArg RawState.stackUsed inv.same
  exact h

theorem addr : r.nextAddr = clean.nextAddr := by
  have h := congrArg RawState.nextAddr inv.same
  exact h

theorem enter {target vs} (scope : TargetLive live target)
    (ent : RawMachine.enter prog r target vs = some y) :
    ∃ ds shadow, RawMachine.enter prog clean target vs = some shadow ∧
      RegBisim ds ds saved y shadow := by
  have finish {fid argv} {f : Func} {env : RegEnv}
      (bound : RawMachine.bindVals .empty (f.paramVals.map Prod.fst) argv = some env) :
      RegBisim (f.paramVals.map Prod.fst).reverse (f.paramVals.map Prod.fst).reverse saved
        (entered r fid f env) (entered clean fid f env) := by
    have empty : LiveRegs [] .empty .empty := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro x v get
      rw [SortedMap.find?_empty] at get
      contradiction
    obtain ⟨_,binds,regs⟩ := empty.bindVals bound
    rw [bound] at binds
    cases binds
    rw [List.append_nil] at regs
    exact ⟨fun _ h => h,regs,inv.frames,congrArg (fun u => entered u fid f env) inv.same⟩
  unfold RawMachine.enter at ent ⊢
  cases target
  case extern => cases ent
  case' direct fid => skip
  case' indirect x =>
    dsimp only [Bind.bind,Option.bind,pure,Pure.pure] at ent ⊢
    obtain ⟨v,hv,rest⟩ := option_bind_some ent
    obtain ⟨fid,hf,ent⟩ := option_bind_some rest
    rw [inv.word scope,hv,← inv.heap]
    dsimp only [Bind.bind,Option.bind]
    rw [hf]
  case' closure x =>
    dsimp only [Bind.bind,Option.bind,pure,Pure.pure] at ent ⊢
    obtain ⟨⟨l,off⟩,hp,rest⟩ := option_bind_some ent
    obtain ⟨bs,rd,rest⟩ := option_bind_some rest
    obtain ⟨v,dec,rest⟩ := option_bind_some rest
    obtain ⟨fid,hf,ent⟩ := option_bind_some rest
    rw [inv.ptr scope,hp,← inv.heap]
    dsimp only [Bind.bind,Option.bind]
    rw [rd]
    dsimp only [Bind.bind,Option.bind]
    rw [dec]
    dsimp only [Bind.bind,Option.bind]
    rw [hf]
  all_goals
    try dsimp only [Bind.bind,Option.bind,pure,Pure.pure] at ent ⊢
    obtain ⟨f,get,rest⟩ := option_bind_some ent
    obtain ⟨env,binds,done⟩ := option_bind_some rest
    cases done
    rw [get]
    dsimp only [Bind.bind,Option.bind]
    rw [binds]
    refine ⟨_,entered clean fid f env,?_,finish binds⟩
    unfold entered
    try rw [inv.heap]
    all_goals rfl

theorem call {target args ds next} (width : prog.wordWidth = .w64)
    (targetScope : TargetLive live target)
    (argsScope : ∀ x ∈ args, x ∈ live) (closed : prog.externs = [])
    (room : r.stackUsed + rawCallFrameOverhead .w64 ≤ lim)
    (call : RawMachine.call prog noRawExtern lim r target args ds next = some y) :
    ∃ names shadow, RawMachine.call prog noRawExtern lim clean target args ds next = some shadow ∧
      RegBisim names names (live :: saved) y shadow ∧
      ∀ k ≥ lim, RawMachine.call prog noRawExtern k clean target args ds next = some shadow := by
  have internal (id) : target ≠ .extern id := by
    intro eq
    subst target
    unfold RawMachine.call at call
    rw [width,ite_eq_right (Nat.not_lt_of_ge room)] at call
    obtain ⟨_,_,call⟩ := option_bind_some call
    rw [Prog.lookupExtern?,closed] at call
    cases call
  obtain ⟨vs,read⟩ : ∃ vs, RawMachine.values r args = some vs := by
    unfold RawMachine.call at call
    rw [width,ite_eq_right (Nat.not_lt_of_ge room)] at call
    cases target with
    | extern => exact False.elim (internal _ rfl)
    | _ =>
      obtain ⟨vs,get,_⟩ := option_bind_some call
      exact ⟨_,get⟩
  rw [callRaw width room internal read] at call
  obtain ⟨names,shadow,ent,rel⟩ := (inv.suspendCall ds next).enter targetScope call
  have cleanRead : RawMachine.values clean args = some vs := (inv.regs.reads argsScope).trans read
  rw [inv.used] at room
  have later (k) (le : lim ≤ k) := (callRaw (prog := prog) (ext := noRawExtern)
    (ds := ds) (next := next) width (Nat.le_trans room le) internal cleanRead).trans ent
  exact ⟨names,shadow,later _ (Nat.le_refl _),rel,later⟩

end RegBisim

namespace RegBisim
variable (inv : RegBisim live ssa saved r clean)
include inv

theorem push {n al len ptr proof}
    (step : RawMachine.push .w64 r lim choice n al len ptr proof = some y)
    (run : y.status = .running) :
    ∃ shadow, RegBisim (proof::ptr::len::live) (proof::ptr::len::ssa) saved y shadow ∧
      ∀ k ≥ lim, RawMachine.push .w64 clean k choice n al len ptr proof = some shadow := by
  unfold RawMachine.push at step
  dsimp only at step
  split at step
  · cases step; cases run
  · rename_i h
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    obtain ⟨le,small⟩ := not_or.mp h
    unfold RawMachine.allocate at step
    obtain ⟨_,alloc,done⟩ := option_bind_some step
    obtain ⟨⟨l,g⟩,get,vals⟩ := option_bind_some alloc
    cases vals
    cases done
    let base := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr al)
    let change := fun u : RawState => {u with
      heap := g, nextAddr := max u.nextAddr (base+n),
      hwStack := (u.heap.nextLoc,rawPaddedStackBytes n al) :: u.hwStack,
      stackUsed := u.stackUsed + rawPaddedStackBytes n al}
    let put := fun u => RawMachine.put (RawMachine.put (RawMachine.put u len
      (RawMachine.num n)) ptr (.ptr l 0)) proof .zeroSlot
    have rel := ((inv.put len (RawMachine.num n)).put ptr (.ptr l 0)).put proof .zeroSlot
    have same := congrArg change rel.same
    refine ⟨change (put clean),⟨rel.scope,rel.regs,rel.frames,same⟩,?_⟩
    intro k hk
    unfold RawMachine.push RawMachine.allocate
    dsimp only
    have ok : ¬ (decide (r.stackUsed + rawPaddedStackBytes n al > k) ||
        decide (base + n ≥ WordWidth.w64.maxAddr)) = true := by
      rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      exact not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt le) hk),small⟩
    rw [← inv.addr,← inv.used,← inv.heap,ite_eq_right ok,get]
    unfold change put base
    rw [inv.addr,inv.heap,inv.used]
    rfl

/-- Only the operands that control resource requests are needed to
transport the physical and logical bounds to the pruned state. -/
theorem budget {z} (width : prog.wordWidth = .w64)
    (b : SufficientBudget prog noRawExtern lim choice r s a z)
    (closed : prog.externs = [])
    (alloc : ∀ x y minA cell lo hi len ptr al mem base arms,
      r.expr = .branch (.brAllocCell x y minA cell lo hi len ptr al mem base) arms →
      x ∈ live ∧ y ∈ live)
    (calls : ∀ target xs caps ds outs sub fresh next,
      r.expr = .call target xs caps ds outs sub fresh next →
      TargetLive live target ∧ ∀ x ∈ xs, x ∈ live) :
    SufficientBudget prog noRawExtern lim choice clean s a z := by
  refine ⟨b.frame,b.work,b.aligned,?_,?_,by rw [← inv.used]; exact b.used,b.backing,?_,?_⟩
  · rw [← inv.heap]
    exact b.scratch
  · intro x y minA cell lo hi len ptr al mem base arms n k l h eq size alignment
    have he := inv.expr.trans eq
    obtain ⟨hx,hy⟩ := alloc _ _ _ _ _ _ _ _ _ _ _ _ he
    rw [inv.word hx] at size
    rw [inv.word hy] at alignment
    rw [← inv.addr,← inv.heap]
    exact b.alloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he size alignment
  · intro target xs caps ds outs sub fresh next eq
    have he := inv.expr.trans eq
    obtain ⟨hs,ha⟩ := calls _ _ _ _ _ _ _ _ he
    obtain ⟨lo,base,wr,t,call,run,ok,_⟩ := b.call _ _ _ _ _ _ _ _ he
    have room : r.stackUsed + rawCallFrameOverhead .w64 ≤ lim := by
      apply Nat.le_of_not_gt
      intro over
      unfold RawMachine.call at call
      rw [width,ite_eq_left over] at call
      cases call; cases run
    obtain ⟨_,_,step,rel,later⟩ := inv.call width hs ha closed room call
    exact ⟨lo,base,wr,_,step,rel.status.symm.trans run,by rw [← rel.used]; exact ok,later⟩
  · intro n al cell lo hi st len ptr proof top top' frame mem next eq
    obtain ⟨work,fit,addr,t,step,run,ok,_⟩ := b.push _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inv.expr.trans eq)
    obtain ⟨_,rel,later⟩ := inv.push step run
    exact ⟨work,fit,addr,_,later _ (Nat.le_refl _),rel.status.symm.trans run,
      by rw [← rel.used]; exact ok,later⟩

end RegBisim

theorem LiveFrames.top {f fs rest}
    (frames : LiveFrames (live :: rest) r.callStack clean.callStack)
    (raw : clean.callStack = f :: fs) :
    ∃ g gs, r.callStack = g :: gs ∧ {g with regs := f.regs} = f ∧
      LiveRegs live g.regs f.regs ∧ LiveFrames rest gs fs := by
  rw [raw] at frames
  generalize r.callStack = stack at frames ⊢
  cases frames with
  | cons regs more => exact ⟨_,_,rfl,rfl,regs,more⟩

theorem LiveRegs.unbind {actual shadow env' ds vs}
    (rel : LiveRegs live actual shadow) (step : RawMachine.bindVals shadow ds vs = some env') :
    ∃ env, RawMachine.bindVals actual ds vs = some env ∧
      LiveRegs (ds.reverse ++ live) env env' := by
  induction ds generalizing live actual shadow vs with
  | nil =>
    cases vs <;> cases step
    exact ⟨_,rfl,rel⟩
  | cons d ds ih =>
    cases vs with
    | nil => cases step
    | cons v vs =>
      rw [List.reverse_cons,List.append_assoc]
      exact ih (rel.insert d v) step

theorem RegBisim.resume {callerLive names rest f fs vs shadow}
    (inv : RegBisim live ssa (callerLive :: rest) r clean)
    (scope : ∀ j ∈ callerLive, j ∈ names)
    (stack : clean.callStack = f :: fs) (hw : clean.hwStack = [])
    (step : RawMachine.resume .w64 clean vs = some shadow) :
    ∃ result, RawMachine.resume .w64 r vs = some result ∧
      RegBisim (f.outVals.reverse ++ callerLive) (f.outVals.reverse ++ names) rest result shadow ∧
      shadow.callStack = fs ∧ shadow.heap = clean.heap ∧ shadow.hwStack = f.hwStack ∧ shadow.expr = f.next := by
  obtain ⟨g,gs,raw,eq,regs,frames⟩ := inv.frames.top stack
  rw [RawMachine.resume,hw,stack] at step
  dsimp only [Bind.bind,Option.bind] at step
  obtain ⟨env',binds,done⟩ := option_bind_some step
  cases done
  obtain ⟨env,write,after⟩ := regs.unbind binds
  rw [RawMachine.resume,inv.stack,hw,raw]
  dsimp only [Bind.bind,Option.bind]
  have outs : g.outVals = f.outVals := by
    have e := congrArg RawFrame.outVals eq
    exact e
  rw [outs,write]
  refine ⟨_,rfl,⟨?_,after,frames,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro j hit
    exact List.mem_append.mpr ((List.mem_append.mp hit).imp_right (scope j))
  · have same := congrArg (fun p : RawState × RawFrame => {p.1 with
        funcId := p.2.funcId, expr := p.2.next, regs := env',
        joins := p.2.joins, joinLoops := p.2.joinLoops, loopTarget := p.2.loopTarget,
        hwStack := p.2.hwStack, callStack := fs, stackUsed := p.1.stackUsed - rawCallFrameOverhead .w64})
        ((congrArg (fun u => (u,{g with regs := f.regs})) inv.same).trans
          (congrArg (Prod.mk clean) eq))
    exact same

namespace SeedX86

theorem layoutTy_map {P Q : Type} (f : P → Q) (t : ElemTy P) :
    layoutTy (t.mapPool f) = layoutTy t := by
  have erase (xs : List P) :
      (xs.map f).map (fun _ => PoolRef.static) = xs.map (fun _ => PoolRef.static) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,ih]
  cases t with
  | bits => rfl
  | data tid ps => exact congrArg (fun qs => ElemTy.data tid qs) (erase ps)
  | pack pid ps rs => exact congrArg (fun qs => ElemTy.pack pid qs rs) (erase ps)

theorem valRep_subst (σ : CallSubst) (v : ValTy PoolRef) :
    valRep (σ.substVal v) = valRep v := by
  cases v with
  | ptr t => exact congrArg Rep.ptr (layoutTy_map (PoolRef.subst σ.pools) t)
  | _ => rfl

theorem SSA.results {cursor : Out} {ds : List VReg} {ts : List (ValTy PoolRef)}
    (inv : SSA ft cursor ssa) (len : ds.length = ts.length)
    (typed : ∀ p ∈ ds.zip ts, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) :
    SSA ft (cursor.ports (ds.zip ts)) (ds.reverse ++ ssa) := by
  induction ds generalizing cursor ssa ts with
  | nil => cases ts <;> cases len; exact inv
  | cons d ds ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      obtain ⟨ty,get,rep⟩ := typed (d,t) (.head _)
      have bound := inv.bind get
      change valRep ty = valRep t at rep
      rw [rep] at bound
      rw [List.reverse_cons,List.append_assoc]
      exact ih bound (Nat.succ.inj len) (fun _ m => typed _ (.tail _ m))

end SeedX86

namespace CallerAt
variable {bp parent : UInt64} {older : List PhysCaller}
  {f : RawFrame} {c : PhysCaller} {site : SeedSite}
  {target : CallTarget} {params : List VReg} {callee : Callee} {pre post : Out}
  {h : RawHeap} {m : PhysMem}
  (frame : CallerAt zone prog q types h m f c live ssa site ft target params callee pre post bp parent older)
include frame

def recvCursor (pre : Out) (callee : Callee) (ds : List VReg) :=
  ((pre.add callee.setup).emit callee.jump).ports (ds.zip callee.returns)

theorem receiveCode :
    let cursor := recvCursor pre callee f.outVals
    let xs := marshalCode site.layout cursor .receive callee.cc f.outVals
    f.outVals.length = callee.returns.length ∧
    marshal cursor .receive callee.cc f.outVals = .ok post ∧
    CodeAt site.fn c.pc.2 xs ∧ post.code.size = c.pc.2 + xs.length := by
  have emit := frame.invokeOK
  unfold invoke at emit
  rw [frame.resolveOK] at emit
  dsimp only [Bind.bind,Except.bind] at emit
  split at emit
  · rename_i len
    rw [frame.marshalOK] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    have grow := (((Grows.marshal frame.marshalOK).trans (Grows.add _ callee.setup)).trans
      (Grows.emit _ callee.jump)).trans (Grows.ports _ (f.outVals.zip callee.returns))
    obtain ⟨_,_,_,_,src⟩ := frame.source
    obtain ⟨_,body,pfx,_⟩ := frame.next.region
    have span := marshalSpan (final := site.layout) (fid := site.src.id) emit
    have here := (span.located (grow.below src.below)
      ((Grows.lower body).codePrefix.trans pfx)).codeAt frame.link.2.2.2.2.1
    have ports := (Span.ports (final := site.layout) (fid := site.src.id)
      ((pre.add callee.setup).emit callee.jump) (f.outVals.zip callee.returns)).size
    have pc : c.pc.2 = (recvCursor pre callee f.outVals).code.size := by
      unfold recvCursor
      rw [ports,frame.position,Out.emit,Array.size_push]
      rfl
    exact ⟨Nat.eq_of_beq_eq_true len,emit,by rw [pc]; exact here,by rw [pc]; exact span.size⟩
  · cases emit

theorem receiveSSA (typed : ∀ p ∈ f.outVals.zip callee.returns,
    ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) :
    SSA ft post (f.outVals.reverse ++ ssa) := by
  obtain ⟨len,emit,_⟩ := frame.receiveCode
  have same := (SameSlots.marshal frame.marshalOK).trans (SameSlots.add pre callee.setup)
  have before : SameSlots site.cursor ((pre.add callee.setup).emit callee.jump) :=
    ⟨same.reps,same.next⟩
  exact ((frame.ssa.same before).results len typed).same (SameSlots.marshal emit)

end CallerAt

/-- Each live stack allocation belongs to an active or suspended raw
frame. This is the converse direction to the bounds in SeedCells. -/
def StackCovered (h : RawHeap) (stack : List (Loc × Nat)) (fs : List RawFrame) : Prop :=
  ∀ l b, h.getBlock l = some b → b.alive = true → b.isStack = true →
    ∃ n, (l,n) ∈ stack ∨ ∃ f ∈ fs, (l,n) ∈ f.hwStack

theorem StackCovered.pop {h f fs} (cover : StackCovered h [] (f :: fs)) :
    StackCovered h f.hwStack fs := by
  intro l b get alive st
  obtain ⟨n,here | ⟨g,hit,mem⟩⟩ := cover l b get alive st
  · cases here
  · rcases List.mem_cons.mp hit with rfl | tail
    · exact ⟨_,.inl mem⟩
    · exact ⟨_,.inr ⟨g,tail,mem⟩⟩

theorem StackCovered.suspend {h stack f fs} (cover : StackCovered h stack fs)
    (eq : f.hwStack = stack) : StackCovered h [] (f :: fs) := by
  intro l b get alive st
  obtain ⟨n,here | ⟨g,hit,mem⟩⟩ := cover l b get alive st
  · exact ⟨n,.inr ⟨f,.head _,by rw [eq]; exact here⟩⟩
  · exact ⟨n,.inr ⟨g,.tail _ hit,mem⟩⟩

theorem CallerFrames.cellsAbove {result h m fs cs bp capacity l b n base}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs cs)
    (top : ∀ c rest, cs = c :: rest → base ≤ c.sp)
    (get : h.getBlock l = some b) (hit : ∃ f ∈ fs, (l,n) ∈ f.hwStack) :
    base + 8 ≤ b.baseAddr := by
  induction frames generalizing base with
  | nil => obtain ⟨_,mem,_⟩ := hit; cases mem
  | cons frame _ _ ih =>
    obtain ⟨f,mem,here⟩ := hit
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨_,found,_,le,_⟩ := frame.cells _ _ here
      rw [get] at found
      cases found
      exact Nat.le_trans (Nat.add_le_add_right (top _ _ rfl) _) le
    · refine ih (base := base) ?_ ⟨f,rest,here⟩
      intro c tail eq
      rw [← frame.geom.link c tail eq]
      exact Nat.le_trans (top _ _ rfl) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) frame.geom.extent))

theorem ActiveFrames.clear {h fs n}
    (frames : ActiveFrames zone prog q types a h s saved fs) (fit : n ≤ a.fn.frameBytes) :
    ClearOf s.callers s.sp n := by
  obtain ⟨_,geom,rest⟩ := frames
  intro c hit
  exact .inr (rest.lowerBound (fun k cs eq => Nat.le_trans (Nat.add_le_add_left fit _)
    (Nat.le_trans geom.extent (Nat.le_of_eq (geom.link k cs eq)))) c hit)

/-- The state shared by the register simulation and the physical simulation. -/
structure RunningSeed (z : StackRegion) (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (r clean : RawState) (s : PhysState) (a : SeedSite) (ft : RawFuncTypes)
    (live ssa : List VReg) (saved : List (List VReg)) : Prop where
  bisim : RegBisim live ssa saved r clean
  sim : VerifiedSeedSim z prog q types clean s a ft
  names : SSA ft a.cursor ssa
  work : WorkBound prog a clean.expr
  frames : ActiveFrames z prog q types a clean.heap s saved clean.callStack
  linked : LinkedCodeImage q s.mem.code
  covered : StackCovered clean.heap clean.hwStack clean.callStack
  occupied : ∀ l n, (l,n) ∈ clean.hwStack → ∀ b, clean.heap.getBlock l = some b →
    s.sp + a.layout.work ≤ b.baseAddr

def Located (prog : Prog) (q : PhysProg) (types : RawProgTypes) (ct : ProgTypes)
    (zone : StackRegion) (r : RawState) (s : PhysState) (saved : List (List VReg)) :=
  ∃ clean a ft live ssa env tab x src,
    RunningSeed zone prog q types r clean s a ft live ssa saved ∧ Separate a.cursor ∧
    Positioned prog ct ft env tab a x r live ssa src

namespace RunningSeed

theorem running {z} (h : RunningSeed z prog q types r clean s a ft live ssa saved) :
    r.status = .running := h.bisim.status.trans h.sim.control.sim.running

theorem ret {f fs c callers rest site callerType target params callee pre post
    callerLive names args caps wit t vs endS bp parent}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa (callerLive :: rest))
    (eq : r.expr = .ret args caps wit) (scope : ∀ x ∈ args, x ∈ live)
    (frame : CallerAt rt.zone prog q types clean.heap s.mem f c callerLive names site
      callerType target params callee pre post bp parent callers)
    (geom : FrameGeom rt.zone a.fn s.mem s.sp (s.gprs.get .rbp) bp s.callers)
    (more : CallerFrames rt.zone prog q types clean.heap s.mem parent (incomingSize site.src) (returnABI site.src) rest fs callers)
    (raw : clean.callStack = f :: fs) (stack : s.callers = c :: callers)
    (hw : clean.hwStack = []) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (typed : ∀ p ∈ f.outVals.zip callee.returns,
      ∃ ty, callerType.valTy p.1 = some ty ∧ valRep ty = valRep p.2)
    (send : Send a clean s t u args vs (marshalCode a.layout a.cursor .send a.ctx.cc args))
    (sent : ∀ addr, s.sp + a.fn.frameBytes ≤ addr → t.mem.read addr .u64 = s.mem.read addr .u64)
    (received : ∀ addr, c.sp + 8 + site.fn.frameBytes ≤ addr →
      endS.mem.read addr .u64 = u.mem.read addr .u64)
    (recv : Receive clean.heap f.regs site.cursor post f.outVals vs (restore u c callers) endS
      (marshalCode site.layout (CallerAt.recvCursor pre callee f.outVals) .receive callee.cc f.outVals)) :
    ∃ result shadow, stepRaw prog types mm noRawExtern lim choice r = .ok result ∧
      PhysExec q mm rt s (.running endS) ∧
      RunningSeed rt.zone prog q types result shadow endS (site.withScope site.ctx post)
        callerType (f.outVals.reverse ++ callerLive) (f.outVals.reverse ++ names) rest := by
  obtain ⟨_,_,realStack,_⟩ := h.bisim.frames.top raw
  have bound := (budget.pop _ _ _ _ _ _ _ eq realStack stack).1
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,code,size⟩ := frame.receiveCode
  obtain ⟨_,_,atC⟩ := src.retCode b
  obtain ⟨_,sf,sp,bpEq,_⟩ := send.transfers.run (mm := mm) (rt := rt) atC.left
  have g : FrameGeom rt.zone a.fn t.mem t.sp (t.gprs.get .rbp) bp t.callers := by
    rw [sp,bpEq,sf.callers]
    exact geom.transport sent
  obtain ⟨v,left,height,restored,mem,_⟩ := g.leave
  rw [send.leave] at left
  cases left
  have base := height.trans (g.link _ _ (sf.callers.trans stack))
  obtain ⟨shadow,resume,steps,sim⟩ := frame.resume (mm := mm) b src h.sim.built hw raw stack
    send base bound code size recv
  obtain ⟨result,ret,inv,fsEq,heapEq,hwEq,exprEq⟩ := h.bisim.resume frame.scope raw hw resume
  have read : RawMachine.values r args = some vs :=
    (h.bisim.regs.reads scope).symm.trans send.values
  have start : AtCode q (restore u c callers)
        (marshalCode site.layout (CallerAt.recvCursor pre callee f.outVals)
          .receive callee.cc f.outVals) := by
      refine ⟨site.fn,?_,code⟩
      change (q.funcs.find? fun fn => fn.id == c.pc.1) = _
      rw [frame.fid]
      exact frame.link.2.2.1
  obtain ⟨_,keep,spOut,bpOut,_⟩ := recv.transfers.run (mm := mm) (rt := rt) start
  refine ⟨result,shadow,h.bisim.rawStep h.sim ?_,steps,inv,sim,frame.receiveSSA typed,by rw [exprEq]; exact frame.room,?_,?_,?_,?_⟩
  · rw [RawMachine.transition,h.bisim.func,h.sim.get,eq]
    dsimp only [Bind.bind,Option.bind]
    rw [read,b.sim.program.width]
    exact ret
  · have after (addr) (le : c.sp + 8 + site.fn.frameBytes ≤ addr) :
        endS.mem.read addr .u64 = s.mem.read addr .u64 := by
      rw [received addr le,mem]
      apply sent
      have ext := geom.extent
      rw [geom.link _ _ stack] at ext
      exact Nat.le_trans ext (Nat.le_trans (Nat.le_add_right _ 8)
        (Nat.le_trans (Nat.le_add_right _ _) le))
    have heightOut : endS.sp = c.sp + 8 := by
      rw [spOut]
      change (UInt64.ofNat (u.sp + 8)).toNat = _
      rw [base,uint64_toNat_ofNat_lt bound]
    have restoredOut : endS.gprs.get .rbp = bp := bpOut.trans restored
    unfold ActiveFrames
    rw [fsEq,heapEq,keep.callers,heightOut,restoredOut]
    refine ⟨parent,frame.geom.transport after,more.transport (.refl _) ?_⟩
    intro k hit addr le
    apply after
    have next := frame.geom.extent
    cases callers with
    | nil => cases hit
    | cons hd tl =>
      rw [frame.geom.link _ _ rfl] at next
      exact Nat.le_trans next (Nat.le_trans (more.ordered k hit)
        (Nat.le_trans (Nat.le_add_right _ _) le))
  · have run := (send.run (mm := mm) (rt := rt) atC).2.1
    rw [keep.code]
    change LinkedCodeImage q u.mem.code
    rw [run.code]
    exact h.linked
  · rw [fsEq,heapEq,hwEq]
    have cover := h.covered
    rw [hw,raw] at cover
    exact cover.pop
  · rw [heapEq,hwEq,spOut]
    have heightOut : (restore u c callers).sp = c.sp + 8 := by
      change (UInt64.ofNat (u.sp + 8)).toNat = _
      rw [base,uint64_toNat_ofNat_lt bound]
    rw [heightOut]
    exact frame.occupied

end RunningSeed

namespace SeedX86

namespace Separate
variable {o dst : Out}

theorem init (f : Func) : Separate (initial f) := by
  intro x hx y hy ne i hi hit
  have rep (j) (lt : j < (initial f).reps.size) : (initial f).rep j = .int .u64 := by
    unfold Out.rep Array.getD
    rw [dite_eq_left lt]
    exact Array.getElem_replicate (n := f.numVals) (i := j) (v := Rep.int .u64) lt
  rw [Out.words,rep x hx] at hi
  rw [Out.words,rep y hy] at hit
  exact ne ((List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp hit))

theorem same (sep : Separate o) (eq : SameSlots o dst) : Separate dst := by
  intro x hx y hy ne
  rw [eq.reps] at hx hy
  rw [eq.words,eq.words]
  exact sep _ hx _ hy ne

theorem bind (sep : Separate o) (ok : RepsOk o) (d : VReg) (r : Rep) :
    Separate (o.bind d r) := by
  have disjoint {x} (hd : d < o.reps.size) (hx : x < o.reps.size) (ne : x ≠ d)
      (i) (mem : i ∈ (o.bind d r).words d) (old : i ∈ o.words x) : False := by
    have low := ok.bound hx _ old
    have away := ok.fresh hd ne
    rw [Out.words,bind_rep hd] at mem
    cases r with
    | erased => cases mem
    | vec =>
      rcases List.mem_cons.mp mem with rfl | inRange
      · exact away old
      · exact Nat.not_le_of_lt low (range_bounds inRange).1
    | _ => cases List.mem_singleton.mp mem; exact away old
  have other {x} (ne : x ≠ d) : (o.bind d r).words x = o.words x := by
    unfold Out.words
    rw [bind_other ne]
  intro x hx y hy ne i mem hit
  rw [bind_size] at hx hy
  cases Nat.decEq x d with
  | isTrue eq =>
    subst x
    rw [other (Ne.symm ne)] at hit
    exact disjoint hx hy (Ne.symm ne) i mem hit
  | isFalse nx =>
    rw [other nx] at mem
    cases Nat.decEq y d with
    | isTrue eq => subst y; exact disjoint hy hx ne i hit mem
    | isFalse ny => rw [other ny] at hit; exact sep _ hx _ hy ne i mem hit

theorem ports (sep : Separate o) (ok : RepsOk o) (ps : ValPorts) : Separate (o.ports ps) := by
  induction ps generalizing o with
  | nil => exact sep
  | cons p ps ih => exact ih (sep.bind ok p.1 (valRep p.2)) (ok.bind _ _)

end Separate

theorem RepsOk.distinct {o : Out} (ok : RepsOk o) {x} (lt : x < o.reps.size) :
    (o.words x).Nodup := by
  unfold Out.words
  cases rep : o.rep x with
  | erased => exact .nil
  | vec w n =>
    apply List.nodup_cons.mpr
    exact ⟨fun hit => Nat.not_le_of_lt lt
      (Nat.le_trans (ok.extra _ _ _ rep).1 (range_bounds hit).1),range_distinct _ _⟩
  | _ => exact List.nodup_cons.mpr ⟨List.not_mem_nil,.nil⟩

end SeedX86

namespace SeedX86

def runtimeName : Nat → String
  | 0 => "rt_alloc_aligned"
  | 1 => "rt_free_cell"
  | 2 => "rt_futex_wait_eq"
  | 3 => "rt_exit"
  | _ => ""

def Named : PhysInstr → Prop
  | .callExtern id name => name = runtimeName id
  | _ => True

def NamedList : List PhysInstr → Prop
  | [] => True
  | i::is => Named i ∧ NamedList is

def CodeNames (code : Array PhysInstr) : Prop :=
  ∀ (i : Nat) op, code[i]? = some op → Named op

def Aligned (n : Nat) := n != 0 && (n &&& (n-1)) == 0

theorem Aligned.max {a b} (ha : Aligned a = true) (hb : Aligned b = true) :
    Aligned (max a b) = true := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

/-- Global properties needed even for code in unchosen arms. Incoming
capacity is established by the prologue and fixed throughout the body. -/
structure Emission (o b : Out) : Prop where
  work : o.work ≤ b.work
  incoming : b.incomingBytes = o.incomingBytes
  aligned : Aligned o.align = true → Aligned b.align = true
  symbols : CodeNames o.code → CodeNames b.code
  slots : RepsOk o → Separate o → RepsOk b ∧ Separate b

namespace Emission
variable {o b u : Out} {l n k : Nat} {ctx : Scope} {c : NarrowCond}
  {args ds : List VReg} {ps : ValPorts} {x d off ptr one len pre post : VReg}

theorem trans (g : Emission o b) (h : Emission b u) : Emission o u := by
  refine ⟨Nat.le_trans g.work h.work,h.incoming.trans g.incoming,
    fun a => h.aligned (g.aligned a),fun names => h.symbols (g.symbols names),?_⟩
  intro ok sep
  exact (g.slots ok sep).elim h.slots

theorem refl (o : Out) : Emission o o :=
  ⟨Nat.le_refl _,rfl,id,id,fun ok sep => ⟨ok,sep⟩⟩

theorem push {code : Array PhysInstr} {op} (h : CodeNames code) (ok : Named op) :
    CodeNames (code.push op) := by
  intro j ins get
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp get
  rw [Array.getElem_push] at eq
  split at eq
  · rename_i lt
    exact h _ _ ((Array.getElem?_eq_getElem lt).trans (congrArg some eq))
  · cases eq; exact ok

theorem slotsOfSame (eq : SameSlots o b) (ok : RepsOk o) (sep : Separate o) :
    RepsOk b ∧ Separate b := by
  refine ⟨⟨?_,?_⟩,sep.same eq⟩
  · rw [eq.reps,eq.next]; exact ok.dense
  · unfold Out.rep; rw [eq.reps,eq.next]; exact ok.extra

theorem emit (o : Out) (i : PhysInstr) (named : Named i) : Emission o (o.emit i) :=
  ⟨Nat.le_refl _,rfl,id,fun h => push h named,slotsOfSame ⟨rfl,rfl⟩⟩

theorem patch (o : Out) (p : Patch) : Emission o (o.patch p) :=
  ⟨Nat.le_refl _,rfl,id,fun h => push h (op := .trap) trivial,slotsOfSame ⟨rfl,rfl⟩⟩

theorem space (o : Out) (n : Nat) : Emission o (o.space n) :=
  ⟨Nat.le_max_right _ _,rfl,id,id,slotsOfSame ⟨rfl,rfl⟩⟩

theorem bind (o : Out) (d : VReg) (r : Rep) : Emission o (o.bind d r) := by
  refine ⟨?_,?_,?_,?_,fun ok sep => ⟨ok.bind d r,sep.bind ok d r⟩⟩
  all_goals cases r <;> first | exact Nat.le_refl _ | rfl | exact id

theorem fold {α : Type} (f : Out → α → Out) (os : List α) (o : Out)
    (each : ∀ b a, Emission b (f b a)) : Emission o (os.foldl f o) := by
  induction os generalizing o with
  | nil => exact refl _
  | cons a _ ih => exact (each o a).trans (ih _)

theorem add (o : Out) (is : List PhysInstr) (ok : NamedList is) : Emission o (o.add is) := by
  induction is generalizing o with
  | nil => exact refl _
  | cons i _ ih => exact (emit o i ok.1).trans (ih _ ok.2)

theorem ports (o : Out) (ps : ValPorts) : Emission o (o.ports ps) :=
  fold (fun t (p : VReg × ValTy PoolRef) => t.bind p.1 (valRep p.2)) ps o (fun _ _ => bind _ _ _)

theorem reserve (o : Out) (n : Nat) : Emission o (o.reserve n) :=
  ⟨Nat.le_refl _,rfl,id,id,slotsOfSame ⟨rfl,rfl⟩⟩
theorem mark (g : Emission o b) (l : Nat) : Emission o (b.mark l) :=
  ⟨g.work,g.incoming,g.aligned,g.symbols,fun ok sep => (g.slots ok sep).elim (slotsOfSame (o := b) ⟨rfl,rfl⟩)⟩

local syntax "named_code" : tactic
local macro_rules | `(tactic| named_code) => `(tactic|
  first
    | exact True.intro
    | rfl
    | (constructor <;> named_code)
    | (rw [runtime_closed (by assumption)]; named_code))

theorem metadata (code : u.code = o.code) (same : SameSlots o u)
    (inc : u.incomingBytes = o.incomingBytes) (work : o.work ≤ u.work)
    (align : Aligned o.align = true → Aligned u.align = true) : Emission o u :=
  ⟨work,inc,align,by rw [code]; exact id,slotsOfSame same⟩

theorem copy (o : Out) (x d : VReg) : Emission o (o.copy x d) := add _ _ (by named_code)

theorem alias (o : Out) (x d : VReg) (r : Rep) : Emission o (o.alias x d r) :=
  (bind o d r).trans (fold (fun t (p : Nat × Nat) => t.copy p.1 p.2) _ _ (fun _ _ => copy _ _ _))

theorem stage (o : Out) (x off : Nat) (write : Bool) (tmp : X86Reg) :
    Emission o (SeedX86.stage o x off write tmp) := by
  unfold SeedX86.stage
  apply (space o _).trans
  apply fold
  intro b e
  cases e
  cases write <;> exact add _ _ (by named_code)

theorem parallel (ok : SeedX86.parallel o args ps = .ok u) : Emission o u := by
  unfold SeedX86.parallel at ok
  dsimp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · cases ok
      generalize h : (args.flatMap o.words).zipIdx = es
      generalize h' : (ps.flatMap fun p => o.words p.1).zipIdx = fs
      have g := fold (fun t (p : Nat × Nat) => t.copy p.1 (o.nextSlot+p.2)) es o
        (fun _ _ => copy _ _ _)
      exact (g.trans (fold (fun t (p : Nat × Nat) => t.copy (o.nextSlot+p.2) p.1) fs _
        (fun _ _ => copy _ _ _))).trans (metadata rfl ⟨rfl,rfl⟩ rfl (Nat.le_refl _) id)
    · cases ok
  · cases ok

theorem move (m : Moves) (dir : Direction) (x : VReg) :
    Emission m.out (moveOne dir m x).out := by
  unfold moveOne
  dsimp only
  cases m.out.rep x with
  | erased => exact refl _
  | sse w =>
    cases m.vec with
    | nil => exact refl _
    | cons => cases dir.reading <;> exact (space _ _).trans (add _ _ (by named_code))
  | vec w n =>
    cases m.vec with
    | nil => exact refl _
    | cons =>
      cases dir.reading with
      | false => exact (stage _ _ _ _ _).trans (emit _ _ (by named_code))
      | true => exact (emit _ _ (by named_code)).trans (stage _ _ _ _ _)
  | _ => cases m.gp with
    | nil => exact refl _
    | cons => cases dir.reading <;> exact emit _ _ (by named_code)

theorem alignMove (dir : Direction) (m : Moves) (x : VReg) (ok : Aligned m.align = true) :
    Aligned (moveOne dir m x).align = true := by
  have st (a) (ha : Aligned a = true) : Aligned (stacked m x a).align = true :=
    Aligned.max ha ok
  unfold moveOne
  dsimp only
  cases m.out.rep x with
  | erased => exact ok
  | sse =>
    cases m.vec
    · exact st 8 (by decide)
    · exact ok
  | vec w n =>
    cases m.vec
    · exact st w.align (by cases w <;> decide)
    · exact ok
  | _ =>
    cases m.gp
    · exact st 8 (by decide)
    · exact ok

theorem alignMoves (dir : Direction) (m : Moves) (xs : List VReg) (ok : Aligned m.align = true) :
    Aligned (xs.foldl (moveOne dir) m).align = true := by
  induction xs generalizing m with
  | nil => exact ok
  | cons x _ ih => exact ih _ (alignMove dir m x ok)

variable {rep : Rep} {wr : Bool} {tmp : X86Reg} {width : IntWidth} {f : FieldLayout} {bits : BitsRep} {i' : Nat} {d : VReg}

theorem moves (dir : Direction) (m : Moves) (as : List VReg) :
    Emission m.out (as.foldl (moveOne dir) m).out := by
  induction as generalizing m with
  | nil => exact refl _
  | cons x _ ih => exact (move m dir x).trans (ih _)

theorem entry {cc : CallConv} (ok : SeedX86.marshal o .entry cc args = .ok u) :
    Emission o {u with incomingBytes := o.incomingBytes} := by
  let m := args.foldl (moveOne .entry) (ABI.banks o .entry cc)
  have regs : Emission o m.out := moves .entry (ABI.banks o .entry cc) args
  cases ok
  have g := fold (ABI.stackEmit .entry) m.stack m.out
    (fun b e => (patch b (.incoming e.2 false)).trans (emit _ (.storePrivateSpill e.1 .rax) trivial))
  have done := regs.trans g
  exact ⟨done.work,rfl,done.aligned,done.symbols,fun a b =>
    (done.slots a b).elim (slotsOfSame (o := m.stack.foldl (ABI.stackEmit .entry) m.out) ⟨rfl,rfl⟩)⟩

theorem marshal {dir : Direction} {cc : CallConv} (ok : SeedX86.marshal o dir cc args = .ok u)
    (ne : dir ≠ .entry) : Emission o u := by
  let m := args.foldl (moveOne dir) (ABI.banks o dir cc)
  have regs : Emission o m.out := moves dir (ABI.banks o dir cc) args
  cases dir with
  | entry => exact False.elim (ne rfl)
  | call =>
    cases ok
    have g := fold (ABI.stackEmit .call) m.stack m.out (fun b e => by cases e; exact add _ _ (by named_code))
    have aligned : Aligned m.align = true :=
      alignMoves .call (ABI.banks o .call cc) args (show Aligned 16 = true by decide)
    exact (regs.trans g).trans (metadata rfl ⟨rfl,rfl⟩ rfl (Nat.le_max_left _ _)
      (fun old => Aligned.max old aligned))
  | tail =>
    change (if m.bytes > o.incomingBytes then Except.error "tail call grows incoming stack area"
      else Except.ok (m.stack.foldl (ABI.stackEmit .tail) m.out)) = .ok u at ok
    split at ok
    · cases ok
    · cases ok; exact regs.trans (fold _ _ _ (fun b e => by cases e; exact (emit _ _ (by named_code)).trans (patch _ _)))
  | receive | send =>
    change (if m.stack.isEmpty then Except.ok m.out
      else Except.error "return exceeds ABI register banks") = .ok u at ok
    split at ok
    · cases ok; exact regs
    · cases ok

theorem lane (o : Out) (op : SimdBinOp) (w : IntWidth) : Emission o (laneBin o op w) := by
  unfold laneBin
  split
  all_goals first
    | exact (((reserve o 1).trans (add _ _ (by named_code))).trans (patch _ _)).trans (emit _ _ (by named_code)) |>.mark _
    | exact add _ _ (by named_code)
    | exact emit _ _ (by named_code)

theorem access (o : Out) (write : Bool) (x off : Nat) (bits : BitsRep) :
    Emission o (SeedX86.access o write x off bits) := by
  unfold SeedX86.access
  cases bits <;> cases write <;> dsimp only
  all_goals try rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true)]
  all_goals first
    | exact add _ _ (by named_code)
    | exact (bind _ _ _).trans (add _ _ (by named_code))
    | exact (stage _ _ _ _ _).trans (add _ _ (by named_code))
    | exact ((bind _ _ _).trans (add _ _ (by named_code))).trans (stage _ _ _ _ _)

theorem splitIdx (o : Out) (i len pre one post : Nat) :
    Emission o (splitIndex o i len pre one post) :=
  ((((bind _ _ _).trans (bind _ _ _)).trans (bind _ _ _)).trans (copy _ _ _)).trans (add _ _ (by named_code))

theorem project (o : Out) (ptr d one : Nat) (f : FieldLayout) :
    Emission o (SeedX86.project o ptr d one f) :=
  ((bind _ _ _).trans (bind _ _ _)).trans (add _ _ (by named_code))

theorem foldFrom {α : Type} {f : Out → α → Out} {as : List α}
    (start : Emission o b) (each : ∀ t a, Emission t (f t a)) : Emission o (as.foldl f b) :=
  start.trans (fold _ _ _ each)

private theorem then_emit {ins : PhysInstr} (g : Emission o b) (safe : Named ins) : Emission o (b.emit ins) :=
  g.trans (emit _ _ safe)

private theorem then_add {is : List PhysInstr} (g : Emission o b) (safe : NamedList is) : Emission o (b.add is) :=
  g.trans (add _ _ safe)

private theorem then_bind (g : Emission o b) : Emission o (b.bind d rep) :=
  g.trans (bind _ _ _)

private theorem then_patch {p : Patch} (g : Emission o b) : Emission o (b.patch p) :=
  g.trans (patch _ _)

private theorem then_copy (g : Emission o b) : Emission o (b.copy x d) :=
  g.trans (copy _ _ _)

private theorem then_alias (g : Emission o b) : Emission o (b.alias x d rep) :=
  g.trans (alias _ _ _ _)

private theorem then_stage (g : Emission o b) : Emission o (SeedX86.stage b x off wr tmp) :=
  g.trans (stage _ _ _ _ _)

private theorem then_lane {op : SimdBinOp} (g : Emission o b) : Emission o (laneBin b op width) :=
  g.trans (lane _ _ _)

private theorem then_space (g : Emission o b) : Emission o (b.space n) :=
  g.trans (space _ _)

private theorem then_reserve (g : Emission o b) : Emission o (b.reserve n) :=
  g.trans (reserve _ _)

private theorem then_splitIdx (g : Emission o b) : Emission o (splitIndex b i' len pre one post) :=
  g.trans (splitIdx _ _ _ _ _ _)

private theorem then_project (g : Emission o b) : Emission o (SeedX86.project b ptr d one f) :=
  g.trans (project _ _ _ _ _)

private theorem then_access (g : Emission o b) : Emission o (SeedX86.access b wr x off bits) :=
  g.trans (access _ _ _ _ _)

private theorem then_ports (g : Emission o b) : Emission o (b.ports ps) :=
  g.trans (ports _ _)

local syntax "emit_out" : tactic
local macro_rules | `(tactic| emit_out) => `(tactic|
  with_reducible repeat first
    | assumption
    | apply Emission.refl
    | (apply then_emit; case safe => with_unfolding_all named_code)
    | (apply then_add; case safe => with_unfolding_all named_code)
    | apply then_bind
    | apply then_patch
    | apply then_copy
    | apply then_alias
    | apply then_stage
    | apply then_lane
    | apply then_space
    | apply then_reserve
    | apply then_splitIdx
    | apply then_project
    | apply then_access
    | apply then_ports
    | apply Emission.mark
    | (apply Emission.foldFrom; case each => intro t a; (try dsimp only); emit_out))

theorem simd {op : SimdOp} (ok : SeedX86.simd o op args d = .ok u) : Emission o u := by
  unfold SeedX86.simd at ok
  split at ok
  · cases ok; emit_out
  extract_lets at ok
  split at ok <;> (try dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok)
  all_goals first | (cases ok <;> emit_out) | (split at ok <;> cases ok <;> emit_out)

theorem compute {op : PureOp} (ok : SeedX86.compute o op args d = .ok u) : Emission o u := by
  unfold SeedX86.compute at ok
  split at ok
  all_goals first | exact simd ok | (cases ok <;> emit_out)

theorem ghost (o : Out) (op : GhostOp) : Emission o (SeedX86.ghost o op) := by
  unfold SeedX86.ghost
  split <;> emit_out

theorem transfer {wr : Bool} (ok : SeedX86.transfer prog o wr x args = .ok u) : Emission o u := by
  unfold SeedX86.transfer at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;> cases ok
      apply foldFrom (emit _ _ (by named_code))
      rintro t ⟨v,off,b⟩
      exact access _ _ _ _ _

theorem putTag {tid arm} (ok : SeedX86.putTag prog o tid arm x = .ok u) : Emission o u := by
  unfold SeedX86.putTag at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    all_goals first | (cases ok <;> emit_out) | (split at ok <;> cases ok <;> emit_out)

theorem unpack {pd arm zs} (ok : SeedX86.unpack pd o arm args ds zs = .ok u) : Emission o u := by
  unfold SeedX86.unpack at ok
  split at ok
  · split at ok <;> cases ok
    apply foldFrom
    · apply fold
      rintro t ⟨x,d,ty⟩
      exact alias _ _ _ _
    · exact fun _ _ => bind _ _ _
  · cases ok

theorem makePack {pid arm tag} (ok : SeedX86.makePack prog o pid arm tag ds args = .ok u) :
    Emission o u := by
  unfold SeedX86.makePack at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · split at ok
        all_goals first | cases ok | (split at ok <;> cases ok)
        all_goals
          apply foldFrom
          · apply foldFrom
            · first | exact refl _ | exact add _ _ (by named_code)
            · rintro t ⟨x,d⟩; exact alias _ _ _ _
          · exact fun _ _ => add _ _ (by named_code)
      · cases ok
    · cases ok

theorem memory (closed : prog.externs = []) {op : MemOp} (ok : SeedX86.memory prog o op = .ok u) : Emission o u := by
  cases op <;> rw [SeedX86.memory] at ok
  case load | take | store | put => exact transfer ok
  case putTag => exact putTag ok
  case mkPack => exact makePack ok
  case openPack =>
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · exact unpack ok
  case pushStack =>
    split at ok <;> cases ok
    rename_i valid
    refine Emission.trans (b := ((Out.lit _ _ _).patch _).emit _) ?_
      (metadata rfl ⟨rfl,rfl⟩ rfl (Nat.le_refl _) (fun old =>
        Aligned.max old valid))
    unfold Out.lit
    emit_out
  case ptrField =>
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · split at ok <;> cases ok <;> emit_out
      · cases ok
  case staticPtr =>
    split at ok
    · split at ok
      · split at ok <;> cases ok
        unfold Out.lit
        emit_out
      · cases ok
    · cases ok
  all_goals cases ok <;> (try unfold Out.lit) <;> emit_out

theorem effect (closed : prog.externs = []) {op : EffectOp} (ok : SeedX86.effect prog o op = .ok u) : Emission o u := by
  unfold SeedX86.effect at ok
  cases op <;> dsimp only at ok
  case atomicLoad => unfold atomicRead at ok; split at ok <;> cases ok <;> (try unfold pairStart) <;> emit_out
  case atomicStore => unfold atomicWrite at ok; split at ok <;> cases ok <;> (try unfold pairStart) <;> emit_out
  case atomicCas => unfold compareSwap at ok; split at ok <;> cases ok <;> emit_out
  case atomicRmw | atomicWaitEq => split at ok <;> cases ok <;> emit_out
  case fence kind _ _ _ =>
    split at ok <;> cases ok
    cases kind <;> apply foldFrom (emit _ _ (by named_code))
    all_goals rintro t ⟨x,d⟩; exact alias _ _ _ _
  all_goals cases ok <;> emit_out

theorem step {i : Instr} (closed : prog.externs = []) (ok : SeedX86.step prog o i = .ok u) : Emission o u := by
  cases i with
  | pure => exact compute ok
  | mem => exact memory closed ok
  | effect => exact effect closed ok
  | ghost => cases ok; exact ghost _ _

theorem dispatch (ok : SeedX86.dispatch o l n = .ok u) : Emission o u := by
  unfold SeedX86.dispatch at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok; emit_out
    · split at ok <;> cases ok <;> emit_out

theorem matchTest {tid} (ok : SeedX86.matchTest prog o l n tid x = .ok u) :
    Emission o u := by
  unfold SeedX86.matchTest at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact patch _ _
      · exact (add _ _ (by named_code)).trans (dispatch ok)
      · split at ok <;> cases ok; unfold selectTwo; emit_out
    · cases ok

theorem packTest {pid tag} (ok : SeedX86.packTest prog o l n pid tag args = .ok u) :
    Emission o u := by
  unfold SeedX86.packTest at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact patch _ _
      · split at ok
        · exact (emit _ _ (by named_code)).trans (dispatch ok)
        · cases ok
      all_goals
        split at ok
        · split at ok <;> cases ok; unfold selectTwo; emit_out
        · cases ok
    · cases ok

theorem alignment {a} (ok : SeedX86.alignment o x a = .ok u) : Emission o u := by
  unfold SeedX86.alignment at ok
  split at ok <;> cases ok
  exact add _ _ (by named_code)

theorem divideLen {stride} (ok : SeedX86.divideLen o l x stride d = .ok u) : Emission o u := by
  unfold SeedX86.divideLen at ok
  split at ok <;> cases ok
  emit_out

theorem binaryTest (closed : prog.externs = []) (ok : SeedX86.binaryTest prog o l c = .ok u) : Emission o u := by
  unfold SeedX86.binaryTest at ok
  split at ok
  · split at ok <;> cases ok <;> unfold selectTwo <;> emit_out
  · cases ok; unfold selectTwo; emit_out
  · cases ok; unfold selectTwo; emit_out
  · cases ok; emit_out
  · split at ok <;> cases ok
    · emit_out
    · unfold takeCompare takeSubtract
      split <;> emit_out
  · cases ok; unfold selectTwo; emit_out
  · dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      cases ok
      exact ((bind _ _ _).trans (alignment h)).trans ((patch _ _).trans (patch _ _))
  · exact divideLen ok
  · split at ok
    · split at ok
      · dsimp only [Bind.bind,Except.bind] at ok
        split at ok
        · exact (alias _ _ _ _).trans (divideLen ok)
        split at ok
        · cases ok
        · rename_i h
          exact (((alignment h).trans (patch _ _)).trans (alias _ _ _ _)).trans (divideLen ok)
      · cases ok
    · cases ok
  · split at ok <;> cases ok <;> emit_out
  all_goals cases ok <;> emit_out

theorem test (closed : prog.externs = []) (ok : SeedX86.test prog o l n c = .ok u) : Emission o u := by
  unfold SeedX86.test at ok
  split at ok
  · split at ok
    · exact (emit _ _ (by named_code)).trans (dispatch ok)
    · cases ok
  · exact matchTest ok
  · exact packTest ok
  · split at ok <;> cases ok; emit_out
  · split at ok
    · exact binaryTest closed ok
    · cases ok

theorem armEntry (ok : SeedX86.armEntry prog o c k = .ok u) : Emission o u := by
  unfold SeedX86.armEntry at ok
  split at ok
  · split at ok <;> split at ok <;> cases ok <;> emit_out
  · dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · split at ok
        · split at ok <;> cases ok
          apply fold
          rintro t ⟨⟨d,one⟩,f⟩
          exact project _ _ _ _ _
        · cases ok
      · cases ok
  · split at ok
    · dsimp only [Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      · exact unpack ok
    · cases ok
  · cases ok; exact refl _

theorem targetNames {target tail callee} (closed : prog.externs = [])
    (res : resolve prog o target args tail = .ok callee) :
    NamedList callee.setup ∧ Named callee.jump := by
  cases target <;> rw [resolve] at res
  case direct =>
    split at res <;> cases res
    cases tail <;> exact ⟨trivial,trivial⟩
  case extern =>
    cases tail
    · rw [Prog.lookupExtern?,closed] at res
      cases res
    · cases res
  all_goals
    split at res
    · split at res <;> cases res
      cases tail <;> named_code
    · cases res

theorem invoke {target} (closed : prog.externs = []) (ok : SeedX86.invoke prog o target args ds = .ok u) : Emission o u := by
  unfold SeedX86.invoke at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i res
    obtain ⟨setup,jump⟩ := targetNames closed res
    split at ok
    · split at ok
      · cases ok
      · rename_i send
        exact ((((marshal send (by intro h; cases h)).trans (add _ _ setup)).trans (emit _ _ jump)).trans (ports _ _)).trans (marshal ok (by intro h; cases h))
    · cases ok

-- During arm emission only the labels before the pending arm are frozen.
def ArmsEmit (prog : Prog) (arms : List Expr) :=
  ∀ {ctx : Scope} {o b u : Out} {c : NarrowCond} {l k : Nat},
    Emission o b → lowerArms prog ctx b c l k arms = .ok u → Emission o u

theorem lower {e : Expr} (closed : prog.externs = []) (ok : SeedX86.lower prog ctx o e = .ok u) : Emission o u := by
  induction e using Expr.rec (motive_2 := ArmsEmit prog) generalizing o u ctx with
  | step i next ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; exact (Emission.step closed h).trans (ih ok)
  | call _ _ _ _ _ _ _ _ ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; exact (Emission.invoke closed h).trans (ih ok)
  | threadJoin | exit => rw [SeedX86.lower] at ok; cases ok; exact Emission.add _ _ (by named_code)
  | trap => rw [SeedX86.lower] at ok; cases ok; exact Emission.emit _ _ (by named_code)
  | jp j ps _ _ body cont ih ic =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      have g := ((Emission.reserve o 1).trans (Emission.ports _ ps)).trans (ic h)
      exact (g.mark _).trans (ih ok)
  | loop _ _ _ ps _ _ body ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      have g := ((Emission.reserve o 1).trans (Emission.ports _ ps)).trans (Emission.parallel h)
      exact (g.mark _).trans (ih ok)
  | branch c es ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i h
        exact ih ((Emission.reserve o _).trans (Emission.test closed h)) ok
  | jmp | contLoop =>
    rw [SeedX86.lower] at ok
    split at ok
    · dsimp only [Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      · rename_i h; cases ok; exact (Emission.parallel h).trans (Emission.patch _ _)
    · cases ok
  | tailCall =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i res
      obtain ⟨setup,jump⟩ := targetNames closed res
      split at ok
      · cases ok
      · rename_i h
        cases ok
        exact (((Emission.marshal h (by intro eq; cases eq)).trans (Emission.add _ _ setup)).trans (Emission.patch _ _)).trans (Emission.emit _ _ jump)
  | ret =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; cases ok; exact ((Emission.marshal h (by intro eq; cases eq)).trans (Emission.patch _ _)).trans (Emission.emit _ _ (by named_code))
  | nil =>
    intro _ _ _ _ _ _ _ g ok
    rw [lowerArms] at ok
    cases ok; exact g
  | cons a rest ih ir =>
    intro ctx o b u c l k g ok
    rw [lowerArms] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i entry
      split at ok
      · cases ok
      · rename_i body
        exact ir (((g.mark (l+k)).trans (Emission.armEntry entry)).trans (ih body))
          ok

end Emission
end SeedX86

theorem WorkBound.step {i next post}
    (h : WorkBound prog a (.step i next)) (closed : prog.externs = [])
    (ok : SeedX86.step prog a.cursor i = .ok post) :
    post.work ≤ a.layout.work ∧ WorkBound prog (a.withScope a.ctx post) next := by
  obtain ⟨stop,lo,fit⟩ := h
  rw [lower,ok] at lo
  change lower prog a.ctx post next = .ok stop at lo
  exact ⟨Nat.le_trans (Emission.lower closed lo).work fit.1,stop,lo,fit⟩

namespace Edge
variable {o dst : Out} {ps : ValPorts} {args outer : List VReg}

theorem away (sep : Separate o) (dense : ∀ j ∈ ps.map Prod.fst, j < o.reps.size)
    {x} (lt : x < o.reps.size) (miss : x ∉ ps.map Prod.fst) :
    ∀ i ∈ o.words x, i ∉ dest o ps := by
  induction ps with
  | nil => exact fun _ _ => List.not_mem_nil
  | cons p ps ih =>
    rw [List.map_cons,List.mem_cons,not_or] at miss
    intro i hit mem
    exact (List.mem_append.mp mem).elim (sep _ lt _ (dense _ (.head _)) miss.1 _ hit)
      (ih (fun _ m => dense _ (.tail _ m)) miss.2 i hit)

theorem appendDistinct {xs ys : List Nat} (left : xs.Nodup) (right : ys.Nodup)
    (sep : ∀ i ∈ xs, i ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp left
    exact List.nodup_cons.mpr ⟨fun hit => (List.mem_append.mp hit).elim fresh
      (sep x (.head _)),ih nd (fun _ m => sep _ (.tail _ m))⟩

theorem distinct (ok : RepsOk o) (sep : Separate o)
    (dense : ∀ j ∈ ps.map Prod.fst, j < o.reps.size)
    (nd : (ps.map Prod.fst).Nodup) : (dest o ps).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have tail : ∀ j ∈ ps.map Prod.fst, j < o.reps.size :=
      fun _ h => dense _ (.tail _ h)
    have lt := dense p.1 (.head _)
    exact appendDistinct (ok.distinct lt) (ih tail nd.2) (away sep tail lt nd.1)

end Edge

namespace LiveScope
variable {x : Verify.Ctx}

theorem mem {j v} (h : LiveScope x ft live) (eq : x.val j = some v) : j ∈ live :=
  (h.names _).mpr ⟨_,eq⟩

theorem typed (h : LiveScope x ft live) {j} (mem : j ∈ live) : ∃ v, ft.valTy j = some v := by
  obtain ⟨_,eq⟩ := (h.names j).mp mem
  exact ⟨_,h.agrees _ _ eq⟩

theorem bound (h : LiveScope x ft live) {j} (mem : j ∈ live) : j < x.vs.size := by
  obtain ⟨_,eq⟩ := (h.names j).mp mem
  unfold Verify.Ctx.val Array.getD at eq
  split at eq
  · assumption
  · cases eq

theorem fresh (h : LiveScope x ft live) (regs : LiveRegs live r.regs clean.regs)
    {ds : List VReg} (new : ∀ j ∈ ds, x.vs.size ≤ j) :
    ∀ j v, clean.regs.find? j = some v → j ∉ ds :=
  fun _ _ get mem => Nat.not_le_of_lt (h.bound (regs.domain _ _ get)) (new _ mem)

theorem bind {y j v} (h : LiveScope x ft live) (eq : x.bindV j v = some y)
    (get : ft.valTy j = some v) : LiveScope y ft (j :: live) := by
  constructor
  · intro i
    cases Nat.decEq i j with
    | isTrue e =>
      subst i
      exact ⟨fun _ => ⟨v,Verify.Ctx.bindV_val_same eq⟩,fun _ => .head _⟩
    | isFalse ne =>
      rw [List.mem_cons,or_iff_right ne,Verify.Ctx.bindV_val_ne eq ne,h.names]
  · intro i t hit
    cases Nat.decEq i j with
    | isTrue e =>
      subst i
      rw [Verify.Ctx.bindV_val_same eq] at hit
      cases hit
      exact get
    | isFalse ne => rw [Verify.Ctx.bindV_val_ne eq ne] at hit; exact h.agrees _ _ hit

end LiveScope

namespace Edge
variable {o dst : Out} {ps : ValPorts} {args outer : List VReg}
  {x : Verify.Ctx} {w : ExistsWits}

/-- Placement can change the vector base but cannot change the arity. -/
theorem width {i j : Nat} {t v} (inv : SSA ft o ssa)
    (mi : i ∈ ssa) (mj : j ∈ ssa) (ti : ft.valTy i = some t)
    (tj : ft.valTy j = some v) (eq : valRep t = valRep v) :
    (o.words i).length = (o.words j).length := by
  obtain ⟨_,hi⟩ := inv.rep mi ti
  obtain ⟨_,hj⟩ := inv.rep mj tj
  rw [Out.words,Out.words,hi,hj,eq]
  cases valRep v with
  | vec => dsimp only [placed]; rw [List.length_cons,List.length_cons,List.length_range',List.length_range']
  | _ => rfl

theorem shapes (inv : SSA ft o ssa) (scope : LiveScope x ft live)
    (sub : ∀ j ∈ live, j ∈ ssa)
    (known : ∀ j ∈ ps.map Prod.fst, j ∈ ssa)
    (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2)
    (ok : x.args args ((ps.map Prod.snd).map w.substVal) = true) :
    (∀ i ∈ args, i ∈ live) ∧ Shapes o args ps := by
  induction args generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨fun _ h => (nomatch h),.nil⟩
    | cons => cases ok
  | cons i args ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      obtain ⟨j,t⟩ := p
      obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp ok
      rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : x.val i = some (w.substVal t) := of_decide_eq_true all.1
      have mem := scope.mem head
      obtain ⟨tail,shape⟩ := ih (ps := ps) (fun _ m => known _ (.tail _ m))
        (fun _ m => typed _ (.tail _ m))
        ((Bool.and_eq_true _ _).mpr ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩)
      refine ⟨?_,.cons (width inv (sub i mem) (known j (.head _)) (scope.agrees _ _ head)
        (typed _ (.head _)) (valRep_subst w.toCallSubst t)) shape⟩
      intro k hit
      rcases List.mem_cons.mp hit with rfl | m
      · exact mem
      · exact tail _ m

theorem scopeChange (inv : SSA ft o ssa) (scope : LiveScope x ft live)
    (sub : ∀ j ∈ live, j ∈ ssa) (sep : Separate o)
    (known : ∀ j ∈ ps.map Prod.fst, j ∈ ssa)
    (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2)
    (ok : x.args args ((ps.map Prod.snd).map w.substVal) = true)
    (nd : (ps.map Prod.fst).Nodup) (outerLive : ∀ j ∈ outer, j ∈ live)
    (size : dst.reps.size = o.reps.size)
    (same : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, dst.words j = o.words j) :
    ScopeChange o dst live outer args ps := by
  have dense (j) (m : j ∈ ps.map Prod.fst) : j < o.reps.size := by
    obtain ⟨_,_,ty,_⟩ := inv.known _ (known _ m)
    exact inv.lt ty
  have old (j) (m : j ∈ outer) : j < o.reps.size := by
    obtain ⟨_,ty⟩ := scope.typed (outerLive _ m)
    exact inv.lt ty
  obtain ⟨reads,shape⟩ := shapes inv scope sub known typed ok
  refine ⟨outerLive,reads,shape,distinct inv.ok sep dense nd,dense,
    fun j m => away sep dense (old j m),?_⟩
  intro j hit
  refine ⟨same j hit,?_⟩
  rw [size]
  exact (List.mem_append.mp hit).elim (fun h => dense j (List.mem_reverse.mp h)) (old j)

end Edge

namespace RunningSeed
variable {ps : ValPorts} {args outer names : List VReg} {l : Nat}
  {dst : Out} {ctx : Scope} {body : Expr} {head : Option (List VReg × Expr)}
  (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
include h

theorem transition (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y) :
    RawMachine.transition prog types mm noRawExtern lim choice r = some y := by
  rw [stepRaw,h.running] at raw
  cases eq : RawMachine.transition prog types mm noRawExtern lim choice r <;>
    rw [eq] at raw <;> cases raw
  rfl

theorem jump {caps wit}
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (edge : (∃ j, r.expr = .jmp j args caps wit ∧
        r.joins.find? j = some (ps.map Prod.fst,body) ∧ r.joinLoops.find? j = some head ∧
        a.ctx.joins.lookup j = some (l,ps)) ∨
      (r.expr = .contLoop args caps wit ∧ r.loopTarget = some (ps.map Prod.fst,body) ∧
        head = r.loopTarget ∧ a.ctx.head = some (l,ps)))
    (change : Edge.ScopeChange a.cursor dst live outer args ps)
    (cc : ctx.cc = a.ctx.cc) (label : a.layout.labels[l]? = some dst.code.size)
    (site : VerifiedSite prog (a.withScope ctx dst) body)
    (labels : (a.withScope ctx dst).labels prog clean.joins clean.joinLoops head)
    (scope : ∀ j ∈ (ps.map Prod.fst).reverse ++ outer, j ∈ names)
    (ssaDst : SSA ft dst names) (room : WorkBound prog (a.withScope ctx dst) body) :
    ∃ shadow t, PhysExec q mm rt s (.running t) ∧ Untouched s t ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope ctx dst) ft
        ((ps.map Prod.fst).reverse ++ outer) names saved := by
  have step := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt] at step
  obtain ⟨stop,lo,_⟩ := h.sim.site.region
  have both :
      (do RawMachine.bind {r with loopTarget := head,expr := body} (ps.map Prod.fst) (← RawMachine.values r args)) = some y ∧
      (do let mid ← parallel a.cursor args ps
          pure (mid.patch (.jump l))) = .ok stop := by
    rw [← h.bisim.expr] at lo
    rcases edge with ⟨j,eq,get,savedLoop,target⟩ | ⟨eq,get,rfl,target⟩
    · rw [eq,lower,target] at lo
      rw [eq] at step
      dsimp only [Bind.bind,Option.bind] at step
      rw [get,savedLoop] at step
      exact ⟨step,lo⟩
    · rw [eq,lower,target] at lo
      rw [eq] at step
      dsimp only [Bind.bind,Option.bind] at step
      rw [get] at step
      exact ⟨step,lo⟩
  obtain ⟨go,emit⟩ := both
  obtain ⟨vs,reads,binds⟩ := option_bind_some go
  unfold RawMachine.bind at binds
  obtain ⟨env,write,done⟩ := option_bind_some binds
  cases done
  cases par : parallel a.cursor args ps with
  | error => rw [par] at emit; cases emit
  | ok mid =>
    rw [par] at emit
    cases emit
    obtain ⟨shadow,t,rel,ex,keep,sim,ssa',frames,heap,hw⟩ := Edge.prunedJump (mm := mm)
      h.sim h.bisim change par lo reads write cc label site labels scope ssaDst
    refine ⟨shadow,t,ex,keep,rel,sim,ssa',by rw [← rel.expr]; exact room,?_,?_,?_,?_⟩
    · rw [frames,heap]
      exact h.frames.untouched keep
    · rw [keep.mem]
      exact h.linked
    · rw [frames,heap,hw]; exact h.covered
    · rw [hw,heap,keep.sp]; exact h.occupied

end RunningSeed

theorem SeedX86.SameSlots.parallel {o mid args ps} (emit : parallel o args ps = .ok mid) :
    SameSlots o mid := by
  have copies (o : Out) (es : List (Nat × Nat)) (base : Nat) (back : Bool) :
      SameSlots o (es.foldl (fun u p =>
        if back then u.copy (base+p.2) p.1 else u.copy p.1 (base+p.2)) o) := by
    induction es generalizing o with
    | nil => exact ⟨rfl,rfl⟩
    | cons hd tl ih =>
      rw [List.foldl_cons]
      refine SameSlots.trans ?_ (ih _)
      cases back <;> exact ⟨rfl,rfl⟩
  unfold SeedX86.parallel at emit
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at emit
  split at emit
  · split at emit
    · cases emit
      have sep := (copies o (Edge.source o args).zipIdx o.nextSlot false).trans
        (copies _ (Edge.dest o ps).zipIdx o.nextSlot true)
      exact ⟨sep.reps,sep.next⟩
    · cases emit
  · cases emit

theorem RunningSeed.loop {args caps wit ps outs noms body x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .loop args caps wit ps outs noms body)
    (scope : LiveScope x ft live) (sep : Separate a.cursor)
    (fresh : ∀ j ∈ ps.map Prod.fst, x.vs.size ≤ j)
    (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2)
    (ok : x.args args ((ps.map Prod.snd).map wit.substVal) = true)
    (nd : (ps.map Prod.fst).Nodup) :
    let base := (a.cursor.reserve 1).ports ps
    let ctx := {a.ctx with head := some (a.cursor.labels.size,ps)}
    ∃ mid shadow t, parallel base args ps = .ok mid ∧
      PhysExec q mm rt s (.running t) ∧ Untouched s t ∧
      Separate mid ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope ctx (mid.mark a.cursor.labels.size))
        ft ((ps.map Prod.fst).reverse ++ live) ((ps.map Prod.fst).reverse ++ ssa) saved := by
  intro base ctx
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨mid,par,label,span,site⟩ := src.loop
  let dst := mid.mark a.cursor.labels.size
  have reserve : SameSlots a.cursor (a.cursor.reserve 1) := ⟨rfl,rfl⟩
  have init := h.names.same reserve
  have names := init.ports typed
  have parallelSlots := SameSlots.parallel par
  have keep : SameSlots base dst := ⟨parallelSlots.reps,parallelSlots.next⟩
  have distinct := (sep.same reserve).ports init.ok ps
  have sub : ∀ j ∈ live, j ∈ (ps.map Prod.fst).reverse ++ ssa :=
    fun j m => List.mem_append.mpr (.inr (h.bisim.scope j m))
  have ch := Edge.scopeChange (dst := dst) names scope sub distinct
    (fun j m => List.mem_append.mpr (.inl (List.mem_reverse.mpr m))) typed ok nd
    (outer := live) (fun _ m => m) (congrArg Array.size keep.reps) (fun j _ => keep.words j)
  have step := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at step
  change (do
    let vs ← RawMachine.values r args
    RawMachine.bind {r with loopTarget := some (ps.map Prod.fst,body),expr := body} (ps.map Prod.fst) vs) = some y at step
  obtain ⟨vs,read,step⟩ := option_bind_some step
  obtain ⟨env,write,done⟩ := option_bind_some step
  cases done
  obtain ⟨env',binds,regs⟩ := h.bisim.regs.bindVals write
  have free := scope.fresh h.bisim.regs fresh
  have shadowRead : RawMachine.values clean args = some vs :=
    (h.bisim.regs.reads ch.argsLive).trans read
  have retained : Branch.Retains clean.regs a.cursor base :=
    ⟨fun j v hit => ports_words (a.cursor.reserve 1) (free j v hit),
      (Grows.ports (a.cursor.reserve 1) ps).next,fun _ _ _ _ _ => List.not_mem_nil⟩
  have layout := Edge.Layout.ofShapes names.ok (retained.same b.regs) par ch.shapes
    shadowRead binds ch.distinct ch.dense (dst := dst)
    (fun j v hit => (ch.slots _ (regs.domain j v hit)).1)
    (fun j v hit => site.reps.bound (ch.slots _ (regs.domain j v hit)).2)
    (fun j v hit => ch.away j (h.bisim.regs.domain j v hit))
  obtain ⟨_,lo,pfx,_⟩ := site.region
  have code := b.span span src.below ((Grows.lower lo).codePrefix.trans pfx)
  rw [← List.append_nil (Edge.code _ _ _)] at code
  obtain ⟨t,ex,preserve,rs,pos,_⟩ := Edge.run (mm := mm) (rt := rt) layout code
  have pc : t.pc = (clean.funcId,dst.code.size) := by
    rw [pos,b.pc]
    exact congrArg (Prod.mk _) span.size.symm
  have here := site.atScope b.linked
  have labels : (a.withScope ctx dst).labels prog clean.joins clean.joinLoops
      (some (ps.map Prod.fst,body)) := ⟨⟨_,ps,dst,rfl,rfl,label,here⟩,b.labels.2⟩
  let shadow := {clean with loopTarget := some (ps.map Prod.fst,body),expr := body,regs := env'}
  have same := congrArg (fun u : RawState =>
    {u with loopTarget := some (ps.map Prod.fst,body),expr := body,regs := env'}) h.bisim.same
  refine ⟨mid,shadow,t,par,ex,preserve,distinct.same parallelSlots,⟨?_,regs,h.bisim.frames,same⟩,
    ⟨⟨Edge.arrive (ctx := ctx) (dst := dst) b rfl here labels pc preserve rs,rfl,b.linked,pc,here,labels,rs,?_⟩,
      site,h.sim.built,h.sim.get⟩,names.same keep,?_,?_,?_,h.covered,?_⟩
  · intro j hit
    exact List.mem_append.mpr ((List.mem_append.mp hit).imp_right (h.bisim.scope j))
  · rw [preserve.sp]; exact b.cells
  · obtain ⟨stop,lo,fit⟩ := h.work
    rw [← h.bisim.expr,eq,lower,par] at lo
    exact ⟨stop,lo,fit⟩
  · exact h.frames.untouched preserve
  · rw [preserve.mem]; exact h.linked
  · rw [preserve.sp]; exact h.occupied

def joinState (r : RawState) (j : JoinId) (ps : ValPorts) (body cont : Expr) :=
  {r with
    joins := r.joins.insert j (ps.map Prod.fst,body),
    joinLoops := r.joinLoops.insert j r.loopTarget, expr := cont}

theorem RunningSeed.jp {j ps caps noms body cont x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .jp j ps caps noms body cont)
    (scope : LiveScope x ft live) (sep : Separate a.cursor)
    (fresh : ∀ i ∈ ps.map Prod.fst, x.vs.size ≤ i)
    (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2)
    (head : a.headOk prog {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
      clean.loopTarget) :
    let base := (a.cursor.reserve 1).ports ps
    let ctx := {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
    stepRaw prog types mm noRawExtern lim choice r = .ok (joinState r j ps body cont) ∧
    Separate base ∧
    RunningSeed rt.zone prog q types (joinState r j ps body cont) (joinState clean j ps body cont)
      s (a.withScope ctx base) ft live ((ps.map Prod.fst).reverse ++ ssa) saved := by
  intro base ctx
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨t,label,dest,site⟩ := src.jp
  have res : SameSlots a.cursor (a.cursor.reserve 1) := ⟨rfl,rfl⟩
  have init := h.names.same res
  have free := scope.fresh h.bisim.regs fresh
  have grow := (Grows.reserve a.cursor 1).trans (Grows.ports _ ps)
  have size := ((Span.reserve (final := a.layout) (fid := a.src.id) a.cursor 1).thenDo
    (Span.ports _ ps)).size
  have pc : s.pc = (clean.funcId,base.code.size) := by rw [b.pc,size]; rfl
  let shadow := joinState clean j ps body cont
  have labels : (a.withScope ctx base).labels prog shadow.joins shadow.joinLoops shadow.loopTarget := by
    refine ⟨head,?_⟩
    intro k vs e hit
    change (clean.joins.insert j (ps.map Prod.fst,body)).find? k = _ at hit
    change ∃ l ps' ctx' saved, ∃ start : Out, ctx.joins.lookup k = some (l,ps') ∧
      ps'.map Prod.fst = vs ∧ a.layout.labels[l]? = some start.code.size ∧
      (clean.joinLoops.insert j clean.loopTarget).find? k = some saved ∧
      a.headOk prog ctx' saved ∧ a.atExpr prog ctx' start e
    cases Nat.decEq k j with
    | isTrue same =>
      subst k
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact ⟨_,ps,a.ctx,_,t.mark a.cursor.labels.size,by rw [List.lookup_cons,nat_beq_self],
        rfl,label,SortedMap.find?_insert_same _ _ _,b.labels.1,dest.atScope b.linked⟩
    | isFalse ne =>
      rw [SortedMap.find?_insert_ne _ _ ne] at hit
      obtain ⟨l,p,c,g,o,find,more⟩ := b.labels.2 _ _ _ hit
      rw [SortedMap.find?_insert_ne _ _ ne]
      refine ⟨l,p,c,g,o,?_,more⟩
      unfold ctx
      dsimp only
      rw [List.lookup_cons,show (k == j) = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true ne)]
      exact find
  have keep : Branch.Retains clean.regs a.cursor base :=
    ⟨fun i v get => ports_words (a.cursor.reserve 1) (free i v get),grow.next,
      fun _ _ _ _ _ => List.not_mem_nil⟩
  have regs := keep.same b.regs
  have here := site.atScope b.linked
  refine ⟨h.bisim.rawStep h.sim ?_,(sep.same res).ports init.ok ps,
    ⟨fun i m => List.mem_append.mpr (.inr (h.bisim.scope i m)),h.bisim.regs,h.bisim.frames,
      congrArg (fun u => joinState u j ps body cont) h.bisim.same⟩,
    ⟨⟨⟨b.sim.program,b.sim.addresses,b.sim.heap,b.sim.running,
      .body (a.withScope ctx base) b.linked pc here labels regs b.cells,b.sim.stack,b.sim.io,b.sim.mmio⟩,
      rfl,b.linked,pc,here,labels,regs,b.cells⟩,site,h.sim.built,h.sim.get⟩,
    init.ports typed,by
      obtain ⟨stop,lo,fit⟩ := h.work
      rw [← h.bisim.expr,eq,lower] at lo
      dsimp only [Bind.bind,Except.bind] at lo
      split at lo
      · cases lo
      · rename_i run
        have body := Emission.lower b.sim.program.closed lo
        exact ⟨_,run,Nat.le_trans body.work fit.1,body.incoming.symm.trans fit.2⟩,h.frames,h.linked,h.covered,h.occupied⟩
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq]
  rfl

variable {m : PhysMem} {rsp : UInt64}

theorem EntryBudget.run {fn : PhysFunc}
    (room : EntryBudget rt.zone s fn) (fetch : q.fetch s.pc = some (enterFrame fn))
    (img : SeedHeap r.heap s.mem rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (nil : s.callers = []) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Frame r.heap s t ∧ t.pc = s.advance.pc ∧
      FrameGeom rt.zone fn t.mem t.sp (t.gprs.get .rbp) (s.gprs.get .rbp) t.callers := by
  cases Nat.decLt 16 fn.maxAlign with
  | isFalse short =>
    exact ⟨_,enter_short fetch (Nat.le_of_not_lt short) room.room,
      ⟨id,rfl,fun _ _ => rfl,rfl,rfl⟩,rfl,
      (FrameGeom.enterShort (Nat.le_of_not_lt short) room.room).mpr
        (by rw [nil]; intro _ _ e; cases e)⟩
  | isTrue tall =>
    obtain ⟨valid,inside,u,push,space⟩ := room.aligned tall
    have vacant := img.vacant inside (fun l b get _ st => by rw [initial l b get] at st; cases st)
    have mem : 8 ≤ s.sp ∧ s.mem.writable (s.sp-8) 8 = true := by
      unfold PhysState.push at push
      obtain ⟨_,lo,step⟩ := option_bind_some push
      obtain ⟨_,write,_⟩ := option_bind_some step
      unfold PhysMem.store PhysMem.storeBytes at write
      rw [encodeLE_length] at write
      unfold guard at lo
      split at lo
      · rename_i ge
        split at write
        · exact ⟨ge,by assumption⟩
        · cases write
      · cases lo
    have save : PushRoom r.heap s :=
      ⟨mem.1,mem.2,vacant,by rw [nil]; exact fun _ h => nomatch h⟩
    have eq := save.push (s.gprs.get .rbp)
    rw [push] at eq
    cases eq
    have frame := save.frame (s.gprs.get .rbp)
    exact ⟨_,enter_aligned fetch tall valid push space,
      ⟨frame.heap,frame.code,frame.saved,rfl,rfl⟩,rfl,
      FrameGeom.enterTall tall mem.1 inside (by rw [nil]; intro _ _ e; cases e) space⟩

theorem SeedProgram.fullEntry {f : Func} (program : SeedProgram prog q)
    (get : prog.lookupFunc? r.funcId = some f) (empty : f.paramVals = []) (expr : r.expr = f.body) :
    ∃ a, a.ctx.joins = [] ∧ EntrySite prog q r a ∧ VerifiedSite prog a r.expr ∧ Compiled prog f a.fn a.cursor a.layout ∧ WorkBound prog a r.expr := by
  obtain ⟨fn,find,funOk⟩ := program.lookup get
  obtain ⟨o,final,c⟩ := function_layout funOk
  let a : SeedSite := ⟨f,fn,{cc := f.cc},o,final⟩
  have id : f.id = r.funcId :=
    Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == r.funcId) get)
  have link : a.linked prog q r.funcId := ⟨get,id,find,funOk,c.done,rfl⟩
  have site : VerifiedSite prog a r.expr := by
    rw [expr]
    exact ⟨c.start,final,c.body,Prefix.refl _,fun _ _ _ => rfl⟩
  have entry := ABI.entrySpan c.done c.entry
  rw [empty] at entry
  have code := (entry.located (initial_below _) (Grows.lower c.body).codePrefix).codeAt c.done
  have sz : o.incomingBytes = incomingSize f := by have e := c.entry; cases e; rfl
  exact ⟨a,rfl,⟨link,code 0 _ rfl,entry.size,site.here link,rfl⟩,site,c,final,by rw [expr]; exact c.body,
    Nat.le_refl _,(Emission.lower program.closed c.body).incoming.trans sz⟩

theorem RunningSeed.enterFrom
    (program : SeedProgram prog q) (built : RawProgTypes.build prog = some types)
    (ir : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (room : ∀ a, EntrySite prog q r a → EntryBudget rt.zone (seedStart r m rsp) a.fn)
    (linked : LinkedCodeImage q m.code)
    (space : BodyBudget prog q types mm rt lim cs r (seedStart r m rsp)) :
    ∃ t a ft, PhysExec q mm rt (seedStart r m rsp) (.running t) ∧
      RunningSeed rt.zone prog q types r r t a ft [] [] [] ∧ Separate a.cursor ∧ a.ctx.joins = [] ∧
      BodyBudget prog q types mm rt lim cs r t := by
  obtain ⟨f,get,empty,expr,regs,joins,head,cells,stack⟩ := initFrames ir
  obtain ⟨_,ft,_,found,typed⟩ := VerifiedSite.rawLookup built get
  obtain ⟨a,noJoins,entry,site,c,bound⟩ := program.fullEntry get empty expr
  have inv := c.ssa typed (by rw [empty]; intro _ hit; cases hit)
  rw [empty] at inv
  have sep := ((Separate.init f).same (dst := (SeedX86.initial f).patch .enter)
    ⟨rfl,rfl⟩).ports ⟨(initial_ok f).dense,(initial_ok f).extra⟩ f.paramVals
  let s := seedStart r m rsp
  have fetch : AtCode q s [enterFrame a.fn] := by
    refine ⟨a.fn,entry.linked.2.2.1,?_⟩
    intro i op hit
    cases i with
    | zero => cases hit; exact entry.first
    | succ i => cases hit
  obtain ⟨t,run,keep,pc,geom⟩ := (room _ entry).run (mm := mm) fetch.head image initial rfl
  have pos : t.pc = (r.funcId,a.cursor.code.size) := by rw [pc,entry.cursor]; rfl
  have labels : a.labels prog r.joins r.joinLoops r.loopTarget := by
    rw [head,joins]
    refine ⟨entry.head,?_⟩
    intro j vs e hit
    rw [SortedMap.find?_empty] at hit
    cases hit
  have values : SeedRegs r.heap r.regs t.mem a.cursor := by
    rw [regs]
    intro x v hit
    rw [SortedMap.find?_empty] at hit
    cases hit
  have hw : SeedCells r.heap t.sp a.fn.frameBytes r.hwStack := by
    rw [cells]
    exact fun _ _ h => nomatch h
  have sim := seedSim_init program ir addresses image rsp
  refine ⟨t,a,ft,run,⟨RegBisim.init ir,⟨⟨⟨program,addresses,keep.heap image,sim.running,
    .body a entry.linked pos entry.body labels values hw,keep.stack sim.stack,?_,?_⟩,
    rfl,entry.linked,pos,entry.body,labels,values,hw⟩,site,built,found⟩,inv,bound,?_,?_,?_,?_⟩,
    sep.same (SameSlots.marshal c.entry),noJoins,BodyBudget.before space run⟩
  · rw [keep.trace]; exact sim.io
  · rw [keep.trace]; exact sim.mmio
  · refine ⟨_,geom,?_⟩
    have same := entry.linked.1
    rw [get] at same
    have noArgs : a.src.paramVals = [] := by rw [← Option.some.inj same,empty]
    rw [stack,keep.callers,incomingSize,noArgs]
    exact .nil
  · rw [keep.code]; exact linked
  · intro l b hit _ st
    rw [initial l b hit] at st
    cases st
  · rw [cells]; intro _ _ hit; cases hit

theorem RunningSeed.enter
    (program : SeedProgram prog q) (built : RawProgTypes.build prog = some types)
    (ir : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : PhysRunBudget prog q types mm rt lim cs r (seedStart r m rsp)) :
    ∃ t a ft, PhysExec q mm rt (seedStart r m rsp) (.running t) ∧
      RunningSeed rt.zone prog q types r r t a ft [] [] [] ∧ Separate a.cursor ∧ a.ctx.joins = [] ∧
      BodyBudget prog q types mm rt lim cs r t :=
  RunningSeed.enterFrom program built ir addresses image initial budget.entry budget.linked budget.body

namespace LiveScope
open Verify
variable {x y : Ctx} {ps : ValPorts}

theorem rebase (h : LiveScope x ft live) (eq : ∀ i, y.val i = x.val i) :
    LiveScope y ft live :=
  ⟨fun i => by rw [eq,h.names],fun i v get => h.agrees i v ((eq i).symm.trans get)⟩

theorem capFold {caps : CapPorts}
    (run : caps.foldlM (fun u (i,c) => u.bindC i c) x = some y) :
    y.vs = x.vs := by
  induction caps generalizing x with
  | nil => cases run; rfl
  | cons p _ ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,bind,tail⟩ := option_bind_some run
    exact (ih tail).trans (Ctx.bindC_inv bind).2.2.1

theorem valFold (h : LiveScope x ft live)
    (run : ps.foldlM (fun u (i,v) => u.bindV i v) x = some y)
    (agrees : ∀ j v, y.val j = some v → ft.valTy j = some v) :
    LiveScope y ft ((ps.map Prod.fst).reverse ++ live) ∧
    (ps.map Prod.fst).Nodup ∧ (∀ j ∈ ps.map Prod.fst, x.vs.size ≤ j) ∧
    (∀ p ∈ ps, ft.valTy p.1 = some p.2) ∧
    (∀ i v, x.val i = some v → y.val i = some v) := by
  have preserve {a b : Ctx} {ds : ValPorts}
      (go : ds.foldlM (fun u (i,v) => u.bindV i v) a = some b)
      (j v) (hit : a.val j = some v) : b.val j = some v := by
    induction ds generalizing a with
    | nil => cases go; exact hit
    | cons p ds ih =>
      rw [List.foldlM_cons] at go
      obtain ⟨_,step,rest⟩ := option_bind_some go
      apply ih rest
      rw [Ctx.bindV_val_ne step]
      · exact hit
      · rw [(Ctx.bindV_inv step).1]
        unfold Ctx.val Array.getD at hit
        split at hit
        · exact Nat.ne_of_lt (by assumption)
        · cases hit
  induction ps generalizing x live with
  | nil =>
    cases run
    exact ⟨h,.nil,(fun _ m => nomatch m),(fun _ m => nomatch m),fun _ _ g => g⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,bind,tail⟩ := option_bind_some run
    have typed := agrees _ _ (preserve tail _ _ (Ctx.bindV_val_same bind))
    obtain ⟨scope,nd,low,tys,_⟩ := ih (h.bind bind typed) tail
    have key := (Ctx.bindV_inv bind).1
    rw [Ctx.bindV_size bind] at low
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.nodup_cons]
    refine ⟨scope,⟨?_,nd⟩,?_,?_,preserve (ds := p :: ps) run⟩
    · intro m
      have lt := low _ m
      rw [key] at lt
      exact Nat.lt_irrefl _ lt
    · intro j hit
      rcases List.mem_cons.mp hit with rfl | m
      · exact Nat.le_of_eq key.symm
      · exact Nat.le_of_lt (low j m)
    · intro pair hit
      rcases List.mem_cons.mp hit with rfl | m
      · exact typed
      · exact tys _ m

theorem ports {env : Env} {caps q tc tp} (h : LiveScope x ft live)
    (run : bindPorts env x ps caps q tc tp = some y)
    (agrees : ∀ j v, y.val j = some v → ft.valTy j = some v) :
    LiveScope y ft ((ps.map Prod.fst).reverse ++ live) ∧
    (ps.map Prod.fst).Nodup ∧ (∀ j ∈ ps.map Prod.fst, x.vs.size ≤ j) ∧
    (∀ p ∈ ps, ft.valTy p.1 = some p.2) := by
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨v,hv,hc⟩ := option_bind_some run
  let z := {u with names := {u.names with stackCells := tc ++ u.names.stackCells},
                   stackPos := tp ++ u.stackPos}
  have eq : z.vs = x.vs := by
    obtain ⟨_,_,fr⟩ := option_bind_some fr
    obtain ⟨_,_,fr⟩ := option_bind_some fr
    cases fr
    rfl
  have before : LiveScope z ft live := h.rebase (by intro j; rw [Ctx.val,eq]; rfl)
  have after (j) : y.val j = v.val j := by rw [Ctx.val,capFold hc]; rfl
  obtain ⟨scope,nd,lo,ty,_⟩ := before.valFold hv (fun j t e => agrees j t ((after j).trans e))
  rw [eq] at lo
  exact ⟨scope.rebase after,nd,lo,ty⟩

end LiveScope

/-- A boundary remembers the two states whose register files differ. -/
def SeedRunning (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (ct : ProgTypes) (z : StackRegion) (sc : ConcState) (r : RawState) (s : PhysState) :=
  ConcStateWf prog ct sc ∧ SoloSim prog sc r ∧
  ∃ clean a ft live ssa saved, RunningSeed z prog q types r clean s a ft live ssa saved ∧
    Separate a.cursor

theorem SeedRunning.status {z} (h : SeedRunning prog q types ct z sc r s) : r.status = .running := by
  obtain ⟨_,_,_,_,_,_,_,_,sim,_⟩ := h
  exact sim.running

theorem SeedRunning.advance
    (h : SeedRunning prog q types ct rt.zone sc r s) (closed : prog.externs = [])
    (budget : BodyBudget prog q types mm rt lim (choice :: cs) r s) :
    ∃ sc' ev y, stepConc prog ct mm noExtern lim sc choice.toSolo = .ok sc' ev ∧
      stepRaw prog types mm noRawExtern lim choice r = .ok y ∧
      ConcStateWf prog ct sc' ∧ SoloSim prog sc' y := by
  obtain ⟨wf,solo,_,_,_,_,_,_,sim,_⟩ := h
  exact solo.advance sim.running sim.sim.control.sim.program.width wf closed sim.sim.built (budget.now sim.bisim sim.sim) mm

theorem SeedRunning.init {f : Func}
    (program : SeedProgram prog q) (collect : collectProgTypes prog = some ct)
    (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some sc) (ir : initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : PhysRunBudget prog q types mm rt lim cs r (seedStart r m rsp)) :
    ∃ t, PhysExec q mm rt (seedStart r m rsp) (.running t) ∧
      SeedRunning prog q types ct rt.zone sc r t ∧ BodyBudget prog q types mm rt lim cs r t := by
  obtain ⟨wf,sim⟩ := SoloSim.initWf program.verified program.solo collect ic ir addresses main
    quant values caps
  obtain ⟨_,_,_,ex,rel,sep,_,body⟩ := RunningSeed.enter program built ir addresses image initial budget
  exact ⟨_,ex,⟨wf,sim,_,_,_,_,_,_,rel,sep⟩,body⟩

/-- Induction on the choices only consumes budgets at running states.
The auxiliary invariant can retain lexical labels and frame geometry. -/
theorem run_of_preservation {I : ConcState → RawState → PhysState → Prop}
    (closed : prog.externs = [])
    (preserve : ∀ {sc r s}, I sc r s → SeedRunning prog q types ct rt.zone sc r s →
      ∀ {choice sc' ev y}, stepConc prog ct mm noExtern lim sc choice.toSolo = .ok sc' ev →
      stepRaw prog types mm noRawExtern lim choice r = .ok y →
      ConcStateWf prog ct sc' → SoloSim prog sc' y →
      (∀ clean a ft live ssa saved,
        RunningSeed rt.zone prog q types r clean s a ft live ssa saved →
        PhysStepBudget prog q lim choice r s a rt.zone) →
      Finishes prog q types mm rt lim choice r s ∨
        ∃ t, PhysExec q mm rt s (.running t) ∧
          SeedRunning prog q types ct rt.zone sc' y t ∧ I sc' y t)
    (inv : I sc r s) (sim : SeedRunning prog q types ct rt.zone sc r s)
    (budget : BodyBudget prog q types mm rt lim cs r s)
    (done : (runRaw prog types mm noRawExtern lim cs r).outcome? = some o) :
    ∃ out, PhysExec q mm rt s out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  induction cs generalizing sc r s with
  | nil =>
    rw [runRaw,RawState.outcome?,sim.status] at done
    cases done
  | cons c cs ih =>
    obtain ⟨sc',ev,y,step,raw,wf,proj⟩ := sim.advance closed budget
    have eq : runRaw prog types mm noRawExtern lim (c::cs) r =
        runRaw prog types mm noRawExtern lim cs y := by
      rw [runRaw,sim.status,raw]
    rw [eq] at done ⊢
    rcases preserve inv sim step raw wf proj
        (fun _ _ _ _ _ _ state => budget.now state.bisim state.sim) with
      ⟨_,_,_,ty,ex,status,out⟩ | ⟨t,ex,next,inv'⟩
    · rw [raw] at ty
      cases ty
      rw [terminal_run status] at done ⊢
      rw [status] at done
      cases done
      exact ⟨_,ex,out⟩
    · obtain ⟨_,rest,res⟩ := ih inv' next (budget.next sim.status raw ex) done
      exact ⟨_,ex.trans rest,res⟩

namespace RunningSeed
variable {z : StackRegion}
  (h : RunningSeed z prog q types r clean s a ft live ssa saved)
include h

theorem stackFloor {l b} (get : clean.heap.getBlock l = some b)
    (alive : b.alive = true) (st : b.isStack = true) : s.sp ≤ b.baseAddr := by
  obtain ⟨n,here | there⟩ := h.covered l b get alive st
  · obtain ⟨_,eq,_,lo,_⟩ := h.sim.control.cells l n here
    rw [get] at eq
    cases eq
    exact lo
  · obtain ⟨_,geom,rest⟩ := h.frames
    refine Nat.le_trans (Nat.le_add_right _ 8) (rest.cellsAbove ?_ get there)
    intro c cs eq
    rw [← geom.link _ _ eq]
    exact Nat.le_trans (Nat.le_add_right _ _) geom.extent

theorem callPush {target args caps ds outs sub fresh next}
    (budget : PhysStepBudget prog q lim choice r s a z)
    (eq : r.expr = .call target args caps ds outs sub fresh next) :
    PushRoom clean.heap s := by
  obtain ⟨lo,inside,wr,_⟩ := budget.call _ _ _ _ _ _ _ _ eq
  have stop := Nat.sub_add_cancel lo
  have top := Nat.le_trans (Nat.le_add_right _ _) budget.frame.2
  refine ⟨lo,wr,h.sim.control.sim.heap.vacant ⟨inside,by rw [stop]; exact top⟩ ?_,?_⟩
  · intro l b get alive st
    exact .inr (by rw [stop]; exact h.stackFloor get alive st)
  · intro c mem
    obtain ⟨_,geom,rest⟩ := h.frames
    refine .inr (rest.lowerBound ?_ c mem)
    intro k ks eq
    rw [stop,← geom.link _ _ eq]
    exact Nat.le_trans (Nat.le_add_right _ _) geom.extent

theorem scratch {n} (budget : PhysStepBudget prog q lim choice r s a z)
    (fit : n ≤ a.layout.work) : Scratch clean.heap s n := by
  have img := h.sim.control.sim.heap
  rw [← h.bisim.heap] at img ⊢
  exact budget.toSufficientBudget.scratchSpace img fit
    (h.frames.clear (Nat.le_trans fit budget.work))

theorem incomingBound {c rest} (stack : s.callers = c :: rest) :
    stackBase s a.fn.frameBytes a.fn.maxAlign = c.sp + 8 ∧
    ∃ frame : PhysFunc, c.sp + 8 + incomingSize a.src ≤ c.sp + 8 + frame.frameBytes ∧
      c.sp + 8 + frame.frameBytes < UInt64.size ∧
      (∀ k ∈ rest, c.sp + 8 + frame.frameBytes ≤ k.sp) := by
  obtain ⟨_,geom,frames⟩ := h.frames
  have base := geom.link _ _ stack
  constructor
  · rw [← base,stackBase,entrySP]
    split <;> rfl
  · rw [stack] at frames
    generalize clean.callStack = fs at frames
    generalize incomingSize a.src = cap at frames ⊢
    generalize returnABI a.src = result at frames
    cases frames with
    | cons frame fit more =>
      refine ⟨_,Nat.add_le_add_left (Nat.le_trans fit frame.work) _,
        Nat.lt_of_le_of_lt frame.geom.extent frame.geom.bound,more.lowerBound ?_⟩
      intro k ks eq
      rw [← frame.geom.link k ks eq]
      exact frame.geom.extent

end RunningSeed

theorem push_preserves_above {h} (room : PushRoom h s) (w : UInt64)
    (addr : Nat) (lo : s.sp ≤ addr) :
    (pushed s w).mem.read addr .u64 = s.mem.read addr .u64 := by
  let c : PhysCaller := ⟨s.pc,addr,[]⟩
  have clear : ClearOf [c] (s.sp-8) (encodeLE .u64 w).length := by
    intro k mem
    rw [List.mem_singleton.mp mem,encodeLE_length]
    exact .inr (Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel room.low)) lo)
  exact clear.saved s.mem c (.head _)

/-- Subtract padding before testing for writable backing. The push uses
the highest eight bytes of that backing. -/
theorem FrameRoom.enter {z h fn} (room : FrameRoom z s.mem s.sp fn)
    (img : SeedHeap h s.mem z)
    (floor : ∀ l b, h.getBlock l = some b → b.alive = true → b.isStack = true →
      s.sp ≤ b.baseAddr)
    (order : ∀ c ∈ s.callers, s.sp ≤ c.sp)
    (link : ∀ c rest, s.callers = c :: rest → s.sp = c.sp)
    (valid : 16 < fn.maxAlign →
      (fn.maxAlign < 2^64 && (fn.maxAlign &&& (fn.maxAlign - 1)) == 0) = true) :
    (16 < fn.maxAlign → PushRoom h s) ∧ ∃ t,
      s.advance.enterFrame fn.frameBytes fn.maxAlign = some t ∧
      FrameGeom z fn t.mem t.sp (t.gprs.get .rbp) (s.gprs.get .rbp) t.callers ∧
      t.callers = s.callers ∧ t.mem.code = s.mem.code ∧
      (∀ addr, s.sp ≤ addr → t.mem.read addr .u64 = s.mem.read addr .u64) ∧
      Scratch h t fn.frameBytes := by
  have scratch {t : PhysState} (wr : t.mem.writable t.sp fn.frameBytes = true)
      (cs : t.callers = s.callers) (inside : z.contains t.sp (s.sp - t.sp))
      (bound : t.sp + fn.frameBytes ≤ s.sp) : Scratch h t fn.frameBytes := by
    have le := Nat.le_trans (Nat.le_add_right _ _) bound
    have placed : z.contains t.sp fn.frameBytes := ⟨inside.1,Nat.le_trans bound
      (by have upper := inside.2; rw [Nat.add_sub_of_le le] at upper; exact upper)⟩
    refine ⟨wr,img.vacant placed (fun l b get live st =>
      .inr (Nat.le_trans bound (floor l b get live st))),?_⟩
    rw [cs]; exact fun c hit => .inr (Nat.le_trans bound (order c hit))
  obtain ⟨fit,inside,write⟩ := room
  have small : s.sp < UInt64.size := (s.gprs.get .rsp).toBitVec.isLt
  cases Nat.decLt 16 fn.maxAlign with
  | isFalse low =>
    rw [ite_eq_right low,Nat.zero_add] at fit
    rw [ite_eq_right low,Nat.sub_zero,PhysState.frameSP,ite_eq_right low] at write
    have le := Nat.le_of_not_lt low
    let t := {s.advance.setGpr .rsp (UInt64.ofNat (s.sp - fn.frameBytes)) with flagsValid := false}
    refine ⟨fun p => False.elim (low p),t,?_,(FrameGeom.enterShort le fit).mpr link,
      rfl,rfl,fun _ _ => rfl,?_⟩
    · unfold PhysState.enterFrame
      rw [ite_eq_right low]
      dsimp only [guard]
      rw [ite_eq_left (show fn.frameBytes ≤ s.advance.sp from fit)]
      change some (reserve s.advance fn.frameBytes fn.maxAlign) = _
      unfold reserve PhysState.frameSP
      rw [ite_eq_right low]
      rfl
    · have eq : t.sp = s.sp - fn.frameBytes :=
        uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)
      refine scratch ?_ rfl ?_ ?_ <;> rw [eq]
      · rw [Nat.sub_sub_self fit] at write; exact write
      · rw [ite_eq_right low,Nat.sub_zero,PhysState.frameSP,ite_eq_right low] at inside
        exact inside
      · exact Nat.le_of_eq (Nat.sub_add_cancel fit)
  | isTrue high =>
    rw [ite_eq_left high] at fit inside write
    have lo := Nat.le_trans (Nat.le_add_right _ _) fit
    have space : fn.frameBytes ≤ s.sp - 8 := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact fit)
    let base := PhysState.frameSP (s.sp-8) fn.frameBytes fn.maxAlign
    have before : base + fn.frameBytes ≤ s.sp - 8 :=
      Nat.le_trans (Nat.add_le_add_right (PhysState.frameSP_le _ _ _) _)
        (Nat.le_of_eq (Nat.sub_add_cancel space))
    have part : base ≤ s.sp - 8 := Nat.le_trans (Nat.le_add_right _ _) before
    have le := Nat.le_trans part (Nat.sub_le s.sp 8)
    have fitPush : s.sp - 8 - base + 8 ≤ s.sp - base := by
      apply Nat.le_of_add_le_add_left (a := base)
      rw [← Nat.add_assoc,Nat.add_sub_of_le part,Nat.sub_add_cancel lo,Nat.add_sub_of_le le]
      exact Nat.le_refl _
    have wr := PhysMem.subrange write fitPush
    rw [Nat.add_sub_of_le part] at wr
    have within : z.contains (s.sp - 8) 8 := by
      refine ⟨Nat.le_trans inside.1 part,?_⟩
      rw [Nat.sub_add_cancel lo,← Nat.add_sub_of_le le]
      exact inside.2
    have push : PushRoom h s :=
      ⟨lo,wr,img.vacant within (fun l b get live st =>
        .inr (by rw [Nat.sub_add_cancel lo]; exact floor l b get live st)),
       fun c hit => .inr (by rw [Nat.sub_add_cancel lo]; exact order c hit)⟩
    let u := pushed s (s.gprs.get .rbp)
    have enough : fn.frameBytes ≤ u.sp := by rw [pushed_sp]; exact space
    refine ⟨fun _ => push,_,?_,FrameGeom.enterTall high lo within link enough,
      rfl,rfl,push_preserves_above push _,?_⟩
    · unfold PhysState.enterFrame
      rw [ite_eq_left high]
      dsimp only [guard]
      rw [ite_eq_left (valid high)]
      dsimp only [Bind.bind,Option.bind]
      rw [push.push (s.advance.gprs.get .rbp)]
      dsimp only [Option.bind]
      rw [ite_eq_left (show fn.frameBytes ≤ (pushed s (s.advance.gprs.get .rbp)).sp from enough)]
      rfl
    · have sub : 0 + fn.frameBytes ≤ s.sp - base := by
        rw [Nat.zero_add]
        exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans before (Nat.sub_le _ _))
      have wr := PhysMem.subrange write sub
      have eq : (UInt64.ofNat (PhysState.frameSP u.sp fn.frameBytes fn.maxAlign)).toNat = base := by
        rw [pushed_sp]; exact uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt le small)
      refine scratch ?_ rfl ?_ ?_
      · change s.mem.writable (UInt64.ofNat (PhysState.frameSP u.sp fn.frameBytes fn.maxAlign)).toNat _ = _
        rw [eq]; exact wr
      · exact Eq.mpr (congrArg (fun x => z.contains x (s.sp-x)) eq) inside
      · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq eq) _)
          (Nat.le_trans before (Nat.sub_le _ _))

namespace SeedX86
variable {src dst : Out} {ctx : Scope} {e : Expr}

private def ArmsNonempty (prog : Prog) (es : List Expr) :=
  ∀ {ctx src dst c l k}, lowerArms prog ctx src c l k es = .ok dst →
    es.length ≠ 0 → src.code.size < dst.code.size

/-- Even a sequence of erased instructions ends at a real instruction.
In particular a call's return PC is in the image when receive is empty. -/
theorem lower_nonempty (ok : lower prog ctx src e = .ok dst) :
    src.code.size < dst.code.size := by
  induction e using Expr.rec (motive_2 := ArmsNonempty prog) generalizing src dst ctx with
  | step _ _ ih | call _ _ _ _ _ _ _ _ ih =>
    rw [lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      first
        | exact Nat.lt_of_le_of_lt (Grows.step h).codePrefix.size (ih ok)
        | exact Nat.lt_of_le_of_lt (Grows.invoke h).codePrefix.size (ih ok)
  | threadJoin | exit =>
    rw [lower] at ok; cases ok
    simp only [Out.add,List.foldl_cons,List.foldl_nil,Out.emit,Array.size_push]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  | trap => rw [lower] at ok; cases ok; rw [Out.emit,Array.size_push]; exact Nat.lt_succ_self _
  | jp _ ps _ _ _ _ ih _ | loop _ _ _ ps _ _ _ ih =>
    rw [lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      have g := (Grows.reserve src 1).trans (Grows.ports _ ps)
      have body := ih ok
      first
        | exact Nat.lt_of_le_of_lt ((g.trans (Grows.lower h)).mark (Nat.le_refl _)).codePrefix.size body
        | exact Nat.lt_of_le_of_lt ((g.trans (Grows.parallel h)).mark (Nat.le_refl _)).codePrefix.size body
  | branch c es ih =>
    rw [lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i nz
      split at ok
      · cases ok
      · rename_i h
        exact Nat.lt_of_le_of_lt (Grows.test h).codePrefix.size
          (ih ok (fun e => nz (e ▸ nat_beq_self 0)))
  | jmp | contLoop =>
    rw [lower] at ok
    split at ok
    · dsimp only [Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      · rename_i h; cases ok
        rw [Out.patch,Array.size_push]
        exact Nat.lt_succ_of_le (Grows.parallel h).codePrefix.size
    · cases ok
  | tailCall =>
    rw [lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i h
        cases ok
        rw [Out.emit,Array.size_push,Out.patch,Array.size_push]
        apply Nat.lt_succ_of_lt
        apply Nat.lt_succ_of_le
        exact ((Grows.marshal h).trans (Grows.add _ _)).codePrefix.size
  | ret =>
    rw [lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; cases ok
      rw [Out.emit,Array.size_push,Out.patch,Array.size_push]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_le (Grows.marshal h).codePrefix.size)
  | nil => intro _ _ _ _ _ _ _ bad; exact False.elim (bad rfl)
  | cons a rest ih ir =>
    intro ctx src dst c l k run _
    rw [lowerArms] at run
    dsimp only [Bind.bind,Except.bind] at run
    split at run
    · cases run
    · rename_i entry
      split at run
      · cases run
      · rename_i body
        have tail {b u : Out} {i} (ok : lowerArms prog ctx b c l i rest = .ok u) :
            b.code.size ≤ u.code.size := by
          cases rest with
          | nil => rw [lowerArms] at ok; cases ok; exact Nat.le_refl _
          | cons => exact Nat.le_of_lt (ir ok (by intro eq; cases eq))
        exact Nat.lt_of_le_of_lt (Grows.armEntry entry).codePrefix.size
          (Nat.lt_of_lt_of_le (ih body) (tail run))

end SeedX86

theorem VerifiedSite.fetchable {e fid}
    (site : VerifiedSite prog a e) (link : a.linked prog q fid)
    {pc : PC} (pos : pc.1 = fid) (le : pc.2 ≤ a.cursor.code.size) :
    ∃ i, q.fetch pc = some i := by
  obtain ⟨_,lo,pfx,_⟩ := site.region
  have bound : pc.2 < a.fn.instrs.length := by
    rw [(finish_info link.2.2.2.2.1).2]
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le (lower_nonempty lo) pfx.size)
  refine ⟨a.fn.instrs[pc.2],?_⟩
  have code : AtCode q {pc} [a.fn.instrs[pc.2]] := by
    refine ⟨a.fn,?_,?_⟩
    · change (q.funcs.find? fun fn => fn.id == pc.1) = _
      rw [pos]; exact link.2.2.1
    · intro i op hit
      cases i with
      | zero => cases hit; exact List.getElem?_eq_getElem bound
      | succ => cases hit
  exact code.head

theorem CallerAt.returnAddress {bp parent older f c site target params callee pre post h m}
    (frame : CallerAt zone prog q types h m f c live ssa site ft target params callee pre post bp parent older)
    (link : LinkedCodeImage q m.code) :
    ∃ rip, (m.code.find? fun x => x.1 == c.pc).map Prod.snd = some rip ∧ rip < UInt64.size := by
  obtain ⟨_,_,_,size⟩ := frame.receiveCode
  have bound : c.pc.2 ≤ post.code.size := by rw [size]; exact Nat.le_add_right _ _
  obtain ⟨i,get⟩ := frame.next.fetchable frame.link frame.fid bound
  obtain ⟨rip,addr,_,lim⟩ := link.address _ i get
  exact ⟨rip,addr,lim⟩

namespace CallerFrames

/-- Incoming arguments occupy the bottom of the suspended caller's
scratch area. There is no incoming area at a nullary root. -/
theorem incoming {result h m fs cs bp capacity c}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs (c :: cs)) :
    (∀ l b n, h.getBlock l = some b →
      (∃ f ∈ fs, (l,n) ∈ f.hwStack) → c.sp + 8 + capacity ≤ b.baseAddr) ∧
    ClearOf (c :: cs) (c.sp + 8) capacity := by
  cases frames with
  | cons frame fit more =>
    have stop := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans fit frame.work) _)
      frame.geom.extent
    have order := more.lowerBound (fun k rest eq =>
      Nat.le_trans stop (Nat.le_of_eq (frame.geom.link k rest eq)))
    constructor
    · intro l b n get hit
      obtain ⟨f,mem,here⟩ := hit
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_trans (Nat.add_le_add_left fit _) (frame.occupied _ _ here _ get)
      · exact Nat.le_trans (Nat.le_add_right _ 8) (more.cellsAbove
          (fun k rest eq => order k (by rw [eq]; exact .head _)) get ⟨f,tail,here⟩)
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact .inl (Nat.le_refl _)
      · exact .inr (order k old)

theorem tailStore {result h m m' fs cs bp capacity smaller base}
    (frames : CallerFrames zone prog q types h m bp capacity result saved fs cs)
    (link : ∀ c rest, cs = c :: rest → base = c.sp)
    (fit : smaller ≤ capacity)
    (keep : ∀ addr, base + 8 + capacity ≤ addr → m'.read addr .u64 = m.read addr .u64) :
    CallerFrames zone prog q types h m' bp smaller result saved fs cs := by
  cases frames with
  | nil => rw [Nat.eq_zero_of_le_zero fit]; exact .nil
  | cons frame room more =>
    rw [link _ _ rfl] at keep
    rename_i c _ _ _
    have bound := Nat.add_le_add_left (Nat.le_trans room frame.work) (c.sp + 8)
    refine .cons { frame with
      regs := (StableBlocks.refl _).regs frame.regs rfl
      geom := frame.geom.transport fun a le => keep a (Nat.le_trans bound le) }
      (Nat.le_trans fit room) (more.transport (.refl _) ?_)
    intro k hit addr le
    have order := more.lowerBound (fun c rest eq =>
      Nat.le_trans frame.geom.extent (Nat.le_of_eq (frame.geom.link c rest eq))) k hit
    exact keep addr (Nat.le_trans bound (Nat.le_trans order
      (Nat.le_trans (Nat.le_add_right _ _) le)))

theorem prologue {h fs z}
    (frames : CallerFrames z prog q types h s.mem (s.gprs.get .rbp) (incomingSize a.src) (returnABI a.src)
      saved fs s.callers)
    (covered : StackCovered h [] fs)
    (link : ∀ c rest, s.callers = c :: rest → s.sp = c.sp)
    (image : SeedHeap h s.mem z) (room : FrameRoom z s.mem s.sp a.fn)
    (valid : 16 < a.fn.maxAlign →
      (a.fn.maxAlign < 2^64 && (a.fn.maxAlign &&& (a.fn.maxAlign - 1)) == 0) = true) :
    (16 < a.fn.maxAlign → PushRoom h s) ∧ ∃ t,
      s.advance.enterFrame a.fn.frameBytes a.fn.maxAlign = some t ∧
      ActiveFrames z prog q types a h t saved fs ∧ t.mem.code = s.mem.code ∧
      Scratch h t a.fn.frameBytes := by
  have top := fun c rest eq => Nat.le_of_eq (link c rest eq)
  have order := frames.lowerBound top
  have floor (l b) (get : h.getBlock l = some b) (alive : b.alive = true)
      (st : b.isStack = true) : s.sp ≤ b.baseAddr := by
    obtain ⟨n,here | there⟩ := covered l b get alive st
    · cases here
    · exact Nat.le_trans (Nat.le_add_right _ _) (frames.cellsAbove top get there)
  obtain ⟨push,t,entered,geom,cs,code,keep,wr⟩ := room.enter image floor order link valid
  refine ⟨push,t,entered,⟨_,geom,?_⟩,code,wr⟩
  rw [cs]
  exact frames.transport (.refl _) (fun c hit addr le =>
    keep addr (Nat.le_trans (order c hit) (Nat.le_trans (Nat.le_add_right _ _) le)))

end CallerFrames

theorem RunningSeed.tailFrame {z capacity fid}
    (h : RunningSeed z prog q types r clean s a ft live ssa saved)
    (fit : capacity ≤ incomingSize a.src)
    (keep : Frame clean.heap s u) (sp : u.sp = s.sp)
    (bpEq : u.gprs.get .rbp = s.gprs.get .rbp)
    (writes : ∀ addr, s.sp + a.fn.frameBytes ≤ addr →
      (addr + 8 ≤ entrySP a.fn s.sp (s.gprs.get .rbp) ∨
       entrySP a.fn s.sp (s.gprs.get .rbp) + 8 + incomingSize a.src ≤ addr) →
      u.mem.read addr .u64 = s.mem.read addr .u64) :
    ∃ left, u.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some left ∧
      left.sp = entrySP a.fn s.sp (s.gprs.get .rbp) ∧
      (∀ c rest, left.callers = c :: rest → left.sp = c.sp) ∧
      CallerFrames z prog q types clean.heap (jumped left.advance fid).mem (left.gprs.get .rbp)
        capacity (returnABI a.src) saved clean.callStack left.callers := by
  obtain ⟨parent,geom,rest⟩ := h.frames
  have g : FrameGeom z a.fn u.mem u.sp (u.gprs.get .rbp) parent u.callers := by
    rw [sp,bpEq,keep.callers]
    refine ⟨geom.bound,geom.link,geom.ceiling,geom.short,?_⟩
    intro high
    obtain ⟨le,eq,read⟩ := geom.tall high
    refine ⟨le,eq,(writes _ ?_ (.inl ?_)).trans read⟩
    · rw [eq]
      exact Nat.le_trans (Nat.add_le_add_right (PhysState.frameSP_le _ _ _) _)
        (Nat.le_of_eq (Nat.sub_add_cancel le))
    · rw [entrySP,ite_eq_left high]; exact Nat.le_refl _
  obtain ⟨left,step,height,bp,mem,callers⟩ := g.leave
  rw [sp,bpEq] at height
  refine ⟨left,step,height,?_,?_⟩
  · rw [height,callers,keep.callers]
    exact geom.link
  · rw [bp,callers,keep.callers]
    refine rest.tailStore geom.link fit ?_
    intro addr bound
    change left.mem.read addr .u64 = _
    rw [mem]
    exact writes addr (Nat.le_trans geom.extent
      (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_right _ _) bound))) (.inr bound)

/-- The selected thread and its current verifier derivation. The raw type
table is the erasure of this thread's collected function table. -/
theorem RunningSeed.select {z}
    (h : RunningSeed z prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a z) :
    ∃ t env ghost act tab,
      SoundnessControl.Active prog ct sc choice.toSolo t env ghost act tab ∧
      r = Solo.project sc t t.expr ∧ ft = tab.toRaw ∧ a.src = act.func ∧ Solo.Safe r.expr := by
  obtain ⟨t,get,_,safe⟩ := solo.1.thread
  have eq := solo.2
  unfold RawEquiv projectRawState at eq
  rw [get] at eq
  cases eq
  obtain ⟨env,g,act,tab,current⟩ :=
    SoundnessControl.select wf (solo.admissible h.running h.sim.control.sim.program.width budget) get
  have tabEq := collectRawProgTypes_agree wf.collected h.sim.built t.funcId
  have fid : t.funcId = clean.funcId := h.bisim.func
  rw [current.ty,fid,h.sim.get] at tabEq
  have src := current.act.func
  rw [fid,h.sim.control.linked.1] at src
  exact ⟨t,env,g,act,tab,current,rfl,Option.some.inj tabEq,Option.some.inj src,safe⟩

theorem RunningSeed.noJoin {z x c ds cs qn next}
    (h : RunningSeed z prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (expr : r.expr = .threadJoin x c ds cs qn next) : False := by
  rw [stepRaw,h.running,RawMachine.transition,h.bisim.func,h.sim.get,expr] at raw
  cases raw

namespace LiveScope
variable {x : Verify.Ctx}

theorem args {args : List VReg} {ts : List (ValTy PoolRef)} (scope : LiveScope x ft live)
    (ok : x.args args ts = true) : ∀ i ∈ args, i ∈ live := by
  induction args generalizing ts with
  | nil => intro _ hit; cases hit
  | cons i args ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : x.val i = some t := of_decide_eq_true all.1
      intro j hit
      rcases List.mem_cons.mp hit with rfl | m
      · exact scope.mem head
      · exact ih (ts := ts) (Bool.and_eq_true_iff.mpr
          ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩) _ m

theorem transfer {args caps w dest dst}
    (scope : LiveScope x ft live)
    (ok : Verify.transfer x dest args caps w = some dst) :
    ∀ i ∈ args, i ∈ live := by
  obtain ⟨_,gd,_⟩ := option_bind_some ok
  unfold guard at gd
  split at gd
  · rename_i pass
    exact scope.args (Bool.and_eq_true_iff.mp pass).2
  · cases gd

theorem sat {j ty} {t : ThreadState} {env ghost act tab}
    (current : SoundnessControl.Active prog ct sc choice.toSolo t env ghost act tab)
    (proj : r = Solo.project sc t t.expr)
    (inv : RegBisim live ssa saved r clean)
    (scope : LiveScope x ft live) (typed : x.val j = some ty)
    (active : act.ctx.val j = some ty) :
    ∃ val, clean.regs.find? j = some val ∧
      ConcValSat prog clean.heap ghost.pools ghost.log act.inst ty val := by
  obtain ⟨val,get,ok,_⟩ := current.act.regsSat _ _ active
  rw [inv.regs.agree _ (scope.mem typed),← inv.heap,proj]
  exact ⟨val,get,ok⟩

end LiveScope

namespace RegBisim
variable (inv : RegBisim live ssa saved r clean)
include inv

theorem addrNat {x} (hx : x ∈ live) :
    RawMachine.addrNat clean x = RawMachine.addrNat r x := by
  rw [RawMachine.addrNat,RawMachine.addrNat,inv.ptr hx,inv.heap]

theorem address {x} (hx : x ∈ live) :
    RawMachine.addr clean x = RawMachine.addr r x := by
  rw [RawMachine.addr,RawMachine.addr,inv.addrNat hx]

theorem evalPure {op args} (scope : ∀ j ∈ args, j ∈ live) :
    RawMachine.evalPure .w64 ft clean op args = RawMachine.evalPure .w64 ft r op args := by
  cases op with
  | simd =>
    rw [RawMachine.evalPure,RawMachine.evalPure]
    rw [RawMachine.values,RawMachine.values,inv.regs.reads scope]
  | const => cases args <;> rfl
  | select =>
    match args with
    | [c,x,y] =>
      rw [RawMachine.evalPure,RawMachine.evalPure,inv.word (scope _ (.head _)),
        inv.word (scope _ (.tail _ (.head _))),inv.word (scope _ (.tail _ (.tail _ (.head _))))]
    | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | toWord | ptrAddr | unop =>
    cases args with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | cons => rfl
      | nil =>
        rw [RawMachine.evalPure,RawMachine.evalPure]
        first | rw [inv.word (scope _ (.head _))] | rw [inv.address (scope _ (.head _))]
  | alu | ptrEq | divNz =>
    cases args with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases ys with
        | cons => rfl
        | nil =>
          rw [RawMachine.evalPure,RawMachine.evalPure]
          first
            | rw [inv.word (scope x (.head _)),inv.word (scope y (.tail _ (.head _)))]
            | rw [inv.address (scope x (.head _)),inv.address (scope y (.tail _ (.head _)))]

theorem pureStep {op args d next}
    (sim : VerifiedSeedSim rt.zone prog q types clean s a ft)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (expr : r.expr = .step (.pure op args d) next)
    (scope : ∀ j ∈ args, j ∈ live) :
    ∃ v, RawMachine.evalPure .w64 ft clean op args = some v ∧
      RegBisim (d :: live) (d :: ssa) saved y
        {RawMachine.put clean d v with expr := next} := by
  rw [stepRaw,inv.status,sim.control.sim.running,RawMachine.transition,inv.func,sim.get,expr,sim.control.sim.program.width] at raw
  dsimp only [Bind.bind,Option.bind] at raw
  cases ev : RawMachine.evalPure .w64 ft r op args <;> rw [ev] at raw <;> cases raw
  exact ⟨_,(inv.evalPure scope).trans ev,(inv.put d _).atExpr next⟩
end RegBisim

namespace RunningSeed

theorem workNext {i next out}
    (h : RunningSeed zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step i next) (ok : SeedX86.step prog a.cursor i = .ok out) :
    WorkBound prog (a.withScope a.ctx out) next := by
  have work := h.work
  rw [← h.bisim.expr,eq] at work
  exact (work.step h.sim.control.sim.program.closed ok).2

theorem tracedStep {i next out xs env actual bound names ps io events} {log : List PhysEvent}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (link : StepLink prog q s a i out xs) (eq : r.expr = .step i next)
    (bis : RegBisim bound names saved actual {clean with regs := env,expr := next,ioLog := io,mmioLog := events})
    (ssaOut : SSA ft out names)
    (outIO : clean.ioLog ++ log.reverse.filterMap PhysEvent.io? = io)
    (outMM : clean.mmioLog ++ log.reverse.filterMap PhysEvent.mmio? = events)
    (exec : Executes mm rt q s xs {s.mem with privateSpills := ps} log)
    (regs : SeedRegs clean.heap env {s.mem with privateSpills := ps} out) :
    ∃ t, PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types actual {clean with regs := env,expr := next,ioLog := io,mmioLog := events}
        t (a.withScope a.ctx out) ft bound names saved := by
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,emit,cont,_⟩ := site.splitStep
  rw [link.emit] at emit
  cases emit
  obtain ⟨t,run⟩ := exec link.code
  have pos : t.pc = (clean.funcId,out.code.size) := by rw [run.pc,b.pc,link.size]
  have values : SeedRegs clean.heap env t.mem out := by rw [run.mem]; exact regs
  have image := b.sim.heap.spills ps
  have stack := b.sim.stack.spills ps
  have here := cont.here (q := q) (fid := clean.funcId) b.linked
  have cells : SeedCells clean.heap t.sp a.fn.frameBytes clean.hwStack := by rw [run.sp]; exact b.cells
  have keep : ActiveFrames rt.zone prog q types a clean.heap t saved clean.callStack := by
    obtain ⟨_,geom,rest⟩ := h.frames
    unfold ActiveFrames
    rw [run.mem,run.sp,run.bp,run.callers]
    exact ⟨_,geom.transport (fun _ _ => rfl),rest.transport (.refl _) (fun _ _ _ _ => rfl)⟩
  refine ⟨t,run.run,bis,⟨⟨⟨b.sim.program,b.sim.addresses,?_,b.sim.running,
    .body (a.withScope a.ctx out) b.linked pos here b.labels values cells,?_,?_,?_⟩,
    rfl,b.linked,pos,here,b.labels,values,cells⟩,cont,h.sim.built,h.sim.get⟩,
    ssaOut,h.workNext eq link.emit,keep,?_,h.covered,?_⟩
  · rw [run.mem]; exact image
  · rw [run.mem,run.callers]; exact stack
  · rw [run.trace,List.reverse_append,List.filterMap_append,b.sim.io]; exact outIO
  · rw [run.trace,List.reverse_append,List.filterMap_append,b.sim.mmio]; exact outMM
  · rw [run.mem]; exact h.linked
  · rw [run.sp]; exact h.occupied

theorem privateStep {i next out xs env actual bound names ps}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (link : StepLink prog q s a i out xs) (eq : r.expr = .step i next)
    (bis : RegBisim bound names saved actual {clean with regs := env,expr := next})
    (ssaOut : SSA ft out names)
    (exec : Executes mm rt q s xs {s.mem with privateSpills := ps})
    (regs : SeedRegs clean.heap env {s.mem with privateSpills := ps} out) :
    ∃ t, PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types actual {clean with regs := env,expr := next}
        t (a.withScope a.ctx out) ft bound names saved := by
  exact h.tracedStep link eq bis ssaOut (List.append_nil _) (List.append_nil _) exec regs

end RunningSeed

theorem SeedX86.SSA.wordDefault {o : Out} {d : VReg}
    (inv : SSA ft o ssa) (typed : ft.valTy d = some (.bits (.int .u64))) :
    o.rep d = .int .u64 ∧ SSA ft o (d :: ssa) := by
  have rep : o.rep d = .int .u64 := by
    have member (xs : List VReg) : d ∈ xs ∨ d ∉ xs := by
      induction xs with
      | nil => exact .inr List.not_mem_nil
      | cons x xs ih =>
        rw [List.mem_cons]
        cases Nat.decEq d x with
        | isTrue eq => exact .inl (.inl eq)
        | isFalse ne => exact ih.imp Or.inr (fun miss hit => miss (hit.resolve_left ne))
    rcases member ssa with yes | no
    · obtain ⟨_,eq⟩ := inv.rep yes typed
      exact eq
    · exact inv.fresh d no
  refine ⟨rep,inv.ok,inv.size,?_,?_⟩
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact ⟨_,o,typed,rep⟩
    · exact inv.known j old
  · intro j no
    exact inv.fresh _ (fun hit => no (.tail _ hit))

theorem LiveScope.pureArgs {env : Verify.Env} {x op args ty} (scope : LiveScope x ft live)
    (check : Verify.pureType env x op args = some ty) : ∀ i ∈ args, i ∈ live := by
  have mapped {vs} (run : args.mapM x.val = some vs) : ∀ i ∈ args, i ∈ live := by
    intro i mem
    obtain ⟨j,get⟩ := List.getElem?_of_mem mem
    obtain ⟨_,_,val⟩ := (Verify.mapM_inv run).2 j i get
    exact scope.mem val
  cases op with
  | const =>
    cases args with
    | nil => intro _ hit; cases hit
    | cons => cases check
  | simd op feat =>
    rw [Verify.pureType] at check
    obtain ⟨_,_,check⟩ := option_bind_some check
    cases op <;> rw [Verify.simd] at check
    all_goals
      obtain ⟨_,_,check⟩ := option_bind_some check
      obtain ⟨_,gd,_⟩ := option_bind_some check
      unfold guard at gd
      split at gd
      · rename_i ok
        first | exact scope.args ok | exact scope.args (Bool.and_eq_true_iff.mp ok).2
      · cases gd
  | divNz =>
    obtain ⟨_,gd,_⟩ := option_bind_some check
    unfold guard at gd
    split at gd
    · exact scope.args (by assumption : x.args args [env.word,.nz] = true)
    · cases gd
  | _ =>
    unfold Verify.pureType at check
    obtain ⟨_,get,_⟩ := option_bind_some check
    exact mapped get

namespace VerifiedSite

def scalarTy (o : Out) (op : PureOp) (args : List VReg) : Verify.V :=
  match op, args with
  | .const k _, _ | .select k, _ => .bits (.int k)
  | .unop f, _ => .bits (.int (f.resultWidth .w64))
  | .alu _, x :: _ => .bits (.int (o.width x))
  | _, _ => (.bits (.int .u64))

theorem scalarType {env : Verify.Env} {x op args ty} (hw : env.wordWidth = .w64) (scope : LiveScope x ft live)
    (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (check : Verify.pureType env x op args = some ty)
    (scalar : ∀ v f, op ≠ .simd v f) : ty = scalarTy a.cursor op args := by
  obtain ⟨pr, _, _, _, _, _, _, _⟩ := env; cases pr; dsimp only at hw; subst hw
  rw [Verify.pureType.eq_def] at check
  dsimp only [Verify.Env.word] at check
  split at check
  · obtain ⟨_,_,done⟩ := option_bind_some check
    cases done
    rfl
  · exact False.elim (scalar _ _ rfl)
  · obtain ⟨_,_,done⟩ := option_bind_some check
    cases done
    rfl
  · obtain ⟨vs,get,hv⟩ := option_bind_some check
    split at hv
    case h_1 => obtain ⟨_,_,out⟩ := option_bind_some hv; cases out; rfl
    case h_2 | h_3 | h_4 | h_5 => cases hv; rfl
    · rename_i u _ _ _ _
      cases u <;> obtain ⟨_,_,out⟩ := option_bind_some hv <;> cases out <;> rfl
    · rename_i op w _ _ _ _
      obtain ⟨_,_,out⟩ := option_bind_some hv
      cases out
      cases args with
      | nil => cases get
      | cons i rest =>
        obtain ⟨_,head,h⟩ := (Verify.mapM_inv get).2 0 i rfl
        cases head
        obtain ⟨_,rep⟩ := inv.rep (sub i (scope.mem h)) (scope.agrees _ _ h)
        change ValTy.bits (.int w) = .bits (.int (a.cursor.width i))
        rw [Out.width,rep]; rfl
    · obtain ⟨_,_,out⟩ := option_bind_some hv
      cases out; rfl
    all_goals cases hv <;> rfl

theorem scalarInputs {op args d v} (inv : SSA ft a.cursor ssa)
    (typed : ft.valTy d = some (scalarTy a.cursor op args))
    (scope : ∀ i ∈ args, i ∈ ssa)
    (scalar : ∀ u f, op ≠ .simd u f)
    (run : RawMachine.evalPure .w64 ft clean op args = some v) :
    ScalarInputs clean ft a.cursor d op args := by
  have shape (get : ft.valTy d = some (.bits (.int .u64))) : a.cursor.words d = [d] := by
    rw [Out.words,(inv.wordDefault get).1]
  rw [RawMachine.evalPure.eq_def] at run
  split at run
  · exact .const
  · cases h : RawMachine.word clean _ <;> rw [h] at run
    · cases run
    · exact .toWord h (shape typed)
  · obtain ⟨_,read,_⟩ := option_bind_some run
    exact .unop read
  · rename_i op x y _ _
    obtain ⟨ty,get,run⟩ := option_bind_some run
    cases ty with
    | bits b =>
      cases b with
      | int w =>
        obtain ⟨_,hx,run⟩ := option_bind_some run
        obtain ⟨_,hy,_⟩ := option_bind_some run
        exact .alu hx hy (inv.intWidth (scope _ (.head _)) get)
      | _ => cases run
    | _ => cases run
  · obtain ⟨_,hy,run⟩ := option_bind_some run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,hx,_⟩ := option_bind_some run
    unfold guard at gd
    split at gd
    · exact .divNz hx hy (by assumption) (shape typed)
    · cases gd
  · cases h : RawMachine.addr clean _ <;> rw [h] at run
    · cases run
    · exact .ptrAddr h (shape typed)
  · obtain ⟨_,hc,run⟩ := option_bind_some run
    obtain ⟨_,hx,run⟩ := option_bind_some run
    obtain ⟨_,hy,_⟩ := option_bind_some run
    exact .select hc hx hy
  · obtain ⟨_,hx,run⟩ := option_bind_some run
    obtain ⟨_,hy,_⟩ := option_bind_some run
    exact .ptrEq hx hy (shape typed)
  · exact False.elim (scalar _ _ rfl)
  · cases run

end VerifiedSite

namespace VerifiedSite

private theorem eqLink {z x y d next}
    (site : VerifiedSite prog a (.step (.pure .ptrEq [x,y] d) next))
    (b : BodyAt z prog q r s a (.pure .ptrEq [x,y] d) next) :
    ∃ out, StepLink prog q s a (.pure .ptrEq [x,y] d) out (eqCode x y d s.pc) ∧
      SameSlots a.cursor out := by
  let l := a.cursor.labels.size
  let pre := [PhysInstr.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx,
    .movImm .rax 1]
  let t := (((a.cursor.reserve 1).add pre).patch (.cond .eq l)).emit (.movImm .rax 0)
  let u := (t.mark l).emit (.storePrivateSpill d .rax)
  have emit : step prog a.cursor (.pure .ptrEq [x,y] d) = .ok u := rfl
  obtain ⟨_,eq,_,pfx,keep⟩ := site.splitStep
  rw [emit] at eq
  cases eq
  have room : l < t.labels.size := by
    change l < (a.cursor.reserve 1).labels.size
    rw [(reserve_spec _ _).1]
    exact Nat.lt_succ_self _
  have full : l < u.labels.size := by
    change l < (t.labels.setIfInBounds l t.code.size).size
    rw [Array.size_setIfInBounds]
    exact room
  have label : a.layout.labels[l]? = some t.code.size :=
    (keep l (Nat.le_refl _) full).trans (mark_get room)
  have first := (Span.reserve (final := a.layout) (fid := a.src.id) a.cursor 1).thenDo (Span.add _ pre)
  have jump := (first.thenDo (Span.patch _ (.cond .eq l))).thenDo (Span.emit _ (.movImm .rax 0))
  have span := (jump.thenDo (Span.mark _ l)).thenDo (Span.emit _ (.storePrivateSpill d .rax))
  have size : t.code.size = a.cursor.code.size + 6 := jump.size
  have target : a.layout.target a.src.id l = (s.pc.1,s.pc.2+6) := by
    rw [Out.target_marked label,size,b.pc,b.linked.2.1]
  change Span a.layout a.src.id a.cursor u (pre ++ [.jcc .eq (a.layout.target a.src.id l),
    .movImm .rax 0,.storePrivateSpill d .rax]) at span
  rw [target] at span
  exact ⟨_,b.span emit span site.below pfx,rfl,rfl⟩

theorem scalarFragment {op args d next}
    (site : VerifiedSite prog a (.step (.pure op args d) next))
    (b : BodyAt rt.zone prog q clean s a (.pure op args d) next)
    (inv : SSA ft a.cursor ssa) (sep : Separate a.cursor)
    (input : ScalarInputs clean ft a.cursor d op args)
    (typed : ft.valTy d = some (scalarTy a.cursor op args)) :
    ∃ w post xs, RawMachine.evalPure .w64 ft clean op args = some (.word w) ∧
      StepLink prog q s a (.pure op args d) post xs ∧
      Executes mm rt q s xs (setSlot s.mem d w) ∧
      SlotUpdate a.cursor post d [d] ∧ SSA ft post (d :: ssa) ∧ Separate post := by
  have lt := inv.lt typed
  have new {k : IntWidth} {post} (ty : ft.valTy d = some (.bits (.int k)))
      (same : SameSlots (a.cursor.bind d (.int k)) post) :
      SlotUpdate a.cursor post d [d] ∧ SSA ft post (d :: ssa) ∧ Separate post :=
    ⟨same.update (inv.ok.int lt k),(inv.bind ty).same same,(sep.bind inv.ok _ _).same same⟩
  have old {post} (ty : ft.valTy d = some (.bits (.int .u64))) (shape : a.cursor.words d = [d])
      (same : SameSlots a.cursor post) :
      SlotUpdate a.cursor post d [d] ∧ SSA ft post (d :: ssa) ∧ Separate post :=
    ⟨same.update (inv.ok.unchanged lt shape),(inv.wordDefault ty).2.same same,sep.same same⟩
  cases input with
  | const =>
    exact ⟨_,_,_,rfl,site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)),
      exec_const _ _,new typed (SameSlots.add _ _)⟩
  | unop hx =>
    exact ⟨_,_,_,by rw [RawMachine.evalPure,hx]; rfl,
      site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)),
      exec_unop (read_word b.regs hx) _ _,new typed (SameSlots.add _ _)⟩
  | select hc hx hy =>
    exact ⟨_,_,_,by rw [RawMachine.evalPure,hc,hx,hy]; rfl,
      site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)),
      exec_select (read_word b.regs hc) (read_word b.regs hx) (read_word b.regs hy) _ _,
      new typed (SameSlots.add _ _)⟩
  | alu hx hy ty =>
    exact ⟨_,_,_,by rw [RawMachine.evalPure,ty,hx,hy]; rfl,
      site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)),
      exec_alu (read_word b.regs hx) (read_word b.regs hy) _ _ _,new typed (SameSlots.add _ _)⟩
  | toWord hx shape =>
    exact ⟨_,_,_,by rw [RawMachine.evalPure,hx]; rfl,site.link b rfl (Span.add _ _),
      exec_copy (read_word b.regs hx) _,old typed shape (SameSlots.add _ _)⟩
  | ptrAddr hx shape =>
    exact ⟨_,_,_,by rw [RawMachine.evalPure,hx]; rfl,site.link b rfl (Span.add _ _),
      exec_copy (read_addr b.regs hx) _,old typed shape (SameSlots.add _ _)⟩
  | ptrEq hx hy shape =>
    obtain ⟨_,link,same⟩ := eqLink site b
    exact ⟨_,_,_,by rw [RawMachine.evalPure,hx,hy]; rfl,link,
      exec_ptrEq (read_addr b.regs hx) (read_addr b.regs hy) _,old typed shape same⟩
  | divNz hx hy nz shape =>
    refine ⟨_,_,_,?_,site.link b rfl (Span.add _ _),
      exec_divNz (read_word b.regs hx) (read_word b.regs hy) nz _ _ _,old typed shape (SameSlots.add _ _)⟩
    rw [RawMachine.evalPure,hx,hy]
    dsimp only [Bind.bind,Option.bind,guard]
    rw [ite_eq_left nz]
    rfl
end VerifiedSite

theorem RunningSeed.scalar {op args d next x tab} {env : Verify.Env}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (hw : env.wordWidth = .w64)
    (eq : r.expr = .step (.pure op args d) next)
    (scope : LiveScope x ft live) (sep : Separate a.cursor)
    (trace : CheckedExpr env a.src tab x (.step (.pure op args d) next))
    (ty : ft = tab.toRaw) (scalar : ∀ v f, op ≠ .simd v f) :
    ∃ z post shadow t, Verify.step env x (.pure op args d) = some z ∧
      CheckedExpr env a.src tab z next ∧ LiveScope z ft (d :: live) ∧
      step prog a.cursor (.pure op args d) = .ok post ∧ Separate post ∧
      PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft
        (d :: live) (d :: ssa) saved := by
  obtain ⟨z,check,agree,after⟩ := trace.step_inv
  obtain ⟨v,pureTy,bind⟩ := option_bind_some check
  have typed : ft.valTy d = some v := by
    rw [ty,FuncTypes.toRaw_valTy]
    exact agree.values _ _ (Verify.Ctx.bindV_val_same bind)
  have liveArgs := scope.pureArgs pureTy
  obtain ⟨val,eval,rel⟩ := h.bisim.pureStep h.sim raw eq liveArgs
  have dst := typed.trans (congrArg some (VerifiedSite.scalarType hw scope h.names h.bisim.scope pureTy scalar))
  have input := VerifiedSite.scalarInputs h.names dst
    (fun i hit => h.bisim.scope i (liveArgs i hit)) scalar eval
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,post,_,ev,link,exec,slot,names,disjoint⟩ := site.scalarFragment (mm := mm) (rt := rt)
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩ h.names sep input dst
  rw [eval] at ev
  cases ev
  obtain ⟨t,run,ok⟩ := h.privateStep link eq rel names exec (b.regs.word slot _)
  exact ⟨z,post,_,t,check,after,scope.bind bind typed,link.emit,disjoint,run,ok⟩

theorem RegBisim.logs {io events} (inv : RegBisim live ssa saved r clean) :
    RegBisim live ssa saved {r with ioLog := io,mmioLog := events}
      {clean with ioLog := io,mmioLog := events} :=
  ⟨inv.scope,inv.regs,inv.frames,
    congrArg (fun p : RawState => {p with ioLog := io,mmioLog := events}) inv.same⟩

private theorem passedGuard {P : Prop} [Decidable P] {v}
    (h : (guard P : Option Unit) = some v) : P := by
  unfold guard at h
  split at h
  · assumption
  · cases h

theorem RunningSeed.effect {op next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.effect op) next)
    (scope : LiveScope x ft live) (sep : Separate a.cursor)
    (trace : CheckedExpr env a.src tab x (.step (.effect op) next))
    (ty : ft = tab.toRaw) :
    ∃ z post shadow t bound names, Verify.step env x (.effect op) = some z ∧
      CheckedExpr env a.src tab z next ∧ LiveScope z ft bound ∧
      step prog a.cursor (.effect op) = .ok post ∧ Separate post ∧
      PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft
        bound names saved := by
  obtain ⟨z,check,agree,after⟩ := trace.step_inv
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.effect op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have inv := h.bisim
  have io : r.ioLog = clean.ioLog := by have e := congrArg RawState.ioLog inv.same; exact e
  have events : r.mmioLog = clean.mmioLog := by have e := congrArg RawState.mmioLog inv.same; exact e
  have go := h.transition raw
  rw [RawMachine.transition,inv.func,h.sim.get,eq] at go
  dsimp only [Bind.bind, Option.bind] at go
  obtain ⟨mid,exec,done⟩ := option_bind_some go
  cases done
  cases op with
  | ioEmit i cap =>
    obtain ⟨_,gd,out⟩ := option_bind_some check
    cases out
    have mem := scope.mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).2)
    obtain ⟨v,hv,done⟩ := option_bind_some exec
    cases done
    have read := (inv.word mem).trans hv
    let xs := [PhysInstr.loadPrivateSpill i .rdi,.ioEmit .rdi]
    have link := site.link body rfl (Span.add a.cursor xs)
    have same := SameSlots.add a.cursor xs
    have rel := (inv.logs (io := r.ioLog ++ [v]) (events := r.mmioLog)).atExpr next
    obtain ⟨t,run,ok⟩ := h.tracedStep (mm := mm) (ps := s.mem.privateSpills)
      (log := [.emit v]) link eq rel (h.names.same same)
      (by rw [io]; rfl) (by rw [events]; exact List.append_nil _)
      (exec_ioEmit (read_word b.regs read)) b.regs
    exact ⟨_,_,_,_,_,_,check,after,scope,link.emit,sep.same same,run,ok⟩
  | mmioStore w i j cap =>
    obtain ⟨_,gd,out⟩ := option_bind_some check
    cases out
    obtain ⟨first,val⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
    have mi := scope.mem (of_decide_eq_true (Bool.and_eq_true_iff.mp first).2)
    have mj := scope.mem (of_decide_eq_true val)
    obtain ⟨v,hv,exec⟩ := option_bind_some exec
    obtain ⟨u,hu,done⟩ := option_bind_some exec
    cases done
    let xs := [PhysInstr.loadPrivateSpill i .r10,.loadPrivateSpill j .rax,.mmioStore w .r10 .rax]
    have link := site.link body rfl (Span.add a.cursor xs)
    have same := SameSlots.add a.cursor xs
    have rel := (inv.logs (io := r.ioLog)
      (events := r.mmioLog ++ [.store w v (w.trunc64 u)])).atExpr next
    obtain ⟨t,run,ok⟩ := h.tracedStep (mm := mm) (ps := s.mem.privateSpills)
      (log := [.mmioWrite w v (w.trunc64 u)]) link eq rel (h.names.same same)
      (by rw [io]; exact List.append_nil _) (by rw [events]; rfl)
      (exec_mmioStore (read_word b.regs ((inv.word mi).trans hv))
        (read_word b.regs ((inv.word mj).trans hu)) w) b.regs
    exact ⟨_,_,_,_,_,_,check,after,scope,link.emit,sep.same same,run,ok⟩
  | mmioLoad d w i cap =>
    obtain ⟨_,gd,bind⟩ := option_bind_some check
    have mem := scope.mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).2)
    have typed : ft.valTy d = some (.bits (.int w)) := by
      rw [ty,FuncTypes.toRaw_valTy]
      exact agree.values _ _ (Verify.Ctx.bindV_val_same bind)
    obtain ⟨v,hv,done⟩ := option_bind_some exec
    cases done
    let xs := [PhysInstr.loadPrivateSpill i .r10,.mmioLoad w .rax .r10,.storePrivateSpill d .rax]
    have same := SameSlots.add (a.cursor.bind d (.int w)) xs
    have link := site.link body rfl ((Span.bind _ _ _).thenDo (Span.add _ xs))
    have slot := same.update (h.names.ok.int (h.names.lt typed) w)
    let val := w.trunc64 (mm r.mmioLog.length w v)
    have rel := ((inv.logs (io := r.ioLog) (events := r.mmioLog ++ [.load w v val])).put d
      (.word val)).atExpr next
    have ex := exec_mmioLoad (mm := mm) (rt := rt) (q := q) (s := s)
      (read_word b.regs ((inv.word mem).trans hv)) w d
    rw [mmio_index b.sim,← events] at ex
    obtain ⟨t,run,ok⟩ := h.tracedStep (mm := mm) (ps := (setSlot s.mem d val).privateSpills)
      (log := [.mmioRead w v val]) link eq rel ((h.names.bind typed).same same)
      (by rw [io]; exact List.append_nil _) (by rw [← events]; rfl) ex (b.regs.word slot val)
    exact ⟨_,_,_,_,_,_,check,after,scope.bind bind typed,link.emit,
      (sep.bind h.names.ok _ _).same same,run,ok⟩
  | _ => cases exec

namespace GhostScope
open Verify
variable {x z : Ctx} {p : Env}

theorem bindCaps {ds ts} (run : x.bindCs ds ts = some z) : z.vs = x.vs := by
  obtain ⟨_,_,fold⟩ := option_bind_some run
  exact LiveScope.capFold fold

theorem useCaps {ds ts} (run : x.consume ds ts = some z) : z.vs = x.vs := by
  obtain ⟨_,_,fold⟩ := option_bind_some run
  clear run
  generalize ds.zip ts = ports at fold
  induction ports generalizing x with
  | nil => cases fold; rfl
  | cons hd tl ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨_,use,more⟩ := option_bind_some fold
    exact (ih more).trans (Ctx.take_preserves_vs (Ctx.useC_iff.mp use))

theorem divideVs {b i a c u v} (run : divide p x b i a c u v = some z) : z.vs = x.vs := by
  obtain ⟨⟨_,_⟩,taken,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,first,run⟩ := option_bind_some run
  obtain ⟨_,_,last⟩ := option_bind_some run
  exact (Ctx.bindC_inv last).2.2.1.trans
    ((Ctx.bindC_inv first).2.2.1.trans (Ctx.take_preserves_vs taken))

theorem appendVs {b i j k} (run : appendMem p x b i j k = some z) : z.vs = x.vs := by
  obtain ⟨⟨_,_⟩,first,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,second,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  iterate 2 obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  exact (Ctx.bindC_inv run).2.2.1.trans
    ((Ctx.take_preserves_vs second).trans (Ctx.take_preserves_vs first))

theorem splitVs {i o fs ds tag} (run : splitFields p x i o fs ds tag = some z) :
    z.vs = x.vs := by
  obtain ⟨⟨t,y⟩,taken,run⟩ := option_bind_some run
  cases t <;> try cases run
  rename_i ty _ _ _ _
  cases ty <;> try cases run
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  exact (bindCaps run).trans (Ctx.take_preserves_vs taken)

theorem joinVs {t c m fs ds o d ps tag}
    (run : joinFields p x t c m fs ds o d ps tag = some z) : z.vs = x.vs := by
  obtain ⟨ty,_,run⟩ := option_bind_some run
  cases ty <;> try cases run
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,take,bind⟩ := option_bind_some run
  exact (Ctx.bindC_inv bind).2.2.1.trans (useCaps take)

end GhostScope
theorem SeedRegs.small {env m o heap i val}
    (regs : SeedRegs heap env m o) (read : env.find? i = some val)
    (shape : o.words i = [] ∨ o.words i = [i]) : ∀ sh lanes, val ≠ .vec sh lanes := by
  intro sh lanes eq
  subst val
  obtain ⟨wf,ws,rd,bytes⟩ := (regs _ _ read).2
  rw [laneBytes] at bytes
  have n := encodeSimdBytes_length wf
  rw [← bytes] at n
  rcases shape with empty|one
  · rw [empty] at rd
    cases rd
    change 0 = sh.width.byteSize at n
    revert n; cases sh.width <;> intro n <;> cases n
  · rw [one] at rd
    cases rd with
    | cons _ rest =>
      cases rest
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,encodeLE_length] at n
      change 8 = sh.width.byteSize at n
      revert n; cases sh.width <;> intro n <;> cases n

theorem aliasFragment {heap env o out xs i d val}
    (regs : SeedRegs heap env s.mem o) (get : env.find? i = some val)
    (layout : AliasLayout o out i d xs) :
    ∃ ps, Executes mm rt q s xs {s.mem with privateSpills := ps} ∧
      SeedRegs heap (env.insert d val) {s.mem with privateSpills := ps} out := by
  have old := (regs i val get).2
  cases val with
  | vec sh lanes =>
    exact False.elim (regs.small get (layout.imp And.left And.left) sh lanes rfl)
  | zeroSlot =>
    rcases layout with ⟨_,dst,rfl⟩ | ⟨src,_,_⟩
    · exact ⟨s.mem.privateSpills,exec_nil,regs.erase dst⟩
    · cases (show o.words i = [] from old).symm.trans src
  | word w =>
    change Holds s.mem (o.words i) [w] at old
    rcases layout with ⟨src,_,_⟩ | ⟨src,dst,rfl⟩
    · rw [src] at old; cases old
    · exact ⟨(setSlot s.mem d w).privateSpills,exec_copy (read_first old src) d,regs.word dst w⟩
  | ptr l off =>
    obtain ⟨w,addr,holds⟩ := old
    rcases layout with ⟨src,_,_⟩ | ⟨src,dst,rfl⟩
    · rw [src] at holds; cases holds
    · exact ⟨(setSlot s.mem d w).privateSpills,exec_copy (read_first holds src) d,regs.ptr dst addr⟩

theorem SeedX86.SameSlots.alias {o : Out} {i d rep} :
    SameSlots (o.bind d rep) (o.alias i d rep) := by
  unfold Out.alias
  dsimp only
  generalize o.bind d rep = base
  generalize (o.words i).zip (base.words d) = ps
  induction ps generalizing base with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.foldl_cons]
    exact (SameSlots.add base (copyCode p.1 p.2)).trans (ih _)

namespace GhostScope
open Verify

variable {x z : Ctx} {p : Env} {o : Out} {i d : VReg} {ty : V}

def Binds (x z : Ctx) (d : VReg) (v : V) :=
  ∃ before after : Ctx, before.vs = x.vs ∧ before.bindV d v = some after ∧ z.vs = after.vs

theorem Binds.direct (eq : x.bindV d ty = some z) : Binds x z d ty := ⟨_,_,rfl,eq,rfl⟩

theorem Binds.scope (h : Binds x z d ty) (old : LiveScope x ft live)
    (agree : ∀ j v, z.val j = some v → ft.valTy j = some v) :
    ft.valTy d = some ty ∧ LiveScope z ft (d :: live) := by
  obtain ⟨u,v,before,bind,after⟩ := h
  have typed := agree d ty (by unfold Ctx.val; rw [after]; exact Ctx.bindV_val_same bind)
  have prev : LiveScope u ft live := old.rebase (by intro j; unfold Ctx.val; rw [before])
  exact ⟨typed,(prev.bind bind typed).rebase (by intro j; unfold Ctx.val; rw [after])⟩

def Fits (o : Out) (i : VReg) (rep : Rep) :=
  (o.words i = [] ∧ rep = .erased) ∨
    (o.words i = [i] ∧ rep ≠ .erased ∧ ∀ w n, rep ≠ .vec w n)

inductive Plan (x z : Ctx) (live : List VReg) (r : RawState) (o : Out) :
    Option RawState → Out → Prop where
  | keep : z.vs = x.vs → Plan x z live r o (some r) o
  | erase {v d} : Binds x z d v → valRep v = .erased →
      Plan x z live r o (some (RawMachine.put r d .zeroSlot)) (o.bind d .erased)
  | alias {v i d val rep} : Binds x z d v → i ∈ live → r.regs.find? i = some val →
      valRep v = rep → Fits o i rep →
      Plan x z live r o (some (RawMachine.put r d val)) (o.alias i d rep)

theorem castMemBind {t k j proofs}
    (check : castMem p x t d i k j proofs = some z) :
    ∃ src c l h, x.val i = some (.ptr src (.cell c) l h) ∧
      Binds x z d (.ptr t (.cell c) l h) := by
  obtain ⟨v,get,check⟩ := option_bind_some check
  cases v <;> try cases check
  rename_i src owner l h
  cases owner <;> try cases check
  obtain ⟨⟨cap,u⟩,taken,check⟩ := option_bind_some check
  cases cap <;> try cases check
  rename_i _ _ _ _ m
  obtain ⟨_,_,check⟩ := option_bind_some check
  cases m
  case' read => obtain ⟨_,_,check⟩ := option_bind_some check
  all_goals
    rcases proofs with _ | ⟨ar,lr⟩
    case' some => iterate 3 obtain ⟨_,_,check⟩ := option_bind_some check
  all_goals
    obtain ⟨_,bind,finish⟩ := option_bind_some check
    exact ⟨_,_,_,_,get,_,_,Ctx.take_preserves_vs taken,bind,(Ctx.bindC_inv finish).2.2.1⟩

theorem depositBind {pc k j}
    (check : Verify.ghost p x (.deposit d pc i k j) = some z) :
    ∃ src c l h pool, x.val i = some (.ptr src (.cell c) l h) ∧
      Binds x z d (.ptr src (.pool pool) l h) := by
  obtain ⟨v,capGet,check⟩ := option_bind_some check
  cases v <;> try cases check
  case' poolCap r perm mode => cases perm <;> try cases check
  obtain ⟨⟨cap,u⟩,taken,check⟩ := option_bind_some check
  cases cap <;> try cases check
  rename_i t c l h m
  obtain ⟨_,gd,check⟩ := option_bind_some check
  have get : u.val i = some (.ptr t (.cell c) l h) := of_decide_eq_true (passedGuard gd)
  have before := Ctx.take_preserves_vs taken
  unfold Ctx.val at get
  rw [before] at get
  cases mode
  case' ro => cases m <;> try cases check
  all_goals
    obtain ⟨_,_,check⟩ := option_bind_some check
    obtain ⟨_,bind,finish⟩ := option_bind_some check
    exact ⟨_,_,_,_,_,get,_,_,before,bind,(Ctx.bindC_inv finish).2.2.1⟩

end GhostScope
namespace GhostScope
open Verify
variable {x z : Ctx} {p : Env} {o : Out} {i d : VReg}

theorem Plan.ptr {src owner lo hi dst dest val}
    (scope : LiveScope x ft live) (inv : SSA ft o ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (read : x.val i = some (.ptr src owner lo hi))
    (bind : Binds x z d (.ptr dst dest lo hi)) (get : r.regs.find? i = some val) :
    Plan x z live r o (some (RawMachine.put r d val)) (o.alias i d (.ptr (layoutTy dst))) := by
  have mem := scope.mem read
  obtain ⟨_,rep⟩ := inv.rep (sub _ mem) (scope.agrees _ _ read)
  exact .alias bind mem get rfl (.inr ⟨by rw [Out.words,rep]; rfl,
    (by intro h; cases h),by intro _ _ h; cases h⟩)

theorem Plan.pos {src dst l h val}
    (scope : LiveScope x ft live) (inv : SSA ft o ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (read : x.val i = some src) (cast : castV l h src = some dst)
    (bind : Binds x z d dst) (get : r.regs.find? i = some val) :
    Plan x z live r o (some (RawMachine.put r d val)) (o.alias i d (o.rep i)) := by
  have mem := scope.mem read
  obtain ⟨_,rep⟩ := inv.rep (sub _ mem) (scope.agrees _ _ read)
  refine .alias bind mem get ?_ ?_
  · rw [rep]; cases src <;> cases cast <;> rfl
  · unfold Fits
    rw [Out.words,rep]
    cases src <;> cases cast
    all_goals first
      | exact .inl ⟨rfl,rfl⟩
      | exact .inr ⟨rfl,(by intro h; cases h),by intro _ _ h; cases h⟩

theorem plan {op mid} (scope : LiveScope x ft live) (inv : SSA ft o ssa)
    (sub : ∀ i ∈ live, i ∈ ssa) (check : Verify.ghost p x op = some z)
    (exec : RawMachine.ghost r op = some mid) :
    Plan x z live r o (some mid) (SeedX86.ghost o op) := by
  cases op <;> unfold RawMachine.ghost at exec <;> unfold Verify.ghost at check
  case castPosVal =>
    obtain ⟨⟨_,_⟩,_,check⟩ := option_bind_some check
    obtain ⟨_,read,check⟩ := option_bind_some check
    obtain ⟨_,cast,bind⟩ := option_bind_some check
    obtain ⟨_,get,exec⟩ := option_bind_some exec
    cases exec
    exact .pos scope inv sub read cast (.direct bind) get
  case castMem =>
    obtain ⟨_,_,_,_,read,bind⟩ := castMemBind check
    obtain ⟨_,get,exec⟩ := option_bind_some exec
    cases exec
    exact .ptr scope inv sub read bind get
  case uncastMem d i caps =>
    obtain ⟨_,get,exec⟩ := option_bind_some exec
    cases exec
    rcases caps with _|⟨_,_⟩
    · obtain ⟨ty,read,check⟩ := option_bind_some check
      cases ty <;> try cases check
      rename_i _ owner _ _
      cases owner <;> try cases check
      obtain ⟨_,_,bind⟩ := option_bind_some check
      exact .ptr scope inv sub read (.direct bind) get
    · obtain ⟨_,_,_,_,read,bind⟩ := castMemBind check
      exact .ptr scope inv sub read bind get
  case deposit d pc i k j =>
    obtain ⟨_,_,_,_,_,read,bind⟩ := depositBind (p := p) (x := x) (d := d) (i := i) (pc := pc) (k := k) (j := j) (z := z) check
    obtain ⟨⟨l,off⟩,ptr,exec⟩ := option_bind_some exec
    cases exec
    obtain ⟨v,get,ptr⟩ := option_bind_some ptr
    cases v <;> cases ptr
    obtain ⟨_,rep⟩ := inv.rep (sub _ (scope.mem read)) (scope.agrees _ _ read)
    rw [SeedX86.ghost,rep]
    exact .ptr scope inv sub read bind get
  case alignWeaken | alignStep =>
    cases exec
    obtain ⟨ty,read,check⟩ := option_bind_some check
    cases ty <;> try cases check
    first
      | obtain ⟨_,_,bind⟩ := option_bind_some check
        exact .erase (.direct bind) rfl
      | obtain ⟨v,read,check⟩ := option_bind_some check
        cases v <;> try cases check
        obtain ⟨_,_,bind⟩ := option_bind_some check
        exact .erase (.direct bind) rfl
  all_goals cases exec <;> apply Plan.keep
  case memSplit | reclaimSplit => exact divideVs check
  case joinMem | joinReclaim => exact appendVs check
  case splitFields | splitUninitVariant => exact splitVs check
  case joinFields | joinVariant => exact joinVs check
  case staticCap => exact (Ctx.bindC_inv check).2.2.1
  case brandNew =>
    obtain ⟨_,_,bind⟩ := option_bind_some check
    exact (Ctx.bindC_inv bind).2.2.1
  case poolNew =>
    obtain ⟨_,fresh,bind⟩ := option_bind_some check
    have same := congrArg Ctx.vs (Ctx.fresh_inv fresh).2.2
    exact (Ctx.bindC_inv bind).2.2.1.trans same
  case castPosCap =>
    obtain ⟨⟨_,_⟩,_,check⟩ := option_bind_some check
    obtain ⟨⟨_,_⟩,take,check⟩ := option_bind_some check
    obtain ⟨⟨_,_⟩,_,check⟩ := option_bind_some check
    obtain ⟨_,_,bind⟩ := option_bind_some check
    exact (Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_preserves_vs take)
  case joinCap =>
    obtain ⟨⟨_,_⟩,first,check⟩ := option_bind_some check
    obtain ⟨⟨_,_⟩,second,check⟩ := option_bind_some check
    iterate 5 obtain ⟨_,_,check⟩ := option_bind_some check
    exact (Ctx.bindC_inv check).2.2.1.trans
      ((Ctx.take_preserves_vs second).trans (Ctx.take_preserves_vs first))
  case splitCap | dupImm | dropImm =>
    obtain ⟨⟨_,_⟩,take,check⟩ := option_bind_some check
    obtain ⟨_,_,check⟩ := option_bind_some check
    first
      | exact (bindCaps check).trans (Ctx.take_preserves_vs take)
      | cases check; exact Ctx.take_preserves_vs take
      | iterate 4 obtain ⟨_,_,check⟩ := option_bind_some check
        exact (bindCaps check).trans (Ctx.take_preserves_vs take)
  case reclaimUninit =>
    obtain ⟨v,get,check⟩ := option_bind_some check
    cases v <;> try cases check
    case' poolCap _ perm mode => cases perm <;> try cases check
    cases mode <;> try cases check
    obtain ⟨⟨c,_⟩,take,check⟩ := option_bind_some check
    cases c <;> try cases check
    case' mem _ _ _ _ m => cases m <;> try cases check
    obtain ⟨_,_,bind⟩ := option_bind_some check
    exact (Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_preserves_vs take)
  all_goals
    obtain ⟨⟨c,_⟩,take,check⟩ := option_bind_some check
    cases c <;> try cases check
  case dropBrand => exact Ctx.take_preserves_vs take
  case' uninitPad.refl.mem _ _ _ _ m => cases m <;> try cases check
  case' poolDestroy.refl.poolCap _ perm _ => cases perm <;> try cases check
  all_goals
    obtain ⟨_,_,bind⟩ := option_bind_some check
    exact (Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_preserves_vs take)

end GhostScope
theorem RunningSeed.ghost {op next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.ghost op) next)
    (scope : LiveScope x ft live) (sep : Separate a.cursor)
    (trace : CheckedExpr env a.src tab x (.step (.ghost op) next))
    (ty : ft = tab.toRaw) :
    ∃ z post shadow t bound names, Verify.step env x (.ghost op) = some z ∧
      CheckedExpr env a.src tab z next ∧ LiveScope z ft bound ∧
      step prog a.cursor (.ghost op) = .ok post ∧ Separate post ∧
      PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft
        bound names saved := by
  obtain ⟨z,check,agree,after⟩ := trace.step_inv
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.ghost op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have typesOK : ∀ i v, z.val i = some v → ft.valTy i = some v := by
    intro i v read
    rw [ty,FuncTypes.toRaw_valTy]
    exact agree.values _ _ read
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨mid,exec,done⟩ := option_bind_some go
  cases done
  have plan := GhostScope.plan (p := env) (z := z) (op := op) scope h.names h.bisim.scope check exec
  have emit : step prog a.cursor (.ghost op) = .ok (SeedX86.ghost a.cursor op) := rfl
  generalize SeedX86.ghost a.cursor op = post at emit plan
  cases plan with
  | keep vs =>
    have link := body.empty emit rfl
    obtain ⟨t,run,ok⟩ := h.privateStep (mm := mm) (ps := s.mem.privateSpills)
      link eq (h.bisim.atExpr next) h.names exec_nil b.regs
    exact ⟨_,_,_,_,_,_,check,after,scope.rebase (by intro i; unfold Verify.Ctx.val; rw [vs]),
      emit,sep,run,ok⟩
  | @erase v d bind rep =>
    obtain ⟨typed,new⟩ := bind.scope scope typesOK
    have names := h.names.bind typed
    rw [rep] at names
    have link := body.empty emit rfl
    obtain ⟨t,run,ok⟩ := h.privateStep (mm := mm) (ps := s.mem.privateSpills)
      link eq ((h.bisim.put d .zeroSlot).atExpr next) names exec_nil
      (b.regs.erase (h.names.ok.erased (h.names.lt typed)))
    exact ⟨_,_,_,_,_,_,check,after,new,emit,sep.bind h.names.ok _ _,run,ok⟩
  | @alias v i d val rep bind mem read repEq fits =>
    obtain ⟨typed,new⟩ := bind.scope scope typesOK
    have names := h.names.bind typed
    rw [repEq] at names
    obtain ⟨_,span,layout⟩ := h.names.ok.alias (final := a.layout) (fid := a.src.id)
      (x := i) (h.names.lt typed) rep fits
    have link := site.link body emit span
    obtain ⟨_,exec,regs⟩ := aliasFragment (s := s) (mm := mm) (rt := rt) (q := q)
      b.regs ((h.bisim.regs.agree i mem).trans read) layout
    obtain ⟨_,run,ok⟩ := h.privateStep link eq ((h.bisim.put d val).atExpr next)
      (names.same .alias) exec regs
    exact ⟨_,_,_,_,_,_,check,after,new,emit,(sep.bind h.names.ok _ _).same .alias,run,ok⟩

namespace CheckedAt
open Verify

theorem entry {env x src tab} (ctx : ConcInit.EntryCtx env src x)
    (agree : FuncTypes.Agrees tab x) :
    LiveScope x tab.toRaw (src.paramVals.map Prod.fst).reverse ∧
    (src.paramVals.map Prod.fst).Nodup ∧
    ∀ p ∈ src.paramVals, tab.toRaw.valTy p.1 = some p.2 := by
  obtain ⟨ns,y,_,bind,top⟩ := ctx
  let base : Ctx := {names := ns.addNom .stack 0, nextPack := ns.noms.pack.length}
  have empty : LiveScope base tab.toRaw [] := by
    have no (j) : base.val j = none := by
      unfold Ctx.val Array.getD
      split
      · exact False.elim (Nat.not_lt_zero j (by assumption : j < base.vs.size))
      · rfl
    constructor
    · intro j
      constructor
      · intro hit; cases hit
      · rintro ⟨v,hv⟩; rw [no] at hv; cases hv
    · intro j v hit; rw [no] at hit; cases hit
  have same (j) : x.val j = y.val j := by rw [Ctx.val,(Ctx.bindC_inv top).2.2.1]; rfl
  obtain ⟨scope,nd,_,typed⟩ := empty.ports bind (by
    intro i v read
    rw [FuncTypes.toRaw_valTy]
    exact agree.values _ _ ((same i).trans read))
  rw [List.append_nil] at scope
  exact ⟨scope.rebase same,nd,typed⟩

theorem ofFunc {src : Func} (verified : verifyProg prog = .ok ())
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (mem : src ∈ prog.funcs) (typed : types.get src.id = some ft) :
    ∃ env tab x, ConcInit.EntryCtx env src x ∧ CheckedAt prog ct src ft (src.paramVals.map Prod.fst).reverse src.body env tab x ∧
      (src.paramVals.map Prod.fst).Nodup ∧
      ∀ p ∈ src.paramVals, ft.valTy p.1 = some p.2 := by
  obtain ⟨env,idx,_⟩ := option_bind_some collect
  obtain ⟨tab,x,get,ctx,agree,trace,run⟩ := verifyProg_entry_agrees verified collect idx mem
  have raw := collectRawProgTypes_agree collect built src.id
  rw [get,typed] at raw
  have eq : ft = tab.toRaw := Option.some.inj raw
  subst ft
  obtain ⟨scope,nd,params⟩ := entry ctx agree
  exact ⟨_,_,_,ctx,⟨idx,get,rfl,scope,trace,run⟩,nd,params⟩

theorem main {z} (h : RunningSeed z prog q types r r s a ft [] [] [])
    (collect : collectProgTypes prog = some ct) (ir : initRawState prog [] code start = some r) :
    ∃ env tab x, ConcInit.EntryCtx env a.src x ∧ CheckedAt prog ct a.src ft [] r.expr env tab x := by
  obtain ⟨f,get,empty,body,_⟩ := initFrames ir
  have linked := h.sim.control.linked
  rw [linked.1] at get
  cases get
  have typed := h.sim.get
  rw [← linked.2.1] at typed
  obtain ⟨env,tab,x,ctx,run,_⟩ := CheckedAt.ofFunc h.sim.control.sim.program.verified collect
    h.sim.built (List.mem_of_find?_eq_some linked.1) typed
  rw [body]
  rw [empty] at run
  exact ⟨_,_,_,ctx,run⟩

theorem next {env src tab x i next y bound}
    (c : CheckedAt prog ct src ft live (.step i next) env tab x)
    (check : Verify.step env x i = some y) (trace : CheckedExpr env src tab y next)
    (scope : LiveScope y ft bound) :
    CheckedAt prog ct src ft bound next env tab y := by
  obtain ⟨stop,run⟩ := c.check
  rw [verifyExpr,check] at run
  exact ⟨c.index,c.get,c.raw,scope,trace,stop,run⟩

end CheckedAt
theorem ABI.sendEmpty {o post : Out} {cc args}
    (emit : marshal o .send cc args = .ok post) :
    (args.foldl (moveOne .send) (banks o .send cc)).stack = [] := by
  let m := args.foldl (moveOne .send) (banks o .send cc)
  change (if m.stack.isEmpty then Except.ok m.out
    else Except.error "return exceeds ABI register banks") = .ok post at emit
  split at emit
  · exact List.isEmpty_iff.mp (by assumption)
  · cases emit

theorem RunningSeed.heapStep {i next out xs env actual bound names ps g used addr hw}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (link : StepLink prog q s a i out xs) (eq : r.expr = .step i next)
    (bis : RegBisim bound names saved actual {clean with
      heap := g,regs := env,expr := next, hwStack := hw,stackUsed := used,nextAddr := addr})
    (ssaOut : SSA ft out names)
    (stable : StableBlocks clean.heap g) (img : SeedHeap g s.mem rt.zone)
    (exec : Executes mm rt q s xs {s.mem with privateSpills := ps})
    (regs : SeedRegs g env {s.mem with privateSpills := ps} out)
    (cells : SeedCells g s.sp a.fn.frameBytes hw)
    (cover : StackCovered g hw clean.callStack)
    (occ : ∀ l n, (l,n) ∈ hw → ∀ b, g.getBlock l = some b →
      s.sp + a.layout.work ≤ b.baseAddr) :
    ∃ t, PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types actual {clean with
      heap := g,regs := env,expr := next, hwStack := hw,stackUsed := used,nextAddr := addr}
        t (a.withScope a.ctx out) ft bound names saved := by
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,emit,cont,_⟩ := site.splitStep
  rw [link.emit] at emit
  cases emit
  obtain ⟨t,run⟩ := exec link.code
  have pos : t.pc = (clean.funcId,out.code.size) := by rw [run.pc,b.pc,link.size]
  have values : SeedRegs g env t.mem out := by rw [run.mem]; exact regs
  have here := cont.here (q := q) (fid := clean.funcId) b.linked
  have frame : SeedCells g t.sp a.fn.frameBytes hw := by rw [run.sp]; exact cells
  have keep : ActiveFrames rt.zone prog q types a g t saved clean.callStack := by
    obtain ⟨_,geom,rest⟩ := h.frames
    unfold ActiveFrames
    rw [run.mem,run.sp,run.bp,run.callers]
    exact ⟨_,geom.transport (fun _ _ => rfl),rest.transport stable (fun _ _ _ _ => rfl)⟩
  refine ⟨t,run.run,bis,⟨⟨⟨b.sim.program,?_,?_,b.sim.running,
    .body (a.withScope a.ctx out) b.linked pos here b.labels values frame,?_,?_,?_⟩,
    rfl,b.linked,pos,here,b.labels,values,frame⟩,cont,h.sim.built,h.sim.get⟩,
    ssaOut,h.workNext eq link.emit,keep,?_,cover,?_⟩
  · change CodeAddrsOk prog g.codeAddrs
    rw [stable.code]
    exact b.sim.addresses
  · rw [run.mem]; exact img.spills ps
  · rw [run.mem,run.callers]; exact stable.stack b.sim.stack rfl (fun _ _ => rfl)
  · rw [run.trace]; exact b.sim.io
  · rw [run.trace]; exact b.sim.mmio
  · rw [run.mem]; exact h.linked
  · rw [run.sp]; exact occ

theorem RunningSeed.occupiedAfter {z g}
    (h : RunningSeed z prog q types r clean s a ft live ssa saved)
    (stable : StableBlocks clean.heap g) :
    ∀ l n, (l,n) ∈ clean.hwStack → ∀ b, g.getBlock l = some b →
      s.sp + a.layout.work ≤ b.baseAddr := by
  intro l n mem b get
  obtain ⟨_,old,_⟩ := h.sim.control.cells l n mem
  obtain ⟨_,found,base,_⟩ := stable.kept _ _ old
  rw [get] at found
  cases found
  rw [base]
  exact h.occupied _ _ mem _ old

-- As in SeedX86Proof, reuse the block edit laws independently of view histories.
theorem StackCovered.reserve {heap g stack fs base n al l charge}
    (h : StackCovered heap stack fs)
    (alloc : heap.allocBlock .w64 base n al true = some (l,g)) :
    StackCovered g ((heap.nextLoc,charge)::stack) fs := by
  intro k b get alive st
  cases Nat.decEq k l with
  | isTrue eq =>
    rw [eq,(RawHeap.alloc_fresh alloc).2.1]
    exact ⟨_,.inl (.head _)⟩
  | isFalse ne =>
    rw [ViewHeap.alloc_other alloc ne] at get
    obtain ⟨n,here|old⟩ := h k b get alive st
    · exact ⟨_,.inl (.tail _ here)⟩
    · exact ⟨_,.inr old⟩

theorem StackCovered.release {heap g stack fs l charge}
    (h : StackCovered heap ((l,charge)::stack) fs)
    (wf : heap.wellFormed .w64 = true) (free : heap.freeBlock l = some g) :
    StackCovered g stack fs := by
  obtain ⟨_,_,⟨_,atKey,other,_⟩⟩ := ViewHeap.free_edit wf free
  intro k b get alive st
  cases Nat.decEq k l with
  | isTrue eq =>
    rw [eq,atKey] at get
    cases get; cases alive
  | isFalse ne =>
    rw [other k ne] at get
    obtain ⟨n,here|old⟩ := h k b get alive st
    · rcases List.mem_cons.mp here with eq|tail
      · exact False.elim (ne (congrArg Prod.fst eq))
      · exact ⟨_,.inl tail⟩
    · exact ⟨_,.inr old⟩

theorem RunningSeed.memoryRaw {op next}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem op) next) :
    ∃ mid, RawMachine.memory prog ft lim choice r op = some mid ∧ y = {mid with expr := next} := by
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨mid,get,done⟩ := option_bind_some go
  cases done
  exact ⟨_,get,rfl⟩

theorem LiveScope.pop {env x z i top frame mem dst}
    (h : LiveScope x ft live)
    (run : Verify.memory env x (.popStack i top frame mem dst) = some z) :
    i ∈ live ∧ LiveScope z ft live := by
  obtain ⟨⟨cap,u⟩,taken,run⟩ := option_bind_some run
  cases cap <;> try cases run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,one,run⟩ := option_bind_some run
  obtain ⟨_,two,bind⟩ := option_bind_some run
  have same := Verify.Ctx.take_preserves_vs taken
  have scope : LiveScope u ft live := h.rebase (by intro j; unfold Verify.Ctx.val; rw [same])
  have endEq := (Verify.Ctx.bindC_inv bind).2.2.1.trans
    ((Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp two)).trans
      (Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp one)))
  exact ⟨scope.mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).1),
    scope.rebase (by intro j; unfold Verify.Ctx.val; rw [endEq])⟩

theorem RegBisim.heapUpdate {g used addr stack} (inv : RegBisim live ssa saved r clean) :
    RegBisim live ssa saved
      {r with heap := g,hwStack := stack,stackUsed := used,nextAddr := addr}
      {clean with heap := g,hwStack := stack,stackUsed := used,nextAddr := addr} :=
  ⟨inv.scope,inv.regs,inv.frames,congrArg (fun u : RawState =>
    {u with heap := g,hwStack := stack,stackUsed := used,nextAddr := addr}) inv.same⟩

def Follows (prog : Prog) (env : Verify.Env) (r : RawState) (x z : Verify.Ctx)
    (base post : Out) :=
  ∃ i next, r.expr = .step i next ∧ Verify.step env x i = some z ∧
    SeedX86.step prog base i = .ok post

theorem RunningSeed.popStack {i top frame mem dst next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.popStack i top frame mem dst)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.popStack i top frame mem dst)) next) env tab x) :
    ∃ z shadow t, CheckedAt prog ct a.src ft live next env tab z ∧
      Follows prog env r x z a.cursor a.cursor ∧
      PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t a ft live ssa saved := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,scope⟩ := c.scope.pop (env := env) (z := z) (i := i) (top := top) (frame := frame)
    (mem := mem) (dst := dst) check
  obtain ⟨_,step,rfl⟩ := h.memoryRaw raw eq
  rw [RawMachine.memory,RawMachine.release] at step
  obtain ⟨⟨l,off⟩,_,step⟩ := option_bind_some step
  cases off <;> try cases step
  obtain ⟨_,_,step⟩ := option_bind_some step
  obtain ⟨_,_,step⟩ := option_bind_some step
  obtain ⟨g,free,step⟩ := option_bind_some step
  cases hw : r.hwStack with
  | nil => rw [hw] at step; cases step
  | cons pair rest =>
    obtain ⟨k,charge⟩ := pair
    rw [hw] at step
    obtain ⟨_,gd,step⟩ := option_bind_some step
    have same : k = l := Nat.eq_of_beq_eq_true (passedGuard gd)
    subst k
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    rw [h.bisim.heap] at free
    rw [h.bisim.stack] at hw
    obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
    obtain ⟨stable,img⟩ := b.sim.heap.release free
    have cells := b.cells
    have cover := h.covered
    have occ := h.occupiedAfter stable
    rw [hw] at cells cover occ
    have body : BodyAt rt.zone prog q clean s a (.mem (.popStack i top frame mem dst)) next :=
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
    have link := body.empty (u := a.cursor) rfl rfl
    have rel := (h.bisim.heapUpdate (g := g) (used := r.stackUsed - charge)
      (addr := r.nextAddr) (stack := rest)).atExpr next
    obtain ⟨_,run,post⟩ := h.heapStep (mm := mm) (ps := s.mem.privateSpills) link eq rel
      h.names stable img exec_nil (stable.regs b.regs rfl)
      (fun j n hit => stable.cells cells j n (.tail _ hit))
      (cover.release b.sim.heap.wellFormed free) (fun j n hit => occ j n (.tail _ hit))
    exact ⟨_,_,_,c.next check trace scope,⟨_,_,eq,check,link.emit⟩,run,post⟩

theorem LiveScope.push {env x z n al cell lo hi st len ptr proof top top' frame mem}
    (h : LiveScope x ft live)
    (run : Verify.memory env x (.pushStack n al cell lo hi st len ptr proof top top' frame mem) = some z)
    (agree : ∀ i v, z.val i = some v → ft.valTy i = some v) :
    LiveScope z ft (proof::ptr::len::live) ∧ len ≠ ptr ∧ len ≠ proof ∧ ptr ≠ proof ∧
    ft.valTy len = some (.len 1 (.var lo) (.var hi)) ∧
    ft.valTy ptr = some (.ptr Verify.byte (.cell cell) (.var lo) (.var hi)) ∧
    ft.valTy proof = some (.align cell (.var lo) al) := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨cap,u⟩,taken,run⟩ := option_bind_some run
  cases cap <;> try cases run
  obtain ⟨v,alloc,caps⟩ := option_bind_some run
  obtain ⟨_,_,alloc⟩ := option_bind_some alloc
  obtain ⟨w,fr,vals⟩ := option_bind_some alloc
  obtain ⟨_,_,fold⟩ := option_bind_some vals
  have mid : w.vs = u.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]
  have before : w.vs = x.vs := mid.trans (Verify.Ctx.take_preserves_vs taken)
  have after := GhostScope.bindCaps caps
  change z.vs = v.vs at after
  have scope : LiveScope w ft live := h.rebase (by intro i; unfold Verify.Ctx.val; rw [before])
  have same (i) : z.val i = v.val i := by unfold Verify.Ctx.val; rw [after]
  obtain ⟨new,nd,_,typed,_⟩ := scope.valFold fold (by
    intro i ty get
    exact agree _ _ ((same i).trans get))
  change [len,ptr,proof].Nodup at nd
  rw [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_cons,List.mem_singleton] at nd
  exact ⟨new.rebase same,nd.1.1,nd.1.2,nd.2.1,typed _ (.head _),typed _ (.tail _ (.head _)),
    typed _ (.tail _ (.tail _ (.head _)))⟩

namespace VerifiedSite

private theorem swapScalar {i j : Nat} (o : Out) (ne : i ≠ j) (u v : Rep)
    (su : ∀ w n, u ≠ .vec w n) (sv : ∀ w n, v ≠ .vec w n) :
    (o.bind i u).bind j v = (o.bind j v).bind i u := by
  have update (t : Out) (d : VReg) (r : Rep) (small : ∀ w n, r ≠ .vec w n) :
      t.bind d r = {t with reps := t.reps.setIfInBounds d r} := by
    cases r with
    | vec => exact False.elim (small _ _ rfl)
    | _ => rfl
  rw [update _ _ _ su,update _ _ _ sv,update _ _ _ sv,update _ _ _ su]
  dsimp only
  rw [Array.setIfInBounds_comm _ _ ne]

theorem stackLayout {n al cell lo hi st len ptr proof top top' frame mem endOut}
    (emit : memory prog a.cursor (.pushStack n al cell lo hi st len ptr proof top top' frame mem) =
      .ok endOut)
    (lp : len ≠ ptr) (le : len ≠ proof) (pe : ptr ≠ proof) :
    let base := ((a.cursor.bind len .len).bind ptr (.ptr bytesTy)).bind proof .erased
    SameSlots base endOut ∧ Span a.layout a.src.id a.cursor endOut
      (addressCode len n ptr (.leaDisp .rax .rsp (.ofNat (cellOffset a al)))) := by
  intro base
  rw [memory] at emit
  split at emit
  · dsimp only at emit
    rw [swapScalar _ lp.symm (.ptr bytesTy) .len
          (by intro _ _ h; cases h) (by intro _ _ h; cases h),
        swapScalar _ le.symm .erased .len
          (by intro _ _ h; cases h) (by intro _ _ h; cases h),
        swapScalar _ pe.symm .erased (.ptr bytesTy)
          (by intro _ _ h; cases h) (by intro _ _ h; cases h)] at emit
    cases emit
    have hd := ((Span.bind (final := a.layout) (fid := a.src.id) a.cursor len .len).thenDo
      (Span.bind _ ptr (.ptr bytesTy))).thenDo (Span.bind _ proof .erased)
    have code := hd.thenDo (Span.cell (len := len) (ptr := ptr) (n := n) (off := alignUp a.cursor.cells al))
    exact ⟨⟨rfl,rfl⟩,code.thenDo (Span.empty rfl rfl)⟩
  · cases emit

end VerifiedSite
theorem RunningSeed.pushStack {n al cell lo hi st len ptr proof top top' frame mem next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) next)
    (c : CheckedAt prog ct a.src ft live
      (.step (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    ∃ z post shadow t, CheckedAt prog ct a.src ft (proof::ptr::len::live) next env tab z ∧
      Follows prog env r x z a.cursor post ∧
      Separate post ∧ PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft
        (proof::ptr::len::live) (proof::ptr::len::ssa) saved := by
  obtain ⟨z,check,agree,trace⟩ := c.trace.step_inv
  change Verify.memory env x (.pushStack n al cell lo hi st len ptr proof top top' frame mem) =
    some z at check
  obtain ⟨scope,lp,le,pe,d1,d2,d3⟩ := c.scope.push check (by
    intro i v read
    rw [c.raw,FuncTypes.toRaw_valTy]
    exact agree.values _ _ read)
  have current := c.next check trace scope
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨post,emit,_⟩ := site.splitStep
  have body : BodyAt rt.zone prog q clean s a
      (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  change memory prog a.cursor (.pushStack n al cell lo hi st len ptr proof top top' frame mem) =
    .ok post at emit
  obtain ⟨same,span⟩ := VerifiedSite.stackLayout (a := a) emit lp le pe
  have link := site.link body emit span
  have first := h.names.bind d1
  have second := first.bind d2
  have names := (second.bind d3).same same
  have separate := (((sep.bind h.names.ok len .len).bind first.ok ptr (.ptr bytesTy)).bind
    second.ok proof .erased).same same
  have one := h.names.ok.scalar (h.names.lt d1) .len
    (by intro h; cases h) (by intro _ _ h; cases h)
  have two := first.ok.scalar (first.lt d2) (.ptr bytesTy)
    (by intro h; cases h) (by intro _ _ h; cases h)
  have three := same.update (second.ok.erased (second.lt d3))
  obtain ⟨work,fit,addr,mid,push,run,_⟩ := budget.push _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq
  obtain ⟨u,step,rfl⟩ := h.memoryRaw raw eq
  rw [RawMachine.memory,h.sim.control.sim.program.width,push] at step
  cases step
  obtain ⟨shadow,rel,more⟩ := h.bisim.push push run
  have go := more lim (Nat.le_refl _)
  have active := rel.status.symm.trans run
  let off := cellOffset a al
  change a.layout.work ≤ off at work
  change off + n ≤ a.fn.frameBytes at fit
  change choice.allocAddr = some (s.sp + off) at addr
  unfold RawMachine.push at go
  rw [addr] at go
  dsimp only [Option.getD] at go
  split at go
  · cases go; cases active
  · unfold RawMachine.allocate at go
    cases ha : clean.heap.allocBlock .w64 (s.sp+off) n al true with
    | none => rw [ha] at go; cases go
    | some pair =>
      obtain ⟨l,g⟩ := pair
      rw [ha] at go
      cases go
      have inside : rt.zone.contains (s.sp+off) n :=
        ⟨Nat.le_trans budget.frame.1 (Nat.le_add_right _ _),
         by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left fit _) budget.frame.2⟩
      obtain ⟨stable,img⟩ := b.sim.heap.allocate ha inside (PhysMem.subrange budget.backing.2 fit)
      obtain ⟨_,key,_,get⟩ := RawHeap.alloc_fresh ha
      let v := UInt64.ofNat (s.sp+off)
      let m := setSlot (setSlot s.mem len (UInt64.ofNat n)) ptr v
      have reg : RegAddr g l 0 v := ⟨_,get,rfl⟩
      have regs := stable.regs (m' := s.mem) b.regs rfl
      have ex : Executes mm rt q s (addressCode len n ptr
          (.leaDisp .rax .rsp (.ofNat (cellOffset a al)))) m := by
        apply exec_address len n ptr
        intro t _ sp fetch
        have lea : addDisp (t.gprs.get .rsp).toNat (.ofNat (cellOffset a al)) = v := by
          change UInt64.ofNat (t.sp + off) = v
          rw [sp]
        rw [← lea]
        exact .next (by unfold stepPhys; rw [fetch]; rfl) (.refl _)
      let stack := (clean.heap.nextLoc,rawPaddedStackBytes n al)::clean.hwStack
      have cells : SeedCells g s.sp a.fn.frameBytes stack := by
        intro k charge hit
        rcases List.mem_cons.mp hit with pair | tail
        · have e := congrArg Prod.fst pair
          change k = clean.heap.nextLoc at e
          rw [e,← key]
          exact ⟨_,get,rfl,Nat.le_add_right _ _,by
            change s.sp+off+n ≤ _
            rw [Nat.add_assoc]; exact Nat.add_le_add_left fit _⟩
        · exact stable.cells b.cells k charge tail
      have occ : ∀ k j, (k,j) ∈ stack → ∀ block, g.getBlock k = some block →
          s.sp + a.layout.work ≤ block.baseAddr := by
        intro k j hit
        rcases List.mem_cons.mp hit with pair | tail
        · have e := congrArg Prod.fst pair
          change k = clean.heap.nextLoc at e
          rw [e,← key,get]
          intro block hit
          cases hit
          exact Nat.add_le_add_left work _
        · exact h.occupiedAfter stable _ _ tail
      obtain ⟨t,run,ok⟩ := h.heapStep (mm := mm) (ps := m.privateSpills) link eq
        (rel.atExpr next) names stable img ex
        (((regs.word one (UInt64.ofNat n)).ptr two reg).erase three) cells
        (h.covered.reserve ha) occ
      exact ⟨_,_,_,t,current,⟨_,_,eq,check,link.emit⟩,separate,run,ok⟩

theorem RunningSeed.nextExpr {i next}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step i next) : y.expr = next := by
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  cases i <;> obtain ⟨_,_,done⟩ := option_bind_some go <;> cases done <;> rfl

namespace SeedX86

namespace ScopeExt
variable {src dst a b : Scope}

theorem refl (src : Scope) : ScopeExt src src := ⟨rfl,rfl,fun _ _ h => h⟩

theorem trans (x : ScopeExt src a) (y : ScopeExt a dst) : ScopeExt src dst :=
  ⟨y.cc.trans x.cc,y.head.trans x.head,fun i v h => y.lookup i v (x.lookup i v h)⟩

theorem cons (x : ScopeExt src dst) (j l ps) :
    ScopeExt {src with joins := (j,l,ps)::src.joins} {dst with joins := (j,l,ps)::dst.joins} := by
  refine ⟨x.cc,x.head,?_⟩
  intro i v h
  dsimp only at h ⊢
  rw [List.lookup_cons] at h ⊢
  split at h
  · exact h
  · exact x.lookup _ _ h

theorem add (x : ScopeExt src dst) {j} (fresh : src.joins.lookup j = none) (l ps) :
    ScopeExt src {dst with joins := (j,l,ps)::dst.joins} := by
  refine ⟨x.cc,x.head,?_⟩
  intro i v h
  dsimp only
  rw [List.lookup_cons]
  split
  · rename_i eq
    have same := Nat.eq_of_beq_eq_true eq
    subst i
    rw [fresh] at h; cases h
  · exact x.lookup _ _ h

private def arms (p : Prog) (es : List Expr) :=
  ∀ {src dst : Scope} {o u c l k}, ScopeExt src dst →
    lowerArms p src o c l k es = .ok u → lowerArms p dst o c l k es = .ok u

theorem weaken {o u : Out} {e : Expr} (ext : ScopeExt src dst)
    (run : lower prog src o e = .ok u) : lower prog dst o e = .ok u := by
  induction e using Expr.rec (motive_2 := arms prog) generalizing o u src dst with
  | step _ _ ih | call _ _ _ _ _ _ _ _ ih =>
    rw [lower] at run ⊢
    dsimp only [Bind.bind,Except.bind] at run ⊢
    split at run
    · cases run
    · exact ih ext run
  | threadJoin | exit | trap | tailCall => rw [lower] at run ⊢; exact run
  | jp j ps _ _ _ _ body cont =>
    rw [lower] at run ⊢
    dsimp only [Bind.bind,Except.bind] at run ⊢
    split at run
    · cases run
    · rename_i first
      rw [cont (ext.cons j _ ps) first]
      exact body ext run
  | loop _ _ _ ps _ _ _ ih =>
    rw [lower] at run ⊢
    dsimp only [Bind.bind,Except.bind] at run ⊢
    split at run
    · cases run
    · exact ih (src := {src with head := some (o.labels.size,ps)}) ⟨ext.cc,rfl,ext.lookup⟩ run
  | branch c es ih =>
    rw [lower] at run ⊢
    dsimp only [Bind.bind,Except.bind] at run ⊢
    split at run
    · cases run
    · rename_i nz
      rw [ite_eq_right nz]
      split at run
      · cases run
      · exact ih ext run
  | jmp =>
    rw [lower] at run ⊢
    split at run
    · rename_i lookup
      rw [ext.lookup _ _ lookup]
      exact run
    · cases run
  | contLoop => rw [lower] at run ⊢; rw [ext.head]; exact run
  | ret => rw [lower] at run ⊢; rw [ext.cc]; exact run
  | nil => intro _ _ _ _ _ _ _ _ ok; rw [lowerArms] at ok ⊢; exact ok
  | cons _ _ ih tail =>
    intro src dst o u c l k ext run
    rw [lowerArms] at run ⊢
    dsimp only [Bind.bind,Except.bind] at run ⊢
    split at run
    · cases run
    · split at run
      · cases run
      · rename_i first
        rw [ih ext first]
        exact tail ext run

end ScopeExt
end SeedX86

theorem VerifiedSite.weaken {ctx e} (site : VerifiedSite prog a e) (ext : ScopeExt a.ctx ctx) :
    VerifiedSite prog (a.withScope ctx a.cursor) e := by
  obtain ⟨stop,run,rest⟩ := site.region
  exact ⟨site.start,stop,ext.weaken run,rest⟩

theorem SeedSite.headOk.weaken {src dst head}
    (h : a.headOk prog src head) (ext : ScopeExt src dst) : a.headOk prog dst head := by
  cases head with
  | none => exact ext.head.trans h
  | some pair =>
    cases pair
    obtain ⟨l,ps,o,look,keys,label,u,fn,run,code⟩ := h
    exact ⟨l,ps,o,ext.head.trans look,keys,label,u,fn,ext.weaken run,code⟩

namespace SeedX86.Linkage

theorem patchNames (out : Out) (fid) (p : Patch) : Named (out.resolvePatch fid p) := by
  cases p <;> try exact True.intro
  rename_i off wr
  cases wr <;> exact True.intro

theorem namedAt {f fn out} (done : finish f out = .ok fn) (ok : CodeNames out.code)
    (op) (mem : op ∈ fn.instrs) : Named op := by
  obtain ⟨j,get⟩ := List.getElem?_of_mem mem
  have bound := (List.getElem?_eq_some_iff.mp get).1
  rw [(finish_info done).2] at bound
  rw [(finish_code done).2.2 _ bound,Out.patched] at get
  have keep (ps : List (Nat × Patch)) (old : Option PhysInstr)
      (names : ∀ i, old = some i → Named i)
      (hit : ps.foldl (fun prev e => if e.1 = j then some (out.resolvePatch f.id e.2)
        else prev) old = some op) : Named op := by
    induction ps generalizing old with
    | nil => exact names _ hit
    | cons hd tl ih =>
      rw [List.foldl_cons] at hit
      refine ih _ ?_ hit
      intro i eq
      split at eq
      · cases eq; exact patchNames _ _ _
      · exact names _ eq
  exact keep _ _ (ok j) get

theorem compiled {f fn o final} (closed : prog.externs = []) (c : Compiled prog f fn o final) :
    CodeNames final.code ∧ Aligned final.align = true ∧ Separate final ∧
    final.incomingBytes = incomingSize f ∧ o.work ≤ final.work := by
  have entry := ((Emission.patch (initial f) .enter).trans
    (Emission.ports _ f.paramVals)).trans (Emission.entry c.entry)
  have body := Emission.lower closed c.body
  have slots := entry.slots (initial_ok _) (Separate.init _)
  have ok : RepsOk o ∧ Separate o := (Emission.slotsOfSame
    (o := {o with incomingBytes := (((initial f).patch .enter).ports f.paramVals).incomingBytes}) (b := o) ⟨rfl,rfl⟩ slots.1 slots.2)
  have size : o.incomingBytes = incomingSize f := by
    have e := c.entry
    cases e
    rfl
  exact ⟨body.symbols (entry.symbols (by intro i op hit; cases hit)),
    body.aligned (entry.aligned (show Aligned 16 = true by decide)),
    (body.slots ok.1 ok.2).2,body.incoming.trans size,body.work⟩

theorem validAlign {f fn o final} (closed : prog.externs = []) (c : Compiled prog f fn o final) :
    (fn.maxAlign < 2^64 && (fn.maxAlign &&& (fn.maxAlign - 1)) == 0) = true := by
  rw [(finish_code c.done).2.1]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,(Bool.and_eq_true_iff.mp (compiled closed c).2.1).2⟩
  have ok := c.done
  unfold finish at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  have pass {P : Prop} [Decidable P] {err : String} {x y : PhysFunc}
      (eq : (if P then Except.error err else Except.ok x) = .ok y) : ¬ P := by
    intro bad
    rw [ite_eq_left bad] at eq
    cases eq
  have small := pass ok
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at small
  have inc (i n : Nat) : 2^i < 2^(i+n+1) := by
    have step (k : Nat) : 2^k < 2^(k+1) := by
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    induction n with
    | zero => exact step _
    | succ n ih => exact Nat.lt_trans ih (step _)
  exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt (not_or.mp small).2) (inc 31 32)

end SeedX86.Linkage

namespace SeedX86.Linkage

def Declared (es : List PhysExtern) : Prop :=
  ∀ d ∈ es, d = ⟨d.id,runtimeName d.id,.sysv⟩

private theorem present {es : List PhysExtern} {id : Nat}
    (seen : es.any (fun e => e.id == id) = true) :
    ∃ e ∈ es, (e.id == id) = true := by
  induction es with
  | nil => cases seen
  | cons d es ih =>
    rw [List.any_cons,Bool.or_eq_true] at seen
    rcases seen with hit|rest
    · exact ⟨_,.head _,hit⟩
    · obtain ⟨e,mem,key⟩ := ih rest
      exact ⟨e,.tail _ mem,key⟩

def Declares (es : List PhysExtern) (op : PhysInstr) (ds : List PhysExtern) : Prop :=
  Declared ds ∧ (∀ d ∈ es, d ∈ ds) ∧
    ∀ id text, op = .callExtern id text → PhysExtern.mk id text .sysv ∈ ds

theorem single {es op} (ok : Declared es) (name : Named op) :
    Declared (declare es op) ∧ (∀ d ∈ es, d ∈ declare es op) ∧
    ∀ id text, op = .callExtern id text → PhysExtern.mk id text .sysv ∈ declare es op := by
  change Declares es op (declare es op)
  unfold declare
  split
  · rename_i id text
    change text = runtimeName id at name
    subst text
    split
    · rename_i existsId
      refine ⟨ok,fun _ h => h,?_⟩
      intro k text eq
      cases eq
      obtain ⟨d,mem,hit⟩ := present existsId
      have same := ok d mem
      rw [Nat.eq_of_beq_eq_true hit] at same
      exact same ▸ mem
    · refine ⟨?_,fun _ h => List.mem_append.mpr (.inl h),?_⟩
      · intro d hit
        rcases List.mem_append.mp hit with old|here
        · exact ok d old
        · rw [List.mem_singleton.mp here]
      · intro k text eq
        cases eq
        exact List.mem_append.mpr (.inr (.head _))
  · rename_i no
    exact ⟨ok,fun _ h => h,fun _ _ h => False.elim (no _ _ h)⟩

theorem sequence {es} {ops : List PhysInstr} (ok : Declared es) (names : ∀ i ∈ ops, Named i) :
    Declared (ops.foldl declare es) ∧ (∀ d ∈ es, d ∈ ops.foldl declare es) ∧
    ∀ id text, PhysInstr.callExtern id text ∈ ops →
      PhysExtern.mk id text .sysv ∈ ops.foldl declare es := by
  induction ops generalizing es with
  | nil => exact ⟨ok,fun _ h => h,fun _ _ h => nomatch h⟩
  | cons op ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp names
    obtain ⟨one,kept,seen⟩ := single ok head
    obtain ⟨more,next,found⟩ := ih one tail
    refine ⟨more,fun _ h => next _ (kept _ h),?_⟩
    intro id text hit
    rcases List.mem_cons.mp hit with here|rest
    · exact next _ (seen id text here.symm)
    · exact found _ _ rest

def externs (fs : List PhysFunc) (es : List PhysExtern) :=
  fs.foldl (fun ds f => f.instrs.foldl declare ds) es

theorem table {es fs} (ok : Declared es) (names : ∀ f ∈ fs, ∀ i ∈ PhysFunc.instrs f, Named i) :
    Declared (externs fs es) ∧ (∀ d ∈ es, d ∈ externs fs es) ∧
    ∀ f ∈ fs, ∀ id text, PhysInstr.callExtern id text ∈ f.instrs →
      PhysExtern.mk id text .sysv ∈ externs fs es := by
  induction fs generalizing es with
  | nil => exact ⟨ok,fun _ h => h,fun _ h => nomatch h⟩
  | cons fn fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp names
    obtain ⟨one,kept,seen⟩ := sequence ok head
    obtain ⟨more,next,found⟩ := ih one tail
    refine ⟨more,fun _ h => next _ (kept _ h),?_⟩
    intro f mem id text hit
    rcases List.mem_cons.mp mem with rfl|rest
    · exact next _ (seen _ _ hit)
    · exact found _ rest _ _ hit

theorem find {es id text} (ok : Declared es) (mem : PhysExtern.mk id text .sysv ∈ es) :
    (es.find? fun e => e.id == id && decide (e.name = text)) = some ⟨id,text,.sysv⟩ := by
  induction es with
  | nil => cases mem
  | cons a es ih =>
    rw [List.find?_cons]
    split
    · rename_i hit
      obtain ⟨key,name⟩ := Bool.and_eq_true_iff.mp hit
      have eq := ok _ (.head _)
      have conv := congrArg PhysExtern.cc eq
      cases a
      dsimp only at key name conv
      rw [Nat.eq_of_beq_eq_true key,of_decide_eq_true name,conv]
    · rename_i miss
      rcases List.mem_cons.mp mem with h|m
      · subst a
        exact False.elim (Bool.noConfusion (miss.symm.trans (Bool.and_eq_true_iff.mpr ⟨nat_beq_self _,decide_eq_true rfl⟩)))
      · exact ih (fun _ h => ok _ (.tail _ h)) m

end SeedX86.Linkage
namespace SeedX86.Linkage

private theorem mapFunctions {α β : Type} (f : α → Except String β) (a : α) (as : List α) :
    (a::as).mapM f = (do let b ← f a; let bs ← as.mapM f; pure (b::bs)) := by
  have aux (xs : List α) (ys : List β) :
      List.mapM.loop f xs ys = (do let bs ← xs.mapM f; pure (ys.reverse ++ bs)) := by
    induction xs generalizing ys with
    | nil => exact congrArg Except.ok (List.append_nil _).symm
    | cons x xs ih =>
      unfold List.mapM
      rw [List.mapM.loop,List.mapM.loop]
      cases f x with
      | error => rfl
      | ok v =>
        dsimp only [Bind.bind,Except.bind]
        rw [ih,ih [v]]
        dsimp only [Bind.bind,Except.bind,pure,Except.pure]
        cases xs.mapM f with
        | error => rfl
        | ok bs => dsimp only; rw [List.reverse_cons,List.append_assoc]; rfl
  change List.mapM.loop f (a::as) [] = _
  rw [List.mapM.loop]
  cases f a with
  | error => rfl
  | ok v => exact aux as [v]

theorem functions {fs : List Func} {target : List PhysFunc} (closed : prog.externs = [])
    (built : fs.mapM (function prog) = .ok target) :
    ∀ f ∈ target, ∀ i ∈ f.instrs, Named i := by
  induction fs generalizing target with
  | nil => cases built; intro _ h; cases h
  | cons f fs ih =>
    rw [mapFunctions] at built
    dsimp only [Bind.bind,Except.bind,pure,Except.pure] at built
    split at built
    · cases built
    · rename_i run
      split at built
      · cases built
      · rename_i more
        cases built
        obtain ⟨_,_,c⟩ := function_layout run
        exact List.forall_mem_cons.mpr ⟨namedAt c.done (compiled closed c).1,ih more⟩

end SeedX86.Linkage

theorem SeedProgram.runtime {id name} (program : SeedProgram prog q)
    (fn : PhysFunc) (mem : fn ∈ q.funcs) (call : PhysInstr.callExtern id name ∈ fn.instrs) :
    RuntimeDecl q id name := by
  have run := program.lowered
  have closed := program.closed
  clear program
  unfold lowerSeedX86 at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at run
  split at run
  · cases run
  · rename_i fs built
    cases run
    have facts := Linkage.table (es := []) (fun _ h => nomatch h) (Linkage.functions closed built)
    unfold RuntimeDecl
    dsimp only
    rw [closed]
    exact Linkage.find facts.1 (facts.2.2 _ mem _ _ call)

theorem SeedProgram.runtimeAt {id name xs} (program : SeedProgram prog q)
    (code : AtCode q s xs) (call : PhysInstr.callExtern id name ∈ xs) :
    RuntimeDecl q id name := by
  obtain ⟨fn,lookup,atFn⟩ := code
  obtain ⟨i,get⟩ := List.getElem?_of_mem call
  exact program.runtime fn (List.mem_of_find?_eq_some lookup)
    (List.mem_of_getElem? (atFn i _ get))

theorem RunningSeed.exit {env tab x i cap}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .exit i cap)
    (c : CheckedAt prog ct a.src ft live (.exit i cap) env tab x)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    Finishes prog q types mm rt lim choice r s := by
  obtain ⟨_,check⟩ := c.check
  rw [Verify.verifyExpr] at check
  obtain ⟨_,gd,_⟩ := option_bind_some check
  have typ : x.val i = some env.word := of_decide_eq_true (passedGuard gd)
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨v,read,_⟩ := option_bind_some go
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have code := site.terminalCode b (by rw [lower])
    (Span.add a.cursor [.loadPrivateSpill i .rdi,runtime prog 3 "rt_exit"])
  rw [runtime_closed b.sim.program.closed] at code
  exact h.bisim.finishExit h.sim eq (c.scope.mem typ) read
    (b.sim.program.runtimeAt code (.tail _ (.head _))) budget.aligned

theorem RunningSeed.positiveFree {i base mem next l b}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.mem (.freeCell i base mem)) next)
    (ptr : RawMachine.ptr r i = some (l,0))
    (get : r.heap.getBlock l = some b) : 0 < b.size := by
  obtain ⟨t,_,_,_,_,act,rfl,_⟩ := h.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,edge,_⟩ := tr.step_inv
  obtain ⟨_,_,_,_,_,go,rel,_⟩ := SoundnessMemPack.freeCell (r := i) (base := base)
    (mem := mem) (SoundnessBranch.context act) edge
  have go := go lim choice.toSolo
  rw [Conc.memory,Conc.free] at go
  change t.ptr i = some (l,0) at ptr
  rw [ptr] at go
  obtain ⟨_,hit,go⟩ := option_bind_some go
  cases hit
  obtain ⟨_,_,go⟩ := option_bind_some go
  obtain ⟨_,_,go⟩ := option_bind_some go
  obtain ⟨_,_,go⟩ := option_bind_some go
  cases go
  rw [Option.some.inj (get.symm.trans rel.block)]
  exact rel.size

theorem SeedHeap.startWord {m z l b}
    (img : SeedHeap clean.heap m z) (get : clean.heap.getBlock l = some b)
    (pos : 0 < b.size) :
    clean.heap.ptrWord .w64 l 0 = some (UInt64.ofNat (b.baseAddr + 0)) := by
  have bounds {xs} (wf : ViewHeap.valid .w64 clean.heap.nextLoc xs) (hit : b ∈ xs) :
      0 < b.baseAddr ∧ b.baseAddr + b.size < WordWidth.w64.maxAddr := by
    induction xs with
    | nil => cases hit
    | cons hd tl ih =>
      obtain ⟨_,_,test,_,_,rest⟩ := (ViewHeap.valid_cons).mp wf
      rcases List.mem_cons.mp hit with rfl|mem
      · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at test
        exact ⟨of_decide_eq_true test.1.1.2,of_decide_eq_true test.2⟩
      · exact ih rest mem
  obtain ⟨low,high⟩ := bounds img.wellFormed (ViewHeap.located get).2
  rw [RawHeap.ptrWord,get]
  dsimp only [Bind.bind,Option.bind]
  have ok := Nat.lt_trans (Nat.add_lt_add_left pos b.baseAddr) high
  rw [decide_eq_true pos,decide_eq_true low,decide_eq_true ok]
  rfl

theorem StackCovered.free {heap g stack fs l} (h : StackCovered heap stack fs)
    (wf : heap.wellFormed .w64 = true) (free : heap.freeBlock l = some g) :
    StackCovered g stack fs := by
  obtain ⟨_,_,⟨_,atKey,other,_⟩⟩ := ViewHeap.free_edit wf free
  intro k b get alive st
  cases Nat.decEq k l with
  | isTrue eq =>
    rw [eq,atKey] at get
    cases get; cases alive
  | isFalse ne =>
    rw [other k ne] at get
    exact h k b get alive st

theorem LiveScope.free {env x z i base mem}
    (h : LiveScope x ft live)
    (run : Verify.memory env x (.freeCell i base mem) = some z) :
    i ∈ live ∧ LiveScope z ft live := by
  obtain ⟨⟨cap,u⟩,taken,run⟩ := option_bind_some run
  cases cap <;> try cases run
  obtain ⟨_,gd,use⟩ := option_bind_some run
  have same := Verify.Ctx.take_preserves_vs taken
  have scope : LiveScope u ft live := h.rebase (by intro j; unfold Verify.Ctx.val; rw [same])
  have endEq := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp use)
  exact ⟨scope.mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).1),
    scope.rebase (by intro j; unfold Verify.Ctx.val; rw [endEq])⟩

theorem RunningSeed.freeCell {i base mem next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.freeCell i base mem)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.freeCell i base mem)) next) env tab x) :
    let out := a.cursor.add [.loadPrivateSpill i .rdi,.callExtern 1 "rt_free_cell"]
    ∃ z shadow t, CheckedAt prog ct a.src ft live next env tab z ∧
      Follows prog env r x z a.cursor out ∧
      PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx out) ft live ssa saved := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨hx,scope⟩ := c.scope.free (env := env) (z := z) (i := i) (base := base) (mem := mem) check
  obtain ⟨_,step,rfl⟩ := h.memoryRaw raw eq
  rw [RawMachine.memory,RawMachine.release] at step
  obtain ⟨⟨l,off⟩,ptr,step⟩ := option_bind_some step
  cases off <;> try cases step
  obtain ⟨block,get,step⟩ := option_bind_some step
  obtain ⟨_,_,step⟩ := option_bind_some step
  obtain ⟨g,free,step⟩ := option_bind_some step
  cases step
  have pos := h.positiveFree wf solo budget eq ptr get
  rw [h.bisim.heap] at free get
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.mem (.freeCell i base mem)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  let ops := [PhysInstr.loadPrivateSpill i .rdi,PhysInstr.callExtern 1 "rt_free_cell"]
  have emit : SeedX86.step prog a.cursor (.mem (.freeCell i base mem)) = .ok (a.cursor.add ops) := by
    rw [SeedX86.step,SeedX86.memory,runtime_closed b.sim.program.closed]
    rfl
  have link := site.link body emit (Span.add _ ops)
  have decl := b.sim.program.runtimeAt link.code (id := 1) (name := "rt_free_cell") (.tail _ (.head _))
  let t := s.advance.setGpr .rdi (UInt64.ofNat (block.baseAddr + 0))
  let resume := {t.advance with flagsValid := false}
  have word := b.sim.heap.startWord get pos
  obtain ⟨img,invoke⟩ := rt.free (s := resume) b.sim.heap word free
  have stable := (b.sim.heap.release free).1
  have run : Executes mm rt q s ops s.mem := by
    intro code
    have mid := code.tail (t := t) rfl
    have rd := read_ptr b.regs ((h.bisim.ptr hx).trans ptr) get
    exact ⟨_,(step_loadPrivateSpill code.head rd).trans
      (.external (step_runtime decl budget.aligned mid.head) invoke (.refl _)),rfl,rfl,rfl,rfl,rfl,rfl⟩
  have bis : RegBisim live ssa saved {r with heap := g} {clean with heap := g} :=
    ⟨h.bisim.scope,h.bisim.regs,h.bisim.frames,
      congrArg (fun u : RawState => {u with heap := g}) h.bisim.same⟩
  obtain ⟨_,exec,post⟩ := h.heapStep (ps := s.mem.privateSpills) link eq (bis.atExpr next)
    (h.names.same (SameSlots.add _ ops)) stable img run (stable.regs b.regs rfl)
    (stable.cells b.cells) (h.covered.free b.sim.heap.wellFormed free) (h.occupiedAfter stable)
  exact ⟨_,_,_,c.next check trace scope,⟨_,_,eq,check,link.emit⟩,exec,post⟩

namespace Lexical
open Verify

theorem complete {x y : Ctx} {t vs cs w} (run : Verify.complete x t vs cs w = some y) :
    y.vs = x.vs ∧ x.args vs (t.vs.map w.substVal) = true := by
  obtain ⟨_,edge,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,gd,run⟩ := option_bind_some edge
  obtain ⟨_,_,use⟩ := option_bind_some run
  exact ⟨GhostScope.useCaps use,(Bool.and_eq_true_iff.mp (passedGuard gd)).2⟩

theorem bindScope {env x ps cs q tc tp y}
    (bind : bindPorts env x ps cs q tc tp = some y) :
    y.joins = x.joins ∧ y.loop = x.loop := by
  have fold {z y : Ctx} {α : Type} {xs : List α} {op : Ctx → α → Option Ctx}
      (step : ∀ a b v, op a v = some b → b.joins = a.joins ∧ b.loop = a.loop)
      (run : xs.foldlM op z = some y) : y.joins = z.joins ∧ y.loop = z.loop := by
    induction xs generalizing z with
    | nil => cases run; exact ⟨rfl,rfl⟩
    | cons hd tl ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨_,go,rest⟩ := option_bind_some run
      have h := step _ _ _ go
      exact ⟨(ih rest).1.trans h.1,(ih rest).2.trans h.2⟩
  obtain ⟨_,fresh,rest⟩ := option_bind_some bind
  obtain ⟨_,_,fresh⟩ := option_bind_some fresh
  obtain ⟨_,_,fresh⟩ := option_bind_some fresh
  cases fresh
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨_,vs,cs⟩ := option_bind_some rest
  have h := fold (by
    rintro a b ⟨i,v⟩ run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact ⟨rfl,rfl⟩) vs
  have k := fold (by
    rintro a b ⟨i,c⟩ run
    obtain ⟨_,_,run⟩ := option_bind_some run
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := option_bind_some run
      cases run; exact ⟨rfl,rfl⟩
    · cases run; exact ⟨rfl,rfl⟩) cs
  exact ⟨k.1.trans h.1,k.2.trans h.2⟩

end Lexical

theorem rawJump_fields {v body args}
    (jump : RawMachine.jump r (v,body) args = some y) :
    y.expr = body ∧ y.loopTarget = r.loopTarget ∧ y.joins = r.joins ∧
    y.joinLoops = r.joinLoops := by
  obtain ⟨_,_,bind⟩ := option_bind_some jump
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  cases bind
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem RunningSeed.contLoop {env tab x args caps w ps body outer names dst l z}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .contLoop args caps w)
    (c : CheckedAt prog ct a.src ft live (.contLoop args caps w) env tab x)
    (sep : Separate a.cursor)
    (loop : LoopAt prog ct ft env tab a x r.loopTarget live ssa ps body outer names dst l z) :
    let bound := (ps.map Prod.fst).reverse ++ outer
    ∃ shadow t, PhysExec q mm rt s (.running t) ∧ y.expr = body ∧
      y.joins = r.joins ∧ y.joinLoops = r.joinLoops ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx dst) ft bound names saved ∧
      LoopAt prog ct ft env tab (a.withScope a.ctx dst) z y.loopTarget bound names ps body
        outer names dst l z := by
  intro bound
  obtain ⟨_,check⟩ := c.check
  rw [Verify.verifyExpr] at check
  obtain ⟨port,hit,done⟩ := option_bind_some check
  obtain ⟨_,old,typesEq⟩ := loop.port
  cases hit.symm.trans old
  have ok := (Lexical.complete done).2
  rw [typesEq] at ok
  have change := Edge.scopeChange h.names c.scope h.bisim.scope sep loop.known loop.typed ok
    loop.distinct loop.available (loop.valid.size.trans h.names.size.symm) loop.same
  have head : r.loopTarget = clean.loopTarget := by
    have e := congrArg RawState.loopTarget h.bisim.same
    exact e
  have labels := h.sim.control.labels
  rw [← head] at labels
  obtain ⟨shadow,t,exec,_,next⟩ := h.jump raw (caps := caps) (wit := w)
    (ctx := a.ctx) (.inr ⟨eq,loop.headEq,rfl,loop.atHead⟩) change rfl loop.label
    loop.site labels loop.scope loop.valid loop.work
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  rw [loop.headEq] at go
  have fields := rawJump_fields (r := r) (args := args) (v := ps.map Prod.fst)
    (body := body) (y := y) go
  exact ⟨shadow,t,exec,fields.1,fields.2.2.1,fields.2.2.2,next,
    ⟨fields.2.1.trans loop.headEq,loop.restored,loop.restored,loop.atHead,loop.label,
      loop.site,loop.work,loop.check,loop.distinct,loop.typed,fun _ m => List.mem_append.mpr (.inr m),
      fun i m => loop.scope i (List.mem_append.mpr (.inl (List.mem_reverse.mpr m))),
      fun _ _ => rfl,loop.valid,loop.scope,loop.separate⟩⟩

def InstrProgress (prog : Prog) (q : PhysProg) (types : RawProgTypes) (ct : ProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (s : PhysState) (a : SeedSite)
    (ft : RawFuncTypes) (saved : List (List VReg)) (env : Verify.Env) (tab : FuncTypes)
    (r : RawState) (x : Verify.Ctx) (y : RawState) : Prop :=
  ∃ z post shadow t bound names, Follows prog env r x z a.cursor post ∧
    CheckedAt prog ct a.src ft bound y.expr env tab z ∧
    Separate post ∧ PhysExec q mm rt s (.running t) ∧
    RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft bound names saved

theorem RunningSeed.writeWord {op next env x tab z d ty v xs}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (bind : x.bindV d ty = some z)
    (small : valRep ty ≠ .erased) (scalar : ∀ w n, valRep ty ≠ .vec w n)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok ((a.cursor.bind d (valRep ty)).add xs))
    (exec : Executes mm rt q s xs (setSlot s.mem d v)) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x
      {RawMachine.put r d (.word v) with expr := next} := by
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have typ : ft.valTy d = some ty := by
    rw [c.raw,FuncTypes.toRaw_valTy]
    exact trace.agrees.values _ _ (Verify.Ctx.bindV_val_same bind)
  have same := SameSlots.add (a.cursor.bind d (valRep ty)) xs
  have slot := same.update (h.names.ok.scalar (h.names.lt typ) _ small scalar)
  have link := site.link body emit ((Span.bind _ _ _).thenDo (Span.add _ xs))
  obtain ⟨_,run,post⟩ := h.privateStep link eq ((h.bisim.put d (.word v)).atExpr next)
    ((h.names.bind typ).same same) exec (b.regs.word slot v)
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace (c.scope.bind bind typ),
    (sep.bind h.names.ok _ _).same same,run,post⟩

inductive LengthOp : MemOp → Prop where
  | one {d i} : LengthOp (.oneLen d i)
  | zero {d n i hi} : LengthOp (.zeroLen d n i hi)
  | join {d i j} : LengthOp (.lenJoin d i j)
  | bytes {d n i} : LengthOp (.lenBytes d n i)

theorem RunningSeed.lengthOp {op next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (kind : LengthOp op) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨mid,go,rfl⟩ := h.memoryRaw raw eq
  have inv := check
  change Verify.memory env x op = some z at inv
  cases kind with
  | @one d i =>
    obtain ⟨ty,_,inv⟩ := option_bind_some inv
    cases ty <;> try cases inv
    cases go
    exact h.writeWord eq c sep check trace inv (by intro h; cases h)
      (by intro _ _ h; cases h) rfl (exec_const 1 d)
  | @zero d n i hi =>
    obtain ⟨_,_,inv⟩ := option_bind_some inv
    obtain ⟨ty,_,inv⟩ := option_bind_some inv
    cases go
    cases ty <;> try cases inv
    all_goals
      exact h.writeWord eq c sep check trace inv (by intro h; cases h)
        (by intro _ _ h; cases h) rfl (exec_const 0 d)
  | @join d i j =>
    obtain ⟨ty,ti,inv⟩ := option_bind_some inv
    cases ty <;> try cases inv
    obtain ⟨ty,tj,inv⟩ := option_bind_some inv
    cases ty <;> try cases inv
    obtain ⟨_,_,bind⟩ := option_bind_some inv
    obtain ⟨v,hv,go⟩ := option_bind_some go
    obtain ⟨w,hw,go⟩ := option_bind_some go
    cases go
    have rd := read_word h.sim.control.regs ((h.bisim.word (c.scope.mem ti)).trans hv)
    have rd' := read_word h.sim.control.regs ((h.bisim.word (c.scope.mem tj)).trans hw)
    have run := exec_alu (q := q) (mm := mm) (rt := rt) (s := s) rd rd' d .add .u64
    rw [word_add] at run
    exact h.writeWord eq c sep check trace bind (by intro h; cases h)
      (by intro _ _ h; cases h) rfl run
  | @bytes d n i =>
    obtain ⟨ty,ti,inv⟩ := option_bind_some inv
    cases ty <;> try cases inv
    obtain ⟨_,_,bind⟩ := option_bind_some inv
    obtain ⟨v,hv,go⟩ := option_bind_some go
    cases go
    have rd := read_word h.sim.control.regs ((h.bisim.word (c.scope.mem ti)).trans hv)
    exact h.writeWord eq c sep check trace bind (by intro h; cases h)
      (by intro _ _ h; cases h) rfl (exec_scale rd n d)

theorem codeMember {fid addr : Nat} {xs : List (Nat × Nat)}
    (get : xs.lookup fid = some addr) : (fid,addr) ∈ xs := by
  induction xs with
  | nil => cases get
  | cons p xs ih =>
    obtain ⟨i,a⟩ := p
    rw [List.lookup_cons] at get
    split at get
    · rename_i eq
      cases Nat.eq_of_beq_eq_true eq
      cases get
      exact .head _
    · exact .tail _ (ih get)

theorem RunningSeed.mkFnPtr {d fid sid next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.mkFnPtr d fid sid)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.mkFnPtr d fid sid)) next) env tab x)
    (sep : Separate a.cursor) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨_,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,_,test⟩ := option_bind_some check
  obtain ⟨_,_,bind⟩ := option_bind_some test
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨addr,get,go⟩ := option_bind_some go
  cases go
  rw [h.bisim.heap] at get
  have sim := h.sim.control.sim
  have bound : addr < 2^64 := Nat.lt_of_lt_of_le (sim.addresses.bounds _ (codeMember get)).2 prog.wordWidth.maxAddr_le_u64
  refine h.writeWord (v := UInt64.ofNat addr)
    (xs := [.leaRipFn .rax fid,.storePrivateSpill d .rax]) eq c sep check trace bind
    (by intro h; cases h) (by intro _ _ h; cases h) rfl ?_
  intro code
  let t := s.advance.setGpr .rax (UInt64.ofNat addr)
  have first : PhysExec q mm rt s (.running t) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [code.head]
    change (((s.mem.code.find? fun x => x.1 == (fid,0)).map Prod.snd).bind fun n =>
      (guard (n < 2^64) : Option Unit).bind fun _ =>
        some (PhysStep.next (s.advance.setGpr .rax (UInt64.ofNat n)))) = _
    rw [sim.heap.code _ _ get, Option.bind_some]
    rw [show (guard (addr < 2^64) : Option Unit) = some () from ite_eq_left bound]
    rfl
  exact ⟨_,first.trans (step_storePrivateSpill (code.tail rfl).head),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem RunningSeed.aliasMem {op next env x tab z d i val src owner lo hi ty}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (bind : x.bindV d ty = some z) (read : r.regs.find? i = some val)
    (ptr : x.val i = some (.ptr src owner lo hi))
    (small : valRep ty ≠ .erased) (scalar : ∀ w n, valRep ty ≠ .vec w n)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok (a.cursor.alias i d (valRep ty))) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x
      {RawMachine.put r d val with expr := next} := by
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have typed : ft.valTy d = some ty := by
    rw [c.raw,FuncTypes.toRaw_valTy]
    exact trace.agrees.values _ _ (Verify.Ctx.bindV_val_same bind)
  have mem := c.scope.mem ptr
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ mem) (c.scope.agrees _ _ ptr)
  obtain ⟨_,span,layout⟩ := h.names.ok.alias (final := a.layout) (fid := a.src.id)
    (x := i) (h.names.lt typed) (valRep ty) (.inr ⟨by rw [Out.words,rep]; rfl,small,scalar⟩)
  have link := site.link body emit span
  obtain ⟨_,exec,regs⟩ := aliasFragment (s := s) (mm := mm) (rt := rt) (q := q)
    b.regs ((h.bisim.regs.agree i mem).trans read) layout
  obtain ⟨_,run,ok⟩ := h.privateStep link eq ((h.bisim.put d val).atExpr next)
    ((h.names.bind typed).same .alias) exec regs
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace (c.scope.bind bind typed),
    (sep.bind h.names.ok _ _).same .alias,run,ok⟩

theorem RunningSeed.ptrJoin {d i j next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.ptrJoin d i j)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.ptrJoin d i j)) next) env tab x)
    (sep : Separate a.cursor) : InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨_,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨ty,ptr,more⟩ := option_bind_some check
  cases ty <;> try cases more
  rename_i src owner lo mid
  cases owner <;> try cases more
  obtain ⟨ty,_,more⟩ := option_bind_some more
  cases ty <;> try cases more
  obtain ⟨_,_,bind⟩ := option_bind_some more
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨val,read,go⟩ := option_bind_some go
  cases go
  refine h.aliasMem eq c sep check trace bind read ptr (by intro h; cases h)
    (by intro _ _ h; cases h) ?_
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ (c.scope.mem ptr)) (c.scope.agrees _ _ ptr)
  rw [SeedX86.step,memory,rep]
  rfl

theorem Lexical.closure {env x z d sid idx i one cap ps}
    (run : Verify.closure env x d sid idx i one cap ps = some z) :
    ∃ src owner lo hi r, x.val i = some (.ptr src owner lo hi) ∧
      x.bindV d (.closure r sid idx ps) = some z := by
  obtain ⟨addr,read,more⟩ := option_bind_some run
  obtain ⟨ty,ptr,read⟩ := option_bind_some read
  cases ty <;> try cases read
  obtain ⟨_,_,read⟩ := option_bind_some read
  obtain ⟨_,_,read⟩ := option_bind_some read
  cases read
  dsimp only at more
  split at more <;> try cases more
  obtain ⟨_,_,more⟩ := option_bind_some more
  split at more <;> try cases more
  obtain ⟨_,_,more⟩ := option_bind_some more
  split at more <;> try cases more
  iterate 5 obtain ⟨_,_,more⟩ := option_bind_some more
  split at more <;> try cases more
  obtain ⟨_,_,bind⟩ := option_bind_some more
  exact ⟨_,_,_,_,_,ptr,bind⟩

theorem RunningSeed.mkClosure {d sid idx i one cap ps next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.mkClosure d sid idx i one cap ps)) next)
    (c : CheckedAt prog ct a.src ft live
      (.step (.mem (.mkClosure d sid idx i one cap ps)) next) env tab x)
    (sep : Separate a.cursor) : InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨_,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,_,_,_,_,ptr,bind⟩ := Lexical.closure (env := env) (x := x) (d := d)
    (sid := sid) (idx := idx) (i := i) (one := one) (cap := cap) (ps := ps) check
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨val,read,go⟩ := option_bind_some go
  cases go
  exact h.aliasMem eq c sep check trace bind read ptr (by intro h; cases h)
    (by intro _ _ h; cases h) rfl

theorem LiveScope.two {x z : Verify.Ctx} {i j t v}
    (h : LiveScope x ft live) (bind : x.bindVs [i,j] [t,v] = some z)
    (agree : ∀ k ty, z.val k = some ty → ft.valTy k = some ty) :
    LiveScope z ft (j :: i :: live) ∧ i ≠ j ∧ (∀ k ∈ live, k ≠ i) ∧
      ft.valTy i = some t ∧ ft.valTy j = some v := by
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨scope,nd,lo,ty,_⟩ := h.valFold (ps := [(i,t),(j,v)]) bind agree
  exact ⟨scope,(fun e => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr e)),
    fun _ m => Nat.ne_of_lt (Nat.lt_of_lt_of_le (h.bound m) (lo _ (.head _))),
    ty _ (.head _),ty _ (.tail _ (.head _))⟩

theorem SeedRegs.identified {o : Out} {i l off}
    (regs : SeedRegs r.heap r.regs m o) (read : RawMachine.ptr r i = some (l,off)) :
    ∃ b, r.heap.getBlock l = some b := by
  unfold RawMachine.ptr at read
  cases hv : r.regs.find? i with
  | none => rw [hv] at read; cases read
  | some val =>
    rw [hv] at read
    cases val <;> try cases read
    obtain ⟨_,⟨_,hb,_⟩,_⟩ := (regs _ _ hv).2
    exact ⟨_,hb⟩

theorem RunningSeed.ptrSplit {lo hi k i j rest next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.ptrSplit lo hi k i j rest)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.ptrSplit lo hi k i j rest)) next) env tab x)
    (sep : Separate a.cursor) : InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  have verify := check
  change Verify.memory env x (.ptrSplit lo hi k i j rest) = some z at verify
  obtain ⟨v,ptr,verify⟩ := option_bind_some verify
  cases v <;> try cases verify
  rename_i ty owner start' end'
  obtain ⟨_,_,verify⟩ := option_bind_some verify
  obtain ⟨mid,partition,bind⟩ := option_bind_some verify
  obtain ⟨v,len,_⟩ := option_bind_some partition
  have xi := c.scope.mem ptr
  have xj := c.scope.mem len
  obtain ⟨scope,_,fresh,t1,t2⟩ := c.scope.two bind
    (by intro k v get; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ get)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨⟨l,off⟩,hx,go⟩ := option_bind_some go
  obtain ⟨w,hy,go⟩ := option_bind_some go
  cases go
  have rx := (h.bisim.ptr xi).trans hx
  have ry := (h.bisim.word xj).trans hy
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨block,hb⟩ := b.regs.identified rx
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope i xi) (c.scope.agrees i _ ptr)
  change a.cursor.rep i = .ptr (layoutTy ty) at rep
  let p := Rep.ptr (layoutTy ty)
  let out := a.cursor.bind lo p
  let post := ((out.add (copyCode i lo)).bind hi p).add (offsetCode i j k hi)
  have first := h.names.ok.scalar (h.names.lt t1) p (by intro e; unfold p at e; cases e) (by intro _ _ e; unfold p at e; cases e)
  have second := (h.names.bind t1).ok.scalar ((h.names.bind t1).lt t2) p
    (by intro e; unfold p at e; cases e) (by intro _ _ e; unfold p at e; cases e)
  have same : SameSlots (out.bind hi p) post := ⟨rfl,rfl⟩
  have body : BodyAt rt.zone prog q clean s a (.mem (.ptrSplit lo hi k i j rest)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have emit : SeedX86.step prog a.cursor (.mem (.ptrSplit lo hi k i j rest)) = .ok post := by
    rw [SeedX86.step,memory,rep]
    dsimp only
    rw [Out.alias,show a.cursor.words i = [i] by rw [Out.words,rep]]
    dsimp only
    rw [first.shape]
    rfl
  have link := site.link body emit ((Span.bind _ lo p).thenDo ((Span.add _ (copyCode i lo)).thenDo
    ((Span.bind _ hi p).thenDo (Span.add _ (offsetCode i j k hi)))))
  let addr := block.baseAddr + off
  let low := UInt64.ofNat addr
  let high := UInt64.ofNat (addr + k * w.toNat)
  have ex : Executes mm rt q s (copyCode i lo ++ offsetCode i j k hi)
      (setSlot (setSlot s.mem lo low) hi high) := by
    have read := read_ptr b.regs rx hb
    apply Executes.thenDo (xs := copyCode i lo) (exec_copy read lo)
    intro t mem
    have e := exec_offset (q := q) (mm := mm) (rt := rt)
      (Read.after read (fresh i xi) mem) (Read.after (read_word b.regs ry) (fresh j xj) mem) k hi
    rw [mem] at e
    exact e
  have lowPtr : RegAddr clean.heap l off low := ⟨block,hb,rfl⟩
  have highPtr : RegAddr clean.heap l (off + k*w.toNat) high :=
    ⟨block,hb,congrArg UInt64.ofNat (Nat.add_assoc _ _ _)⟩
  obtain ⟨_,run,new⟩ := h.privateStep link eq
    (((h.bisim.put lo (.ptr l off)).put hi (.ptr l (off+k*w.toNat))).atExpr next)
    (((h.names.bind t1).bind t2).same same) ex
    ((b.regs.ptr first lowPtr).ptr (same.update second) highPtr)
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,
    ((sep.bind h.names.ok lo p).bind (h.names.bind t1).ok hi p).same same,run,new⟩

theorem RunningSeed.staticPtr {i len lo hi id next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.staticPtr i len lo hi id)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.staticPtr i len lo hi id)) next) env tab x)
    (sep : Separate a.cursor) : InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨st,get,verify⟩ := option_bind_some check
  rw [Verify.index_constants c.index] at get
  obtain ⟨mid,fresh,verify⟩ := option_bind_some verify
  obtain ⟨_,_,bind⟩ := option_bind_some verify
  have vs := congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv fresh).2.2
  have scope : LiveScope mid ft live := c.scope.rebase (by intro j; unfold Verify.Ctx.val; rw [vs])
  obtain ⟨scope,ne,_,t1,t2⟩ := scope.two bind
    (by intro k v get; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ get)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  rw [RawMachine.memory,get] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨l,loc,go⟩ := option_bind_some go
  obtain ⟨stride,size,go⟩ := option_bind_some go
  rw [h.sim.control.sim.program.width] at size
  obtain ⟨_,gd,go⟩ := option_bind_some go
  cases go
  rw [h.bisim.heap] at loc
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨block,hb,lookup,_⟩ := b.sim.heap.statics id l loc
  let n := st.bytes.length / stride
  let v := UInt64.ofNat block.baseAddr
  let ty := layoutTy st.elemTy
  let ops := addressCode len n i (.leaRipStatic .rax id 0)
  let dst := ((a.cursor.bind len .len).bind i (.ptr ty)).add ops
  have body : BodyAt rt.zone prog q clean s a (.mem (.staticPtr i len lo hi id)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have emit : SeedX86.step prog a.cursor (.mem (.staticPtr i len lo hi id)) = .ok dst := by
    rw [SeedX86.step,memory,get]
    dsimp only
    rw [size]
    dsimp only
    rw [VerifiedSite.swapScalar _ ne (.ptr ty) .len
      (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
    split
    · rename_i e; exact False.elim (Nat.ne_of_gt (passedGuard gd) (Nat.eq_of_beq_eq_true e))
    · rfl
  have link := site.link body emit ((Span.bind _ len .len).thenDo
    ((Span.bind _ i (.ptr ty)).thenDo (Span.add _ ops)))
  have first := h.names.ok.scalar (h.names.lt t2) .len
    (by intro e; cases e) (by intro _ _ e; cases e)
  have second := (h.names.bind t2).ok.scalar ((h.names.bind t2).lt t1) (.ptr ty)
    (by intro e; cases e) (by intro _ _ e; cases e)
  have addr : RegAddr clean.heap l 0 v := ⟨block,hb,rfl⟩
  have ex : Executes mm rt q s ops (setSlot (setSlot s.mem len (UInt64.ofNat n)) i v) := by
    apply exec_address
    intro t same _ fetch
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [fetch]
    change ((t.mem.statics.find? fun e => e.1 == id).bind fun e =>
      some (PhysStep.next (t.advance.setGpr .rax (addDisp e.2 0)))) = _
    rw [same]
    cases hit : s.mem.statics.find? fun e => e.1 == id with
    | none => rw [hit] at lookup; cases lookup
    | some e =>
      rw [hit] at lookup
      have eq : e.2 = block.baseAddr := Option.some.inj lookup
      rw [Option.bind_some,eq]
      rfl
  have same := SameSlots.add ((a.cursor.bind len .len).bind i (.ptr ty)) ops
  have slots := (((b.regs.word first (UInt64.ofNat n)).ptr (same.update second) addr).swap ne.symm)
  have change : SameSlots ((a.cursor.bind i (.ptr ty)).bind len .len) dst := by
    rw [VerifiedSite.swapScalar _ ne (.ptr ty) .len (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
    exact same
  have names := (h.names.bind t1).bind t2
  dsimp only [valRep] at names
  rw [layoutTy_map] at names
  obtain ⟨_,run,new⟩ := h.privateStep link eq
    (((h.bisim.put i (.ptr l 0)).put len (.word (UInt64.ofNat n))).atExpr next)
    (names.same change) ex slots
  have ok := (sep.bind h.names.ok i (.ptr ty)).bind (h.names.ok.bind _ _) len .len
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,ok.same change,run,new⟩

theorem Lexical.field {env x tid arm idx i proof v w cl ar f}
    (index : Verify.index prog = some env)
    (ok : Verify.project env x tid arm idx i proof = some (v,w))
    (get : prog.schema.lookup? tid = some cl) (atArm : listGet cl.arms arm = some ar)
    (atField : listGet ar.fields idx = some f) :
    (∃ t, x.val i = some t) ∧ valRep v = .ptr (layoutTy f.ty) ∧ valRep w = .erased := by
  obtain ⟨addr,read,more⟩ := option_bind_some ok
  obtain ⟨ty,ptr,read⟩ := option_bind_some read
  cases ty <;> try cases read
  iterate 2 obtain ⟨_,_,read⟩ := option_bind_some read
  cases read
  dsimp only at more
  split at more <;> try cases more
  obtain ⟨_,lookup,more⟩ := option_bind_some more
  rw [Verify.index_layouts index,get] at lookup
  cases lookup
  obtain ⟨_,_,more⟩ := option_bind_some more
  split at more
  case' h_1 => obtain ⟨_,_,more⟩ := option_bind_some more
  all_goals
    obtain ⟨_,pick,more⟩ := option_bind_some more
    cases pick.symm.trans atArm
    obtain ⟨_,field,more⟩ := option_bind_some more
    cases field.symm.trans atField
    obtain ⟨_,_,done⟩ := option_bind_some more
    cases done
    exact ⟨⟨_,ptr⟩,congrArg Rep.ptr (layoutTy_map _ _),rfl⟩

theorem Lexical.lookup {α : Type} (ls : List α) (j : Nat) : listGet ls j = ls[j]? := by
  induction ls generalizing j with
  | nil => cases j <;> rfl
  | cons _ _ ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem RunningSeed.ptrField {d one tid arm idx i proof next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.ptrField d one tid arm idx i proof)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.ptrField d one tid arm idx i proof)) next) env tab x)
    (sep : Separate a.cursor) : InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨⟨v,w⟩,project,bind⟩ := option_bind_some check
  obtain ⟨scope,_,_,t1,t2⟩ := c.scope.two bind
    (by intro k v get; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ get)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨⟨l,off⟩,hx,go⟩ := option_bind_some go
  obtain ⟨cl,get,go⟩ := option_bind_some go
  obtain ⟨ar,atArm,go⟩ := option_bind_some go
  obtain ⟨f,atField,go⟩ := option_bind_some go
  cases go
  obtain ⟨⟨_,ptr⟩,rep,erase⟩ := Lexical.field c.index project get atArm atField
  have rx := (h.bisim.ptr (c.scope.mem ptr)).trans hx
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨block,hb⟩ := b.regs.identified rx
  let addr := UInt64.ofNat (block.baseAddr + off)
  let val := addDisp addr.toNat (.ofNat f.off)
  let dst := ((a.cursor.bind d (valRep v)).bind one (valRep w)).add (fieldCode i d f.off)
  have body : BodyAt rt.zone prog q clean s a (.mem (.ptrField d one tid arm idx i proof)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have emit : SeedX86.step prog a.cursor (.mem (.ptrField d one tid arm idx i proof)) = .ok dst := by
    rw [Lexical.lookup] at atArm atField
    rw [SeedX86.step,memory,layout,get]
    dsimp only [Bind.bind,Except.bind]
    rw [atArm]
    dsimp only
    rw [atField]
    unfold dst
    rw [rep,erase]
    rfl
  have link := site.link body emit ((Span.bind _ d (valRep v)).thenDo
    ((Span.bind _ one (valRep w)).thenDo (Span.add _ (fieldCode i d f.off))))
  have first := h.names.ok.scalar (h.names.lt t1) (valRep v)
    (by rw [rep]; intro e; cases e) (by rw [rep]; intro _ _ e; cases e)
  have second := (h.names.bind t1).ok.erased ((h.names.bind t1).lt t2)
  have same : SameSlots ((a.cursor.bind d (valRep v)).bind one .erased) dst := by
    unfold dst
    rw [erase]
    exact SameSlots.add _ _
  have high : RegAddr clean.heap l (off + f.off) val := by
    refine ⟨block,hb,?_⟩
    unfold val addr
    rw [addDisp,UInt64.toNat_ofNat',← UInt64.ofNat_mod_size,Nat.mod_add_mod,
      UInt64.ofNat_mod_size,Nat.add_assoc]
  have ex : Executes mm rt q s (fieldCode i d f.off) (setSlot s.mem d val) := by
    intro code
    unfold fieldCode at code
    let t := s.advance.setGpr .rax addr
    have mid := code.tail (t := t) rfl
    have lea : PhysExec q mm rt t (.running (t.advance.setGpr .rax val)) :=
      .next (by unfold stepPhys; rw [mid.head]; rfl) (.refl _)
    exact ⟨_,(step_loadPrivateSpill code.head (read_ptr b.regs rx hb)).trans
      (lea.trans (step_storePrivateSpill (mid.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,run,new⟩ := h.privateStep link eq
    (((h.bisim.put d (.ptr l (off+f.off))).put one .zeroSlot).atExpr next)
    (((h.names.bind t1).bind t2).same (SameSlots.add _ _)) ex
    ((b.regs.ptr first high).erase (same.update second))
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,
    ((sep.bind h.names.ok d (valRep v)).bind (h.names.bind t1).ok one .erased).same same,run,new⟩
theorem RunningSeed.intervalBound {op next i j v w}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.mem op) next)
    (hx : RawMachine.word r i = some v) (hy : RawMachine.word r j = some w)
    (strict : Bool)
    (operands : ∀ env x z, Verify.memory env x op = some z →
      ∃ stride lo hi, x.val j = some (.len stride lo hi) ∧
        x.val i = some (if strict then .idx stride lo hi else .cut stride lo hi)) :
    if strict then v.toNat < w.toNat else v.toNat ≤ w.toNat := by
  obtain ⟨t,_,_,_,_,act,rfl,_⟩ := h.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,edge,_⟩ := tr.step_inv
  obtain ⟨stride,lo,hi,len,index⟩ := operands _ _ _ edge
  obtain ⟨val,get,sat,_⟩ := act.act.regsSat _ _ index
  obtain ⟨size,read,valid,_⟩ := act.act.regsSat _ _ len
  unfold RawMachine.word at hx hy
  dsimp only [Solo.project] at hx hy
  rw [get] at hx
  rw [read] at hy
  cases val <;> try cases hx
  cases size <;> try cases hy
  cases strict <;>
    obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sat <;>
    obtain ⟨_,first,last',_,_⟩ := valid <;>
    cases Option.some.inj (first.symm.trans hb) <;>
    have same := Nat.eq_of_mul_eq_mul_left pos
      (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last))) <;>
    subst count <;> exact le

theorem Lexical.cut {env x z lo hi mid i j}
    (ok : Verify.memory env x (.splitCut lo hi mid i j) = some z) :
    ∃ stride a b y, x.val j = some (.len stride a b) ∧ x.val i = some (.cut stride a b) ∧
      y.vs = x.vs ∧ Verify.Ctx.bindVs y [lo,hi] [.len stride a (.var mid),.len stride (.var mid) b] = some z := by
  obtain ⟨v,len,rest⟩ := option_bind_some ok
  cases v <;> try cases rest
  obtain ⟨_,gd,rest⟩ := option_bind_some rest
  obtain ⟨_,run,bind⟩ := option_bind_some rest
  refine ⟨_,_,_,_,len,of_decide_eq_true (passedGuard gd),?_,bind⟩
  have same := congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv run).2.2
  split <;> exact same

theorem RunningSeed.splitCut {lo hi mid i j next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.splitCut lo hi mid i j)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.splitCut lo hi mid i j)) next) env tab x)
    (sep : Separate a.cursor)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,_,_,midCtx,len,cut,vs,bind⟩ := Lexical.cut (env := env) (x := x) (lo := lo) (hi := hi)
    (mid := mid) (i := i) (j := j) check
  have scope : LiveScope midCtx ft live := c.scope.rebase (by intro k; unfold Verify.Ctx.val; rw [vs])
  obtain ⟨scope,_,fresh,t1,t2⟩ := scope.two bind
    (by intro k v get; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ get)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨v,hx,go⟩ := option_bind_some go
  obtain ⟨w,hy,go⟩ := option_bind_some go
  cases go
  have le : v.toNat ≤ w.toNat := h.intervalBound wf solo budget eq hx hy false (by
    intro env x z edge
    obtain ⟨_,_,_,_,a,b,_⟩ := Lexical.cut edge
    exact ⟨_,_,_,a,b⟩)
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.mem (.splitCut lo hi mid i j)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  let base := (a.cursor.bind lo .len).bind hi .len
  let dst := (base.copy i lo).add (diffCode i j hi false)
  have link := site.link body (u := dst) rfl ((Span.bind _ lo .len).thenDo
    ((Span.bind _ hi .len).thenDo ((Span.add _ (copyCode i lo)).thenDo (Span.add _ (diffCode i j hi false)))))
  have first := h.names.ok.scalar (h.names.lt t1) .len
    (by intro e; cases e) (by intro _ _ e; cases e)
  have second := (h.names.bind t1).ok.scalar ((h.names.bind t1).lt t2) .len
    (by intro e; cases e) (by intro _ _ e; cases e)
  have same : SameSlots base dst := ⟨rfl,rfl⟩
  have xi := c.scope.mem cut
  have xj := c.scope.mem len
  have rx := read_word b.regs ((h.bisim.word xi).trans hx)
  have ry := read_word b.regs ((h.bisim.word xj).trans hy)
  let diff := UInt64.ofNat (w.toNat - v.toNat)
  have ex : Executes mm rt q s (copyCode i lo ++ diffCode i j hi false)
      (setSlot (setSlot s.mem lo v) hi diff) := by
    apply Executes.thenDo (xs := copyCode i lo) (exec_copy rx lo)
    intro t mem
    have e := exec_alu (q := q) (mm := mm) (rt := rt)
      (Read.after ry (fresh j xj) mem) (Read.after rx (fresh i xi) mem) hi .sub .u64
    rw [sub_word le,mem] at e
    exact e
  obtain ⟨_,run,new⟩ := h.privateStep link eq
    (((h.bisim.put lo (.word v)).put hi (.word diff)).atExpr next)
    (((h.names.bind t1).bind t2).same same) ex
    ((b.regs.word first v).word (same.update second) diff)
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,
    ((sep.bind h.names.ok lo .len).bind (h.names.bind t1).ok hi .len).same same,run,new⟩

theorem Lexical.indexSplit {env x z lo one hi mid last i j}
    (ok : Verify.memory env x (.splitIdxPos lo one hi mid last i j) = some z) :
    ∃ stride a b y, x.val j = some (.len stride a b) ∧ x.val i = some (.idx stride a b) ∧
      y.vs = x.vs ∧ Verify.Ctx.bindVs y [lo,one,hi] [.len stride a (.var mid),.isOne stride (.var mid) (.var last),.len stride (.var last) b] = some z := by
  obtain ⟨v,len,rest⟩ := option_bind_some ok
  cases v <;> try cases rest
  obtain ⟨_,gd,rest⟩ := option_bind_some rest
  obtain ⟨_,run,bind⟩ := option_bind_some rest
  refine ⟨_,_,_,_,len,of_decide_eq_true (passedGuard gd),?_,bind⟩
  have same := congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv run).2.2
  split <;> exact same

theorem RunningSeed.splitIdxPos {lo one hi mid last i j next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.splitIdxPos lo one hi mid last i j)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.splitIdxPos lo one hi mid last i j)) next) env tab x)
    (sep : Separate a.cursor)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,_,_,midCtx,len,cut,vs,bind⟩ := Lexical.indexSplit (env := env) (x := x) (lo := lo) (one := one) (hi := hi) (last := last)
    (mid := mid) (i := i) (j := j) check
  have scope : LiveScope midCtx ft live := c.scope.rebase (by intro k; unfold Verify.Ctx.val; rw [vs])
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨scope,nd,loFresh,typed,_⟩ := scope.valFold bind
    (by intro k v get; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ get)
  have t1 := typed _ (.head _)
  have t2 := typed _ (.tail _ (.head _))
  have t3 := typed _ (.tail _ (.tail _ (.head _)))
  have fresh (k) (hit : k ∈ live) : k ≠ lo := Nat.ne_of_lt
    (Nat.lt_of_lt_of_le (c.scope.bound hit) (by rw [← vs]; exact loFresh _ (.head _)))
  have ne : one ≠ lo := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e.symm))
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨v,hx,go⟩ := option_bind_some go
  obtain ⟨w,hy,go⟩ := option_bind_some go
  change RawMachine.splitIndex r v.toNat w.toNat lo one hi = _ at go
  rw [RawMachine.splitIndex,RawMachine.num,UInt64.ofNat_toNat] at go
  cases go
  have le : v.toNat < w.toNat := h.intervalBound wf solo budget eq hx hy true (by
    intro env x z edge
    obtain ⟨_,_,_,_,a,b,_⟩ := Lexical.indexSplit edge
    exact ⟨_,_,_,a,b⟩)
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have body : BodyAt rt.zone prog q clean s a (.mem (.splitIdxPos lo one hi mid last i j)) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  let base := ((a.cursor.bind lo .len).bind one .erased).bind hi .len
  let dst := (base.copy i lo).add (diffCode i j hi true)
  have emit : SeedX86.step prog a.cursor (.mem (.splitIdxPos lo one hi mid last i j)) = .ok dst := by
    rw [SeedX86.step,memory,splitIndex,VerifiedSite.swapScalar _ ne .erased .len
      (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
    rfl
  have link := site.link body emit ((Span.bind _ lo .len).thenDo
    ((Span.bind _ one .erased).thenDo ((Span.bind _ hi .len).thenDo ((Span.add _ (copyCode i lo)).thenDo (Span.add _ (diffCode i j hi true))))))
  have first := h.names.ok.scalar (h.names.lt t1) .len
    (by intro e; cases e) (by intro _ _ e; cases e)
  have second := (h.names.bind t1).ok.erased ((h.names.bind t1).lt t2)
  have names := (h.names.bind t1).bind t2
  have third := names.ok.scalar (names.lt t3) .len
    (by intro e; cases e) (by intro _ _ e; cases e)
  have same : SameSlots base dst := ⟨rfl,rfl⟩
  have xi := c.scope.mem cut
  have xj := c.scope.mem len
  have rx := read_word b.regs ((h.bisim.word xi).trans hx)
  have ry := read_word b.regs ((h.bisim.word xj).trans hy)
  let diff := UInt64.ofNat (w.toNat - v.toNat - 1)
  have ex : Executes mm rt q s (copyCode i lo ++ diffCode i j hi true)
      (setSlot (setSlot s.mem lo v) hi diff) := by
    apply Executes.thenDo (xs := copyCode i lo) (exec_copy rx lo)
    intro t mem
    have e := exec_pred (q := q) (mm := mm) (rt := rt)
      (Read.after rx (fresh i xi) mem) (Read.after ry (fresh j xj) mem) le hi
    rw [mem] at e
    exact e
  obtain ⟨_,run,new⟩ := h.privateStep link eq
    ((((h.bisim.put lo (.word v)).put one .zeroSlot).put hi (.word diff)).atExpr next)
    ((names.bind t3).same same) ex
    (((b.regs.word first v).erase second).word (same.update third) diff)
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,
    (((sep.bind h.names.ok lo .len).bind (h.names.bind t1).ok one .erased).bind names.ok hi .len).same same,run,new⟩
namespace SavedWordsSafe

def Apart (lo n addr : Nat) := addr + 8 ≤ lo ∨ lo + n ≤ addr

def Keeps (lo n : Nat) (m m' : PhysMem) :=
  ∀ addr, Apart lo n addr → m'.read addr .u64 = m.read addr .u64

theorem write (base : Nat) (bs : List UInt8) :
    Keeps base bs.length m (m.writeSharedBytes base bs) := by
  intro addr far
  let c : PhysCaller := ⟨(0,0),addr,[]⟩
  have clear : ClearOf [c] base bs.length := by
    intro k hit
    rw [List.mem_singleton.mp hit]
    exact far
  exact clear.saved m c (.head _)

theorem avoid {fn sp bp parent cs lo n}
    (geom : FrameGeom zone fn m sp bp parent cs)
    (whereAt : lo + n ≤ sp + fn.frameBytes ∨ zone.high ≤ lo ∨ entrySP fn sp bp ≤ lo) :
    16 < fn.maxAlign → Apart lo n bp.toNat := by
  intro tall
  rcases whereAt with below|above|past
  · obtain ⟨fit,height,_⟩ := geom.tall tall
    right
    rw [height] at below
    exact Nat.le_trans below (Nat.le_trans
      (Nat.add_le_add_right (PhysState.frameSP_le _ _ _) _) (Nat.le_of_eq (Nat.sub_add_cancel fit)))
  · exact .inl (Nat.le_trans (geom.ceiling tall) above)
  · rw [entrySP,ite_eq_left tall] at past
    exact .inl past

theorem update {fn sp bp parent cs lo n m'}
    (geom : FrameGeom zone fn m sp bp parent cs)
    (whereAt : lo + n ≤ sp + fn.frameBytes ∨ zone.high ≤ lo ∨ entrySP fn sp bp ≤ lo)
    (keep : Keeps lo n m m') : FrameGeom zone fn m' sp bp parent cs := by
  refine ⟨geom.bound,geom.link,geom.ceiling,geom.short,?_⟩
  intro tall
  obtain ⟨fit,height,read⟩ := geom.tall tall
  exact ⟨fit,height,(keep _ (avoid geom whereAt tall)).trans read⟩

def Position (zone : StackRegion) (lo n top : Nat) (l : Loc) (fs : List RawFrame) : Prop :=
  lo + n ≤ top ∨ zone.high ≤ lo ∨ ∃ charge f, f ∈ fs ∧ (l,charge) ∈ f.hwStack

theorem callers {h g m' cs fs parent result cap l b lo n top}
    (frames : CallerFrames zone prog q types h m parent cap result saved fs cs)
    (stable : StableBlocks h g) (keep : Keeps lo n m m')
    (order : ∀ c rest, cs = c :: rest → top ≤ c.sp)
    (get : h.getBlock l = some b)
    (low : b.baseAddr ≤ lo) (high : lo + n ≤ b.baseAddr + b.size)
    (pos : Position zone lo n top l fs) :
    ClearOf cs lo n ∧ CallerFrames zone prog q types g m' parent cap result saved fs cs := by
  induction frames generalizing top with
  | nil => exact ⟨(fun _ h => nomatch h),.nil⟩
  | @cons _ _ site _ _ _ _ _ _ f fs c cs _ bp _ _ frame fit more ih =>
    let endSp := entrySP site.fn (c.sp + 8) bp
    have order' : ∀ k rest, cs = k :: rest → endSp ≤ k.sp :=
      fun k rest eq => Nat.le_of_eq (frame.geom.link k rest eq)
    have seen : Apart lo n c.sp ∧ Position zone lo n endSp l fs ∧
        (lo + n ≤ c.sp + 8 + site.fn.frameBytes ∨ zone.high ≤ lo ∨ endSp ≤ lo) := by
      rcases pos with before | above | ⟨charge,k,hit,mem⟩
      · have early := Nat.le_trans before (order _ _ rfl)
        have earlier : lo + n ≤ c.sp + 8 + site.fn.frameBytes := Nat.le_trans early
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        exact ⟨.inr early,.inl (Nat.le_trans earlier frame.geom.extent),.inl earlier⟩
      · exact ⟨.inl (Nat.le_trans frame.ceiling above),.inr (.inl above),.inr (.inl above)⟩
      · rcases List.mem_cons.mp hit with rfl|rest
        · obtain ⟨_,found,_,start,stop⟩ := frame.cells _ _ mem
          rw [get] at found
          cases found
          have early := Nat.le_trans high stop
          exact ⟨.inl (Nat.le_trans start low),.inl (Nat.le_trans early frame.geom.extent),.inl early⟩
        · have later := Nat.le_trans (Nat.le_add_right _ 8)
            (Nat.le_trans (more.cellsAbove order' get ⟨k,rest,mem⟩) low)
          have start := Nat.le_trans (Nat.le_add_right _ _) frame.geom.extent
          exact ⟨.inl (Nat.le_trans start later),.inr (.inr ⟨charge,k,rest,mem⟩),.inr (.inr later)⟩
    obtain ⟨clear,tail⟩ := ih order' seen.2.1
    refine ⟨List.forall_mem_cons.mpr ⟨seen.1,clear⟩,.cons {frame with
      regs := stable.regs frame.regs rfl
      cells := stable.cells frame.cells
      occupied := ?_
      geom := update frame.geom seen.2.2 keep } fit tail⟩
    intro k v mem b' hit
    obtain ⟨_,eq,_⟩ := frame.cells _ _ mem
    obtain ⟨_,found,base,_⟩ := stable.kept _ _ eq
    rw [hit] at found
    cases found
    rw [base]
    exact frame.occupied _ _ mem _ eq

end SavedWordsSafe

theorem StackCovered.write {h g stack fs l off bs}
    (cover : StackCovered h stack fs) (stable : StableBlocks h g)
    (write : h.writeBytes l off bs = some g) : StackCovered g stack fs := by
  obtain ⟨_,_,old,⟨_,atKey,other,_⟩,_,_,_,alive,_⟩ := ViewHeap.written write
  intro k b get live st
  cases Nat.decEq k l with
  | isTrue e =>
    subst k
    obtain ⟨_,hit,_,_,same⟩ := stable.kept _ _ old
    cases Option.some.inj (hit.symm.trans get)
    cases Option.some.inj (atKey.symm.trans get)
    exact cover l _ old (alive.symm.trans live) (same.symm.trans st)
  | isFalse ne => exact cover k b ((other k ne).symm.trans get) live st

theorem RunningSeed.writeAfter {g l b off bs}
    (h : RunningSeed zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a zone)
    (img : SeedHeap clean.heap m zone)
    (frames : ActiveFrames zone prog q types a clean.heap {s with mem := m} saved clean.callStack)
    (get : clean.heap.getBlock l = some b)
    (write : clean.heap.writeBytes l off bs = some g) :
    let lo := b.baseAddr + off
    let m' := m.writeSharedBytes lo bs
    StableBlocks clean.heap g ∧ m.writable lo bs.length = true ∧ SeedHeap g m' zone ∧
    ClearOf s.callers lo bs.length ∧ StackCovered g clean.hwStack clean.callStack ∧
    ActiveFrames zone prog q types a g {s with mem := m'} saved clean.callStack := by
  intro lo m'
  obtain ⟨stable,space,image⟩ := img.write get write
  have good : b.alive = true ∧ off + bs.length ≤ b.size := by
    unfold RawHeap.writeBytes at write
    rw [get] at write
    dsimp only at write
    split at write
    · rename_i ok; exact ⟨ok.1,ok.2.2.1⟩
    · cases write
  have high : lo + bs.length ≤ b.baseAddr + b.size := by
    unfold lo
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left good.2 _
  have low : b.baseAddr ≤ lo := Nat.le_add_right _ _
  obtain ⟨parent,geom,rest⟩ := frames
  let top := entrySP a.fn s.sp (s.gprs.get .rbp)
  have link : ∀ c tail, s.callers = c :: tail → top ≤ c.sp :=
    fun c tail eq => Nat.le_of_eq (geom.link c tail eq)
  have pos : lo + bs.length ≤ s.sp + a.fn.frameBytes ∨ zone.high ≤ lo ∨
      ∃ charge f, f ∈ clean.callStack ∧ (l,charge) ∈ f.hwStack := by
    cases st : b.isStack with
    | false =>
      have placed := h.sim.control.sim.heap.region _ _ get good.1
      rw [StackRegion.placed,st] at placed
      rcases placed with before|after
      · exact .inl (Nat.le_trans high (Nat.le_trans before
          (Nat.le_trans budget.frame.1 (Nat.le_add_right _ _))))
      · exact .inr (.inl (Nat.le_trans after low))
    | true =>
      obtain ⟨charge,here|there⟩ := h.covered _ _ get good.1 st
      · obtain ⟨_,eq,_,_,stop⟩ := h.sim.control.cells _ _ here
        cases Option.some.inj (eq.symm.trans get)
        exact .inl (Nat.le_trans high stop)
      · exact .inr (.inr ⟨charge,there⟩)
  have keep : SavedWordsSafe.Keeps lo bs.length m m' := SavedWordsSafe.write _ _
  obtain ⟨clear,stack⟩ := SavedWordsSafe.callers rest stable keep link get low high
    (pos.imp_left (fun le => Nat.le_trans le geom.extent))
  refine ⟨stable,space,image,clear,h.covered.write stable write,
    parent,SavedWordsSafe.update geom ?_ keep,stack⟩
  refine pos.imp_right (Or.imp_right ?_)
  rintro ⟨_,f,hit,mem⟩
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (rest.cellsAbove link get ⟨f,hit,mem⟩) low)

theorem RunningSeed.storeAfter {g l b off bs op next out xs env tab x z}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope z ft live)
    (link : StepLink prog q s a (.mem op) out xs)
    (same : SameSlots a.cursor out)
    (get : clean.heap.getBlock l = some b)
    (write : clean.heap.writeBytes l off bs = some g)
    (frame : WorkFrame rt.zone clean.heap s u)
    (frames : ActiveFrames rt.zone prog q types a clean.heap {s with mem := u.mem} saved clean.callStack)
    (exec : u.mem.writable (b.baseAddr + off) bs.length = true →
      ClearOf s.callers (b.baseAddr + off) bs.length →
      Executes mm rt q s xs (u.mem.writeSharedBytes (b.baseAddr + off) bs)) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {r with heap := g,expr := next} := by
  obtain ⟨stable,space,img,clear,cover,frames⟩ := h.writeAfter budget frame.heap frames get write
  obtain ⟨site,bdy⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,emit,cont,_⟩ := site.splitStep
  rw [link.emit] at emit
  cases emit
  obtain ⟨t,run⟩ := exec space clear link.code
  have pos : t.pc = (clean.funcId,out.code.size) := by rw [run.pc,bdy.pc,link.size]
  have regs : SeedRegs g clean.regs t.mem out := by
    have old := Branch.Retains.same (u := out)
      ⟨fun j _ _ => same.words j,Nat.le_of_eq same.next.symm,fun _ _ _ _ _ => List.not_mem_nil⟩ bdy.regs
    rw [run.mem]
    exact stable.regs old frame.spills
  have here := cont.here (q := q) (fid := clean.funcId) bdy.linked
  have cells : SeedCells g t.sp a.fn.frameBytes clean.hwStack := by rw [run.sp]; exact stable.cells bdy.cells
  have bis : RegBisim live ssa saved {r with heap := g,expr := next} {clean with heap := g,expr := next} :=
    ⟨h.bisim.scope,h.bisim.regs,h.bisim.frames,
      congrArg (fun u : RawState => {u with heap := g,expr := next}) h.bisim.same⟩
  refine ⟨_,out,_,t,live,ssa,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,sep.same same,run.run,bis,
    ⟨⟨⟨bdy.sim.program,?_,?_,bdy.sim.running,
    .body (a.withScope a.ctx out) bdy.linked pos here bdy.labels regs cells,?_,?_,?_⟩,
    rfl,bdy.linked,pos,here,bdy.labels,regs,cells⟩,cont,h.sim.built,h.sim.get⟩,
    h.names.same same,h.workNext eq link.emit,?_,?_,cover,?_⟩
  · change CodeAddrsOk prog g.codeAddrs
    rw [stable.code]
    exact bdy.sim.addresses
  · rw [run.mem]; exact img
  · rw [run.mem,run.callers]
    exact stable.stack bdy.sim.stack frame.code
      (fun c hit => (clear.saved u.mem c hit).trans (frame.saved c hit))
  · rw [run.trace]; exact bdy.sim.io
  · rw [run.trace]; exact bdy.sim.mmio
  · unfold ActiveFrames
    rw [run.mem,run.sp,run.bp,run.callers]; exact frames
  · rw [run.mem]; change LinkedCodeImage q u.mem.code; rw [frame.code]; exact h.linked
  · rw [run.sp]; exact h.occupiedAfter stable

theorem RunningSeed.storeStep {g l b off bs op next out xs env tab x z}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope z ft live)
    (link : StepLink prog q s a (.mem op) out xs)
    (same : SameSlots a.cursor out)
    (get : clean.heap.getBlock l = some b)
    (write : clean.heap.writeBytes l off bs = some g)
    (exec : s.mem.writable (b.baseAddr + off) bs.length = true →
      ClearOf s.callers (b.baseAddr + off) bs.length →
      Executes mm rt q s xs (s.mem.writeSharedBytes (b.baseAddr + off) bs)) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {r with heap := g,expr := next} := by
  exact h.storeAfter (u := s) budget eq c sep check trace scope link same get write
    ⟨h.sim.control.sim.heap,rfl,fun _ _ => rfl,rfl⟩ h.frames exec

theorem tagBytes (k : IntWidth) (n : Nat) :
    encodeBytesNat k.byteWidth n = encodeLE k (UInt64.ofNat n) := by
  have trunc (i : Nat) : encodeBytesNat k.byteWidth (i % 256 ^ k.byteWidth) =
      encodeBytesNat k.byteWidth i := by
    have eq := encodeBytesNat_decodeBytesNat (encodeBytesNat k.byteWidth i)
    rw [encodeBytesNat_length,decodeBytesNat_encodeBytesNat] at eq
    exact eq
  have divides : 256 ^ k.byteWidth ∣ 2 ^ 64 := by
    rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by cases k <;> decide)
  unfold encodeLE encodeWidth
  rw [UInt64.toNat_ofNat',← trunc (n % 2^64),Nat.mod_mod_of_dvd _ divides,trunc]

theorem LiveScope.putTag {x z env tid arm i one cap dst}
    (h : LiveScope x ft live)
    (edge : Verify.memory env x (.putTag tid arm i one cap dst) = some z) :
    i ∈ live ∧ LiveScope z ft live := by
  obtain ⟨⟨ty,own,lo,hi⟩,addressed,run⟩ := option_bind_some edge
  obtain ⟨v,read,_⟩ := option_bind_some addressed
  have mem := h.mem read
  cases ty <;> cases own <;> try cases run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨cl,_,run⟩ := option_bind_some run
  generalize Verify.discRange .w64 cl.disc arm = piece at run
  cases piece
  obtain ⟨_,use,bind⟩ := option_bind_some run
  have same := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp use)
  have last := (Verify.Ctx.bindC_inv bind).2.2.1
  exact ⟨mem,h.rebase (by intro j; unfold Verify.Ctx.val; rw [last,same])⟩

theorem RunningSeed.tagStore {l b off i arm j k g op next env tab x z}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope z ft live)
    (ptr : RawMachine.ptr clean i = some (l,off))
    (get : clean.heap.getBlock l = some b)
    (write : clean.heap.writeBytes l (off+j) (encodeBytesNat (IntWidth.byteWidth k) arm) = some g)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok (a.cursor.add (tagCode i arm j k))) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {r with heap := g,expr := next} := by
  obtain ⟨site,body⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨body.sim,body.expr,body.linked,body.pc,body.here,body.labels,body.regs,body.cells⟩
  have link := site.link bd emit (Span.add _ _)
  apply h.storeStep budget eq c sep check trace scope link (SameSlots.add _ _) get write
  intro space _
  rw [encodeBytesNat_length,← Nat.add_assoc] at space
  rw [← Nat.add_assoc,tagBytes]
  intro code
  unfold tagCode at code
  let t := s.advance.setGpr .r10 (UInt64.ofNat (b.baseAddr+off))
  let v := UInt64.ofNat arm
  let u := t.advance.setGpr .rax v
  have mid := code.tail (t := t) rfl
  have last := mid.tail (t := u) rfl
  have wr := step_storeMem (mm := mm) (rt := rt) last.head
    (base := b.baseAddr+off) rfl (v := v) rfl space
  exact ⟨_,(step_loadPrivateSpill code.head (read_ptr body.regs ptr get)).trans
    ((step_movImm mid.head).trans wr),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem RunningSeed.putTag {tid arm i one cap dst next env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.putTag tid arm i one cap dst)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.putTag tid arm i one cap dst)) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨mem,scope⟩ := c.scope.putTag (env := env) (tid := tid) (arm := arm) (i := i)
    (one := one) (cap := cap) (dst := dst) check
  obtain ⟨u,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨cl,get,go⟩ := option_bind_some go
  let op := MemOp.putTag tid arm i one cap dst
  have skip (j) (dr : Verify.discRange .w64 cl.disc arm = (j,0))
      (emit : SeedX86.step prog a.cursor (.mem op) = .ok a.cursor) :
      InstrProgress prog q types ct mm rt s a ft saved env tab r x {u with expr := next} := by
    rw [h.sim.control.sim.program.width,dr] at go
    cases go
    obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
    have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
    have link := site.link bd emit (Span.empty rfl rfl)
    obtain ⟨_,run,new⟩ := h.privateStep (mm := mm) link eq (h.bisim.atExpr next)
      h.names exec_nil b.regs
    exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace scope,sep,run,new⟩
  have store (j) (k : IntWidth) (dr : Verify.discRange .w64 cl.disc arm = (j,k.byteWidth))
      (emit : SeedX86.step prog a.cursor (.mem op) = .ok (a.cursor.add (tagCode i arm j k))) :
      InstrProgress prog q types ct mm rt s a ft saved env tab r x {u with expr := next} := by
    rw [h.sim.control.sim.program.width,dr] at go
    dsimp only at go
    rw [show (k.byteWidth == 0) = false from Bool.eq_false_iff.mpr
      (mt Nat.eq_of_beq_eq_true (Nat.ne_of_gt k.byteWidth_pos))] at go
    obtain ⟨⟨l,off⟩,read,go⟩ := option_bind_some go
    obtain ⟨_,write,go⟩ := option_bind_some go
    cases go
    have ptr := (h.bisim.ptr mem).trans read
    obtain ⟨_,found⟩ := h.sim.control.regs.identified ptr
    rw [h.bisim.heap] at write
    exact h.tagStore budget eq c sep check trace scope ptr found write emit
  unfold op at *
  cases disc : cl.disc with
  | unit =>
    exact skip 0 (by rw [disc]; rfl) (by
      rw [SeedX86.step,memory,SeedX86.putTag,layout,get]
      dsimp only [Bind.bind,Except.bind]
      rw [disc]; rfl)
  | tag off k =>
    exact store off k (by rw [disc]; rfl) (by
      rw [SeedX86.step,memory,SeedX86.putTag,layout,get]
      dsimp only [Bind.bind,Except.bind]
      rw [disc]; rfl)
  | nicheZero off =>
    cases arm with
    | zero =>
      exact store off .u64 (by rw [disc]; rfl) (by
        rw [SeedX86.step,memory,SeedX86.putTag,layout,get]
        dsimp only [Bind.bind,Except.bind]
        rw [disc]; rfl)
    | succ arm =>
      exact skip off (by rw [disc]; rfl) (by
        rw [SeedX86.step,memory,SeedX86.putTag,layout,get]
        dsimp only [Bind.bind,Except.bind]
        rw [disc]; rfl)
theorem LiveScope.access {env x z i one cap ts feat dst write ty dep po}
    (h : LiveScope x ft live)
    (run : Verify.access env x i one cap ts feat dst write = some (ty,dep,po,z)) :
    (∃ o l u, x.val i = some (.ptr ty o l u)) ∧ LiveScope z ft live := by
  obtain ⟨⟨_,o,_,_⟩,address,run⟩ := option_bind_some run
  obtain ⟨v,hv,address⟩ := option_bind_some address
  cases v <;> try cases address
  iterate 2 obtain ⟨_,_,address⟩ := option_bind_some address
  cases address
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  · obtain ⟨c,hc,run⟩ := option_bind_some run
    clear hc
    cases c <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    exact ⟨⟨_,_,_,hv⟩,h⟩
  · dsimp only at run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨⟨_,_,_,hv⟩,h⟩
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact ⟨⟨_,_,_,hv⟩,h⟩
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run
  cases eq
  have same := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp use)
  have last := (Verify.Ctx.bindC_inv bind).2.2.1
  exact ⟨⟨_,_,_,hv⟩,h.rebase (by intro j; unfold Verify.Ctx.val; rw [last,same])⟩

theorem LiveScope.slotDeps {x id ps pv ds deps o}
    (h : LiveScope x ft live)
    (values : SoundnessMemPack.Opening.slotDeps x id ps pv ds o = some deps) :
    ∀ i ∈ ds, i ∈ live := by
  unfold SoundnessMemPack.Opening.slotDeps at values
  generalize 0 = base at values
  induction ds generalizing base deps with
  | nil => intro _ m; cases m
  | cons i ds ih =>
    rw [List.zipIdx_cons,Verify.mapM_cons] at values
    obtain ⟨_,step,values⟩ := option_bind_some values
    obtain ⟨_,get,_⟩ := option_bind_some step
    obtain ⟨_,tail,_⟩ := option_bind_some values
    exact List.forall_mem_cons.mpr ⟨h.mem get,ih _ tail⟩

theorem LiveScope.packIn {x z pd id ps pv tag ds tok deps po}
    (h : LiveScope x ft live) (run : Verify.packIn x pd id ps pv tag ds tok = some (deps,po,z)) :
    (∀ i ∈ ds, i ∈ live) ∧ LiveScope z ft live := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag id ps pv o)))
        SoundnessMemPack.Opening.slotDeps x id ps pv ds o >>= SoundnessMemPack.Opening.afterSlots x pd id ps pv tok o)
          = some (deps,po,z)) : (∀ i ∈ ds, i ∈ live) ∧ LiveScope z ft live := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,values,last⟩ := option_bind_some step
    refine ⟨h.slotDeps values,?_⟩
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      cases tok with
      | none => cases bind; exact h
      | some cap =>
        obtain ⟨_,one,done⟩ := option_bind_some bind
        cases done
        have vs := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp one)
        exact h.rebase (by intro j; unfold Verify.Ctx.val; rw [vs])
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact h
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
    cases ds with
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

theorem LiveScope.dataIn {x z env t ds tok}
    (h : LiveScope x ft live) (run : Verify.dataIn env x t ds tok = some z) :
    (∀ i ∈ ds, i ∈ live) ∧ LiveScope z ft live := by
  cases t with
  | data => cases run
  | bits =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    exact ⟨h.args (Bool.and_eq_true_iff.mp (passedGuard gd)).2,h⟩
  | pack =>
    cases ds <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,check,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.packIn check

theorem LiveScope.slotOutputs {x z : Verify.Ctx} {k ps pv dep owner} {ds : List VReg} {n}
    (h : LiveScope x ft live)
    (run : (ds.zipIdx n).foldlM (fun (u : Verify.Ctx) (d,j) =>
      u.bindV d (.packSlot k ps pv j dep owner)) x = some z)
    (agree : ∀ i ty, z.val i = some ty → ft.valTy i = some ty) :
    LiveScope z ft (ds.reverse ++ live) ∧
      (∀ i ∈ ds, ∃ ty, ft.valTy i = some ty ∧ valRep ty = .int .u64) := by
  let ports := fun (pair : VReg × Nat) =>
    (pair.1,ValTy.packSlot k ps pv pair.2 dep owner)
  have fold {x z : Verify.Ctx} {xs : List (VReg × Nat)}
      (run : xs.foldlM (fun (u : Verify.Ctx) (d,j) =>
        u.bindV d (.packSlot k ps pv j dep owner)) x = some z) :
      (xs.map ports).foldlM (fun u (i,v) => u.bindV i v) x = some z := by
    induction xs generalizing x with
    | nil => exact run
    | cons hd tl ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨_,bind,more⟩ := option_bind_some run
      rw [List.map_cons,List.foldlM_cons]
      cases hd
      dsimp only [ports] at bind ⊢
      rw [bind,Option.bind_eq_bind,Option.bind_some]; exact ih more
  obtain ⟨scope,_,_,typed,_⟩ := h.valFold (fold run) agree
  have shape (ds : List VReg) (n) :
      (((ds.zipIdx n).map ports).map Prod.fst) = ds ∧
      (∀ i ∈ ds, ∃ ty, (i,ty) ∈ (ds.zipIdx n).map ports ∧ valRep ty = .int .u64) := by
    induction ds generalizing n with
    | nil => exact ⟨rfl,fun _ e => nomatch e⟩
    | cons i ds ih =>
      obtain ⟨names,values⟩ := ih (n+1)
      rw [List.zipIdx_cons,List.map_cons,List.map_cons,names]
      refine ⟨rfl,List.forall_mem_cons.mpr ⟨⟨_,.head _,rfl⟩,?_⟩⟩
      intro j hit
      obtain ⟨v,m,e⟩ := values j hit
      exact ⟨v,.tail _ m,e⟩
  rw [(shape ds n).1] at scope
  refine ⟨scope,?_⟩
  intro i hit
  obtain ⟨ty,m,e⟩ := (shape ds n).2 i hit
  exact ⟨ty,typed _ m,e⟩

theorem LiveScope.packOutputs {x z pd id ps pv tag ds tok dep po}
    (h : LiveScope x ft live) (run : Verify.packOut x pd id ps pv tag ds tok dep po = some z)
    (agree : ∀ i ty, z.val i = some ty → ft.valTy i = some ty) :
    LiveScope z ft (ds.reverse ++ (tag.toList ++ live)) ∧
      (∀ i ∈ ds, ∃ ty, ft.valTy i = some ty ∧ valRep ty = .int .u64) ∧
      (∀ i ∈ tag.toList, ∃ ty, ft.valTy i = some ty ∧ valRep ty = .int .u64) := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨v,tagged,run⟩ := option_bind_some run
  obtain ⟨w,bind,rest⟩ := option_bind_some run
  have start : LiveScope u ft live :=
    h.rebase (by intro j; unfold Verify.Ctx.val; rw [congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv fr).2.2])
  have endEq : z.vs = w.vs := by
    cases tok with
    | none => cases rest; rfl
    | some i =>
      obtain ⟨_,bc,done⟩ := option_bind_some rest
      cases done; exact (Verify.Ctx.bindC_inv bc).2.2.1
  have finish : ∀ i ty, w.val i = some ty → ft.valTy i = some ty := by
    intro i ty get
    exact agree _ _ (by unfold Verify.Ctx.val; rw [endEq]; exact get)
  have prior {start stop : Verify.Ctx} {xs : List (Nat × Nat)}
      (fold : xs.foldlM (fun (u : Verify.Ctx) (d,j) =>
        u.bindV d (.packSlot id ps pv j dep po)) start = some stop)
      {i t} (get : start.val i = some t) : stop.val i = some t := by
    induction xs generalizing start with
    | nil => cases fold; exact get
    | cons hd tl ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,bc,more⟩ := option_bind_some fold
      apply ih more
      rw [Verify.Ctx.bindV_val_ne bc]
      · exact get
      rw [(Verify.Ctx.bindV_inv bc).1]
      unfold Verify.Ctx.val Array.getD at get
      split at get
      · exact Nat.ne_of_lt (by assumption)
      · cases get
  have tagScope : LiveScope v ft (tag.toList ++ live) ∧
      (∀ i ∈ tag.toList, ∃ ty, ft.valTy i = some ty ∧ valRep ty = .int .u64) := by
    cases tag with
    | none => cases tagged; exact ⟨start,fun _ m => nomatch m⟩
    | some i =>
      obtain ⟨_,bc,done⟩ := option_bind_some tagged
      cases done
      have typed := finish _ _ (prior bind (Verify.Ctx.bindV_val_same bc))
      exact ⟨start.bind bc typed,fun j hit => by
        cases List.mem_singleton.mp hit; exact ⟨_,typed,rfl⟩⟩
  obtain ⟨scope,ports⟩ := tagScope.1.slotOutputs bind finish
  exact ⟨scope.rebase (by intro i; unfold Verify.Ctx.val; rw [endEq]),ports,tagScope.2⟩

namespace WordAccess

inductive Scalar : BitsRep → IntWidth → Prop where
  | int (k) : Scalar (.int k) k
  | f32 : Scalar (.float .f32) .u32
  | f64 : Scalar (.float .f64) .u64

inductive Fields (k : IntWidth) : Nat → List (Nat × BitsRep) → Prop where
  | nil {off} : Fields k off []
  | cons {off rep tail} : Scalar rep k → Fields k (off+k.byteWidth) tail →
      Fields k off ((off,rep)::tail)

theorem packed (count n : Nat) :
    Fields .u64 (8*n) ((List.range' n count).map fun i => (0+8*i,.int .u64)) := by
  induction count generalizing n with
  | zero => exact .nil
  | succ count ih =>
    rw [List.range'_succ,List.map_cons,Nat.zero_add]
    refine .cons (.int _) ?_
    have next := ih (n+1)
    rw [Nat.mul_succ] at next
    exact next

theorem fieldsLayout {ty k fs} (shape : WordType ty k)
    (ok : fields prog 0 (layoutTy ty) (prog.schema.length+1) = .ok fs) :
    Fields k 0 fs := by
  cases shape with
  | int => cases ok; exact .cons (.int _) .nil
  | f32 => cases ok; exact .cons .f32 .nil
  | f64 => cases ok; exact .cons .f64 .nil
  | pack =>
    rw [layoutTy,ElemTy.mapPool,fields] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok <;> cases ok
      rw [List.range_eq_range']
      exact packed _ 0

def emit (wr : Bool) (start : Out) (ds : List VReg) (fs : List (Nat × BitsRep)) :=
  (ds.zip fs).foldl (fun t (v,off,b) => SeedX86.access t wr v off b) start

theorem split {o post : Out} {i ds wr} {ty : ElemTy PoolRef}
    (rep : o.rep i = .ptr (layoutTy ty))
    (ok : transfer prog o wr i ds = .ok post) :
    ∃ fs, fields prog 0 (layoutTy ty) (prog.schema.length+1) = .ok fs ∧
      fs.length = ds.length ∧ emit wr (o.emit (.loadPrivateSpill i .r10)) ds fs = post := by
  rw [transfer,Out.pointee,rep] at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i fs get
    split at ok
    · rename_i len
      cases ok
      exact ⟨_,get,Nat.eq_of_beq_eq_true len,rfl⟩
    · cases ok

theorem store {k off fs ds} (layout : Fields k off fs) (len : fs.length = ds.length)
    (o final : Out) (fid : FuncId) :
    SameSlots o (emit true o ds fs) ∧
      Span final fid o (emit true o ds fs) (moveCode true .r10 k off ds) := by
  induction layout generalizing ds o with
  | nil =>
    cases ds <;> cases len
    exact ⟨⟨rfl,rfl⟩,Span.empty rfl rfl⟩
  | @cons off rep tail hd tl ih =>
    cases ds with
    | nil => cases len
    | cons d ds =>
      let xs : List PhysInstr := [.loadPrivateSpill d .rax,.storeMem k .r10 (.ofNat off) .rax]
      have one : SeedX86.access o true d off rep = o.add xs := by cases hd <;> rfl
      obtain ⟨same,span⟩ := ih (ds := ds) (Nat.succ.inj len) (o.add xs)
      unfold emit
      rw [List.zip_cons_cons,List.foldl_cons,moveCode]
      dsimp only
      rw [one]
      exact ⟨(SameSlots.add o xs).trans same,(Span.add o xs).thenDo span⟩

end WordAccess

namespace WordAccess

inductive Slots (ft : RawFuncTypes) : List VReg → List (Nat × BitsRep) → Prop where
  | nil : Slots ft [] []
  | cons {i ty off b ds fs} : ft.valTy i = some ty → valRep ty = bitsRep b →
      Slots ft ds fs → Slots ft (i::ds) ((off,b)::fs)

theorem load {k off fs ds} (layout : Fields k off fs) (slots : Slots ft ds fs)
    {o : Out} (inv : SSA ft o ssa) (sep : Separate o) (final : Out) (fid : FuncId) :
    let post := emit false o ds fs
    SSA ft post (ds.reverse ++ ssa) ∧ Separate post ∧
    WordSlots o ds post ∧ Span final fid o post (moveCode false .r10 k off ds) := by
  induction layout generalizing ds o ssa with
  | nil =>
    cases slots
    exact ⟨inv,sep,.nil,Span.empty rfl rfl⟩
  | @cons off rep tail hd tl ih =>
    cases slots with
    | @cons i ty _ _ ds _ typed shape rest =>
      let xs : List PhysInstr := [.loadMem k .rax .r10 (.ofNat off),.storePrivateSpill i .rax]
      let out := (o.bind i (bitsRep rep)).add xs
      have one : SeedX86.access o false i off rep = out := by cases hd <;> rfl
      have names := inv.bind typed
      rw [shape] at names
      have same := SameSlots.add (o.bind i (bitsRep rep)) xs
      obtain ⟨new,disjoint,words,span⟩ := ih rest (names.same same)
        ((sep.bind inv.ok i _).same same)
      have small : bitsRep rep ≠ .erased := by cases hd <;> intro e <;> cases e
      have scalar : ∀ w n, bitsRep rep ≠ .vec w n := by cases hd <;> intro _ _ e <;> cases e
      have slot := same.update (inv.ok.scalar (inv.lt typed) _ small scalar)
      dsimp only [emit]
      rw [List.zip_cons_cons,List.foldl_cons,moveCode,List.reverse_cons,List.append_assoc,List.singleton_append]
      dsimp only
      rw [one]
      exact ⟨new,disjoint,.cons slot words,
        ((Span.bind _ _ _).thenDo (Span.add _ xs)).thenDo span⟩

theorem packedSlots {k ps reps ds fs} {dep} {po : PackOwner PoolRef} {x z env pk}
    (scope : LiveScope x ft live)
    (out : Verify.dataOut env x (.pack k ps reps) ds pk dep po = some z)
    (agree : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (ok : fields prog 0 (layoutTy (ElemTy.pack k ps reps)) (prog.schema.length+1) = .ok fs)
    (size : fs.length = ds.length) :
    LiveScope z ft (ds.reverse ++ live) ∧ Slots ft ds fs := by
  cases pk <;> try contradiction
  obtain ⟨_,_,packOut⟩ := option_bind_some out
  obtain ⟨sc,typed,_⟩ := scope.packOutputs packOut agree
  refine ⟨sc,?_⟩
  rw [layoutTy,ElemTy.mapPool,fields] at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok <;> cases ok
    generalize List.range _ = indices at size ⊢
    clear sc packOut out
    induction indices generalizing ds with
    | nil => cases ds <;> cases size; exact .nil
    | cons i indices ih =>
      cases ds with
      | nil => cases size
      | cons d ds =>
        obtain ⟨_,get,rep⟩ := typed d (.head _)
        exact .cons get rep (ih (fun _ m => typed _ (.tail _ m)) (Nat.succ.inj size))

end WordAccess

theorem WordAccess.outputs {ty k fs ds dep po x z env pk}
    (shape : WordType ty k) (scope : LiveScope x ft live)
    (out : Verify.dataOut env x ty ds pk dep po = some z)
    (agree : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (ok : fields prog 0 (layoutTy ty) (prog.schema.length+1) = .ok fs)
    (size : fs.length = ds.length) :
    LiveScope z ft (ds.reverse ++ live) ∧ Slots ft ds fs := by
  cases shape
  case pack => exact packedSlots scope out agree ok size
  all_goals
    cases ok
    cases pk <;> try contradiction
    cases ds with
    | nil => cases size
    | cons d ds =>
      cases ds <;> try cases size
      obtain ⟨_,_,bind⟩ := option_bind_some out
      obtain ⟨_,bind,done⟩ := option_bind_some bind
      cases done
      have typed := agree _ _ (Verify.Ctx.bindV_val_same bind)
      exact ⟨scope.bind bind typed,.cons typed rfl .nil⟩

theorem RunningSeed.storeWords {op next env tab x z i ds post ty k o' lo hi}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope z ft live)
    (ptr : x.val i = some (.ptr ty o' lo hi)) (liveArgs : ∀ j ∈ ds, j ∈ live)
    (shape : WordType ty k)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor true i ds = .ok post)
    (go : RawMachine.access .w64 ft r i ds true = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  have ti := c.scope.agrees _ _ ptr
  have mi := c.scope.mem ptr
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ mi) ti
  change a.cursor.rep i = .ptr (layoutTy ty) at rep
  obtain ⟨fs,layout,len,rfl⟩ := WordAccess.split rep emit'
  obtain ⟨same,span⟩ := WordAccess.store (WordAccess.fieldsLayout shape layout) len
    (a.cursor.emit (.loadPrivateSpill i .r10)) a.layout a.src.id
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have link := site.link bd emit ((Span.emit _ _).thenDo span)
  unfold RawMachine.access at go
  rw [ti] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨⟨l,off⟩,read,go⟩ := option_bind_some go
  obtain ⟨vs,vals,go⟩ := option_bind_some go
  obtain ⟨bs,enc,go⟩ := option_bind_some go
  obtain ⟨_,_,go⟩ := option_bind_some go
  obtain ⟨_,write,go⟩ := option_bind_some go
  cases go
  have rx := (h.bisim.ptr mi).trans read
  obtain ⟨block,get⟩ := b.regs.identified rx
  rw [h.bisim.heap] at enc write
  obtain ⟨ws,imgs,rfl⟩ := shape.encode enc
  have cleanVals := (h.bisim.regs.reads liveArgs).trans vals
  refine h.storeStep budget eq c sep check trace scope link ⟨same.reps,same.next⟩ get write ?_
  intro space _
  apply exec_pointer (read_ptr b.regs rx get)
  intro t sameMem _ addr
  rw [← sameMem]
  intro code
  obtain ⟨u,f,_⟩ := writeRun_keep (mm := mm) (rt := rt) (by decide : X86Reg.r10 ≠ .rax) addr
    (off := 0) (width := k) (src := ds) (ws := ws)
    (by rw [sameMem]; exact imgs.holds b.regs cleanVals) (by rw [sameMem]; exact space) code
  exact ⟨u,f⟩

theorem RunningSeed.loadWords {op next env tab x z i ds post ty k o' lo hi mid dep po pk}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope mid ft live)
    (ptr : x.val i = some (.ptr ty o' lo hi))
    (out : Verify.dataOut env mid ty ds pk dep po = some z)
    (shape : WordType ty k)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor false i ds = .ok post)
    (go : RawMachine.access .w64 ft r i ds false = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  have ti := c.scope.agrees _ _ ptr
  have mi := c.scope.mem ptr
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ mi) ti
  change a.cursor.rep i = .ptr (layoutTy ty) at rep
  obtain ⟨fs,layout,len,rfl⟩ := WordAccess.split rep emit'
  obtain ⟨newScope,slots⟩ := WordAccess.outputs shape scope out
    (by intro j v hit; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ hit) layout len
  have head : SameSlots a.cursor (a.cursor.emit (.loadPrivateSpill i .r10)) := ⟨rfl,rfl⟩
  obtain ⟨names,separate,words,span⟩ := WordAccess.load (WordAccess.fieldsLayout shape layout) slots
    (h.names.same head) (sep.same head) a.layout a.src.id
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have link := site.link bd emit ((Span.emit _ _).thenDo span)
  unfold RawMachine.access at go
  rw [ti] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨⟨l,off⟩,read,go⟩ := option_bind_some go
  obtain ⟨n,_,go⟩ := option_bind_some go
  obtain ⟨bs,readBs,go⟩ := option_bind_some go
  obtain ⟨vs,dec,bind⟩ := option_bind_some go
  obtain ⟨shadow,bind',bis⟩ := h.bisim.bind bind
  obtain ⟨_,write,done⟩ := option_bind_some bind'
  cases done
  have rx := (h.bisim.ptr mi).trans read
  obtain ⟨block,get⟩ := b.regs.identified rx
  rw [h.bisim.heap] at dec readBs
  have size := SoundnessMemPack.Transfer.readSize readBs
  subst n
  obtain ⟨ws,imgs,rfl,trunc⟩ := shape.decode b.sim.heap.wellFormed dec
  obtain ⟨regs,len'⟩ := words.bind (b.regs.relayout head.words (Nat.le_of_eq head.next.symm)) imgs write
  obtain ⟨bytes,bound⟩ := b.sim.heap.read get readBs
  have e := putWords_spills s.mem ds ws
  rw [e] at regs
  have ex : Executes mm rt q s (transferCode false i k ds) (putWords s.mem ds ws) := by
    apply exec_pointer (read_ptr b.regs rx get)
    intro t same _ addr
    rw [← same]
    exact exec_readRun (by decide) addr (off := 0) (by rw [same]; exact bytes) bound len' trunc
  rw [e] at ex
  obtain ⟨_,run,active⟩ := h.privateStep link eq (bis.atExpr next) names ex regs
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace newScope,separate,run,active⟩

theorem SeedX86.stagedWork (o : Out) (x off : Nat) (wr : Bool) (tmp : X86Reg) :
    off + 8 * (o.words x).length ≤ (stage o x off wr tmp).work := by
  unfold stage
  dsimp only
  generalize (o.words x).zipIdx = es
  suffices ∀ b : Out, b.work ≤ (es.foldl (fun u (slot,i) =>
      let d := Int.ofNat (off+i*8)
      if wr then u.add [.loadPrivateSpill slot tmp, .storeMem .u64 .rsp d tmp]
      else u.add [.loadMem .u64 tmp .rsp d, .storePrivateSpill slot tmp]) b).work from
    Nat.le_trans (Nat.le_max_left _ o.work) (this (o.space (off + 8 * (o.words x).length)))
  induction es with
  | nil => exact fun _ => Nat.le_refl _
  | cons hd tl ih =>
    intro b
    rw [List.foldl_cons]
    cases hd
    cases wr <;> apply Nat.le_trans _ (ih _) <;> exact Nat.le_refl _

theorem RunningSeed.workFrames {n bs}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (fit : n ≤ a.layout.work) (len : List.length bs ≤ n)
    (eq : m = s.mem.writeSharedBytes s.sp bs) :
    ActiveFrames rt.zone prog q types a clean.heap {s with mem := m} saved clean.callStack := by
  have above : ∀ addr, s.sp + a.fn.frameBytes ≤ addr → m.read addr .u64 = s.mem.read addr .u64 := by
    intro addr lo
    rw [eq]
    let c : PhysCaller := ⟨s.pc,addr,[]⟩
    have clear : ClearOf [c] s.sp bs.length := by
      intro k mem
      rw [List.mem_singleton.mp mem]
      exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans len (Nat.le_trans fit budget.work)) _) lo)
    exact clear.saved _ c (.head _)
  obtain ⟨parent,geom,rest⟩ := h.frames
  refine ⟨parent,geom.transport above,rest.transport (.refl _) ?_⟩
  intro caller hit addr low
  exact above _ (Nat.le_trans geom.extent (Nat.le_trans (rest.lowerBound
    (fun c tail eq => Nat.le_of_eq (geom.link c tail eq)) caller hit)
    (Nat.le_trans (Nat.le_add_right _ _) low)))

theorem RunningSeed.workStep {i next out xs env actual bound names ps} {v t : PhysState}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (link : StepLink prog q s a i out xs) (eq : r.expr = .step i next)
    (bis : RegBisim bound names saved actual {clean with regs := env,expr := next})
    (ssaOut : SSA ft out names)
    (frame : WorkFrame rt.zone clean.heap s v)
    (frames : ActiveFrames rt.zone prog q types a clean.heap {s with mem := v.mem} saved clean.callStack)
    (run : Fragment mm rt q s t xs.length {v.mem with privateSpills := ps} [])
    (regs : SeedRegs clean.heap env {v.mem with privateSpills := ps} out) :
    ∃ t, PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types actual {clean with regs := env,expr := next}
        t (a.withScope a.ctx out) ft bound names saved := by
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,emit,cont,_⟩ := site.splitStep
  rw [link.emit] at emit
  cases emit
  have pos : t.pc = (clean.funcId,out.code.size) := by rw [run.pc,b.pc,link.size]
  have values : SeedRegs clean.heap env t.mem out := by rw [run.mem]; exact regs
  have image := frame.heap.spills ps
  have stack := ((StableBlocks.refl _).stack b.sim.stack frame.code frame.saved).spills ps
  have here := cont.here (q := q) (fid := clean.funcId) b.linked
  have cells : SeedCells clean.heap t.sp a.fn.frameBytes clean.hwStack := by rw [run.sp]; exact b.cells
  have keep : ActiveFrames rt.zone prog q types a clean.heap t saved clean.callStack := by
    obtain ⟨_,geom,rest⟩ := frames
    unfold ActiveFrames
    rw [run.mem,run.sp,run.bp,run.callers]
    exact ⟨_,geom.transport (fun _ _ => rfl),rest.transport (.refl _) (fun _ _ _ _ => rfl)⟩
  refine ⟨t,run.run,bis,⟨⟨⟨b.sim.program,b.sim.addresses,?_,b.sim.running,
    .body (a.withScope a.ctx out) b.linked pos here b.labels values cells,?_,?_,?_⟩,
    rfl,b.linked,pos,here,b.labels,values,cells⟩,cont,h.sim.built,h.sim.get⟩,
    ssaOut,h.workNext eq link.emit,keep,?_,h.covered,?_⟩
  · rw [run.mem]; exact image
  · rw [run.mem,run.callers]; exact stack
  · rw [run.trace]; exact b.sim.io
  · rw [run.trace]; exact b.sim.mmio
  · rw [run.mem]; change LinkedCodeImage q v.mem.code; rw [frame.code]; exact h.linked
  · rw [run.sp]; exact h.occupied

theorem RunningSeed.loadVector {op next env tab x z i ds post sh flag o' lo hi mid dep po pk}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope mid ft live)
    (ptr : x.val i = some (.ptr (.bits (.vec sh) flag) o' lo hi))
    (out : Verify.dataOut env mid (.bits (.vec sh) flag) ds pk dep po = some z)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor false i ds = .ok post)
    (fit : post.work ≤ a.layout.work)
    (go : RawMachine.access .w64 ft r i ds false = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  have ti := c.scope.agrees _ _ ptr
  have mi := c.scope.mem ptr
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ mi) ti
  change a.cursor.rep i = .ptr (layoutTy (.bits (.vec sh) flag)) at rep
  obtain ⟨fs,layout,len,rfl⟩ := WordAccess.split rep emit'
  cases layout
  cases pk <;> try contradiction
  cases ds with
  | nil => cases len
  | cons d ds =>
    cases ds <;> try cases len
    obtain ⟨_,_,bind⟩ := option_bind_some out
    obtain ⟨_,bind,done⟩ := option_bind_some bind
    cases done
    have typed : ft.valTy d = some (.bits (.vec sh)) := by
      rw [c.raw,FuncTypes.toRaw_valTy]
      exact trace.agrees.values _ _ (Verify.Ctx.bindV_val_same bind)
    let base := a.cursor.emit (.loadPrivateSpill i .r10)
    let head := (base.bind d (.vec sh.width)).add (vecCopy sh.width .r10 .rsp)
    let dst := stage head d 0 false
    have first : SameSlots a.cursor base := ⟨rfl,rfl⟩
    have same : SameSlots (a.cursor.bind d (.vec sh.width)) head :=
      (Lane.sameBind first _ _).trans (SameSlots.add _ _)
    have last : SameSlots head dst := SameSlots.stage _ _ _ _ _
    have all := same.trans last
    have slot : VectorSlot a.cursor dst d sh := h.names.ok.vector (h.names.lt typed) all
    have work := stagedWork head d 0 false .rax
    rw [Nat.zero_add,Nat.mul_comm,← last.words,slot.size] at work
    have bound := Nat.le_trans work fit
    have room := h.scratch budget bound
    have span : Span a.layout a.src.id a.cursor dst (vecInCode i sh ++ stageCode false dst d 0) := by
      have len : stageCode false dst d 0 = stageCode false head d 0 := by
        unfold stageCode
        rw [last.words]
      rw [len]
      exact (Span.emit _ _).thenDo ((Span.bind _ _ _).thenDo
        ((Span.add _ (vecCopy sh.width .r10 .rsp)).thenDo (Span.stage head d 0 false)))
    obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
    have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
    have link := site.link bd emit span
    unfold RawMachine.access at go
    rw [ti] at go
    dsimp only [Bind.bind,Option.bind] at go
    obtain ⟨⟨l,off⟩,read,go⟩ := option_bind_some go
    obtain ⟨bs,readBs,go⟩ := option_bind_some go
    obtain ⟨vs,dec,bind'⟩ := option_bind_some go
    obtain ⟨lanes,decode,dec⟩ := option_bind_some dec
    cases dec
    cases bind'
    have rx := (h.bisim.ptr mi).trans read
    obtain ⟨block,get⟩ := b.regs.identified rx
    rw [h.bisim.heap] at readBs
    have sz := SoundnessMemPack.Transfer.readSize readBs
    rw [← sz] at readBs
    have wf := decodeSimdBytes_wf decode
    have enc := encode_decode_simd decode
    subst bs
    have size := encodeSimdBytes_length wf
    obtain ⟨rd,lim⟩ := b.sim.heap.read get readBs
    have pre : Executes mm rt q s (vecInCode i sh)
        (s.mem.writeSharedBytes s.sp (encodeSimdBytes sh lanes)) := by
      apply exec_pointer (read_ptr b.regs rx get)
      intro t eq' sp addr
      rw [← eq',← sp]
      exact exec_vecCopy addr (spWord t) size (by rw [eq']; exact rd) lim
        (by rw [eq',sp,size]; exact room.1)
    obtain ⟨t,f⟩ := pre link.code.left
    have frame := WorkFrame.write b.sim.heap room (Nat.le_of_eq size) f.mem
    have frames := h.workFrames budget bound (Nat.le_of_eq size) f.mem
    obtain ⟨v,ps,g,regs⟩ := stageOut (mm := mm) (rt := rt) slot
      ((StableBlocks.refl _).regs b.regs frame.spills) wf
      (by rw [f.mem,f.sp]; exact BytesAt.written _ _ _)
      (by rw [f.sp]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1)
      (link.code.right f.pc)
    obtain ⟨_,run,active⟩ := h.workStep link eq ((h.bisim.put d (.vec sh lanes)).atExpr next)
      ((h.names.bind typed).same all) frame frames (by rw [List.length_append]; exact f.join g) regs
    exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace (scope.bind bind typed),
      (sep.bind h.names.ok _ _).same all,run,active⟩

theorem RunningSeed.storeVector {op next env tab x z i ds post sh flag o' lo hi mid tok}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (scope : LiveScope mid ft live)
    (ptr : x.val i = some (.ptr (.bits (.vec sh) flag) o' lo hi))
    (input : Verify.dataIn env mid (.bits (.vec sh) flag) ds tok = some z)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor true i ds = .ok post)
    (fit : post.work ≤ a.layout.work)
    (go : RawMachine.access .w64 ft r i ds true = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  have ti := c.scope.agrees _ _ ptr
  have mi := c.scope.mem ptr
  obtain ⟨_,rep⟩ := h.names.rep (h.bisim.scope _ mi) ti
  change a.cursor.rep i = .ptr (layoutTy (.bits (.vec sh) flag)) at rep
  obtain ⟨fs,layout,len,rfl⟩ := WordAccess.split rep emit'
  cases layout
  cases ds with
  | nil => cases len
  | cons d ds =>
    cases ds <;> try cases len
    obtain ⟨_,gd,done⟩ := option_bind_some input
    cases done
    have args := (Bool.and_eq_true_iff.mp (passedGuard gd)).2
    have typed : z.val d = some (.bits (.vec sh)) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1
    have md := scope.mem typed
    obtain ⟨n,shape,_⟩ := h.names.vector (h.bisim.scope _ md) (scope.agrees _ _ typed)
    let base := a.cursor.emit (.loadPrivateSpill i .r10)
    let dst := (stage base d 0 true).add (vecCopy sh.width .rsp .r10)
    have first : SameSlots a.cursor base := ⟨rfl,rfl⟩
    have same : SameSlots a.cursor dst :=
      (first.trans (SameSlots.stage _ _ _ _ _)).trans (SameSlots.add _ _)
    have width : 8 * (base.words d).length = sh.byteSize := by
      rw [first.words,shape,List.length_cons,List.length_range',SimdShape.byteSize]
      cases sh.width <;> rfl
    have work := stagedWork base d 0 true .rax
    rw [Nat.zero_add,width] at work
    have bound := Nat.le_trans work fit
    have room := h.scratch budget bound
    have span : Span a.layout a.src.id a.cursor dst (vecOutCode a.cursor i d sh) :=
      (Span.emit _ _).thenDo ((Span.stage base d 0 true).thenDo (Span.add _ _))
    obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
    have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
    have link := site.link bd emit span
    unfold RawMachine.access at go
    rw [ti] at go
    dsimp only [Bind.bind,Option.bind] at go
    obtain ⟨⟨l,off⟩,read,go⟩ := option_bind_some go
    obtain ⟨vs,vals,go⟩ := option_bind_some go
    obtain ⟨bs,enc,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,write,go⟩ := option_bind_some go
    cases go
    have rx := (h.bisim.ptr mi).trans read
    obtain ⟨block,get⟩ := b.regs.identified rx
    rw [h.bisim.heap] at write
    rw [RawMachine.values,Verify.mapM_cons] at vals
    obtain ⟨v,read,done⟩ := option_bind_some vals
    cases done
    change RawMachine.encodeElem .w64 r.heap (.bits (.vec sh) flag) [v] = some bs at enc
    cases v <;> try cases enc
    rename_i sh' lanes
    change (if decide (sh' = sh) && wfVec sh lanes then some (encodeSimdBytes sh lanes) else none) = some bs at enc
    split at enc
    · rename_i ok
      cases of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      cases enc
      have src := (h.bisim.regs.agree _ md).trans read
      have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
      have size := encodeSimdBytes_length wf
      let bytes := encodeSimdBytes sh lanes
      let tmp := s.mem.writeSharedBytes s.sp bytes
      let t' := {s with mem := tmp}
      have frame : WorkFrame rt.zone clean.heap s t' :=
        WorkFrame.write b.sim.heap room (Nat.le_of_eq size) rfl
      have frames := h.workFrames budget bound (Nat.le_of_eq size) (rfl : tmp = _)
      refine h.storeAfter budget eq c sep check trace scope link same get write frame frames ?_
      intro space _
      apply exec_pointer (read_ptr b.regs rx get)
      intro t sameMem sp addr code
      obtain ⟨p,f,keep⟩ := stageIn (s := t) (mm := mm) (rt := rt) (off := 0)
        (by rw [sameMem]; exact b.regs : SeedRegs clean.heap clean.regs t.mem a.cursor) src
        (by rw [sp,sameMem]; exact room.1) code.left
      have mem : p.mem = tmp := by rw [f.mem,sameMem,sp]; rfl
      have bp : p.sp = s.sp := f.sp.trans sp
      have ex := exec_vecCopy (q := q) (mm := mm) (rt := rt) (spWord p) (keep.trans addr)
        (w := sh.width) size (by rw [mem,bp]; exact BytesAt.written _ _ _)
        (by rw [bp,size]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1)
        (by rw [mem]; exact space)
      rw [mem] at ex
      obtain ⟨v,g⟩ := ex (code.right f.pc)
      rw [List.length_append]
      exact ⟨v,f.join g⟩
    · cases enc

theorem RunningSeed.readAccess {op next env tab x z i ds post one cap ts feat dest pk}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (verify : (do
      let (t,d,po,mid) ← Verify.access env x i one cap ts feat dest false
      Verify.dataOut env mid t ds pk d po) = some z)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor false i ds = .ok post)
    (fit : post.work ≤ a.layout.work)
    (go : RawMachine.access .w64 ft r i ds false = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  obtain ⟨⟨ty,dep,po,mid⟩,acc,out⟩ := option_bind_some verify
  obtain ⟨⟨_,_,_,ptr⟩,scope⟩ := c.scope.access acc
  have classify : (∃ k, WordType ty k) ∨ ∃ sh flag, ty = .bits (.vec sh) flag := by
    cases ty with
    | data => cases pk <;> cases out
    | pack => exact .inl ⟨_,.pack⟩
    | bits rep flag =>
      cases rep with
      | int => exact .inl ⟨_,.int⟩
      | float w => cases w; exact .inl ⟨_,.f32⟩; exact .inl ⟨_,.f64⟩
      | vec => exact .inr ⟨_,_,rfl⟩
  rcases classify with ⟨_,shape⟩|⟨_,_,rfl⟩
  · exact h.loadWords eq c sep check trace scope ptr out shape emit emit' go
  · exact h.loadVector eq c sep budget check trace scope ptr out emit emit' fit go

theorem RunningSeed.writeAccess {op next env tab x z i ds post one cap ts feat dest tok}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (check : Verify.step env x (.mem op) = some z)
    (trace : CheckedExpr env a.src tab z next)
    (verify : (do
      let (t,_,_,mid) ← Verify.access env x i one cap ts feat dest true
      Verify.dataIn env mid t ds tok) = some z)
    (emit : SeedX86.step prog a.cursor (.mem op) = .ok post)
    (emit' : transfer prog a.cursor true i ds = .ok post)
    (fit : post.work ≤ a.layout.work)
    (go : RawMachine.access .w64 ft r i ds true = some y) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x {y with expr := next} := by
  obtain ⟨⟨ty,dep,po,mid⟩,acc,input⟩ := option_bind_some verify
  obtain ⟨⟨_,_,_,ptr⟩,scope⟩ := c.scope.access acc
  have classify : (∃ k, WordType ty k) ∨ ∃ sh flag, ty = .bits (.vec sh) flag := by
    cases ty with
    | data => cases input
    | pack => exact .inl ⟨_,.pack⟩
    | bits rep flag =>
      cases rep with
      | int => exact .inl ⟨_,.int⟩
      | float w => cases w; exact .inl ⟨_,.f32⟩; exact .inl ⟨_,.f64⟩
      | vec => exact .inr ⟨_,_,rfl⟩
  rcases classify with ⟨_,shape⟩|⟨_,_,rfl⟩
  · obtain ⟨liveArgs,new⟩ := scope.dataIn input
    exact h.storeWords eq c sep budget check trace new ptr liveArgs shape emit emit' go
  · exact h.storeVector eq c sep budget check trace scope ptr input emit emit' fit go

inductive MemoryAccess : MemOp → Prop where
  | load {i one cap ts feat ds pk} : MemoryAccess (.load i one cap ts feat ds pk)
  | take {i one cap j ts feat ds pk} : MemoryAccess (.take i one cap j ts feat ds pk)
  | store {i one cap ts feat ds} : MemoryAccess (.store i one cap ts feat ds)
  | put {i one cap j ts feat ds tok} : MemoryAccess (.put i one cap j ts feat ds tok)

theorem RunningSeed.access {op next env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem op) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem op) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (work : WorkBound prog a clean.expr) (kind : MemoryAccess op) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,emit,_⟩ := site.splitStep
  rw [← h.bisim.expr,eq] at work
  have fit := (work.step b.sim.program.closed emit).1
  cases kind with
  | load => rw [RawMachine.memory,b.sim.program.width] at go; exact h.readAccess (dest := none) eq c sep budget check trace check emit emit fit go
  | take => rw [RawMachine.memory,b.sim.program.width] at go; exact h.readAccess eq c sep budget check trace check emit emit fit go
  | store => rw [RawMachine.memory,b.sim.program.width] at go; exact h.writeAccess (dest := none) (tok := none) eq c sep budget check trace check emit emit fit go
  | put => rw [RawMachine.memory,b.sim.program.width] at go; exact h.writeAccess eq c sep budget check trace check emit emit fit go

namespace PackedAccess
open SoundnessMemPack

def Single (rep : Rep) := rep ≠ .erased ∧ ∀ w n, rep ≠ .vec w n

theorem packWords {pd pid arm} (program : SeedProgram prog q)
    (get : prog.packs.lookup? pid = some pd) (mem : arm ∈ pd.arms) : wordArm arm = true := by
  have lo := program.lowered
  unfold lowerSeedX86 at lo
  split at lo <;> try contradiction
  split at lo <;> try contradiction
  have all : wordPacks prog.packs = true := by assumption
  have read {ps : PackTable} (ok : wordPacks ps = true) (hit : ps.lookup pid = some pd) :
      pd.arms.all wordArm = true := by
    induction ps with
    | nil => cases hit
    | cons p ps ih =>
      obtain ⟨hd,tl⟩ := (Bool.and_eq_true _ _).mp ok
      dsimp only [List.lookup] at hit
      split at hit
      · cases hit; exact hd
      · exact ih tl hit
  have each {arms : List PackArm} (ok : arms.all wordArm = true) :
      ∀ a ∈ arms, wordArm a = true := by
    induction arms with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      exact List.forall_mem_cons.mpr ⟨ok.1,ih ok.2⟩
  exact each (read all get) arm mem

theorem single {env pd arm} (ok : Verify.validArm env pd arm = true)
    (small : wordArm arm = true) :
    ∀ ty ∈ arm.valTypes, Single (valRep ty) := by
  unfold Verify.validArm at ok
  have present {u : Option Unit} (h : u.isSome = true) : ∃ v, u = some v := by
    cases u with
    | none => cases h
    | some v => exact ⟨v,rfl⟩
  have absent {xs : List (ValTy PackPool)} {p : ValTy PackPool → Bool}
      (h : (!xs.any p) = true) : ∀ t ∈ xs, ¬p t = true := by
    induction xs with
    | nil => intro _ m; cases m
    | cons t xs ih =>
      rw [List.any_cons] at h
      cases eq : p t <;> rw [eq] at h
      · exact List.forall_mem_cons.mpr ⟨(fun e => by rw [eq] at e; cases e),ih h⟩
      · cases h
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have nz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passedGuard gd)).1).2
  unfold wordArm at small
  intro ty m
  have zero := absent nz _ m
  have vec := absent small _ m
  cases ty <;> try exact False.elim (zero rfl)
  case bits r =>
    cases r with
    | vec => exact False.elim (vec rfl)
    | int => exact ⟨(by intro e; cases e),(by intros _ _ e; cases e)⟩
    | float w => cases w <;> exact ⟨(by intro e; cases e),(by intros _ _ e; cases e)⟩
  all_goals exact ⟨(by intro e; cases e),(by intros _ _ e; cases e)⟩

theorem words {o : Out} {i} (inv : SSA ft o ssa) (known : i ∈ ssa)
    {t} (typed : ft.valTy i = some t) (width : Single (valRep t)) :
    o.words i = [i] := by
  obtain ⟨_,rep⟩ := inv.rep known typed
  rw [Out.words,rep]
  generalize valRep t = b at width ⊢
  cases b <;> try rfl
  · exact False.elim (width.1 rfl)
  · exact False.elim (width.2 _ _ rfl)

theorem flat {o : Out} {ds vs} (regs : SeedRegs clean.heap clean.regs m o)
    (vals : RawMachine.values clean ds = some vs)
    (shape : ∀ i ∈ ds, o.words i = [i]) :
    ∀ v ∈ vs, v ≠ .zeroSlot ∧ ∀ sh lanes, v ≠ .vec sh lanes := by
  unfold RawMachine.values at vals
  induction ds generalizing vs with
  | nil => cases vals; intro _ hit; cases hit
  | cons i ds ih =>
    rw [Verify.mapM_cons] at vals
    obtain ⟨v,get,vals⟩ := option_bind_some vals
    obtain ⟨_,read,done⟩ := option_bind_some vals
    cases done
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp shape
    refine List.forall_mem_cons.mpr ⟨⟨?_,regs.small get (.inr first)⟩,ih read rest⟩
    intro eq
    subst v
    have e : o.words i = [] := (regs _ _ get).2
    rw [first] at e
    cases e

end PackedAccess

namespace PackedAccess
open SoundnessMemPack

theorem armRep {env pd arm ps w vals zeros caps}
    (small : wordArm arm = true)
    (ok : Verify.validArm env pd arm = true)
    (run : Verify.armTypes ps arm w [] = some (vals,zeros,caps)) :
    ∀ v ∈ vals, Single (valRep v) := by
  intro v hit
  obtain ⟨i,get⟩ := List.getElem?_of_mem hit
  have inv := armInv run
  have lt := List.getElem?_eq_some_iff.mp get
  obtain ⟨bound,_⟩ := lt
  rw [inv.count] at bound
  obtain ⟨t,read,dep⟩ := inv.value i _ (List.getElem?_eq_getElem bound)
  cases Option.some.inj (read.symm.trans get)
  change Verify.depVal false _ = some _ at dep
  rw [depFalse] at dep
  cases dep
  rw [armValue,valRep_subst]
  have eq {P Q : Type} (f : P → Q) (t : ValTy P) :
      valRep (t.mapPool f) = valRep t := by
    cases t with
    | ptr ty => exact congrArg Rep.ptr (layoutTy_map _ ty)
    | _ => rfl
  rw [eq]
  exact single ok small _ (List.getElem_mem _)

theorem args {x ts src} {o : Out}
    (scope : LiveScope x ft live) (inv : SSA ft o ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ok : x.args src ts = true) (flat : ∀ v ∈ ts, Single (valRep v)) :
    ∀ i ∈ src, o.words i = [i] := by
  induction src generalizing ts with
  | nil => intro _ m; cases m
  | cons i src ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : x.val i = some t := of_decide_eq_true all.1
      obtain ⟨one,rest⟩ := List.forall_mem_cons.mp flat
      refine List.forall_mem_cons.mpr ⟨words inv (sub i (scope.mem head)) (scope.agrees _ _ head) one,?_⟩
      exact ih (ts := ts) (Bool.and_eq_true_iff.mpr
        ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩) rest

theorem fresh {x z pd id ps pv tag ds tok}
    (run : Verify.packOut x pd id ps pv tag ds tok false = some z) :
    (∀ i ∈ ds, x.vs.size ≤ i) ∧ (∀ i ∈ tag.toList, x.vs.size ≤ i) := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨v,tagged,run⟩ := option_bind_some run
  obtain ⟨_,bind,_⟩ := option_bind_some run
  have dense := Port.seq (f := fun _ j => .packSlot id ps pv j false .own) (xs := ds.zipIdx) bind
  have eq (xs : List Nat) (n) : (xs.zipIdx n).map Prod.fst = xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons i xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
  rw [eq] at dense
  have same : u.vs = x.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]
  rw [← same]
  cases tag with
  | none => cases tagged; exact ⟨fun i m => (dense.bounds i m).1,fun _ m => nomatch m⟩
  | some d =>
    obtain ⟨_,hit,done⟩ := option_bind_some tagged
    cases done
    refine ⟨fun i m => Nat.le_trans ?_ (dense.bounds i m).1,?_⟩
    · rw [Verify.Ctx.bindV_size hit]; exact Nat.le_succ _
    · intro i m
      rw [List.mem_singleton.mp m,(Verify.Ctx.bindV_inv hit).1]; exact Nat.le_refl _

end PackedAccess

theorem SeedX86.SSA.plain {o : Out} {d : VReg}
    (inv : SSA ft o ssa) {ty} (typed : ft.valTy d = some ty) (kind : valRep ty = .int .u64) :
    o.rep d = .int .u64 ∧ SSA ft o (d :: ssa) := by
  have rep : o.rep d = .int .u64 := by
    have member (xs : List VReg) : d ∈ xs ∨ d ∉ xs := by
      induction xs with
      | nil => exact .inr List.not_mem_nil
      | cons x xs ih =>
        rw [List.mem_cons]
        cases Nat.decEq d x with
        | isTrue eq => exact .inl (.inl eq)
        | isFalse ne => exact ih.imp Or.inr (fun miss hit => miss (hit.resolve_left ne))
    rcases member ssa with yes | no
    · obtain ⟨_,eq⟩ := inv.rep yes typed
      rw [kind] at eq; exact eq
    · exact inv.fresh d no
  refine ⟨rep,inv.ok,inv.size,?_,?_⟩
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact ⟨_,o,typed,by rw [kind]; exact rep⟩
    · exact inv.known j old
  · intro j no
    exact inv.fresh _ (fun hit => no (.tail _ hit))

namespace PackedAccess
variable {cur : Out} {src ds : List VReg}
def Plain (ft : RawFuncTypes) (ds : List VReg) :=
  ∀ i ∈ ds, ∃ t, ft.valTy i = some t ∧ valRep t = .int .u64

def zeroFill (cur : Out) (ds : List VReg) := ds.foldl (fun u d => u.lit d 0) cur

theorem pad (inv : SSA ft cur ssa) (sep : Separate cur) (plain : Plain ft ds)
    (final : Out) (fid : FuncId) :
    let dst := zeroFill cur ds
    SSA ft dst (ds.reverse ++ ssa) ∧ Separate dst ∧ WordSlots cur ds dst ∧
    Span final fid cur dst (padCode ds) := by
  induction ds generalizing cur ssa with
  | nil => exact ⟨inv,sep,.nil,Span.empty rfl rfl⟩
  | cons d ds ih =>
    obtain ⟨ty,typed,kind⟩ := plain _ (.head _)
    obtain ⟨rep,names⟩ := inv.plain typed kind
    let ops := [PhysInstr.movImm .rax 0,.storePrivateSpill d .rax]
    have same := SameSlots.add cur ops
    have slot := same.update (inv.ok.unchanged (inv.lt typed) (ks := [d]) (by rw [Out.words,rep]))
    obtain ⟨ok,disjoint,slots,span⟩ := ih (names.same same) (sep.same same)
      (fun i m => plain i (.tail _ m))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨ok,disjoint,.cons slot slots,(Span.add _ ops).thenDo span⟩

def copySlots (cur : Out) (src ds : List VReg) :=
  (src.zip ds).foldl (fun u (x,d) => u.alias x d (.int .u64)) cur

theorem fill (inv : SSA ft cur ssa) (sep : Separate cur) (plain : Plain ft ds)
    (shape : ∀ i ∈ src, cur.words i = [i])
    (fresh : ∀ i ∈ ds, i ∉ src) (len : src.length ≤ ds.length)
    (final : Out) (fid : FuncId) :
    let mid := copySlots cur src ds
    let dst := zeroFill mid (ds.drop src.length)
    SSA ft dst (ds.reverse ++ ssa) ∧ Separate dst ∧ WordSlots cur (ds.take src.length) mid ∧
      WordSlots mid (ds.drop src.length) dst ∧
      Span final fid cur dst (copies src (ds.take src.length) ++ padCode (ds.drop src.length)) := by
  induction src generalizing cur ds ssa with
  | nil =>
    obtain ⟨ok,disjoint,slots,span⟩ := pad inv sep plain final fid
    exact ⟨ok,disjoint,.nil,slots,span⟩
  | cons i src ih =>
    cases ds with
    | nil => cases len
    | cons d ds =>
      obtain ⟨ty,typed,kind⟩ := plain _ (.head _)
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp shape
      let dst := cur.bind d (.int .u64)
      let ops := copyCode i d
      have slot := inv.ok.scalar (inv.lt typed) (.int .u64)
        (by intro e; cases e) (by intros _ _ e; cases e)
      have eq : cur.alias i d (.int .u64) = dst.add ops := by
        rw [Out.alias,first]; dsimp only; rw [slot.shape]; rfl
      have same := SameSlots.add dst ops
      have names := inv.bind typed
      rw [kind] at names
      have hd := same.update slot
      obtain ⟨ok,disjoint,slots,zeros,span⟩ := ih (names.same same)
        ((sep.bind inv.ok d _).same same) (ds := ds) (fun j m => plain j (.tail _ m))
        (fun j m => (hd.keep j (fun e => fresh d (.head _) (e ▸ List.Mem.tail i m))).trans (tail j m))
        (fun j m hit => fresh j (.tail _ m) (.tail _ hit)) (Nat.le_of_succ_le_succ len)
      dsimp only [copySlots,List.zip_cons_cons,List.foldl_cons,List.length_cons,List.take_succ_cons,
        List.drop_succ_cons]
      rw [eq,List.reverse_cons,List.append_assoc,List.singleton_append,copies,List.zip_cons_cons,List.flatMap_cons,List.append_assoc]
      exact ⟨ok,disjoint,.cons hd slots,zeros,
        (Span.bind cur d (.int .u64)).thenDo ((Span.add _ ops).thenDo span)⟩
end PackedAccess

namespace PackedAccess
variable {cur dst : Out} {src ds : List VReg} {tag : Option VReg} {arm pid : Nat}

def tagCode (tag : Option VReg) (arm : Nat) : List PhysInstr :=
  match tag with
  | none => []
  | some t => [.movImm .rax (UInt64.ofNat arm),.storePrivateSpill t .rax]

def put (r : RawState) (tag : Option VReg) (arm : Nat) :=
  match tag with
  | none => r
  | some d => RawMachine.put r d (RawMachine.num arm)

theorem tagged (h : RegBisim live ssa saved r clean) :
    RegBisim (tag.toList ++ live) (tag.toList ++ ssa) saved (put r tag arm) (put clean tag arm) := by
  cases tag with
  | none => exact h
  | some d => exact h.put _ _

theorem before {vs} (free : ∀ i ∈ tag.toList, i ∉ ds)
    (bind : RawMachine.bind r ds vs = some y) :
    RawMachine.bind (put r tag arm) ds vs = some (put y tag arm) := by
  cases tag with
  | none => exact bind
  | some d =>
    have commute {env env' : RegEnv} {ds vs} (fresh : d ∉ ds)
        (eq : RawMachine.bindVals env ds vs = some env') :
        RawMachine.bindVals (env.insert d (RawMachine.num arm)) ds vs =
          some (env'.insert d (RawMachine.num arm)) := by
      induction ds generalizing env vs with
      | nil => cases vs <;> cases eq; rfl
      | cons j ds ih =>
        cases vs with
        | nil => cases eq
        | cons v vs =>
          rw [List.mem_cons,not_or] at fresh
          rw [RawMachine.bindVals,SortedMap.insert_insert_comm _ fresh.1]
          exact ih fresh.2 eq
    obtain ⟨env,write,done⟩ := option_bind_some bind
    cases done
    unfold RawMachine.bind
    dsimp only [put,RawMachine.put]
    rw [commute (free _ (.head _)) write]
    rfl

theorem prefixLayout (inv : SSA ft cur ssa) (sep : Separate cur)
    (plain : Plain ft tag.toList) (fresh : ∀ i ∈ tag.toList, i ∉ src)
    (shape : ∀ i ∈ src, cur.words i = [i])
    (regs : SeedRegs clean.heap clean.regs s.mem cur)
    {ws} (read : Holds s.mem src ws) (arm : Nat) (final : Out) (fid : FuncId) :
    let mid := cur.add (tagCode tag arm)
    ∃ mem, SSA ft mid (tag.toList ++ ssa) ∧ Separate mid ∧
      (∀ i ∈ src, mid.words i = [i]) ∧ Span final fid cur mid (tagCode tag arm) ∧
      Executes mm rt q s (tagCode tag arm) mem ∧ Holds mem src ws ∧
      SeedRegs clean.heap (put clean tag arm).regs mem mid ∧
      (∀ ps, ({mem with privateSpills := ps} : PhysMem) = {s.mem with privateSpills := ps}) := by
  cases tag with
  | none => exact ⟨_,inv,sep,shape,Span.empty rfl rfl,exec_nil,read,regs,fun _ => rfl⟩
  | some d =>
    obtain ⟨ty,typed,kind⟩ := plain _ (.head _)
    obtain ⟨rep,names⟩ := inv.plain typed kind
    have same := SameSlots.add cur (tagCode (some d) arm)
    have slot := same.update (inv.ok.unchanged (inv.lt typed) (ks := [d]) (by rw [Out.words,rep]))
    exact ⟨_,names.same same,sep.same same,fun i m => (same.words i).trans (shape i m),
      Span.add _ _,exec_const _ _,read.write (fresh d (.head _)) _,regs.word slot _,fun _ => rfl⟩

theorem emission {pd} (get : prog.packs.lookup? pid = some pd)
    (tagged : tag.isSome = decide (pd.disc = .tag))
    (ok : makePack prog cur pid arm tag ds src = .ok dst) :
    zeroFill (copySlots (cur.add (tagCode tag arm)) src ds) (ds.drop src.length) = dst := by
  rw [makePack,pack,get] at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  case h_2 => cases ok
  split at ok
  · cases tag <;> cases disc : pd.disc <;> rw [disc] at tagged ok <;> try cases tagged
    all_goals dsimp only [Bind.bind,Except.bind] at ok
    all_goals first | (cases ok; rfl; done) | split at ok
    all_goals cases ok <;> rfl
  · cases ok
end PackedAccess

open PackedAccess in
theorem RunningSeed.mkPack {pid pools arm pv wit tag ds tok src zs caps next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.mkPack pid pools arm pv wit tag ds tok src zs caps)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.mkPack pid pools arm pv wit tag ds tok src zs caps)) next)
      env tab x)
    (sep : Separate a.cursor) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨pd,get,edge⟩ := option_bind_some check
  obtain ⟨ar,sel,edge⟩ := option_bind_some edge
  obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨⟨vals,zeros,outs⟩,run,edge⟩ := option_bind_some edge
  obtain ⟨_,gd,edge⟩ := option_bind_some edge
  obtain ⟨mid,cons,out⟩ := option_bind_some edge
  have scope : LiveScope mid ft live :=
    c.scope.rebase (by intro j; unfold Verify.Ctx.val; rw [GhostScope.useCaps cons])
  obtain ⟨newScope,plain,tags⟩ := scope.packOutputs out
    (by intro j v hit; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ hit)
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have packs := SoundnessMemPack.checkedPacks c.index b.sim.program.verified
  have ok := (Verify.Static.pack_valid c.index packs get).2 ar
    (List.mem_of_getElem? ((Verify.listGet_eq ..).symm.trans sel))
  have args := (Bool.and_eq_true_iff.mp (passedGuard gd)).1
  have shape := PackedAccess.args c.scope h.names h.bisim.scope args (armRep
    (packWords b.sim.program ((Verify.index_packs c.index pid).symm.trans get)
      (List.mem_of_getElem? ((Verify.listGet_eq ..).symm.trans sel))) ok run)
  have liveArgs := c.scope.args args
  obtain ⟨freeT,freeS⟩ := fresh out
  have disjoint : ∀ i ∈ ds, i ∉ src := fun i m hit =>
    Nat.not_le_of_lt (scope.bound (liveArgs _ hit)) (freeT i m)
  have free : ∀ i ∈ tag.toList, i ∉ src := fun i m hit =>
    Nat.not_le_of_lt (scope.bound (liveArgs _ hit)) (freeS i m)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  have get' := (Verify.index_packs c.index pid).symm.trans get
  rw [RawMachine.memory,get'] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨_,test,go⟩ := option_bind_some go
  obtain ⟨vs,read,go⟩ := option_bind_some go
  obtain ⟨u,bind,done⟩ := option_bind_some go
  cases done
  have vals : RawMachine.values clean src = some vs := (h.bisim.regs.reads liveArgs).trans read
  obtain ⟨ws,holds,imgs⟩ := read_many b.regs vals (flat b.regs vals shape)
  obtain ⟨mem,inv,distinct,unchanged,pre,exec,rd,regs,spills⟩ :=
    prefixLayout (mm := mm) (rt := rt) (q := q) h.names sep tags free shape b.regs holds arm a.layout a.src.id
  obtain ⟨sz,len⟩ := Bool.and_eq_true_iff.mp (passedGuard test)
  have le : src.length ≤ ds.length := by rw [Nat.beq_eq.mp sz]; exact of_decide_eq_true len
  obtain ⟨names,separate,slots,pad,span⟩ := fill inv distinct plain unchanged disjoint le a.layout a.src.id
  obtain ⟨_,gd,_⟩ := option_bind_some out
  have tagEq := eq_of_beq (Bool.and_eq_true_iff.mp (passedGuard gd)).2
  obtain ⟨post,emit,_⟩ := site.splitStep
  have placement := emission (cur := a.cursor) (src := src) (ds := ds) (arm := arm) (dst := post)
    get' tagEq emit
  subst post
  let op := MemOp.mkPack pid pools arm pv wit tag ds tok src zs caps
  have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
    ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
  have link := site.link bd emit (pre.thenDo span)
  obtain ⟨shadow,bind',bis⟩ := (tagged (tag := tag) (arm := arm) h.bisim).bind
    (before (SoundnessMemPack.Port.slotsDistinct out).2 bind)
  obtain ⟨_,write,done⟩ := option_bind_some bind'
  cases done
  obtain ⟨ps,e,write',ex,image⟩ := slots.copy (mm := mm) (rt := rt) (q := q) regs rd imgs
    (by rw [List.length_take,Nat.min_eq_left le]) (fun i m => disjoint _ (List.mem_of_mem_take m))
    (fun _ _ regs => pad.pad regs)
  rw [List.take_append_drop,List.length_drop,← (Verify.mapM_inv read).1] at write'
  cases Option.some.inj (write.symm.trans write')
  have action := exec.thenDo ex
  rw [spills] at image action
  cases tag <;> obtain ⟨_,run,new⟩ := h.privateStep link eq (bis.atExpr next) names action image
  all_goals exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace newScope,separate,run,new⟩

theorem LexicalCall.zipNames {ds : List VReg} {ts : List (ValTy PoolRef)} (len : ds.length = ts.length) :
    (ds.zip ts).map Prod.fst = ds := by
  induction ds generalizing ts with
  | nil => rfl
  | cons d ds ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      rw [List.zip_cons_cons,List.map_cons,ih (Nat.succ.inj len)]

namespace OpenAccess
open Verify SoundnessMemPack

theorem mapLayout {P Q : Type} {f : P → Option Q} {t u}
    (ok : elemMapPoolM f t = some u) : layoutTy u = layoutTy t := by
  have mapped {ps : List P} {qs} (run : ps.mapM f = some qs) :
      qs.map (fun _ => PoolRef.static) = ps.map (fun _ => PoolRef.static) := by
    induction ps generalizing qs with
    | nil => cases run; rfl
    | cons hd tl ih =>
      rw [Verify.mapM_cons] at run
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,tail,done⟩ := option_bind_some run
      cases done
      rw [List.map_cons,List.map_cons,ih tail]
  cases t with
  | bits => cases ok; rfl
  | data tid =>
    obtain ⟨_,run,done⟩ := option_bind_some ok; cases done
    exact congrArg (fun qs => ElemTy.data tid qs) (mapped run)
  | pack pid _ reps =>
    obtain ⟨_,run,done⟩ := option_bind_some ok; cases done
    exact congrArg (fun qs => ElemTy.pack pid qs reps) (mapped run)

theorem readOnly {env pool ps arm quant deps v i t}
    (run : Ro.value env pool ps arm quant deps (v,i) = some t) : valRep t = valRep v := by
  cases v <;> try (cases run <;> rfl)
  case ptr =>
    rename_i _ o _ _
    cases o with
    | cell =>
      obtain ⟨_,_,_,_,_,_,m,rfl⟩ := Ro.cell_ptr run
      exact congrArg Rep.ptr (mapLayout m)
    | pool =>
      obtain ⟨_,_,m,_,rfl⟩ := Ro.pool_ptr run
      exact congrArg Rep.ptr (mapLayout m)
  case packTag =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_tag run
    rfl
  case packSlot =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_slot run
    rfl
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; rfl

theorem mapped {ps w v dep t}
    (run : depVal dep (armValue ps w v) = some t) : valRep t = valRep v := by
  have rep {v : V} (run : depVal dep v = some t) : valRep t = valRep v := by
    cases v <;> try (cases run; rfl)
    case ptr => rename_i _ o _ _; cases o <;> cases run <;> rfl
    all_goals cases dep <;> cases run <;> rfl
  rw [rep run,armValue,valRep_subst]
  cases v with
  | ptr ty => exact congrArg Rep.ptr (layoutTy_map _ ty)
  | _ => rfl
end OpenAccess

section PackProjection
namespace OpenAccess
open Verify SoundnessMemPack

theorem projection {env pd arm ps quant deps owner vals zeros caps}
    (ok : validArm env pd arm = true)
    (run : Opening.projectArm env arm ps quant deps owner = some (vals,zeros,caps)) :
    vals.map valRep = arm.valTypes.map valRep ∧ ∀ t ∈ zeros, valRep t = .erased := by
  have byIndex (n : vals.length = arm.valTypes.length)
      (each : ∀ (i : Nat) v, arm.valTypes[i]? = some v →
        ∃ t, vals[i]? = some t ∧ valRep t = valRep v) : vals.map valRep = arm.valTypes.map valRep := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map,List.getElem?_map]
    cases get : arm.valTypes[i]? with
    | none => rw [List.getElem?_eq_none (n ▸ List.getElem?_eq_none_iff.mp get)]; rfl
    | some v =>
      obtain ⟨_,hit,eq⟩ := each i v get
      rw [hit,Option.map_some,eq]; rfl
  cases owner with
  | own =>
    obtain ⟨w,_,run⟩ := option_bind_some run
    have inv := armInv run
    refine ⟨byIndex inv.count ?_,?_⟩
    · intro i v hit
      obtain ⟨_,get,e⟩ := inv.value _ _ hit
      exact ⟨_,get,mapped e⟩
    rw [inv.zero]
    intro t m
    obtain ⟨i,get⟩ := List.getElem?_of_mem m
    rw [List.getElem?_map] at get
    cases v : arm.zeroValWits[i]? <;> rw [v] at get <;> cases get
    have zero := (armFacts ok).2.1 _ (List.mem_of_getElem? v)
    rw [armValue,valRep_subst]
    rename_i ty
    cases ty <;> first | rfl | cases zero
  | ro pool =>
    have proj := roArmTypes_sound run
    have vs := mapM_inv proj.values
    refine ⟨byIndex (vs.1.trans List.length_zipIdx) ?_,?_⟩
    · intro i v hit
      obtain ⟨_,get,step⟩ := vs.2 i (v,i) (by rw [List.getElem?_zipIdx,hit,Nat.zero_add]; rfl)
      exact ⟨_,get,readOnly step⟩
    suffices ∀ xs acc, (∀ t ∈ acc, valRep t = .erased) →
        List.foldlM (fun acc t => Ro.witness arm quant t acc) acc xs = some zeros →
        ∀ t ∈ zeros, valRep t = .erased from
      this _ [] (fun _ m => nomatch m) proj.witnesses
    intro xs
    induction xs with
    | nil => intro acc va eq; cases eq; exact va
    | cons t xs ih =>
      intro acc va step
      rw [List.foldlM_cons] at step
      obtain ⟨next,get,tail⟩ := option_bind_some step
      apply ih next _ tail
      cases t <;> try cases get
      case align =>
        rw [Ro.witness] at get; split at get <;> cases get
        exact va
      all_goals exact List.forall_mem_cons.mpr ⟨rfl,va⟩

end OpenAccess
end PackProjection

namespace OpenAccess
open Verify SoundnessMemPack

theorem sources {x z pd id ps pv tag ds tok deps po} {cursor : Out}
    (scope : LiveScope x ft live) (inv : SSA ft cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (run : packIn x pd id ps pv tag ds tok = some (deps,po,z)) :
    ∀ i ∈ ds, cursor.words i = [i] := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag id ps pv o)))
        Opening.slotDeps x id ps pv ds o >>= Opening.afterSlots x pd id ps pv tok o)
          = some (deps,po,z)) : ∀ i ∈ ds, cursor.words i = [i] := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,values,_⟩ := option_bind_some step
    unfold Opening.slotDeps at values
    intro i hit
    obtain ⟨j,get⟩ := List.getElem?_of_mem hit
    obtain ⟨_,_,check⟩ := (mapM_inv values).2 j (i,j) (by rw [List.getElem?_zipIdx,get,Nat.zero_add]; rfl)
    obtain ⟨_,read,check⟩ := option_bind_some check
    obtain ⟨_,gd,_⟩ := option_bind_some check
    have ty := scope.agrees _ _ read
    rw [of_decide_eq_true (passedGuard gd)] at ty
    exact PackedAccess.words inv (sub i (scope.mem read)) ty
      ⟨(by intro e; cases e),(by intros _ _ e; cases e)⟩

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
    cases ds with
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

theorem outputs {x z quant ds zs cs vals zeros caps}
    (scope : LiveScope x ft live)
    (run : Opening.binds x quant ds zs cs (vals,zeros,caps) = some z)
    (agree : ∀ i v, z.val i = some v → ft.valTy i = some v)
    (erased : ∀ t ∈ zeros, valRep t = .erased) :
    LiveScope z ft ((ds ++ zs).reverse ++ live) ∧ ds.length = vals.length ∧
      (∀ i ∈ ds, i ∉ live) ∧ (∀ p ∈ ds.zip vals, ft.valTy p.1 = some p.2) ∧
      (∀ i ∈ zs, ∃ t, ft.valTy i = some t ∧ valRep t = .erased) := by
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨v,first,run⟩ := option_bind_some run
  obtain ⟨w,last,cb⟩ := option_bind_some run
  have fin := GhostScope.bindCaps cb
  have len := (Ctx.bindVs_inv first).1
  have n := (Ctx.bindVs_inv last).1
  obtain ⟨_,_,fv⟩ := option_bind_some first
  obtain ⟨_,_,lf⟩ := option_bind_some last
  have prior {b e : Ctx} {xs : ValPorts}
      (fold : xs.foldlM (fun u (i,t) => u.bindV i t) b = some e)
      {i t} (get : b.val i = some t) : e.val i = some t := by
    induction xs generalizing b with
    | nil => cases fold; exact get
    | cons hd tl ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,bc,fold⟩ := option_bind_some fold
      apply ih fold
      cases hd
      rw [Ctx.bindV_val_ne bc]
      · exact get
      rw [(Ctx.bindV_inv bc).1]
      unfold Ctx.val Array.getD at get
      split at get
      · exact Nat.ne_of_lt (by assumption)
      · cases get
  have finish : ∀ i v, w.val i = some v → ft.valTy i = some v :=
    fun i v hit => agree _ _ (by unfold Ctx.val; rw [fin]; exact hit)
  have st : LiveScope u ft live :=
    scope.rebase (by intro j; unfold Ctx.val; rw [congrArg Ctx.vs (Ctx.fresh_inv fr).2.2])
  obtain ⟨next,_,low,typed,_⟩ := st.valFold fv (fun _ _ h => finish _ _ (prior lf h))
  rw [LexicalCall.zipNames len] at next low
  obtain ⟨done,_,_,proof,_⟩ := next.valFold lf finish
  rw [LexicalCall.zipNames n] at done
  rw [List.reverse_append,List.append_assoc]
  refine ⟨done.rebase (by intro i; unfold Ctx.val; rw [fin]),len,
    fun i m l => Nat.not_le_of_lt (st.bound l) (low i m),typed,?_⟩
  intro i m
  rw [← LexicalCall.zipNames n] at m
  obtain ⟨j,get⟩ := List.getElem?_of_mem m
  rw [List.getElem?_map] at get
  cases hd : (zs.zip zeros)[j]? <;> rw [hd] at get <;> cases get
  have p := List.mem_of_getElem? hd
  exact ⟨_,proof _ p,erased _ (List.of_mem_zip p).2⟩
end OpenAccess

namespace OpenAccess
open Verify SoundnessMemPack PackedAccess
variable {cur : Out} {src ds zs : List VReg} {ts : List (ValTy PackPool)} {vals : List V}

theorem witnesses (inv : SSA ft cur ssa) (sep : Separate cur)
    (erased : ∀ i ∈ zs, ∃ t, ft.valTy i = some t ∧ valRep t = .erased) :
    let dst := zs.foldl (fun u z => u.bind z .erased) cur
    SSA ft dst (zs.reverse ++ ssa) ∧ Separate dst ∧ WitnessSlots cur zs dst := by
  induction zs generalizing cur ssa with
  | nil => exact ⟨inv,sep,.nil⟩
  | cons d zs ih =>
    obtain ⟨_,get,rep⟩ := erased _ (.head _)
    have names := inv.bind get
    rw [rep] at names
    obtain ⟨ok,disjoint,slots⟩ := ih names (sep.bind inv.ok _ _)
      (fun i m => erased i (.tail _ m))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨ok,disjoint,.cons (inv.ok.update (inv.lt get) _ (by rw [Out.words,bind_rep (inv.lt get)]; rfl)) slots⟩

def copied (cur : Out) (src ds : List VReg) (ts : List (ValTy PackPool)) :=
  (src.zip (ds.zip ts)).foldl (fun u (x,d,ty) => u.alias x d (valRep ty)) cur

theorem pairs (inv : SSA ft cur ssa) (sep : Separate cur)
    (typed : ∀ p ∈ ds.zip vals, ft.valTy p.1 = some p.2)
    (reps : vals.map valRep = ts.map valRep)
    (small : ∀ t ∈ ts, Single (valRep t))
    (shape : ∀ i ∈ src, cur.words i = [i])
    (fresh : ∀ i ∈ ds, i ∉ src) (le : ds.length ≤ src.length)
    (n : ds.length = vals.length) :
    let dst := copied cur src ds ts
    SSA ft dst (ds.reverse ++ ssa) ∧ Separate dst ∧ WordSlots cur ds dst ∧
      VerifiedSite.WordPairs cur src ds ts := by
  induction ds generalizing cur src ssa ts vals with
  | nil =>
    cases vals <;> cases n
    cases ts <;> cases reps
    cases src <;> exact ⟨inv,sep,.nil,.nil⟩
  | cons d ds ih =>
    cases vals with
    | nil => cases n
    | cons t vals =>
      cases ts with
      | nil => cases reps
      | cons ty ts =>
        cases src with
        | nil => cases le
        | cons i src =>
          obtain ⟨first,tail⟩ := List.forall_mem_cons.mp shape
          obtain ⟨one,rest⟩ := List.forall_mem_cons.mp small
          obtain ⟨rep,reps⟩ := List.cons.inj reps
          rw [List.zip_cons_cons] at typed
          obtain ⟨hit,typed⟩ := List.forall_mem_cons.mp typed
          have get : ft.valTy d = some t := hit
          let b := cur.bind d (valRep ty)
          have slot := inv.ok.scalar (inv.lt get) (valRep ty) one.1 one.2
          have same : SameSlots b (cur.alias i d (valRep ty)) := SameSlots.alias
          have names := inv.bind get
          rw [rep] at names
          have hd := same.update slot
          obtain ⟨ok,disjoint,slots,more⟩ := ih (names.same same) ((sep.bind inv.ok d _).same same)
            typed reps rest (src := src)
            (fun j m => (hd.keep j (fun e => fresh d (.head _) (e ▸ List.Mem.tail i m))).trans (tail j m))
            (fun j m hit => fresh j (.tail _ m) (.tail _ hit)) (Nat.le_of_succ_le_succ le) (Nat.succ.inj n)
          rw [List.reverse_cons,List.append_assoc,List.singleton_append]
          exact ⟨ok,disjoint,.cons hd slots,.cons first slot.shape more⟩
end OpenAccess

open OpenAccess in
theorem RunningSeed.openPack {pid pools pv quant src tok ds zs cs next env x tab}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.mem (.openPack pid pools pv quant src tok ds zs cs)) next)
    (c : CheckedAt prog ct a.src ft live (.step (.mem (.openPack pid pools pv quant src tok ds zs cs)) next)
      env tab x)
    (sep : Separate a.cursor) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,_,trace⟩ := c.trace.step_inv
  obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,input,proj,binds⟩ :=
    SoundnessMemPack.Opening.openInv (k := pid) (ps := pools) (pv := pv) (q := quant)
      (slots := src) (tok := tok) (vs := ds) (zs := zs) (cs := cs) check
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have packs := SoundnessMemPack.checkedPacks c.index b.sim.program.verified
  have ok := (Verify.Static.pack_valid c.index packs get).2 arm (by rw [arms]; exact .head _)
  obtain ⟨reps,erased⟩ := projection ok proj
  obtain ⟨liveArgs,scope⟩ := c.scope.packIn input
  obtain ⟨newScope,n,lo,typed,proof⟩ := outputs scope binds
    (by intro j v hit; rw [c.raw,FuncTypes.toRaw_valTy]; exact trace.agrees.values _ _ hit) erased
  have shape := sources c.scope h.names h.bisim.scope input
  have fresh : ∀ i ∈ ds, i ∉ src := fun i m hit => lo i m (liveArgs i hit)
  obtain ⟨_,go,rfl⟩ := h.memoryRaw raw eq
  obtain ⟨vs,read,bind⟩ := option_bind_some go
  have vals : RawMachine.values clean (src.take ds.length) = some vs :=
    (h.bisim.regs.reads (fun i m => liveArgs i (List.mem_of_mem_take m))).trans read
  obtain ⟨shadow,bind',bis⟩ := h.bisim.bind bind
  obtain ⟨_,write,done⟩ := option_bind_some bind'
  cases done
  obtain ⟨ws,holds,imgs⟩ := read_many b.regs vals (PackedAccess.flat b.regs vals
    (fun i m => shape i (List.mem_of_mem_take m)))
  have get' := (Verify.index_packs c.index pid).symm.trans get
  obtain ⟨post,emit,_⟩ := site.splitStep
  have lo : SeedX86.unpack pd a.cursor 0 src ds zs = .ok post := by
    rw [SeedX86.step,memory,pack,get'] at emit
    exact emit
  rw [SeedX86.unpack,arms,List.getElem?_cons_zero] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · rename_i gd
    have le : ds.length ≤ src.length := of_decide_eq_true (Bool.and_eq_true_iff.mp gd).2
    cases lo
    obtain ⟨names,distinct,slots,pairs'⟩ := pairs h.names sep typed reps (PackedAccess.single ok
      (PackedAccess.packWords b.sim.program get' (by rw [arms]; exact .head _)))
      shape fresh le n
    obtain ⟨inv,separate,zero⟩ := witnesses names distinct proof
    rw [List.reverse_append,List.append_assoc,List.append_assoc] at bis
    rw [List.reverse_append,List.append_assoc] at newScope
    let op := MemOp.openPack pid pools pv quant src tok ds zs cs
    have bd : BodyAt rt.zone prog q clean s a (.mem op) next :=
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩
    have link := site.link bd emit (pairs'.span zs)
    obtain ⟨ps,e,write',ex,image⟩ := slots.copy (mm := mm) (rt := rt) (q := q) b.regs holds imgs
      (by rw [List.length_take,Nat.min_eq_left le]) (fun i m hit => fresh i m (List.mem_of_mem_take hit))
      (fun _ _ regs => zero.erase regs)
    cases Option.some.inj (write.symm.trans write')
    rw [List.append_nil] at ex
    obtain ⟨_,run,new⟩ := h.privateStep link eq (bis.atExpr next) inv (ex s rfl) image
    exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,c.next check trace newScope,separate,run,new⟩
  · cases lo

namespace SimdStep
open Lane
variable {sh : SimdShape} {lanes : List UInt64} {i : Instr} {next : Expr} {post : Out}
    {d x y : VReg} {v : UInt64} {bs cs' : List UInt8} {base : Nat}

def Above (m m' : PhysMem) (base : Nat) :=
  ∀ addr, base ≤ addr → m'.read addr .u64 = m.read addr .u64

theorem Above.write {m' : PhysMem} {lo : Nat} (high : lo + bs.length ≤ base)
    (eq : m' = m.writeSharedBytes lo bs) : Above m m' base := by
  intro addr le
  let c : PhysCaller := ⟨(0,0),addr,[]⟩
  have clear : ClearOf [c] lo bs.length := by
    intro k hit
    rw [List.mem_singleton.mp hit]
    exact .inr (Nat.le_trans high le)
  rw [eq]
  exact clear.saved _ c (.head _)

theorem Above.stage {m' : PhysMem} {lo n : Nat} (size : bs.length = n)
    (eq : m' = m.writeSharedBytes lo bs) :
    Above m m' (lo+n) := Above.write (Nat.le_of_eq (congrArg (Nat.add lo) size)) eq

def Output (zone : StackRegion) (q : PhysProg) (mm : RawMmioOracle) (rt : SoloRuntimeContract)
    (r : RawState) (s : PhysState) (post : Out) (d : VReg) (value : RawVal)
    (code : List PhysInstr) (n : Nat) :=
  ∃ (tmp t : PhysState), ∃ ps, WorkFrame zone r.heap s tmp ∧ Above s.mem tmp.mem (s.sp+n) ∧
    Fragment mm rt q s t code.length {tmp.mem with privateSpills := ps} [] ∧
    SeedRegs r.heap (r.regs.insert d value) {tmp.mem with privateSpills := ps} post

theorem vector {pre t mem n}
    (b : BodyAt zone prog q r s a i next)
    (link : StepLink prog q s a i post (pre ++ stageCode false post d 0))
    (slot : VectorSlot a.cursor post d sh) (wf : SimdValWf sh lanes)
    (f : Fragment mm rt q s t pre.length mem []) (frame : WorkFrame zone r.heap s t)
    (bytes : BytesAt t.mem t.sp (encodeSimdBytes sh lanes)) (bound : t.sp + sh.byteSize ≤ 2^64)
    (keep : Above s.mem t.mem (s.sp+n)) :
    Output zone q mm rt r s post d (.vec sh lanes) (pre ++ stageCode false post d 0) n := by
  obtain ⟨p,ps,g,regs⟩ := stageOut (mm := mm) (rt := rt) slot
    ((StableBlocks.refl _).regs b.regs frame.spills) wf bytes bound (link.code.right f.pc)
  refine ⟨t,p,ps,frame,keep,?_,regs⟩
  rw [List.length_append]
  exact f.join g
variable {z : StackRegion} {u : Out}

theorem finishSweep {pre p t m n}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (sweepCode p sh pre s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (wf : SimdValWf sh lanes)
    (before : Fragment mm rt q s t pre.length m [])
    (work : WorkFrame z r.heap s t) (room : Scratch r.heap t sh.byteSize)
    (keep : Above s.mem t.mem (s.sp+n)) (size : sh.byteSize ≤ n)
    (ready : p.ready t)
    (inputs : ∀ i w, lanes[i]? = some w → Input sh t.mem t.sp (0+i) p w) :
    Output z q mm rt r s u d (.vec sh lanes) (sweepCode p sh pre s.pc u d) n := by
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have pc : t.pc = bump s.pc pre.length := before.pc
  have code := link.code.left.right before.pc
  rw [← pc,← wf.1] at code
  obtain ⟨v,f⟩ := runSweep (mm := mm) (rt := rt) ready inputs
    (by rw [encodeSimdBytes_length wf,zero]; exact room.1) code
  rw [wf.1,pc,zero] at f
  have frame := WorkFrame.write (t := v) work.heap room (Nat.le_of_eq (encodeSimdBytes_length wf)) f.mem
  have final : WorkFrame z r.heap s v := by
    refine ⟨frame.heap,frame.code.trans work.code,?_,frame.spills.trans work.spills⟩
    intro c hit
    exact (frame.saved _ (by rw [before.callers]; exact hit)).trans (work.saved _ hit)
  refine vector (mem := t.mem.writeSharedBytes t.sp (encodeSimdBytes sh lanes)) b link slot wf ?_ final ?_ ?_ ?_
  · rw [List.length_append]
    exact before.join f
  · rw [f.mem,f.sp]; exact BytesAt.written _ _ _
  · rw [f.sp]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1

  · have same := Above.stage (encodeSimdBytes_length wf) f.mem
    intro addr le
    refine (same _ ?_).trans (keep addr le)
    rw [before.sp]
    exact Nat.le_trans (Nat.add_le_add_left size _) le

theorem splat {feat}
    (hx : RawMachine.word r x = some v) (norm : sh.lane.trunc64 v = v)
    (b : BodyAt z prog q r s a (.pure (.simd (.splat sh) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.splat sh) feat) [x] d) u
      (sweepCode (.splat v) sh [.loadPrivateSpill x .rax] s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    Output z q mm rt r s u d (.vec sh (simdSplat sh v)) (sweepCode (.splat v) sh [.loadPrivateSpill x .rax] s.pc u d) sh.byteSize := by
  let t := s.advance.setGpr .rax v
  have before : Fragment mm rt q s t 1 s.mem [] :=
    ⟨step_loadPrivateSpill link.code.left.left.head (read_word b.regs hx),rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine SimdStep.finishSweep b link slot (simdSplat_wf sh v) before
    ⟨b.sim.heap,rfl,fun _ _ => rfl,rfl⟩ room (fun _ _ => rfl) (Nat.le_refl _) rfl ?_
  intro j w hit
  rw [simdSplat,List.getElem?_replicate,norm] at hit
  split at hit <;> cases hit
  exact .splat

theorem shifting {op feat aVals amt}
    (hx : r.regs.find? x = some (.vec sh aVals)) (hy : RawMachine.word r y = some amt)
    (eval : simdShift op sh aVals amt = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.shift op sh) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.shift op sh) feat) [x,y] d) u
      (sweepCode (.shift op amt) sh (stageCode true a.cursor x 0 ++ [.loadPrivateSpill y .rcx])
        s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    Output z q mm rt r s u d (.vec sh lanes) (sweepCode (.shift op amt) sh (stageCode true a.cursor x 0 ++ [.loadPrivateSpill y .rcx])
        s.pc u d) sh.byteSize := by
  have code := link.code.left.left
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs hx room.1 code.left
  let p := t.advance.setGpr .rcx amt
  have g : Fragment mm rt q t p 1 t.mem [] :=
    ⟨step_loadPrivateSpill (code.right f.pc).head (by rw [f.mem]; exact (read_word b.regs hy : Read s.mem y amt)),
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  have wf : SimdValWf sh aVals := (b.regs _ _ hx).2.1
  obtain ⟨work,space,bytes⟩ := oneStage (t := p) b.sim.heap room (encodeSimdBytes_length wf)
    f.sp f.callers f.mem
  refine SimdStep.finishSweep (t := p) (m := t.mem) b link slot (simdShift_wf eval) ?_ work space
    (Above.stage (encodeSimdBytes_length wf) f.mem) (Nat.le_refl _) rfl
    (shiftInputs eval (staged ?_ ?_ wf))
  · rw [List.length_append]; exact f.join g
  · rw [show offset sh 0 = 0 from Nat.zero_mul _]; exact bytes
  · rw [show offset sh 0 = 0 from Nat.zero_mul _]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1

theorem binary {op feat as bs}
    (hx : r.regs.find? x = some (.vec sh as)) (hy : r.regs.find? y = some (.vec sh bs))
    (eval : simdBinOp op sh as bs = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.bin op sh) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.bin op sh) feat) [x,y] d) u
      (sweepCode (.bin op) sh (stageCode true a.cursor x 0 ++ stageCode true a.cursor y sh.byteSize)
        s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s (sh.byteSize+sh.byteSize)) :
    Output z q mm rt r s u d (.vec sh lanes) (sweepCode (.bin op) sh (stageCode true a.cursor x 0 ++ stageCode true a.cursor y sh.byteSize)
        s.pc u d) (sh.byteSize+sh.byteSize) := by
  have code := link.code.left.left
  have first := PhysMem.subrange (i := 0) room.1
    (show 0 + sh.byteSize ≤ _ by rw [Nat.zero_add]; exact Nat.le_add_right _ _)
  have rest := PhysMem.subrange room.1 (Nat.le_refl _)
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs hx first code.left
  have regs : SeedRegs r.heap r.regs t.mem a.cursor :=
    (StableBlocks.refl _).regs b.regs (by rw [f.mem]; rfl)
  obtain ⟨p,g,_⟩ := stageIn (mm := mm) (rt := rt) regs hy
    (by rw [f.sp,f.mem]; exact rest) (code.right f.pc)
  have wa : SimdValWf sh as := (b.regs _ _ hx).2.1
  have wb : SimdValWf sh bs := (b.regs _ _ hy).2.1
  let bytes := encodeSimdBytes sh as ++ encodeSimdBytes sh bs
  have sz : bytes.length = sh.byteSize+sh.byteSize := by
    unfold bytes
    rw [List.length_append,encodeSimdBytes_length wa,encodeSimdBytes_length wb]
  have pre := f.join g
  have eq : p.mem = s.mem.writeSharedBytes s.sp bytes := by
    unfold bytes
    rw [g.mem,f.sp,f.mem,write_append,encodeSimdBytes_length wa,Nat.add_zero]
  obtain ⟨work,space,atB⟩ := oneStage b.sim.heap room sz pre.sp pre.callers eq
  have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1
  rw [← Nat.add_assoc] at fit
  have le : sh.byteSize ≤ sh.byteSize+sh.byteSize := Nat.le_add_right _ _
  have small : Scratch r.heap p sh.byteSize := by
    refine ⟨by rw [eq,pre.sp]; exact first,?_,?_⟩
    · intro l block get live
      exact (space.2.1 l block get live).imp_right (Nat.le_trans (Nat.add_le_add_left le _))
    · intro c hit
      exact (space.2.2 c hit).imp_right (Nat.le_trans (Nat.add_le_add_left le _))
  obtain ⟨readA,readB⟩ := BytesAt.split atB
  rw [encodeSimdBytes_length wa] at readB
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have full : offset sh sh.laneCount = sh.byteSize := sh.laneCount_mul_byteWidth
  refine SimdStep.finishSweep (t := p) (m := t.mem.writeSharedBytes (t.sp+sh.byteSize) (encodeSimdBytes sh bs)) b link slot (simdBinOp_wf eval) ?_ work small (Above.stage sz eq) le True.intro
    (binaryInputs eval (staged ?_ ?_ wa) (staged ?_ ?_ wb))
  · rw [List.length_append]; exact pre
  · rw [zero]; exact readA
  · rw [zero]; exact Nat.le_trans (Nat.le_add_right _ _) fit
  · rw [full]; exact readB
  · rw [full]; exact fit

theorem scalar {ys}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (stageCode true a.cursor x 0 ++ ys))
    (src : r.regs.find? x = some (.vec sh lanes))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize)
    (finish : ∀ t : PhysState, Staged sh t.mem t.sp 0 lanes →
      Executes mm rt q t ys (setSlot t.mem d v)) :
    Output z q mm rt r s u d (.word v) (stageCode true a.cursor x 0 ++ ys) sh.byteSize := by
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs src room.1 link.code.left
  have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
  obtain ⟨work,space,bytes⟩ := oneStage b.sim.heap room (encodeSimdBytes_length wf)
    f.sp f.callers f.mem
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have ok := staged (base := t.sp) (start := 0) (m := t.mem)
    (by rw [zero]; exact bytes)
    (by rw [zero]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1) wf
  obtain ⟨p,g⟩ := finish t ok (link.code.right f.pc)
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs work.spills
  refine ⟨t,p,_,work,Above.stage (encodeSimdBytes_length wf) f.mem,?_,regs.word slot v⟩
  rw [List.length_append]
  exact f.join g

theorem extract {feat j}
    (src : r.regs.find? x = some (.vec sh lanes)) (eval : simdExtractLane sh lanes j = some v)
    (b : BodyAt z prog q r s a (.pure (.simd (.extract sh j) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.extract sh j) feat) [x] d) u
      (extractCode a.cursor sh x j d))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize) :
    Output z q mm rt r s u d (.word v) (extractCode a.cursor sh x j d) sh.byteSize := by
  unfold simdExtractLane at eval
  split at eval
  · apply SimdStep.scalar b link src slot room
    intro t ready code
    have load := ready j v eval
    rw [Nat.zero_add] at load
    exact ⟨_,(load.load code.head).trans (step_storePrivateSpill (code.tail rfl).head),
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

private theorem zero_norm (k : IntWidth) : k.trunc64 0 = 0 := by
  unfold IntWidth.trunc64
  rw [show (0 : UInt64).toNat = 0 from rfl,Nat.zero_mod]
  rfl

theorem hsum {feat}
    (src : r.regs.find? x = some (.vec sh lanes)) (eval : simdHsum sh lanes = some v)
    (b : BodyAt z prog q r s a (.pure (.simd (.hsum sh) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.hsum sh) feat) [x] d) u
      (hsumCode a.cursor sh x d))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize) :
    Output z q mm rt r s u d (.word v) (hsumCode a.cursor sh x d) sh.byteSize := by
  have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
  rw [simdHsum,ite_eq_left (wfVec_iff.mpr wf)] at eval
  cases eval
  apply SimdStep.scalar b link src slot room
  intro t ready code
  rw [← wf.1] at code ⊢
  let a := t.advance.setGpr .rax 0
  obtain ⟨u,f⟩ := sumRun (mm := mm) (rt := rt) (q := q) (s := a) ready d
    (by change sh.lane.trunc64 0 = 0; exact zero_norm _) (code.tail rfl)
  refine ⟨u,(step_movImm code.head).trans f.run,?_,f.sp,f.bp,f.callers,?_,f.trace⟩
  · rw [f.pc]; exact congrArg (Prod.mk t.pc.1) (Nat.add_right_comm _ 1 _)
  · rw [f.mem,show (a.gprs.get .rax).toNat = 0 from rfl,Nat.zero_add]
    rfl

private theorem bytesAppend (a : BytesAt m base bs) (b : BytesAt m (base+bs.length) cs') :
    BytesAt m base (bs ++ cs') := by
  intro i v hit
  cases Nat.decLt i bs.length with
  | isTrue lt =>
    rw [List.getElem?_append_left lt] at hit
    exact a i v hit
  | isFalse ge =>
    have le := Nat.le_of_not_lt ge
    rw [List.getElem?_append_right le] at hit
    have e := b _ _ hit
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at e

private theorem updateLane {j : Nat} (rd : BytesAt m base (encodeSimdBytes sh lanes))
    (ok : j < lanes.length) (v : UInt64) :
    BytesAt (m.writeSharedBytes (base+offset sh j) (encodeLE sh.lane v)) base
      (encodeSimdBytes sh (lanes.set j v)) := by
  induction lanes generalizing base j with
  | nil => cases ok
  | cons w ws ih =>
    rw [encodeSimdBytes] at rd
    obtain ⟨head,tail⟩ := rd.split
    rw [encodeLE_length] at tail
    cases j with
    | zero =>
      rw [show offset sh 0 = 0 from Nat.zero_mul _,Nat.add_zero]
      change BytesAt _ _ (encodeLE sh.lane v ++ encodeSimdBytes sh ws)
      apply bytesAppend (BytesAt.written _ _ _)
      rw [encodeLE_length]
      intro i b hit
      exact (PhysMem.writeBytes_outside _ _ _ _
        (.inr (by rw [encodeLE_length]; exact Nat.le_add_right _ _))).trans (tail i b hit)
    | succ j =>
      rw [succOff,Nat.add_comm (offset sh j),← Nat.add_assoc]
      change BytesAt _ _ (encodeLE sh.lane w ++ encodeSimdBytes sh (ws.set j v))
      apply bytesAppend
      · intro i b hit
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
        rw [encodeLE_length] at lt
        exact (PhysMem.writeBytes_outside _ _ _ _ (.inl
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (Nat.le_add_right _ _)))).trans
            (head i b hit)
      · rw [encodeLE_length]; exact ih tail (Nat.lt_of_succ_lt_succ ok)

theorem insert {feat j vals}
    (src : r.regs.find? x = some (.vec sh vals)) (hy : RawMachine.word r y = some v)
    (norm : sh.lane.trunc64 v = v) (eval : simdInsertLane sh vals j v = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.insert sh j) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.insert sh j) feat) [x,y] d) u
      (insertCode a.cursor u sh x y j d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    Output z q mm rt r s u d (.vec sh lanes) (insertCode a.cursor u sh x y j d) sh.byteSize := by
  have wf := simdInsertLane_wf eval
  have valid : SimdValWf sh vals := (b.regs _ _ src).2.1
  unfold simdInsertLane at eval
  split at eval
  · rename_i ok
    rw [norm] at eval
    cases eval
    obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs src room.1 link.code.left.left
    obtain ⟨work,space,bytes⟩ := oneStage b.sim.heap room (encodeSimdBytes_length valid)
      f.sp f.callers f.mem
    have fit : offset sh j + sh.lane.byteWidth ≤ sh.byteSize := by
      rw [← succOff]
      exact Nat.le_trans (Nat.mul_le_mul_right _ ok.2) (Nat.le_of_eq sh.laneCount_mul_byteWidth)
    have code := link.code.left.right f.pc
    let a := t.advance.setGpr .rax v
    have rd : Read t.mem y v := by rw [f.mem]; exact (read_word b.regs hy : Read s.mem y v)
    have store := step_storeMem (mm := mm) (rt := rt) (code.tail (t := a) rfl).head
      (spWord t) (v := v) rfl (PhysMem.subrange space.1 fit)
    let m := t.mem.writeSharedBytes (t.sp+offset sh j) (encodeLE sh.lane v)
    let p := {a.advance with mem := m}
    have after : Fragment mm rt q t p 2 m [] :=
      ⟨(step_loadPrivateSpill code.head rd).trans store,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have bound : t.sp+offset sh j+(encodeLE sh.lane v).length ≤ t.sp+sh.byteSize := by
      rw [encodeLE_length,Nat.add_assoc]; exact Nat.add_le_add_left fit _
    have frame : WorkFrame z r.heap s p := by
      refine ⟨work.heap.scratch space.2.1 (Nat.le_add_right _ _) bound,work.code,?_,work.spills⟩
      have clear : ClearOf s.callers (t.sp+offset sh j) (encodeLE sh.lane v).length := by
        intro c hit
        exact (space.2.2 c (by rw [f.callers]; exact hit)).imp
          (fun le => Nat.le_trans le (Nat.le_add_right _ _)) (Nat.le_trans bound)
      exact fun _ hit => (clear.saved t.mem _ hit).trans (work.saved _ hit)
    refine vector (mem := m) b link slot wf ?_ frame
      (updateLane bytes (by rw [valid.1]; exact ok.2) v)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1) ?_
    · rw [List.length_append]; exact f.join after
    · have kept := Above.stage (encodeSimdBytes_length valid) f.mem
      have tail := Above.write (m := t.mem) bound (rfl : p.mem = m)
      intro addr le
      exact (tail _ (by rw [f.sp]; exact le)).trans (kept _ le)
  · contradiction

end SimdStep

namespace SimdStep
open Verify
private theorem single {α β : Type} {f : α → Option β} {xs : List α} {v}
    (h : xs.mapM f = some [v]) : ∃ a, xs = [a] ∧ f a = some v := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,ha,h⟩ := option_bind_some h
    obtain ⟨_,hx,h⟩ := option_bind_some h
    cases h
    cases xs with
    | nil => exact ⟨a,rfl,ha⟩
    | cons b ys =>
      rw [Verify.mapM_cons] at hx
      obtain ⟨_,_,hx⟩ := option_bind_some hx
      obtain ⟨_,_,hx⟩ := option_bind_some hx
      cases hx

private theorem pair {α β : Type} {f : α → Option β} {xs : List α} {v w}
    (h : xs.mapM f = some [v,w]) : ∃ a b, xs = [a,b] ∧ f a = some v ∧ f b = some w := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,ha,h⟩ := option_bind_some h
    obtain ⟨_,hx,h⟩ := option_bind_some h
    cases h
    obtain ⟨b,rfl,hb⟩ := single hx
    exact ⟨a,b,rfl,ha,hb⟩

private theorem args_map {x : Ctx} {rs ts} (ok : x.args rs ts = true) :
    rs.mapM x.val = some ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> first | rfl | cases ok
  | cons r rs ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp ok
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : x.val r = some t := of_decide_eq_true all.1
      have tail := ih (ts := ts) ((Bool.and_eq_true _ _).mpr
        ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩)
      rw [Verify.mapM_cons,head]
      rw [Option.bind_eq_bind,Option.bind_some,tail]; rfl

inductive Sources (r : RawState) (sh : SimdShape) : List VReg → List RawVal → Prop where
  | nil : Sources r sh [] []
  | cons {x xs lanes vs} : r.regs.find? x = some (.vec sh lanes) →
      Sources r sh xs vs → Sources r sh (x::xs) (.vec sh lanes::vs)

inductive SpillResult (op : SimdOp) : RawVal → Prop where
  | vec {sh : SimdShape} {lanes} : spillRep op = .vec sh.width → SimdValWf sh lanes →
      SpillResult op (.vec sh lanes)
  | word {v} : spillRep op = .int .u64 → SpillResult op (.word v)

inductive Ready (r : RawState) : SimdOp → List VReg → RawVal → Prop where
  | spill {op args vs val} : spillOp op = true → Sources r op.inputShape args vs →
      RawMachine.evalSimdOp op vs = some val → SpillResult op val → Ready r op args val
  | bin {x y : VReg} {sh : SimdShape} {op as result} {bs : List UInt64} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.vec sh bs) →
      simdBinOp op sh as bs = some result →
      Ready r (.bin op sh) [x,y] (.vec sh result)
  | shift {x y : VReg} {sh : SimdShape} {op as amt result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word amt) →
      simdShift op sh as amt = some result →
      Ready r (.shift op sh) [x,y] (.vec sh result)
  | splat {x : VReg} {sh : SimdShape} {v : UInt64} :
      r.regs.find? x = some (.word v) → sh.lane.trunc64 v = v →
      Ready r (.splat sh) [x] (.vec sh (simdSplat sh v))
  | extract {x : VReg} {sh : SimdShape} {as j result} :
      r.regs.find? x = some (.vec sh as) → simdExtractLane sh as j = some result →
       Ready r (.extract sh j) [x] (.word result)
  | insert {x y : VReg} {sh : SimdShape} {v : UInt64} {as j result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word v) →
      sh.lane.trunc64 v = v → simdInsertLane sh as j v = some result →
       Ready r (.insert sh j) [x,y] (.vec sh result)
  | hsum {x : VReg} {sh : SimdShape} {as result} :
      r.regs.find? x = some (.vec sh as) → simdHsum sh as = some result →
       Ready r (.hsum sh) [x] (.word result)

end SimdStep
namespace SimdStep
variable {x y : VReg} {v : UInt64}
private theorem valuesOne {val} (hx : r.regs.find? x = some val) :
    RawMachine.values r [x] = some [val] := by
  rw [RawMachine.values,Verify.mapM_cons,hx]
  rfl

private theorem valuesTwo {a b} (hx : r.regs.find? x = some a) (hy : r.regs.find? y = some b) :
    RawMachine.values r [x,y] = some [a,b] := by
  rw [RawMachine.values,Verify.mapM_cons,hx,Verify.mapM_cons,hy]
  rfl

private theorem wordGet (hx : r.regs.find? x = some (.word v)) :
    RawMachine.word r x = some v := by rw [RawMachine.word,hx]; rfl

def result : SimdOp → ValTy PoolRef
  | .extract sh _ | .hsum sh => .bits (.int sh.lane)
  | .bitcast _ sh => .bits (.vec sh)
  | .bitmask .. => (.bits (.int .u64))
  | .widen w l .. => .bits (.vec ⟨w,l.nextWidth⟩)
  | .narrow w l .. => .bits (.vec ⟨w,l.prevWidth⟩)
  | .dot4 w _ => .bits (.vec ⟨w,.u32⟩)
  | .select w | .permute w | .alignr w _ => .bits (.vec ⟨w,.u8⟩)
  | .clmul w _ => .bits (.vec ⟨w,.u64⟩)
  | .bin _ sh | .shift _ sh | .insert sh _ | .splat sh => .bits (.vec sh)

theorem resultType {env : Verify.Env} {x args op f ty} (hw : env.wordWidth = .w64)
    (check : Verify.pureType env x (.simd op f) args = some ty) :
    ty = result op := by
  rw [Verify.pureType] at check
  obtain ⟨_,_,check⟩ := option_bind_some check
  cases op <;> rw [Verify.simd] at check
  all_goals
    iterate 2 obtain ⟨_,_,check⟩ := option_bind_some check
    cases check
    first | rfl | (unfold Verify.Env.word; rw [hw]; rfl)

theorem ready {op f args d next val}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .step (.pure (.simd op f) args d) next)
    (scope : ∀ i ∈ args, i ∈ live)
    (eval : RawMachine.evalPure .w64 ft clean (.simd op f) args = some val) :
    Ready clean op args val := by
  obtain ⟨t,_,_,act,_,active,rfl,_⟩ := h.select wf solo budget
  have tr := active.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,edge,_⟩ := tr.step_inv
  obtain ⟨ty,chk,_⟩ := option_bind_some edge
  have vec {j sh} (mem : j ∈ live) (a : act.ctx.val j = some (.bits (.vec sh))) :
      ∃ vs, clean.regs.find? j = some (.vec sh vs) := by
    obtain ⟨v,get,sat,_⟩ := active.act.regsSat _ _ a
    cases v with
    | vec =>
      obtain ⟨rfl,_⟩ := sat
      exact ⟨_,(h.bisim.regs.agree _ mem).trans get⟩
    | _ => cases sat
  have word {j w} (mem : j ∈ live) (a : act.ctx.val j = some (.bits (.int w))) :
      ∃ n, clean.regs.find? j = some (.word n) ∧ w.trunc64 n = n := by
    obtain ⟨v,get,sat,_⟩ := active.act.regsSat _ _ a
    cases v with
    | word n =>
      refine ⟨_,(h.bisim.regs.agree _ mem).trans get,?_⟩
      have lt : n.toNat < 256 ^ w.byteWidth := Nat.lt_of_lt_of_eq
        (show n.toNat < 2 ^ w.bitWidth from sat) (by cases w <;> rfl)
      rw [IntWidth.trunc64,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]
    | _ => cases sat
  rw [Verify.pureType] at chk
  obtain ⟨_,_,chk⟩ := option_bind_some chk
  have mapInv {α : Type} {v : Option α} {f : α → RawVal}
      (ok : v.map f = some val) : ∃ t, v = some t ∧ f t = val := by
    cases v <;> cases ok
    exact ⟨_,rfl,rfl⟩
  rw [RawMachine.evalPure] at eval
  cases op <;> rw [Verify.simd] at chk
  all_goals
    obtain ⟨_,_,chk⟩ := option_bind_some chk
    obtain ⟨_,ok,chk⟩ := option_bind_some chk
    have test := passedGuard ok
  case bin =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .bin hx hy (by assumption)
  case shift =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨w,hy,_⟩ := word (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .shift hx hy (by assumption)
  case splat =>
    obtain ⟨i,rfl,a⟩ := single (args_map test)
    obtain ⟨w,hx,norm⟩ := word (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    cases eval
    exact .splat hx norm
  case extract =>
    obtain ⟨i,rfl,a⟩ := single (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .extract hx (by assumption)
  case insert =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨w,hy,norm⟩ := word (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .insert hx hy norm (by assumption)
  case hsum =>
    obtain ⟨i,rfl,a⟩ := single (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .hsum hx (by assumption)
  case bitcast =>
    obtain ⟨i,rfl,a⟩ := single (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx .nil) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdBitcast_wf run))
  case permute =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx (.cons hy .nil)) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdPermute_wf run))
  case alignr =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx (.cons hy .nil)) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdAlignr_wf run))
  case clmul =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx (.cons hy .nil)) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdClmul_wf run))
  case bitmask =>
    obtain ⟨i,rfl,a⟩ := single (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx .nil) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.word rfl)
  case widen =>
    obtain ⟨i,rfl,a⟩ := single (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    rw [valuesOne hx] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx .nil) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdWiden_wf run))
  case narrow =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map (Bool.and_eq_true_iff.mp test).2)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx (.cons hy .nil)) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdNarrow_wf run))
  case dot4 =>
    obtain ⟨i,j,rfl,a,b⟩ := pair (args_map test)
    obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
    obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
    rw [valuesTwo hx hy] at eval
    dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
    obtain ⟨_,run,rfl⟩ := mapInv eval
    exact .spill rfl (.cons hx (.cons hy .nil)) (by rw [RawMachine.evalSimdOp,run]; rfl)
      (.vec rfl (simdDot4_wf run))
  case select =>
    cases args with
    | nil => cases test
    | cons i rs =>
      have types := args_map test
      rw [Verify.mapM_cons] at types
      obtain ⟨_,a,types⟩ := option_bind_some types
      obtain ⟨_,bc,types⟩ := option_bind_some types
      cases types
      obtain ⟨j,k,rfl,b,c⟩ := pair bc
      obtain ⟨vs,hx⟩ := vec (scope _ (.head _)) a
      obtain ⟨ws,hy⟩ := vec (scope _ (.tail _ (.head _))) b
      obtain ⟨us,hz⟩ := vec (scope _ (.tail _ (.tail _ (.head _)))) c
      rw [RawMachine.values,Verify.mapM_cons,hx,Verify.mapM_cons,hy,Verify.mapM_cons,hz] at eval
      dsimp only [Bind.bind,Option.bind,RawMachine.evalSimdOp] at eval
      obtain ⟨_,run,rfl⟩ := mapInv eval
      exact .spill rfl (.cons hx (.cons hy (.cons hz .nil))) (by rw [RawMachine.evalSimdOp,run]; rfl)
        (.vec rfl (simdSelect_wf run))
end SimdStep

namespace SimdStep
open Lane
variable {cur u : Out} {sh : SimdShape} {d x : VReg} {lanes : List UInt64}

theorem size (regs : SeedRegs r.heap r.regs s.mem cur)
    (read : r.regs.find? x = some (.vec sh lanes)) :
    8 * (cur.words x).length = sh.byteSize := by
  obtain ⟨wf,ws,holds,bytes⟩ := (regs _ _ read).2
  have count {ks vs} (rd : Holds s.mem ks vs) :
      8 * ks.length = (vs.flatMap (encodeLE .u64)).length := by
    induction rd with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.length_cons,Nat.mul_succ,List.flatMap_cons,List.length_append,encodeLE_length,ih,Nat.add_comm]
      rfl
  rw [count holds,bytes,laneBytes,encodeSimdBytes_length wf]

theorem sweepWork (pass : Pass) (sh : SimdShape) (b : Out) (d : VReg) :
    b.work ≤ (sweepOut pass sh b d).work := by
  have inc (js : List Nat) (o : Out) : o.work ≤ (js.foldl (pass.output sh) o).work := by
    induction js generalizing o with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      rw [List.foldl_cons]
      apply Nat.le_trans _ (ih _)
      cases pass with
      | bin op => cases op <;> exact Nat.le_refl _
      | _ => exact Nat.le_refl _
  have g := Emission.stage (((List.range sh.laneCount).foldl (pass.output sh) b).bind d (.vec sh.width))
    d 0 false .rax
  exact Nat.le_trans (inc _ _) g.work

theorem sweepSlots {fid pre pass} (piece : Piece fid cur u pre) (d : VReg) (sh : SimdShape) :
    SameSlots (cur.bind d (.vec sh.width)) (sweepOut pass sh u d) := by
  have sw := sweepPiece (fid := fid) pass sh u sh.laneCount 0
  rw [← List.range_eq_range'] at sw
  exact (sameBind (piece.slots.trans sw.slots) d _).trans (SameSlots.stage _ _ _ _ _)

def need : SimdOp → Nat
  | .bin _ sh => sh.byteSize + sh.byteSize
  | .shift _ sh | .splat sh | .insert sh _ | .extract sh _ | .hsum sh => sh.byteSize
  | _ => 0

theorem room {op feat args next val}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .step (.pure (.simd op feat) args d) next)
    (input : Ready clean op args val) :
    need op ≤ a.layout.work := by
  have work := h.work
  rw [← h.bisim.expr,eq] at work
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨post,emit,_⟩ := site.splitStep
  apply Nat.le_trans _ (work.step b.sim.program.closed emit).1
  have fit {x sh lanes} (read : clean.regs.find? x = some (.vec sh lanes)) :
      sh.byteSize ≤ (stage a.cursor x 0 true).work := by
    have le := stagedWork a.cursor x 0 true .rax
    rw [size b.regs read,Nat.zero_add] at le
    exact le
  cases input with
  | spill ext =>
    cases op <;> first | contradiction | exact Nat.zero_le _
  | @splat x sh v hx norm =>
    have step : post = sweepOut (.splat v) sh
        ((a.cursor.space sh.byteSize).emit (.loadPrivateSpill x .rax)) d :=
      Except.ok.inj emit.symm
    rw [step]
    apply Nat.le_trans _ (sweepWork _ _ _ _)
    exact Nat.le_max_left _ _
  | @shift x y sh op vs amt result hx hy eval =>
    have step : post = sweepOut (.shift op amt) sh
        ((stage a.cursor x 0 true).emit (.loadPrivateSpill y .rcx)) d := by
      cases op <;> exact Except.ok.inj emit.symm
    rw [step]
    apply Nat.le_trans _ (sweepWork _ _ _ _)
    exact fit hx
  | @bin x y sh op vs result ws hx hy eval =>
    have step : post = sweepOut (.bin op) sh
        (stage (stage a.cursor x 0 true) y sh.byteSize true) d := by
      cases op <;> exact Except.ok.inj emit.symm
    rw [step]
    have le := stagedWork (stage a.cursor x 0 true) y sh.byteSize true .rax
    rw [(SameSlots.stage _ _ _ _ _).words,size b.regs hy] at le
    exact Nat.le_trans le (sweepWork _ _ _ _)
  | @insert x y sh v vs j result hx hy norm eval =>
    let pre := [PhysInstr.loadPrivateSpill y .rax,.storeMem sh.lane .rsp (.ofNat (offset sh j)) .rax]
    let t := (stage a.cursor x 0 true).add pre
    have step : post = resultOut t d sh := by
      unfold SeedX86.step compute simd at emit
      simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at emit
      split at emit <;> cases emit; rfl
    rw [step]
    exact Nat.le_trans (fit hx) (Emission.stage (t.bind d (.vec sh.width)) d 0 false .rax).work
  | extract hx =>
    unfold SeedX86.step compute simd at emit
    simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at emit
    split at emit <;> cases emit
    exact fit hx
  | @hsum x sh vs result hx eval =>
    let t := (stage a.cursor x 0 true).emit (.movImm .rax 0)
    have sum (js : List Nat) (b : Out) :
        (js.foldl (fun u j => u.add [.loadMem sh.lane .rcx .rsp (.ofNat (offset sh j)),
          .alu .add sh.lane .rax .rcx]) b).work = b.work := by
      induction js generalizing b with
      | nil => rfl
      | cons j js ih => rw [List.foldl_cons,ih]; rfl
    cases emit
    exact Nat.le_trans (fit hx) (Nat.le_of_eq (sum (List.range sh.laneCount) t).symm)
end SimdStep

section SimdCursor
namespace SimdStep
open Lane

variable {op : SimdOp} {feat : List CapVar} {args : List VReg} {d : VReg} {next : Expr}
  {val : RawVal} {sh : SimdShape} {z : StackRegion}

def CompiledOp (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (r : RawState) (s : PhysState) (a : SeedSite)
    (op : SimdOp) (feat : List CapVar) (args : List VReg) (d : VReg) (val : RawVal) :=
  ∃ post xs, StepLink prog q s a (.pure (.simd op feat) args d) post xs ∧
    SameSlots (a.cursor.bind d (valRep (result op))) post ∧
    Output z q mm rt r s post d val xs (need op)

theorem compileSweep {u xs} (site : VerifiedSite prog a (.step (.pure (.simd op feat) args d) next))
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (lt : d < a.cursor.reps.size) (pass : Pass) (piece : Piece a.src.id a.cursor u xs)
    (emit : step prog a.cursor (.pure (.simd op feat) args d) = .ok (sweepOut pass sh u d))
    (ty : valRep (result op) = .vec sh.width)
    (exec : ∀ t, StepLink prog q s a (.pure (.simd op feat) args d) t (sweepCode pass sh xs s.pc t d) →
      VectorSlot a.cursor t d sh → Output z q mm rt r s t d val (sweepCode pass sh xs s.pc t d) (need op)) :
    CompiledOp z prog q mm rt r s a op feat args d val := by
  obtain ⟨span,slot⟩ := piece.sweep pass site.reps lt (site.fixed emit)
  have pc : (a.src.id,a.cursor.code.size) = s.pc := by rw [b.pc,b.linked.2.1]
  rw [pc] at span
  have link := site.link b emit span
  exact ⟨_,_,link,by rw [ty]; exact sweepSlots piece d sh,exec _ link slot⟩

private theorem saveSlot {out u : Out} (slot : SlotUpdate out u d [d]) :
    SlotUpdate out (u.emit (.storePrivateSpill d .rax)) d [d] :=
  SameSlots.update (b := u) ⟨rfl,rfl⟩ slot

theorem toWordRead {x v} (hx : r.regs.find? x = some (.word v)) :
    RawMachine.word r x = some v := by rw [RawMachine.word,hx]; rfl

private theorem gatherOne {m : PhysMem} {o : Out} {x lanes}
    (regs : SeedRegs r.heap r.regs m o) (read : r.regs.find? x = some (.vec sh lanes)) :
    m.gather sh (o.words x) = some (.vec sh lanes) := by
  obtain ⟨wf,ws,holds,bytes⟩ := (regs _ _ read).2
  have gather {ks vs} (h : Holds m ks vs) :
      ks.mapM m.readPrivateSpill = some (vs.map (encodeLE .u64)) := by
    induction h with
    | nil => rfl
    | cons hd _ ih =>
      rw [Verify.mapM_cons,hd,Option.bind_eq_bind,Option.bind_some,ih]
      rfl
  unfold PhysMem.gather
  rw [gather holds,Option.bind_eq_bind,Option.bind_some,
    show (ws.map (encodeLE .u64)).flatten = ws.flatMap (encodeLE .u64) from rfl,bytes,
    laneBytes,decode_encode_simd wf]
  rfl

theorem Sources.gather {m : PhysMem} {o : Out} {vs}
    (h : Sources r sh args vs) (regs : SeedRegs r.heap r.regs m o) :
    (args.map o.words).mapM (m.gather sh) = some vs := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    rw [List.map_cons,Verify.mapM_cons,gatherOne regs hd,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

private theorem executeSpill {post : Out} {xs : List (List Nat)} {dst : List Nat}
    (image : SeedHeap r.heap s.mem z)
    (code : AtCode q s [.spillSimd op xs dst]) {m : PhysMem}
    (run : s.mem.spillSimd op xs dst = some m)
    (onlySpills : m = {s.mem with privateSpills := m.privateSpills})
    (regs : SeedRegs r.heap (r.regs.insert d val) m post) :
    Output z q mm rt r s post d val [.spillSimd op xs dst] (need op) := by
  let t := {s.advance with mem := m,flagsValid := false}
  have ex : PhysExec q mm rt s (.running t) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [code.head]
    dsimp only [Bind.bind,Option.bind]
    rw [run]
    rfl
  exact ⟨s,t,m.privateSpills,⟨image,rfl,fun _ _ => rfl,rfl⟩,fun _ _ => rfl,
    ⟨ex,rfl,rfl,rfl,rfl,onlySpills,rfl⟩,by rw [onlySpills] at regs; exact regs⟩

private theorem compileSpill {vs}
    (site : VerifiedSite prog a (.step (.pure (.simd op feat) args d) next))
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (lt : d < a.cursor.reps.size) (ext : spillOp op = true)
    (src : Sources r op.inputShape args vs) (eval : RawMachine.evalSimdOp op vs = some val)
    (good : SpillResult op val) : CompiledOp z prog q mm rt r s a op feat args d val := by
  let t := a.cursor.bind d (spillRep op)
  let xs := args.map a.cursor.words
  let instr := PhysInstr.spillSimd op xs (t.words d)
  let post := t.emit instr
  have emit : step prog a.cursor (.pure (.simd op feat) args d) = .ok post := by
    unfold step compute simd
    simp only [ext,↓reduceIte]
    rfl
  have link := site.link b emit ((Span.bind _ _ _).thenDo (Span.emit _ instr))
  have same : SameSlots t post := ⟨rfl,rfl⟩
  have shape : valRep (result op) = spillRep op := by
    cases op <;> first | contradiction | rfl
  refine ⟨post,_,link,by rw [shape]; exact same,?_⟩
  have loaded := src.gather b.regs
  cases good with
  | @word v rep =>
    have slot : SlotUpdate a.cursor post d [d] := by
      apply same.update
      unfold t
      rw [rep]
      exact site.reps.int lt _
    apply executeSpill b.sim.heap link.code _ rfl (b.regs.word slot v)
    unfold PhysMem.spillSimd xs
    rw [loaded,Option.bind_eq_bind,Option.bind_some,eval,Option.bind_eq_bind,Option.bind_some]
    change some (putWords s.mem (post.words d) [v]) = _
    rw [slot.shape]
    rfl
  | @vec sh lanes rep wf =>
    have slot : VectorSlot a.cursor post d sh := by
      apply site.reps.vector lt
      rw [← rep]
      exact same
    have size : (encodeSimdBytes sh lanes).length = (SimdShape.mk sh.width .u64).byteSize :=
      encodeSimdBytes_length wf
    obtain ⟨ws,dec⟩ := decodeSimdBytes_some_iff.mpr size
    have count := (decodeSimdBytes_wf dec).1
    have len : ws.length = (post.words d).length := by
      rw [count]
      change sh.byteSize / 8 = _
      rw [← slot.size,Nat.mul_div_cancel _ (by decide : 0 < 8)]
    have enc := (laneBytes _ _).trans (encode_decode_simd dec)
    apply executeSpill b.sim.heap link.code _ (putWords_spills _ _ _) (slot.insert b.regs wf len enc)
    unfold PhysMem.spillSimd xs
    rw [loaded,Option.bind_eq_bind,Option.bind_some,eval,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [dec]
    rfl

theorem compile (site : VerifiedSite prog a (.step (.pure (.simd op feat) args d) next))
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (lt : d < a.cursor.reps.size) (input : Ready r op args val) (room : Scratch r.heap s (need op)) :
    CompiledOp z prog q mm rt r s a op feat args d val := by
  cases input with
  | spill ext src eval good => exact compileSpill site b lt ext src eval good
  | @splat x sh v hx norm =>
    have piece : Piece a.src.id a.cursor (a.cursor.space sh.byteSize) [] :=
      ⟨Grows.space _ _,⟨rfl,rfl⟩,fun _ _ => Span.space _ _⟩
    exact compileSweep (sh := sh) site b lt (.splat v)
      (piece.thenDo (Piece.emit _ (.loadPrivateSpill x .rax))) rfl rfl
      (fun _ link slot => SimdStep.splat (toWordRead hx) norm b link slot room)
  | @shift x y sh op vs amt result hx hy eval =>
    refine compileSweep (sh := sh) site b lt (.shift op amt)
      ((Piece.stage _ x 0 true).thenDo (Piece.emit _ (.loadPrivateSpill y .rcx))) ?_ rfl
      (fun _ link slot => SimdStep.shifting hx (toWordRead hy) eval b link slot room)
    cases op <;> rfl
  | @bin x y sh op vs result ws hx hy eval =>
    refine compileSweep (sh := sh) site b lt (.bin op)
      ((Piece.stage _ x 0 true).stageAfter y sh.byteSize) ?_ rfl
      (fun _ link slot => SimdStep.binary hx hy eval b link slot room)
    cases op <;> rfl
  | @insert x y sh v vs j result hx hy norm eval =>
    let pre := [PhysInstr.loadPrivateSpill y .rax,.storeMem sh.lane .rsp (.ofNat (offset sh j)) .rax]
    let t := (stage a.cursor x 0 true).add pre
    have piece := (Piece.stage (fid := a.src.id) a.cursor x 0 true).thenDo (Piece.add _ pre)
    obtain ⟨u,h,_,_,keep⟩ := site.splitStep
    have eq : u = resultOut t d sh := by
      unfold step compute simd at h
      simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h; rfl
    subst u
    obtain ⟨span,slot⟩ := piece.vector site.reps lt (show Fixed a.layout a.cursor (resultOut t d sh) from keep)
    have link := site.link b h span
    exact ⟨_,_,link,(sameBind piece.slots d (.vec sh.width)).trans (SameSlots.stage _ _ _ _ _),
      SimdStep.insert hx (toWordRead hy) norm eval b link slot room⟩
  | @extract x sh vs j result hx eval =>
    let post := [PhysInstr.loadMem sh.lane .rax .rsp (.ofNat (offset sh j)),.storePrivateSpill d .rax]
    have piece := Piece.stage (fid := a.src.id) a.cursor x 0 true
    obtain ⟨u,h,_,_,_⟩ := site.splitStep
    have eq : u = ((stage a.cursor x 0 true).bind d (.int sh.lane)).add post := by
      unfold step compute simd at h
      simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h; rfl
    subst u
    have span := (Span.stage a.cursor x 0 true (final := a.layout) (fid := a.src.id)).thenDo
      ((Span.bind _ d (.int sh.lane)).thenDo (Span.add _ post))
    have link := site.link b h span
    exact ⟨_,_,link,(sameBind piece.slots d (.int sh.lane)).trans (SameSlots.add _ post),
      SimdStep.extract hx eval b link ((SameSlots.add _ post).update (piece.int site.reps lt _)) room⟩
  | @hsum x sh vs result hx eval =>
    let t := (stage a.cursor x 0 true).emit (.movImm .rax 0)
    have piece := (Piece.stage (fid := a.src.id) a.cursor x 0 true).thenDo
      (Piece.emit _ (.movImm .rax 0))
    have sum := sumPiece (final := a.layout) (fid := a.src.id) (d := d) sh t sh.laneCount 0
    rw [← List.range_eq_range'] at sum
    obtain ⟨span,same⟩ := sum
    have hd := Span.stage (final := a.layout) (fid := a.src.id) a.cursor x 0 true
    have code := hd.thenDo ((Span.emit _ (.movImm .rax 0)).thenDo span)
    have before := sameBind (piece.slots.trans same) d (.int sh.lane)
    have slot := before.update (site.reps.int lt sh.lane)
    have link := site.link b rfl code
    exact ⟨_,_,link,before.trans ⟨rfl,rfl⟩,
      SimdStep.hsum hx eval b link (saveSlot slot) room⟩
end SimdStep
end SimdCursor

theorem RunningSeed.simd {op feat args d next env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step (.pure (.simd op feat) args d) next)
    (c : CheckedAt prog ct a.src ft live (.step (.pure (.simd op feat) args d) next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r) :
    InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
  obtain ⟨z,check,agree,after⟩ := c.trace.step_inv
  obtain ⟨v,pureTy,bind⟩ := option_bind_some check
  have typed : ft.valTy d = some v := by
    rw [c.raw,FuncTypes.toRaw_valTy]
    exact agree.values _ _ (Verify.Ctx.bindV_val_same bind)
  have liveArgs := c.scope.pureArgs pureTy
  obtain ⟨val,eval,rel⟩ := h.bisim.pureStep h.sim raw eq liveArgs
  have input := SimdStep.ready h wf solo budget eq liveArgs eval
  have size := SimdStep.room h eq input
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨post,xs,link,same,tmp,t,ps,frame,keep,exec,regs⟩ :=
    SimdStep.compile (mm := mm) (rt := rt) site
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩ (h.names.lt typed) input
      (h.scratch budget size)
  have frames : ActiveFrames rt.zone prog q types a clean.heap {s with mem := tmp.mem} saved clean.callStack := by
    obtain ⟨parent,geom,rest⟩ := h.frames
    have le := Nat.add_le_add_left (Nat.le_trans size budget.work) s.sp
    refine ⟨parent,geom.transport (fun addr high => keep _ (Nat.le_trans le high)),
      rest.transport (.refl _) ?_⟩
    intro caller hit addr high
    apply keep
    exact Nat.le_trans le (Nat.le_trans geom.extent (Nat.le_trans (rest.lowerBound
      (fun c tail eq => Nat.le_of_eq (geom.link c tail eq)) caller hit)
      (Nat.le_trans (Nat.le_add_right _ _) high)))
  have names := h.names.bind typed
  rw [SimdStep.resultType (x := x) (args := args) (op := op) (f := feat) ((congrArg Prog.wordWidth (Verify.index_sound c.index).prog).trans h.sim.control.sim.program.width) pureTy] at names
  obtain ⟨_,run,new⟩ := h.workStep link eq rel (names.same same) frame frames exec regs
  exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,link.emit⟩,by rw [h.nextExpr raw eq]; exact c.next check after (c.scope.bind bind typed),
    (sep.bind h.names.ok _ _).same same,run,new⟩

theorem RunningSeed.direct {env tab x i next}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step i next)
    (c : CheckedAt prog ct a.src ft live (.step i next) env tab x)
    (sep : Separate a.cursor) (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r) :
    ∃ z post shadow t bound names, Follows prog env r x z a.cursor post ∧
      CheckedAt prog ct a.src ft bound y.expr env tab z ∧
      Separate post ∧ PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft bound names saved := by
  cases i with
  | pure op =>
    have run (small : ∀ v f, op ≠ PureOp.simd v f) :
        InstrProgress prog q types ct mm rt s a ft saved env tab r x y := by
      obtain ⟨_,_,_,_,check,tr,scope,emit,separate,run,ok⟩ :=
        h.scalar raw ((congrArg Prog.wordWidth (Verify.index_sound c.index).prog).trans h.sim.control.sim.program.width) eq c.scope sep c.trace c.raw small
      exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,emit⟩,by rw [h.nextExpr raw eq]; exact c.next check tr scope,separate,run,ok⟩
    cases op
    case simd => exact h.simd raw eq c sep budget wf solo
    all_goals exact run (by intro _ _ e; cases e)
  | effect =>
    rw [h.nextExpr raw eq]
    obtain ⟨_,_,_,_,_,_,check,tr,scope,emit,separate,run,ok⟩ :=
      h.effect raw eq c.scope sep c.trace c.raw
    exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,emit⟩,c.next check tr scope,separate,run,ok⟩
  | ghost =>
    rw [h.nextExpr raw eq]
    obtain ⟨_,_,_,_,_,_,check,tr,scope,emit,separate,run,ok⟩ :=
      h.ghost raw eq c.scope sep c.trace c.raw
    exact ⟨_,_,_,_,_,_,⟨_,_,eq,check,emit⟩,c.next check tr scope,separate,run,ok⟩
  | mem op =>
    cases op with
    | mkPack => exact h.mkPack raw eq c sep
    | openPack => exact h.openPack raw eq c sep

    | putTag => exact h.putTag raw eq c sep budget
    | splitCut => exact h.splitCut raw eq c sep wf solo budget
    | splitIdxPos => exact h.splitIdxPos raw eq c sep wf solo budget
    | ptrSplit => exact h.ptrSplit raw eq c sep
    | ptrField => exact h.ptrField raw eq c sep
    | staticPtr => exact h.staticPtr raw eq c sep
    | ptrJoin => exact h.ptrJoin raw eq c sep
    | mkFnPtr => exact h.mkFnPtr raw eq c sep
    | mkClosure => exact h.mkClosure raw eq c sep
    | pushStack =>
      rw [h.nextExpr raw eq]
      obtain ⟨_,_,_,_,new,follow,separate,run,ok⟩ := h.pushStack raw eq c sep budget
      exact ⟨_,_,_,_,_,_,follow,new,separate,run,ok⟩
    | freeCell i base mem =>
      rw [h.nextExpr raw eq]
      obtain ⟨_,_,_,new,follow,run,ok⟩ := h.freeCell wf solo budget raw eq c
      exact ⟨_,a.cursor.add [.loadPrivateSpill i .rdi,.callExtern 1 "rt_free_cell"],_,_,_,_,
        follow,new,sep,run,ok⟩
    | popStack =>
      rw [h.nextExpr raw eq]
      obtain ⟨_,_,_,new,follow,run,ok⟩ := h.popStack raw eq c
      exact ⟨_,a.cursor,_,_,_,_,follow,new,sep,run,ok⟩

    | load => exact h.access raw eq c sep budget h.work .load
    | take => exact h.access raw eq c sep budget h.work .take
    | put => exact h.access raw eq c sep budget h.work .put
    | store => exact h.access raw eq c sep budget h.work .store
    | oneLen => exact h.lengthOp raw eq c sep .one
    | zeroLen => exact h.lengthOp raw eq c sep .zero
    | lenBytes => exact h.lengthOp raw eq c sep .bytes
    | lenJoin => exact h.lengthOp raw eq c sep .join

namespace ABI.ResultsLayout
theorem recvEmpty {o post : Out} {cc ds}
    (emit : marshal o .receive cc ds = .ok post) :
    (ds.foldl (moveOne .receive) (banks o .receive cc)).stack = [] := by
  let m := ds.foldl (moveOne .receive) (banks o .receive cc)
  change (if m.stack.isEmpty then Except.ok m.out
    else Except.error "return exceeds ABI register banks") = .ok post at emit
  split at emit
  · exact List.isEmpty_iff.mp (by assumption)
  · cases emit

end ABI.ResultsLayout

namespace LexicalCall

theorem resolve {env x o σ target sig fs args tail callee}
    (index : Verify.index prog = some env)
    (scope : LiveScope x ft live) (inv : SSA ft o ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (check : Verify.resolve env x σ target = some (sig,fs))
    (code : SeedX86.resolve prog o target args tail = .ok callee)
    (closed : prog.externs = []) :
    TargetLive live target ∧ callee.returns = sig.retVals := by
  cases target with
  | extern fid =>
    obtain ⟨_,_,check⟩ := option_bind_some check
    obtain ⟨_,get,_⟩ := option_bind_some check
    rw [Verify.index_foreign index,Prog.lookupExtern?,closed] at get
    cases get
  | direct fid =>
    obtain ⟨f,get,check⟩ := option_bind_some check
    cases check
    rw [Verify.index_functions index] at get
    rw [SeedX86.resolve,get] at code
    cases code
    exact ⟨trivial,rfl⟩
  | indirect i =>
    obtain ⟨ty,ptr,check⟩ := option_bind_some check
    cases ty <;> try cases check
    obtain ⟨_,get,check⟩ := option_bind_some check
    cases check
    have mem := scope.mem ptr
    obtain ⟨_,rep⟩ := inv.rep (sub _ mem) (scope.agrees _ _ ptr)
    rw [Verify.index_sigs index] at get
    rw [SeedX86.resolve,rep] at code
    dsimp only [valRep,placed] at code
    rw [get] at code
    cases code
    exact ⟨mem,rfl⟩
  | closure i =>
    obtain ⟨ty,ptr,check⟩ := option_bind_some check
    cases ty <;> try cases check
    obtain ⟨_,get,check⟩ := option_bind_some check
    obtain ⟨_,_,check⟩ := option_bind_some check
    cases check
    have mem := scope.mem ptr
    obtain ⟨_,rep⟩ := inv.rep (sub _ mem) (scope.agrees _ _ ptr)
    rw [Verify.index_sigs index] at get
    rw [SeedX86.resolve,rep] at code
    dsimp only [valRep,placed] at code
    rw [get] at code
    cases code
    exact ⟨mem,rfl⟩

theorem outputs {x z sig ds cs σ q}
    (scope : LiveScope x ft live)
    (check : Verify.outputs x sig ds cs σ q = some z)
    (agree : ∀ i ty, z.val i = some ty → ft.valTy i = some ty) :
    LiveScope z ft (ds.reverse ++ live) ∧ ds.Nodup ∧ (∀ j ∈ ds, x.vs.size ≤ j) ∧
    (∀ p ∈ ds.zip sig.retVals, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) := by
  obtain ⟨ren,_,check⟩ := option_bind_some check
  obtain ⟨u,fresh,check⟩ := option_bind_some check
  obtain ⟨v,bind,check⟩ := option_bind_some check
  obtain ⟨_,_,caps⟩ := option_bind_some check
  have stop := GhostScope.bindCaps caps
  have start : u.vs = x.vs := by
    obtain ⟨_,_,fresh⟩ := option_bind_some fresh
    obtain ⟨_,_,fresh⟩ := option_bind_some fresh
    cases fresh; rfl
  obtain ⟨_,len,fold⟩ := option_bind_some bind
  have count := Nat.eq_of_beq_eq_true (passedGuard len)
  have old := scope.rebase (y := u) (by intro j; rw [Verify.Ctx.val,start]; rfl)
  have after (j) : z.val j = v.val j := by rw [Verify.Ctx.val,stop]; rfl
  have aux {base : Verify.Ctx}
      (run : (ds.zip (sig.retVals.map (Verify.combine σ ren).substVal)).foldlM
        (fun a (i,t) => a.bindV i t) base = some v) (eq : base.vs = u.vs) := by
    exact LiveScope.valFold (x := base) (old.rebase (by intro j; rw [Verify.Ctx.val,eq]; rfl)) run
      (fun j t read => agree _ _ ((after j).trans read))
  obtain ⟨endScope,nd,low,typed,_⟩ := aux fold rfl
  rw [zipNames count] at endScope nd low
  change ∀ j ∈ ds, u.vs.size ≤ j at low
  rw [start] at low
  refine ⟨endScope.rebase after,nd,low,?_⟩
  clear endScope low nd fold
  have mapped (ts : List (ValTy PoolRef)) (js : List VReg)
      (hit : ∀ p ∈ js.zip (ts.map (Verify.combine σ ren).substVal), ft.valTy p.1 = some p.2) :
      ∀ p ∈ js.zip ts, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2 := by
    induction js generalizing ts with
    | nil => exact fun _ h => nomatch h
    | cons j js ih =>
      cases ts with
      | nil => exact fun _ h => nomatch h
      | cons t ts =>
        exact List.forall_mem_cons.mpr ⟨⟨_,hit (j,(Verify.combine σ ren).substVal t) (.head _),valRep_subst _ _⟩,
          ih ts (fun _ m => hit _ (.tail _ m))⟩
  exact mapped _ _ typed

end LexicalCall

theorem RegBisim.labels (h : RegBisim live ssa saved r clean) :
    r.joins = clean.joins ∧ r.joinLoops = clean.joinLoops ∧ r.loopTarget = clean.loopTarget :=
  by
    have j := congrArg RawState.joins h.same
    have l := congrArg RawState.joinLoops h.same
    have t := congrArg RawState.loopTarget h.same
    exact ⟨j,l,t⟩

theorem CheckedAt.call {env tab x target args caps ds outs sub fresh next callee}
    (c : CheckedAt prog ct a.src ft live (.call target args caps ds outs sub fresh next) env tab x)
    (inv : SSA ft a.cursor ssa) (subNames : ∀ i ∈ live, i ∈ ssa)
    (closed : prog.externs = [])
    (resolve : SeedX86.resolve prog a.cursor target args false = .ok callee) :
    TargetLive live target ∧ (∀ i ∈ args, i ∈ live) ∧ ds.Nodup ∧
    (∀ i ∈ ds, x.vs.size ≤ i) ∧
    (∀ p ∈ ds.zip callee.returns, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) ∧
    ∃ z, Verify.caller env x target args caps ds outs sub fresh = some z ∧ CheckedAt prog ct a.src ft (ds.reverse ++ live) next env tab z := by
  obtain ⟨z,run,agree,tr⟩ := c.trace.call_inv
  obtain ⟨stop,check⟩ := c.check
  rw [Verify.verifyExpr,run] at check
  obtain ⟨⟨sig,fs⟩,get,more⟩ := option_bind_some run
  obtain ⟨mem,rets⟩ := LexicalCall.resolve (σ := sub) c.index c.scope inv subNames get resolve closed
  obtain ⟨u,ins,outputs⟩ := option_bind_some more
  obtain ⟨_,gd,ins⟩ := option_bind_some ins
  obtain ⟨_,_,use⟩ := option_bind_some ins
  have before := GhostScope.useCaps use
  have aux {base : Verify.Ctx} (edge : Verify.outputs base sig ds outs sub fresh = some z)
      (vs : base.vs = x.vs) := by
    exact LexicalCall.outputs
      (c.scope.rebase (y := base) (by intro i; rw [Verify.Ctx.val,vs]; rfl)) edge
      (by intro i ty read; rw [c.raw,FuncTypes.toRaw_valTy]; exact agree.values _ _ read)
  obtain ⟨scope,nd,lo,ty⟩ := aux outputs before
  change ∀ j ∈ ds, u.vs.size ≤ j at lo
  rw [before] at lo
  rw [rets]
  exact ⟨mem,c.scope.args (Bool.and_eq_true_iff.mp (passedGuard gd)).2,nd,lo,ty,
    z,run,c.index,c.get,c.raw,scope,tr,stop,check⟩

def Continuation (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes)
    (a : SeedSite) (r : RawState) (live ssa : List VReg) (target : CallTarget)
    (args ds : List VReg) (next : Expr) : Prop :=
  ∀ post, invoke prog a.cursor target args ds = .ok post →
    ∃ env tab x src, Positioned prog ct ft env tab (a.withScope a.ctx post) x
      {r with expr := next} (ds.reverse ++ live) (ds.reverse ++ ssa) src

namespace RunningSeed

theorem callFrame {env tab x z target args caps ds outs sub fresh next callee pre post fid capacity}
    (h : RunningSeed z prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a z)
    (eq : r.expr = .call target args caps ds outs sub fresh next)
    (checked : CheckedAt prog ct a.src ft live (.call target args caps ds outs sub fresh next) env tab x)
    (collect : collectProgTypes prog = some ct) (sep : Separate a.cursor)
    (resume : Continuation prog ct ft a r live ssa target args ds next)
    (res : resolve prog a.cursor target args false = .ok callee)
    (marshalOK : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (invokeOK : invoke prog a.cursor target args ds = .ok post)
    (cont : VerifiedSite prog (a.withScope a.ctx post) next)
    (pos : u.pc = (clean.funcId,(pre.add callee.setup).code.size))
    (keep : Frame clean.heap s u) (sp : u.sp = s.sp)
    (bpEq : u.gprs.get .rbp = s.gprs.get .rbp)
    (ranges : u.mem.readOnlyRanges = s.mem.readOnlyRanges)
    (slots : u.mem.privateSpills = s.mem.privateSpills)
    (above : ∀ addr, s.sp + a.fn.frameBytes ≤ addr →
      u.mem.read addr .u64 = s.mem.read addr .u64)
    (fit : capacity ≤ a.layout.work) :
    ∃ rip, CallRoom clean.heap u rip ∧
      CallerFrames z prog q types clean.heap (called u fid rip).mem (u.gprs.get .rbp) capacity (calleeABI callee)
        (live :: saved) (ABI.saved clean ds next :: clean.callStack) (called u fid rip).callers ∧
      StackCovered clean.heap [] (ABI.saved clean ds next :: clean.callStack) := by
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have push := h.callPush budget eq
  have available : PushRoom clean.heap u := by
    constructor
    · rw [sp]; exact push.low
    · unfold PhysMem.writable
      rw [ranges,sp]
      exact push.writable
    · rw [sp]; exact push.vacant
    · rw [keep.callers,sp]; exact push.clear
  obtain ⟨parent,geom,rest⟩ := h.frames
  have depth (c) (hit : c ∈ u.callers) : s.sp + a.fn.frameBytes ≤ c.sp := by
    rw [keep.callers] at hit
    exact rest.lowerBound (fun k cs e => Nat.le_trans geom.extent
      (Nat.le_of_eq (geom.link k cs e))) _ hit
  have after : CallerFrames z prog q types clean.heap u.mem parent (incomingSize a.src) (returnABI a.src)
      saved clean.callStack u.callers := by
    have later := rest.transport (m' := u.mem) (.refl _) (by
      intro c hit addr le
      rw [← keep.callers] at hit
      exact above addr (Nat.le_trans (depth c hit) (Nat.le_trans (Nat.le_add_right _ _) le)))
    rw [keep.callers]
    exact later
  have height : (caller u).sp + 8 = s.sp := (Nat.sub_add_cancel available.low).trans sp
  obtain ⟨_,_,nd,lo,ty,_⟩ := checked.call h.names h.bisim.scope b.sim.program.closed res
  have separate := (Emission.invoke b.sim.program.closed invokeOK).slots h.names.ok sep
  obtain ⟨env',tab',z',src',position⟩ := resume _ invokeOK
  have maps := h.bisim.labels
  have pinned : CallerAt z prog q types clean.heap u.mem (ABI.saved clean ds next) (caller u)
      live ssa a ft target args callee pre post (u.gprs.get .rbp) parent u.callers := by
    refine ⟨?_,?_,?_,budget.work,?_,b.linked,h.sim.get,?_,(StableBlocks.refl _).regs b.regs slots,
      ?_,b.labels,res,marshalOK,?_,invokeOK,⟨_,_,_,_,src⟩,cont,?_,h.bisim.scope,h.names,ty,nd,checked.scope.fresh h.bisim.regs lo,
      separate.2,ct,env',tab',z',src',_,collect,position,rfl,maps.1,maps.2.1,maps.2.2⟩
    · rw [height,bpEq,keep.callers]
      exact geom.transport above
    · rw [height]; exact Nat.le_trans (Nat.le_add_right _ _) budget.frame.2
    · rw [height]; exact budget.frame
    · rw [height]; exact h.occupied
    · change u.pc.1 = clean.funcId
      rw [pos]
    · rw [height]; exact b.cells
    · change u.pc.2 + 1 = _
      rw [pos]
    · obtain ⟨stop,lo,fit⟩ := h.work
      rw [← h.bisim.expr,eq,lower,invokeOK] at lo
      exact ⟨stop,lo,fit⟩
  have linked : LinkedCodeImage q u.mem.code := by rw [keep.code]; exact h.linked
  obtain ⟨rip,addr,bound⟩ := pinned.returnAddress linked
  have frames := CallerFrames.cons pinned fit after
  refine ⟨rip,⟨available,by rw [sp]; exact budget.aligned,addr,bound⟩,?_,h.covered.suspend rfl⟩
  apply frames.transport (.refl _)
  intro k hit addr le
  apply push_preserves_above available (UInt64.ofNat rip)
  rcases List.mem_cons.mp hit with rfl | old
  · rw [height,← sp] at le
    exact le
  · rw [sp]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (depth _ old)
      (Nat.le_trans (Nat.le_add_right _ _) le))

end RunningSeed

namespace Invocation

structure EntryState (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (z : StackRegion) (f : Func) (fid : FuncId) (r : RawState) (s : PhysState)
    (saved : List (List VReg)) : Prop where
  program : SeedProgram prog q
  lookup : prog.lookupFunc? fid = some f
  pc : s.pc = (fid,0)
  code : LinkedCodeImage q s.mem.code
  addresses : CodeAddrsOk prog r.heap.codeAddrs
  image : SeedHeap r.heap s.mem z
  running : r.status = .running
  stack : SeedStack prog q r.heap s.mem r.callStack s.callers
  logs : SameLog r s
  frames : CallerFrames z prog q types r.heap s.mem (s.gprs.get .rbp) (incomingSize f) (returnABI f)
    saved r.callStack s.callers
  covered : StackCovered r.heap [] r.callStack
  link : ∀ c rest, s.callers = c :: rest → s.sp = c.sp
  room : ∀ fn, (q.funcs.find? fun g => g.id == fid) = some fn → FrameRoom z s.mem s.sp fn

theorem rebind {f : Func} {fid env vs}
    (bis : RegBisim live ssa saved r clean)
    (bind : RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some env) :
    RegBisim (f.paramVals.map Prod.fst).reverse (f.paramVals.map Prod.fst).reverse saved
      (entered r fid f env) (entered clean fid f env) := by
  have empty : LiveRegs [] .empty .empty := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro x v get
    rw [SortedMap.find?_empty] at get
    cases get
  obtain ⟨_,binds,regs⟩ := empty.bindVals bind
  rw [bind] at binds
  cases binds
  rw [List.append_nil] at regs
  exact ⟨fun _ m => m,regs,bis.frames,congrArg (fun u => entered u fid f env) bis.same⟩

def Arguments (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (z : StackRegion) (f : Func) (vs : List RawVal) (r : RawState)
    (s : PhysState) (saved : List (List VReg)) :=
  ∀ fn o final t, Compiled prog f fn o final →
    s.advance.enterFrame fn.frameBytes fn.maxAlign = some t →
    ActiveFrames z prog q types ⟨f,fn,{cc := f.cc},o,final⟩ r.heap t saved r.callStack →
    Scratch r.heap t fn.frameBytes → SeedHeap r.heap t.mem z →
    ∃ u, Transfer r.heap t (marshalCode final (((initial f).patch .enter).ports f.paramVals)
        .entry f.cc (f.paramVals.map Prod.fst)) u ∧
      Bindings r.heap u.mem o (f.paramVals.map Prod.fst) vs ∧
      ∀ addr, t.sp + fn.frameBytes ≤ addr → u.mem.read addr .u64 = t.mem.read addr .u64

theorem preserveFrames {h fs} {t u : PhysState} (frames : ActiveFrames zone prog q types a h t saved fs)
    (sp : u.sp = t.sp) (bp : u.gprs.get .rbp = t.gprs.get .rbp)
    (cs : u.callers = t.callers)
    (stable : ∀ addr, t.sp + a.fn.frameBytes ≤ addr → u.mem.read addr .u64 = t.mem.read addr .u64) :
    ActiveFrames zone prog q types a h u saved fs := by
  obtain ⟨parent,geom,rest⟩ := frames
  unfold ActiveFrames
  rw [sp,bp,cs]
  refine ⟨parent,geom.transport stable,rest.transport (.refl _) ?_⟩
  intro c hit addr le
  have all := rest.lowerBound (fun k ks eq =>
    Nat.le_trans geom.extent (Nat.le_of_eq (geom.link k ks eq))) c hit
  exact stable _ (Nat.le_trans all (Nat.le_trans (Nat.le_add_right _ _) le))

end Invocation

theorem Invocation.EntryState.run {fid f vs}
    (entry : EntryState prog q types rt.zone f fid clean s saved)
    (bis : RegBisim live ssa saved r clean)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (args : Arguments prog q types rt.zone f vs clean s saved) :
    let ds := (f.paramVals.map Prod.fst).reverse
    ∃ regs u a ft env tab x, RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some regs ∧
      PhysExec q mm rt s (.running u) ∧ a.src = f ∧ a.ctx.cc = f.cc ∧
      Separate a.cursor ∧ a.ctx.joins = [] ∧ ConcInit.EntryCtx env f x ∧ CheckedAt prog ct f ft ds f.body env tab x ∧
      RunningSeed rt.zone prog q types (entered r fid f regs) (entered clean fid f regs)
        u a ft ds ds saved := by
  intro ds
  have program := entry.program
  have lookup := entry.lookup
  obtain ⟨fn,find,funOK⟩ := program.lookup lookup
  obtain ⟨o,final,compiled⟩ := function_layout funOK
  let a : SeedSite := ⟨f,fn,{cc := f.cc},o,final⟩
  have idEq : f.id = fid := Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == fid) lookup)
  have link : a.linked prog q fid := ⟨lookup,idEq,find,funOK,compiled.done,rfl⟩
  have site : VerifiedSite prog a f.body :=
    ⟨compiled.start,final,compiled.body,Prefix.refl _,fun _ _ _ => rfl⟩
  obtain ⟨_,ft,_,found,typed⟩ := VerifiedSite.rawLookup built lookup
  obtain ⟨env,tab,x,ctx,check,_,params⟩ := CheckedAt.ofFunc program.verified collect built
    (List.mem_of_find?_eq_some lookup) (by rw [idEq]; exact found : types.get f.id = some ft)
  have names := compiled.ssa typed params
  have separate := ((Separate.init f).same (dst := (initial f).patch .enter)
    ⟨rfl,rfl⟩).ports ⟨(initial_ok f).dense,(initial_ok f).extra⟩ f.paramVals
  have span := entrySpan compiled.done compiled.entry
  have atFn := (span.located (initial_below _) (Grows.lower compiled.body).codePrefix).codeAt compiled.done
  let xs := marshalCode final (((initial f).patch .enter).ports f.paramVals)
    .entry f.cc (f.paramVals.map Prod.fst)
  have code : AtCode q s (enterFrame fn :: xs) :=
    ⟨fn,by rw [entry.pc]; exact find,by rw [entry.pc]; exact atFn⟩
  obtain ⟨room,t,space,active,_,backing⟩ := entry.frames.prologue (a := a)
    entry.covered entry.link entry.image (entry.room fn find)
    (fun _ => Linkage.validAlign program.closed compiled)
  obtain ⟨enter,first,pc⟩ := enterFrameRun (mm := mm) (rt := rt) code.head space room
  obtain ⟨u,moves,slots,stable⟩ := args fn o final t compiled space active backing (first.heap entry.image)
  obtain ⟨run,last,sp,bp,endPC⟩ := moves.run (mm := mm) (rt := rt) (code.tail pc)
  have keep := first.trans last
  obtain ⟨regs,binds,rs⟩ := slots.bind (env := .empty) (by
    intro i v hit; rw [SortedMap.find?_empty] at hit; cases hit)
  have pos : u.pc = (fid,o.code.size) := by
    have size := span.size
    rw [List.length_cons,show (initial f).code.size = 0 from rfl,Nat.zero_add] at size
    rw [endPC,pc,PhysState.advance,entry.pc,size,Nat.add_comm xs.length 1]
  have labels : a.labels prog .empty .empty none := by
    refine ⟨rfl,?_⟩
    intro j vs e hit
    rw [SortedMap.find?_empty] at hit
    cases hit
  have hw : SeedCells clean.heap u.sp fn.frameBytes [] := fun _ _ h => nomatch h
  have here := site.here link
  refine ⟨regs,u,a,ft,env,tab,x,binds,enter.trans run,rfl,rfl,
    separate.same (SameSlots.marshal compiled.entry),rfl,ctx,check,rebind bis binds,
    ⟨⟨⟨program,entry.addresses,keep.heap entry.image,entry.running,
      .body a link pos here labels rs hw,keep.stack entry.stack,?_,?_⟩,
      rfl,link,pos,here,labels,rs,hw⟩,site,built,found⟩,names,⟨final,compiled.body,Nat.le_refl _,
        (Linkage.compiled program.closed compiled).2.2.2.1⟩,
      preserveFrames active sp bp last.callers stable,?_,entry.covered,fun _ _ h => nomatch h⟩
  · rw [keep.trace]; exact entry.logs.1
  · rw [keep.trace]; exact entry.logs.2
  · rw [keep.code]; exact entry.code

theorem ABI.Transfer.ranges {h t xs} (tr : Transfer h s xs t) :
    t.mem.readOnlyRanges = s.mem.readOnlyRanges := by
  induction tr with
  | nil => rfl
  | cons hd _ ih => rw [ih]; cases hd <;> rfl

theorem FrameRoom.ranges {m m' z sp fn} (room : FrameRoom z m sp fn)
    (same : PhysMem.readOnlyRanges m' = m.readOnlyRanges) : FrameRoom z m' sp fn := by
  unfold FrameRoom PhysMem.writable at *
  rw [same]
  exact room

theorem Invocation.codeLookup {heap : RawHeap} {fid v} (ok : CodeAddrsOk prog heap.codeAddrs)
    (found : RawMachine.codeId heap v = some fid) : heap.codeAddrs.lookup fid = some v.toNat := by
  have aux {xs : List (FuncId × PhysAddr)} (keys : (xs.map Prod.fst).Nodup)
      (hit : (xs.find? fun e => e.2 == v.toNat).map Prod.fst = some fid) :
      xs.lookup fid = some v.toNat := by
    have mapped {ys : List (FuncId × PhysAddr)} {p} (mem : p ∈ ys) : p.1 ∈ ys.map Prod.fst := by
      induction mem with
      | head => exact .head _
      | tail _ _ ih => exact .tail _ ih
    induction xs with
    | nil => cases hit
    | cons hd tl ih =>
      rw [List.map_cons,List.nodup_cons] at keys
      rw [List.find?_cons] at hit
      rw [List.lookup_cons]
      split at hit
      · rename_i eq
        cases hit
        rw [nat_beq_self,Nat.eq_of_beq_eq_true eq]
      · have rest := ih keys.2 hit
        split
        · rename_i eq
          have mem := mapped (codeMember rest)
          rw [Nat.eq_of_beq_eq_true eq] at mem
          exact False.elim (keys.1 mem)
        · exact rest
  exact aux ok.keys found

theorem ABI.Target.shadow {vs target fid argv xs t callOp tailOp}
    (tr : Target r s vs target fid argv xs t callOp tailOp)
    (scope : TargetLive live target) (bis : RegBisim live ssa saved r clean) :
    Target clean s vs target fid argv xs t callOp tailOp := by
  cases tr with
  | direct => exact .direct
  | indirect read code addr =>
    rw [bis.heap] at code addr
    exact .indirect ((bis.word scope).trans read) code addr
  | closure read block bytes dec code addr =>
    rw [bis.heap] at block bytes code addr
    exact .closure ((bis.ptr scope).trans read) block bytes dec code addr

theorem ABI.Target.suspend {vs target fid argv xs t callOp tailOp}
    (tr : Target r s vs target fid argv xs t callOp tailOp) (ds next) :
    Target (ABI.suspend r ds next) s vs target fid argv xs t callOp tailOp := by
  cases tr with
  | direct => exact .direct
  | indirect read code addr => exact .indirect read code addr
  | closure read block bytes dec code addr => exact .closure read block bytes dec code addr

structure Invocation.Destination (prog : Prog) (r : RawState) (vs : List RawVal)
    (target : CallTarget) (tail : Bool) (callee : Callee) (fid : FuncId)
    (f : Func) (argv : List RawVal) : Prop where
  lookup : prog.lookupFunc? fid = some f
  bind : ∃ regs, RawMachine.bindVals .empty (f.paramVals.map Prod.fst) argv = some regs
  setup : ∀ t, ∃ u callOp tailOp,
    ABI.Target r t vs target fid argv callee.setup u callOp tailOp ∧
    callee.jump = (if tail then tailOp else callOp)

theorem Invocation.destination {target tail callee vs args o} (width : prog.wordWidth = .w64)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs)
    (code : SeedX86.resolve prog o target args tail = .ok callee)
    (go : RawMachine.enter prog r target vs = some y) :
    ∃ fid f argv, Destination prog r vs target tail callee fid f argv := by
  unfold RawMachine.enter at go
  cases target with
  | extern => cases go
  | direct fid =>
    dsimp only [Bind.bind,Option.bind] at go
    obtain ⟨f,get,go⟩ := option_bind_some go
    obtain ⟨_,bind,_⟩ := option_bind_some go
    rw [SeedX86.resolve,get] at code
    cases code
    exact ⟨fid,f,vs,get,⟨_,bind⟩,fun t => ⟨t,_,_,.direct,rfl⟩⟩
  | indirect i =>
    dsimp only [Bind.bind,Option.bind,pure,Pure.pure] at go
    obtain ⟨v,hv,go⟩ := option_bind_some go
    obtain ⟨fid,find,go⟩ := option_bind_some go
    obtain ⟨f,get,go⟩ := option_bind_some go
    obtain ⟨_,bind,_⟩ := option_bind_some go
    rw [SeedX86.resolve] at code
    split at code <;> try cases code
    split at code <;> cases code
    exact ⟨fid,f,vs,get,⟨_,bind⟩,fun _ => ⟨_,_,_,.indirect hv find (Invocation.codeLookup addresses find),rfl⟩⟩
  | closure i =>
    dsimp only [Bind.bind,Option.bind,pure,Pure.pure] at go
    rw [width] at go
    obtain ⟨⟨l,off⟩,ptr,go⟩ := option_bind_some go
    obtain ⟨bs,rd,go⟩ := option_bind_some go
    obtain ⟨v,dec,go⟩ := option_bind_some go
    obtain ⟨fid,find,go⟩ := option_bind_some go
    obtain ⟨f,get,go⟩ := option_bind_some go
    obtain ⟨_,bind,_⟩ := option_bind_some go
    obtain ⟨block,hit⟩ : ∃ b, r.heap.getBlock l = some b := by
      unfold RawHeap.readBytes at rd
      split at rd
      · cases rd
      · exact ⟨_,by assumption⟩
    rw [SeedX86.resolve] at code
    split at code <;> try cases code
    split at code <;> cases code
    exact ⟨fid,f,_,get,⟨_,bind⟩,fun _ => ⟨_,_,_,
      .closure ptr hit rd dec find (Invocation.codeLookup addresses find),rfl⟩⟩

theorem ABI.Target.unsuspend {vs target fid argv xs t callOp tailOp ds next}
    (tr : Target (ABI.suspend r ds next) s vs target fid argv xs t callOp tailOp) :
    Target r s vs target fid argv xs t callOp tailOp := by
  cases tr with
  | direct => exact .direct
  | indirect read code addr => exact .indirect read code addr
  | closure read block bytes dec code addr => exact .closure read block bytes dec code addr

theorem RunningSeed.callDestination {target args caps ds outs sub fresh next callee}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .call target args caps ds outs sub fresh next)
    (code : SeedX86.resolve prog a.cursor target args false = .ok callee) :
    r.stackUsed + rawCallFrameOverhead .w64 ≤ lim ∧
    ∃ vs fid f argv, RawMachine.values r args = some vs ∧
      Invocation.Destination prog r vs target false callee fid f argv := by
  obtain ⟨_,_,_,_,call,run,_⟩ := budget.call _ _ _ _ _ _ _ _ eq
  have room : r.stackUsed + rawCallFrameOverhead .w64 ≤ lim := by
    apply Nat.le_of_not_gt
    intro over
    unfold RawMachine.call at call
    rw [h.sim.control.sim.program.width,ite_eq_left over] at call
    cases call
    cases run
  have internal (id) : target ≠ .extern id := by
    intro e
    subst target
    unfold RawMachine.call at call
    rw [h.sim.control.sim.program.width,ite_eq_right (Nat.not_lt_of_ge room)] at call
    obtain ⟨_,_,call⟩ := option_bind_some call
    rw [Prog.lookupExtern?,h.sim.control.sim.program.closed] at call
    cases call
  obtain ⟨vs,read⟩ : ∃ vs, RawMachine.values r args = some vs := by
    unfold RawMachine.call at call
    rw [h.sim.control.sim.program.width,ite_eq_right (Nat.not_lt_of_ge room)] at call
    cases target with
    | extern => exact False.elim (internal _ rfl)
    | _ =>
      obtain ⟨_,hit,_⟩ := option_bind_some call
      exact ⟨_,hit⟩
  rw [callRaw h.sim.control.sim.program.width room internal read] at call
  have addrs : CodeAddrsOk prog (suspend r ds next).heap.codeAddrs := by
    change CodeAddrsOk prog r.heap.codeAddrs
    rw [h.bisim.heap]; exact h.sim.control.sim.addresses
  obtain ⟨fid,f,argv,dest⟩ := Invocation.destination h.sim.control.sim.program.width addrs code call
  refine ⟨room,vs,fid,f,argv,read,dest.lookup,dest.bind,?_⟩
  intro t
  obtain ⟨_,_,_,tr,jump⟩ := dest.setup t
  exact ⟨_,_,_,tr.unsuspend,jump⟩

theorem RunningSeed.callTo {env tab x target args caps ds outs sub fresh next callee pre post
    fid f vs argv t}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .call target args caps ds outs sub fresh next)
    (c : CheckedAt prog ct a.src ft live (.call target args caps ds outs sub fresh next) env tab x)
    (collect : collectProgTypes prog = some ct) (sep : Separate a.cursor)
    (resume : Continuation prog ct ft a r live ssa target args ds next)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (res : resolve prog a.cursor target args false = .ok callee)
    (mar : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (inv : invoke prog a.cursor target args ds = .ok post)
    (room : r.stackUsed + rawCallFrameOverhead .w64 ≤ lim) (read : RawMachine.values r args = some vs)
    (dest : Invocation.Destination prog r vs target false callee fid f argv)
    (result : returnABI f = calleeABI callee)
    (fit : incomingSize f ≤ a.layout.work)
    (send : Transfer clean.heap s (marshalCode a.layout a.cursor .call callee.cc callee.args) t)
    (slots : t.mem.privateSpills = s.mem.privateSpills)
    (above : ∀ addr, s.sp + a.fn.frameBytes ≤ addr → t.mem.read addr .u64 = s.mem.read addr .u64)
    (params : ∀ u callOp tailOp rip,
      Target r t vs target fid argv callee.setup u callOp tailOp → CallRoom clean.heap u rip →
      Invocation.Arguments prog q types rt.zone f argv (suspend clean ds next)
        (called u fid rip) (live :: saved)) :
    let bound := (f.paramVals.map Prod.fst).reverse
    ∃ shadow endS site ty env' tab' z, PhysExec q mm rt s (.running endS) ∧
      y.expr = f.body ∧ site.src = f ∧ site.ctx.cc = f.cc ∧ Separate site.cursor ∧
      site.ctx.joins = [] ∧ ConcInit.EntryCtx env' f z ∧ CheckedAt prog ct f ty bound f.body env' tab' z ∧
      RunningSeed rt.zone prog q types y shadow endS site ty bound bound (live :: saved) ∧
      y.callStack = ABI.saved r ds next :: r.callStack := by
  intro bound
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,_,res',mar',inv',cont,size,code⟩ := src.callCode b
  cases res.symm.trans res'
  cases mar.symm.trans mar'
  cases inv.symm.trans inv'
  obtain ⟨_,frame,_,_,_⟩ := send.run (mm := mm) (rt := rt) code.left.left
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs slots
  obtain ⟨u,callOp,tailOp,tr,jumpEq⟩ := dest.setup t
  change callee.jump = callOp at jumpEq
  subst callOp
  have targetLive := (c.call h.names h.bisim.scope b.sim.program.closed res).1
  obtain ⟨setup,jump,same⟩ := (tr.shadow targetLive h.bisim).setup (frame.heap b.sim.heap) regs
  have moves := send.append setup
  obtain ⟨run,keep,sp,bp,pos⟩ := moves.run (mm := mm) (rt := rt) code.left
  have loc : u.pc = (clean.funcId,(pre.add callee.setup).code.size) := by rw [pos,b.pc,size]
  obtain ⟨rip,space,frames,covered⟩ := h.callFrame (fid := fid) budget eq c collect sep resume
    res mar inv cont loc keep sp bp moves.ranges (by rw [same]; exact slots)
    (by rw [same]; exact above) fit
  rw [← result] at frames
  have call := jump.call (mm := mm) (rt := rt) (code.right pos).head space
  have head := returnSite (fid := fid) b res mar inv loc sp (by rw [same]; exact regs) space
  have reserve := space.toPushRoom.frame (UInt64.ofNat rip)
  let start := called u fid rip
  have entry : Invocation.EntryState prog q types rt.zone f fid (suspend clean ds next) start
      (live :: saved) := by
    refine ⟨b.sim.program,dest.lookup,rfl,?_,b.sim.addresses,
      (reserve.heap (keep.heap b.sim.heap)).spills [],b.sim.running,
      .cons head ((reserve.stack (keep.stack b.sim.stack)).spills []),?_,frames,covered,?_,?_⟩
    · change LinkedCodeImage q u.mem.code
      rw [keep.code]; exact h.linked
    · change SameLog clean u
      unfold SameLog
      rw [keep.trace]; exact ⟨b.sim.io,b.sim.mmio⟩
    · intro k ks stack
      change caller u :: u.callers = k :: ks at stack
      cases stack; exact pushed_sp u (UInt64.ofNat rip)
    · intro fn find
      obtain ⟨regs,bind⟩ := dest.bind
      have targetRoom := budget.callee _ _ _ _ _ _ _ _ eq _ _ fn read
        (tr.enter b.sim.program.width dest.lookup bind) find
      have height : start.sp = s.sp - 8 := (pushed_sp u (UInt64.ofNat rip)).trans
        (congrArg (fun n => n - 8) sp)
      rw [height]
      exact targetRoom.ranges moves.ranges
  obtain ⟨rs,endS,site,ty,env',tab',z,bind,enter,srcEq,cc,distinct,noJoins,context,check,new⟩ :=
    entry.run (mm := mm) (h.bisim.suspendCall ds next) collect h.sim.built (params _ _ _ _ tr space)
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  change RawMachine.call prog noRawExtern lim r target args ds next = _ at go
  rw [callRaw h.sim.control.sim.program.width room tr.internal read,(tr.suspend ds next).enter b.sim.program.width dest.lookup bind] at go
  cases go
  exact ⟨_,_,_,_,_,_,_,run.trans (call.trans enter),rfl,srcEq,cc,distinct,noJoins,context,check,new,rfl⟩

theorem LexicalCall.substitution (ts : List (ValTy PoolRef)) (σ : CallSubst) :
    (ts.map σ.substVal).map valRep = ts.map valRep := by
  induction ts with
  | nil => rfl
  | cons v ts ih => rw [List.map_cons,List.map_cons,List.map_cons,valRep_subst,ih]

theorem CheckedAt.tail {env tab x target args caps sub w callee}
    (c : CheckedAt prog ct a.src ft live (.tailCall target args caps sub w) env tab x)
    (inv : SSA ft a.cursor ssa) (subNames : ∀ i ∈ live, i ∈ ssa)
    (closed : prog.externs = [])
    (resolve : SeedX86.resolve prog a.cursor target args true = .ok callee) :
    TargetLive live target ∧ (∀ i ∈ args, i ∈ live) ∧
      a.src.retVals.map valRep = callee.returns.map valRep := by
  obtain ⟨_,run⟩ := c.check
  rw [Verify.verifyExpr] at run
  unfold Verify.tail at run
  split at run <;> try cases run
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨mem,rets⟩ := LexicalCall.resolve (σ := sub) c.index c.scope inv subNames res resolve closed
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,input,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some input
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,test,_⟩ := option_bind_some run
  have shape := congrArg (List.map valRep) (of_decide_eq_true (passedGuard test))
  rw [LexicalCall.substitution,LexicalCall.substitution] at shape
  rw [rets]
  exact ⟨mem,c.scope.args (Bool.and_eq_true_iff.mp (passedGuard gd)).2,shape⟩

theorem RunningSeed.tailDestination {target args caps sub w callee}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .tailCall target args caps sub w)
    (code : SeedX86.resolve prog a.cursor target args true = .ok callee) :
    r.hwStack = [] ∧ ∃ vs fid f argv, RawMachine.values r args = some vs ∧
      Invocation.Destination prog r vs target true callee fid f argv := by
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨_,gd,go⟩ := option_bind_some go
  obtain ⟨vs,read,enter⟩ := option_bind_some go
  have addresses : CodeAddrsOk prog r.heap.codeAddrs := by
    rw [h.bisim.heap]; exact h.sim.control.sim.addresses
  obtain ⟨fid,f,argv,dest⟩ := Invocation.destination h.sim.control.sim.program.width addresses code enter
  exact ⟨List.isEmpty_iff.mp (passedGuard gd),vs,fid,f,argv,read,dest⟩

theorem RunningSeed.tailTo {env tab x target args caps sub w callee fid f vs argv t}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .tailCall target args caps sub w)
    (c : CheckedAt prog ct a.src ft live (.tailCall target args caps sub w) env tab x)
    (collect : collectProgTypes prog = some ct)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (res : resolve prog a.cursor target args true = .ok callee)
    (read : RawMachine.values r args = some vs)
    (dest : Invocation.Destination prog r vs target true callee fid f argv)
    (result : returnABI f = returnABI a.src)
    (fit : incomingSize f ≤ incomingSize a.src)
    (send : Transfer clean.heap s (marshalCode a.layout a.cursor .tail callee.cc callee.args) t)
    (slots : t.mem.privateSpills = s.mem.privateSpills)
    (writes : ∀ addr, s.sp + a.fn.frameBytes ≤ addr →
      (addr + 8 ≤ entrySP a.fn s.sp (s.gprs.get .rbp) ∨
       entrySP a.fn s.sp (s.gprs.get .rbp) + 8 + incomingSize a.src ≤ addr) →
      t.mem.read addr .u64 = s.mem.read addr .u64)
    (params : ∀ u callOp tailOp left,
      Target r t vs target fid argv callee.setup u callOp tailOp →
      u.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some left →
      Invocation.Arguments prog q types rt.zone f argv clean (jumped left.advance fid) saved) :
    let bound := (f.paramVals.map Prod.fst).reverse
    ∃ shadow endS site ty env' tab' z, PhysExec q mm rt s (.running endS) ∧
      y.expr = f.body ∧ site.src = f ∧ site.ctx.cc = f.cc ∧ Separate site.cursor ∧
      site.ctx.joins = [] ∧ ConcInit.EntryCtx env' f z ∧ CheckedAt prog ct f ty bound f.body env' tab' z ∧
      RunningSeed rt.zone prog q types y shadow endS site ty bound bound saved ∧
      y.callStack = r.callStack := by
  intro bound
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,res',_,code⟩ := src.tailCode b
  cases res.symm.trans res'
  obtain ⟨_,frame,_,_,_⟩ := send.run (mm := mm) (rt := rt) code.left.left
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs slots
  obtain ⟨u,callOp,tailOp,tr,jumpEq⟩ := dest.setup t
  change callee.jump = tailOp at jumpEq
  subst tailOp
  have targetLive := (c.tail h.names h.bisim.scope b.sim.program.closed res).1
  obtain ⟨setup,jump,same⟩ := (tr.shadow targetLive h.bisim).setup (frame.heap b.sim.heap) regs
  have moves := send.append setup
  obtain ⟨run,keep,sp,bp,pos⟩ := moves.run (mm := mm) (rt := rt) code.left
  obtain ⟨left,step,height,link,frames⟩ := h.tailFrame (fid := fid) fit keep sp bp
    (by rw [same]; exact writes)
  rw [← result] at frames
  obtain ⟨exit,atJ,mem,cs,trace,r10,_⟩ := ABI.leave (mm := mm) (rt := rt) (code.right pos) step
  have jmp := (jump.keep mem r10).tail (mm := mm) (rt := rt) atJ.head
  have final : Frame clean.heap u left := ⟨by rw [mem]; exact fun x => x,by rw [mem],
    by rw [mem]; exact fun _ _ => rfl,cs,trace⟩
  have total := keep.trans final
  have empty := (h.tailDestination raw eq res).1
  have covered := h.covered
  rw [← h.bisim.stack,empty] at covered
  have entry : Invocation.EntryState prog q types rt.zone f fid clean (jumped left.advance fid) saved := by
    refine ⟨b.sim.program,dest.lookup,rfl,?_,b.sim.addresses,(total.heap b.sim.heap).spills [],
      b.sim.running,(total.stack b.sim.stack).spills [],?_,frames,covered,link,?_⟩
    · change LinkedCodeImage q left.mem.code
      rw [total.code]; exact h.linked
    · change SameLog clean left
      unfold SameLog
      rw [total.trace]; exact ⟨b.sim.io,b.sim.mmio⟩
    · intro fn find
      obtain ⟨regs,bind⟩ := dest.bind
      have targetRoom := budget.tail _ _ _ _ _ eq _ _ fn read
        (tr.enter b.sim.program.width dest.lookup bind) find
      change FrameRoom rt.zone _ left.sp fn
      rw [height]
      exact targetRoom.ranges (show left.mem.readOnlyRanges = _ by rw [mem,moves.ranges])
  obtain ⟨rs,endS,site,ty,env',tab',z,bind,enter,srcEq,cc,distinct,noJoins,context,check,new⟩ :=
    entry.run (mm := mm) h.bisim collect h.sim.built (params _ _ _ _ tr step)
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨_,_,go⟩ := option_bind_some go
  rw [read] at go
  change RawMachine.enter prog r target vs = _ at go
  rw [tr.enter b.sim.program.width dest.lookup bind] at go
  cases go
  exact ⟨_,_,_,_,_,_,_,run.trans (exit.trans (jmp.trans enter)),rfl,srcEq,cc,distinct,noJoins,context,check,new,rfl⟩

namespace ABI.GeneralArgs

theorem bank (cc : CallConv) : (x86ArgGprs cc).Nodup ∧
    ∀ r ∈ x86ArgGprs cc, r ≠ .rsp ∧ r ≠ .rbp := by
  cases cc <;> dsimp only [x86ArgGprs]
  all_goals
    first
      | exact ⟨.nil,fun _ e => nomatch e⟩
      | iterate 6 rw [List.nodup_cons,List.forall_mem_cons]
        refine ⟨⟨?_,?_,?_,?_,?_,?_,.nil⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,fun _ e => nomatch e⟩
        all_goals intro e
        all_goals repeat cases e <;> rename_i e

theorem portsEq (dir dir' : Direction) (eq : dir.reading = dir'.reading)
    (m : Moves) (xs : List VReg) : portsCode dir m xs = portsCode dir' m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have step : moveOne dir m x = moveOne dir' m x := by unfold moveOne; rw [eq]
    have port : portCode dir m x = portCode dir' m x := by unfold portCode; rw [eq]
    rw [portsCode,portsCode,step,port,ih]

theorem prologue {t : PhysState} {n al}
    (enter : s.advance.enterFrame n al = some t) (cc : CallConv) :
    ∀ i ∈ x86ArgGprs cc, t.gprs.get i = s.gprs.get i := by
  intro i hit
  obtain ⟨rsp,bp⟩ := (bank cc).2 i hit
  rw [PhysState.enterFrame] at enter
  split at enter
  · obtain ⟨_,_,enter⟩ := option_bind_some enter
    obtain ⟨_,push,enter⟩ := option_bind_some enter
    obtain ⟨_,_,enter⟩ := option_bind_some enter
    obtain ⟨_,_,push⟩ := option_bind_some push
    obtain ⟨_,_,push⟩ := option_bind_some push
    cases push; cases enter
    exact (GprFile.get_set_ne _ _ _ _ rsp).trans ((GprFile.get_set_ne _ _ _ _ bp).trans
      (GprFile.get_set_ne _ _ _ _ rsp))
  · obtain ⟨_,_,enter⟩ := option_bind_some enter
    cases enter
    exact GprFile.get_set_ne _ _ _ _ rsp

theorem epilogue {t : PhysState} {n al}
    (leave : s.advance.leaveFrame n al = some t) (cc : CallConv) :
    ∀ i ∈ x86ArgGprs cc, t.gprs.get i = s.gprs.get i := by
  intro i hit
  obtain ⟨rsp,bp⟩ := (bank cc).2 i hit
  rw [PhysState.leaveFrame] at leave
  split at leave
  · obtain ⟨_,_,leave⟩ := option_bind_some leave
    obtain ⟨_,_,leave⟩ := option_bind_some leave
    obtain ⟨_,_,leave⟩ := option_bind_some leave
    cases leave
    exact (GprFile.get_set_ne _ _ _ _ bp).trans ((GprFile.get_set_ne _ _ _ _ rsp).trans
      (GprFile.get_set_ne _ _ _ _ rsp))
  · obtain ⟨_,_,leave⟩ := option_bind_some leave
    cases leave
    exact GprFile.get_set_ne _ _ _ _ rsp

end ABI.GeneralArgs

def rawControl (r : RawState) := (r.callStack,r.joins,r.joinLoops,r.loopTarget)

namespace SavedControl
open RawMachine

theorem releaseStack {ptr stack} (ok : release r ptr stack = some y) :
    rawControl y = rawControl r := by
  unfold release at ok
  obtain ⟨⟨_,off⟩,_,ok⟩ := option_bind_some ok
  cases off <;> try cases ok
  iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases stack
  · cases ok; rfl
  · cases hw : r.hwStack with
    | nil => rw [hw] at ok; cases ok
    | cons h t =>
      cases h
      rw [hw] at ok
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok; rfl

theorem accessStack {ww : WordWidth} {ptr ds write} (ok : RawMachine.access ww ft r ptr ds write = some y) :
    rawControl y = rawControl r := by
  unfold RawMachine.access at ok
  obtain ⟨v,_,ok⟩ := option_bind_some ok
  cases v <;> try cases ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
  cases write
  · iterate 4 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl
  · iterate 4 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl

theorem memStack {op} (ok : RawMachine.memory prog ft lim choice r op = some y) :
    rawControl y = rawControl r := by
  cases op <;> rw [RawMachine.memory] at ok
  case load | store | take | put => exact accessStack ok
  case popStack | freeCell => exact releaseStack ok
  case pushStack =>
    unfold push at ok
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · obtain ⟨_,alloc,done⟩ := option_bind_some ok
      obtain ⟨⟨_,_⟩,_,vals⟩ := option_bind_some alloc
      cases vals; cases done; rfl
  case putTag =>
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok; rfl
  case mkPack =>
    iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,put,ok⟩ := option_bind_some ok
    obtain ⟨_,_,put⟩ := option_bind_some put
    cases put
    cases ok
    split <;> rfl
  case ptrField =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
    iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl
  case ptrSplit =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl
  case oneLen | zeroLen => cases ok; rfl
  case staticPtr =>
    iterate 4 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl
  case openPack | splitCut | splitIdxPos | lenJoin =>
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; rfl
  all_goals obtain ⟨_,_,ok⟩ := option_bind_some ok; cases ok; rfl
end SavedControl

theorem RunningSeed.stepStack {i next}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step i next) : rawControl y = rawControl r := by
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  cases i <;> obtain ⟨mid,step,done⟩ := option_bind_some go <;> cases done <;> change rawControl mid = rawControl r
  case mem => exact SavedControl.memStack step
  case pure op args d =>
    cases value : RawMachine.evalPure prog.wordWidth ft r op args <;> rw [value] at step <;> cases step
    rfl
  case ghost =>
    rename_i op
    cases op
    case castPosVal | castMem | uncastMem =>
      obtain ⟨_,_,step⟩ := option_bind_some step
      cases step; rfl
    case deposit =>
      obtain ⟨⟨_,_⟩,_,step⟩ := option_bind_some step
      cases step; rfl
    all_goals cases step <;> rfl
  case effect =>
    rename_i op
    cases op
    case mmioStore =>
      iterate 2 obtain ⟨_,_,step⟩ := option_bind_some step
      cases step; rfl
    case ioEmit | mmioLoad =>
      obtain ⟨_,_,step⟩ := option_bind_some step
      cases step; rfl
    all_goals cases step

theorem RunningSeed.jumpTo {env tab x j args caps w ps body outer names dst l z src head}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .jmp j args caps w)
    (c : CheckedAt prog ct a.src ft live (.jmp j args caps w) env tab x)
    (sep : Separate a.cursor)
    (target : JoinAt prog ct ft env tab a x r live ssa j ps body outer names dst l z src head) :
    let ctx := {a.ctx with head := src.head}
    let bound := (ps.map Prod.fst).reverse ++ outer
    ∃ shadow t, PhysExec q mm rt s (.running t) ∧ y.expr = body ∧ y.loopTarget = head ∧
      y.joins = r.joins ∧ y.joinLoops = r.joinLoops ∧ y.callStack = r.callStack ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope ctx dst) ft bound names saved := by
  intro ctx bound
  obtain ⟨_,check⟩ := c.check
  rw [Verify.verifyExpr] at check
  obtain ⟨port,hit,done⟩ := option_bind_some check
  obtain ⟨_,old,typesEq⟩ := target.port
  cases hit.symm.trans old
  have ok := (Lexical.complete done).2
  rw [typesEq] at ok
  have change := Edge.scopeChange h.names c.scope h.bisim.scope sep target.known target.typed ok
    target.distinct target.available (target.valid.size.trans h.names.size.symm) target.same
  have site : VerifiedSite prog (a.withScope ctx dst) body := target.original.weaken target.visible
  have labels : (a.withScope ctx dst).labels prog clean.joins clean.joinLoops head :=
    ⟨target.header.weaken target.visible,h.sim.control.labels.2⟩
  obtain ⟨shadow,t,exec,_,next⟩ := h.jump raw (caps := caps) (wit := w)
    (ctx := ctx) (.inl ⟨j,eq,target.target,target.loop,target.lookup⟩) change rfl target.label
    site labels target.scope target.valid (by
      obtain ⟨stop,run,fit⟩ := target.work
      exact ⟨stop,target.visible.weaken run,fit⟩)
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  rw [target.target,target.loop] at go
  obtain ⟨_,_,bind⟩ := option_bind_some go
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  cases bind
  exact ⟨shadow,t,exec,rfl,rfl,rfl,rfl,rfl,next⟩

theorem VerifiedSite.joinLayout {j ps caps noms body cont}
    (site : VerifiedSite prog a (.jp j ps caps noms body cont)) :
    let base := (a.cursor.reserve 1).ports ps
    let ctx := {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
    ∃ t : Out, lower prog ctx base cont = .ok t ∧ a.layout.labels[a.cursor.labels.size]? = some t.code.size ∧
      VerifiedSite prog (a.withScope a.ctx (t.mark a.cursor.labels.size)) body ∧
      VerifiedSite prog (a.withScope ctx base) cont := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i t run
    have ports := Grows.ports (a.cursor.reserve 1) ps
    have g := Grows.lower run
    have h := Grows.lower lo
    have lt := ports.labels
    rw [(reserve_spec _ _).1] at lt
    have lt' := Nat.le_trans lt g.labels
    have sz : (t.mark a.cursor.labels.size).labels.size = t.labels.size := Array.size_setIfInBounds
    have lt'' : a.cursor.labels.size < (t.mark a.cursor.labels.size).labels.size := by
      rw [sz]; exact lt'
    have start := (Grows.reserve a.cursor 1).trans ports
    have mark := (start.trans g).mark (Nat.le_refl _)
    refine ⟨t,run,(keep _ (Nat.le_refl _) (Nat.lt_of_lt_of_le lt'' h.labels)).trans
      ((h.keep _ lt'').trans (mark_get lt')),⟨site.start.trans mark,stop,lo,pfx,
      fun i le => keep i (Nat.le_trans mark.labels le)⟩,site.start.trans start,t,run,
      (Span.mark (final := a.layout) (fid := a.src.id) t _).extendsCode.trans
        (h.codePrefix.trans pfx),?_⟩
    intro i le bound
    have li : a.cursor.labels.size < i := Nat.le_trans lt le
    have bi : i < (t.mark a.cursor.labels.size).labels.size := by rw [sz]; exact bound
    exact (keep _ (Nat.le_of_lt li) (Nat.lt_of_lt_of_le bi h.labels)).trans
      ((h.keep i bi).trans (Array.getElem?_setIfInBounds.trans (ite_eq_right (Nat.ne_of_lt li))))

namespace ABI.Staging
open SimdStep
variable {h : RawHeap} {n i : Nat} {ws : List UInt64} {ds : List Nat} {t : PhysState}

theorem slice (room : Scratch h s n) {k off} (le : off + k ≤ n) :
    s.mem.writable (s.sp+off) k = true ∧ Vacant h (s.sp+off) k ∧
    ClearOf s.callers (s.sp+off) k := by
  have high : s.sp + off + k ≤ s.sp + n := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left le _
  refine ⟨PhysMem.subrange room.1 le,?_,?_⟩
  · intro l b get live
    exact (room.2.1 l b get live).imp (fun lo => Nat.le_trans lo (Nat.le_add_right _ _))
      (Nat.le_trans high)
  · intro c get
    exact (room.2.2 c get).imp (fun lo => Nat.le_trans lo (Nat.le_add_right _ _))
      (Nat.le_trans high)

theorem shrink (room : Scratch h s n) {k} (le : k ≤ n) : Scratch h s k :=
  slice (off := 0) room (by rw [Nat.zero_add]; exact le)

def chunksAt (write : Bool) (start : Nat) (ds : List Nat) :=
  (ds.zipIdx start).flatMap fun p => chunk write p.1 p.2

structure Unchanged (s t : PhysState) : Prop where
  gp : ∀ r, r ≠ .r10 → t.gprs.get r = s.gprs.get r
  xmm : t.xmms = s.xmms
  stack : t.callers = s.callers

theorem Unchanged.sp (keep : Unchanged s t) : t.sp = s.sp :=
  congrArg UInt64.toNat (keep.gp .rsp (by decide))

theorem Unchanged.trans (one : Unchanged s t) (two : Unchanged t u) : Unchanged s u :=
  ⟨fun _ ne => (two.gp _ ne).trans (one.gp _ ne),two.xmm.trans one.xmm,two.stack.trans one.stack⟩

theorem put (rd : Holds s.mem ds ws) (room : Scratch h s n)
    (fit : i*8 + ws.length*8 ≤ n) :
    ∃ t, Transfer h s (chunksAt true i ds) t ∧ Unchanged s t ∧
      t.mem = s.mem.writeSharedBytes (s.sp+i*8) (ws.flatMap (encodeLE .u64)) := by
  induction ds generalizing s i ws with
  | nil =>
    cases rd
    exact ⟨s,.nil,⟨fun _ _ => rfl,rfl,rfl⟩,rfl⟩
  | cons x ds ih =>
    cases rd with
    | @cons _ _ w ws rx rest =>
      rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm,← Nat.succ_mul] at fit
      let a := s.advance.setGpr .r10 w
      let b : PhysState := {a.advance with mem := s.mem.writeSharedBytes (s.sp+i*8) (encodeLE .u64 w)}
      have step : Unchanged s b := ⟨fun _ ne => GprFile.get_set_ne _ _ _ _ ne,rfl,rfl⟩
      obtain ⟨wr,vac,clear⟩ := slice (off := i*8) (k := 8) room
        (by rw [← Nat.succ_mul]; exact Nat.le_trans (Nat.le_add_right _ _) fit)
      have one : Transfer h s (chunk true x i) b := by
        rw [chunk,Nat.zero_add]
        exact .cons (.load rx (by decide) (by decide)) (.cons
          (.write (a := s.sp) (off := i*8) (spWord a) rfl wr vac clear) .nil)
      obtain ⟨t,tr,keep,mem⟩ := ih (s := b) (holdsSpills rest rfl) room fit
      refine ⟨t,one.append tr,step.trans keep,?_⟩
      rw [mem,List.flatMap_cons,write_append,encodeLE_length,Nat.succ_mul,← Nat.add_assoc]
      rfl

theorem get (len : ds.length = ws.length)
    (bytes : BytesAt s.mem (s.sp+i*8) (ws.flatMap (encodeLE .u64)))
    (fit : s.sp + i*8 + ws.length*8 ≤ 2^64) :
    ∃ t, Transfer h s (chunksAt false i ds) t ∧ Unchanged s t ∧
      t.mem = putWords s.mem ds ws := by
  induction ds generalizing s i ws with
  | nil =>
    cases ws <;> cases len
    exact ⟨s,.nil,⟨fun _ _ => rfl,rfl,rfl⟩,rfl⟩
  | cons x ds ih =>
    cases ws with
    | nil => cases len
    | cons w ws =>
      rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm,
        Nat.add_assoc s.sp (i*8) 8,← Nat.succ_mul] at fit
      rw [List.flatMap_cons] at bytes
      obtain ⟨rd,rest⟩ := BytesAt.split bytes
      rw [encodeLE_length,Nat.add_assoc] at rest
      let a := s.advance.setGpr .r10 w
      let b := a.putSlot x .r10
      have step : Unchanged s b := ⟨fun _ ne => GprFile.get_set_ne _ _ _ _ ne,rfl,rfl⟩
      have one : Transfer h s (chunk false x i) b := by
        have hd := Move.read (h := h) (dst := .r10) (spWord s) rd
          (by rw [Nat.succ_mul] at fit; rw [Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right _ (ws.length*8)) fit)
          (by decide) (by decide)
        rw [IntWidth.trunc64_u64] at hd
        rw [chunk,Nat.zero_add]
        exact .cons hd (.cons .save .nil)
      obtain ⟨t,tr,keep,mem⟩ := ih (s := b) (i := i+1) (Nat.succ.inj len)
        (by rw [Nat.succ_mul]; exact rest) fit
      exact ⟨t,one.append tr,step.trans keep,mem⟩

theorem length (ws : List UInt64) :
    (ws.flatMap (encodeLE .u64)).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,List.length_append,encodeLE_length,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]
    rfl

variable {o : Out} {x : VReg} {xr : X86Xmm} {width : SimdWidth} {bs : List UInt8}

structure Sent (s t : PhysState) (xr : X86Xmm) (bs : List UInt8) (n : Nat) : Prop where
  gp : ∀ r, r ≠ .r10 → t.gprs.get r = s.gprs.get r
  xmm : ∀ x, x ≠ xr → t.xmms.get x = s.xmms.get x
  result : t.xmms.get xr = bs
  stack : t.callers = s.callers
  mem : t.mem = s.mem.writeSharedBytes s.sp bs
  high : bs.length ≤ n

theorem sendVec (rd : Holds s.mem (o.words x) ws) (enc : ws.flatMap (encodeLE .u64) = bs)
    (len : bs.length = width.byteSize) (room : Scratch h s n) (fit : width.byteSize ≤ n) :
    ∃ t, Transfer h s (chunks o x true ++ [.loadVec width xr .rsp 0]) t ∧ Sent s t xr bs n := by
  have bound : ws.length * 8 ≤ n := by rw [← length,enc,len]; exact fit
  obtain ⟨p,tr,keep,mem⟩ := put (i := 0) rd room (by rw [Nat.zero_mul,Nat.zero_add]; exact bound)
  rw [Nat.zero_mul,Nat.add_zero,enc] at mem
  have high := of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1
  let t := p.advance.setXmm xr bs
  refine ⟨t,tr.append (.cons (.loadX len ?_ ?_) .nil),keep.gp,?_,?_,keep.stack,mem,by rw [len]; exact fit⟩
  · rw [keep.sp,mem]; exact BytesAt.written _ _ _
  · rw [keep.sp,len]; exact Nat.le_trans (Nat.add_le_add_left fit _) high
  · intro j ne
    change (p.xmms.set xr bs).get j = _
    rw [XmmFile.get_set_ne _ _ _ _ ne,keep.xmm]
  · exact XmmFile.get_set_same _ _ _

theorem recvVec (sizes : (o.words x).length = ws.length)
    (enc : ws.flatMap (encodeLE .u64) = bs) (len : bs.length = width.byteSize)
    (img : s.xmms.get xr = bs) (room : Scratch h s n) (fit : width.byteSize ≤ n) :
    ∃ t, Transfer h s (.storeVec width .rsp 0 xr :: chunks o x false) t ∧ Unchanged s t ∧
      t.mem = putWords (s.mem.writeSharedBytes s.sp bs) (o.words x) ws := by
  let p : PhysState := {s.advance with mem := s.mem.writeSharedBytes s.sp bs}
  have bound : ws.length * 8 ≤ n := by rw [← length,enc,len]; exact fit
  have high := of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1
  obtain ⟨t,tr,keep,mem⟩ := get (h := h) (s := p) (i := 0) sizes
    (by rw [enc]; exact BytesAt.written _ _ _) (Nat.le_trans (Nat.add_le_add_left bound _) high)
  exact ⟨t,.cons (.storeX img len (shrink room (by rw [len]; exact fit))) tr,
    ⟨keep.gp,keep.xmm,keep.stack⟩,mem⟩

def scalar (v : UInt64) := encodeLE .u64 v ++ encodeLE .u64 0

def lane : FloatWidth → IntWidth
  | .f32 => .u32
  | .f64 => .u64

theorem scalarTake (w : FloatWidth) (v : UInt64) :
    (scalar v).take w.byteWidth = encodeLE (lane w) v := by
  cases w <;> rfl

theorem scalarSize (v : UInt64) : (scalar v).length = 16 := by
  rw [scalar,List.length_append,encodeLE_length,encodeLE_length]
  rfl

theorem sendScalar {v : UInt64} (rd : Read s.mem x v) (room : Scratch h s n) (fit : 16 ≤ n) :
    ∃ t, Transfer h s [.loadPrivateSpill x .r10,.storeMem .u64 .rsp 0 .r10,.movImm .r10 0,
        .storeMem .u64 .rsp 8 .r10,.loadVec .v128 xr .rsp 0] t ∧ Sent s t xr (scalar v) n := by
  let a := s.advance.setGpr .r10 v
  let b : PhysState := {a.advance with mem := s.mem.writeSharedBytes s.sp (encodeLE .u64 v)}
  let c := b.advance.setGpr .r10 0
  let p : PhysState := {c.advance with mem := b.mem.writeSharedBytes (s.sp+8) (encodeLE .u64 0)}
  have eq : p.mem = s.mem.writeSharedBytes s.sp (scalar v) := by
    rw [scalar,write_append,encodeLE_length]
    rfl
  obtain ⟨wr,vac,clear⟩ := slice (off := 0) (k := 8) room (Nat.le_trans (by decide : 0+8 ≤ 16) fit)
  obtain ⟨wr',vac',clear'⟩ := slice (off := 8) (k := 8) room fit
  have high := of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1
  let t := p.advance.setXmm xr (scalar v)
  have size := scalarSize v
  have load : Move h p (.loadVec .v128 xr .rsp 0) t :=
    .loadX size (by rw [eq]; exact BytesAt.written _ _ _)
      (by rw [size]; exact Nat.le_trans (Nat.add_le_add_left fit _) high)
  have first : Move h a (.storeMem .u64 .rsp 0 .r10) b :=
    .write (a := s.sp) (off := 0) (spWord a) rfl wr vac clear
  have last : Move h c (.storeMem .u64 .rsp 8 .r10) p :=
    .write (a := s.sp) (off := 8) (spWord c) rfl wr' vac' clear'
  refine ⟨t,.cons (.load rd (by decide) (by decide)) (.cons first (.cons .zero
    (.cons last (.cons load .nil)))),?_,fun _ ne => XmmFile.get_set_ne _ _ _ _ ne,
    XmmFile.get_set_same _ _ _,rfl,eq,by rw [size]; exact fit⟩
  intro j ne
  exact (GprFile.get_set_ne b.gprs .r10 j 0 ne).trans (GprFile.get_set_ne s.gprs .r10 j v ne)

theorem recvScalar {v : UInt64} {w : FloatWidth}
    (img : s.xmms.get xr = scalar v) (small : (lane w).trunc64 v = v)
    (room : Scratch h s n) (fit : 16 ≤ n) :
    ∃ t, Transfer h s [.storeVec .v128 .rsp 0 xr,.loadMem (lane w) .r10 .rsp 0,
        .storePrivateSpill x .r10] t ∧ Unchanged s t ∧
      t.mem = setSlot (s.mem.writeSharedBytes s.sp (scalar v)) x v := by
  let p : PhysState := {s.advance with mem := s.mem.writeSharedBytes s.sp (scalar v)}
  have first : Move h s (.storeVec .v128 .rsp 0 xr) p :=
    .storeX img (scalarSize v) (shrink room (by rw [scalarSize]; exact fit))
  have bytes : BytesAt p.mem s.sp (encodeLE (lane w) v) := by
    have rd : BytesAt p.mem s.sp (scalar v) := BytesAt.written _ _ _
    conv at rd => arg 3; rw [← List.take_append_drop w.byteWidth (scalar v)]
    rw [← scalarTake]
    exact (BytesAt.split rd).1
  have high := of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1
  have len : (lane w).byteWidth ≤ 16 := by cases w <;> decide
  have second := Move.read (h := h) (s := p) (a := s.sp) (off := 0) (dst := .r10)
    (spWord p) bytes (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans len fit) _) high)
    (by decide) (by decide)
  rw [small] at second
  exact ⟨_,.cons first (.cons second (.cons .save .nil)),
    ⟨fun _ ne => GprFile.get_set_ne _ _ _ _ ne,rfl,rfl⟩,rfl⟩

end ABI.Staging
namespace ABI.Ports
open Staging SimdStep
variable {h : RawHeap} {n : Nat} {t : PhysState} {cur : Out} {i : VReg}

inductive Kind where
  | none
  | word
  | scalar (w : IntWidth)
  | vector (w : SimdWidth)

def kind : Rep → Kind
  | .erased => .none
  | .sse w => .scalar w
  | .vec w _ => .vector w
  | _ => .word

def kinds (cur : Out) (is : List VReg) := is.map fun i => kind (cur.rep i)

theorem kinds.same {post} (same : SameSlots cur post) (is) :
    kinds post is = kinds cur is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change kind (post.rep i) :: kinds post is = kind (cur.rep i) :: kinds cur is
    rw [ih,Out.rep,same.reps]; rfl

theorem wordSlot (one : kind (cur.rep i) = .word) : cur.words i = [i] := by
  rw [Out.words]
  cases eq : cur.rep i <;> rw [eq] at one <;> first | rfl | cases one

theorem vectorSize {w} (vec : kind (cur.rep i) = .vector w) :
    8 * (cur.words i).length = w.byteSize := by
  rw [Out.words]
  cases eq : cur.rep i <;> rw [eq] at vec <;> cases vec
  dsimp only
  rw [List.length_cons,List.length_range']
  cases w <;> rfl

theorem noSlot (none : kind (cur.rep i) = .none) : cur.rep i = .erased := by
  cases eq : cur.rep i <;> rw [eq] at none <;> first | rfl | cases none

theorem scalarSlot {w} (one : kind (cur.rep i) = .scalar w) : cur.rep i = .sse w := by
  cases eq : cur.rep i <;> rw [eq] at one <;> cases one
  rfl

theorem vectorSlot {w} (one : kind (cur.rep i) = .vector w) :
    ∃ start, cur.rep i = .vec w start := by
  cases eq : cur.rep i <;> rw [eq] at one <;> cases one
  exact ⟨_,rfl⟩

inductive Image (h : RawHeap) (s : PhysState) :
    List X86Reg → List X86Xmm → List Kind → List RawVal → Prop where
  | nil {gp vec} : Image h s gp vec [] []
  | erased {gp vec ks vs} : Image h s gp vec ks vs →
      Image h s gp vec (.none::ks) (.zeroSlot::vs)
  | word {gp vec ks vs val reg} : WordImage h val (s.gprs.get reg) → Image h s gp vec ks vs →
      Image h s (reg::gp) vec (.word::ks) (val::vs)
  | scalar {gp vec ks vs xr w v} : s.xmms.get xr = Staging.scalar v → (lane w).trunc64 v = v →
      Image h s gp vec ks vs → Image h s gp (xr::vec) (.scalar (lane w)::ks) (.word v::vs)
  | vector {gp vec ks vs xr sh lanes} : s.xmms.get xr = encodeSimdBytes sh lanes →
      SimdValWf sh lanes → Image h s gp vec ks vs →
      Image h s gp (xr::vec) (.vector sh.width::ks) (.vec sh lanes::vs)

variable {gp : List X86Reg} {vec : List X86Xmm} {ks : List Kind} {vs : List RawVal}

theorem Image.results (img : Image h s gp vec ks vs) : Results h s gp vec vs := by
  induction img with
  | nil => exact .nil
  | erased _ ih => exact .erased ih
  | word hd _ ih => exact .word hd ih
  | @scalar _ _ _ _ _ w _ bytes small _ ih =>
    refine .scalar (width := w) ?_ ih
    rw [bytes,scalarTake]
    exact (decodeWidth_encodeWidth (lane w) _).trans (congrArg some small)
  | vector bytes wf _ ih => exact .vector wf bytes ih

theorem Image.move (img : Image h s gp vec ks vs)
    (keep : ∀ i ∈ gp, t.gprs.get i = s.gprs.get i) (xmm : t.xmms = s.xmms) :
    Image h t gp vec ks vs := by
  induction img with
  | nil => exact .nil
  | erased _ ih => exact .erased (ih keep)
  | word hd _ ih =>
    exact .word (by rw [keep _ (.head _)]; exact hd) (ih (fun _ m => keep _ (.tail _ m)))
  | scalar bytes small _ ih => exact .scalar (by rw [xmm,bytes]) small (ih keep)
  | vector bytes wf _ ih => exact .vector (by rw [xmm,bytes]) wf (ih keep)

variable {b : Moves} {is : List VReg} {dir : Direction}

theorem stackNil (empty : (is.foldl (moveOne dir) b).stack = []) : b.stack = [] := by
  induction is generalizing b with
  | nil => exact empty
  | cons i is ih =>
    have step := ih (b := moveOne dir b i) empty
    have keep (xs : List (Nat × Nat)) (stack : List (Nat × Nat))
        (f : Nat × Nat → Nat × Nat) (eq : xs.foldl (fun acc e => f e :: acc) stack = []) :
        stack = [] := by
      induction xs generalizing stack with
      | nil => exact eq
      | cons x xs ih => cases ih _ eq
    have old {a} (eq : (stacked b i a).stack = []) : b.stack = [] :=
      keep (b.out.words i).zipIdx _ (fun e => (e.1,alignUp b.bytes a+8*e.2)) eq
    unfold moveOne at step
    dsimp only at step
    cases e : b.out.rep i <;> rw [e] at step
    all_goals first
      | exact step
      | (cases g : b.gp <;> rw [g] at step <;> first | exact step | exact old step)
      | (cases g : b.vec <;> rw [g] at step <;> first | exact step | exact old step)

theorem spillImpossible {a} (present : b.out.words i ≠ [])
    (empty : (stacked b i a).stack = []) : False := by
  have keep (xs : List (Nat × Nat)) (stack : List (Nat × Nat))
      (f : Nat × Nat → Nat × Nat) (eq : xs.foldl (fun acc e => f e :: acc) stack = []) :
      stack = [] ∧ xs = [] := by
    induction xs generalizing stack with
    | nil => exact ⟨eq,rfl⟩
    | cons x xs ih => cases (ih _ eq).1
  have nil := (keep (b.out.words i).zipIdx _ (fun e => (e.1,alignUp b.bytes a+8*e.2)) empty).2
  cases e : b.out.words i with
  | nil => exact present e
  | cons => rw [e] at nil; cases nil

structure BankOK (b : Moves) : Prop where
  gp : b.gp.Nodup
  xmm : b.vec.Nodup
  safe : ∀ reg ∈ b.gp, reg ≠ .rsp ∧ reg ≠ .rbp ∧ reg ≠ .r10

structure Kept (s t : PhysState) (n : Nat) (gp : List X86Reg) (vec : List X86Xmm) : Prop where
  mem : t.mem.privateSpills = s.mem.privateSpills
  high : Above s.mem t.mem (s.sp+n)
  gpKeep : ∀ reg ∉ gp, reg ≠ .r10 → t.gprs.get reg = s.gprs.get reg
  xmmKeep : ∀ reg ∉ vec, t.xmms.get reg = s.xmms.get reg

theorem Kept.refl : Kept s s n gp vec :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Kept.more {gp' vec'} (before : Kept s t n gp vec) (sp : t.sp = s.sp)
    (after : Kept t u n gp' vec') (g : ∀ j ∈ gp', j ∈ gp) (x : ∀ j ∈ vec', j ∈ vec) :
    Kept s u n gp vec :=
  ⟨after.mem.trans before.mem,fun i le => (after.high i (by rw [sp]; exact le)).trans
    (before.high i le),fun i miss ne => (after.gpKeep i (fun m => miss (g _ m)) ne).trans
      (before.gpKeep i miss ne),fun i miss => (after.xmmKeep i (fun m => miss (x _ m))).trans
      (before.xmmKeep i miss)⟩

theorem wordStep (word : kind (b.out.rep i) = .word)
    (empty : (moveOne dir b i).stack = []) :
    ∃ reg regs, b.gp = reg::regs ∧ (moveOne dir b i).gp = regs ∧
      (moveOne dir b i).vec = b.vec ∧
      portCode dir b i = [if dir.reading then .storePrivateSpill i reg else .loadPrivateSpill i reg] := by
  have present : b.out.words i ≠ [] := by rw [wordSlot word]; intro e; cases e
  unfold moveOne at empty ⊢
  unfold portCode
  dsimp only at empty ⊢
  cases eq : b.out.rep i <;> rw [eq] at word empty <;> try cases word
  all_goals
    cases bank : b.gp with
    | nil =>
      rw [bank] at empty
      exact False.elim (spillImpossible (a := 8) present empty)
    | cons => exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem scalarStep {w} (scalar : kind (b.out.rep i) = .scalar w)
    (empty : (moveOne dir b i).stack = []) (fit : (moveOne dir b i).out.work ≤ n) :
    ∃ xr xs, b.vec = xr::xs ∧ (moveOne dir b i).vec = xs ∧
      (moveOne dir b i).gp = b.gp ∧ 16 ≤ n := by
  have rep := scalarSlot scalar
  have present : b.out.words i ≠ [] := by rw [Out.words,rep]; intro e; cases e
  unfold moveOne at empty fit ⊢
  dsimp only at empty fit ⊢
  rw [rep] at empty fit ⊢
  cases bank : b.vec with
  | nil =>
    rw [bank] at empty
    exact False.elim (spillImpossible (a := 8) present empty)
  | cons =>
    rw [bank] at fit
    refine ⟨_,_,rfl,rfl,rfl,?_⟩
    cases rd : dir.reading <;> rw [rd] at fit <;>
      exact Nat.le_trans (Nat.le_max_left _ b.out.work) fit

theorem vectorStep {w} (vec : kind (b.out.rep i) = .vector w)
    (empty : (moveOne dir b i).stack = []) (fit : (moveOne dir b i).out.work ≤ n) :
    ∃ xr xs, b.vec = xr::xs ∧ (moveOne dir b i).vec = xs ∧
      (moveOne dir b i).gp = b.gp ∧ w.byteSize ≤ n := by
  obtain ⟨_,rep⟩ := vectorSlot vec
  have present : b.out.words i ≠ [] := by rw [Out.words,rep]; intro e; cases e
  unfold moveOne at empty fit ⊢
  dsimp only at empty fit ⊢
  rw [rep] at empty fit ⊢
  cases bank : b.vec with
  | nil =>
    rw [bank] at empty
    exact False.elim (spillImpossible (a := w.align) present empty)
  | cons xr xs =>
    rw [bank] at fit
    refine ⟨_,_,rfl,rfl,rfl,?_⟩
    rw [← vectorSize vec,← Nat.zero_add (8 * _)]
    cases rd : dir.reading <;> rw [rd] at fit
    · exact Nat.le_trans (stagedWork b.out i 0 true .r10) fit
    · exact Nat.le_trans (stagedWork (b.out.emit (.storeVec w .rsp 0 xr)) i 0 false .r10) fit

def Input (env : RegEnv) (i : VReg) : Kind → Prop
  | .scalar k => ∃ w v, k = lane w ∧ env.find? i = some (.word v) ∧ k.trunc64 v = v
  | .vector w => ∃ sh lanes, sh.width = w ∧ env.find? i = some (.vec sh lanes)
  | _ => True

def Emits (h : RawHeap) (s : PhysState) (n : Nat) (b : Moves) (i : VReg) (v : RawVal) :=
  let d := moveOne .send b i
  ∃ t, Transfer h s (portCode .send b i) t ∧ t.sp = s.sp ∧ t.callers = s.callers ∧
    BankOK d ∧ Kept s t n b.gp b.vec ∧
    (∀ j ∈ d.gp, j ∈ b.gp) ∧ (∀ j ∈ d.vec, j ∈ b.vec) ∧
    ∀ u ks vs, Kept t u n d.gp d.vec → Image h u d.gp d.vec ks vs →
      Image h u b.gp b.vec (kind (b.out.rep i)::ks) (v::vs)

theorem emitsX {xr xs bs v}
    (bank : BankOK b) (vec : b.vec = xr::xs)
    (tail : (moveOne .send b i).vec = xs) (gp : (moveOne .send b i).gp = b.gp)
    (send : ∃ t, Transfer h s (portCode .send b i) t ∧ Sent s t xr bs n)
    (result : ∀ u ks vs, (PhysState.xmms u).get xr = bs → Image h u b.gp xs ks vs →
      Image h u b.gp (xr::xs) (kind (b.out.rep i)::ks) (v::vs)) :
    Emits h s n b i v := by
  obtain ⟨t,tr,out⟩ := send
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (vec ▸ bank.xmm : (xr::xs).Nodup)
  refine ⟨t,tr,congrArg UInt64.toNat (out.gp .rsp (by decide)),out.stack,?_,?_,?_,?_,?_⟩
  · exact ⟨by rw [gp]; exact bank.gp,by rw [tail]; exact nd,by rw [gp]; exact bank.safe⟩
  · refine ⟨by rw [out.mem]; rfl,Above.write (Nat.add_le_add_left out.high _) out.mem,
      fun _ _ => out.gp _,?_⟩
    intro x miss
    exact out.xmm x (fun e => miss (by rw [vec,e]; exact .head _))
  · rw [gp]; exact fun _ e => e
  · rw [tail,vec]; exact fun _ e => .tail _ e
  · rw [gp,tail,vec]
    intro u ks vs keep img
    exact result _ _ _ ((keep.xmmKeep xr fresh).trans out.result) img

theorem emits {env v} (regs : SeedRegs h env s.mem b.out)
    (read : env.find? i = some v) (input : Input env i (kind (b.out.rep i)))
    (bank : BankOK b) (room : Scratch h s n)
    (empty : (moveOne .send b i).stack = []) (fit : (moveOne .send b i).out.work ≤ n) :
    Emits h s n b i v := by
  cases k : kind (b.out.rep i) <;> rw [k] at input
  case none =>
    have zero : b.out.words i = [] := by rw [Out.words,noSlot k]
    have value : v = .zeroSlot := by
      have image := (regs _ _ read).2
      rw [zero] at image
      cases v with
      | word => cases image
      | ptr => obtain ⟨_,_,rd⟩ := image; cases rd
      | vec => exact False.elim (regs.small read (.inl zero) _ _ rfl)
      | zeroSlot => rfl
    have skip : moveOne .send b i = b := by unfold moveOne; dsimp only; rw [noSlot k]
    have code : portCode .send b i = [] := by rw [portCode,noSlot k]
    unfold Emits
    dsimp only
    rw [skip,code,value,k]
    exact ⟨s,.nil,rfl,rfl,bank,.refl,fun _ e => e,fun _ e => e,fun _ _ _ _ => .erased⟩
  case word =>
    have single := wordSlot k
    have image : ∃ w, WordImage h v w := by
      have old := (regs _ _ read).2
      cases v with
      | word => exact ⟨_,.word _⟩
      | ptr => obtain ⟨_,addr,_⟩ := old; exact ⟨_,.ptr addr⟩
      | vec => exact False.elim (regs.small read (.inr single) _ _ rfl)
      | zeroSlot => cases (show b.out.words i = [] from old).symm.trans single
    obtain ⟨w,img⟩ := image
    obtain ⟨reg,rs,gp,tail,same,code⟩ := wordStep k empty
    have safe := bank.safe
    rw [gp,List.forall_mem_cons] at safe
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (gp ▸ bank.gp : (reg::rs).Nodup)
    let t := s.advance.setGpr reg w
    have tr : Transfer h s (portCode .send b i) t := by
      rw [code]
      exact .cons (.load (img.read regs read) safe.1.1 safe.1.2.1) .nil
    refine ⟨t,tr,congrArg UInt64.toNat (GprFile.get_set_ne _ _ _ _ (Ne.symm safe.1.1)),rfl,
      ⟨by rw [tail]; exact nd,by rw [same]; exact bank.xmm,by rw [tail]; exact safe.2⟩,
      ⟨rfl,fun _ _ => rfl,?_,fun _ _ => rfl⟩,?_,?_,?_⟩
    · intro j miss _
      exact GprFile.get_set_ne _ _ _ _ (fun e => miss (by rw [gp,e]; exact .head _))
    · rw [tail,gp]; exact fun _ e => .tail _ e
    · rw [same]; exact fun _ e => e
    · rw [tail,same,gp,k]
      intro u ks vs keep rest
      refine .word ?_ rest
      rw [keep.gpKeep _ fresh safe.1.2.2]
      change WordImage _ _ ((s.gprs.set reg w).get reg)
      rw [GprFile.get_set_same]; exact img
  case scalar w =>
    obtain ⟨f,x,rfl,found,small⟩ := input
    cases read.symm.trans found
    obtain ⟨xr,xs,vec,tail,gp,space⟩ := scalarStep k empty fit
    refine emitsX bank vec tail gp (bs := Staging.scalar x) ?_ ?_
    · rw [portCode,scalarSlot k,vec]
      exact sendScalar (WordImage.read (.word x) regs read) room space
    · rw [k]; exact fun _ _ _ img => .scalar img small
  case vector w =>
    obtain ⟨sh,lanes,rfl,found⟩ := input
    cases read.symm.trans found
    obtain ⟨wf,ws,rd,enc⟩ := (regs _ _ read).2
    obtain ⟨xr,xs,vec,tail,gp,space⟩ := vectorStep k empty fit
    refine emitsX bank vec tail gp (bs := encodeSimdBytes sh lanes) ?_ ?_
    · obtain ⟨_,rep⟩ := vectorSlot k
      rw [portCode,rep,vec]
      exact sendVec rd (enc.trans (laneBytes _ _)) (encodeSimdBytes_length wf) room space
    · rw [k]; exact fun _ _ _ img => .vector img wf

theorem send (regs : SeedRegs r.heap r.regs s.mem b.out)
    (read : RawMachine.values r is = some vs)
    (input : ∀ i ∈ is, Input r.regs i (kind (b.out.rep i)))
    (bank : BankOK b) (room : Scratch r.heap s n)
    (empty : (is.foldl (moveOne .send) b).stack = [])
    (fit : (is.foldl (moveOne .send) b).out.work ≤ n) :
    ∃ t, Transfer r.heap s (portsCode .send b is) t ∧ Kept s t n b.gp b.vec ∧
      Image r.heap t b.gp b.vec (kinds b.out is) vs := by
  unfold RawMachine.values at read
  induction is generalizing s b vs with
  | nil =>
    cases read
    exact ⟨s,.nil,.refl,.nil⟩
  | cons i is ih =>
    rw [Verify.mapM_cons] at read
    obtain ⟨v,head,read⟩ := option_bind_some read
    obtain ⟨_,tail,done⟩ := option_bind_some read
    cases done
    let d := moveOne .send b i
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp input
    rw [List.foldl_cons] at empty fit
    obtain ⟨t,tr,sp,stack,next,before,gp,vec,add⟩ := emits regs head one bank room (stackNil empty)
      (Nat.le_trans (Emission.moves .send d is).work fit)
    have same := SameSlots.move b .send i
    have slots : SeedRegs r.heap r.regs t.mem d.out :=
      (Branch.Retains.same (u := d.out) ⟨fun j _ _ => same.words j,Nat.le_of_eq same.next.symm,
        fun _ _ _ _ _ => List.not_mem_nil⟩ ((StableBlocks.refl _).regs regs before.mem))
    have space : Scratch r.heap t n := by
      unfold Scratch PhysMem.writable at room ⊢
      rw [tr.ranges,sp,stack]; exact room
    have more : ∀ j ∈ is, Input r.regs j (kind (d.out.rep j)) := by
      intro j m
      unfold Out.rep d
      rw [same.reps]; exact rest _ m
    obtain ⟨u,run,after,img⟩ := ih slots tail more next space empty fit
    rw [kinds.same same] at img
    exact ⟨u,tr.append run,before.more sp after gp vec,add u _ _ after img⟩

theorem retOK (o : Out) (cc : CallConv) (dir : Direction)
    (result : dir = .send ∨ dir = .receive) : BankOK (banks o dir cc) := by
  rcases result with rfl|rfl <;> cases cc <;>
    constructor <;> dsimp only [banks,x86RetGprs,x86RetXmms] <;> rw [ite_eq_left (rfl : true = true)]
  all_goals first
    | exact .nil
    | (intro _ e; cases e; done)
    | (rw [List.nodup_cons,List.nodup_cons,List.mem_singleton]
       exact ⟨(by intro e; cases e),List.not_mem_nil,.nil⟩)
    | (rw [List.forall_mem_cons,List.forall_mem_cons]
       exact ⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,fun _ e => nomatch e⟩)

theorem Input.sat {i ty v pools log inst} {env : RegEnv}
    (ok : ConcValSat prog h pools log inst ty v) (get : env.find? i = some v) :
    Input env i (kind (valRep ty)) := by
  cases ty with
  | bits b =>
    cases b with
    | int => trivial
    | float w =>
      cases v with
      | word v =>
        have lt : v.toNat < 256 ^ (lane w).byteWidth :=
          Nat.lt_of_lt_of_eq (show v.toNat < 256 ^ w.byteWidth from ok) (by cases w <;> rfl)
        have eq : (lane w).trunc64 v = v := by
          rw [IntWidth.trunc64,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]
        cases w with
        | f32 => exact ⟨.f32,v,rfl,get,eq⟩
        | f64 => exact ⟨.f64,v,rfl,get,eq⟩
      | _ => cases ok
    | vec sh =>
      cases v with
      | vec => obtain ⟨rfl,_⟩ := ok; exact ⟨_,_,rfl,get⟩
      | _ => cases ok
  | _ => trivial

theorem kindPlaced (start : Out) (r : Rep) : kind (placed start r) = kind r := by
  cases r <;> rfl

theorem arguments {x : Verify.Ctx} {ts : List (ValTy PoolRef)} {σ : CallSubst}
    {env tab t ghost act}
    (scope : LiveScope x ft live) (inv : SSA ft cur ssa)
    (active : SoundnessControl.Active prog ct sc choice.toSolo t env ghost act tab)
    (proj : r = Solo.project sc t t.expr) (bis : RegBisim live ssa saved r clean)
    (ok : x.args is (ts.map σ.substVal) = true)
    (ok' : act.ctx.args is (ts.map σ.substVal) = true) :
    kinds cur is = (ts.map valRep).map kind ∧ ∀ j ∈ is, Input clean.regs j (kind (cur.rep j)) := by
  induction is generalizing ts with
  | nil => cases ts <;> first | exact ⟨rfl,fun _ e => nomatch e⟩ | cases ok
  | cons i is ih =>
    cases ts with
    | nil => cases ok
    | cons ty ts =>
      have peel {y : Verify.Ctx} (args : y.args (i::is) ((ty::ts).map σ.substVal) = true) :
          y.val i = some (σ.substVal ty) ∧ y.args is (ts.map σ.substVal) = true := by
        obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
        rw [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
        exact ⟨of_decide_eq_true all.1,Bool.and_eq_true_iff.mpr
          ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩⟩
      obtain ⟨head,more⟩ := peel ok
      obtain ⟨head',more'⟩ := peel ok'
      obtain ⟨_,rep⟩ := inv.rep (bis.scope i (scope.mem head)) (scope.agrees _ _ head)
      obtain ⟨v,get,valid⟩ := scope.sat active proj bis head head'
      obtain ⟨shape,rest⟩ := ih more more'
      refine ⟨?_,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
      · change kind (cur.rep i) :: kinds cur is = kind (valRep ty) :: _
        rw [rep,kindPlaced,valRep_subst,shape]
      · rw [rep,kindPlaced]
        exact Input.sat valid get

end ABI.Ports
theorem RunningSeed.sendReturn {args caps wit env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .ret args caps wit)
    (check : CheckedAt prog ct a.src ft live (.ret args caps wit) env tab x)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    (∀ i ∈ args, i ∈ live) ∧
    clean.hwStack = [] ∧ ∃ t left vs,
      Send a clean s t left args vs (marshalCode a.layout a.cursor .send a.ctx.cc args) ∧
      SimdStep.Above s.mem t.mem (s.sp+a.fn.frameBytes) ∧
      Ports.Image clean.heap t (x86RetGprs a.ctx.cc) (x86RetXmms a.ctx.cc)
        ((a.src.retVals.map valRep).map Ports.kind) vs := by
  obtain ⟨thread,_,_,act,_,active,proj,_,func,_⟩ := h.select wf solo budget
  obtain ⟨_,atSite⟩ := active.check
  have here : thread.expr = .ret args caps wit := by rw [proj] at eq; exact eq
  rw [here,Verify.verifyExpr] at atSite
  obtain ⟨_,edge,_⟩ := option_bind_some atSite
  obtain ⟨_,guarded,_⟩ := option_bind_some edge
  obtain ⟨_,pass⟩ := check.check
  rw [Verify.verifyExpr] at pass
  obtain ⟨_,argsOK,_⟩ := option_bind_some pass
  have scope := check.scope.transfer argsOK
  obtain ⟨_,gd,_⟩ := option_bind_some argsOK
  have ok : x.args args (a.src.retVals.map wit.substVal) = true :=
    (Bool.and_eq_true_iff.mp (passedGuard gd)).2
  have ok' : act.ctx.args args (a.src.retVals.map wit.substVal) = true := by
    rw [func]; exact (Bool.and_eq_true_iff.mp (passedGuard guarded)).2
  obtain ⟨shape,inputs⟩ := Ports.arguments (σ := wit.toCallSubst) check.scope h.names active
    proj h.bisim ok ok'
  obtain ⟨site,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨vs,read,resume⟩ := option_bind_some go
  obtain ⟨_,gd,_⟩ := option_bind_some resume
  have empty : clean.hwStack = [] := h.bisim.stack.symm.trans
    (List.isEmpty_iff.mp (passedGuard gd))
  obtain ⟨_,mar,code⟩ := site.retCode b
  let m := banks a.cursor .send a.ctx.cc
  have zero := sendEmpty mar
  have fit : (args.foldl (moveOne .send) m).out.work ≤ a.layout.work := by
    obtain ⟨_,lo,room⟩ := h.work
    rw [h.bisim.expr.symm.trans eq,lower,mar] at lo
    dsimp only [Bind.bind,Except.bind] at lo
    cases lo
    change (if (args.foldl (moveOne .send) m).stack.isEmpty then Except.ok (args.foldl (moveOne .send) m).out
      else Except.error "return exceeds ABI register banks") = .ok _ at mar
    split at mar
    · cases mar; exact room.1
    · cases mar
  have vals : RawMachine.values clean args = some vs := (h.bisim.regs.reads scope).trans read
  obtain ⟨t,tr,keep,result⟩ := Ports.send (s := s) (b := m) b.regs vals inputs
    (Ports.retOK _ _ _ (.inl rfl)) (h.scratch budget (Nat.le_refl _)) zero fit
  change Ports.kinds m.out args = _ at shape
  rw [shape] at result
  have above : SimdStep.Above s.mem t.mem (s.sp+a.fn.frameBytes) :=
    fun _ le => keep.high _ (Nat.le_trans (Nat.add_le_add_left budget.work _) le)
  have all : Transfer clean.heap s (marshalCode a.layout a.cursor .send a.ctx.cc args) t := by
    unfold marshalCode
    dsimp only
    rw [zero,show ABI.stackArgs a.layout .send [] = [] from rfl,List.append_nil]
    exact tr
  obtain ⟨_,frame,sp,bp,_⟩ := all.run (mm := mm) (rt := rt) code.left
  obtain ⟨parent,geom,_⟩ := h.frames
  have atT : FrameGeom rt.zone a.fn t.mem t.sp (t.gprs.get .rbp) parent t.callers := by
    rw [sp,bp,frame.callers]
    exact geom.transport above
  obtain ⟨_,leave,_⟩ := atT.leave
  exact ⟨scope,empty,t,_,vs,⟨vals,all,result.results,leave⟩,above,result⟩

theorem RunningSeed.finishMain {env tab x args caps wit}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa [])
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .ret args caps wit)
    (c : CheckedAt prog ct a.src ft live (.ret args caps wit) env tab x)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    Finishes prog q types mm rt lim choice r s := by
  obtain ⟨scope,empty,_,_,_,send,_⟩ := h.sendReturn raw eq c wf solo budget
  have nil : clean.callStack = [] := by
    have stack := h.bisim.frames
    generalize clean.callStack = cs at stack ⊢
    generalize r.callStack = rs at stack
    cases stack; rfl
  exact h.bisim.finishReturn h.sim eq scope empty nil send

section ReceivePorts
namespace ABI.Ports
open Staging SimdStep
variable {h : RawHeap} {n : Nat} {t : PhysState} {cur : Out} {i : VReg}
  {b : Moves} {is : List VReg} {ks : List Kind} {vs : List RawVal}

theorem apart (sep : Separate cur) (lt : i < cur.reps.size)
    (dense : ∀ j ∈ is, j < cur.reps.size) (miss : i ∉ is) :
    ∀ x ∈ cur.words i, x ∉ is.flatMap cur.words := by
  induction is with
  | nil => exact fun _ _ => List.not_mem_nil
  | cons j is ih =>
    rw [List.mem_cons,not_or] at miss
    intro x hit m
    exact (List.mem_append.mp m).elim (sep _ lt _ (dense _ (.head _)) miss.1 _ hit)
      (ih (fun _ m => dense _ (.tail _ m)) miss.2 x hit)

theorem retain {m' v} (img : Resident h m cur i v)
    (same : ∀ j ∈ cur.words i, PhysMem.readPrivateSpill m' j = m.readPrivateSpill j) :
    Resident h m' cur i v := by
  have move {xs ys} (rd : Holds m xs ys)
      (keep : ∀ j ∈ xs, m'.readPrivateSpill j = m.readPrivateSpill j) :
      Holds m' xs ys := by
    induction rd with
    | nil => exact .nil
    | cons hd _ ih =>
      exact .cons ((keep _ (.head _)).trans hd) (ih (fun _ e => keep _ (.tail _ e)))
  obtain ⟨le,val⟩ := img
  refine ⟨le,?_⟩
  cases v with
  | word => exact move val same
  | ptr => obtain ⟨_,addr,rd⟩ := val; exact ⟨_,addr,move rd same⟩
  | zeroSlot => exact val
  | vec => obtain ⟨wf,_,rd,enc⟩ := val; exact ⟨wf,_,move rd same,enc⟩

def Takes (h : RawHeap) (s : PhysState) (n : Nat) (b : Moves) (cur : Out)
    (i : VReg) (ks : List Kind) (v : RawVal) (vs : List RawVal) :=
  let d := moveOne .receive b i
  ∃ t, Transfer h s (portCode .receive b i) t ∧ Unchanged s t ∧
    Above s.mem t.mem (s.sp+n) ∧ (∀ j ∉ cur.words i, t.mem.readPrivateSpill j = s.mem.readPrivateSpill j) ∧
    Resident h t.mem cur i v ∧ Image h t d.gp d.vec ks vs ∧ BankOK d

theorem takeX {xr xs v bs ws}
    (bank : BankOK b) (vec : b.vec = xr::xs)
    (tail : (moveOne .receive b i).vec = xs) (gp : (moveOne .receive b i).gp = b.gp)
    (run : Transfer h s (portCode .receive b i) t) (keep : Unchanged s t)
    (mem : t.mem = putWords (s.mem.writeSharedBytes s.sp bs) (cur.words i) ws)
    (fit : bs.length ≤ n) (head : Resident h t.mem cur i v)
    (more : Image h s b.gp xs ks vs) : Takes h s n b cur i ks v vs := by
  obtain ⟨_,nd⟩ := List.nodup_cons.mp (vec ▸ bank.xmm : (xr::xs).Nodup)
  refine ⟨t,run,keep,?_,?_,head,?_,?_,?_,?_⟩
  · intro j le
    rw [mem,putWords_spills]
    exact Above.write (Nat.add_le_add_left fit _) (m := s.mem)
      (m' := s.mem.writeSharedBytes s.sp bs) rfl j le
  · intro j miss
    rw [mem,putWords_other miss]; rfl
  · rw [gp,tail]
    exact more.move (fun _ m => keep.gp _ (bank.safe _ m).2.2) keep.xmm
  · rw [gp]; exact bank.gp
  · rw [tail]; exact nd
  · rw [gp]; exact bank.safe

theorem take {vals}
    (bank : BankOK b) (room : Scratch h s n)
    (empty : (moveOne .receive b i).stack = []) (fit : (moveOne .receive b i).out.work ≤ n)
    (same : SameSlots b.out cur) (ok : RepsOk cur) (lt : i < cur.reps.size)
    (img : Image h s b.gp b.vec (kind (b.out.rep i)::ks) vals) :
    ∃ v vs, vals = v::vs ∧ Takes h s n b cur i ks v vs := by
  generalize kindEq : kind (b.out.rep i) = k at img
  generalize gp : b.gp = regs at img
  generalize vec : b.vec = xmms at img
  cases img with
  | erased rest =>
    have skip : moveOne .receive b i = b := by unfold moveOne; dsimp only; rw [noSlot kindEq]
    have code : portCode .receive b i = [] := by rw [portCode,noSlot kindEq]
    rw [← gp,← vec] at rest
    refine ⟨_,_,rfl,?_⟩
    unfold Takes
    dsimp only
    rw [skip,code]
    exact ⟨s,.nil,⟨fun _ _ => rfl,rfl,rfl⟩,fun _ _ => rfl,fun _ _ => rfl,
      ⟨ok.bound lt,by rw [same.words,Out.words,noSlot kindEq]⟩,rest,bank⟩
  | @word rs _ _ _ val reg word rest =>
    obtain ⟨_,_,eq,tail,stay,code⟩ := wordStep kindEq empty
    cases gp.symm.trans eq
    rw [← vec] at rest
    have nd := bank.gp
    have safe := bank.safe
    rw [gp,List.nodup_cons] at nd
    rw [gp,List.forall_mem_cons] at safe
    have slots := (same.words i).trans (wordSlot kindEq)
    refine ⟨_,_,rfl,s.putSlot i reg,?_,⟨fun _ _ => rfl,rfl,rfl⟩,fun _ _ => rfl,?_,⟨ok.bound lt,?_⟩,
      ?_,⟨by rw [tail]; exact nd.2,by rw [stay]; exact bank.xmm,by rw [tail]; exact safe.2⟩⟩
    · rw [code]; exact .cons .save .nil
    · rw [slots]
      exact fun _ miss => spill_other _ (fun e => miss (List.mem_singleton.mpr e)) _
    · have rd : Read (s.putSlot i reg).mem i (s.gprs.get reg) :=
        PhysMem.readPrivateSpill_writePrivateSpill _ _ _
      rw [slots]
      generalize s.gprs.get reg = v at word rd
      cases word with
      | word => exact .cons rd .nil
      | ptr addr => exact ⟨_,addr,.cons rd .nil⟩
    · rw [tail,stay]
      exact rest.move (fun _ _ => rfl) rfl
  | @scalar _ xs _ _ xr w v bytes small rest =>
    obtain ⟨_,_,eq,tail,stay,size⟩ := scalarStep kindEq empty fit
    cases vec.symm.trans eq
    rw [← gp] at rest
    have slots : cur.words i = [i] := by rw [same.words,Out.words,scalarSlot kindEq]
    obtain ⟨t,run,keep,mem⟩ := recvScalar (x := i) bytes small room size
    refine ⟨_,_,rfl,takeX (bs := Staging.scalar v) (ws := [v]) bank vec tail stay
      ?_ keep (by rw [slots]; exact mem) (by rw [scalarSize]; exact size) ⟨ok.bound lt,?_⟩ rest⟩
    · rw [portCode,scalarSlot kindEq,vec]; exact run
    · rw [slots,mem]
      exact .cons (PhysMem.readPrivateSpill_writePrivateSpill _ _ _) .nil
  | @vector _ xs _ _ xr sh lanes bytes wf rest =>
    obtain ⟨_,_,eq,tail,stay,size⟩ := vectorStep kindEq empty fit
    cases vec.symm.trans eq
    rw [← gp] at rest
    have len : (encodeSimdBytes sh lanes).length = (b.out.words i).length * 8 := by
      rw [encodeSimdBytes_length wf,Nat.mul_comm,vectorSize kindEq]; rfl
    obtain ⟨ws,count,enc⟩ := wordChunks len
    obtain ⟨t,run,keep,mem⟩ := recvVec (o := b.out) (x := i) (width := sh.width)
      count.symm enc (encodeSimdBytes_length wf) bytes room size
    refine ⟨_,_,rfl,takeX (bs := encodeSimdBytes sh lanes) (ws := ws) bank vec tail stay
      ?_ keep (by rw [same.words]; exact mem) (by rw [encodeSimdBytes_length wf]; exact size)
      ⟨ok.bound lt,wf,ws,?_,enc.trans (laneBytes _ _).symm⟩ rest⟩
    · obtain ⟨_,rep⟩ := vectorSlot kindEq
      rw [portCode,rep,vec]; exact run
    · rw [mem,← same.words]
      exact putWords_holds _ (ok.distinct lt) (by rw [same.words]; exact count.symm)

theorem receive
    (bank : BankOK b) (room : Scratch h s n)
    (empty : (is.foldl (moveOne .receive) b).stack = [])
    (fit : (is.foldl (moveOne .receive) b).out.work ≤ n)
    (same : SameSlots b.out cur) (ok : RepsOk cur) (sep : Separate cur)
    (dense : ∀ i ∈ is, i < cur.reps.size) (nd : is.Nodup)
    (img : Image h s b.gp b.vec (kinds cur is) vs) :
    ∃ t, Transfer h s (portsCode .receive b is) t ∧ Above s.mem t.mem (s.sp+n) ∧
      (∀ j ∉ is.flatMap cur.words, t.mem.readPrivateSpill j = s.mem.readPrivateSpill j) ∧
      Bindings h t.mem cur is vs := by
  induction is generalizing s b vs with
  | nil =>
    change Image _ _ _ _ [] _ at img
    generalize b.gp = gp at img
    generalize b.vec = vec at img
    cases img
    exact ⟨s,.nil,fun _ _ => rfl,fun _ _ => rfl,.nil⟩
  | cons i is ih =>
    let d := moveOne .receive b i
    obtain ⟨lt,low⟩ := List.forall_mem_cons.mp dense
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    change Image _ _ _ _ (kind (cur.rep i)::kinds cur is) _ at img
    rw [Out.rep,same.reps] at img
    rw [List.foldl_cons] at empty fit
    obtain ⟨v,vals,rfl,t,tr,keep,above,other,hd,more,next⟩ :=
      take bank room (stackNil empty) (Nat.le_trans (Emission.moves .receive d is).work fit)
        same ok lt img
    have space : Scratch h t n := by
      unfold Scratch PhysMem.writable at room ⊢
      rw [tr.ranges,keep.sp,keep.stack]; exact room
    have step := SameSlots.move b .receive i
    have layout : SameSlots d.out cur :=
      ⟨same.reps.trans step.reps.symm,same.next.trans step.next.symm⟩
    obtain ⟨u,run,high,rest,tail⟩ := ih next space empty fit layout low uniq more
    refine ⟨u,tr.append run,fun j le => (high j (by rw [keep.sp]; exact le)).trans (above j le),
      ?_,.cons (retain hd (fun j e => rest j (apart sep lt low miss j e))) tail⟩
    intro j away
    rw [List.flatMap_cons,List.mem_append,not_or] at away
    exact (rest j away.2).trans (other j away.1)

theorem received {ts : List (ValTy PoolRef)}
    (inv : SSA ft cur ssa) (sub : ∀ i ∈ is, i ∈ ssa)
    (len : is.length = ts.length)
    (typed : ∀ p ∈ is.zip ts, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) :
    kinds cur is = (ts.map valRep).map kind ∧ ∀ i ∈ is, i < cur.reps.size := by
  induction is generalizing ts with
  | nil => cases ts <;> cases len; exact ⟨rfl,fun _ m => nomatch m⟩
  | cons d ds ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      obtain ⟨v,read,eq⟩ := typed (d,t) (.head _)
      obtain ⟨start,rep⟩ := inv.rep (sub d (.head _)) read
      change valRep v = valRep t at eq
      obtain ⟨shape,dense⟩ := ih (fun _ m => sub _ (.tail _ m))
        (Nat.succ.inj len) (fun _ m => typed _ (.tail _ m))
      refine ⟨?_,List.forall_mem_cons.mpr ⟨inv.lt read,dense⟩⟩
      change kind (cur.rep d) :: kinds cur ds = kind (valRep t) :: _
      rw [rep,kindPlaced,eq,shape]

end ABI.Ports
end ReceivePorts
theorem CallerAt.receiveAll {bp parent older h m f c site target params callee pre post vs env}
    (frame : CallerAt zone prog q types h m f c live ssa site ft target params callee pre post bp parent older)
    (closed : prog.externs = []) (domain : LiveRegs live env f.regs)
    (room : Scratch h s site.layout.work)
    (img : Ports.Image h s (x86RetGprs callee.cc) (x86RetXmms callee.cc)
      ((callee.returns.map valRep).map Ports.kind) vs) :
    ∃ t, SimdStep.Above s.mem t.mem (s.sp+site.fn.frameBytes) ∧
      Receive h f.regs site.cursor post f.outVals vs s t
        (marshalCode site.layout (recvCursor pre callee f.outVals) .receive callee.cc f.outVals) := by
  obtain ⟨len,emit,_⟩ := frame.receiveCode
  have inv := frame.receiveSSA frame.outputs
  have same := SameSlots.marshal emit
  obtain ⟨shape,dense⟩ := Ports.received inv
    (fun _ m => List.mem_append.mpr (.inl (List.mem_reverse.mpr m))) len frame.outputs
  let bank := banks (recvCursor pre callee f.outVals) .receive callee.cc
  have fit : (f.outVals.foldl (moveOne .receive) bank).out.work ≤ site.layout.work := by
    obtain ⟨_,lo,room⟩ := frame.room
    have le : post.work ≤ site.layout.work := Nat.le_trans (Emission.lower closed lo).work room.1
    change (if (f.outVals.foldl (moveOne .receive) bank).stack.isEmpty then
      Except.ok (f.outVals.foldl (moveOne .receive) bank).out else
      Except.error "return exceeds ABI register banks") = .ok post at emit
    split at emit
    · cases emit; exact le
    · cases emit
  rw [← shape] at img
  obtain ⟨t,run,high,keep,slots⟩ := Ports.receive (b := bank) (Ports.retOK _ _ _ (.inr rfl))
    room (ResultsLayout.recvEmpty emit) fit same inv.ok frame.disjoint dense frame.distinct img
  have before := (SameSlots.marshal frame.marshalOK).trans (SameSlots.add pre callee.setup)
  have old (j v) (hit : f.regs.find? j = some v) : post.words j = site.cursor.words j := by
    have fst := LexicalCall.zipNames len
    rw [same.words,recvCursor,ports_words _ (by rw [fst]; exact frame.fresh _ _ hit)]
    exact before.words _
  refine ⟨t,fun _ le => high _ (Nat.le_trans (Nat.add_le_add_left frame.work _) le),
    ?_,⟨old,?_,?_⟩,keep,slots⟩
  · unfold marshalCode
    dsimp only
    rw [ResultsLayout.recvEmpty emit,show ABI.stackArgs site.layout .receive [] = [] from rfl,
      List.append_nil]
    exact run
  · rw [same.next]
    exact Nat.le_trans (Nat.le_of_eq before.next.symm)
      (Grows.ports ((pre.add callee.setup).emit callee.jump) (f.outVals.zip callee.returns)).next
  · intro j v hit i read
    obtain ⟨_,_,ty,_⟩ := frame.ssa.known j (frame.scope _ (domain.domain j v hit))
    exact Ports.apart frame.disjoint (inv.lt ty) dense (frame.fresh j v hit) i
      (by rw [old j v hit]; exact read)

theorem CallerAt.scratch {bp parent older h m f c site target params callee pre post fs}
    (frame : CallerAt zone prog q types h m f c live ssa site ft target params callee pre post bp parent older)
    (more : CallerFrames zone prog q types h m parent (incomingSize site.src) (returnABI site.src)
      saved fs older)
    (cover : StackCovered h [] (f::fs)) (image : SeedHeap h m zone)
    (base : s.sp = c.sp + 8) (stack : s.callers = older)
    (writable : s.mem.writable (c.sp+8) site.fn.frameBytes = true) :
    Scratch h s site.layout.work := by
  obtain ⟨floor,clear⟩ := (CallerFrames.cons frame (Nat.le_refl _) more).incoming
  have inside : zone.contains (c.sp+8) site.layout.work :=
    ⟨frame.inside.1,Nat.le_trans (Nat.add_le_add_left frame.work _) frame.inside.2⟩
  unfold Scratch
  rw [base,stack]
  refine ⟨PhysMem.subrange (i := 0) writable (by rw [Nat.zero_add]; exact frame.work),
    image.vacant inside ?_,fun k hit => clear k (.tail _ hit)⟩
  intro l b get alive st
  obtain ⟨n,here|there⟩ := cover l b get alive st
  · cases here
  · exact .inr (floor _ _ n get there)

theorem RunningSeed.resumeAll {f fs c callers rest site callerType target params callee pre post
    callerLive names args caps wit bp parent env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa (callerLive :: rest))
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .ret args caps wit)
    (check : CheckedAt prog ct a.src ft live (.ret args caps wit) env tab x)
    (frame : CallerAt rt.zone prog q types clean.heap s.mem f c callerLive names site
      callerType target params callee pre post bp parent callers)
    (geom : FrameGeom rt.zone a.fn s.mem s.sp (s.gprs.get .rbp) bp s.callers)
    (more : CallerFrames rt.zone prog q types clean.heap s.mem parent (incomingSize site.src) (returnABI site.src) rest fs callers)
    (frames : clean.callStack = f :: fs) (stack : s.callers = c :: callers)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (cc : a.ctx.cc = callee.cc)
    (shape : a.src.retVals.map valRep = callee.returns.map valRep)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r) :
    ∃ shadow endS, PhysExec q mm rt s (.running endS) ∧
      RunningSeed rt.zone prog q types y shadow endS (site.withScope site.ctx post)
        callerType (f.outVals.reverse ++ callerLive) (f.outVals.reverse ++ names) rest := by
  obtain ⟨scope,empty,t,u,vs,send,above,img⟩ := h.sendReturn raw eq check wf solo budget
  obtain ⟨site',b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,code⟩ := site'.retCode b
  obtain ⟨_,sf,sp,bpEq,pos⟩ := send.transfers.run (mm := mm) (rt := rt) code.left
  obtain ⟨_,_,mem,_,_,_,ax,dx,xmm⟩ := ABI.leave (mm := mm) (rt := rt) (code.right pos) send.leave
  rw [shape,cc] at img
  have restored : Ports.Image clean.heap (restore u c callers)
      (x86RetGprs callee.cc) (x86RetXmms callee.cc) ((callee.returns.map valRep).map Ports.kind) vs := by
    refine img.move ?_ xmm
    intro reg hit
    cases conv : callee.cc <;> rw [conv] at hit <;> dsimp only [x86RetGprs] at hit
    all_goals try (cases hit; done)
    all_goals
      rcases List.mem_cons.mp hit with rfl|e
      · exact ax
      · rw [List.mem_singleton.mp e]; exact dx
  obtain ⟨_,_,real,_,domain,_⟩ := h.bisim.frames.top frames
  obtain ⟨bound,_,backed⟩ := budget.pop _ _ _ _ _ _ _ eq real stack
  have g : FrameGeom rt.zone a.fn t.mem t.sp (t.gprs.get .rbp) bp t.callers := by
    rw [sp,bpEq,sf.callers]
    exact geom.transport above
  obtain ⟨_,left,height,_⟩ := g.leave
  rw [send.leave] at left
  cases left
  have base : (restore u c callers).sp = c.sp + 8 := by
    change (UInt64.ofNat (u.sp + 8)).toNat = _
    rw [height,g.link _ _ (sf.callers.trans stack),uint64_toNat_ofNat_lt bound]
  have room : Scratch clean.heap (restore u c callers) site.layout.work := by
    refine frame.scratch more (by rw [← empty,← frames]; exact h.covered)
      b.sim.heap base rfl ?_
    have space := backed site.fn (by rw [frame.fid]; exact frame.link.2.2.1)
    change u.mem.writable _ _ = _
    rw [mem,PhysMem.writable,send.transfers.ranges]
    exact space
  obtain ⟨endS,kept,recv⟩ := frame.receiveAll b.sim.program.closed domain room restored
  rw [base] at kept
  obtain ⟨result,shadow,run,exec,new⟩ := h.ret (mm := mm) eq scope frame geom more frames stack
    empty budget frame.outputs send above kept recv
  cases raw.symm.trans run
  exact ⟨shadow,endS,exec,new⟩

theorem LabelMap.same {r y : RawState} {ctx src : SeedX86.Scope} (cc : ctx.cc = src.cc) (scope : ctx.joins = src.joins)
    (j : y.joins = r.joins) (l : y.joinLoops = r.joinLoops) : LabelMap src ctx r y :=
  ⟨cc,by intro i v h; rw [scope,j,l]; exact ⟨h,rfl,rfl⟩⟩

theorem Further.refl (x : Verify.Ctx) (live ssa : List VReg) (o : Out) :
    Further x x live ssa live ssa o o :=
  ⟨Nat.le_refl _,fun _ m => m,fun _ m => m,fun _ _ => rfl⟩

theorem Positioned.change {env tab x src}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (e : y.expr = r.expr) (j : y.joins = r.joins) (l : y.joinLoops = r.joinLoops)
    (head : y.loopTarget = r.loopTarget) :
    Positioned prog ct ft env tab a x y live ssa src :=
  ⟨by rw [e]; exact p.check,
    ⟨by rw [e]; exact p.lex.site,p.lex.ext,by rw [head]; exact p.lex.head,p.lex.absent⟩,
    Paths.move (a := a.withScope src a.cursor) (ctx := src) p.path (Further.refl _ _ _ _)
      (LabelMap.same rfl rfl j l) rfl head rfl rfl⟩

theorem RunningSeed.atEntry {env tab x zone}
    (h : RunningSeed zone prog q types r clean s a ft live ssa saved)
    (empty : a.ctx.joins = []) (context : ConcInit.EntryCtx env a.src x)
    (c : CheckedAt prog ct a.src ft live r.expr env tab x) :
    Positioned prog ct ft env tab a x r live ssa a.ctx := by
  obtain ⟨_,mid,_,bind,top⟩ := context
  have maps := Lexical.bindScope bind
  obtain ⟨_,_,top⟩ := option_bind_some top
  obtain ⟨_,_,top⟩ := option_bind_some top
  cases top
  refine ⟨c,⟨?_,ScopeExt.refl _,?_,?_⟩,.start ?_ maps.2⟩
  · rw [h.bisim.expr]
    exact h.sim.site
  · rw [h.bisim.labels.2.2]
    exact h.sim.control.labels.1
  · intro j _
    rw [empty]; rfl
  · intro j
    change mid.joins.get j = none
    rw [maps.1]
    unfold Verify.Table.get
    generalize (j+1).log2 = n
    cases n <;> rfl

theorem RunningSeed.resumeAny {rest callerLive args caps wit env tab x}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa (callerLive :: rest))
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .ret args caps wit)
    (check : CheckedAt prog ct a.src ft live (.ret args caps wit) env tab x)
    (collect : collectProgTypes prog = some ct)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t rest := by
  obtain ⟨bp,geom,frames⟩ := h.frames
  generalize stack : s.callers = cs at frames
  generalize callStack : clean.callStack = fs at frames
  generalize incomingSize a.src = cap at frames
  generalize shape : returnABI a.src = result at frames
  cases frames with
  | @cons _ names site callerType target params callee pre post f fs c cs _ _ parent _ frame _ more =>
    have cc : a.ctx.cc = callee.cc := h.sim.control.linked.2.2.2.2.2.trans (congrArg Prod.fst shape)
    have reps : a.src.retVals.map valRep = callee.returns.map valRep := congrArg Prod.snd shape
    obtain ⟨_,_,run,new⟩ := h.resumeAll raw eq check frame geom more callStack stack budget
      cc reps wf solo
    obtain ⟨_,_,_,_,_,_,same,checked,e,j,l,head⟩ := frame.checked
    cases same.symm.trans collect
    obtain ⟨g,gs,top,align,_⟩ := h.bisim.frames.top callStack
    have link : g.next = f.next := by have e := congrArg RawFrame.next align; exact e
    have go := h.transition raw
    rw [RawMachine.transition,h.bisim.func,h.sim.get,eq] at go
    dsimp only [Bind.bind,Option.bind] at go
    obtain ⟨_,_,res⟩ := option_bind_some go
    rw [RawMachine.resume,top] at res
    obtain ⟨_,_,res⟩ := option_bind_some res
    obtain ⟨_,_,done⟩ := option_bind_some res
    cases done
    have js : g.joins = f.joins := by have e := congrArg RawFrame.joins align; exact e
    have lp : g.joinLoops = f.joinLoops := by have e := congrArg RawFrame.joinLoops align; exact e
    have hd : g.loopTarget = f.loopTarget := by have e := congrArg RawFrame.loopTarget align; exact e
    exact ⟨_,run,_,_,_,_,_,_,_,_,_,new,frame.disjoint,checked.change (link.trans e.symm)
      (js.trans j.symm) (lp.trans l.symm) (hd.trans head.symm)⟩

namespace ABI.Arguments

theorem rounded (n : Nat) {a} (pos : 0 < a) : n ≤ alignUp n a := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    unfold alignUp
    rw [Nat.succ_add,Nat.succ_sub_one,Nat.mul_comm]
    have lt := Nat.mod_lt (n+a) pos
    have le := Nat.add_lt_add_left lt (a * ((n+a)/a))
    rw [Nat.div_add_mod] at le
    exact Nat.lt_of_add_lt_add_right le

theorem fitsFrame {f fn o final} (closed : prog.externs = []) (c : Compiled prog f fn o final) :
    o.work ≤ fn.frameBytes := by
  obtain ⟨_,aligned,_,_,work⟩ := Linkage.compiled closed c
  have pos : 0 < final.align := by
    have a := (Bool.and_eq_true_iff.mp aligned).1
    cases e : final.align with
    | zero => rw [e] at a; cases a
    | succ => exact Nat.zero_lt_succ _
  have cells : final.work ≤ final.cellsAt := by
    unfold Out.cellsAt
    split
    · exact Nat.le_refl _
    · exact rounded _ pos
  let used := final.cellsAt + final.cells + 8 * final.slots
  have le : o.work ≤ used := Nat.le_trans work (Nat.le_trans cells
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  rw [(finish_code c.done).1,Out.frame]
  refine Nat.le_trans le ?_
  split
  · exact rounded _ (by decide)
  · exact Nat.le_sub_of_add_le (rounded (used+8) (by decide))

end ABI.Arguments
section StackArguments
namespace ABI.Arguments
open Ports
variable {cur dst : Out} {b d : Moves} {is ds : List VReg} {h : RawHeap}
  {dir : Direction} {vs : List RawVal} {ws : List UInt64}

theorem holdsAppend {xs ys as bs} (one : Holds m xs as) (two : Holds m ys bs) :
    Holds m (xs ++ ys) (as ++ bs) := by
  induction one with
  | nil => exact two
  | cons hd _ ih => exact .cons hd ih

theorem flip {xs} (rd : Holds m xs ws) : Holds m xs.reverse ws.reverse := by
  induction rd with
  | nil => exact .nil
  | cons hd _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact holdsAppend ih (.cons hd .nil)

theorem split {xs ys as bs} (rd : Holds m (xs ++ ys) (as ++ bs)) (size : xs.length = as.length) :
    Holds m xs as ∧ Holds m ys bs := by
  induction xs generalizing as with
  | nil => cases as <;> cases size; exact ⟨.nil,rd⟩
  | cons i xs ih =>
    cases as with
    | nil => cases size
    | cons a as =>
      rw [List.cons_append,List.cons_append] at rd
      cases rd with
      | cons hd rest =>
        obtain ⟨first,second⟩ := ih rest (Nat.succ.inj size)
        exact ⟨.cons hd first,second⟩

theorem holdsSize {xs} (rd : Holds m xs ws) : xs.length = ws.length := by
  induction rd with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem spill {i j v} (img : Resident h m cur i v)
    (len : (dst.words j).length = (cur.words i).length)
    (bound : ∀ a ∈ dst.words j, a < dst.nextSlot) :
    ∃ ws, Holds m (cur.words i) ws ∧ ∀ m', Holds m' (dst.words j) ws → Resident h m' dst j v := by
  obtain ⟨_,val⟩ := img
  cases v with
  | ptr =>
    obtain ⟨w,addr,rd⟩ := val
    exact ⟨_,rd,fun _ r => ⟨bound,_,addr,r⟩⟩
  | word => exact ⟨_,val,fun _ r => ⟨bound,r⟩⟩
  | zeroSlot =>
    change cur.words i = [] at val
    rw [val] at len
    exact ⟨[],by rw [val]; exact .nil,fun _ _ => ⟨bound,List.eq_nil_of_length_eq_zero len⟩⟩
  | vec =>
    obtain ⟨wf,ws,rd,enc⟩ := val
    exact ⟨_,rd,fun _ r => ⟨bound,wf,ws,r,enc⟩⟩

theorem slotCount {i j} (eq : kind (cur.rep i) = kind (dst.rep j)) :
    (cur.words i).length = (dst.words j).length := by
  have count {o : Out} {x} : (o.words x).length = (match kind (o.rep x) with
      | .none => 0
      | .vector w => w.byteSize / 8
      | _ => 1) := by
    rw [Out.words]
    cases o.rep x with
    | vec w n =>
      dsimp only [kind]
      rw [List.length_cons,List.length_range']
      cases w <;> rfl
    | _ => rfl
  rw [count,count (o := dst),eq]

inductive Picks : List VReg → List VReg → List VReg → Prop where
  | nil : Picks [] [] []
  | register {i is rs ss} : Picks is rs ss → Picks (i::is) (i::rs) ss
  | stack {i is rs ss} : Picks is rs ss → Picks (i::is) rs (i::ss)

variable {rs ss rtg stg : List VReg}

theorem Picks.lists (part : Picks is rs ss) : rs.Sublist is ∧ ss.Sublist is := by
  induction part with
  | nil => exact ⟨.slnil,.slnil⟩
  | register _ ih => exact ⟨.cons_cons _ ih.1,.cons _ ih.2⟩
  | stack _ ih => exact ⟨.cons _ ih.1,.cons_cons _ ih.2⟩

theorem Picks.separate (part : Picks is rs ss) (nd : is.Nodup) :
    ∀ i ∈ rs, i ∉ ss := by
  induction part with
  | nil => intro _ e; cases e
  | register tail ih =>
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    intro i e
    rcases List.mem_cons.mp e with rfl|e
    · exact fun m => miss (tail.lists.2.subset m)
    · exact ih uniq i e
  | stack tail ih =>
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    intro i e m
    rcases List.mem_cons.mp m with rfl|m
    · exact miss (tail.lists.1.subset e)
    · exact ih uniq i e m

theorem flatDistinct (ok : RepsOk cur) (sep : Separate cur)
    (dense : ∀ i ∈ is, i < cur.reps.size) (nd : is.Nodup) :
    (is.flatMap cur.words).Nodup := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨lt,low⟩ := List.forall_mem_cons.mp dense
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    exact Edge.appendDistinct (ok.distinct lt) (ih low uniq) (apart sep lt low miss)

theorem reverseDistinct (nd : is.Nodup) : is.reverse.Nodup := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons]
    refine Edge.appendDistinct (ih uniq) (List.nodup_cons.mpr ⟨List.not_mem_nil,.nil⟩) ?_
    intro x hit mem
    have e := List.mem_singleton.mp mem
    exact miss (e ▸ List.mem_reverse.mp hit)

theorem install {regVals} (part : Picks is rs ss)
    (ok : RepsOk cur) (sep : Separate cur) (dense : ∀ i ∈ is, i < cur.reps.size)
    (nd : is.Nodup) (bound : Bindings h m cur rs regVals)
    (len : (ss.flatMap cur.words).length = ws.length) :
    let m' := putWords m (ss.flatMap cur.words).reverse ws.reverse
    Bindings h m' cur rs regVals ∧ Holds m' (ss.flatMap cur.words) ws := by
  intro m'
  have low := fun i hit => dense i (part.lists.2.subset hit)
  have uniq := flatDistinct ok sep low (part.lists.2.nodup nd)
  have rd := flip (putWords_holds m (reverseDistinct uniq)
    (by rw [List.length_reverse,List.length_reverse]; exact len :
      (ss.flatMap cur.words).reverse.length = ws.reverse.length))
  rw [List.reverse_reverse,List.reverse_reverse] at rd
  refine ⟨?_,rd⟩
  have save (j) (mem : j ∈ rs) (i) (hit : i ∈ cur.words j) :
      m'.readPrivateSpill i = m.readPrivateSpill i :=
    putWords_other (fun miss => apart sep (dense j (part.lists.1.subset mem)) low
      (part.separate nd j mem) i hit (List.mem_reverse.mp miss)) _ _
  clear part
  induction bound with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (retain head (save _ (.head _)))
      (ih (fun _ m => save _ (.tail _ m)))

inductive Routing : List VReg → List VReg → List VReg → List VReg → List VReg → List VReg → Prop where
  | nil : Routing [] [] [] [] [] []
  | register {i j is ds rs ss rtg stg} : Routing is ds rs ss rtg stg →
      Routing (i::is) (j::ds) (i::rs) ss (j::rtg) stg
  | stack {i j is ds rs ss rtg stg} : Routing is ds rs ss rtg stg →
      Routing (i::is) (j::ds) rs (i::ss) rtg (j::stg)

theorem Routing.picks (route : Routing is ds rs ss rtg stg) : Picks is rs ss ∧ Picks ds rtg stg := by
  induction route with
  | nil => exact ⟨.nil,.nil⟩
  | register _ ih => exact ⟨.register ih.1,.register ih.2⟩
  | stack _ ih => exact ⟨.stack ih.1,.stack ih.2⟩

theorem Routing.values (route : Routing is ds rs ss rtg stg)
    (regs : SeedRegs r.heap r.regs m cur) (read : RawMachine.values r is = some vs)
    (same : kinds cur is = kinds dst ds) (ok : RepsOk dst)
    (dense : ∀ i ∈ ds, i < dst.reps.size) :
    kinds cur rs = kinds dst rtg ∧
    ∃ regVals ws, RawMachine.values r rs = some regVals ∧ Holds m (ss.flatMap cur.words) ws ∧
      (stg.flatMap dst.words).length = ws.length ∧
      ∀ m', Bindings r.heap m' dst rtg regVals → Holds m' (stg.flatMap dst.words) ws →
        Bindings r.heap m' dst ds vs := by
  unfold RawMachine.values at *
  induction route generalizing vs with
  | nil =>
    cases read
    exact ⟨rfl,[],[],rfl,.nil,rfl,fun _ _ _ => .nil⟩
  | @register i j is ds rs ss rtg stg route ih =>
    rw [Verify.mapM_cons] at read
    obtain ⟨v,get,read⟩ := option_bind_some read
    obtain ⟨vals,tail,read⟩ := option_bind_some read
    cases read
    obtain ⟨one,rest⟩ := List.cons.inj same
    obtain ⟨shape,regVals,ws,reg,slots,len,merged⟩ := ih tail rest (fun _ m => dense _ (.tail _ m))
    refine ⟨?_,v::regVals,ws,?_,slots,len,?_⟩
    · change kind (cur.rep i) :: kinds cur rs = kind (dst.rep j) :: kinds dst rtg
      exact congr (congrArg List.cons one) shape
    · rw [Verify.mapM_cons,get,Option.bind_eq_bind,Option.bind_some,reg]; rfl
    · intro m' bound rd
      cases bound with
      | cons hd tl => exact .cons hd (merged m' tl rd)
  | @stack i j is ds rs ss rtg stg route ih =>
    rw [Verify.mapM_cons] at read
    obtain ⟨v,get,read⟩ := option_bind_some read
    obtain ⟨vals,tail,read⟩ := option_bind_some read
    cases read
    obtain ⟨one,rest⟩ := List.cons.inj same
    obtain ⟨shape,regVals,ws,reg,slots,len,merged⟩ := ih tail rest (fun _ m => dense _ (.tail _ m))
    have sz := (slotCount (cur := cur) (dst := dst) (i := i) (j := j) one).symm
    obtain ⟨first,held,res⟩ := spill (cur := cur) (dst := dst) (i := i) (j := j) (v := v)
      (regs _ _ get) sz (ok.bound (dense _ (.head _)))
    have hd := sz.trans (holdsSize held)
    rw [List.flatMap_cons,List.flatMap_cons]
    refine ⟨shape,regVals,first ++ ws,reg,holdsAppend held slots,?_,?_⟩
    · rw [List.length_append,List.length_append,len,hd]
    · intro m' bound rd
      obtain ⟨a,b⟩ := split rd hd
      exact .cons (res _ a) (merged _ bound b)

def reset (b : Moves) : Moves := {out := b.out, gp := b.gp, vec := b.vec}

inductive Route where
  | reg (gp : List X86Reg) (vec : List X86Xmm)
  | stack (align : Nat)

def choose (gp : List X86Reg) (vec : List X86Xmm) : Kind → Route
  | .none => .reg gp vec
  | .word => match gp with
    | [] => .stack 8
    | _::regs => .reg regs vec
  | .scalar _ => match vec with
    | [] => .stack 8
    | _::xs => .reg gp xs
  | .vector w => match vec with
    | [] => .stack w.align
    | _::xs => .reg gp xs

def Choice (dir : Direction) (b : Moves) (i : VReg) : Route → Prop
  | .reg gp vec =>
    let next := moveOne dir b i
    next.gp = gp ∧ next.vec = vec ∧ next.stack = b.stack ∧ next.bytes = b.bytes ∧
      moveOne dir (reset b) i = reset next ∧ portCode dir (reset b) i = portCode dir b i
  | .stack a =>
    0 < a ∧ moveOne dir b i = stacked b i a ∧ portCode dir b i = []

theorem routeOne (dir : Direction) (b : Moves) (i : VReg) :
    Choice dir b i (choose b.gp b.vec (kind (b.out.rep i))) := by
  unfold Choice moveOne portCode reset
  dsimp only
  cases b.out.rep i with
  | erased => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | sse =>
    cases b.vec
    · exact ⟨by decide,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | vec w n =>
    cases b.vec
    · exact ⟨by cases w <;> decide,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ =>
    cases b.gp
    · exact ⟨by decide,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev Items := List (Nat × Nat)

structure Ordered (es : Items) (n : Nat) : Prop where
  bound : ∀ e ∈ es, e.2 + 8 ≤ n
  apart : es.Pairwise fun i j => j.2 + 8 ≤ i.2

theorem Ordered.grow {es a b} (before : Ordered es a) (le : a ≤ b) : Ordered es b :=
  ⟨fun _ e => Nat.le_trans (before.bound _ e) le,before.apart⟩

theorem Ordered.push {es a i} (before : Ordered es a) : Ordered ((i,a)::es) (a+8) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨before.bound,before.apart⟩⟩
  rw [List.forall_mem_cons]
  exact ⟨Nat.le_refl _,(before.grow (Nat.le_add_right _ _)).bound⟩

def pile (es : Items) (off idx : Nat) (xs : List Nat) :=
  (xs.zipIdx idx).foldl (fun acc e => (e.1,off+8*e.2)::acc) es

theorem pile_info {es : Items} {off idx : Nat} (xs : List Nat)
    (ord : Ordered es (off+8*idx)) :
    Ordered (pile es off idx xs) (off+8*idx+xs.length*8) ∧
    (pile es off idx xs).map Prod.fst = xs.reverse ++ es.map Prod.fst := by
  induction xs generalizing es idx with
  | nil => exact ⟨ord,rfl⟩
  | cons i xs ih =>
    have step : off+8*(idx+1) = off+8*idx+8 := by rw [Nat.mul_succ,Nat.add_assoc]
    obtain ⟨ordered,slots⟩ := ih (es := (i,off+8*idx)::es) (idx := idx+1)
      (by rw [step]; exact ord.push)
    rw [step] at ordered
    rw [List.length_cons,Nat.succ_mul xs.length 8,← Nat.add_assoc (off+8*idx) _ 8,
      Nat.add_right_comm (off+8*idx) _ 8,List.reverse_cons,
      List.append_assoc]
    exact ⟨ordered,slots⟩

theorem pile_offsets {as bs : List Nat} {es fs : Items} (off idx)
    (len : as.length = bs.length) (same : es.map Prod.snd = fs.map Prod.snd) :
    (pile es off idx as).map Prod.snd = (pile fs off idx bs).map Prod.snd := by
  induction as generalizing bs es fs idx with
  | nil => cases bs <;> cases len; exact same
  | cons x xs ih =>
    cases bs with
    | nil => cases len
    | cons y ys =>
      exact ih (es := (x,off+8*idx)::es) (fs := (y,off+8*idx)::fs) (idx+1)
        (Nat.succ.inj len) (congrArg (List.cons _) same)

theorem stackInfo {a i} (pos : 0 < a) (ord : Ordered b.stack b.bytes) :
    Ordered (stacked b i a).stack (stacked b i a).bytes ∧
    (stacked b i a).stack.map Prod.fst = (b.out.words i).reverse ++ b.stack.map Prod.fst :=
  pile_info (off := alignUp b.bytes a) (idx := 0) _ (ord.grow (rounded _ pos))

structure Selection (dir : Direction) (b : Moves) (is rs ss : List VReg) : Prop where
  code : portsCode dir b is = portsCode dir (reset b) rs
  empty : (rs.foldl (moveOne dir) (reset b)).stack = []
  work : (rs.foldl (moveOne dir) (reset b)).out.work = (is.foldl (moveOne dir) b).out.work
  slots : (is.foldl (moveOne dir) b).stack.map Prod.fst =
    (ss.flatMap b.out.words).reverse ++ b.stack.map Prod.fst

theorem Selection.reg {i gp vec}
    (one : Choice dir b i (.reg gp vec)) (rest : Selection dir (moveOne dir b i) is rs ss) :
    Selection dir b (i::is) (i::rs) ss := by
  obtain ⟨_,_,stack,_,next,code⟩ := one
  have words {xs : List VReg} : xs.flatMap (moveOne dir b i).out.words = xs.flatMap b.out.words := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,ih,(SameSlots.move b dir i).words]
  constructor
  · rw [portsCode,portsCode,code,next,rest.code]
  · rw [List.foldl_cons,next,rest.empty]
  · rw [List.foldl_cons,List.foldl_cons,next,rest.work]
  · rw [List.foldl_cons,rest.slots,words,stack]

theorem Selection.spill {i a} (one : Choice dir b i (.stack a))
    (ord : Ordered b.stack b.bytes) (rest : Selection dir (moveOne dir b i) is rs ss) :
    Selection dir b (i::is) rs (i::ss) := by
  obtain ⟨pos,eq,code⟩ := one
  rw [eq] at rest
  constructor
  · rw [portsCode,code,List.nil_append,eq]; exact rest.code
  · exact rest.empty
  · rw [List.foldl_cons,eq]; exact rest.work
  · rw [List.foldl_cons,eq,rest.slots,(stackInfo pos ord).2,List.flatMap_cons,List.reverse_append,
      List.append_assoc]
    rfl

structure Matched (b d : Moves) : Prop where
  gp : b.gp = d.gp
  xmm : b.vec = d.vec
  size : b.bytes = d.bytes
  positions : b.stack.map Prod.snd = d.stack.map Prod.snd
  ord : Ordered b.stack b.bytes
  other : Ordered d.stack d.bytes

theorem Matched.step {i j dir' route}
    (same : Matched b d) (width : (b.out.words i).length = (d.out.words j).length)
    (send : Choice dir b i route) (recv : Choice dir' d j route) :
    Matched (moveOne dir b i) (moveOne dir' d j) := by
  cases route with
  | reg =>
    obtain ⟨gp,vec,st,sz,_⟩ := send
    obtain ⟨gp',vec',st',sz',_⟩ := recv
    refine ⟨gp.trans gp'.symm,vec.trans vec'.symm,sz.trans (same.size.trans sz'.symm),
      by rw [st,st',same.positions],by rw [st,sz]; exact same.ord,
      by rw [st',sz']; exact same.other⟩
  | stack a =>
    obtain ⟨pos,eq,_⟩ := send
    rw [eq,recv.2.1]
    refine ⟨same.gp,same.xmm,?_,?_,(stackInfo pos same.ord).1,(stackInfo pos same.other).1⟩
    · change alignUp b.bytes a + (b.out.words i).length * 8 =
        alignUp d.bytes a + (d.out.words j).length * 8
      rw [same.size,width]
    · change (pile b.stack (alignUp b.bytes a) 0 (b.out.words i)).map Prod.snd =
        (pile d.stack (alignUp d.bytes a) 0 (d.out.words j)).map Prod.snd
      rw [same.size]; exact pile_offsets _ _ width same.positions

theorem route {dir'} (same : Matched b d) (shape : kinds b.out is = kinds d.out ds) :
    Matched (is.foldl (moveOne dir) b) (ds.foldl (moveOne dir') d) ∧
    ∃ rs ss rtg stg, Routing is ds rs ss rtg stg ∧ Selection dir b is rs ss ∧
      Selection dir' d ds rtg stg := by
  induction is generalizing b d ds with
  | nil =>
    cases ds with
    | nil => exact ⟨same,[],[],[],[],.nil,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
    | cons => cases shape
  | cons i is ih =>
    cases ds with
    | nil => cases shape
    | cons j ds =>
      change kind (b.out.rep i) :: kinds b.out is = kind (d.out.rep j) :: kinds d.out ds at shape
      obtain ⟨k,ks⟩ := List.cons.inj shape
      have head := routeOne dir b i
      rw [same.gp,same.xmm,k] at head
      have hd := routeOne dir' d j
      obtain ⟨new,rs,ss,rtg,stg,split,send,recv⟩ := ih (ds := ds)
        (same.step (slotCount k) head hd)
        (by rw [kinds.same (SameSlots.move b dir i),kinds.same (SameSlots.move d dir' j),ks])
      generalize choose d.gp d.vec (kind (d.out.rep j)) = how at head hd
      cases how with
      | reg => exact ⟨new,_,_,_,_,.register split,Selection.reg head send,Selection.reg hd recv⟩
      | stack => exact ⟨new,_,_,_,_,.stack split,Selection.spill head same.ord send,
          Selection.spill hd same.other recv⟩

end ABI.Arguments
end StackArguments
section TransferArguments
namespace ABI.Arguments
open Ports SavedWordsSafe
variable {cur dst : Out} {b d : Moves} {is ds : List VReg} {h : RawHeap}
  {dir : Direction} {vs : List RawVal} {ws : List UInt64} {t : PhysState}
  {es : Items} {base n : Nat} {m' : PhysMem}

theorem fromRead {v} (rd : m.read base .u64 = some v) : BytesAt m base (encodeLE .u64 v) := by
  obtain ⟨bs,read,decode⟩ := option_bind_some rd
  rw [encodeLE_decodeLE decode]
  have aux {a size xs} (r : PhysMem.readBytes m.sharedBytes a size = some xs) :
      BytesAt m a xs := by
    induction size generalizing a xs with
    | zero => cases r; intro i _ e; cases i <;> cases e
    | succ k ih =>
      rw [PhysMem.readBytes] at r
      obtain ⟨v,head,r⟩ := option_bind_some r
      obtain ⟨vs,rest,r⟩ := option_bind_some r
      cases r
      intro i w get
      cases i with
      | zero => cases get; exact head
      | succ i =>
        rw [Nat.succ_eq_add_one,← Nat.add_assoc,Nat.add_right_comm]
        exact ih rest _ _ get
  exact aux read

theorem asRead {v} (bytes : BytesAt m base (encodeLE .u64 v)) :
    m.read base .u64 = some v := by
  have rd := bytes.read
  rw [encodeLE_length] at rd
  unfold PhysMem.read
  rw [rd,Option.bind_eq_bind,Option.bind_some,decodeLE_encodeLE,IntWidth.trunc64_u64]

theorem keepWords (img : StackWords m base es ws)
    (keep : ∀ a, base ≤ a → m'.read a .u64 = m.read a .u64) :
    StackWords m' base es ws := by
  induction img with
  | nil => exact .nil
  | cons bytes len _ ih =>
    exact .cons (fromRead ((keep _ (Nat.le_add_right _ _)).trans (asRead bytes))) len ih

def Area (h : RawHeap) (s : PhysState) (a size : Nat) :=
  s.mem.writable a size = true ∧ Vacant h a size ∧ ClearOf s.callers a size

theorem Area.word {i} (space : Area h s base n) (le : i+8 ≤ n) : Area h s (base+i) 8 := by
  have hi : base+i+8 ≤ base+n := by rw [Nat.add_assoc]; exact Nat.add_le_add_left le _
  refine ⟨PhysMem.subrange space.1 le,?_,?_⟩
  · intro l b get live
    exact (space.2.1 l b get live).imp (fun lo => Nat.le_trans lo (Nat.le_add_right _ _))
      (Nat.le_trans hi)
  · intro c get
    exact (space.2.2 c get).imp (fun lo => Nat.le_trans lo (Nat.le_add_right _ _))
      (Nat.le_trans hi)

theorem outgoing {tail : Bool} (room : 0 < n → Area h s base n) (ord : Ordered es n)
    (addr : stackArea s cur tail = base) (rd : Holds s.mem (es.map Prod.fst) ws) :
    ∃ t, Transfer h s (stackArgs cur (stackDir tail) es) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧ StackWords t.mem base es ws ∧
      (∀ r, r ≠ .rax → t.gprs.get r = s.gprs.get r) ∧ t.xmms = s.xmms ∧
      ∀ a, (∀ e ∈ es, Apart (base+e.2) 8 a) → t.mem.read a .u64 = s.mem.read a .u64 := by
  induction es generalizing s ws with
  | nil =>
    cases rd
    exact ⟨s,.nil,rfl,.nil,fun _ _ => rfl,rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨x,delta⟩ := e
    cases rd with
    | @cons _ _ v ws rx rest =>
      let t := stackedState s (base+delta) v
      obtain ⟨space,vac,clear⟩ := (room (Nat.lt_of_lt_of_le
        (Nat.add_pos_right (a := delta) (by decide : 0 < 8)) (ord.bound _ (.head _)))).word (i := delta) (ord.bound _ (.head _))
      have hd : Transfer h s (stackCode (stackDir tail) cur.frame cur.align x delta) t := by
        unfold t
        rw [← addr] at space vac clear ⊢
        cases tail with
        | false => exact stackWord (b := .rsp) (off := delta) rx (spWord s) (by decide) space vac clear
        | true => exact tailWord (off := delta) rx space vac clear
      obtain ⟨sep,pairs⟩ := List.pairwise_cons.mp ord.apart
      have more : Ordered es n := ⟨fun _ e => ord.bound _ (.tail _ e),pairs⟩
      obtain ⟨u,tr,spills,img,gp,xmm,keep⟩ := ih (s := t) room more addr (holdsSpills rest rfl)
      refine ⟨u,hd.append tr,spills,.cons (fromRead ?_)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp space).1) img,?_,xmm,?_⟩
      · rw [keep _ (by intro j e; right; rw [Nat.add_assoc]; exact Nat.add_le_add_left (sep j e) _)]
        exact asRead (BytesAt.written _ _ _)
      · intro r ne
        exact (gp r ne).trans (GprFile.get_set_ne _ _ _ _ ne)
      · intro a away
        rw [keep a (fun _ e => away _ (.tail _ e))]
        exact write _ _ a (by rw [encodeLE_length]; exact away _ (.head _))

variable {cc : CallConv} {tail : Bool} {rs ss : List VReg}

def startBank (o : Out) (cc : CallConv) : Moves := {out := o, gp := x86ArgGprs cc, vec := x86ArgXmms cc}

def sent (o : Out) (cc : CallConv) (is : List VReg) :=
  is.foldl (moveOne .send) (startBank o cc)

def received (o : Out) (cc : CallConv) (ds : List VReg) :=
  ds.foldl (moveOne .receive) (startBank o cc)

theorem initialMatch (o dst : Out) (cc : CallConv) :
    Matched (startBank o cc) (startBank dst cc) :=
  ⟨rfl,rfl,rfl,rfl,⟨(fun _ h => nomatch h),.nil⟩,⟨(fun _ h => nomatch h),.nil⟩⟩

theorem usable (cc : CallConv) (o : Out) :
    BankOK (startBank o cc) ∧ ∀ r ∈ x86ArgGprs cc, r ≠ .rax := by
  refine ⟨⟨(GeneralArgs.bank _).1,?_,?_⟩,?_⟩
  · change (x86ArgXmms cc).Nodup
    cases cc <;> dsimp only [x86ArgXmms]
    all_goals first
      | exact .nil
      | iterate 8 rw [List.nodup_cons]
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,.nil⟩
        all_goals intro e
        all_goals repeat cases e <;> rename_i e
  · change ∀ r ∈ x86ArgGprs cc, _
    intro r hit
    obtain ⟨rsp,bp⟩ := (GeneralArgs.bank _).2 r hit
    refine ⟨rsp,bp,?_⟩
    intro e
    subst r
    cases cc <;> dsimp only [x86ArgGprs] at hit
    all_goals repeat cases hit <;> rename_i hit
  · intro r hit e
    subst r
    cases cc <;> dsimp only [x86ArgGprs] at hit
    all_goals repeat cases hit <;> rename_i hit

theorem transferFacts {xs} (tr : Transfer h s xs t) :
    t.sp = s.sp ∧ t.gprs.get .rbp = s.gprs.get .rbp ∧ t.callers = s.callers := by
  induction tr with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons hd _ ih =>
    obtain ⟨frame,sp,bp,_⟩ := hd.frame
    exact ⟨ih.1.trans sp,ih.2.1.trans bp,ih.2.2.trans frame.callers⟩

theorem movesEq (d e : Direction) (eq : d.reading = e.reading) (is : List VReg) (b : Moves) :
    is.foldl (moveOne d) b = is.foldl (moveOne e) b := by
  induction is generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have step : moveOne d b x = moveOne e b x := by unfold moveOne; rw [eq]
    rw [List.foldl_cons,List.foldl_cons,step,ih]

theorem sendCode (final cur : Out) (cc : CallConv) (tail : Bool) (is) :
    marshalCode final cur (stackDir tail) cc is =
      portsCode .send (startBank cur cc) is ++ stackArgs final (stackDir tail) (sent cur cc is).stack := by
  unfold marshalCode
  dsimp only
  have eq : (stackDir tail).reading = Direction.send.reading := by cases tail <;> rfl
  rw [GeneralArgs.portsEq _ _ eq,movesEq _ _ eq]
  cases tail <;> rfl

theorem recvCode (final dst : Out) (cc : CallConv) (ds) :
    marshalCode final dst .entry cc ds =
      portsCode .receive (startBank dst cc) ds ++ stackArgs final .entry (received dst cc ds).stack := by
  unfold marshalCode
  dsimp only
  rw [GeneralArgs.portsEq .entry .receive rfl,movesEq .entry .receive rfl]
  rfl

def Packet (h : RawHeap) (s : PhysState) (base : Nat) (cc : CallConv) (dst : Out)
    (ds : List VReg) (vs : List RawVal) :=
  ∃ regs spilled regVals ws,
    Picks ds regs spilled ∧ Selection .receive (startBank dst cc) ds regs spilled ∧
    Image h s (x86ArgGprs cc) (x86ArgXmms cc) (kinds dst regs) regVals ∧
    StackWords s.mem base (received dst cc ds).stack ws.reverse ∧
    (spilled.flatMap dst.words).length = ws.length ∧
    ∀ m', Bindings h m' dst regs regVals → Holds m' (spilled.flatMap dst.words) ws →
      Bindings h m' dst ds vs

theorem Packet.move (pkt : Packet h s base cc dst ds vs)
    (gp : ∀ i ∈ x86ArgGprs cc, t.gprs.get i = s.gprs.get i)
    (xmm : t.xmms = s.xmms) (above : SimdStep.Above s.mem t.mem base) :
    Packet h t base cc dst ds vs := by
  obtain ⟨_,_,_,_,pick,plan,img,slots,size,merge⟩ := pkt
  exact ⟨_,_,_,_,pick,plan,img.move gp xmm,keepWords slots above,size,merge⟩

theorem offer {final} (regs : SeedRegs r.heap r.regs s.mem cur) (read : RawMachine.values r is = some vs)
    (input : ∀ i ∈ is, Input r.regs i (kind (cur.rep i)))
    (shape : kinds cur is = kinds dst ds) (ok : RepsOk dst)
    (dense : ∀ i ∈ ds, i < dst.reps.size)
    (room : Scratch r.heap s n) (fit : (sent cur cc is).out.work ≤ n)
    (addr : stackArea s final tail = base)
    (space : 0 < (received dst cc ds).bytes → Area r.heap s base (received dst cc ds).bytes) :
    ∃ t, Transfer r.heap s (marshalCode final cur (stackDir tail) cc is) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧ Packet r.heap t base cc dst ds vs ∧
      ∀ a, s.sp+n ≤ a → Apart base (received dst cc ds).bytes a →
        t.mem.read a .u64 = s.mem.read a .u64 := by
  let src := startBank cur cc
  let target := startBank dst cc
  obtain ⟨matched,rs,ss,rtg,stg,layout,outPlan,inPlan⟩ :=
    route (dir := .send) (dir' := .receive) (b := src) (d := target) (is := is) (ds := ds)
      (initialMatch cur dst cc) shape
  obtain ⟨ks,regVals,ws,regRead,held,len,merge⟩ := layout.values regs read shape ok dense
  have work : (rs.foldl (moveOne .send) (reset src)).out.work ≤ n := by
    rw [outPlan.work]; exact fit
  obtain ⟨u,tr,keep,img⟩ := Ports.send (b := reset src) regs regRead
    (fun i hit => input i (layout.picks.1.lists.1.subset hit))
    (usable cc cur).1 room outPlan.empty work
  have key : kinds (reset src).out rs = kinds dst rtg := ks
  rw [key] at img
  obtain ⟨sp,bp,stack⟩ := transferFacts tr
  have dest : stackArea u final tail = base := by
    unfold stackArea stackBase at addr ⊢
    rw [sp,bp]; exact addr
  have size : (sent cur cc is).bytes = (received dst cc ds).bytes := matched.size
  have area : 0 < (sent cur cc is).bytes → Area r.heap u base (sent cur cc is).bytes := by
    unfold Area PhysMem.writable at space ⊢
    rw [size,tr.ranges,stack]; exact space
  have slots : Holds u.mem ((sent cur cc is).stack.map Prod.fst) ws.reverse := by
    have slots := outPlan.slots
    rw [show (startBank cur cc).stack = [] from rfl,List.map_nil,List.append_nil] at slots
    rw [show (sent cur cc is).stack.map Prod.fst = _ from slots]
    exact holdsSpills (flip held) keep.mem
  obtain ⟨t,run,spills,bytes,gp,xmm,stable⟩ := outgoing area matched.ord dest slots
  rw [sendCode,outPlan.code]
  have entry := bytes.relabel matched.positions
  refine ⟨t,tr.append run,spills.trans keep.mem,⟨rtg,stg,regVals,ws,layout.picks.2,inPlan,
    img.move (fun i hit => gp _ ((usable cc cur).2 i hit)) xmm,entry,len,merge⟩,?_⟩
  intro a le apart
  refine (stable a ?_).trans (keep.high a le)
  intro e hit
  apply apart.imp
  · intro l; exact Nat.le_trans l (Nat.le_add_right _ _)
  · intro l
    rw [← size] at l
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (matched.ord.bound e hit) _) l

theorem bindingsSame {dst'} (same : SameSlots dst dst') (slots : Bindings h m dst ds vs) :
    Bindings h m dst' ds vs := by
  induction slots with
  | nil => exact .nil
  | cons head _ ih =>
    refine .cons ?_ ih
    unfold Resident
    rw [same.words,same.next]
    exact head

theorem accept {final}
    (pkt : Packet h s base cc dst ds vs) (ok : RepsOk dst) (sep : Separate dst)
    (dense : ∀ i ∈ ds, i < dst.reps.size) (nd : ds.Nodup)
    (room : Scratch h s n) (fit : (received dst cc ds).out.work ≤ n)
    (addr : stackBase s final.frame final.align = base) (le : s.sp+n ≤ base) :
    ∃ t, Transfer h s (marshalCode final dst .entry cc ds) t ∧ Bindings h t.mem dst ds vs ∧
      SimdStep.Above s.mem t.mem (s.sp+n) := by
  obtain ⟨regs,ss,regVals,ws,part,plan,img,bytes,size,merge⟩ := pkt
  let src := startBank dst cc
  have work : (regs.foldl (moveOne .receive) (reset src)).out.work ≤ n :=
    Nat.le_trans (Nat.le_of_eq plan.work) fit
  obtain ⟨u,tr,above,_,slots⟩ := Ports.receive (b := reset src) (usable cc dst).1 room
    plan.empty work ⟨rfl,rfl⟩ ok sep
    (fun i hit => dense i (part.lists.1.subset hit)) (part.lists.1.nodup nd) img
  obtain ⟨sp,bp,_⟩ := transferFacts tr
  have dest : stackBase u final.frame final.align = base := by
    unfold stackBase at addr ⊢
    rw [sp,bp]; exact addr
  obtain ⟨t,run,mem⟩ := incomingWords (h := h)
    (keepWords (m' := u.mem) bytes (fun _ l => above _ (Nat.le_trans le l))) dest
  have names : (received dst cc ds).stack.map Prod.fst = (ss.flatMap dst.words).reverse := by
    have read := plan.slots
    rw [show (startBank dst cc).stack = [] from rfl,List.map_nil,List.append_nil] at read
    exact read
  rw [recvCode,plan.code]
  refine ⟨t,tr.append run,?_,?_⟩
  · rw [mem,names]
    exact (install part ok sep dense nd slots size).elim (merge _)
  · intro j high
    rw [mem,putWords_spills]
    exact above j high

theorem enterFacts {al} (enter : s.advance.enterFrame n al = some t) :
    t.xmms = s.xmms ∧ SimdStep.Above s.mem t.mem (s.sp+8) ∧
    stackBase t n al = s.sp+8 ∧ t.sp + n ≤ s.sp := by
  rw [PhysState.enterFrame] at enter
  have sm : s.sp < UInt64.size := (s.gprs.get .rsp).toBitVec.isLt
  split at enter
  · rename_i high
    obtain ⟨_,_,enter⟩ := option_bind_some enter
    obtain ⟨_,push,enter⟩ := option_bind_some enter
    obtain ⟨_,valid,enter⟩ := option_bind_some enter
    obtain ⟨_,guarded,push⟩ := option_bind_some push
    obtain ⟨_,store,push⟩ := option_bind_some push
    have low : 8 ≤ s.sp := passedGuard guarded
    cases push; cases enter
    have le : n ≤ s.sp-8 := by
      have g : n ≤ (pushed s (s.gprs.get .rbp)).sp := passedGuard valid
      rw [pushed_sp] at g; exact g
    refine ⟨rfl,?_,?_,?_⟩
    · unfold PhysMem.store PhysMem.storeBytes at store
      split at store
      · cases store
        intro a bound
        exact write (s.sp-8) (encodeLE .u64 (s.gprs.get .rbp)) a
          (.inr (by
            rw [encodeLE_length]
            exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel low))
              (Nat.le_trans (Nat.le_add_right _ _) bound)))
      · cases store
    · rw [stackBase,ite_eq_left high]
      change (pushed s (s.gprs.get .rbp)).sp + 16 = _
      rw [pushed_sp,show 16 = 8+8 from rfl,← Nat.add_assoc,Nat.sub_add_cancel low]
    · change (UInt64.ofNat (PhysState.frameSP (pushed s (s.gprs.get .rbp)).sp n al)).toNat + n ≤ _
      have bound := PhysState.frameSP_le (s.sp-8) n al
      have limit := Nat.le_trans bound (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      rw [pushed_sp,uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt limit sm)]
      exact Nat.le_trans (Nat.add_le_add_right bound _)
        (Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel le)) (Nat.sub_le _ _))
  · rename_i low
    obtain ⟨_,guarded,enter⟩ := option_bind_some enter
    have le : n ≤ s.sp := passedGuard guarded
    cases enter
    refine ⟨rfl,fun _ _ => rfl,?_⟩
    rw [stackBase,ite_eq_right low]
    have height : (reserve s.advance n al).sp + n = s.sp := by
      change (UInt64.ofNat (PhysState.frameSP s.sp n al)).toNat + n = _
      rw [PhysState.frameSP,ite_eq_right low,
        uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) sm),Nat.sub_add_cancel le]
    exact ⟨congrArg (· + 8) height,Nat.le_of_eq height⟩

def parameters (f : Func) := f.paramVals.map Prod.fst
def destination (f : Func) := ((initial f).patch .enter).ports f.paramVals

theorem incoming (f : Func) :
    (received (destination f) f.cc (parameters f)).bytes = incomingSize f := by
  unfold incomingSize
  dsimp only
  rw [movesEq .entry .receive rfl]; rfl

theorem layout {f : Func} {idx}
    (built : RawFuncTypes.build idx f = some ft)
    (typed : ∀ p ∈ f.paramVals, ft.valTy p.1 = some p.2) :
    kinds (destination f) (parameters f) = ((f.paramVals.map Prod.snd).map valRep).map kind ∧
    RepsOk (destination f) ∧ Separate (destination f) ∧
    (∀ i ∈ parameters f, i < (destination f).reps.size) := by
  have patch : SameSlots (initial f) ((initial f).patch .enter) := ⟨rfl,rfl⟩
  have init := (SSA.init built).same patch
  have inv := init.ports typed
  have zip (ps : ValPorts) : (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]
  obtain ⟨shape,dense⟩ := Ports.received (is := parameters f) (ts := f.paramVals.map Prod.snd) inv
    (fun _ m => List.mem_append.mpr (.inl (List.mem_reverse.mpr m)))
    (by unfold parameters; rw [List.length_map,List.length_map])
    (by unfold parameters; rw [zip]; exact fun p m => ⟨_,typed p m,rfl⟩)
  exact ⟨shape,inv.ok,((Separate.init _).same patch).ports init.ok _,dense⟩

end ABI.Arguments
end TransferArguments
section InvokeArguments
namespace ABI.Arguments
open Ports
variable {cur dst : Out} {b d : Moves} {is ds : List VReg} {h : RawHeap}
  {dir : Direction} {vs argv : List RawVal} {ws : List UInt64} {t : PhysState}
  {es : Items} {base n : Nat} {m' : PhysMem} {cc : CallConv} {f : Func}

structure Params (f : Func) (argv : List RawVal) (ds : List VReg) (vs : List RawVal) : Prop where
  subset : ds.Sublist (parameters f)
  moves : received (destination f) f.cc ds = received (destination f) f.cc (parameters f)
  code : portsCode .receive (startBank (destination f) f.cc) ds =
    portsCode .receive (startBank (destination f) f.cc) (parameters f)
  expand : ∀ h m, Bindings h m (destination f) ds vs →
    Bindings h m (destination f) (parameters f) argv

theorem Params.all (f : Func) (vs : List RawVal) : Params f vs (parameters f) vs :=
  ⟨List.Sublist.refl _,rfl,rfl,fun _ _ => id⟩

theorem Params.closure {i j val}
    (names : parameters f = i :: j :: ds)
    (erased : (destination f).rep j = .erased)
    (ok : RepsOk (destination f)) (lt : j < (destination f).reps.size) :
    Params f (val :: .zeroSlot :: vs) (i::ds) (val::vs) := by
  let next := moveOne .receive (startBank (destination f) f.cc) i
  have rep : next.out.rep j = .erased := by
    unfold Out.rep next
    rw [(SameSlots.move _ _ _).reps]; exact erased
  have skip : moveOne .receive next j = next := by unfold moveOne; dsimp only; rw [rep]
  have code : portCode .receive next j = [] := by rw [portCode,rep]
  constructor
  · rw [names]; exact .cons_cons _ (.cons _ (.refl _))
  · rw [names,received,received,List.foldl_cons,List.foldl_cons,List.foldl_cons,skip]
  · rw [names,portsCode,portsCode,portsCode,skip,code,List.nil_append]
  · intro h m slots
    rw [names]
    cases slots with
    | cons hd tl => exact .cons hd (.cons ⟨ok.bound lt,by rw [Out.words,erased]⟩ tl)

theorem Params.size (params : Params f argv ds vs) :
    (received (destination f) f.cc ds).bytes = incomingSize f := by
  rw [params.moves,incoming]

theorem Packet.enter {fid}
    (params : Params f argv ds vs)
    (pkt : Packet r.heap s (s.sp+8) f.cc (destination f) ds vs)
    (program : SeedProgram prog q) (collect : collectProgTypes prog = some ct)
    (built : RawProgTypes.build prog = some types) (lookup : prog.lookupFunc? fid = some f) :
    Invocation.Arguments prog q types zone f argv r s saved := by
  obtain ⟨_,_,_,found,typed⟩ := VerifiedSite.rawLookup built lookup
  have idEq : f.id = fid := Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == fid) lookup)
  rw [← idEq] at found
  obtain ⟨_,_,_,_,_,nd,typedParams⟩ := CheckedAt.ofFunc program.verified collect built
    (List.mem_of_find?_eq_some lookup) found
  obtain ⟨_,ok,sep,dense⟩ := layout typed typedParams
  intro fn o final t compiled enter _ scratch _
  obtain ⟨xmm,above,base,le⟩ := enterFacts enter
  rw [(finish_code compiled.done).1,(finish_code compiled.done).2.1] at base
  have fit : (received (destination f) f.cc (parameters f)).out.work ≤ fn.frameBytes := by
    apply Nat.le_trans _ (fitsFrame program.closed compiled)
    let b := banks (destination f) .entry f.cc
    let m := (parameters f).foldl (moveOne .entry) b
    have old : m.out.work ≤ (m.stack.foldl (stackEmit .entry) m.out).work :=
      (Emission.fold (stackEmit .entry) m.stack m.out
        (fun b e => (Emission.patch b (.incoming e.2 false)).trans
          (Emission.emit _ (.storePrivateSpill e.1 .rax) trivial))).work
    have eq : received (destination f) f.cc (parameters f) = m := movesEq .receive .entry rfl _ _
    rw [eq]
    have e := compiled.entry
    cases e
    exact old
  rw [← params.moves] at fit
  obtain ⟨u,run,slots,high⟩ := accept (pkt.move (GeneralArgs.prologue enter f.cc) xmm above)
    ok sep (fun _ m => dense _ (params.subset.subset m)) (params.subset.nodup nd) scratch fit base (Nat.le_trans le (Nat.le_add_right _ _))
  rw [recvCode,params.code,params.moves,← recvCode] at run
  exact ⟨u,run,bindingsSame (SameSlots.marshal compiled.entry) (params.expand _ _ slots),high⟩

theorem Packet.setup {target fid xs callOp tailOp args}
    (pkt : Packet h s base cc dst ds vs)
    (tr : Target r s args target fid argv xs t callOp tailOp) :
    Packet h t base cc dst ds vs ∧ t.sp = s.sp ∧ t.gprs.get .rbp = s.gprs.get .rbp := by
  cases tr with
  | direct => exact ⟨pkt,rfl,rfl⟩
  | indirect =>
    refine ⟨pkt.move ?_ rfl (fun _ _ => rfl),rfl,rfl⟩
    intro i hit
    exact GprFile.get_set_ne _ _ _ _ ((usable cc dst).1.safe i hit).2.2
  | closure =>
    refine ⟨pkt.move ?_ rfl (fun _ _ => rfl),rfl,rfl⟩
    intro i hit
    have ne := ((usable cc dst).1.safe i hit).2.2
    exact (GprFile.get_set_ne _ _ _ _ ne).trans (GprFile.get_set_ne _ _ _ _ ne)

theorem Packet.call {fid rip}
    (pkt : Packet h s s.sp cc dst ds vs) (room : CallRoom h s rip) :
    Packet h (called s fid rip) ((called s fid rip).sp+8) cc dst ds vs := by
  have sp : (called s fid rip).sp+8 = s.sp :=
    (congrArg (· + 8) (pushed_sp s (UInt64.ofNat rip))).trans (Nat.sub_add_cancel room.1.low)
  rw [sp]
  refine pkt.move ?_ rfl (push_preserves_above room.1 (UInt64.ofNat rip))
  intro i hit
  exact GprFile.get_set_ne _ _ _ _ ((GeneralArgs.bank _).2 i hit).1

theorem Packet.tail {fid fn}
    (pkt : Packet h s (entrySP fn s.sp (s.gprs.get .rbp)+8) cc dst ds vs)
    (leave : s.advance.leaveFrame fn.frameBytes fn.maxAlign = some t) :
    Packet h (jumped t.advance fid) ((jumped t.advance fid).sp+8) cc dst ds vs := by
  have gp := GeneralArgs.epilogue leave cc
  have facts : t.sp = entrySP fn s.sp (s.gprs.get .rbp) ∧ t.xmms = s.xmms ∧ t.mem = s.mem := by
    unfold PhysState.leaveFrame entrySP at *
    split at leave
    · rename_i high
      obtain ⟨_,_,leave⟩ := option_bind_some leave
      obtain ⟨_,guarded,leave⟩ := option_bind_some leave
      obtain ⟨_,_,leave⟩ := option_bind_some leave
      cases leave
      rw [ite_eq_left high]
      exact ⟨uint64_toNat_ofNat_lt (passedGuard guarded),rfl,rfl⟩
    · rename_i low
      obtain ⟨_,guarded,leave⟩ := option_bind_some leave
      cases leave
      rw [ite_eq_right low]
      exact ⟨uint64_toNat_ofNat_lt (passedGuard guarded),rfl,rfl⟩
  rw [← facts.1] at pkt
  exact pkt.move gp facts.2.1 (by intro i _; change t.mem.read i _ = _; rw [facts.2.2])

theorem stackWork (dir : Direction) (es : Items) (o : Out) :
    o.work ≤ (es.foldl (stackEmit dir) o).work := by
  induction es generalizing o with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases p
    rw [List.foldl_cons]
    exact Nat.le_trans (by cases dir <;> exact Nat.le_refl _) (ih _)

theorem addWork (o : Out) (is : List PhysInstr) : o.work ≤ (o.add is).work := by
  induction is generalizing o with
  | nil => exact Nat.le_refl _
  | cons i is ih => exact ih (o.emit i)

theorem callWork {env args caps outs sub fresh next callee pre post}
    (work : WorkBound prog a (.call env args caps ds outs sub fresh next))
    (closed : prog.externs = [])
    (resolve : SeedX86.resolve prog a.cursor env args false = .ok callee)
    (mar : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (inv : invoke prog a.cursor env args ds = .ok post) :
    (sent a.cursor callee.cc callee.args).out.work ≤ a.layout.work ∧
    (sent a.cursor callee.cc callee.args).bytes ≤ a.layout.work := by
  obtain ⟨_,lo,room,_⟩ := work
  rw [lower,inv] at lo
  change lower prog a.ctx post next = _ at lo
  have fit := Nat.le_trans (Emission.lower closed lo).work room
  have le : pre.work ≤ a.layout.work := by
    unfold invoke at inv
    rw [resolve] at inv
    dsimp only [Bind.bind,Except.bind] at inv
    split at inv
    · rw [mar] at inv
      dsimp only [Bind.bind,Except.bind] at inv
      have transfer := Emission.marshal inv (by intro eq; cases eq)
      have names := Emission.ports ((pre.add callee.setup).emit callee.jump) (ds.zip callee.returns)
      exact Nat.le_trans (addWork pre callee.setup) (Nat.le_trans names.work (Nat.le_trans transfer.work fit))
    · cases inv
  cases mar
  let m := callee.args.foldl (moveOne .call) (banks a.cursor .call callee.cc)
  change max (m.stack.foldl (stackEmit .call) m.out).work m.bytes ≤ _ at le
  have eq : sent a.cursor callee.cc callee.args = m := movesEq .send .call rfl _ _
  rw [eq]
  exact ⟨Nat.le_trans (stackWork _ _ _) (Nat.le_trans (Nat.le_max_left _ _) le),
    Nat.le_trans (Nat.le_max_right _ _) le⟩

theorem tailWork {target args caps sub w callee post}
    (work : WorkBound prog a (.tailCall target args caps sub w))
    (closed : prog.externs = [])
    (res : SeedX86.resolve prog a.cursor target args true = .ok callee)
    (mar : marshal a.cursor .tail callee.cc callee.args = .ok post) :
    (sent a.cursor callee.cc callee.args).out.work ≤ a.layout.work ∧
    (sent a.cursor callee.cc callee.args).bytes ≤ incomingSize a.src := by
  obtain ⟨_,lo,room,size⟩ := work
  have cap := (Emission.lower closed lo).incoming.symm.trans size
  rw [lower,res] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  rw [mar] at lo
  cases lo
  let m := callee.args.foldl (moveOne .tail) (banks a.cursor .tail callee.cc)
  have eq : sent a.cursor callee.cc callee.args = m := movesEq .send .tail rfl _ _
  rw [eq]
  change (if m.bytes > a.cursor.incomingBytes then Except.error "tail call grows incoming stack area"
      else Except.ok (m.stack.foldl (stackEmit .tail) m.out)) = .ok post at mar
  split at mar
  · cases mar
  · rename_i le
    cases mar
    rw [← cap]
    refine ⟨Nat.le_trans (stackWork .tail m.stack m.out) ?_,Nat.le_of_not_lt le⟩
    exact Nat.le_trans (addWork _ callee.setup) room

theorem tailArea {target args caps sub w}
    (sim : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .tailCall target args caps sub w)
    (empty : r.hwStack = []) (fit : n ≤ incomingSize a.src) (pos : 0 < n) :
    Area clean.heap s (entrySP a.fn s.sp (s.gprs.get .rbp) + 8) n := by
  obtain ⟨parent,geom,frames⟩ := sim.frames
  have cover := sim.covered
  rw [← sim.bisim.stack,empty] at cover
  generalize stack : s.callers = cs at frames cover ⊢
  generalize clean.callStack = fs at frames cover
  generalize incomingSize a.src = cap at frames fit
  generalize returnABI a.src = result at frames
  cases frames with
  | nil => exact False.elim (Nat.not_lt_of_ge fit pos)
  | @cons _ names site callerType target' params callee pre post f fs c cs _ _ p _ frame room more =>
    have work := Nat.le_trans fit room
    have low := Nat.le_trans work frame.work
    have wr := budget.incoming _ _ _ _ _ _ _ site.fn eq stack
      (by rw [frame.fid]; exact frame.link.2.2.1)
    rw [geom.link _ _ stack]
    have inside : rt.zone.contains (c.sp+8) n :=
      ⟨frame.inside.1,Nat.le_trans (Nat.add_le_add_left low _) frame.inside.2⟩
    obtain ⟨floor,clear⟩ := (CallerFrames.cons frame work more).incoming
    refine ⟨PhysMem.subrange (i := 0) wr (by rw [Nat.zero_add]; exact low),
      sim.sim.control.sim.heap.vacant inside ?_,by rw [stack]; exact clear⟩
    intro l b get alive st
    obtain ⟨k,here|there⟩ := cover l b get alive st
    · cases here
    · exact .inr (floor _ _ k get there)

def Actuals (r : RawState) (o : Out) (callee : Callee) (f : Func) (argv : List RawVal) :=
  returnABI f = calleeABI callee ∧
  ∃ ds vs, Params f argv ds vs ∧ RawMachine.values r callee.args = some vs ∧
    (∀ i ∈ callee.args, Input r.regs i (kind (o.rep i))) ∧
    kinds o callee.args = kinds (destination f) ds ∧ RepsOk (destination f) ∧
    (∀ j ∈ ds, j < (destination f).reps.size)

theorem Actuals.consume (args : Actuals r cur callee f argv) :
    (sent cur callee.cc callee.args).bytes = incomingSize f := by
  obtain ⟨eq,ds,vs,params,_,_,shape,_⟩ := args
  have cc : f.cc = callee.cc := congrArg Prod.fst eq
  have size := (route (dir := .send) (dir' := .receive) (is := callee.args) (ds := ds)
    (initialMatch cur (destination f) callee.cc) shape).1.size
  rw [← params.size,cc]
  exact size

def Transit (h : RawHeap) (s : PhysState) (base : Nat) (f : Func) (argv : List RawVal) :=
  ∃ ds vs, Params f argv ds vs ∧ Packet h s base f.cc (destination f) ds vs

theorem Actuals.send {callee final tail}
    (args : Actuals r cur callee f argv) (regs : SeedRegs r.heap r.regs s.mem cur)
    (room : Scratch r.heap s n) (fit : (sent cur callee.cc callee.args).out.work ≤ n)
    (addr : stackArea s final tail = base)
    (space : 0 < incomingSize f → Area r.heap s base (incomingSize f)) :
    ∃ t, Transfer r.heap s (marshalCode final cur (stackDir tail) callee.cc callee.args) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧ Transit r.heap t base f argv ∧
      ∀ a, s.sp+n ≤ a → SavedWordsSafe.Apart base (incomingSize f) a → t.mem.read a .u64 = s.mem.read a .u64 := by
  obtain ⟨eq,ds,vs,params,read,input,shape,ok,dense⟩ := args
  have cc : f.cc = callee.cc := congrArg Prod.fst eq
  rw [← cc] at fit ⊢
  rw [← params.size] at space ⊢
  obtain ⟨t,run,mem,pkt,keep⟩ := offer regs read input shape ok dense room fit addr space
  exact ⟨t,run,mem,⟨ds,vs,params,pkt⟩,keep⟩

theorem callWith {env tab x target args caps ds outs sub fresh next callee pre post fid}
    (sim : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .call target args caps ds outs sub fresh next)
    (c : CheckedAt prog ct a.src ft live (.call target args caps ds outs sub fresh next) env tab x)
    (collect : collectProgTypes prog = some ct) (sep : Separate a.cursor)
    (resume : Continuation prog ct ft a r live ssa target args ds next)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (res : resolve prog a.cursor target args false = .ok callee)
    (mar : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (inv : invoke prog a.cursor target args ds = .ok post)
    (room : r.stackUsed + rawCallFrameOverhead .w64 ≤ lim) (read : RawMachine.values r args = some vs)
    (dest : Invocation.Destination prog r vs target false callee fid f argv)
    (act : Actuals clean a.cursor callee f argv) :
    ∃ endS, PhysExec q mm rt s (.running endS) ∧
      Located prog q types ct rt.zone y endS (live :: saved) ∧
      y.callStack = ABI.saved r ds next :: r.callStack ∧ y.expr = f.body := by
  have program := sim.sim.control.sim.program
  have work := sim.work
  rw [← sim.bisim.expr,eq] at work
  obtain ⟨fit,limit⟩ := callWork work program.closed res mar inv
  rw [act.consume] at limit
  obtain ⟨t,send,mem,⟨ports,vals,params,pkt⟩,keep⟩ := act.send (tail := false) (final := a.layout)
    (base := s.sp) sim.sim.control.regs (sim.scratch budget (Nat.le_refl _)) fit rfl
    (fun _ => sim.scratch budget limit)
  have above : SimdStep.Above s.mem t.mem (s.sp+a.fn.frameBytes) := by
    intro i le
    have low := Nat.le_trans (Nat.add_le_add_left budget.work _) le
    exact keep i low (.inr (Nat.le_trans (Nat.add_le_add_left limit _) low))
  obtain ⟨_,_,_,_,_,_,_,run,body,srcEq,_,disjoint,noJoins,context,checked,new,stack⟩ :=
    sim.callTo raw eq c collect sep resume budget res mar inv room read dest act.1 limit send mem above
      (by
        intro u callOp tailOp rip tr available
        obtain ⟨setup,sp,_⟩ := pkt.setup tr
        rw [← (transferFacts send).1,← sp] at setup
        exact Packet.enter (r := suspend clean ds next) params (setup.call available) program collect sim.sim.built dest.lookup)
  exact ⟨_,run,⟨_,_,_,_,_,_,_,_,_,new,disjoint,new.atEntry noJoins (by rw [srcEq]; exact context) (by rw [srcEq,body]; exact checked)⟩,stack,body⟩

theorem tailWith {env tab x target args caps sub w callee post fid}
    (sim : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .tailCall target args caps sub w)
    (c : CheckedAt prog ct a.src ft live (.tailCall target args caps sub w) env tab x)
    (collect : collectProgTypes prog = some ct)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (res : resolve prog a.cursor target args true = .ok callee)
    (mar : marshal a.cursor .tail callee.cc callee.args = .ok post)
    (read : RawMachine.values r args = some vs)
    (dest : Invocation.Destination prog r vs target true callee fid f argv)
    (act : Actuals clean a.cursor callee f argv) (conv : f.cc = a.src.cc) :
    ∃ endS, PhysExec q mm rt s (.running endS) ∧
      Located prog q types ct rt.zone y endS saved ∧
      y.callStack = r.callStack ∧ y.expr = f.body := by
  have program := sim.sim.control.sim.program
  have work := sim.work
  rw [← sim.bisim.expr,eq] at work
  obtain ⟨fit,limit⟩ := tailWork work program.closed res mar
  rw [act.consume] at limit
  have empty := (sim.tailDestination raw eq res).1
  let addr := entrySP a.fn s.sp (s.gprs.get .rbp)
  have link := sim.sim.control.linked.2.2.2.2.1
  have location : stackArea s a.layout true = addr + 8 := by
    change stackBase s a.layout.frame a.layout.align = _
    rw [← (finish_code link).1,← (finish_code link).2.1]
    unfold stackBase addr entrySP
    split
    · rw [Nat.add_assoc]
    · rfl
  obtain ⟨t,send,mem,⟨ports,vals,params,pkt⟩,keep⟩ := act.send sim.sim.control.regs
    (sim.scratch budget (Nat.le_refl _)) fit location (tailArea sim budget eq empty limit)
  have shape := (c.tail sim.names sim.bisim.scope program.closed res).2.2
  have result : returnABI f = returnABI a.src :=
    Prod.ext conv ((congrArg Prod.snd act.1).trans shape.symm)
  obtain ⟨_,_,_,_,_,_,_,run,body,srcEq,_,disjoint,noJoins,context,checked,new,stack⟩ :=
    sim.tailTo raw eq c collect budget res read dest result limit send mem (by
      intro i le apart
      apply keep i (Nat.le_trans (Nat.add_le_add_left budget.work _) le)
      exact apart.imp (fun v => Nat.le_trans v (Nat.le_add_right _ _)) (fun v =>
        Nat.le_trans (Nat.add_le_add_left limit _) v)) (by
        intro u callOp tailOp left tr leave
        obtain ⟨setup,sp,bp⟩ := pkt.setup tr
        have atU : entrySP a.fn u.sp (u.gprs.get .rbp) = addr := by
          rw [sp,bp,(transferFacts send).1,(transferFacts send).2.1]
        rw [← atU] at setup
        exact Packet.enter params (setup.tail leave) program collect sim.sim.built dest.lookup)
  exact ⟨_,run,⟨_,_,_,_,_,_,_,_,_,new,disjoint,new.atEntry noJoins (by rw [srcEq]; exact context) (by rw [srcEq,body]; exact checked)⟩,stack,body⟩

section Closure
open Verify SoundnessControl SoundnessControl.Entry
variable {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
  {t : ThreadState} {a : ThreadGhost} {ft : FuncTypes}
  {env : Env} {g : ConcGhost} {sig : FuncSig}
variable {pr : PoolRef} {sid idx ty k codeId ep pa pb : Nat} {xs : List (PoolRef × Nat)}
  {ps args : List PoolRef} {cl : ContainerLayout} {reps : List SlotRep} {pd : PackDecl}
  {impl : FuncSig} {l off pid : Nat} {qs : List Nat}

theorem closureCode {v w} (act : Active p types s c t env g a ft) (width : p.wordWidth = .w64)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (el : SoundnessMemPack.Transfer.Element p g s.heap 0 0 v false l off (.pack k [] reps) w) :
    ∃ word f, s.heap.raw.readBytes l off 8 = some (encodeWidth .u64 word) ∧
      Conc.codeId s.heap.raw word = some f.id ∧ p.lookupFunc? f.id = some f ∧
      signature f = impl ∧ f.cc = .fast := by
  generalize eq : ElemTy.pack k ([] : List Nat) reps = et at el
  cases el with
  | bits | data => cases eq
  | pack _ sat _ _ _ count wr rd _ _ =>
    cases eq
    cases Option.some.inj (spec.pack.symm.trans sat.decl)
    obtain ⟨q,zs,cs,arm⟩ := spec.packArm
    have shape := (Static.pack_valid act.idx (SoundnessMemPack.checkedPacks act.idx act.wf.verified)
      ((index_packs act.idx _).trans sat.decl)).1
    have one : pd.slotCount = 1 := by
      unfold packShape at shape
      rw [arm] at shape
      cases h : pd.disc <;> rw [h] at shape <;> first | exact (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp shape).1).symm | cases shape
    have hit := sat.arm
    rw [arm] at hit
    have mem := List.mem_of_getElem? ((Lexical.lookup _ _).symm.trans hit)
    cases List.mem_singleton.mp mem
    obtain ⟨past,_,pay,_⟩ := sat.payload
    dsimp only [List.map] at pay
    generalize vals : _root_.LambekSpec.PackEntry.slotVals _ = vs at pay wr
    cases pay with
    | cons hd tl =>
      rename_i z tail
      cases z <;> try contradiction
      rename_i word
      obtain ⟨f,look,fast,addr,fn⟩ := hd
      have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
      refine ⟨word,f,?_,code heap.code.values addr,look,Option.some.inj (fn.symm.trans spec.implGet),fast⟩
      rw [one] at count
      rw [count] at rd
      cases reps with
      | nil => cases count
      | cons rep more =>
        cases more with
        | cons => cases count
        | nil =>
          obtain ⟨a,wordEq,wr⟩ := option_bind_some wr
          obtain ⟨b,rest,wr⟩ := option_bind_some wr
          cases tail <;> cases rest
          cases wr
          have same : a = word := by
            cases rep <;> rw [RawHeap.slotWord] at wordEq <;> try contradiction
            all_goals split at wordEq <;> cases wordEq <;> rfl
          rw [width,same,List.append_nil] at rd; exact rd

theorem closureLoad (act : Active p types s c t env g a ft) (width : p.wordWidth = .w64)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (back : PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,off,off+cl.byteSize⟩
      (.data ty qs) t.curView)
    (live : PoolLive g.pools pid)
    (writes : ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le t.curView) :
    ∃ word f, s.heap.raw.readBytes l off 8 = some (encodeWidth .u64 word) ∧
      Conc.codeId s.heap.raw word = some f.id ∧ p.lookupFunc? f.id = some f ∧
      signature f = impl ∧ f.cc = .fast := by
  have els : ∃ w, SoundnessMemPack.Transfer.Elements p g s.heap 0 0 t.curView false
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) w := by
    rcases live with eq|⟨pe,get,alive⟩
    · exact ⟨_,(back.static eq).2.1⟩
    have read := back.dynamic pe get alive
    cases m : pe.mode <;> rw [m] at read
    · rw [View.le_iff_join_eq.mp (writes pe get m)] at read
      exact ⟨_,read.2.2.1⟩
    obtain ⟨w,ok,_⟩ := read.1; exact ⟨w,ok⟩
  obtain ⟨w,vis⟩ := els
  have size : (ElemTy.data ty qs).byteSize? .w64 p.schema = some cl.byteSize := by
    rw [ElemTy.byteSize?,spec.layout]; rfl
  have el := SoundnessMemPack.Transfer.singleton size spec.pos rfl vis
  cases el with
  | data get _ disc arm fields =>
    cases Option.some.inj (spec.layout.symm.trans get)
    rw [spec.disc] at disc
    cases disc
    obtain ⟨rest,tags,head⟩ := spec.headField
    rw [head] at arm
    cases arm
    cases fields with
    | cons res hd _ _ =>
      cases res
      exact closureCode act width spec hd

end Closure
variable {thread : ThreadState} {ghost : ConcGhost} {env : Verify.Env} {act : ThreadGhost}
  {tab : FuncTypes} {σ : CallSubst} {sig : FuncSig} {target : CallTarget}
  {args : List VReg} {callee : Callee} {tail : Bool} {fid : FuncId}

theorem activeArgs {ts : List (ValTy PoolRef)}
    (active : SoundnessControl.Active prog ct sc choice.toSolo thread env ghost act tab)
    (proj : r = Solo.project sc thread thread.expr)
    (sim : RunningSeed rt.zone prog q types r clean s a tab.toRaw live ssa saved)
    (scope : ∀ i ∈ args, i ∈ live)
    (ok : act.ctx.args args (ts.map σ.substVal) = true) :
    kinds a.cursor args = (ts.map valRep).map kind ∧
    ∀ j ∈ args, Input clean.regs j (kind (a.cursor.rep j)) := by
  induction args generalizing ts with
  | nil => cases ts <;> first | exact ⟨rfl,fun _ e => nomatch e⟩ | cases ok
  | cons i args ih =>
    cases ts with
    | nil => cases ok
    | cons ty ts =>
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : act.ctx.val i = some (σ.substVal ty) := of_decide_eq_true all.1
      obtain ⟨here,there⟩ := List.forall_mem_cons.mp scope
      obtain ⟨_,rep⟩ := sim.names.rep (sim.bisim.scope i here)
        (by rw [FuncTypes.toRaw_valTy]; exact active.trace.agrees.values _ _ head :
          tab.toRaw.valTy i = some (σ.substVal ty))
      obtain ⟨v,get,valid,_⟩ := active.act.regsSat _ _ head
      have read : clean.regs.find? i = some v := by
        rw [sim.bisim.regs.agree _ here,proj]; exact get
      obtain ⟨shape,rest⟩ := ih (ts := ts) there (Bool.and_eq_true_iff.mpr
        ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩)
      refine ⟨?_,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
      · change kind (a.cursor.rep i) :: kinds a.cursor args = kind (valRep ty) :: _
        rw [rep,kindPlaced,valRep_subst,shape]
      · rw [rep,kindPlaced]
        exact Input.sat valid read

theorem plain {sig : FuncSig}
    (conv : f.cc = callee.cc) (rets : f.retVals = callee.returns) (eq : callee.args = args)
    (vals : RawMachine.values clean args = some vs)
    (matchArgs : kinds cur args = (sig.paramVals.map valRep).map kind)
    (input : ∀ j ∈ args, Input clean.regs j (kind (cur.rep j)))
    (shape : Verify.signature f = sig)
    (params : kinds (destination f) (parameters f) = ((f.paramVals.map Prod.snd).map valRep).map kind)
    (ok : RepsOk (destination f)) (dense : ∀ i ∈ parameters f, i < (destination f).reps.size) :
    Actuals clean cur callee f vs := by
  rw [← shape] at matchArgs
  refine ⟨Prod.ext conv (congrArg (List.map valRep) rets),_,_,Params.all _ _,?_⟩
  rw [eq]
  exact ⟨vals,input,matchArgs.trans params.symm,ok,dense⟩

theorem hiddenWitness {v i}
    (conv : f.cc = callee.cc) (rets : f.retVals = callee.returns) (eq : callee.args = i::args)
    (vals : RawMachine.values clean args = some vs) (read : clean.regs.find? i = some v)
    (ptr : kind (cur.rep i) = .word)
    (input : ∀ j ∈ args, Input clean.regs j (kind (cur.rep j)))
    (shape : kinds (destination f) (parameters f) = .word :: .none :: kinds cur args)
    (ok : RepsOk (destination f)) (dense : ∀ i ∈ parameters f, i < (destination f).reps.size) :
    Actuals clean cur callee f (v :: .zeroSlot :: vs) := by
  cases ps : parameters f with
  | nil => rw [ps] at shape; cases shape
  | cons x xs =>
    cases xs with
    | nil => rw [ps] at shape; cases (List.cons.inj shape).2
    | cons j ds =>
      rw [ps] at shape dense
      change kind ((destination f).rep x) :: kind ((destination f).rep j) ::
        kinds (destination f) ds = _ at shape
      obtain ⟨one,rest⟩ := List.cons.inj shape
      obtain ⟨zero,more⟩ := List.cons.inj rest
      have params := Params.closure (val := v) (vs := vs) ps (noSlot zero) ok (dense _ (.tail _ (.head _)))
      refine ⟨Prod.ext conv (congrArg (List.map valRep) rets),_,_,params,?_⟩
      rw [eq]
      refine ⟨?_,List.forall_mem_cons.mpr ⟨?_,input⟩,?_,ok,?_⟩
      · unfold RawMachine.values at vals ⊢
        rw [Verify.mapM_cons,read,Option.bind_eq_bind,Option.bind_some,vals]; rfl
      · rw [ptr]; trivial
      · change kind (cur.rep i)::kinds cur args =
          kind ((destination f).rep x)::kinds (destination f) ds
        rw [ptr,one,more]
      · intro r m
        rw [← ps] at dense
        exact dense r (params.subset.subset m)

theorem targetExists {k}
    (dest : Invocation.Destination prog r vs target tail callee fid f argv)
    (id : k = fid) (lookup : prog.lookupFunc? k = some g) : g = f := by
  rw [id,dest.lookup] at lookup
  exact Option.some.inj lookup.symm

open SoundnessControl in
theorem resolveArgs {fs caps z}
    (active : SoundnessControl.Active prog ct sc choice.toSolo thread env ghost act tab)
    (proj : r = Solo.project sc thread thread.expr)
    (sim : RunningSeed rt.zone prog q types r clean s a tab.toRaw live ssa saved)
    (scope : ∀ i ∈ args, i ∈ live) (targetLive : TargetLive live target)
    (res : Verify.resolve env act.ctx σ target = some (sig,fs))
    (ins : Verify.inputs act.ctx sig args caps σ = some z)
    (emit : SeedX86.resolve prog a.cursor target args tail = .ok callee)
    (read : RawMachine.values r args = some vs)
    (dest : Invocation.Destination prog r vs target tail callee fid f argv) :
    Actuals clean a.cursor callee f argv ∧ f ∈ fs := by
  obtain ⟨_,guarded,_⟩ := option_bind_some ins
  obtain ⟨shape,input⟩ := activeArgs (σ := σ) (ts := sig.paramVals) active proj sim scope
    (Bool.and_eq_true_iff.mp (passedGuard guarded)).2
  have values := (sim.bisim.regs.reads scope).trans read
  have member : f ∈ env.funcs := by
    change f ∈ env.toProg.funcs
    rw [(Verify.index_sound active.idx).prog]
    exact List.mem_of_find?_eq_some dest.lookup
  obtain ⟨_,_,_,found,typed⟩ := VerifiedSite.rawLookup sim.sim.built dest.lookup
  have idEq : f.id = fid := Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == fid) dest.lookup)
  rw [← idEq] at found
  obtain ⟨_,_,_,_,_,_,params⟩ := CheckedAt.ofFunc active.wf.verified active.wf.collected sim.sim.built
    (List.mem_of_find?_eq_some dest.lookup) found
  obtain ⟨layout,ok,_,dense⟩ := layout typed params
  obtain ⟨u,callOp,tailOp,tr,_⟩ := dest.setup s
  generalize callee.setup = setup at tr
  cases target with
  | extern => cases tr
  | direct k =>
    cases tr
    obtain ⟨_,get,done⟩ := option_bind_some res
    rw [Verify.index_functions active.idx,dest.lookup] at get
    cases get; cases done
    rw [SeedX86.resolve,dest.lookup] at emit
    cases emit
    exact ⟨plain rfl rfl rfl values shape input rfl layout ok dense,.head _⟩
  | indirect i =>
    cases tr with
    | indirect get id addr =>
      obtain ⟨ty,fn,res⟩ := option_bind_some res
      cases ty <;> try cases res
      obtain ⟨_,hit,res⟩ := option_bind_some res
      cases res
      obtain ⟨_,rep⟩ := sim.names.rep (sim.bisim.scope i targetLive)
        ((FuncTypes.toRaw_valTy _ _).trans (active.trace.agrees.values _ _ fn))
      rw [Verify.index_sigs active.idx] at hit
      rw [SeedX86.resolve,rep] at emit
      dsimp only [valRep,placed] at emit
      rw [hit] at emit
      cases emit
      obtain ⟨v,got,sat,_⟩ := active.act.regsSat _ _ fn
      rw [proj,RawMachine.word] at get
      change ((thread.regs.find? i).bind _) = _ at get
      rw [got] at get
      cases v <;> try contradiction
      cases get
      obtain ⟨impl,look,fast,code,signature⟩ := sat
      have heap := active.valid.heap _ (packLogExt_refl _) active.valid.history
      have actual := SoundnessControl.Entry.code heap.code.values code
      rw [proj] at id
      have ident := Option.some.inj (actual.symm.trans id)
      cases targetExists dest ident look
      cases hit.symm.trans signature
      exact ⟨plain fast rfl rfl values shape input rfl layout ok dense,
        List.mem_filter.mpr ⟨member,Bool.and_eq_true_iff.mpr ⟨decide_eq_true fast,decide_eq_true rfl⟩⟩⟩
  | closure i =>
    cases tr with
    | closure get _ bytes dec id addr =>
      obtain ⟨ty,fn,res⟩ := option_bind_some res
      cases ty <;> try cases res
      obtain ⟨_,hit,res⟩ := option_bind_some res
      obtain ⟨_,gd,res⟩ := option_bind_some res
      cases res
      obtain ⟨_,rep⟩ := sim.names.rep (sim.bisim.scope i targetLive)
        ((FuncTypes.toRaw_valTy _ _).trans (active.trace.agrees.values _ _ fn))
      have valid := (signatures active.idx active.wf.verified).2 _ _ hit
      rw [Verify.index_sigs active.idx] at hit
      rw [SeedX86.resolve,rep] at emit
      dsimp only [valRep,placed] at emit
      rw [hit] at emit
      cases emit
      obtain ⟨inst,ready⟩ := Complete.prepare active
      obtain ⟨v,got,_,vis⟩ := ready.act.regsSat _ _ fn
      rw [proj,RawMachine.ptr] at get
      change ((thread.regs.find? i).bind _) = _ at get
      rw [got] at get
      cases v <;> cases get
      obtain ⟨pid,ty,ps,cl,k,reps,pd,code,sg,impl,ep,args',pa,pb,u,eid,spec,resolve,_,back⟩ := vis
      cases hit.symm.trans spec.sigGet
      obtain ⟨instOk,_,_,_,_,argv'⟩ := Entry.inputsOk active ready valid ins
      have ties := passedGuard gd
      have pool := (Entry.envPool (i := inst) valid instOk ties (.head _) spec.envGet).trans eid
      obtain ⟨livePool,writes⟩ := Entry.poolAuth active fn spec argv' pool
      obtain ⟨_,_,resolved⟩ := option_bind_some resolve
      cases resolved
      obtain ⟨word,g,rd,codeId,look,signature,fast⟩ := closureLoad active sim.sim.control.sim.program.width spec (back livePool) livePool writes
      rw [proj] at bytes id
      cases rd.symm.trans bytes
      rw [decodeWidth_encodeWidth_u64] at dec
      cases dec
      have ident := Option.some.inj (codeId.symm.trans id)
      cases targetExists dest ident look
      have expected := signature.trans spec.expected.symm
      have types := congrArg FuncSig.paramVals expected
      have rets := congrArg FuncSig.retVals expected
      have typed : kind (a.cursor.rep i) = .word := by rw [rep]; rfl
      refine ⟨hiddenWitness fast rets rfl values ?_ typed input ?_ ok dense,?_⟩
      · rw [sim.bisim.regs.agree _ targetLive,proj]; exact got
      · rw [layout,shape]
        change (((Verify.signature _).paramVals.map valRep).map kind) = _
        rw [types]; rfl
      · apply List.mem_filter.mpr
        refine ⟨member,Bool.and_eq_true_iff.mpr ⟨decide_eq_true fast,?_⟩⟩
        rw [expected]
        exact decide_eq_true rfl

end ABI.Arguments
end InvokeArguments
open ABI.Arguments in
theorem RunningSeed.callAny {env tab x target args caps ds outs sub fresh next}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .call target args caps ds outs sub fresh next)
    (c : CheckedAt prog ct a.src ft live (.call target args caps ds outs sub fresh next) env tab x)
    (collect : collectProgTypes prog = some ct) (sep : Separate a.cursor)
    (resume : Continuation prog ct ft a r live ssa target args ds next)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    ∃ endS, PhysExec q mm rt s (.running endS) ∧
      Located prog q types ct rt.zone y endS (live :: saved) ∧
      y.callStack = ABI.saved r ds next :: r.callStack ∧
      ∃ fid f, prog.lookupFunc? fid = some f ∧ y.expr = f.body := by
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,_,res,mar,inv,_⟩ := src.callCode b
  obtain ⟨room,_,fid,f,_,read,dest⟩ := h.callDestination budget eq res
  obtain ⟨targetLive,scope,_⟩ := c.call h.names h.bisim.scope b.sim.program.closed res
  obtain ⟨thread,_,_,_,_,active,proj,rfl,_⟩ := h.select wf solo budget
  have tr := active.trace
  have here : thread.expr = .call target args caps ds outs sub fresh next := by
    rw [proj] at eq; exact eq
  rw [here] at tr
  obtain ⟨_,run,_⟩ := tr.call_inv
  obtain ⟨⟨sig,fs⟩,resolve,run⟩ := option_bind_some run
  obtain ⟨_,input,_⟩ := option_bind_some run
  obtain ⟨ready,_⟩ := resolveArgs (σ := sub) active proj h scope targetLive resolve input res read dest
  obtain ⟨_,ex,new,stack,body⟩ :=
    callWith h raw eq c collect sep resume budget res mar inv room read dest ready
  exact ⟨_,ex,new,stack,fid,f,dest.lookup,body⟩

open ABI.Arguments in
theorem RunningSeed.tailAny {env tab x target args caps sub w}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .tailCall target args caps sub w)
    (c : CheckedAt prog ct a.src ft live (.tailCall target args caps sub w) env tab x)
    (collect : collectProgTypes prog = some ct)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    ∃ endS, PhysExec q mm rt s (.running endS) ∧ Located prog q types ct rt.zone y endS saved ∧
      y.callStack = r.callStack ∧ ∃ fid f, prog.lookupFunc? fid = some f ∧ y.expr = f.body := by
  obtain ⟨src,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,res,mar,_⟩ := src.tailCode b
  obtain ⟨_,_,fid,f,_,read,dest⟩ := h.tailDestination raw eq res
  obtain ⟨targetLive,scope,_⟩ := c.tail h.names h.bisim.scope b.sim.program.closed res
  obtain ⟨thread,_,_,_,_,active,proj,rfl,func,_⟩ := h.select wf solo budget
  obtain ⟨_,run⟩ := active.check
  have here : thread.expr = .tailCall target args caps sub w := by rw [proj] at eq; exact eq
  rw [here,Verify.verifyExpr] at run
  unfold Verify.tail at run
  split at run <;> try cases run
  obtain ⟨⟨sig,fs⟩,resolve,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,input,_⟩ := option_bind_some run
  obtain ⟨ready,mem⟩ := resolveArgs (σ := sub) active proj h scope targetLive resolve input res read dest
  have every {fs : List Func} {p : Func → Bool} (all : fs.all p = true)
      (hit : f ∈ fs) : p f = true := by
    induction hit with
    | head => exact (Bool.and_eq_true_iff.mp all).1
    | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp all).2
  have ok := every (Bool.and_eq_true_iff.mp (passedGuard gd)).2 mem
  have cc : f.cc = a.src.cc := by rw [func]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨_,ex,new,stack,body⟩ := tailWith h raw eq c collect budget res mar read dest ready cc
  exact ⟨_,ex,new,stack,fid,f,dest.lookup,body⟩

section StaticCursor

/-- The compiler passes over code on the way to a label even when the
machine skips that code. Track the prefix of registers already reserved
by the verifier separately from the representations in the cursor. -/
structure CursorPass (ft : RawFuncTypes) (n : Nat) (base post : Out)
    (before after : List VReg) : Prop where
  inv : SSA ft post after
  includes : ∀ i ∈ before, i ∈ after
  keeps : ∀ i < n, post.rep i = base.rep i

namespace CursorPass
variable {n k d : Nat} {base mid post : Out} {more last : List VReg}
  {ty : Verify.V}

theorem refl (h : SSA ft base ssa) : CursorPass ft n base base ssa ssa :=
  ⟨h,fun _ m => m,fun _ _ => rfl⟩

theorem same (h : CursorPass ft n base mid ssa more) (eq : SameSlots mid post) :
    CursorPass ft n base post ssa more := by
  refine ⟨h.inv.same eq,h.includes,?_⟩
  intro i lt
  rw [← h.keeps i lt,Out.rep,Out.rep,eq.reps]

theorem trans (h : CursorPass ft n base mid ssa more)
    (g : CursorPass ft k mid post more last) (le : n ≤ k) :
    CursorPass ft n base post ssa last :=
  ⟨g.inv,fun i m => g.includes i (h.includes i m),
    fun i lt => (g.keeps i (Nat.lt_of_lt_of_le lt le)).trans (h.keeps i lt)⟩

theorem bind (h : CursorPass ft n base mid ssa more) (lo : n ≤ d)
    (typed : ft.valTy d = some ty) :
    CursorPass ft n base (mid.bind d (valRep ty)) ssa (d::more) :=
  ⟨h.inv.bind typed,fun i m => .tail _ (h.includes i m),
    fun i lt => (bind_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt lo)) _ _).trans (h.keeps i lt)⟩

theorem ports {ps : ValPorts} (h : CursorPass ft n base mid ssa more)
    (lo : ∀ j ∈ ps.map Prod.fst, n ≤ j)
    (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2) :
    CursorPass ft n base (mid.ports ps) ssa ((ps.map Prod.fst).reverse ++ more) := by
  induction ps generalizing mid more with
  | nil => exact h
  | cons p ps ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc]
    exact ih (h.bind (lo _ (.head _)) (typed _ (.head _)))
      (fun _ m => lo _ (.tail _ m)) (fun _ m => typed _ (.tail _ m))

theorem plain (h : CursorPass ft n base mid ssa more)
    (typed : ft.valTy d = some ty) (kind : valRep ty = .int .u64) :
    CursorPass ft n base mid ssa (d::more) :=
  ⟨(h.inv.plain typed kind).2,fun i m => .tail _ (h.includes i m),h.keeps⟩

end CursorPass

/-- Static register membership at an expression boundary. -/
def CursorScope (x : Verify.Ctx) (names : List VReg) :=
  ∀ i ty, x.val i = some ty → i ∈ names

structure StepPass (ft : RawFuncTypes) (x z : Verify.Ctx) (base post : Out)
    (before after : List VReg) : Prop extends CursorPass ft x.vs.size base post before after where
  grows : x.vs.size ≤ z.vs.size
  scope : CursorScope z after

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {d : VReg} {ty : Verify.V}

theorem single (h : CursorScope x ssa) (bind : x.bindV d ty = some z)
    (pass : CursorPass ft x.vs.size base post ssa (d::ssa)) :
    StepPass ft x z base post ssa (d::ssa) := by
  refine ⟨pass,by rw [Verify.Ctx.bindV_size bind]; exact Nat.le_succ _,?_⟩
  intro i v read
  cases Nat.decEq i d with
  | isTrue eq => exact List.mem_cons.mpr (.inl eq)
  | isFalse ne =>
    rw [Verify.Ctx.bindV_val_ne bind ne] at read
    exact .tail _ (h i v read)
end StepPass
end StaticCursor

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {d : VReg} {ty : Verify.V}

theorem foldSlots {α} (xs : List α) (f : Out → α → Out)
    (start : SameSlots base post) (each : ∀ b i, SameSlots b (f b i)) :
    SameSlots base (xs.foldl f post) := by
  induction xs generalizing post with
  | nil => exact start
  | cons i _ ih => exact ih (start.trans (each _ i))

theorem emitSlots (base : Out) (i : PhysInstr) : SameSlots base (base.emit i) := ⟨rfl,rfl⟩

theorem simdSlots {op args} (ok : simd base op args d = .ok post) :
    SameSlots (base.bind d (valRep (SimdStep.result op))) post := by
  unfold simd at ok
  split at ok
  · rename_i spill
    cases ok
    cases op <;> first | contradiction | exact ⟨rfl,rfl⟩
  extract_lets at ok
  split at ok <;> (try dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok)
  all_goals first | (cases ok) | (split at ok <;> cases ok)
  all_goals
    first
    | refine (Lane.sameBind ?_ _ _).trans (SameSlots.stage _ _ _ _ _)
    | refine (Lane.sameBind ?_ _ _).trans (SameSlots.add _ _)
    | refine (Lane.sameBind ?_ _ _).trans (emitSlots _ _)
  all_goals
    first
    | apply foldSlots
    | exact (SameSlots.stage _ _ _ _ _).trans (SameSlots.add _ _)
    | exact SameSlots.stage _ _ _ _ _
  all_goals first
    | exact (SameSlots.stage _ _ _ _ _).trans (SameSlots.stage _ _ _ _ _)
    | exact (SameSlots.stage _ _ _ _ _).trans ⟨rfl,rfl⟩
    | exact ⟨rfl,rfl⟩
    | (intro b i; exact ⟨rfl,rfl⟩)
    | (intro b i; exact (SameSlots.add _ _).trans
        ((Lane.kernelPiece (fid := 0) _ _ _).slots.trans (emitSlots _ _)))

end StepPass

theorem CursorScope.domain {x : Verify.Ctx} (scope : CursorScope x ssa)
    (ag : ∀ i ty, x.val i = some ty → ft.valTy i = some ty) :
    ∃ bound, LiveScope x ft bound ∧ ∀ i ∈ bound, i ∈ ssa := by
  refine ⟨ssa.filter fun i => (x.val i).isSome,⟨?_,ag⟩,
    fun _ m => (List.mem_filter.mp m).1⟩
  intro i
  rw [List.mem_filter]
  constructor
  · intro h
    cases e : x.val i with
    | none => rw [e] at h; cases h.2
    | some t => exact ⟨_,rfl⟩
  · rintro ⟨_,read⟩
    exact ⟨scope _ _ read,by rw [read]; rfl⟩

namespace StepPass
variable {x z : Verify.Ctx} {post : Out} {d : VReg}

theorem compute {op args} (hw : env.wordWidth = .w64)
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (check : Verify.step env x (.pure op args d) = some z)
    (run : SeedX86.compute a.cursor op args d = .ok post) :
    StepPass ft x z a.cursor post ssa (d::ssa) := by
  obtain ⟨ty,pureTy,bind⟩ := option_bind_some check
  have typed := ag _ _ (Verify.Ctx.bindV_val_same bind)
  have lo := Nat.le_of_eq (Verify.Ctx.bindV_inv bind).1.symm
  apply single (fun i _ read => sub i (scope.mem read)) bind
  have scalar (ne : ∀ v f, op ≠ PureOp.simd v f) :
      CursorPass ft x.vs.size a.cursor post ssa (d::ssa) := by
    rw [VerifiedSite.scalarType hw scope inv sub pureTy ne] at typed
    unfold SeedX86.compute at run
    split at run
    all_goals first
      | exact False.elim (ne _ _ rfl)
      | (cases run; exact ((CursorPass.refl inv).bind lo typed).same ⟨rfl,rfl⟩)
      | (cases run; exact ((CursorPass.refl inv).plain typed rfl).same ⟨rfl,rfl⟩)
      | cases run
  cases op
  case simd op feat =>
    rw [SimdStep.resultType (x := x) (args := args) (op := op) (f := feat) hw pureTy] at typed
    exact ((CursorPass.refl inv).bind lo typed).same (simdSlots run)
  all_goals exact scalar (by intro _ _ e; cases e)
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

def NonAtomic (i : Instr) := Prog.detects Prog.Feature.atomics
  (.step i (.trap 0)) = false

theorem unchanged (h : CursorScope x ssa) (inv : SSA ft base ssa)
    (vs : z.vs = x.vs) (same : SameSlots base post) :
    StepPass ft x z base post ssa ssa := by
  refine ⟨(CursorPass.refl inv).same same,by rw [vs]; exact Nat.le_refl _,?_⟩
  intro i v read
  rw [Verify.Ctx.val,vs] at read
  exact h _ _ read

theorem effect {op} (scope : CursorScope x ssa) (inv : SSA ft base ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (safe : NonAtomic (.effect op)) (check : Verify.step env x (.effect op) = some z)
    (run : SeedX86.effect prog base op = .ok post) :
    ∃ names, StepPass ft x z base post ssa names := by
  cases op <;> try cases safe
  case ioEmit | mmioStore =>
    obtain ⟨_,_,endEq⟩ := option_bind_some check
    cases endEq
    cases run
    exact ⟨_,unchanged scope inv rfl ⟨rfl,rfl⟩⟩
  case mmioLoad =>
    obtain ⟨_,_,bind⟩ := option_bind_some check
    have typed := ag _ _ (Verify.Ctx.bindV_val_same bind)
    have lo := Nat.le_of_eq (Verify.Ctx.bindV_inv bind).1.symm
    cases run
    exact ⟨_,single scope bind (((CursorPass.refl inv).bind lo typed).same ⟨rfl,rfl⟩)⟩

theorem boundOne {d v} (h : CursorScope x ssa) (bind : GhostScope.Binds x z d v)
    (pass : CursorPass ft x.vs.size base post ssa (d::ssa)) :
    StepPass ft x z base post ssa (d::ssa) := by
  obtain ⟨u,w,before,bind,after⟩ := bind
  have old : CursorScope u ssa := by
    intro i ty read
    rw [Verify.Ctx.val,before] at read
    exact h _ _ read
  rw [← before] at pass
  have p := single old bind pass
  refine ⟨by rw [before] at pass; exact pass,by rw [after,← before]; exact p.grows,?_⟩
  intro i ty read
  rw [Verify.Ctx.val,after] at read
  exact p.scope _ _ read

/-- Only the source lookup matters to the ghost instruction layout.
A single pointer suffices to instantiate that lookup in skipped code. -/
theorem ghostLookup {op} (safe : NonAtomic (.ghost op)) :
    ∃ r mid, RawMachine.ghost r op = some mid := by
  let init : RawState := {heap := {},funcId := 0,expr := .trap 0,nextAddr := 0}
  have ptr (i : VReg) :
      (RawMachine.put init i (.ptr 0 0)).regs.find? i = some (.ptr 0 0) :=
    SortedMap.find?_insert_same _ _ _
  cases op
  case castPosVal _ _ i _ | castMem _ _ i _ _ _ _ | uncastMem _ i _ | deposit _ _ i _ _ =>
    refine ⟨RawMachine.put init i (.ptr 0 0),?_⟩
    rw [RawMachine.ghost]
    try unfold RawMachine.ptr
    rw [ptr]
    exact ⟨_,rfl⟩
  all_goals first | exact ⟨init,_,rfl⟩ | cases safe

theorem ghost {op} (scope : LiveScope x ft live) (inv : SSA ft base ssa)
    (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (safe : NonAtomic (.ghost op)) (check : Verify.ghost env x op = some z) :
    ∃ names, StepPass ft x z base (SeedX86.ghost base op) ssa names := by
  obtain ⟨_,_,exec⟩ := ghostLookup safe
  have plan := GhostScope.plan scope inv sub check exec
  have old : CursorScope x ssa := fun i _ read => sub i (scope.mem read)
  generalize SeedX86.ghost base op = dst at plan ⊢
  cases plan with
  | keep vs => exact ⟨_,unchanged old inv vs ⟨rfl,rfl⟩⟩
  | erase bind rep | alias bind _ _ rep _ =>
    have typed := (bind.scope scope ag).1
    refine ⟨_,boundOne old bind ?_⟩
    obtain ⟨_,_,before,hit,_⟩ := bind
    have lo := Nat.le_of_eq ((Verify.Ctx.bindV_inv hit).1.trans (congrArg Array.size before)).symm
    have pass := (CursorPass.refl inv).bind lo typed
    rw [rep] at pass
    first | exact pass | exact pass.same SameSlots.alias
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

theorem foldSize {ps : ValPorts}
    (run : ps.foldlM (fun u (i,v) => u.bindV i v) x = some z) :
    x.vs.size ≤ z.vs.size := by
  induction ps generalizing x with
  | nil => cases run; exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨mid,bind,tail⟩ := option_bind_some run
    exact Nat.le_trans (by rw [Verify.Ctx.bindV_size bind]; exact Nat.le_succ _) (ih tail)

theorem several {b e : Verify.Ctx} {ps : ValPorts}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (old : b.vs = x.vs) (last : z.vs = e.vs)
    (run : ps.foldlM (fun u (i,v) => u.bindV i v) b = some e)
    (same : (ps.map Prod.fst).Nodup → SameSlots (base.ports ps) post) :
    ∃ names, StepPass ft x z base post ssa names := by
  have start : LiveScope b ft live := scope.rebase (by intro i; unfold Verify.Ctx.val; rw [old])
  obtain ⟨bound,nd,lo,ty,_⟩ := start.valFold run (by
    intro i v read
    apply ag
    rw [Verify.Ctx.val,last]
    exact read)
  rw [old] at lo
  have pass := ((CursorPass.refl inv).ports lo ty).same (same nd)
  refine ⟨_,pass,by rw [← old,last]; exact foldSize run,?_⟩
  intro i v read
  rw [Verify.Ctx.val,last] at read
  rcases List.mem_append.mp (bound.mem (j := i) read) with mem|mem
  · exact List.mem_append.mpr (.inl mem)
  · exact pass.includes _ (sub i mem)

theorem put {d v} (h : CursorScope x ssa) (inv : SSA ft base ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (hit : x.bindV d v = some z) (same : SameSlots (base.bind d (valRep v)) post) :
    ∃ names, StepPass ft x z base post ssa names := by
  have lo := Nat.le_of_eq (Verify.Ctx.bindV_inv hit).1.symm
  have typed := ag _ _ (Verify.Ctx.bindV_val_same hit)
  exact ⟨_,single h hit (((CursorPass.refl inv).bind lo typed).same same)⟩

theorem lengths {op}
    (scope : CursorScope x ssa) (inv : SSA ft base ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (kind : LengthOp op) (check : Verify.memory env x op = some z)
    (run : SeedX86.memory prog base op = .ok post) :
    ∃ names, StepPass ft x z base post ssa names := by
  cases kind <;> cases run
  case' zero => obtain ⟨_,_,check⟩ := option_bind_some check
  all_goals
    obtain ⟨ty,_,check⟩ := option_bind_some check
    cases ty <;> try cases check
  case' join =>
    obtain ⟨ty,_,check⟩ := option_bind_some check
    cases ty <;> try cases check
  all_goals
    first
      | exact put scope inv ag check ⟨rfl,rfl⟩
      | obtain ⟨_,_,hit⟩ := option_bind_some check
        exact put scope inv ag hit ⟨rfl,rfl⟩

end StepPass

section StaticMemory
namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

theorem bindVs {b e : Verify.Ctx} {ds ts}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (old : b.vs = x.vs) (last : z.vs = e.vs) (run : b.bindVs ds ts = some e)
    (same : ds.Nodup → SameSlots (base.ports (ds.zip ts)) post) :
    ∃ names, StepPass ft x z base post ssa names := by
  have fst := List.map_fst_zip (Nat.le_of_eq (Verify.Ctx.bindVs_inv run).1)
  obtain ⟨_,_,fold⟩ := option_bind_some run
  exact several scope inv sub ag old last fold (by rw [fst]; exact same)

theorem index {lo one hi mid last i j}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (check : Verify.memory env x (.splitIdxPos lo one hi mid last i j) = some z) :
    ∃ names, StepPass ft x z base (splitIndex base i j lo one hi) ssa names := by
  obtain ⟨_,_,_,_,_,_,vs,bind⟩ := Lexical.indexSplit check
  refine bindVs scope inv sub ag vs rfl bind ?_
  intro nd
  have ne : one ≠ lo := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e.symm))
  rw [splitIndex,VerifiedSite.swapScalar _ ne .erased .len
    (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
  exact ⟨rfl,rfl⟩

theorem push {n al cell lo hi st len ptr proof top top' frame mem}
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (run : Verify.memory env x (.pushStack n al cell lo hi st len ptr proof top top' frame mem) = some z)
    (emit : memory prog a.cursor (.pushStack n al cell lo hi st len ptr proof top top' frame mem) =
      .ok post) : ∃ names, StepPass ft x z a.cursor post ssa names := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨cap,u⟩,taken,run⟩ := option_bind_some run
  cases cap <;> try cases run
  obtain ⟨v,alloc,caps⟩ := option_bind_some run
  obtain ⟨_,_,alloc⟩ := option_bind_some alloc
  obtain ⟨w,fr,vals⟩ := option_bind_some alloc
  have mid : w.vs = u.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]
  have before : w.vs = x.vs := mid.trans (Verify.Ctx.take_preserves_vs taken)
  have after := GhostScope.bindCaps caps
  refine bindVs scope inv sub ag before (show z.vs = v.vs from after) vals ?_
  intro nd
  change [len,ptr,proof].Nodup at nd
  rw [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_cons,List.mem_singleton] at nd
  exact (VerifiedSite.stackLayout (a := a) emit nd.1.1 nd.1.2 nd.2.1).1

theorem splitPtr {lo hi k i j rest}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (verify : Verify.memory env x (.ptrSplit lo hi k i j rest) = some z)
    (emit : memory prog base (.ptrSplit lo hi k i j rest) = .ok post) :
    ∃ names, StepPass ft x z base post ssa names := by
  obtain ⟨v,ptr,verify⟩ := option_bind_some verify
  cases v <;> try cases verify
  rename_i ty owner start' end'
  obtain ⟨_,_,verify⟩ := option_bind_some verify
  obtain ⟨mid,_,bind⟩ := option_bind_some verify
  obtain ⟨_,rep⟩ := inv.rep (sub i (scope.mem ptr)) (scope.agrees i _ ptr)
  change base.rep i = .ptr (layoutTy ty) at rep
  rw [memory,rep] at emit
  cases emit
  refine bindVs scope inv sub ag rfl rfl bind ?_
  intro
  exact (Lane.sameBind (SameSlots.alias (o := base) (d := lo) (i := i) (rep := .ptr (layoutTy ty))) hi (.ptr (layoutTy ty))).trans ⟨rfl,rfl⟩
end StepPass
end StaticMemory

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

def Memory (prog : Prog) (a : SeedSite) (ft : RawFuncTypes) (ssa : List VReg)
    (env : Verify.Env) (x : Verify.Ctx) (op : MemOp) :=
  ∀ z post, (∀ i ty, Verify.Ctx.val z i = some ty → ft.valTy i = some ty) →
    Verify.memory env x op = some z → memory prog a.cursor op = .ok post →
      ∃ names, StepPass ft x z a.cursor post ssa names

theorem field {d one tid arm idx i proof}
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (idxOk : Verify.index prog = some env) :
    Memory prog a ft ssa env x (.ptrField d one tid arm idx i proof) := by
  intro z post ag check run
  obtain ⟨⟨v,w⟩,proj,bind⟩ := option_bind_some check
  rw [memory,layout] at run
  cases get : prog.schema.lookup? tid with
  | none => rw [get] at run; cases run
  | some cl =>
    rw [get] at run
    dsimp only [Bind.bind,Except.bind] at run
    split at run
    · rename_i ar atArm
      split at run
      · rename_i f atField
        cases run
        rw [← Lexical.lookup] at atArm atField
        obtain ⟨_,rep,erase⟩ := Lexical.field idxOk proj get atArm atField
        refine bindVs scope inv sub ag rfl rfl bind ?_
        intro _
        change SameSlots ((a.cursor.bind d (valRep v)).bind one (valRep w)) _
        rw [rep,erase]
        exact ⟨rfl,rfl⟩
      · cases run
    · cases run

theorem static {ptr len lo hi id}
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (idxOk : Verify.index prog = some env) :
    Memory prog a ft ssa env x (.staticPtr ptr len lo hi id) := by
  intro z post ag check run
  obtain ⟨st,get,check⟩ := option_bind_some check
  rw [Verify.index_constants idxOk] at get
  obtain ⟨mid,fresh,check⟩ := option_bind_some check
  obtain ⟨_,_,bind⟩ := option_bind_some check
  have vs := congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv fresh).2.2
  rw [memory,get] at run
  dsimp only at run
  split at run
  · split at run <;> cases run
    refine bindVs scope inv sub ag vs rfl bind ?_
    intro _
    change SameSlots ((a.cursor.bind ptr (.ptr (layoutTy (st.elemTy.mapPool Verify.toStatic)))).bind len .len) _
    rw [layoutTy_map]
    exact ⟨rfl,rfl⟩
  · cases run

theorem tag {tid arm i one cap dst} (scope : CursorScope x ssa) (inv : SSA ft a.cursor ssa) :
    Memory prog a ft ssa env x (.putTag tid arm i one cap dst) := by
  intro z post _ edge ok
  obtain ⟨⟨ty,own,lo,hi⟩,_,run⟩ := option_bind_some edge
  cases ty <;> cases own <;> try cases run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨cl,_,run⟩ := option_bind_some run
  generalize Verify.discRange .w64 cl.disc arm = piece at run
  cases piece
  obtain ⟨_,use,bind⟩ := option_bind_some run
  have vs := (Verify.Ctx.bindC_inv bind).2.2.1.trans
    (Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp use))
  refine ⟨_,unchanged scope inv vs ?_⟩
  rw [memory,putTag] at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    all_goals first | (cases ok <;> exact ⟨rfl,rfl⟩) | (split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩)
end StepPass

theorem StepPass.access {env x z i one cap ts feat dst write ty dep po}
    (run : Verify.access env x i one cap ts feat dst write = some (ty,dep,po,z)) :
    (∃ o l u, x.val i = some (.ptr ty o l u)) ∧ z.vs = x.vs := by
  obtain ⟨⟨_,o,_,_⟩,address,run⟩ := option_bind_some run
  obtain ⟨v,hv,address⟩ := option_bind_some address
  cases v <;> try cases address
  iterate 2 obtain ⟨_,_,address⟩ := option_bind_some address
  cases address
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  · obtain ⟨c,hc,run⟩ := option_bind_some run
    clear hc
    cases c <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    exact ⟨⟨_,_,_,hv⟩,rfl⟩
  · dsimp only at run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨⟨_,_,_,hv⟩,rfl⟩
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact ⟨⟨_,_,_,hv⟩,rfl⟩
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run
  cases eq
  have same := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp use)
  have last := (Verify.Ctx.bindC_inv bind).2.2.1
  exact ⟨⟨_,_,_,hv⟩,last.trans same⟩

theorem StepPass.packIn {x z pd id ps pv tag ds tok deps po}
    (run : Verify.packIn x pd id ps pv tag ds tok = some (deps,po,z)) :
    z.vs = x.vs := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag id ps pv o)))
        SoundnessMemPack.Opening.slotDeps x id ps pv ds o >>= SoundnessMemPack.Opening.afterSlots x pd id ps pv tok o)
          = some (deps,po,z)) : z.vs = x.vs := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,values,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      cases tok with
      | none => cases bind; rfl
      | some cap =>
        obtain ⟨_,one,done⟩ := option_bind_some bind
        cases done
        have vs := Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp one)
        exact vs
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; rfl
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
    cases ds with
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

theorem StepPass.dataIn {x z env t ds tok}
    (run : Verify.dataIn env x t ds tok = some z) :
    z.vs = x.vs := by
  cases t with
  | data => cases run
  | bits =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    rfl
  | pack =>
    cases ds <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,check,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact StepPass.packIn check

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

theorem packOut {pd id ps pv tag ds tok dep po}
    (run : Verify.packOut x pd id ps pv tag ds tok dep po = some z) :
    x.vs.size ≤ z.vs.size ∧ (∀ i ∈ tag.toList, x.vs.size ≤ i) ∧
    ∀ i ∈ ds, x.vs.size ≤ i := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨v,tagged,run⟩ := option_bind_some run
  obtain ⟨w,bind,rest⟩ := option_bind_some run
  have eq : u.vs = x.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]
  have finish : z.vs = w.vs := by
    cases tok with
    | none => cases rest; rfl
    | some i =>
      obtain ⟨_,bc,done⟩ := option_bind_some rest
      cases done; exact (Verify.Ctx.bindC_inv bc).2.2.1
  have tagLo : x.vs.size ≤ v.vs.size ∧ ∀ i ∈ tag.toList, x.vs.size ≤ i := by
    cases tag with
    | none => cases tagged; exact ⟨Nat.le_of_eq (congrArg Array.size eq.symm),fun _ m => nomatch m⟩
    | some i =>
      obtain ⟨_,bc,done⟩ := option_bind_some tagged
      cases done
      rw [Verify.Ctx.bindV_size bc,eq]
      exact ⟨Nat.le_succ _,fun j hit => by
        cases List.mem_singleton.mp hit
        rw [(Verify.Ctx.bindV_inv bc).1,eq]; exact Nat.le_refl _⟩
  have slots {b c : Verify.Ctx} {xs : List VReg} {j}
      (go : (xs.zipIdx j).foldlM (fun (t : Verify.Ctx) (d,k) =>
        t.bindV d (.packSlot id ps pv k dep po)) b = some c) :
      b.vs.size ≤ c.vs.size ∧ ∀ i ∈ xs, b.vs.size ≤ i := by
    induction xs generalizing b j with
    | nil => cases go; exact ⟨Nat.le_refl _,fun _ m => nomatch m⟩
    | cons hd tl ih =>
      rw [List.zipIdx_cons,List.foldlM_cons] at go
      obtain ⟨mid,bind,rest⟩ := option_bind_some go
      have le : b.vs.size ≤ mid.vs.size := by rw [Verify.Ctx.bindV_size bind]; exact Nat.le_succ _
      have tail := ih rest
      refine ⟨Nat.le_trans le tail.1,?_⟩
      intro i hit
      rcases List.mem_cons.mp hit with rfl|m
      · exact Nat.le_of_eq (Verify.Ctx.bindV_inv bind).1.symm
      · exact Nat.le_trans le (tail.2 _ m)
  have tail := slots bind
  rw [finish]
  exact ⟨Nat.le_trans tagLo.1 tail.1,tagLo.2,fun _ m => Nat.le_trans tagLo.1 (tail.2 _ m)⟩

theorem write {i ds one cap ts feat dest tok}
    (scope : CursorScope x ssa) (inv : SSA ft base ssa)
    (verify : (do
      let (t,_,_,mid) ← Verify.access env x i one cap ts feat dest true
      Verify.dataIn env mid t ds tok) = some z)
    (emit : transfer prog base true i ds = .ok post) :
    ∃ names, StepPass ft x z base post ssa names := by
  obtain ⟨⟨ty,dep,po,mid⟩,acc,input⟩ := option_bind_some verify
  refine ⟨_,unchanged scope inv ((dataIn input).trans (access acc).2) ?_⟩
  unfold transfer at emit
  dsimp only [Bind.bind,Except.bind] at emit
  split at emit
  · cases emit
  · split at emit
    · cases emit
    · split at emit <;> cases emit
      refine foldSlots _ _ (emitSlots _ _) ?_
      rintro cur ⟨d,off,b⟩
      cases b
      case vec => exact (SameSlots.stage _ _ _ _ _).trans (SameSlots.add _ _)
      all_goals exact ⟨rfl,rfl⟩
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}

theorem loadSlots {ds fs n} (inv : SSA ft base ssa)
    (lo : ∀ i ∈ ds, n ≤ i) (slots : WordAccess.Slots ft ds fs) :
    CursorPass ft n base (WordAccess.emit false base ds fs) ssa (ds.reverse ++ ssa) := by
  induction slots generalizing ssa base with
  | nil => exact CursorPass.refl inv
  | @cons i ty off rep ds fs typed eq _ ih =>
    have pass := (CursorPass.refl inv).bind (lo _ (.head _)) typed
    rw [eq] at pass
    have same : SameSlots (base.bind i (bitsRep rep)) (SeedX86.access base false i off rep) := by
      cases rep
      case vec => exact (SameSlots.add _ _).trans (SameSlots.stage _ _ _ _ _)
      all_goals exact ⟨rfl,rfl⟩
    rw [List.reverse_cons,List.append_assoc]
    exact (pass.same same).trans (ih (pass.same same).inv (fun _ m => lo _ (.tail _ m)))
      (Nat.le_refl _)

theorem read {i ds one cap ts feat dest pk}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (verify : (do
      let (t,d,po,mid) ← Verify.access env x i one cap ts feat dest false
      Verify.dataOut env mid t ds pk d po) = some z)
    (run : transfer prog base false i ds = .ok post) :
    ∃ names, StepPass ft x z base post ssa names := by
  obtain ⟨⟨ty,dep,po,mid⟩,acc,out⟩ := option_bind_some verify
  obtain ⟨⟨_,_,_,ptr⟩,vs⟩ := access acc
  obtain ⟨_,rep⟩ := inv.rep (sub _ (scope.mem ptr)) (scope.agrees _ _ ptr)
  change base.rep i = .ptr (layoutTy ty) at rep
  obtain ⟨fs,layout,len,rfl⟩ := WordAccess.split rep run
  cases ty with
  | data => cases pk <;> cases out
  | bits b flag =>
    cases layout
    cases pk <;> try cases out
    cases ds with
    | nil => cases len
    | cons d ds =>
      cases ds <;> try cases len
      refine bindVs scope inv sub ag vs rfl out ?_
      intro _
      let pre := base.emit (.loadPrivateSpill i .r10)
      change SameSlots (base.bind d (bitsRep b)) (SeedX86.access pre false d 0 b)
      refine (Lane.sameBind (emitSlots base (.loadPrivateSpill i .r10)) d _).trans ?_
      cases b
      case vec => exact (SameSlots.add _ _).trans (SameSlots.stage _ _ _ _ _)
      case float w => cases w <;> exact ⟨rfl,rfl⟩
      all_goals exact ⟨rfl,rfl⟩
  | pack k ps reps =>
    have cur : LiveScope mid ft live := scope.rebase (by intro j; unfold Verify.Ctx.val; rw [vs])
    obtain ⟨new,slots⟩ := WordAccess.packedSlots cur out ag layout len
    cases pk <;> try cases out
    obtain ⟨_,_,pack⟩ := option_bind_some out
    obtain ⟨size,_,lo⟩ := packOut pack
    rw [vs] at size lo
    have start := (CursorPass.refl (n := x.vs.size) inv).same
      (emitSlots base (.loadPrivateSpill i .r10))
    refine ⟨_,start.trans (loadSlots start.inv lo slots) (Nat.le_refl _),size,?_⟩
    intro j v hit
    rcases List.mem_append.mp (new.mem hit) with m|m
    · exact List.mem_append.mpr (.inl m)
    · exact List.mem_append.mpr (.inr (sub _ m))
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}
open PackedAccess

theorem packed {ds src n} (inv : SSA ft base ssa)
    (lo : ∀ i ∈ ds, n ≤ i) (plain : Plain ft ds) :
    CursorPass ft n base (zeroFill (copySlots base src ds) (ds.drop src.length))
      ssa (ds.reverse ++ ssa) := by
  induction ds generalizing src base ssa with
  | nil => cases src <;> exact CursorPass.refl inv
  | cons d ds ih =>
    obtain ⟨_,ty,kind⟩ := plain _ (.head _)
    have tail := fun i m => lo i (.tail d m)
    have rest := fun i m => plain i (.tail d m)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases src with
    | nil =>
      have pass := ((CursorPass.refl (n := n) inv).plain ty kind).same
        (show SameSlots base (base.lit d 0) from ⟨rfl,rfl⟩)
      exact pass.trans (ih (src := []) pass.inv tail rest) (Nat.le_refl _)
    | cons i src =>
      have pass := (CursorPass.refl inv).bind (lo _ (.head _)) ty
      rw [kind] at pass
      have hd := pass.same (SameSlots.alias (i := i))
      exact hd.trans (ih (src := src) hd.inv tail rest) (Nat.le_refl _)

theorem make {pid pools arm pv wit tag ds tok src zs caps}
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa) :
    Memory prog a ft ssa env x (.mkPack pid pools arm pv wit tag ds tok src zs caps) := by
  intro z post ag check emit
  iterate 3 obtain ⟨_,_,check⟩ := option_bind_some check
  obtain ⟨⟨_,_,_⟩,_,check⟩ := option_bind_some check
  obtain ⟨_,_,check⟩ := option_bind_some check
  obtain ⟨mid,cons,out⟩ := option_bind_some check
  have vs := GhostScope.useCaps cons
  have cur : LiveScope mid ft live := scope.rebase (by intro j; unfold Verify.Ctx.val; rw [vs])
  obtain ⟨next,plain,tags⟩ := cur.packOutputs out ag
  obtain ⟨size,_,lo⟩ := packOut out
  rw [vs] at size lo
  have before : CursorPass ft x.vs.size a.cursor a.cursor ssa (tag.toList ++ ssa) := by
    cases tag with
    | none => exact CursorPass.refl inv
    | some i =>
      obtain ⟨_,ty,kind⟩ := tags _ (.head _)
      exact (CursorPass.refl inv).plain ty kind
  refine ⟨ds.reverse ++ (tag.toList ++ ssa),?_,size,?_⟩
  · have fill {cur : Out} (same : SameSlots a.cursor cur) :
        CursorPass ft x.vs.size a.cursor (zeroFill (copySlots cur src ds) (ds.drop src.length))
          ssa (ds.reverse ++ (tag.toList ++ ssa)) :=
      (before.same same).trans (packed (before.same same).inv lo plain) (Nat.le_refl _)
    rw [memory,makePack] at emit
    dsimp only [Bind.bind,Except.bind,pure,Except.pure] at emit
    split at emit
    · cases emit
    · split at emit
      · split at emit
        · split at emit
          all_goals first | cases emit | (split at emit <;> cases emit)
          all_goals first | exact fill ⟨rfl,rfl⟩ | exact fill (cur := a.cursor.lit _ _) ⟨rfl,rfl⟩
        · cases emit
      · cases emit
  · intro j v hit
    rcases List.mem_append.mp (next.mem hit) with m|m
    · exact List.mem_append.mpr (.inl m)
    · apply List.mem_append.mpr
      exact .inr (List.mem_append.mpr ((List.mem_append.mp m).imp id (sub _)))
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {base post : Out} {env : Verify.Env}
open OpenAccess

theorem aliasSlots {src ds : List VReg} {ts : List (ValTy PackPool)} {vals : List Verify.V}
    (same : SameSlots base post) (reps : vals.map valRep = ts.map valRep)
    (len : ds.length = vals.length) (le : ds.length ≤ src.length) :
    SameSlots (base.ports (ds.zip vals)) (copied post src ds ts) := by
  induction ds generalizing base post vals ts src with
  | nil => cases src <;> exact same
  | cons d ds ih =>
    cases vals with
    | nil => cases len
    | cons t vals =>
      cases ts with
      | nil => cases reps
      | cons u ts =>
        cases src with
        | nil => cases le
        | cons i src =>
          obtain ⟨eq,tail⟩ := List.cons.inj reps
          have hd := Lane.sameBind same d (valRep t)
          have copy : SameSlots (base.bind d (valRep t)) (post.alias i d (valRep u)) := by
            rw [← eq]
            exact hd.trans SameSlots.alias
          exact ih copy tail (Nat.succ.inj len) (Nat.le_of_succ_le_succ le)

theorem foldAppendPure {α β : Type} (f : α → β → α) (a : α) (xs ys : List β) :
    (xs ++ ys).foldl f a = ys.foldl f (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldAppend {α β : Type} {f : α → β → Option α} {xs ys : List β} {a b c : α}
    (l : xs.foldlM f a = some b) (r : ys.foldlM f b = some c) :
    (xs ++ ys).foldlM f a = some c := by
  induction xs generalizing a with
  | nil => cases l; exact r
  | cons hd tl ih =>
    rw [List.foldlM_cons] at l
    obtain ⟨mid,get,tail⟩ := option_bind_some l
    rw [List.cons_append,List.foldlM_cons,get]
    exact ih tail

theorem witnessesSlots {zs : List VReg} {ts : List Verify.V}
    (same : SameSlots base post) (erased : ∀ t ∈ ts, valRep t = .erased)
    (len : zs.length = ts.length) :
    SameSlots (base.ports (zs.zip ts)) (zs.foldl (fun u z => u.bind z .erased) post) := by
  induction zs generalizing base post ts with
  | nil => exact same
  | cons d zs ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      have hd := Lane.sameBind same d (valRep t)
      change SameSlots (base.bind d (valRep t)) (post.bind d (valRep t)) at hd
      have right : SameSlots (base.bind d (valRep t)) (post.bind d .erased) := by
        rw [← erased t (.head _)]
        exact hd
      exact ih right (fun _ m => erased _ (.tail _ m)) (Nat.succ.inj len)

theorem openPack {pid pools pv quant src tok ds zs cs}
    (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa) (sub : ∀ i ∈ live, i ∈ ssa)
    (idxOk : Verify.index prog = some env) (verified : verifyProg prog = .ok ()) :
    Memory prog a ft ssa env x (.openPack pid pools pv quant src tok ds zs cs) := by
  intro z post ag check emit
  obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,input,proj,binds⟩ :=
    SoundnessMemPack.Opening.openInv (k := pid) (ps := pools) (pv := pv) (q := quant)
      (slots := src) (tok := tok) (vs := ds) (zs := zs) (cs := cs) check
  have packs := SoundnessMemPack.checkedPacks idxOk verified
  have ok := (Verify.Static.pack_valid idxOk packs get).2 arm (by rw [arms]; exact .head _)
  obtain ⟨reps,erased⟩ := projection ok proj
  have hit := (Verify.index_packs idxOk pid).symm.trans get
  rw [memory,pack,hit] at emit
  dsimp only [Bind.bind,Except.bind] at emit
  rw [SeedX86.unpack,arms,List.getElem?_cons_zero] at emit
  dsimp only [Bind.bind,Except.bind] at emit
  split at emit
  · rename_i gd
    have le : ds.length ≤ src.length := of_decide_eq_true (Bool.and_eq_true_iff.mp gd).2
    cases emit
    obtain ⟨u,fr,binds⟩ := option_bind_some binds
    obtain ⟨v,first,binds⟩ := option_bind_some binds
    obtain ⟨w,last,cb⟩ := option_bind_some binds
    have vs := packIn input
    have before : u.vs = x.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]; exact vs
    have fin := GhostScope.bindCaps cb
    have len := (Verify.Ctx.bindVs_inv first).1
    have n := (Verify.Ctx.bindVs_inv last).1
    obtain ⟨_,_,fv⟩ := option_bind_some first
    obtain ⟨_,_,lf⟩ := option_bind_some last
    have fold := foldAppend fv lf
    refine several scope inv sub ag before fin fold ?_
    intro _
    unfold Out.ports
    rw [foldAppendPure]
    exact witnessesSlots (aliasSlots (base := a.cursor) ⟨rfl,rfl⟩ reps len le) erased n
  · cases emit
end StepPass

namespace StepPass
variable {x z : Verify.Ctx} {env : Verify.Env}

theorem mem (scope : LiveScope x ft live) (inv : SSA ft a.cursor ssa)
    (sub : ∀ i ∈ live, i ∈ ssa) (idxOk : Verify.index prog = some env)
    (verified : verifyProg prog = .ok ()) (op : MemOp) :
    Memory prog a ft ssa env x op := by
  have old : CursorScope x ssa := fun i _ r => sub i (scope.mem r)
  cases op
  case ptrField => exact field scope inv sub idxOk
  case staticPtr => exact static scope inv sub idxOk
  case putTag => exact tag old inv
  case mkPack => exact make scope inv sub
  case openPack => exact openPack scope inv sub idxOk verified
  all_goals intro z post ag check run
  case load | take => exact read scope inv sub ag check run
  case put | store => exact write old inv check run
  case splitCut =>
    obtain ⟨_,_,_,_,_,_,vs,bind⟩ := Lexical.cut check
    cases run
    exact bindVs scope inv sub ag vs rfl bind (fun _ => ⟨rfl,rfl⟩)
  case splitIdxPos => cases run; exact index scope inv sub ag check
  case ptrSplit => exact splitPtr scope inv sub ag check run
  case pushStack => exact push scope inv sub ag check run
  case ptrJoin =>
    obtain ⟨ty,ptr,more⟩ := option_bind_some check
    cases ty <;> try cases more
    rename_i src owner lo mid
    cases owner <;> try cases more
    obtain ⟨ty,_,more⟩ := option_bind_some more
    cases ty <;> try cases more
    obtain ⟨_,_,bind⟩ := option_bind_some more
    obtain ⟨_,rep⟩ := inv.rep (sub _ (scope.mem ptr)) (scope.agrees _ _ ptr)
    rw [memory,rep] at run
    cases run
    exact put old inv ag bind SameSlots.alias
  case mkFnPtr =>
    obtain ⟨_,_,test⟩ := option_bind_some check
    obtain ⟨_,_,bind⟩ := option_bind_some test
    cases run
    exact put old inv ag bind ⟨rfl,rfl⟩
  case mkClosure d sid idx i one cap ps =>
    obtain ⟨_,_,_,_,_,_,bind⟩ := Lexical.closure (env := env) (x := x) (d := d)
      (sid := sid) (idx := idx) (i := i) (one := one) (cap := cap) (ps := ps) check
    cases run
    exact put old inv ag bind SameSlots.alias
  case popStack | freeCell =>
    cases run
    obtain ⟨⟨cap,u⟩,taken,check⟩ := option_bind_some check
    cases cap <;> try cases check
    obtain ⟨_,_,check⟩ := option_bind_some check
    refine ⟨_,unchanged old inv ?_ ⟨rfl,rfl⟩⟩
    first
      | exact (Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp check)).trans
          (Verify.Ctx.take_preserves_vs taken)
      | obtain ⟨_,one,check⟩ := option_bind_some check
        obtain ⟨_,two,bind⟩ := option_bind_some check
        exact (Verify.Ctx.bindC_inv bind).2.2.1.trans
          ((Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp two)).trans
            ((Verify.Ctx.take_preserves_vs (Verify.Ctx.useC_iff.mp one)).trans
              (Verify.Ctx.take_preserves_vs taken)))
  case oneLen => exact lengths old inv ag .one check run
  case zeroLen => exact lengths old inv ag .zero check run
  case lenBytes => exact lengths old inv ag .bytes check run
  case lenJoin => exact lengths old inv ag .join check run

theorem instr {i post} (hw : prog.wordWidth = .w64)
    (source : CursorScope x ssa) (inv : SSA ft a.cursor ssa)
    (before : ∀ i ty, x.val i = some ty → ft.valTy i = some ty)
    (after : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (idxOk : Verify.index prog = some env) (verified : verifyProg prog = .ok ())
    (plain : NonAtomic i) (check : Verify.step env x i = some z)
    (emit : SeedX86.step prog a.cursor i = .ok post) :
    ∃ names, StepPass ft x z a.cursor post ssa names := by
  obtain ⟨_,scope,sub⟩ := source.domain before
  cases i with
  | pure => exact ⟨_,compute ((congrArg Prog.wordWidth (Verify.index_sound idxOk).prog).trans hw) scope inv sub after check emit⟩
  | ghost => cases emit; exact ghost scope inv sub after plain check
  | effect => exact effect source inv after plain check emit
  | mem op => exact mem scope inv sub idxOk verified op _ _ after check emit
end StepPass

namespace CursorPass
open Verify

theorem rebase {t a es} (r : Ctx.Recorded t a es) :
    ∃ b : Ctx, Ctx.Recorded b a es ∧ b.vs.size = a.1.size := by
  have aux {xs ar} (ok : Ctx.Recorded t ar xs) :
      ∀ other : Ctx.Arrays, Ctx.Extends ar other →
      ∃ b : Ctx, Ctx.Recorded b other xs ∧ b.vs.size = other.1.size := by
    induction ok with
    | start =>
      intro ar _
      exact ⟨{t with vs := ar.1,cs := ar.2},.start,rfl⟩
    | reserve _ ex ih => exact fun _ e => ih _ (ex.trans e)
    | @val a c es i _ lt ex ih =>
      intro d h
      have ext : Ctx.Extends (Ctx.restore c (.val i)) (Ctx.restore d (.val i)) :=
        ⟨by rw [Ctx.restore,Ctx.restore]; dsimp only; rw [Array.size_setIfInBounds,Array.size_setIfInBounds]; exact h.vs,
          h.cs,fun j => ?_,h.caps⟩
      · obtain ⟨b,old,sz⟩ := ih _ (ex.trans ext)
        exact ⟨b,.val old (Nat.lt_of_lt_of_le lt h.vs) (.refl _),sz.trans Array.size_setIfInBounds⟩
      · exact Verify.Ctx.edit_extends h.vals h.vs lt none j
    | @cap a c es i old _ lt ex ih =>
      intro d h
      have ext : Ctx.Extends (Ctx.restore c (.cap i old)) (Ctx.restore d (.cap i old)) :=
        ⟨h.vs,by rw [Ctx.restore,Ctx.restore]; dsimp only; rw [Array.size_setIfInBounds,Array.size_setIfInBounds]; exact h.cs,
          h.vals,Verify.Ctx.edit_extends h.caps h.cs lt old⟩
      obtain ⟨b,prev,sz⟩ := ih _ (ex.trans ext)
      exact ⟨b,.cap prev (Nat.lt_of_lt_of_le lt h.cs) (.refl _),sz⟩
  exact aux r _ (.refl _)

theorem restoreSize {p f x y z e} (record : Ctx.Recorded x (Ctx.arrays y) y.undo)
    (check : verifyExpr p f y e = some z) (scope prev) :
    y.vs.size ≤ (z.unwind scope prev).vs.size := by
  obtain ⟨t,record,eq⟩ := rebase record
  have done := LambekSpec.SoundnessControl.Checkpoint.recordExpr e (t := t) record check
  have le := (Ctx.Recorded.restore_all done (.refl _)).vs
  exact Nat.le_trans (Nat.le_of_eq eq.symm) le

end CursorPass

section CursorFlow
namespace CursorPass
variable {n : Nat} {base mid post : Out} {more : List VReg} {x z : Verify.Ctx}

theorem results {ds ts} (pass : CursorPass ft n base mid ssa more)
    (len : List.length ds = List.length ts)
    (lo : ∀ i ∈ ds, n ≤ i)
    (typed : ∀ p ∈ ds.zip ts, ∃ ty, ft.valTy p.1 = some ty ∧ valRep ty = valRep p.2) :
    CursorPass ft n base (mid.ports (ds.zip ts)) ssa (ds.reverse ++ more) := by
  induction ds generalizing mid more ts with
  | nil => exact pass
  | cons d ds ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      obtain ⟨_,get,rep⟩ := typed (d,t) (.head _)
      have hd := pass.bind (lo _ (.head _)) get
      change valRep _ = valRep t at rep
      rw [rep] at hd
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih hd (Nat.succ.inj len) (fun _ m => lo _ (.tail _ m)) (fun _ m => typed _ (.tail _ m))

theorem portsSize {env caps ps q tc tp}
    (run : Verify.bindPorts env x ps caps q tc tp = some z) :
    x.vs.size ≤ z.vs.size := by
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨v,hv,hc⟩ := option_bind_some run
  rw [LiveScope.capFold hc]
  have pre : u.vs = x.vs := by rw [(Verify.Ctx.fresh_inv fr).2.2]
  rw [← pre]
  have le := StepPass.foldSize hv
  exact le

theorem call {env target args caps ds outs sub fresh}
    (scope : LiveScope x ft live) (inv : SSA ft base ssa) (incl : ∀ i ∈ live, i ∈ ssa)
    (ag : ∀ i ty, z.val i = some ty → ft.valTy i = some ty)
    (idx : Verify.index prog = some env) (closed : prog.externs = [])
    (check : Verify.caller env x target args caps ds outs sub fresh = some z)
    (ok : invoke prog base target args ds = .ok post) :
    StepPass ft x z base post ssa (ds.reverse ++ ssa) := by
  obtain ⟨⟨sig,fs⟩,get,more⟩ := option_bind_some check
  obtain ⟨u,ins,outputs⟩ := option_bind_some more
  obtain ⟨_,_,ins⟩ := option_bind_some ins
  obtain ⟨_,_,use⟩ := option_bind_some ins
  have before := GhostScope.useCaps use
  have aux {b : Verify.Ctx} (edge : Verify.outputs b sig ds outs sub fresh = some z)
      (vs : b.vs = x.vs) := by
    exact LexicalCall.outputs
      (scope.rebase (y := b) (by intro i; rw [Verify.Ctx.val,vs]; rfl)) edge ag
  obtain ⟨new,_,lo,ty⟩ := aux outputs before
  change ∀ j ∈ ds, u.vs.size ≤ j at lo
  rw [before] at lo
  obtain ⟨_,_,outputs⟩ := option_bind_some outputs
  obtain ⟨b,fr,outputs⟩ := option_bind_some outputs
  obtain ⟨w,bind,outputs⟩ := option_bind_some outputs
  obtain ⟨_,_,cb⟩ := option_bind_some outputs
  constructor
  · unfold invoke at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i callee res
      obtain ⟨_,rets⟩ := LexicalCall.resolve (σ := sub) idx scope inv incl get res closed
      rw [← rets] at ty
      split at ok
      · rename_i len
        split at ok
        · cases ok
        · rename_i send
          have m := SameSlots.marshal send
          have pre := (m.trans (SameSlots.add _ callee.setup)).trans (StepPass.emitSlots _ callee.jump)
          exact (((CursorPass.refl inv).same pre).results (Nat.eq_of_beq_eq_true len) lo ty).same
            (SameSlots.marshal ok)
      · cases ok
  · have eq : b.vs = u.vs := by
      iterate 2 obtain ⟨_,_,fr⟩ := option_bind_some fr
      cases fr; rfl
    rw [GhostScope.bindCaps cb,(Verify.Ctx.bindVs_inv bind).2.1,eq,before]
    exact Nat.le_add_right _ _
  · intro j v read
    exact List.mem_append.mpr ((List.mem_append.mp (new.mem read)).imp id (incl _))
end CursorPass
end CursorFlow

section StaticFlow
namespace CursorPass
open Verify

def Flow (prog : Prog) (env : Env) (f : Func) (tab : FuncTypes) (e : Expr) :=
  ∀ (x : Ctx) (a : SeedSite) (post : Out) (names : List VReg),
    CheckedExpr env f tab x e → Solo.Safe e → CursorScope x names →
    SSA tab.toRaw a.cursor names → lower prog a.ctx a.cursor e = .ok post →
      ∃ more, CursorPass tab.toRaw x.vs.size a.cursor post names more

def BranchFlow (prog : Prog) (env : Env) (f : Func) (tab : FuncTypes) :=
  ∀ (c : NarrowCond) (es : List Expr),
    (∀ e ∈ es, Flow prog env f tab e) → Flow prog env f tab (.branch c es)

theorem agree {x : Ctx} {tab : FuncTypes} (h : tab.Agrees x) :
    ∀ i ty, x.val i = some ty → tab.toRaw.valTy i = some ty := by
  intro i ty get
  rw [FuncTypes.toRaw_valTy]
  exact h.values _ _ get

theorem scopePorts {y : Ctx} {ps : ValPorts}
    (h : LiveScope y ft ((ps.map Prod.fst).reverse ++ live))
    (sub : ∀ i ∈ live, i ∈ ssa) :
    CursorScope y ((ps.map Prod.fst).reverse ++ ssa) := by
  intro i ty get
  exact List.mem_append.mpr ((List.mem_append.mp (h.mem get)).imp id (sub _))

theorem flow {env f tab} (idx : Verify.index prog = some env) (hw : prog.wordWidth = .w64)
    (verified : verifyProg prog = .ok ()) (closed : prog.externs = [])
    (branch : BranchFlow prog env f tab) (e : Expr) : Flow prog env f tab e := by
  induction e using Expr.rec (motive_2 := fun es => ∀ e ∈ es, Flow prog env f tab e) with
  | nil _ m => cases m
  | cons _ _ ih tail e m =>
    cases m with
    | head => exact ih
    | tail _ hit => exact tail _ hit
  | branch c es ih => exact branch c es ih
  | step i next ih =>
    intro x a post names tr safe scope inv emit
    obtain ⟨z,check,after,trace⟩ := tr.step_inv
    have atom : (Prog.detects Prog.Feature.atomics (.step i next) ||
      Prog.uses Prog.Feature.atomics next) = false := safe.2
    obtain ⟨no,rest⟩ := Bool.or_eq_false_iff.mp atom
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · rename_i mid run
      obtain ⟨more,hd⟩ := StepPass.instr hw scope inv (agree tr.agrees) (agree after) idx verified
        (by cases i <;> first | exact no | (rename_i op; cases op <;> exact no)) check run
      obtain ⟨_,tail⟩ := ih z (a.withScope a.ctx mid) post more trace ⟨safe.1,rest⟩ hd.scope hd.inv emit
      exact ⟨_,hd.toCursorPass.trans tail hd.grows⟩
  | call _ _ _ _ _ _ _ _ ih =>
    intro x a post names tr safe scope inv emit
    obtain ⟨z,check,after,trace⟩ := tr.call_inv
    obtain ⟨_,live,sub⟩ := scope.domain (agree tr.agrees)
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · rename_i mid run
      have hd := call live inv sub (agree after) idx closed check run
      obtain ⟨_,tail⟩ := ih z (a.withScope a.ctx mid) post _ trace safe hd.scope hd.inv emit
      exact ⟨_,hd.toCursorPass.trans tail hd.grows⟩
  | threadJoin =>
    intro _ _ _ _ _ safe
    cases safe.1
  | jp j ps caps q body cont ib ic =>
    intro x a post names tr safe scope inv emit
    obtain ⟨y,z,tc,tp,_,_,bind,ag,bt,ok,_,ct⟩ := tr.jp_inv
    let js := {x.toScope with joins := x.joins.put j (Verify.ports ps caps q tc tp)}
    let start := z.unwind js x.undo
    have old := SoundnessControl.Checkpoint.restore (x := x) bind ok js x.undo
    have track : Ctx.Recorded x y.arrays y.undo := LambekSpec.SoundnessControl.Checkpoint.portsTrack bind Ctx.Recorded.start
    have le := restoreSize track ok js x.undo
    obtain ⟨bound,live,sub⟩ := scope.domain (agree tr.agrees)
    obtain ⟨new,_,lo,ty⟩ := LiveScope.ports (ft := tab.toRaw) (live := bound)
      (live.rebase (by intro i; rfl)) bind (agree ag)
    have newScope := scopePorts new sub
    have sc : CursorScope start names := by
      intro i v hit
      exact scope i v ((old.vals i).symm.trans hit)
    have th : (Prog.uses Prog.Feature.threads body ||
      Prog.uses Prog.Feature.threads cont) = false := safe.1
    have atms : (Prog.uses Prog.Feature.atomics body ||
      Prog.uses Prog.Feature.atomics cont) = false := safe.2
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp th
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp atms
    let base := (a.cursor.reserve 1).ports ps
    let orig := {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
    have hd := ((CursorPass.refl inv).same
      (show SameSlots a.cursor (a.cursor.reserve 1) from ⟨rfl,rfl⟩)).ports lo ty
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · rename_i mid run
      obtain ⟨more,first⟩ := ic start (a.withScope orig base) mid _ ct ⟨right,r⟩
        (fun i v h => hd.includes i (sc i v h)) hd.inv run
      have mark := first.same (show SameSlots mid (mid.mark a.cursor.labels.size) from ⟨rfl,rfl⟩)
      obtain ⟨_,last⟩ := ib y (a.withScope a.ctx (mid.mark a.cursor.labels.size)) post more bt
        ⟨left,l⟩ (fun i v h => first.includes i (newScope i v h)) mark.inv emit
      exact ⟨_,(hd.trans mark old.vs).trans last (portsSize bind)⟩
  | loop _ _ _ ps _ _ body ih =>
    intro x a post names tr safe scope inv emit
    obtain ⟨u,y,_,_,_,_,_,_,done,bind,ag,bt⟩ := tr.loop_inv
    have vs := (Lexical.complete done).1
    obtain ⟨bound,live,sub⟩ := scope.domain (agree tr.agrees)
    obtain ⟨new,_,lo,ty⟩ := LiveScope.ports (ft := tab.toRaw) (live := bound)
      (live.rebase (by intro i; change u.val i = _; rw [Ctx.val,vs]; rfl)) bind (agree ag)
    change ∀ i ∈ ps.map Prod.fst, u.vs.size ≤ i at lo
    rw [vs] at lo
    have hd := ((CursorPass.refl inv).same
      (show SameSlots a.cursor (a.cursor.reserve 1) from ⟨rfl,rfl⟩)).ports lo ty
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · rename_i mid run
      let ctx := {a.ctx with head := some (a.cursor.labels.size,ps)}
      let dst := mid.mark a.cursor.labels.size
      have mark := (hd.same (SameSlots.parallel run)).same (show SameSlots mid dst from ⟨rfl,rfl⟩)
      obtain ⟨_,tail⟩ := ih y (a.withScope ctx dst) post _ bt safe (scopePorts new sub) mark.inv emit
      exact ⟨_,mark.trans tail (by have le := portsSize bind; rw [← vs]; exact le)⟩
  | jmp | contLoop =>
    intro x a post names _ _ _ inv emit
    rw [lower] at emit
    split at emit
    · dsimp only [Bind.bind,Except.bind] at emit
      split at emit
      · cases emit
      · rename_i h; cases emit
        exact ⟨_,(CursorPass.refl inv).same ⟨(SameSlots.parallel h).reps,(SameSlots.parallel h).next⟩⟩
    · cases emit
  | tailCall =>
    intro x a post names _ _ _ inv emit
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · split at emit
      · cases emit
      · rename_i h; cases emit
        exact ⟨_,(CursorPass.refl inv).same ((SameSlots.marshal h).trans ((SameSlots.add _ _).trans ⟨rfl,rfl⟩))⟩
  | ret =>
    intro x a post names _ _ _ inv emit
    rw [lower] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    split at emit
    · cases emit
    · rename_i h; cases emit
      exact ⟨_,(CursorPass.refl inv).same ⟨(SameSlots.marshal h).reps,(SameSlots.marshal h).next⟩⟩
  | exit | trap =>
    intro x a post names _ _ _ inv emit
    rw [lower] at emit
    cases emit
    exact ⟨_,(CursorPass.refl inv).same ⟨rfl,rfl⟩⟩
end CursorPass
end StaticFlow

section ArmContext
namespace CursorPass
open Verify SoundnessControl.Checkpoint SoundnessBranch
variable {x z : Ctx} {ps : ValPorts} {b : Verify.Arm}

theorem putValues (blank : Blank x.vs ps) :
    let y := ps.foldl putV x
    y.vs.size = x.vs.size ∧ y.joins = x.joins ∧ y.loop = x.loop ∧
    (∀ i ∈ ps, y.val i.1 = some i.2) ∧
    (∀ i, i ∉ ps.map Prod.fst → y.val i = x.val i) ∧
    ∀ i v, y.val i = some v → i ∈ ps.map Prod.fst ∨ x.val i = some v := by
  induction ps generalizing x with
  | nil => exact ⟨rfl,rfl,rfl,(fun _ m => nomatch m),fun _ _ => rfl,fun _ _ h => .inr h⟩
  | cons p ps ih =>
    obtain ⟨k,v⟩ := p
    let u := putV x (k,v)
    obtain ⟨sz,js,lp,ty,keep,dom⟩ := ih (x := u) blank.tail
    have same : u.val k = some v := by
      rw [Ctx.val,show u.vs = x.vs.setIfInBounds k (some v) from rfl,Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds,ite_eq_left rfl,
        ite_eq_left (Array.getElem?_eq_some_iff.mp (blank.2 k (.head _))).1]
      rfl
    have diff {j} (ne : j ≠ k) : u.val j = x.val j := by
      rw [Ctx.val,show u.vs = x.vs.setIfInBounds k (some v) from rfl,Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds,ite_eq_right ne.symm,Ctx.val,Array.getD_eq_getD_getElem?]
    refine ⟨sz.trans Array.size_setIfInBounds,js,lp,?_,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨(keep k (List.nodup_cons.mp blank.1).1).trans same,ty⟩
    · intro i miss
      rw [List.map_cons,List.mem_cons,not_or] at miss
      exact (keep i miss.2).trans (diff miss.1)
    · intro i t get
      rcases dom i t get with m|h
      · exact .inl (.tail _ m)
      cases Nat.decEq i k with
      | isTrue eq => subst i; exact .inl (.head _)
      | isFalse ne => exact .inr ((diff ne).symm.trans h)

structure ArmContext (env : Env) (f : Func) (tab : FuncTypes)
    (x : Ctx) (b : Verify.Arm) (e : Expr) (z : Ctx) : Prop where
  trace : CheckedExpr env f tab z e
  check : ∃ stop, verifyExpr env f z e = some stop
  joins : z.joins = x.joins
  loop : z.loop = x.loop
  size : x.vs.size ≤ z.vs.size
  nd : (b.vs.map Prod.fst).Nodup
  low : ∀ i ∈ b.vs.map Prod.fst, x.vs.size ≤ i
  typed : ∀ p ∈ b.vs, tab.toRaw.valTy p.1 = some p.2
  domain : ∀ i, (∃ v, z.val i = some v) ↔ i ∈ b.vs.map Prod.fst ∨ ∃ v, x.val i = some v

theorem reserved {ls : List Verify.Arm}
    (run : ls.foldlM Verify.reserve x = some z) :
    ∀ a ∈ ls, a.shared = false → ∀ i ∈ a.vs.map Prod.fst, x.vs.size ≤ i := by
  induction ls generalizing x with
  | nil => exact fun _ m => nomatch m
  | cons hd tl ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,hdOk,tail⟩ := option_bind_some run
    intro a m plain i hit
    cases m with
    | tail _ m => exact Nat.le_trans (reserve_inv hdOk).1.vs (ih tail _ m plain i hit)
    | head =>
      rw [Verify.reserve,plain,ite_eq_right (by decide)] at hdOk
      obtain ⟨_,_,hdOk⟩ := option_bind_some hdOk
      obtain ⟨_,vs,_⟩ := option_bind_some hdOk
      exact (LambekSpec.SoundnessControl.Checkpoint.reserveBlank vs).2.1 i hit

end CursorPass
end ArmContext

namespace CursorPass
open Verify SoundnessControl.Checkpoint SoundnessBranch
variable {x z : Ctx} {ps : ValPorts} {b : Verify.Arm} {env : Env} {tab : FuncTypes}
  {f : Func} {es : List Expr} {c : NarrowCond} {ls : List Verify.Arm}

theorem fstMember {i : VReg} (m : i ∈ ps.map Prod.fst) : ∃ t, (i,t) ∈ ps := by
  induction ps with
  | nil => cases m
  | cons p ps ih =>
    cases p
    cases m with
    | head => exact ⟨_,.head _⟩
    | tail _ m =>
      obtain ⟨_,hit⟩ := ih m
      exact ⟨_,.tail _ hit⟩

theorem moved {ks : List Nat}
    (run : ks.foldlM (fun (t : Ctx) i => do return (← t.take i).2) x = some z) :
    z.vs = x.vs ∧ z.joins = x.joins ∧ z.loop = x.loop := by
  induction ks generalizing x with
  | nil => cases run; exact ⟨rfl,rfl,rfl⟩
  | cons hd tl ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,first,tail⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,taken,first⟩ := option_bind_some first
    obtain ⟨_,_,taken⟩ := option_bind_some taken
    cases taken
    cases first
    have rest := ih tail
    exact rest

theorem installed {cs : CapPorts} (x : Ctx) :
    let y := cs.foldl putC x
    y.vs = x.vs ∧ y.joins = x.joins ∧ y.loop = x.loop := by
  induction cs generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p _ ih => exact ih (putC x p)

theorem contextAt {y k} (tr : CheckedExpr env f tab x (.branch c es))
    (nar : narrow env x es.length c = some (y,ls))
    (hit : listGet ls k = some b) :
    ∃ e z, listGet es k = some e ∧ ArmContext env f tab y b e z := by
  obtain ⟨u,v,e,pick,sel⟩ := selected tr nar hit
  obtain ⟨_,_,_,run,_,rs,_,_⟩ := tr.branch_inv
  cases run.symm.trans nar
  obtain ⟨d,m,no,vs,_⟩ := LambekSpec.SoundnessControl.Checkpoint.narrowCopies nar b
    (List.mem_of_getElem? ((Verify.listGet_eq ..).symm.trans hit))
  have lo : ∀ i ∈ b.vs.map Prod.fst, y.vs.size ≤ i := by
    rw [vs]; exact reserved rs _ m no
  have act := sel.edge
  obtain ⟨ns,_,act⟩ := option_bind_some act
  obtain ⟨w,mv,act⟩ := option_bind_some act
  obtain ⟨same,js,lp⟩ := moved mv
  change w.vs = u.vs at same
  change w.joins = u.joins at js
  change w.loop = u.loop at lp
  have blank : Blank w.vs b.vs := by rw [same]; exact sel.space.1
  obtain ⟨sz,js',lp',typed,_,dom⟩ := putValues blank
  have old := sel.arrays
  have scope := sel.scope
  cases act
  obtain ⟨last,j,l⟩ := installed (cs := b.cs) (b.vs.foldl putV w)
  have read (i) : w.val i = y.val i := by rw [Ctx.val,same]; exact old.vals i
  have ty (p) (m : p ∈ b.vs) :
      (b.cs.foldl putC (b.vs.foldl putV w)).val p.1 = some p.2 := by
    rw [Ctx.val,last]; exact typed p m
  refine ⟨_,_,pick,sel.trace,sel.check,
    j.trans (js'.trans (js.trans (congrArg Verify.Scope.joins scope))),
    l.trans (lp'.trans (lp.trans (congrArg Verify.Scope.loop scope))),
    ?_,blank.1,lo,fun p m => agree sel.trace.agrees _ _ (ty p m),?_⟩
  · change y.vs.size ≤ (b.cs.foldl putC (b.vs.foldl putV w)).vs.size
    rw [last,sz,same]
    exact old.vs
  · intro i
    change (∃ t, (b.cs.foldl putC (b.vs.foldl putV w)).val i = some t) ↔ _
    constructor
    · rintro ⟨t,h⟩
      rw [Ctx.val,last] at h
      exact (dom i t h).imp id (fun r => ⟨t,(read i).symm.trans r⟩)
    · rintro (m|⟨t,h⟩)
      · obtain ⟨v,m⟩ := fstMember m
        exact ⟨_,ty _ m⟩
      · have lt : i < y.vs.size := by
          unfold Ctx.val Array.getD at h
          split at h
          · assumption
          · cases h
        have miss : i ∉ b.vs.map Prod.fst := fun m => Nat.not_le_of_lt lt (lo i m)
        refine ⟨t,?_⟩
        rw [Ctx.val,last]
        exact ((putValues blank).2.2.2.2.1 i miss).trans ((read i).trans h)
end CursorPass

namespace CursorPass
open Verify

variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem lengths {x} (tr : CheckedArms env f tab x es ls) : es.length = ls.length := by
  induction es generalizing x ls with
  | nil => cases tr; rfl
  | cons _ _ ih =>
    cases tr
    rename_i rest
    exact congrArg Nat.succ (ih rest)

theorem corresponding {k e}
    (tr : CheckedExpr env f tab x (.branch c es))
    (nar : narrow env x es.length c = some (y,ls))
    (pick : listGet es k = some e) :
    ∃ b z, listGet ls k = some b ∧ ArmContext env f tab y b e z := by
  obtain ⟨_,_,_,ok,_,_,_,arms⟩ := tr.branch_inv
  cases ok.symm.trans nar
  have lt : k < ls.length := by
    rw [← lengths arms]
    rw [listGet_eq] at pick
    exact (List.getElem?_eq_some_iff.mp pick).1
  obtain ⟨z,e',get,ctx⟩ := contextAt tr nar ((listGet_eq _ _).trans (List.getElem?_eq_getElem lt))
  cases get.symm.trans pick
  exact ⟨_,_,(listGet_eq _ _).trans (List.getElem?_eq_getElem lt),ctx⟩

/-- An arm can be entered after any already emitted prefix that respects
the current verifier scope and the representations created by the test. -/
def Entries (prog : Prog) (tab : FuncTypes) (x y : Ctx) (ls : List Verify.Arm)
    (c : NarrowCond) (out : Out) (more : List VReg) :=
  ∀ k b, listGet ls k = some b → ∀ e z, ArmContext env f tab y b e z →
    x.vs.size ≤ z.vs.size ∧
    ∀ pre dst names, CursorPass tab.toRaw x.vs.size out pre more names →
      armEntry prog pre c k = .ok dst →
      ∃ last, CursorPass tab.toRaw x.vs.size pre dst names last ∧ CursorScope z last

def Plan (prog : Prog) (env : Env) (f : Func) (tab : FuncTypes) (x y : Ctx)
    (ls : List Verify.Arm) (c : NarrowCond) (base out : Out) (ssa : List VReg) :=
  ∃ more, CursorPass tab.toRaw x.vs.size base out ssa more ∧
    Entries (env := env) (f := f) prog tab x y ls c out more

def Plans (prog : Prog) (env : Env) (f : Func) (tab : FuncTypes) :=
  ∀ (x y : Ctx) (ls : List Verify.Arm) (c : NarrowCond) (es : List Expr)
      (base out : Out) (ssa : List VReg),
    CheckedExpr env f tab x (.branch c es) → Solo.Safe (.branch c es) →
    narrow env x es.length c = some (y,ls) →
    CursorScope x ssa → SSA tab.toRaw base ssa →
    test prog (base.reserve es.length) base.labels.size es.length c = .ok out →
    Plan prog env f tab x y ls c base out ssa

theorem emitArms {l}
    (tr : CheckedExpr env f tab x (.branch c es)) (safe : Solo.Safe (.branch c es))
    (nar : narrow env x es.length c = some (y,ls))
    (plan : Entries (env := env) (f := f) prog tab x y ls c out more)
    (ih : ∀ e ∈ es, Flow prog env f tab e)
    (as : List Expr) (k : Nat) (sub : ∀ n e, listGet as n = some e → listGet es (k+n) = some e)
    (pass : CursorPass tab.toRaw x.vs.size out a.cursor more ssa)
    (run : lowerArms prog a.ctx a.cursor c l k as = .ok post) :
    ∃ last, CursorPass tab.toRaw x.vs.size out post more last := by
  induction as generalizing a k ssa with
  | nil => rw [lowerArms] at run; cases run; exact ⟨_,pass⟩
  | cons e rest tail =>
    have get := sub 0 e rfl
    obtain ⟨_,z,hit,ct⟩ := corresponding tr nar get
    obtain ⟨le,start⟩ := plan _ _ hit _ _ ct
    have visible := List.mem_of_getElem? ((listGet_eq ..).symm.trans get)
    rw [lowerArms] at run
    dsimp only [Bind.bind,Except.bind] at run
    split at run
    · cases run
    · rename_i dst entry
      have pre := pass.same (show SameSlots a.cursor (a.cursor.mark (l+k)) from ⟨rfl,rfl⟩)
      obtain ⟨_,hd,scope⟩ := start _ _ _ pre entry
      split at run
      · cases run
      · rename_i mid body
        obtain ⟨_,after⟩ := ih e visible z (a.withScope a.ctx dst) mid _ ct.trace
          (((Solo.branchSafe) safe).2 _ _ get) scope hd.inv body
        refine tail (a := a.withScope a.ctx mid) (k := k+1) ?_
          ((pre.trans hd (Nat.le_refl _)).trans after le) run
        intro n e h
        rw [Nat.add_assoc,Nat.add_comm 1]
        exact sub (n+1) e h

theorem branches (allPlans : Plans prog env f tab) : BranchFlow prog env f tab := by
  intro c es ih x a post names tr safe scope inv emit
  obtain ⟨y,ls,_,nar,_⟩ := tr.branch_inv
  rw [lower] at emit
  dsimp only [Bind.bind,Except.bind] at emit
  split at emit
  · cases emit
  · split at emit
    · cases emit
    · rename_i out testOk
      obtain ⟨more,hd,plan⟩ := allPlans _ _ _ _ _ _ _ _ tr safe nar scope inv testOk
      obtain ⟨_,endOk⟩ := emitArms (a := a.withScope a.ctx out) tr safe nar plan ih es 0
        (by intro n e h; rw [Nat.zero_add]; exact h) (CursorPass.refl hd.inv) emit
      exact ⟨_,hd.trans endOk (Nat.le_refl _)⟩
end CursorPass

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}
  {ps : ValPorts}

theorem armAt {k b}
    (tr : CheckedExpr env f tab x (.branch c es))
    (nar : narrow env x es.length c = some (y,ls))
    (pick : listGet ls k = some b) :
    (b.vs.map Prod.fst).Nodup ∧ (∀ i ∈ b.vs.map Prod.fst, y.vs.size ≤ i) ∧
      ∀ p ∈ b.vs, tab.toRaw.valTy p.1 = some p.2 := by
  obtain ⟨_,_,_,ctx⟩ := contextAt tr nar pick
  exact ⟨ctx.nd,ctx.low,ctx.typed⟩

def Idle (prog : Prog) (c : NarrowCond) :=
  ∀ (k : Nat) (o : Out), armEntry prog o c k = .ok o

theorem prepared (scope : CursorScope x ssa) (idle : Idle prog c)
    (pass : CursorPass tab.toRaw x.vs.size base out ssa more)
    (all : ∀ k b, listGet ls k = some b → ∀ i ∈ b.vs.map Prod.fst, i ∈ more) :
    Plan prog env f tab x x ls c base out ssa := by
  refine ⟨more,pass,?_⟩
  intro k b hit e z ctx
  refine ⟨ctx.size,?_⟩
  intro pre dst names previous entry
  cases (idle k pre).symm.trans entry
  refine ⟨_,CursorPass.refl previous.inv,?_⟩
  intro i t get
  apply previous.includes
  rcases (ctx.domain i).mp ⟨_,get⟩ with arm|⟨_,prior⟩
  · exact all _ _ hit _ arm
  · exact pass.includes _ (scope _ _ prior)

theorem binary (scope : CursorScope x ssa) (idle : Idle prog c)
    (pass : CursorPass tab.toRaw x.vs.size base out ssa more)
    (all : ∀ i ∈ ps.map Prod.fst, i ∈ more) :
    Plan prog env f tab x x [{vs := ps},{}] c base out ssa := by
  apply prepared scope idle pass
  intro k b hit
  cases k with
  | zero => cases hit; exact all
  | succ k =>
    cases k <;> cases hit
    exact fun _ m => nomatch m

theorem one {i t} (scope : CursorScope x ssa) (idle : Idle prog c)
    (pass : CursorPass tab.toRaw x.vs.size base out ssa (i::ssa)) :
    Plan prog env f tab x x [{vs := [(i,t)]},{}] c base out ssa := by
  refine binary scope idle pass ?_
  intro j hit
  cases List.mem_singleton.mp hit
  exact .head _

theorem nz {i d}
    (tr : CheckedExpr env f tab x (.branch (.brNz i d) es))
    (nar : narrow env x es.length (.brNz i d) = some (y,ls))
    (scope : CursorScope x ssa) (inv : SSA tab.toRaw base ssa)
    (run : test prog (base.reserve es.length) base.labels.size es.length (.brNz i d) = .ok out) :
    Plan prog env f tab x y ls (.brNz i d) base out ssa := by
  have original := nar
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  obtain ⟨_,rep⟩ := inv.rep (scope _ _ read) (agree tr.agrees _ _ read)
  unfold test at run
  dsimp only at run
  split at run
  · rw [binaryTest,show (base.reserve es.length).rep i = base.rep i from rfl,rep] at run
    cases t <;> try contradiction
    case bits b =>
                      cases b <;> try contradiction
                      obtain ⟨_,_,nar⟩ := option_bind_some nar
                      cases nar
                      cases run
                      obtain ⟨_,_,typed⟩ := armAt (k := 0) tr original rfl
                      exact one scope (fun _ _ => rfl)
                        (((CursorPass.refl inv).plain (typed _ (.head _)) rfl).same ⟨rfl,rfl⟩)
    cases nar
    cases run
    obtain ⟨_,lo,typed⟩ := armAt (k := 0) tr original rfl
    exact one scope (fun _ _ => rfl)
      (((CursorPass.refl inv).bind (lo _ (.head _)) (typed _ (.head _))).same ⟨rfl,rfl⟩)
  · cases run
end CursorPass

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

def TestPlan (prog : Prog) (env : Env) (f : Func) (tab : FuncTypes) (c : NarrowCond) :=
  ∀ {es : List Expr} {x y ls base out ssa}, CheckedExpr env f tab x (.branch c es) →
    narrow env x es.length c = some (y,ls) →
    CursorScope x ssa → SSA tab.toRaw base ssa →
    test prog (base.reserve es.length) base.labels.size es.length c = .ok out →
    Plan prog env f tab x y ls c base out ssa

theorem singlePlan {i t}
    (tr : CheckedExpr env f tab x (.branch c es))
    (nar : narrow env x es.length c = some (x,[{vs := [(i,t)]},{}]))
    (scope : CursorScope x ssa) (inv : SSA tab.toRaw base ssa) (idle : Idle prog c)
    (same : SameSlots (base.bind i (valRep t)) out ∨
      valRep t = .int .u64 ∧ SameSlots base out) :
    Plan prog env f tab x x [{vs := [(i,t)]},{}] c base out ssa := by
  obtain ⟨_,lo,typed⟩ := armAt (k := 0) tr nar rfl
  rcases same with bound|⟨plain,unchanged⟩
  · exact one scope idle (((CursorPass.refl inv).bind (lo _ (.head _)) (typed _ (.head _))).same bound)
  · exact one scope idle (((CursorPass.refl inv).plain (typed _ (.head _)) plain).same unchanged)

theorem compare {i n d} :
    TestPlan prog env f tab (.brLt i n d) ∧ TestPlan prog env f tab (.brLe i n d) := by
  constructor
  all_goals
    intro es x y ls base out ssa tr nar scope inv run
    have orig := nar
    obtain ⟨t,_,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    unfold test at run
    dsimp only at run
    split at run <;> cases run
    exact singlePlan tr orig scope inv (fun _ _ => rfl) (.inr ⟨rfl,rfl,rfl⟩)

theorem adj {i n j d} : TestPlan prog env f tab (.brAdj i n j d) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  iterate 2
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty own l h
    cases own <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  unfold test at run
  dsimp only at run
  split at run <;> cases run
  exact singlePlan tr orig scope inv (fun _ _ => rfl) (.inl ⟨rfl,rfl⟩)

theorem align {i n d} : TestPlan prog env f tab (.brAligned i n d) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  cases t <;> try contradiction
  rename_i ty own l h
  cases own <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  unfold test at run
  dsimp only at run
  split at run
  · rw [binaryTest,alignment] at run
    split at run <;> cases run
    exact singlePlan tr orig scope inv (fun _ _ => rfl) (.inl ⟨rfl,rfl⟩)
  · cases run

theorem divide {i n d} : TestPlan prog env f tab (.brDivLen i n d) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  cases t <;> try contradiction
  rename_i stride l h
  cases stride <;> try contradiction
  rename_i stride
  cases stride <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  unfold test at run
  dsimp only at run
  split at run
  · rw [binaryTest,divideLen] at run
    split at run <;> cases run
    exact singlePlan tr orig scope inv (fun _ _ => rfl) (.inl ⟨rfl,rfl⟩)
  · cases run
end CursorPass

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem takeBytes {i k m one tail} : TestPlan prog env f tab (.brTakeBytes i k m one tail) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  cases t <;> try contradiction
  rename_i stride l h
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨_,low,ty⟩ := armAt (k := 0) tr orig rfl
  have hd := (CursorPass.refl inv).bind (low _ (.head _)) (ty _ (.head _))
  have last := hd.bind (low _ (.tail _ (.head _))) (ty _ (.tail _ (.head _)))
  refine prepared scope (fun _ _ => rfl) (last.same ?_) ?_
  · dsimp only [test] at run
    split at run
    · rw [binaryTest] at run
      split at run <;> cases run
      · exact ⟨rfl,rfl⟩
      · unfold takeCompare takeSubtract
        split <;> exact ⟨rfl,rfl⟩
    · cases run
  intro idx b hit j mem
  cases idx with
  | zero =>
    cases hit
    change j ∈ [one,tail] at mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact .tail _ (.head _)
    · cases List.mem_singleton.mp m; exact .head _
  | succ idx => cases idx <;> cases hit; cases mem

theorem uncons {i m eq one tail} : TestPlan prog env f tab (.brUnconsLen i m eq one tail) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  cases t <;> try contradiction
  cases nar
  obtain ⟨_,l0,t0⟩ := armAt (k := 0) tr orig rfl
  obtain ⟨_,l1,t1⟩ := armAt (k := 1) tr orig rfl
  have hd := (CursorPass.refl inv).bind (l0 _ (.head _)) (t0 _ (.head _))
  have mid := hd.bind (l1 _ (.head _)) (t1 _ (.head _))
  have last := mid.bind (l1 _ (.tail _ (.head _))) (t1 _ (.tail _ (.head _)))
  unfold test at run
  dsimp only at run
  split at run <;> cases run
  refine prepared scope (fun _ _ => rfl) (last.same ⟨rfl,rfl⟩) ?_
  intro k b hit j mem
  cases k with
  | zero =>
    cases hit
    cases List.mem_singleton.mp mem
    exact .tail _ (.tail _ (.head _))
  | succ k =>
    cases k <;> cases hit
    change j ∈ [one,tail] at mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact .tail _ (.head _)
    · cases List.mem_singleton.mp m; exact .head _

theorem alloc {size ar al cell lo hi len ptr proof mem cap} :
    TestPlan prog env f tab (.brAllocCell size ar al cell lo hi len ptr proof mem cap) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨_,low,ty⟩ := armAt (k := 0) tr orig rfl
  have hd := (CursorPass.refl inv).bind (low _ (.tail _ (.tail _ (.head _))))
    (ty _ (.tail _ (.tail _ (.head _))))
  have mid := hd.bind (low _ (.tail _ (.head _))) (ty _ (.tail _ (.head _)))
  have last := mid.bind (low _ (.head _)) (ty _ (.head _))
  unfold test at run
  dsimp only at run
  split at run
  · rw [binaryTest] at run
    split at run <;> cases run
    all_goals
      refine prepared scope (fun _ _ => rfl) (last.same ⟨rfl,rfl⟩) ?_
      intro k b hit
      cases k with
      | zero =>
        cases hit
        intro j m
        change j ∈ [len,ptr,proof] ++ ssa
        exact List.mem_append.mpr (.inl m)
      | succ k =>
        cases k <;> cases hit
        exact fun _ m => nomatch m
  · cases run

theorem castSlots {t i j d n l}
    (run : binaryTest prog base l (.brPoolCastPod t i j d n) = .ok out) :
    SameSlots ((base.bind d (.ptr (layoutTy t))).bind n .len) out := by
  rw [binaryTest] at run
  split at run
  · split at run
    · dsimp only [Bind.bind,Except.bind] at run
      split at run
      · refine (Lane.sameBind (SameSlots.alias (i := i)) n .len).trans ?_
        rw [divideLen] at run
        split at run <;> cases run
        exact ⟨rfl,rfl⟩
      split at run
      · cases run
      · rename_i u ok
        have first : SameSlots base u := by
          unfold alignment at ok
          split at ok <;> cases ok
          exact ⟨rfl,rfl⟩
        have mark : SameSlots base (u.patch (.cond .ne (l+1))) := ⟨first.reps,first.next⟩
        have alias := (Lane.sameBind mark d (.ptr (layoutTy t))).trans (SameSlots.alias (i := i))
        refine (Lane.sameBind alias n .len).trans ?_
        rw [divideLen] at run
        split at run <;> cases run
        exact ⟨rfl,rfl⟩
    · cases run
  · cases run

theorem cast {t i j d n} : TestPlan prog env f tab (.brPoolCastPod t i j d n) := by
  intro es x y ls base out ssa tr nar scope inv run
  have orig := nar
  obtain ⟨v,read,nar⟩ := option_bind_some nar
  cases v <;> try contradiction
  rename_i ty own l h
  cases own <;> try contradiction
  iterate 2 obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨_,low,ty⟩ := armAt (k := 0) tr orig rfl
  have hd := ((CursorPass.refl inv).same
    (show SameSlots base (base.reserve es.length) from ⟨rfl,rfl⟩)).bind (low _ (.head _)) (ty _ (.head _))
  have last := hd.bind (low _ (.tail _ (.head _))) (ty _ (.tail _ (.head _)))
  refine binary scope (fun _ _ => rfl) (last.same ?_) ?_
  · unfold test at run
    dsimp only at run
    split at run
    · exact castSlots run
    · cases run
  · intro j hit
    change j ∈ [d,n] at hit
    rcases List.mem_cons.mp hit with rfl|h
    · exact .tail _ (.head _)
    · cases List.mem_singleton.mp h; exact .head _
end CursorPass

section DispatchPlan
namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}
  {l n i : Nat}

theorem dispatchSlots (ok : dispatch base l n = .ok out) : SameSlots base out := by
  unfold dispatch at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩

theorem matchSlots {tid} (ok : matchTest prog base l n tid i = .ok out) :
    SameSlots base out := by
  unfold matchTest at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact ⟨rfl,rfl⟩
      · have h := dispatchSlots ok
        exact ⟨h.reps,h.next⟩
      · split at ok <;> cases ok; exact ⟨rfl,rfl⟩
    · cases ok

theorem packSlots {pid tag args} (ok : packTest prog base l n pid tag args = .ok out) :
    SameSlots base out := by
  unfold packTest at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact ⟨rfl,rfl⟩
      · split at ok
        · have h := dispatchSlots ok
          exact ⟨h.reps,h.next⟩
        · cases ok
      all_goals
        split at ok
        · split at ok <;> cases ok; exact ⟨rfl,rfl⟩
        · cases ok
    · cases ok

theorem switchPlan {k} : TestPlan prog env f tab (.brSwitch i k) := by
  intro es x y ls base out ssa _ nar scope inv run
  obtain ⟨v,read,nar⟩ := option_bind_some nar
  cases v <;> try contradiction
  rename_i b
  cases b <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  rw [test] at run
  split at run
  · have h := dispatchSlots run
    have same : SameSlots base out := ⟨h.reps,h.next⟩
    refine prepared scope (fun _ _ => rfl) ((CursorPass.refl inv).same same) ?_
    intro j b hit
    have m := List.mem_of_getElem? ((listGet_eq ..).symm.trans hit)
    have eq : b = {} := (List.mem_replicate.mp m).2
    subst b
    exact fun _ m => nomatch m
  · cases run
end CursorPass
end DispatchPlan

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem splitSlots {i j len a b pre one high rem k}
    (entry : armEntry prog base (.brLtIdx i j len a b pre one high rem) k = .ok out)
    (ne : pre ≠ one) :
    SameSlots (((base.bind pre .len).bind one .erased).bind high .len) out := by
  rw [armEntry] at entry
  rw [VerifiedSite.swapScalar base ne .len .erased
    (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
  dsimp only at entry
  split at entry <;> cases entry <;> exact ⟨rfl,rfl⟩

theorem indexPlan {i j len a b pre one high rem} :
    TestPlan prog env f tab (.brLtIdx i j len a b pre one high rem) := by
  intro es x y ls base out ssa tr nar scope inv run
  have original := nar
  obtain ⟨_,_,_,check,agreeY,_⟩ := tr.branch_inv
  cases check.symm.trans nar
  obtain ⟨v,read,nar⟩ := option_bind_some nar
  cases v <;> try contradiction
  rename_i stride l h
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨u,fr,nar⟩ := option_bind_some nar
  obtain ⟨w,bind,nar⟩ := option_bind_some nar
  cases nar
  let mid := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar
    then {u with stackPos := a :: b :: u.stackPos} else u
  have vs : mid.vs = x.vs := by
    have eq := congrArg Ctx.vs (Ctx.fresh_inv fr).2.2
    unfold mid; split <;> exact eq
  have before : x.vs.size ≤ y.vs.size := by
    have eq := (Ctx.bindVs_inv bind).2.1
    change y.vs.size = mid.vs.size + _ at eq
    rw [eq,vs]
    exact Nat.le_add_right _ _
  obtain ⟨_,live,sub⟩ := scope.domain (agree tr.agrees)
  have cur : LiveScope mid tab.toRaw _ := live.rebase (by intro j; rw [Ctx.val,vs]; rfl)
  obtain ⟨_,_,fold⟩ := option_bind_some bind
  obtain ⟨next,nd,lo,ty,_⟩ := cur.valFold fold (agree agreeY)
  have visible := scopePorts next sub
  rw [vs] at lo
  have ne : pre ≠ one := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
  rw [test] at run
  split at run <;> cases run
  refine ⟨ssa,(CursorPass.refl inv).same ⟨rfl,rfl⟩,?_⟩
  intro k arm hit e z ctx
  refine ⟨Nat.le_trans before ctx.size,?_⟩
  intro src dst names pass entry
  have bind := (CursorPass.refl pass.inv).ports lo ty
  have last := bind.same (splitSlots entry ne)
  have old : CursorScope y (high::one::pre::names) := by
    intro i v h
    rcases List.mem_append.mp (visible i v h) with m|m
    · change i ∈ [high,one,pre] ++ names
      exact List.mem_append.mpr (.inl m)
    · exact .tail _ (.tail _ (.tail _ (pass.includes _ m)))
  have add {t} (ht : tab.toRaw.valTy rem = some t) (kind : valRep t = .int .u64)
      (armOnly : ∀ i ∈ arm.vs.map Prod.fst, i = rem) :
      ∃ s, CursorPass tab.toRaw x.vs.size src dst names s ∧ CursorScope z s := by
    refine ⟨_,last.plain ht kind,?_⟩
    intro i v h
    rcases (ctx.domain i).mp ⟨_,h⟩ with m|⟨v,known⟩
    · exact List.mem_cons.mpr (.inl (armOnly i m))
    · exact .tail _ (old _ _ known)
  cases k with
  | zero =>
    cases hit
    exact add (ctx.typed _ (.head _)) rfl (fun _ m => List.mem_singleton.mp m)
  | succ k =>
    cases k with
    | zero =>
      cases hit
      refine ⟨_,last,?_⟩
      intro i v h
      rcases (ctx.domain i).mp ⟨_,h⟩ with m|⟨v,known⟩
      · cases m
      · exact old _ _ known
    | succ k =>
      cases k <;> cases hit
      exact add (ctx.typed _ (.head _)) rfl (fun _ m => List.mem_singleton.mp m)
end CursorPass

namespace CursorPass
open Verify SoundnessMemPack SoundnessBranch
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem projected (scope : CursorScope x ssa) (inv : SSA tab.toRaw base ssa)
    (vs : y.vs = x.vs) (same : SameSlots base out)
    (entry : ∀ k b, listGet ls k = some b →
      ∀ pre dst, armEntry prog pre c k = .ok dst → SameSlots (pre.ports b.vs) dst) :
    Plan prog env f tab x y ls c base out ssa := by
  refine ⟨_,(CursorPass.refl inv).same same,?_⟩
  intro k b hit e z ctx
  have size := ctx.size
  have lo := ctx.low
  rw [vs] at size lo
  refine ⟨size,?_⟩
  intro pre dst names pass run
  have arm := ((CursorPass.refl pass.inv).ports lo ctx.typed).same (entry k b hit _ _ run)
  refine ⟨_,arm,?_⟩
  intro i t read
  rcases (ctx.domain i).mp ⟨_,read⟩ with m|⟨v,h⟩
  · exact List.mem_append.mpr (.inl (List.mem_reverse.mpr m))
  · rw [Ctx.val,vs] at h
    exact arm.includes _ (pass.includes _ (scope _ _ h))

theorem mapAt {α β : Type} {fn : α → Option β} {xs ys k v}
    (run : List.mapM fn xs = some ys) (get : listGet ys k = some v) :
    ∃ a, xs[k]? = some a ∧ fn a = some v := by
  rw [listGet_eq] at get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨len,each⟩ := mapM_inv run
  rw [len] at lt
  obtain ⟨_,hit,ok⟩ := each k _ (List.getElem?_eq_getElem lt)
  cases hit.symm.trans get
  exact ⟨_,List.getElem?_eq_getElem lt,ok⟩

theorem zipped {α β : Type} {xs : List α} {ys : List β} {k : Nat} {a b}
    (get : (xs.zip ys)[k]? = some (a,b)) : xs[k]? = some a ∧ ys[k]? = some b := by
  induction xs generalizing ys k with
  | nil => cases k <;> cases get
  | cons _ xs ih =>
    cases ys with
    | nil => cases k <;> cases get
    | cons hd tl =>
      cases k
      · cases get; exact ⟨rfl,rfl⟩
      · exact ih get

theorem unpackSlots {pd arm src ps deps po dst k} {spec : OpenPackArmSpec}
    (valid : validArm env pd arm = true)
    (get : pd.arms[k]? = some arm)
    (edge : (Opening.projectArm env arm ps spec.binders deps po >>= fun args =>
      do guard (spec.valDsts.length == args.1.length)
         armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders) =
      some dst)
    (run : SeedX86.unpack pd base k src spec.valDsts spec.zeroWitDsts = .ok out) :
    SameSlots (base.ports dst.vs) out := by
  obtain ⟨⟨vals,zeros,caps⟩,proj,edge⟩ := option_bind_some edge
  obtain ⟨_,gd,bind⟩ := option_bind_some edge
  obtain ⟨_,len,bind⟩ := option_bind_some bind
  cases bind
  have n : spec.valDsts.length = vals.length := Nat.eq_of_beq_eq_true (passedGuard gd)
  have both := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (passedGuard len)).1
  rw [List.length_append,List.length_append,n] at both
  have m := Nat.add_left_cancel both
  obtain ⟨reps,erased⟩ := OpenAccess.projection valid proj
  rw [SeedX86.unpack,get] at run
  dsimp only [Bind.bind,Except.bind] at run
  split at run
  · rename_i h
    cases run
    have le : spec.valDsts.length ≤ src.length := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    dsimp only [Out.ports]
    rw [Pack.zipAppend n,StepPass.foldAppendPure]
    exact StepPass.witnessesSlots (StepPass.aliasSlots (base := base) ⟨rfl,rfl⟩ reps n le) erased m
  · cases run
end CursorPass

namespace CursorPass
open Verify SoundnessMemPack SoundnessBranch
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem openPlan {k ps pv tag slots tok specs}
    (idx : Verify.index prog = some env) (verified : verifyProg prog = .ok ()) :
    TestPlan prog env f tab (.brOpenPack k ps pv tag slots tok specs) := by
  intro es x y ls base out ssa _ nar scope inv testOk
  obtain ⟨pd,get,nar⟩ := option_bind_some nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨⟨deps,o,z⟩,inp,nar⟩ := option_bind_some nar
  obtain ⟨_,map,eq⟩ := option_bind_some nar
  cases eq
  have vs := StepPass.packIn inp
  have same := packSlots (prog := prog) (base := base.reserve es.length) (l := base.labels.size)
    (n := es.length) (pid := k) (tag := tag) (args := slots) testOk
  refine projected scope inv vs ⟨same.reps,same.next⟩ ?_
  intro n b hit pre dst entry
  obtain ⟨⟨arm,s⟩,pair,step⟩ := mapAt map hit
  obtain ⟨ha,hs⟩ := zipped pair
  have valid := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm (List.mem_of_getElem? ha)
  have pdOk := (Verify.index_packs idx k).symm.trans get
  rw [armEntry,hs] at entry
  dsimp only [Bind.bind,Except.bind] at entry
  rw [pack,pdOk] at entry
  refine unpackSlots (spec := s) (ps := ps) (deps := deps) (po := o) valid ha ?_ entry
  cases o with
  | ro => exact step
  | own =>
    dsimp only at step
    obtain ⟨_,ren,step⟩ := option_bind_some step
    unfold Opening.projectArm
    dsimp only
    rw [ren]
    exact step

theorem projectSlots {ps owner l i} {xs : List ((VReg × VReg) × FieldLayout)} {vs}
    (same : SameSlots base out)
    (run : xs.mapM (fun ((u,v),f) => do
      let (a,b) ← fieldVals env ps owner l f
      return [(u,a),(v,b)]) = some vs) :
    SameSlots (base.ports vs.flatten)
      (xs.foldl (fun u ((d,one),f) => SeedX86.project u i d one f) out) := by
  induction xs generalizing base out vs with
  | nil => cases run; exact same
  | cons p xs ih =>
    obtain ⟨⟨d,w⟩,field⟩ := p
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,run⟩ := option_bind_some run
    cases run
    obtain ⟨⟨_,_⟩,get,hd⟩ := option_bind_some hd
    obtain ⟨_,_,get⟩ := option_bind_some get
    cases get
    cases hd
    have ptr := Lane.sameBind same d (.ptr (layoutTy field.ty))
    have step : SameSlots ((base.bind d (.ptr (layoutTy field.ty))).bind w .erased)
        (SeedX86.project out i d w field) :=
      (Lane.sameBind ptr w .erased).trans ⟨rfl,rfl⟩
    rw [List.flatten_cons,List.foldl_cons]
    unfold Out.ports
    rw [StepPass.foldAppendPure]
    dsimp only [List.foldl_cons,List.foldl_nil,valRep,fieldType]
    rw [layoutTy_map]
    exact ih step tl
end CursorPass

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post : Out} {more : List VReg}

theorem matchPlan {tid i one cap specs} (idx : Verify.index prog = some env) :
    TestPlan prog env f tab (.brMatch tid i one cap specs) := by
  intro es x y ls base out ssa _ nar scope inv testOk
  have same := matchSlots (prog := prog) (base := base.reserve es.length) (l := base.labels.size)
    (n := es.length) (tid := tid) (i := i) testOk
  obtain ⟨⟨ty,own,l,h⟩,_,nar⟩ := option_bind_some nar
  cases ty <;> try contradiction
  obtain ⟨cl,get,nar⟩ := option_bind_some nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases own <;> cases specs <;> try contradiction
  · obtain ⟨v,read,nar⟩ := option_bind_some nar
    cases v <;> try contradiction
    obtain ⟨_,use,nar⟩ := option_bind_some nar
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    obtain ⟨_,map,nar⟩ := option_bind_some nar
    cases nar
    have vs := Ctx.take_preserves_vs (Ctx.useC_iff.mp use)
    refine projected scope inv vs ⟨same.reps,same.next⟩ ?_
    intro k b hit pre dst entry
    obtain ⟨⟨_,_⟩,_,edge⟩ := mapAt map hit
    obtain ⟨_,_,bind⟩ := option_bind_some edge
    obtain ⟨_,_,bind⟩ := option_bind_some bind
    cases bind
    cases entry
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,nar⟩ := option_bind_some nar
    obtain ⟨_,map,nar⟩ := option_bind_some nar
    cases nar
    refine projected scope inv rfl ⟨same.reps,same.next⟩ ?_
    intro k b hit pre dst entry
    obtain ⟨⟨ds,arm⟩,pair,edge⟩ := mapAt map hit
    obtain ⟨hd,ha⟩ := zipped pair
    obtain ⟨_,gd,edge⟩ := option_bind_some edge
    obtain ⟨_,fields,edge⟩ := option_bind_some edge
    cases edge
    rw [Verify.index_layouts idx] at get
    rw [armEntry,SeedX86.layout,get] at entry
    dsimp only [Bind.bind,Except.bind] at entry
    rw [ha] at entry
    dsimp only at entry
    rw [hd] at entry
    dsimp only at entry
    split at entry <;> cases entry
    exact projectSlots (i := i) ⟨rfl,rfl⟩ fields
end CursorPass

namespace CursorPass
open Verify
variable {env : Env} {tab : FuncTypes} {f : Func}

theorem plans (idx : Verify.index prog = some env) (verified : verifyProg prog = .ok ()) :
    Plans prog env f tab := by
  intro x y ls c es base out ssa tr safe nar scope inv run
  have use (h : TestPlan prog env f tab c) := h tr nar scope inv run
  cases c with
  | brHasFeat =>
    cases nar
    dsimp only [test] at run
    split at run <;> cases run
    refine prepared scope (fun _ _ => rfl) ((CursorPass.refl inv).same ⟨rfl,rfl⟩) ?_
    intro k b hit
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans hit)
    rcases List.mem_cons.mp mem with rfl | m
    · exact fun _ m => nomatch m
    obtain rfl := List.mem_singleton.mp m
    exact fun _ m => nomatch m
  | brSwitch => exact use switchPlan
  | brNz => exact nz tr nar scope inv run
  | brLt => exact use compare.1
  | brLe => exact use compare.2
  | brAdj => exact use adj
  | brAligned => exact use align
  | brDivLen => exact use divide
  | brTakeBytes => exact use takeBytes
  | brUnconsLen => exact use uncons
  | brAllocCell => exact use alloc
  | brPoolCastPod => exact use cast
  | brLtIdx => exact use indexPlan
  | brMatch => exact use (matchPlan idx)
  | brOpenPack => exact use (openPlan idx verified)
  | brSpawn => cases safe.1

theorem lowerFlow (idx : Verify.index prog = some env) (hw : prog.wordWidth = .w64)
    (verified : verifyProg prog = .ok ()) (closed : prog.externs = []) (e : Expr) :
    Flow prog env f tab e :=
  flow idx hw verified closed (branches (plans idx verified)) e
end CursorPass

section TrackedPaths
namespace Tracked
open Branch
variable {z : StackRegion} {g : RawHeap} {env : RegEnv}
  {dest : Nat → PC} {k : Nat} {cc : CondCode} {c : NarrowCond}
  {arms : List Expr} {val : RawVal} {ok : Bool} {ys : List PhysInstr}
  {x y d : VReg} {v w : UInt64} {xs : List PhysInstr} {u : Out}
  {src : List VReg} {vs : List RawVal} {bs : List UInt8} {off n : Nat}

/-- The exact lowering cursor is needed after a branch. In particular its
register table can include slots allocated by earlier, unexecuted arms. -/
def Pinned (a : SeedSite) (prog : Prog) (r : RawState) (arms : List Expr)
    (k : Nat) (u : Out) :=
  ∀ c, r.expr = .branch c arms → ∃ o pre,
    test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok o ∧
    VerifiedSite.armCursor prog a.ctx o c a.cursor.labels.size 0 arms k = some (pre,u)

structure Target (r : RawState) (a : SeedSite) (prog : Prog) (arms : List Expr)
    (dest : Nat → PC) (k : Nat) (u : Out) (ys : List PhysInstr := []) : Prop
    extends Branch.Arm a prog arms dest k u ys where
  pin : Pinned a prog r arms k u

def Landing (a : SeedSite) (r : RawState) (z : StackRegion) (prog : Prog) (q : PhysProg)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (s : PhysState) (arms : List Expr)
    (test : Option (Nat × RawState)) :=
  ∃ k env g addr u t,
    test = some (k,{r with regs := env,heap := g,nextAddr := addr}) ∧
    Pinned a prog r arms k u ∧ PhysExec q mm rt s (.running t) ∧
    t.pc = (r.funcId,u.code.size) ∧ Untouched s t ∧
    SeedRegs g env t.mem u ∧ StableBlocks r.heap g ∧ SeedHeap g t.mem z

theorem track_arrive {addr} {ps : PrivateSpills}
    (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) m) (code : AtCode q s xs)
    (arm : Target r a prog arms dest k u ys)
    (run : ∀ t : PhysState, t.mem = m → Executes mm rt q t ys {s.mem with privateSpills := ps})
    (regs : SeedRegs g env {s.mem with privateSpills := ps} u)
    (stable : StableBlocks r.heap g) (img : SeedHeap g s.mem z) :
    Landing a r z prog q mm rt s arms (some (k,{r with regs := env,heap := g,nextAddr := addr})) := by
  obtain ⟨t,ex,pos,keep,mem⟩ := route code
  have fid := arm.func.trans b.linked.2.1
  have atT : AtCode q t ys :=
    ⟨a.fn,by rw [pos,fid]; exact b.linked.2.2.1,by rw [pos]; exact arm.entry⟩

  obtain ⟨t',frag⟩ := run t mem atT
  have same : Untouched t t' := by
    refine ⟨?_,frag.sp,frag.bp,frag.callers,frag.trace⟩
    rw [frag.mem,keep.mem]
  exact ⟨_,env,g,addr,u,t',rfl,arm.pin,ex.trans frag.run,
    by rw [frag.pc,pos,fid]; exact congrArg (Prod.mk _) arm.size.symm,
    keep.trans same,by rw [frag.mem]; exact regs,stable,by rw [frag.mem]; exact img.spills _⟩

theorem track_simple {ps : PrivateSpills} (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) {s.mem with privateSpills := ps})
    (code : AtCode q s xs) (arm : Target r a prog arms dest k u)
    (regs : SeedRegs r.heap env {s.mem with privateSpills := ps} u) :
    Landing a r z prog q mm rt s arms (some (k,{r with regs := env})) :=
  track_arrive b route code arm (fun t e => by rw [← e]; exact exec_nil) regs
    (.refl _) b.sim.heap

theorem track_binary {ps : PrivateSpills} (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest (choose ok)) {s.mem with privateSpills := ps})
    (code : AtCode q s xs) (arm : Target r a prog arms dest (choose ok) u)
    (regs : SeedRegs r.heap (if ok then r.regs.insert d val else r.regs)
      {s.mem with privateSpills := ps} u) :
    Landing a r z prog q mm rt s arms (RawMachine.binary r ok d val) := by
  cases ok <;> exact track_simple b route code arm regs

theorem track_sim_brSwitch (b : ControlAt z prog q r s a (.branch (.brSwitch x k) arms))
    (get : RawMachine.word r x = some v) (bound : k < 2^64)
    (code : AtCode q s (.loadPrivateSpill x .rax :: switchCode dest k))
    (arm : Target r a prog arms dest (min v.toNat k) u)
    (regs : SeedRegs r.heap r.regs s.mem u) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brSwitch x k)) := by
  rw [RawMachine.narrow,get]
  exact track_simple (ps := s.mem.privateSpills) b
    (load (read_word b.regs get) (runDispatch bound (v := v) rfl)) code arm regs

theorem track_sim_brNz_word {width}
    (b : ControlAt z prog q r s a (.branch (.brNz x d) arms))
    (get : RawMachine.word r x = some v) (ty : ft.valTy x = some (.bits (.int width)))
    (code : AtCode q s (nzCode dest x (some d)))
    (arm : Target r a prog arms dest (choose (v.toNat != 0)) u)
    (yes : (v.toNat != 0) = true → SlotUpdate a.cursor u d [d])
    (no : (v.toNat != 0) = false → Retains r.regs a.cursor u [d]) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brNz x d)) := by
  rw [RawMachine.narrow,get,ty]
  exact track_binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (nz (read_word b.regs get) (some d)) code arm (speculative b.regs yes no)

theorem track_sim_brNz_len {stride lo hi}
    (b : ControlAt z prog q r s a (.branch (.brNz x d) arms))
    (get : RawMachine.word r x = some v) (ty : ft.valTy x = some (.len stride lo hi))
    (code : AtCode q s (nzCode dest x none))
    (arm : Target r a prog arms dest (choose (v.toNat != 0)) u)
    (yes : (v.toNat != 0) = true → SlotUpdate a.cursor u d [])
    (no : (v.toNat != 0) = false → Retains r.regs a.cursor u) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brNz x d)) := by
  rw [RawMachine.narrow,get,ty]
  exact track_binary (ps := s.mem.privateSpills) (val := .zeroSlot) (d := d) b
    (nz (read_word b.regs get) none) code arm (erased b.regs yes no)

theorem track_sim_brLt (b : ControlAt z prog q r s a (.branch (.brLt x y d) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w) (ne : y ≠ d)
    (code : AtCode q s (compareCode dest x y d .lt))
    (arm : Target r a prog arms dest (choose (decide (v.toNat < w.toNat))) u)
    (yes : decide (v.toNat < w.toNat) = true → SlotUpdate a.cursor u d [d])
    (no : decide (v.toNat < w.toNat) = false → Retains r.regs a.cursor u [d]) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brLt x y d)) := by
  rw [RawMachine.narrow,hx,hy]
  exact track_binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (compare (read_word b.regs hx) (read_word b.regs hy) ne (rfl)) code arm
    (speculative b.regs yes no)

theorem track_sim_brLe (b : ControlAt z prog q r s a (.branch (.brLe x y d) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w) (ne : y ≠ d)
    (code : AtCode q s (compareCode dest x y d .le))
    (arm : Target r a prog arms dest (choose (decide (v.toNat ≤ w.toNat))) u)
    (yes : decide (v.toNat ≤ w.toNat) = true → SlotUpdate a.cursor u d [d])
    (no : decide (v.toNat ≤ w.toNat) = false → Retains r.regs a.cursor u [d]) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brLe x y d)) := by
  rw [RawMachine.narrow,hx,hy]
  exact track_binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (compare (read_word b.regs hx) (read_word b.regs hy) ne (leFlag rfl)) code arm
    (speculative b.regs yes no)

theorem track_sim_brTakeBytes {mid one tail}
    (b : ControlAt z prog q r s a (.branch (.brTakeBytes x k mid one tail) arms))
    (get : RawMachine.word r x = some v)
    (code : AtCode q s (takeCode dest x k tail))
    (yes : k ≤ v.toNat → ∃ start o u, Target r a prog arms dest 0 u ∧
      Retains r.regs a.cursor start ∧ SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail])
    (no : v.toNat < k → ∃ u, Target r a prog arms dest 1 u ∧ Retains r.regs a.cursor u) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brTakeBytes x k mid one tail)) := by
  have route := takeRoute (dest := dest) (tail := tail) (s := s) (q := q) (mm := mm)
    (rt := rt) (k := k) (read_word b.regs get)
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  split
  · rename_i enough
    rw [ite_eq_left enough,ite_eq_left enough] at route
    obtain ⟨_,_,_,site,keep,wit,slot⟩ := yes enough
    exact track_simple (ps := (setSlot s.mem tail (UInt64.ofNat (v.toNat-k))).privateSpills)
      b route code site (((keep.same b.regs).erase wit).word slot _)
  · rename_i short
    rw [ite_eq_right short,ite_eq_right short] at route
    obtain ⟨_,site,keep⟩ := no (Nat.lt_of_not_ge short)
    exact track_simple (ps := s.mem.privateSpills) b route code site (keep.same b.regs)

theorem track_sim_brUnconsLen {mid eq one tail}
    (b : ControlAt z prog q r s a (.branch (.brUnconsLen x mid eq one tail) arms))
    (get : RawMachine.word r x = some v)
    (code : AtCode q s (unconsCode dest x tail))
    (empty : v.toNat = 0 → ∃ u, Target r a prog arms dest 0 u ∧
      ∃ start, Retains r.regs a.cursor start ∧ SlotUpdate start u eq [])
    (more : 0 < v.toNat → ∃ start o u, Target r a prog arms dest 1 u ∧
      Retains r.regs a.cursor start ∧ SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail]) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brUnconsLen x mid eq one tail)) := by
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  cases Nat.decEq v.toNat 0 with
  | isTrue e =>
    obtain ⟨u,site,_,keep,slot⟩ := empty e
    rw [ite_eq_left (show (v.toNat == 0) = true from Nat.beq_eq.mpr e)]
    refine track_simple (ps := s.mem.privateSpills) b ?_ code site ((keep.same b.regs).erase slot)
    apply load (read_word b.regs get)
    apply imm (v := v) rfl
    intro f hf
    exact taken rfl ((zeroFlag hf).trans (Nat.beq_eq.mpr e))
  | isFalse ne =>
    have pos := Nat.pos_of_ne_zero ne
    obtain ⟨_,o,u,site,keep,wit,slot⟩ := more pos
    rw [ite_eq_right (show ¬(v.toNat == 0) = true from mt Nat.beq_eq.mp ne)]
    let pred := UInt64.ofNat (v.toNat-1)
    refine track_simple (ps := (setSlot s.mem tail pred).privateSpills) b ?_ code site
      (((keep.same b.regs).erase wit).word slot pred)
    apply load (read_word b.regs get)
    apply imm (v := v) rfl
    intro f hf
    apply fall rfl ((zeroFlag hf).trans (Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp ne)))
    have dec : addDisp v.toNat (-1) = pred := by
      change UInt64.ofNat (v.toNat + 2^64 - ((0+1)%2^64)) = _
      rw [Nat.mod_eq_of_lt (show 0+1 < 2^64 by decide),Nat.add_comm,Nat.add_sub_assoc pos,
        LambekBackend.SeedX86.pow2_64_eq_size,← UInt64.ofNat_mod_size,Nat.add_mod_left,UInt64.ofNat_mod_size]
    exact Route.pre (fun h => .next (by unfold stepPhys; rw [h,← dec]; rfl) (.refl _))
      (Untouched.setGpr _ (reg := .rax) (v := pred) (by decide) (by decide)) rfl (save jump)

theorem track_sim_brAdj {len l i j block}
    (b : ControlAt z prog q r s a (.branch (.brAdj x len y d) arms))
    (hx : RawMachine.ptr r x = some (l,i)) (hy : RawMachine.ptr r y = some (l,j))
    (hn : RawMachine.word r len = some v) (get : r.heap.getBlock l = some block)
    (left : block.baseAddr+i+v.toNat < 2^64) (right : block.baseAddr+j < 2^64)
    (code : AtCode q s (adjCode dest x len y))
    (arm : Target r a prog arms dest (choose (i+v.toNat == j)) u)
    (yes : (i+v.toNat == j) = true → SlotUpdate a.cursor u d [])
    (no : (i+v.toNat == j) = false → Retains r.regs a.cursor u) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brAdj x len y d)) := by
  rw [RawMachine.narrow,hx,hy,hn]
  dsimp only [bind,Option.bind]
  rw [nat_beq_self,Bool.true_and]
  refine track_binary (ps := s.mem.privateSpills) b ?_ code arm (erased b.regs yes no)
  unfold adjCode
  apply load (read_ptr b.regs hx get)
  refine load (v := v) ?_ ?_
  · exact read_word b.regs hn
  apply add (v := UInt64.ofNat (block.baseAddr+i)) (w := v) rfl rfl
  intro t mem sum
  change t.mem = s.mem at mem
  rw [LambekBackend.ofNat_add] at sum
  apply load (v := UInt64.ofNat (block.baseAddr+j)) (by rw [mem]; exact read_ptr b.regs hy get)
  apply cmp (v := UInt64.ofNat (block.baseAddr+i+v.toNat)) (w := UInt64.ofNat (block.baseAddr+j)) (by exact sum) rfl
  intro f hf
  rw [← mem]
  apply decideTwo rfl
  change f.holds .eq = _
  rw [zeroFlag hf,uint64_toNat_ofNat_lt left,uint64_toNat_ofNat_lt right,Nat.add_assoc,
      Bool.eq_iff_iff,Nat.beq_eq_true_eq,Nat.beq_eq_true_eq]
  exact ⟨Nat.add_left_cancel,congrArg (block.baseAddr + ·)⟩

theorem track_sim_brAligned {al}
    (b : ControlAt z prog q r s a (.branch (.brAligned x al d) arms))
    (get : RawMachine.addrNat r x = some n) (small : n < 2^64)
    (power : al = 2^k) (bound : al < 2^64)
    (code : AtCode q s (alignCode x al ++ two .eq (dest 0) (dest 1)))
    (arm : Target r a prog arms dest (choose (n%al == 0)) u)
    (yes : (n%al == 0) = true → SlotUpdate a.cursor u d [])
    (no : (n%al == 0) = false → Retains r.regs a.cursor u) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brAligned x al d)) := by
  rw [RawMachine.narrow,get]
  refine track_binary (ps := s.mem.privateSpills) (d := d) (val := .zeroSlot)
    b ?_ code arm (erased b.regs yes no)
  apply align (read_addr (v := UInt64.ofNat n) b.regs (by rw [RawMachine.addr,get]; rfl)) power bound
  intro t mem valid test
  rw [uint64_toNat_ofNat_lt small] at test
  change Route _ _ _ _ _ _ s.mem
  rw [← mem]
  exact decideTwo valid test

theorem track_sim_brDivLen {stride}
    (b : ControlAt z prog q r s a (.branch (.brDivLen x stride d) arms))
    (get : RawMachine.word r x = some v) (pos : 0 < stride) (bound : stride < 2^64)
    (code : AtCode q s (divCode dest x stride d))
    (arm : Target r a prog arms dest (choose (v.toNat%stride == 0)) u)
    (yes : (v.toNat%stride == 0) = true → SlotUpdate a.cursor u d [d])
    (no : (v.toNat%stride == 0) = false → Retains r.regs a.cursor u) :
    Landing a r z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brDivLen x stride d)) := by
  rw [RawMachine.narrow,get]
  have route := divide (mm := mm) (q := q) (rt := rt) (d := d) (dest := dest)
    (read_word b.regs get) pos bound
  dsimp only [bind,Option.bind]
  unfold divided at route
  cases e : v.toNat%stride == 0 <;> rw [e] at route arm
  · exact track_simple (ps := s.mem.privateSpills) b route code arm ((no e).same b.regs)
  · exact track_simple (ps := (setSlot s.mem d (UInt64.ofNat (v.toNat/stride))).privateSpills)
      b route code arm (b.regs.word (yes e) _)

theorem track_sim_brPoolCastPod {ty len al stride}
    (b : ControlAt z prog q r s a (.branch (.brPoolCastPod ty x y d len) arms))
    (size : ty.byteSize? .w64 prog.schema = some stride) (alignment : ty.align? .w64 prog.schema = some al)
    (power : al = 2^k) (bound : al < 2^64) (pos : 0 < stride) (fits : stride < 2^64)
    (get : RawMachine.addrNat r x = some n) (small : n < 2^64)
    (hx : r.regs.find? x = some val) (img : WordImage r.heap val (UInt64.ofNat n))
    (hy : RawMachine.word r y = some v) (ne : y ≠ d)
    (code : AtCode q s (castCode dest x y d len al stride))
    (yes : n%al = 0 → v.toNat%stride = 0 → ∃ o u, Target r a prog arms dest 0 u ∧
      SlotUpdate a.cursor o d [d] ∧ SlotUpdate o u len [len])
    (no : n%al ≠ 0 ∨ v.toNat%stride ≠ 0 → ∃ u, Target r a prog arms dest 1 u ∧
      Retains r.regs a.cursor u [d]) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brPoolCastPod ty x y d len)) := by
  let ptr := UInt64.ofNat n
  let m := setSlot s.mem d ptr
  have route := castRoute (dest := dest) (len := len) (s := s) (q := q) (mm := mm) (rt := rt)
    power bound pos fits small (img.read b.regs hx) (read_word b.regs hy) ne
  rw [rawCast b.sim.program.width size alignment get hx hy]
  unfold bne
  cases ea : n%al == 0 <;> rw [ea] at route
  · obtain ⟨u,arm,keep⟩ := no (.inl (fun eq => Bool.noConfusion (ea.symm.trans (Nat.beq_eq.mpr eq))))
    exact track_simple (ps := s.mem.privateSpills) b route code arm (keep.regs b.regs (fun _ _ => rfl))
  · unfold divided at route
    cases ev : v.toNat%stride == 0 <;> rw [ev] at route
    · obtain ⟨u,arm,keep⟩ := no (.inr (fun eq => Bool.noConfusion (ev.symm.trans (Nat.beq_eq.mpr eq))))
      exact track_simple (ps := m.privateSpills) b route code arm (keep.regs b.regs
        (fun _ h => spill_other s.mem (fun e => h (List.mem_singleton.mpr e)) _))
    · obtain ⟨o,u,arm,fst,snd⟩ := yes (Nat.beq_eq.mp ea) (Nat.beq_eq.mp ev)
      exact track_simple (ps := (setSlot m len (UInt64.ofNat (v.toNat/stride))).privateSpills)
        b route code arm ((img.write b.regs fst).word snd _)

theorem track_indexArm {len pre one post rem extra} {size : UInt64}
    (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) s.mem) (code : AtCode q s xs)
    (rx : Read s.mem x v) (ry : Read s.mem y w) (rn : Read s.mem len size)
    (lt : v.toNat < size.toNat) (lt' : extra = true → v.toNat < w.toNat)
    (arm : Target r a prog arms dest k u (idxArm x y len pre post rem extra))
    (layout : ∃ start, Retains r.regs a.cursor start ∧ IndexLayout start u x y len pre one post rem extra) :
    let e := splitEnv r.regs v size pre one post
    Landing a r z prog q mm rt s arms (some (k,{r with regs := (if extra then (e.insert rem (RawMachine.num (w.toNat-v.toNat-1))) else e)})) := by
  obtain ⟨_,keep,layout⟩ := layout
  obtain ⟨ip,np,jp,iq,jq⟩ := layout.fresh
  obtain ⟨t,t',t'',p,o,h,last⟩ := layout.slots
  let m := setSlot (setSlot s.mem pre v) post (UInt64.ofNat (size.toNat-v.toNat-1))
  have start (t : PhysState) (eq : t.mem = s.mem) :
      Executes mm rt q t (copyCode x pre ++ diffCode x len post true) m := by
    refine Executes.thenDo (xs := copyCode x pre) (exec_copy (v := v) (by rw [eq]; exact rx) pre) ?_
    intro z hz
    rw [eq] at hz
    have e := exec_pred (q := q) (mm := mm) (rt := rt) (Read.after rx ip hz)
      (Read.after rn np hz) lt post
    rw [hz] at e
    exact e
  have regs : SeedRegs r.heap (splitEnv r.regs v size pre one post) m t'' :=
    (((keep.same b.regs).word p v).erase o).word h _
  unfold idxArm at arm
  rw [← List.append_assoc] at arm
  cases extra
  · change t'' = u at last
    subst t''
    rw [ite_eq_right (by decide : ¬ false = true),List.append_nil] at arm
    exact track_arrive (ps := m.privateSpills) b route code arm start regs (.refl _) b.sim.heap
  · refine track_arrive (ps := (setSlot m rem (UInt64.ofNat (w.toNat-v.toNat-1))).privateSpills)
      b route code arm ?_ (regs.word last _) (.refl _) b.sim.heap
    intro z eq
    refine (start z eq).thenDo ?_
    intro z' hz
    have ri : Read m x v := (spill_other _ iq _).trans ((spill_other _ ip _).trans rx)
    have rj : Read m y w := (spill_other _ jq _).trans ((spill_other _ jp _).trans ry)
    have e := exec_pred (q := q) (mm := mm) (rt := rt) (s := z')
      (by rw [hz]; exact ri : Read z'.mem x v) (by rw [hz]; exact rj : Read z'.mem y w) (lt' rfl) rem
    rw [hz] at e
    exact e

theorem track_sim_brLtIdx {len pre one post rem p0 p1} {size : UInt64}
    (b : ControlAt z prog q r s a (.branch (.brLtIdx x y len p0 p1 pre one post rem) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (hn : RawMachine.word r len = some size)
    (lx : v.toNat < size.toNat) (ly : w.toNat < size.toNat)
    (code : AtCode q s (idxCode dest x y))
    (site : ∀ i j k extra, (i = x ∧ j = y ∧ k = 0 ∧ extra = true) ∨
      (i = x ∧ j = y ∧ k = 1 ∧ extra = false) ∨ (i = y ∧ j = x ∧ k = 2 ∧ extra = true) →
      ∃ u, Target r a prog arms dest k u (idxArm i j len pre post rem extra) ∧
        ∃ start, Retains r.regs a.cursor start ∧ IndexLayout start u i j len pre one post rem extra) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brLtIdx x y len p0 p1 pre one post rem)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  have rn := read_word b.regs hn
  have route := indexRoute (dest := dest) (mm := mm) (q := q) (rt := rt) rx ry
  unfold order at route
  rw [RawMachine.narrow,hx,hy,hn]
  dsimp only [bind,Option.bind,pure,Pure.pure,RawMachine.splitIndex,RawMachine.bind,RawMachine.bindVals]
  rcases Nat.lt_trichotomy v.toNat w.toNat with lt | eq | gt
  · have ne : (v.toNat == w.toNat) = false := Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (Nat.ne_of_lt lt))
    obtain ⟨_,arm,layout⟩ := site x y 0 true (.inl ⟨rfl,rfl,rfl,rfl⟩)
    rw [ite_eq_left lt] at route
    rw [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt),ne,ite_eq_left lt,
      RawMachine.num,UInt64.ofNat_toNat]
    exact track_indexArm b route code rx ry rn lx (fun _ => lt) arm layout
  · obtain ⟨_,arm,layout⟩ := site x y 1 false (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))
    have same : (v.toNat == w.toNat) = true := Nat.beq_eq.mpr eq
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)),ite_eq_left same] at route
    rw [Nat.min_eq_left (Nat.le_of_eq eq),ite_eq_left same,RawMachine.num,UInt64.ofNat_toNat]
    exact track_indexArm b route code rx ry rn lx (by intro h; cases h) arm layout
  · have ne : (v.toNat == w.toNat) = false :=
      Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (Ne.symm (Nat.ne_of_lt gt)))
    obtain ⟨_,arm,layout⟩ := site y x 2 true (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),ne] at route
    rw [Nat.min_eq_right (Nat.le_of_lt gt),Nat.max_eq_left (Nat.le_of_lt gt),ne,
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),RawMachine.num,UInt64.ofNat_toNat]
    exact track_indexArm b route code ry rx rn ly (fun _ => gt) arm layout

theorem track_sim_brOpenPack {pid pools pv tag tok specs pd spec aux start}
    (b : ControlAt z prog q r s a (.branch (.brOpenPack pid pools pv tag src tok specs) arms))
    (get : prog.packs.lookup? pid = some pd) (test : PackTest r dest src tag pd.disc xs k)
    (code : AtCode q s xs) (hit : listGet specs k = some spec)
    (vals : RawMachine.values r (src.take spec.valDsts.length) = some vs)
    (flat : ∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes)
    (arity : spec.valDsts.length ≤ src.length)
    (fresh : ∀ d ∈ spec.valDsts, d ∉ src.take spec.valDsts.length)
    (keep : Retains r.regs a.cursor start) (slots : WordSlots start spec.valDsts aux) (zero : WitnessSlots aux spec.zeroWitDsts u)
    (arm : Target r a prog arms dest k u (copies (src.take spec.valDsts.length) spec.valDsts)) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brOpenPack pid pools pv tag src tok specs)) := by
  obtain ⟨idx,route⟩ := test.run (q := q) (mm := mm) (rt := rt) b.regs
  obtain ⟨_,read,img⟩ := read_many b.regs vals flat
  obtain ⟨ps,env,eq,ex,regs⟩ := slots.copy (mm := mm) (rt := rt) (q := q) (keep.same b.regs) read img
    (by rw [List.length_take,Nat.min_eq_left arity]) fresh (fun _ _ rs => zero.erase rs)
  rw [List.append_nil] at ex
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  rw [idx]
  dsimp only
  rw [hit]
  dsimp only
  rw [RawMachine.unpack,vals]
  dsimp only [bind,Option.bind,RawMachine.bind]
  rw [eq]
  exact track_arrive b route code arm ex regs (.refl _) b.sim.heap

theorem track_sim_brMatch {tid one cap specs pools owner lo hi cl l block ar fs start}
    (b : ControlAt z prog q r s a (.branch (.brMatch tid x one cap specs) arms))
    (ty : ft.valTy x = some (.ptr (.data tid pools) owner lo hi))
    (schema : prog.schema.lookup? tid = some cl)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (bytes : r.heap.readBytes l (off+(Verify.discRange .w64 cl.disc 0).1)
      (Verify.discRange .w64 cl.disc 0).2 = some bs)
    (len : bs.length = (Verify.discRange .w64 cl.disc 0).2)
    (pick : Conc.discArm .w64 cl.disc bs = some k) (le : k ≤ n) (bound : n < 2^64)
    (hit : listGet cl.arms k = some ar)
    (keep : Retains r.regs a.cursor start) (slots : MatchSlots start u x k ar owner specs fs)
    (code : AtCode q s (discCode dest x n cl.disc))
    (arm : Target r a prog arms dest k u (projects x fs)) :
    Landing a r z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brMatch tid x one cap specs)) := by
  have route := discRoute (mm := mm) (q := q) (rt := rt) (dest := dest)
    b.sim.heap b.regs ptr get bytes len pick le bound
  have raw : RawMachine.matchArm prog ft r tid x specs = some (k,fieldsAt l off r fs) := by
    rw [RawMachine.matchArm,ty,schema,ptr,b.sim.program.width]
    dsimp only [bind,Option.bind,guard]
    rw [nat_beq_self,ite_eq_left rfl]
    dsimp only [pure,Pure.pure]
    rw [bytes]
    dsimp only
    dsimp only [Conc.discArm] at pick
    cases e : cl.disc <;> rw [e] at pick <;> dsimp only at pick ⊢ <;> rw [pick] <;> dsimp only <;> rw [hit]
    all_goals
      cases slots with
      | cell found _ => dsimp only; rw [found]; rfl
      | pool found arity _ =>
        dsimp only
        rw [found]
        dsimp only
        rw [arity,nat_beq_self]; rfl
  have proj : ProjectSlots x start fs u := by
    cases slots with
    | cell _ eq => subst u; exact .nil
    | pool _ _ slots => exact slots
  obtain ⟨env,ps,eq,ex,regs⟩ := proj.run (mm := mm) (rt := rt) (q := q)
    (keep.same b.regs) ⟨block,get,rfl⟩ (read_ptr b.regs ptr get)
  rw [RawMachine.narrow,raw,eq]
  exact track_arrive b route code arm ex regs (.refl _) b.sim.heap

theorem track_sim_brAllocCell {cell lo hi len ptr proof mem base minA ext}
    (b : ControlAt rt.zone prog q r s a
      (.branch (.brAllocCell x y minA cell lo hi len ptr proof mem base) arms))
    (budget : SufficientBudget prog ext lim choice r s a rt.zone)
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (decl : minA < 2^64 → RuntimeDecl q 0 "rt_alloc_aligned")
    (ne : x ≠ ptr) (diff : ptr ≠ len)
    (code : AtCode q s (allocCode dest x y minA ptr len))
    (yes : ∃ o t u, Target r a prog arms dest 0 u ∧ SlotUpdate a.cursor o ptr [ptr] ∧
      SlotUpdate o t len [len] ∧ SlotUpdate t u proof [])
    (no : ∃ u, Target r a prog arms dest 1 u ∧ Retains r.regs a.cursor u) :
    Landing a r rt.zone prog q mm rt s arms (RawMachine.narrow prog ft choice r
      (.brAllocCell x y minA cell lo hi len ptr proof mem base)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  let addr := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)
  obtain ⟨u,site,keep⟩ := no
  have fail (route : Route q mm rt s (allocCode dest x y minA ptr len) (dest 1) s.mem) :=
    track_simple (ps := s.mem.privateSpills) b route code site (keep.same b.regs)
  rw [allocRaw b.sim.program.width hx hy]
  split
  · rename_i lt
    apply fail
    cases Nat.decLt minA (2^64) with
    | isTrue small =>
      apply allocPrefix rx ry small
      exact fun _ _ => ⟨fun _ => ⟨rfl,rfl⟩,fun ge => False.elim (Nat.not_le_of_lt lt ge)⟩
    | isFalse big => rw [allocCode,ite_eq_left (Nat.le_of_not_lt big)]; exact jump
  · rename_i ge
    have le := Nat.le_of_not_lt ge
    have small : minA < 2^64 := Nat.lt_of_le_of_lt le w.toBitVec.isLt
    have outside : ∀ l g, attempt r choice v w = some (l,g) →
        rt.zone.outside addr v.toNat ∧ s.mem.writable addr v.toNat = true := by
      intro l g e
      unfold attempt at e
      split at e
      · rename_i ok
        obtain ⟨succ,pow⟩ := Bool.and_eq_true_iff.mp ok
        exact budget.alloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.expr hx hy succ pow le e
      · cases e
    have inv (f) := allocInvoke (minA := minA) (f := f) b.sim.heap outside
    cases ha : attempt r choice v w with
    | none =>
      apply fail
      apply allocPrefix rx ry small
      intro f _
      refine ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ?_⟩
      have call := inv f
      rw [ha] at call
      apply allocCall (decl small) (by exact budget.aligned) (result := 0) call
      apply imm (v := 0) rfl
      intro flags eq
      exact taken rfl ((zeroFlag eq).trans rfl)
    | some pair =>
      obtain ⟨l,g⟩ := pair
      have ok : r.heap.allocBlock .w64 addr v.toNat w.toNat false = some (l,g) := by
        unfold attempt at ha
        split at ha
        · exact ha
        · cases ha
      have facts : StableBlocks r.heap g ∧ addr ≠ 0 ∧ addr < 2^64 := by
        refine ⟨⟨?_,fun _ blk hit => ⟨_,RawHeap.alloc_preserves ok hit,rfl,rfl,rfl⟩⟩,?_⟩
        · unfold RawHeap.allocBlock at ok; split at ok <;> cases ok; rfl
        · unfold RawHeap.allocBlock at ok
          split at ok
          · rename_i good
            exact ⟨Nat.ne_of_gt good.2.1,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) good.2.2.2.2.1⟩
          · cases ok
      obtain ⟨stable,pos,lt⟩ := facts
      obtain ⟨o,t,u,arm,pSlot,nSlot,wit⟩ := yes
      have reg : RegAddr g l 0 (UInt64.ofNat addr) := ⟨_,(RawHeap.alloc_fresh ok).2.2.2,rfl⟩
      have regs := (((stable.regs (m' := s.mem) b.regs rfl).ptr pSlot reg).word nSlot v).swap diff
      have img := inv {}
      rw [ha] at img
      refine track_arrive (ps := (setSlot (setSlot s.mem ptr (UInt64.ofNat addr)) len v).privateSpills)
        b (allocOk rx ry le ne pos lt (decl small) budget.aligned ?_) code arm
        (fun t e => by have h := exec_nil (s := t) (mm := mm) (rt := rt) (q := q); rw [e] at h; exact h) (regs.erase wit) stable img.1
      intro f
      have call := inv f
      rw [ha] at call
      exact call.2

open VerifiedSite
variable {P : Out → Prop}

theorem selectArm (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt rt.zone prog q r s a (.branch c arms))
    (data : ArmData prog a arms c k xs P) :
    ∃ u, Target r a prog arms (targets a) k u xs ∧ P u := by
  obtain ⟨⟨e,pick⟩,data⟩ := data
  obtain ⟨o,stop,test,lo,pfx,keep⟩ := site.branch
  have g := Grows.test test
  have room := g.labels
  rw [(reserve_spec _ _).1] at room
  have start := (site.start.trans (Grows.reserve _ _)).trans g
  obtain ⟨pre,u,cur,init,mark,entry,post,body⟩ := pickArm lo start site.start.labels room pfx keep pick
  rw [Nat.zero_add] at entry mark
  obtain ⟨code,h⟩ := data _ _ _ test cur init mark entry post
  have span := armCodeSpan (a := a) entry code

  refine ⟨u,⟨Arm.ofSpan b.linked (body.atScope b.linked) pick mark span
    (init.below (initial_below _)) post,?_⟩,h⟩
  intro cond eq
  cases b.expr.symm.trans eq
  exact ⟨o,pre,test,cur⟩

theorem runBranch (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt rt.zone prog q r s a (.branch c arms))
    (budget : SufficientBudget prog noRawExtern lim choice r s a rt.zone)
    (input : NarrowInputs prog q ft r a arms c) :
    Landing a r rt.zone prog q mm rt s arms (RawMachine.narrow prog ft choice r c) := by
  let l := a.cursor.labels.size
  cases c with
  | brHasFeat =>
    obtain ⟨off,data⟩ := input
    obtain ⟨_,arm,keep⟩ := selectArm site b data
    rw [RawMachine.narrow,off]
    exact track_simple (ps := s.mem.privateSpills) b Branch.jump
      (site.tested b featSpan) arm (keep.same b.regs)
  | brSpawn => exact False.elim input
  | brSwitch =>
    obtain ⟨_,get,bound,data⟩ := input
    obtain ⟨_,arm,keep⟩ := selectArm site b data
    exact track_sim_brSwitch b get bound (site.tested b switchSpan) arm (keep.same b.regs)
  | brNz =>
    obtain ⟨_,get,which⟩ := input
    have code := site.tested b nzSpan
    rcases which with ⟨_,ty,rep,data⟩ | ⟨_,_,_,ty,rep,data⟩
    · obtain ⟨_,arm,yes,no⟩ := selectArm site b data
      rw [rep] at code
      exact track_sim_brNz_word b get ty code arm yes no
    · obtain ⟨_,arm,yes,no⟩ := selectArm site b data
      rw [rep] at code
      exact track_sim_brNz_len b get ty code arm yes no
  | brLt x y d | brLe x y d =>
    obtain ⟨_,_,hx,hy,ne,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := selectArm site b data
    first
      | refine track_sim_brLt b hx hy ne (site.tested b ?_) arm yes no
      | refine track_sim_brLe b hx hy ne (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.add _ [.loadPrivateSpill x .rax,.storePrivateSpill d .rax,
      .loadPrivateSpill y .rcx,.cmpReg .rax .rcx]).thenDo (Span.selectTwo (l := l))
  | brTakeBytes =>
    obtain ⟨_,get,yes,no⟩ := input
    refine track_sim_brTakeBytes b get (site.tested b takeSpan) ?_ (fun h => selectArm site b (no h))
    intro enough
    obtain ⟨_,arm,_,_,slots⟩ := selectArm site b (yes enough)
    exact ⟨_,_,_,arm,slots⟩
  | brUnconsLen x _ eq one tail =>
    obtain ⟨_,get,empty,more⟩ := input
    refine track_sim_brUnconsLen b get (site.tested b ?_) (fun h => selectArm site b (empty h)) ?_
    · intro u h
      dsimp only [test] at h
      split at h <;> cases h
      exact (Span.bind _ eq .erased).thenDo ((Span.bind _ one .erased).thenDo
        ((Span.bind _ tail .len).thenDo ((Span.add _ [.loadPrivateSpill x .rax,.cmpImm .rax 0]).thenDo
          ((Span.patch _ (.cond .eq l)).thenDo ((Span.add _
            [.leaDisp .rax .rax (-1),.storePrivateSpill tail .rax]).thenDo (Span.patch _ (.jump (l+1))))))))
    · intro gt
      obtain ⟨_,arm,_,_,slots⟩ := selectArm site b (more gt)
      exact ⟨_,_,_,arm,slots⟩
  | brAdj x len y d =>
    obtain ⟨_,_,_,_,_,hx,hy,hn,get,left,right,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := selectArm site b data
    refine track_sim_brAdj b hx hy hn get left right (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.bind _ d .erased).thenDo ((Span.add _ [.loadPrivateSpill x .rax,
      .loadPrivateSpill len .rcx,.alu .add .u64 .rax .rcx,.loadPrivateSpill y .rcx,
      .cmpReg .rax .rcx]).thenDo (Span.selectTwo (l := l) (cc := .eq)))
  | brAligned _ _ d =>
    obtain ⟨_,_,get,small,power,bound,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := selectArm site b data
    refine track_sim_brAligned b get small power bound (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h
    · dsimp only [binaryTest,Bind.bind,Except.bind] at h
      split at h
      · cases h
      · rename_i align
        cases h
        exact (Span.bind _ d .erased).thenDo
          ((alignSpan align).thenDo (Span.selectTwo (l := l) (cc := .eq)))
    · cases h
  | brDivLen =>
    obtain ⟨_,get,pos,bound,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := selectArm site b data
    refine track_sim_brDivLen b get pos bound (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h
    · dsimp only [binaryTest] at h
      exact divSpan h
    · cases h
  | brPoolCastPod =>
    obtain ⟨_,_,_,_,_,_,sz,al,power,bound,pos,fits,get,small,hx,img,hy,ne,shape,lt,yes,no⟩ := input
    refine track_sim_brPoolCastPod b sz al power bound pos fits get small hx img hy ne
      (site.tested b (castSpan sz al shape lt)) ?_ (fun h => selectArm site b (no h))
    intro ha hs
    obtain ⟨_,arm,_,slots⟩ := selectArm site b (yes ha hs)
    exact ⟨_,_,arm,slots⟩
  | brLtIdx x y _ _ _ _ _ _ _ =>
    obtain ⟨_,_,_,hx,hy,hn,lx,ly,arms⟩ := input
    refine track_sim_brLtIdx b hx hy hn lx ly (site.tested b ?_)
      (fun i j k extra h => selectArm site b (arms i j k extra h))
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.add _ [.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx]).thenDo
      ((Span.patch _ (.cond .lt l)).thenDo
        ((Span.patch _ (.cond .eq (l+1))).thenDo (Span.patch _ (.jump (l+2)))))
  | brAllocCell =>
    obtain ⟨_,_,hx,hy,decl,ne,diff,yes,no⟩ := input
    obtain ⟨_,arm,_,_,slots⟩ := selectArm site b yes
    exact track_sim_brAllocCell b budget hx hy decl ne diff
      (site.tested b (allocSpan b.sim.program.closed)) ⟨_,_,_,arm,slots⟩ (selectArm site b no)
  | brMatch =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ty,schema,ptr,get,bytes,len,pick,le,bound,hit,count,data⟩ := input
    obtain ⟨_,arm,_,keep,slots⟩ := selectArm site b data
    exact track_sim_brMatch b ty schema ptr get bytes len pick le bound hit keep slots (site.tested b (matchSpan schema count)) arm
  | brOpenPack =>
    obtain ⟨_,_,_,_,_,get,test,count,hit,vals,flat,arity,fresh,data⟩ := input
    obtain ⟨_,arm,_,_,keep,slots,zero⟩ := selectArm site b data
    exact track_sim_brOpenPack b get test (site.tested b (packSpan get test count)) hit vals
      flat arity fresh keep slots zero arm

end Tracked
end TrackedPaths

namespace CursorPass
open Verify VerifiedSite
variable {env : Env} {tab : FuncTypes} {f : Func} {es : List Expr} {c : NarrowCond}
  {x y : Ctx} {ls : List Verify.Arm} {base out post pre dst : Out} {more : List VReg}

theorem armPass {l j}
    (tr : CheckedExpr env f tab x (.branch c es)) (safe : Solo.Safe (.branch c es))
    (nar : narrow env x es.length c = some (y,ls))
    (plan : Entries (env := env) (f := f) prog tab x y ls c out more)
    (ih : ∀ e, Flow prog env f tab e) (closed : prog.externs = [])
    (as : List Expr) (k : Nat) (sub : ∀ n e, listGet as n = some e → listGet es (k+n) = some e)
    (pass : CursorPass tab.toRaw x.vs.size out a.cursor more ssa)
    (sep : Separate a.cursor)
    (run : armCursor prog a.ctx a.cursor c l k as j = some (pre,dst)) :
    ∃ b z e names last, listGet ls (k+j) = some b ∧ listGet es (k+j) = some e ∧
      ArmContext env f tab y b e z ∧ CursorScope z last ∧
      CursorPass tab.toRaw x.vs.size out pre more names ∧ Separate pre ∧
      CursorPass tab.toRaw x.vs.size pre dst names last ∧ Separate dst := by
  induction as generalizing a k j ssa with
  | nil => cases j <;> cases run
  | cons e rest tail =>
    have get := sub 0 e rfl
    obtain ⟨_,z,hit,ct⟩ := corresponding tr nar get
    obtain ⟨le,start⟩ := plan _ _ hit _ _ ct
    have mark := pass.same (show SameSlots a.cursor (a.cursor.mark (l+k)) from ⟨rfl,rfl⟩)
    have disjoint : Separate (a.cursor.mark (l+k)) := sep.same ⟨rfl,rfl⟩
    cases j <;> rw [armCursor] at run <;> try dsimp only at run
    all_goals split at run
    case h_1 =>
      rename_i entry
      cases run
      obtain ⟨_,hd,scope⟩ := start _ _ _ mark entry
      exact ⟨_,_,_,_,_,hit,get,ct,scope,mark,disjoint,hd,
        ((Emission.armEntry entry).slots mark.inv.ok disjoint).2⟩
    case h_1 =>
      rename_i u entry
      obtain ⟨_,hd,scope⟩ := start _ _ _ mark entry
      split at run
      · rename_i mid body
        obtain ⟨_,after⟩ := ih e z (a.withScope a.ctx u) mid _ ct.trace
          (((Solo.branchSafe) safe).2 _ _ get) scope hd.inv body
        have fresh := (((Emission.armEntry entry).trans (Emission.lower closed body)).slots
          mark.inv.ok disjoint).2
        rw [← Nat.add_assoc,Nat.add_right_comm]
        refine tail (a := a.withScope a.ctx mid) (k := k+1) ?_
          ((mark.trans hd (Nat.le_refl _)).trans after le) fresh run
        intro n e h
        rw [Nat.add_assoc,Nat.add_comm 1]
        exact sub (n+1) e h
      · cases run
    all_goals cases run

theorem armBound {l k j ctx e stop} (closed : prog.externs = [])
    (ok : lowerArms prog ctx out c l k es = .ok stop)
    (cur : armCursor prog ctx out c l k es j = some (pre,dst))
    (pick : listGet es j = some e) :
    ∃ endOut, lower prog ctx dst e = .ok endOut ∧ endOut.work ≤ stop.work ∧
      endOut.incomingBytes = stop.incomingBytes := by
  have rest {as : List Expr} {o t : Out} {r : Nat}
      (run : lowerArms prog ctx o c l r as = .ok t) : o.work ≤ t.work ∧
        o.incomingBytes = t.incomingBytes := by
    induction as generalizing r o with
    | nil => rw [lowerArms] at run; cases run; exact ⟨Nat.le_refl _,rfl⟩
    | cons hd tl ih =>
      rw [lowerArms] at run
      dsimp only [Bind.bind,Except.bind] at run
      split at run
      · cases run
      · rename_i h
        split at run
        · cases run
        · rename_i b
          have g := ((Emission.refl o).mark (l+r)).trans
            ((Emission.armEntry h).trans (Emission.lower closed b))
          obtain ⟨le,eq⟩ := ih run
          exact ⟨Nat.le_trans g.work le,g.incoming.symm.trans eq⟩
  induction es generalizing k out j with
  | nil => cases j <;> cases pick
  | cons hd tl ih =>
    rw [lowerArms] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i entry
      split at ok
      · cases ok
      · rename_i body
        cases j with
        | zero =>
          cases pick
          rw [armCursor] at cur
          dsimp only at cur
          rw [entry] at cur
          cases cur
          exact ⟨_,body,rest ok⟩
        | succ j =>
          rw [armCursor] at cur
          rw [entry] at cur
          dsimp only at cur
          rw [body] at cur
          exact ih ok cur pick
end CursorPass

section CheckedBranches
open Verify VerifiedSite Branch
variable {env : Env} {tab : FuncTypes} {es : List Expr} {c : NarrowCond}
  {x z : Ctx} {ls : List Verify.Arm} {out pre dst : Out} {k : Nat}

theorem VerifiedSite.armGrowth {ctx l n}
    (cur : armCursor prog ctx out c l n es k = some (pre,dst)) :
    out.nextSlot ≤ pre.nextSlot ∧ pre.nextSlot ≤ dst.nextSlot := by
  induction es generalizing out n k with
  | nil => cases k <;> cases cur
  | cons hd tl ih =>
    cases k <;> rw [armCursor] at cur <;> try dsimp only at cur
    all_goals split at cur
    case h_1 =>
      rename_i entry
      cases cur
      exact ⟨Nat.le_refl _,(Grows.armEntry entry).next⟩
    case h_1 =>
      rename_i mid entry
      split at cur
      · rename_i body
        have g := (Grows.armEntry entry).trans (Grows.lower body)
        obtain ⟨lo,hi⟩ := ih cur
        exact ⟨Nat.le_trans g.next lo,hi⟩
      · cases cur
    all_goals cases cur

structure BranchAt (prog : Prog) (ct : ProgTypes) (a : SeedSite) (ft : RawFuncTypes)
    (live ssa : List VReg) (es : List Expr) (c : NarrowCond) (env : Env)
    (tab : FuncTypes) (x z : Ctx) (ls : List Verify.Arm) : Prop where
  checked : CheckedAt prog ct a.src ft live (.branch c es) env tab x
  safe : Solo.Safe (.branch c es)
  verified : verifyProg prog = .ok ()
  width : prog.wordWidth = .w64
  closed : prog.externs = []
  nar : narrow env x es.length c = some (z,ls)
  sub : ∀ i ∈ live, i ∈ ssa
  inv : SSA ft a.cursor ssa
  sep : Separate a.cursor

namespace BranchAt
variable (h : BranchAt prog ct a ft live ssa es c env tab x z ls)
include h in
theorem cursor
    (testOk : test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok out)
    (cur : armCursor prog a.ctx out c a.cursor.labels.size 0 es k = some (pre,dst)) :
    ∃ b w e names last, listGet ls k = some b ∧ listGet es k = some e ∧
      CursorPass.ArmContext env a.src tab z b e w ∧ CursorScope w last ∧
      CursorPass ft x.vs.size a.cursor pre ssa names ∧ Separate pre ∧
      CursorPass ft x.vs.size pre dst names last ∧ Separate dst := by
  have raw := h.checked.raw
  subst ft
  have sc : CursorScope x ssa := fun _ _ hit => h.sub _ (h.checked.scope.mem hit)
  obtain ⟨more,pass,plan⟩ := CursorPass.plans h.checked.index h.verified _ _ _ _ _ _ _ _
    h.checked.trace h.safe h.nar sc h.inv testOk
  have sep := (((Emission.reserve _ _).trans (Emission.test h.closed testOk)).slots h.inv.ok h.sep).2
  obtain ⟨b,w,e,names,last,hit,get,arm,scope,before,disj,after,fin⟩ :=
    CursorPass.armPass (a := a.withScope a.ctx out) h.checked.trace h.safe h.nar plan
      (CursorPass.lowerFlow h.checked.index h.width h.verified h.closed) h.closed es 0
      (fun i _ g => by rw [Nat.zero_add]; exact g) (CursorPass.refl pass.inv) sep cur
  rw [Nat.zero_add] at hit get
  exact ⟨b,w,e,names,last,hit,get,arm,scope,pass.trans before (Nat.le_refl _),disj,after,fin⟩

include h in
theorem retains {writes : List Nat}
    (regs : LiveRegs live r.regs clean.regs)
    (testOk : test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok out)
    (cur : armCursor prog a.ctx out c a.cursor.labels.size 0 es k = some (pre,dst))
    (fresh : ∀ i ∈ writes, x.vs.size ≤ i ∧ i < a.cursor.reps.size) :
    Retains clean.regs a.cursor pre writes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pass,_⟩ := h.cursor testOk cur
  refine ⟨?_,Nat.le_trans ((Grows.reserve _ _).trans (Grows.test testOk)).next
    (armGrowth cur).1,?_⟩
  · intro j v hit
    rw [Out.words,pass.keeps _ (h.checked.scope.bound (regs.domain j v hit))]
    rfl
  · intro j v hit i mem wr
    obtain ⟨lo,lt⟩ := fresh i wr
    exact h.inv.ok.fresh lt (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (h.checked.scope.bound (regs.domain j v hit)) lo)) mem

include h in
theorem data {b : Verify.Arm} {xs : List PhysInstr} {P : Out → Prop}
    (hit : listGet ls k = some b)
    (run : ∀ o pre u : Out,
      test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok o →
      armCursor prog a.ctx o c a.cursor.labels.size 0 es k = some (pre,u) →
      armEntry prog pre c k = .ok u → ArmCode prog pre k xs c ∧ P u) :
    ArmData prog a es c k xs P := by
  obtain ⟨e,_,pick,_⟩ := CursorPass.contextAt h.checked.trace h.nar hit
  exact ⟨⟨e,pick⟩,fun _ _ _ tst cur _ _ en _ => run _ _ _ tst cur en⟩

def TrivialArm (prog : Prog) (c : NarrowCond) :=
  CursorPass.Idle prog c ∧ ∀ pre k, ArmCode prog pre k [] c

theorem firstSlots {o d slots}
    (slot : SlotUpdate a.cursor o d slots)
    (cur : armCursor prog a.ctx o c a.cursor.labels.size 0 es 0 = some (pre,dst)) :
    SlotUpdate a.cursor pre d slots := by
  cases es with
  | nil => cases cur
  | cons hd tl =>
    rw [armCursor] at cur
    dsimp only at cur
    split at cur
    · cases cur; exact (show SameSlots o (o.mark (a.cursor.labels.size + 0)) from ⟨rfl,rfl⟩).update slot
    · cases cur

def BinaryData (prog : Prog) (a : SeedSite) (es : List Expr) (c : NarrowCond)
    (clean : RawState) (ok : Bool) (d : VReg) (slots writes : List Nat) :=
  ArmData prog a es c (choose ok) [] fun u => (ok = true → SlotUpdate a.cursor u d slots) ∧
    (ok = false → Retains clean.regs a.cursor u writes)

theorem binary {d t slots writes}
    (b : BranchAt prog ct a ft live ssa es c env tab x x [{vs := [(d,t)]},{}])
    (regs : LiveRegs live r.regs clean.regs) (ok : Bool)
    (idle : TrivialArm prog c) (wr : ∀ i ∈ writes, i = d)
    (slot : ∀ o, test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok o →
      d < a.cursor.reps.size → ft.valTy d = some t → SlotUpdate a.cursor o d slots) :
    BinaryData prog a es c clean ok d slots writes := by
  obtain ⟨_,lo,ty⟩ := CursorPass.armAt (k := 0) b.checked.trace b.nar rfl
  have typed : ft.valTy d = some t := by rw [b.checked.raw]; exact ty _ (.head _)
  have size := b.inv.lt typed
  cases ok
  · apply b.data (b := {}) rfl
    intro o pre u tst cur entry
    cases (idle.1 _ _).symm.trans entry
    refine ⟨idle.2 _ _,(fun h => nomatch h),fun _ => b.retains regs tst cur ?_⟩
    intro i hit
    rw [wr i hit]
    exact ⟨lo _ (.head _),size⟩
  · apply b.data (b := {vs := [(d,t)]}) rfl
    intro o pre u tst cur entry
    cases (idle.1 _ _).symm.trans entry
    exact ⟨idle.2 _ _,fun _ => firstSlots (slot _ tst size typed) cur,fun h => nomatch h⟩

theorem plainSlot {d t} (inv : SSA ft a.cursor ssa) (ty : ft.valTy d = some t)
    (kind : valRep t = .int .u64) (same : SameSlots a.cursor out) :
    SlotUpdate a.cursor out d [d] := by
  apply same.update
  apply inv.ok.unchanged (inv.lt ty)
  rw [Out.words,(inv.plain ty kind).1]

theorem nz {i d v}
    (b : BranchAt prog ct a ft live ssa es (.brNz i d) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (word : RawMachine.word clean i = some v) :
    NarrowInputs prog q ft clean a es (.brNz i d) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  have ty := b.checked.scope.agrees _ _ read
  obtain ⟨start,rep⟩ := b.inv.rep (b.sub _ (b.checked.scope.mem read)) ty
  refine ⟨v,word,?_⟩
  cases t <;> try contradiction
  case bits bits =>
    cases bits <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    refine .inl ⟨_,ty,rep,b.binary regs _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      (fun _ m => List.mem_singleton.mp m) ?_⟩
    intro o run lt typed
    unfold test at run
    dsimp only at run
    split at run
    · rw [binaryTest,show (a.cursor.reserve es.length).rep i = a.cursor.rep i from rfl,rep] at run
      cases run
      exact plainSlot b.inv typed rfl ⟨rfl,rfl⟩
    · cases run
  cases nar
  refine .inr ⟨_,_,_,ty,rep,b.binary regs _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    (fun _ m => nomatch m) ?_⟩
  intro o run lt typed
  unfold test at run
  dsimp only at run
  split at run
  · rw [binaryTest,show (a.cursor.reserve es.length).rep i = a.cursor.rep i from rfl,rep] at run
    cases run
    apply SameSlots.update _ (b.inv.ok.erased lt)
    exact ⟨rfl,rfl⟩
  · cases run

theorem compare {i j d v w}
    (regs : LiveRegs live r.regs clean.regs)
    (vi : RawMachine.word clean i = some v) (wj : RawMachine.word clean j = some w) :
    (BranchAt prog ct a ft live ssa es (.brLt i j d) env tab x z ls →
      NarrowInputs prog q ft clean a es (.brLt i j d)) ∧
    (BranchAt prog ct a ft live ssa es (.brLe i j d) env tab x z ls →
      NarrowInputs prog q ft clean a es (.brLe i j d)) := by
  constructor
  all_goals
    intro b
    obtain ⟨t,read,nar⟩ := option_bind_some b.nar
    cases t <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨_,lo,_⟩ := CursorPass.armAt (k := 0) b.checked.trace b.nar rfl
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (b.checked.scope.bound (b.checked.scope.mem read)) (lo d (.head _)))
    refine ⟨v,w,vi,wj,ne,b.binary regs _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      (fun _ m => List.mem_singleton.mp m) ?_⟩
    intro o run lt typed
    unfold test at run
    dsimp only at run
    split at run <;> cases run
    exact plainSlot b.inv typed rfl ⟨rfl,rfl⟩

theorem dispatchBound {l n}
    (ok : SeedX86.dispatch pre l (n+1) = .ok out) : n < 2^64 := by
  cases n with
  | zero => exact Nat.two_pow_pos _
  | succ n =>
    unfold SeedX86.dispatch at ok
    dsimp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok
    split at ok
    · rename_i h; cases Nat.succ.inj (Nat.eq_of_beq_eq_true h)
    split at ok
    · cases ok
    · rename_i h
      have le : 2^31 ≤ (2:Nat)^(31+33) := by
        rw [Nat.pow_add]
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h) le

theorem switch {i n v}
    (b : BranchAt prog ct a ft live ssa es (.brSwitch i n) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (word : RawMachine.word clean i = some v)
    (site : VerifiedSite prog a (.branch (.brSwitch i n) es)) :
    NarrowInputs prog q ft clean a es (.brSwitch i n) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i kind
  cases kind <;> try contradiction
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  cases nar
  have count := Nat.eq_of_beq_eq_true (passedGuard gd)
  have pick : listGet (List.replicate es.length ({} : Verify.Arm)) (min v.toNat n) = some {} := by
    rw [listGet_eq,List.getElem?_replicate,count,ite_eq_left (Nat.lt_succ_of_le (Nat.min_le_right _ _))]
  refine ⟨v,word,?_,b.data pick ?_⟩
  · obtain ⟨_,_,testOk,_⟩ := site.branch
    rw [test] at testOk
    split at testOk
    · rw [count] at testOk; exact dispatchBound testOk
    · cases testOk
  · intro o pre u tst cur entry
    cases entry
    exact ⟨rfl,b.retains regs tst cur (fun _ m => nomatch m)⟩

include h in
theorem armSlot {b : Verify.Arm} {i t slots}
    (hit : listGet ls k = some b) (mem : (i,t) ∈ b.vs)
    (shape : ∀ o : Out, ∀ start, o.rep i = placed start (valRep t) → o.words i = slots)
    (tst : test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok out)
    (cur : armCursor prog a.ctx out c a.cursor.labels.size 0 es k = some (pre,dst)) :
    SlotUpdate dst dst i slots := by
  obtain ⟨_,_,_,_,_,get,_,arm,sc,_,_,pass,_⟩ := h.cursor tst cur
  cases get.symm.trans hit
  have typed : ft.valTy i = some t := by rw [h.checked.raw]; exact arm.typed _ mem
  have hd : i ∈ b.vs.map Prod.fst := by
    generalize b.vs = ps at mem ⊢
    induction ps with
    | nil => cases mem
    | cons p ps ih =>
      cases mem with
      | head => exact .head _
      | tail _ m => exact .tail _ (ih m)
  obtain ⟨_,val⟩ := (arm.domain i).mpr (.inl hd)
  obtain ⟨start,rep⟩ := pass.inv.rep (sc _ _ val) typed
  exact pass.inv.ok.unchanged (pass.inv.lt typed) (shape _ _ rep)

theorem takeBytes {i k m one tail v}
    (b : BranchAt prog ct a ft live ssa es (.brTakeBytes i k m one tail) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (word : RawMachine.word clean i = some v) :
    NarrowInputs prog q ft clean a es (.brTakeBytes i k m one tail) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i stride l h
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  refine ⟨v,word,fun _ => b.data rfl ?_,fun _ => b.data rfl ?_⟩
  · intro o pre u tst cur entry
    cases entry
    refine ⟨rfl,pre,pre,b.retains regs tst cur (fun _ m => nomatch m),?_,?_⟩
    · exact b.armSlot (k := 0) rfl (.head _) (by intro o s r; rw [Out.words,r]; rfl) tst cur
    · exact b.armSlot (k := 0) rfl (.tail _ (.head _)) (by intro o s r; rw [Out.words,r]; rfl) tst cur
  · intro o pre u tst cur entry
    cases entry
    exact ⟨rfl,b.retains regs tst cur (fun _ m => nomatch m)⟩

theorem uncons {i m eq one tail v}
    (b : BranchAt prog ct a ft live ssa es (.brUnconsLen i m eq one tail) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (word : RawMachine.word clean i = some v) :
    NarrowInputs prog q ft clean a es (.brUnconsLen i m eq one tail) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  cases nar
  refine ⟨v,word,fun _ => b.data rfl ?_,fun _ => b.data rfl ?_⟩
  · intro o pre u tst cur entry
    cases entry
    refine ⟨rfl,_,b.retains regs tst cur (fun _ m => nomatch m),?_⟩
    exact b.armSlot (k := 0) rfl (.head _) (by intro o s r; rw [Out.words,r]; rfl) tst cur
  · intro o pre u tst cur entry
    cases entry
    refine ⟨rfl,pre,pre,b.retains regs tst cur (fun _ m => nomatch m),?_,?_⟩
    · exact b.armSlot (k := 1) rfl (.head _) (by intro o s r; rw [Out.words,r]; rfl) tst cur
    · exact b.armSlot (k := 1) rfl (.tail _ (.head _)) (by intro o s r; rw [Out.words,r]; rfl) tst cur

theorem alignShape {i n}
    (ok : alignment pre i n = .ok out) :
    n = 2^n.log2 ∧ n < 2^64 ∧ SameSlots pre out := by
  unfold alignment at ok
  split at ok
  · rename_i h
    obtain ⟨le,mask⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pos,lt⟩ := Bool.and_eq_true_iff.mp le
    cases ok
    exact ⟨SoundnessBranch.Alloc.power (Bool.and_eq_true_iff.mpr ⟨pos,mask⟩),
      of_decide_eq_true lt,rfl,rfl⟩
  · cases ok

theorem divShape {i n l d}
    (ok : divideLen pre l i n d = .ok out) :
    0 < n ∧ n < 2^64 ∧ SameSlots (pre.bind d .len) out := by
  unfold divideLen at ok
  split at ok
  · cases ok
  · rename_i h
    obtain ⟨pos,lt⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
    cases ok
    exact ⟨Nat.pos_of_ne_zero (fun e => by subst n; cases pos),
      Nat.lt_of_not_ge (of_decide_eq_false lt),rfl,rfl⟩

theorem divLen {i n d v}
    (b : BranchAt prog ct a ft live ssa es (.brDivLen i n d) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (word : RawMachine.word clean i = some v)
    (site : VerifiedSite prog a (.branch (.brDivLen i n d) es)) :
    NarrowInputs prog q ft clean a es (.brDivLen i n d) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i stride l h
  cases stride <;> try contradiction
  rename_i stride
  cases stride <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨o,_,tst,_⟩ := site.branch
  have shape := tst
  unfold test at shape
  dsimp only at shape
  split at shape
  · obtain ⟨pos,lt,slots⟩ := divShape (pre := a.cursor.reserve es.length)
      (l := a.cursor.labels.size) (i := i) (n := n) (d := d) shape
    refine ⟨v,word,pos,lt,b.binary regs _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      (fun _ m => nomatch m) ?_⟩
    intro u run bound typed
    cases tst.symm.trans run
    have same : SameSlots (a.cursor.bind d .len) o := ⟨slots.reps,slots.next⟩
    exact same.update (b.inv.ok.scalar bound .len (by intro h; cases h) (by intro _ _ e; cases e))
  · cases shape

theorem aligned {i n d v}
    (b : BranchAt prog ct a ft live ssa es (.brAligned i n d) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (addr : RawMachine.addrNat clean i = some v)
    (lt : v < 2^64) (site : VerifiedSite prog a (.branch (.brAligned i n d) es)) :
    NarrowInputs prog q ft clean a es (.brAligned i n d) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i ty own l h
  cases own <;> try contradiction
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨o,_,tst,_⟩ := site.branch
  have shape := tst
  unfold test at shape
  dsimp only at shape
  split at shape
  · rw [binaryTest,alignment] at shape
    split at shape
    · rename_i good
      have small := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
      cases shape
      refine ⟨v,_,addr,lt,SoundnessBranch.Alloc.power (passedGuard gd),of_decide_eq_true small,
        b.binary regs _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (fun _ m => nomatch m) ?_⟩
      intro u run bound typed
      cases tst.symm.trans run
      apply SameSlots.update _ (b.inv.ok.erased bound)
      exact ⟨rfl,rfl⟩
    · cases shape
  · cases shape

theorem adj {i j n d l off off' v block}
    (b : BranchAt prog ct a ft live ssa es (.brAdj i n j d) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (pi : RawMachine.ptr clean i = some (l,off))
    (pj : RawMachine.ptr clean j = some (l,off')) (word : RawMachine.word clean n = some v)
    (blk : clean.heap.getBlock l = some block)
    (left : block.baseAddr+off+v.toNat < 2^64) (right : block.baseAddr+off' < 2^64) :
    NarrowInputs prog q ft clean a es (.brAdj i n j d) := by
  have nar := b.nar
  iterate 2
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty own l h
    cases own <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  refine ⟨_,_,_,_,_,pi,pj,word,blk,left,right,b.binary regs _
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (fun _ m => nomatch m) ?_⟩
  intro o run lt typed
  unfold test at run
  dsimp only at run
  split at run <;> cases run
  apply SameSlots.update _ (b.inv.ok.erased lt)
  exact ⟨rfl,rfl⟩

theorem firstSame {o}
    (cur : armCursor prog a.ctx o c a.cursor.labels.size 0 es 0 = some (pre,dst)) :
    SameSlots o pre := by
  cases es with
  | nil => cases cur
  | cons hd tl =>
    rw [armCursor] at cur
    dsimp only at cur
    split at cur
    · cases cur; exact ⟨rfl,rfl⟩
    · cases cur

theorem cast {i j d n ty v w val}
    (b : BranchAt prog ct a ft live ssa es (.brPoolCastPod ty i j d n) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (addr : RawMachine.addrNat clean i = some v)
    (lt : v < 2^64) (hit : clean.regs.find? i = some val)
    (image : WordImage clean.heap val (UInt64.ofNat v)) (word : RawMachine.word clean j = some w)
    (site : VerifiedSite prog a (.branch (.brPoolCastPod ty i j d n) es)) :
    NarrowInputs prog q ft clean a es (.brPoolCastPod ty i j d n) := by
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i src own l h
  cases own <;> try contradiction
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
  have vj : x.val j = some (.len 1 l h) := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  obtain ⟨_,low,typed⟩ := CursorPass.armAt (k := 0) b.checked.trace b.nar rfl
  have lowD := low d (.head _)
  have sizeD : d < a.cursor.reps.size := b.inv.lt (by rw [b.checked.raw]; exact typed _ (.head _))
  have sizeN : n < a.cursor.reps.size := b.inv.lt (by rw [b.checked.raw]; exact typed _ (.tail _ (.head _)))
  have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (b.checked.scope.bound (b.checked.scope.mem vj)) lowD)
  obtain ⟨_,rep⟩ := b.inv.rep (b.sub _ (b.checked.scope.mem read)) (b.checked.scope.agrees _ _ read)
  have one : a.cursor.words i = [i] := by rw [Out.words,rep]; rfl
  obtain ⟨o,_,tst,_⟩ := site.branch
  have shape := tst
  dsimp only [test] at shape
  split at shape
  · have slots := CursorPass.castSlots shape
    rw [binaryTest] at shape
    split at shape
    · rename_i al align
      split at shape
      · rename_i stride size
        dsimp only [Bind.bind,Except.bind] at shape
        have facts : al = 2^al.log2 ∧ al < 2^64 ∧ 0 < stride ∧ stride < 2^64 := by
          split at shape
          · rename_i byte
            obtain ⟨pos,lim,_⟩ := divShape shape
            rw [Nat.beq_eq.mp byte]
            exact ⟨rfl,by decide,pos,lim⟩
          split at shape
          · cases shape
          · rename_i u ok
            obtain ⟨power,small,_⟩ := alignShape ok
            obtain ⟨pos,lim,_⟩ := divShape shape
            exact ⟨power,small,pos,lim⟩
        obtain ⟨power,small,pos,lim⟩ := facts
        refine ⟨_,_,_,_,_,_,size,align,power,small,pos,lim,addr,lt,hit,image,word,ne,one,sizeD,
          fun _ _ => b.data rfl ?_,fun _ => b.data rfl ?_⟩
        · intro out pre dst testOk cur entry
          cases tst.symm.trans testOk
          cases entry
          let mid := a.cursor.bind d (.ptr (layoutTy ty))
          have start : SameSlots (mid.bind n .len) o := ⟨slots.reps,slots.next⟩
          have okMid : RepsOk mid := b.inv.ok.bind _ _
          have bd : n < mid.reps.size := by unfold mid; rw [bind_size]; exact sizeN
          exact ⟨rfl,mid,b.inv.ok.scalar sizeD _ (by intro h; cases h) (by intro _ _ e; cases e),
            (start.trans (firstSame cur)).update
              (okMid.scalar bd .len (by intro h; cases h) (by intro _ _ e; cases e))⟩
        · intro out pre dst testOk cur entry
          cases entry
          refine ⟨rfl,b.retains regs testOk cur ?_⟩
          intro i m
          cases List.mem_singleton.mp m
          exact ⟨lowD,sizeD⟩
      · cases shape
    · cases shape
  · cases shape

theorem alloc {i j minA cell lo hi len ptr proof mem base v w}
    (b : BranchAt prog ct a ft live ssa es (.brAllocCell i j minA cell lo hi len ptr proof mem base)
      env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (vi : RawMachine.word clean i = some v)
    (wj : RawMachine.word clean j = some w)
    (site : VerifiedSite prog a (.branch (.brAllocCell i j minA cell lo hi len ptr proof mem base) es))
    (ctrl : ControlAt rt.zone prog q clean s a
      (.branch (.brAllocCell i j minA cell lo hi len ptr proof mem base) es)) :
    NarrowInputs prog q ft clean a es (.brAllocCell i j minA cell lo hi len ptr proof mem base) := by
  obtain ⟨_,gd,nar⟩ := option_bind_some b.nar
  cases nar
  obtain ⟨nd,low,typed⟩ := CursorPass.armAt (k := 0) b.checked.trace b.nar rfl
  change [len,ptr,proof].Nodup at nd
  obtain ⟨nl,nd⟩ := List.nodup_cons.mp nd
  have lp : ptr ≠ len := fun e => nl (List.mem_cons.mpr (.inl e.symm))
  have ep : proof ≠ ptr := fun e => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr e.symm)
  have el : proof ≠ len := fun e => nl (.tail _ (List.mem_singleton.mpr e.symm))
  have sizeL : len < a.cursor.reps.size := b.inv.lt (by rw [b.checked.raw]; exact typed _ (.head _))
  have sizeP : ptr < a.cursor.reps.size := b.inv.lt (by rw [b.checked.raw]; exact typed _ (.tail _ (.head _)))
  have sizeE : proof < a.cursor.reps.size := b.inv.lt
    (by rw [b.checked.raw]; exact typed _ (.tail _ (.tail _ (.head _))))
  have read : x.val i = some .nz :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passedGuard gd)).1).2
  have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (b.checked.scope.bound (b.checked.scope.mem read))
    (low ptr (.tail _ (.head _))))
  refine ⟨_,_,vi,wj,?_,ne,lp,b.data rfl ?_,b.data rfl ?_⟩
  · intro small
    have code := site.tested ctrl (allocSpan b.closed)
    rw [allocCode,ite_eq_right (Nat.not_le_of_lt small)] at code
    exact ctrl.sim.program.runtimeAt code (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · intro o pre dst tst cur entry
    cases entry
    let mid := a.cursor.bind ptr (.ptr bytesTy)
    let last := mid.bind len .len
    have slots : SameSlots (last.bind proof .erased) o := by
      unfold last mid
      rw [swapScalar _ el.symm .len .erased (by intro _ _ e; cases e) (by intro _ _ e; cases e),
        swapScalar _ ep.symm (.ptr bytesTy) .erased (by intro _ _ e; cases e) (by intro _ _ e; cases e)]
      dsimp only [test] at tst
      split at tst
      · rw [binaryTest] at tst
        split at tst <;> cases tst <;> exact ⟨rfl,rfl⟩
      · cases tst
    have ok : RepsOk mid := b.inv.ok.bind _ _
    have bound : len < mid.reps.size := by unfold mid; rw [bind_size]; exact sizeL
    have size : proof < last.reps.size := by unfold last mid; rw [bind_size,bind_size]; exact sizeE
    exact ⟨rfl,mid,last,b.inv.ok.scalar sizeP _ (by intro h; cases h) (by intro _ _ e; cases e),
      ok.scalar bound _ (by intro h; cases h) (by intro _ _ e; cases e),
      (slots.trans (firstSame cur)).update ((ok.bind _ _).erased size)⟩
  · intro o pre dst tst cur entry
    cases entry
    exact ⟨rfl,b.retains regs tst cur (fun _ m => nomatch m)⟩

end BranchAt
end CheckedBranches

section ComplexBranches
namespace BranchAt
open Verify VerifiedSite Branch
variable {env : Env} {tab : FuncTypes} {es : List Expr} {c : NarrowCond}
  {x z : Ctx} {ls : List Verify.Arm} {out pre dst : Out} {k : Nat}

theorem indexSlots {i j len l h low one high rem p q extra names}
    (inv : SSA ft pre names)
    (entry : armEntry prog pre (.brLtIdx i j len l h low one high rem) k = .ok dst)
    (fresh : p ≠ low ∧ len ≠ low ∧ q ≠ low ∧ p ≠ high ∧ q ≠ high)
    (ne : low ≠ one) (a : low < pre.reps.size) (b : one < pre.reps.size)
    (c : high < pre.reps.size)
    (last : extra = true → SlotUpdate dst dst rem [rem]) :
    IndexLayout pre dst p q len low one high rem extra := by
  let mid := pre.bind low .len
  let post := mid.bind one .erased
  have ok : RepsOk mid := inv.ok.bind _ _
  have ok' : RepsOk post := ok.bind _ _
  have bd : one < mid.reps.size := by unfold mid; rw [bind_size]; exact b
  have bd' : high < post.reps.size := by unfold post mid; rw [bind_size,bind_size]; exact c
  have same := CursorPass.splitSlots entry ne
  refine ⟨fresh,mid,post,dst,inv.ok.scalar a .len (by intro h; cases h) (by intro _ _ e; cases e),
    ok.erased bd,same.update (ok'.scalar bd' _ (by intro h; cases h) (by intro _ _ e; cases e)),?_⟩
  split
  · exact last (by assumption)
  · rfl

theorem index {i j len l h low one high rem v w size}
    (b : BranchAt prog ct a ft live ssa es (.brLtIdx i j len l h low one high rem) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs) (vi : RawMachine.word clean i = some v)
    (wj : RawMachine.word clean j = some w) (sz : RawMachine.word clean len = some size)
    (lt : v.toNat < size.toNat) (lt' : w.toNat < size.toNat) :
    NarrowInputs prog q ft clean a es (.brLtIdx i j len l h low one high rem) := by
  have raw := b.checked.raw
  subst ft
  obtain ⟨_,_,_,check,agreeY,_⟩ := b.checked.trace.branch_inv
  cases check.symm.trans b.nar
  obtain ⟨t,read,nar⟩ := option_bind_some b.nar
  cases t <;> try contradiction
  rename_i stride first stop
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  obtain ⟨u,fr,nar⟩ := option_bind_some nar
  obtain ⟨y,bind,nar⟩ := option_bind_some nar
  cases nar
  let mid := if x.stackPos.contains first.baseVar || x.stackPos.contains stop.baseVar
    then {u with stackPos := l :: h :: u.stackPos} else u
  have vs : mid.vs = x.vs := by
    have eq := congrArg Ctx.vs (Ctx.fresh_inv fr).2.2
    unfold mid; split <;> exact eq
  have cur : LiveScope mid tab.toRaw live := b.checked.scope.rebase (by intro j; rw [Ctx.val,vs]; rfl)
  obtain ⟨_,_,fold⟩ := option_bind_some bind
  obtain ⟨_,nd,lo,ty,_⟩ := cur.valFold fold (CursorPass.agree agreeY)
  rw [vs] at lo
  have ne : low ≠ one := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
  have fresh {r t} (hit : x.val r = some t) : r ≠ low ∧ r ≠ high :=
    let lt := b.checked.scope.bound (b.checked.scope.mem hit)
    ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (lo _ (.head _))),
      Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (lo _ (.tail _ (.tail _ (.head _)))))⟩
  obtain ⟨gi,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have ai := fresh (r := i) (t := .idx stride first stop) (of_decide_eq_true gi)
  have aj := fresh (r := j) (t := .idx stride first stop) (of_decide_eq_true gj)
  have al := (fresh read).1
  refine ⟨_,_,_,vi,wj,sz,lt,lt',?_⟩
  intro p q k extra which
  rcases which with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals
    apply b.data rfl
    intro o pre dst tst loc entry
    obtain ⟨_,_,_,_,_,_,_,_,_,pass,_⟩ := b.cursor tst loc
    refine ⟨rfl,pre,b.retains regs tst loc (fun _ m => nomatch m),
      indexSlots pass.inv entry ?_ ne (pass.inv.lt (ty _ (.head _)))
        (pass.inv.lt (ty _ (.tail _ (.head _)))) (pass.inv.lt (ty _ (.tail _ (.tail _ (.head _))))) ?_⟩
    · first | exact ⟨ai.1,al,aj.1,ai.2,aj.2⟩ | exact ⟨aj.1,al,ai.1,aj.2,ai.2⟩
    · intro he
      first
      | cases he; done
      | exact b.armSlot rfl (.head _) (by intro o s r; rw [Out.words,r]; rfl) tst loc

theorem projects {ps owner l i} {xs : List ((VReg × VReg) × FieldLayout)} {vs}
    (ok : RepsOk pre)
    (run : xs.mapM (fun ((u,v),f) => do
      let (a,b) ← fieldVals env ps owner l f
      return [(u,a),(v,b)]) = some vs)
    (fresh : ∀ j ∈ vs.flatten.map Prod.fst, i ≠ j ∧ j < pre.reps.size) :
    ProjectSlots i pre xs (xs.foldl (fun u ((d,one),f) => SeedX86.project u i d one f) pre) := by
  induction xs generalizing pre vs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨⟨d,w⟩,field⟩ := p
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,run⟩ := option_bind_some run
    cases run
    obtain ⟨⟨_,_⟩,get,hd⟩ := option_bind_some hd
    cases hd
    obtain ⟨ne,bd⟩ := fresh d (.head _)
    have bw := (fresh w (.tail _ (.head _))).2
    let mid := pre.bind d (.ptr (layoutTy field.ty))
    have same : SameSlots (mid.bind w .erased) (SeedX86.project pre i d w field) := ⟨rfl,rfl⟩
    have bound : w < mid.reps.size := by unfold mid; rw [bind_size]; exact bw
    have okMid : RepsOk mid := ok.bind _ _
    refine .cons ne (t := mid) (ok.scalar bd _ (by intro h; cases h) (by intro _ _ e; cases e))
      (same.update (okMid.erased bound)) (ih (by have rep := okMid.bind w .erased; exact ⟨rep.dense,rep.extra⟩) tl ?_)
    intro j m
    rw [same.reps,bind_size]
    unfold mid
    rw [bind_size]
    exact fresh j (.tail _ (.tail _ m))

theorem matchBound {tid i one cap specs cl ar}
    (site : VerifiedSite prog a (.branch (.brMatch tid i one cap specs) es))
    (get : prog.schema.lookup? tid = some cl) (non : cl.disc ≠ .unit)
    (pick : listGet cl.arms k = some ar) :
    ∃ n, k ≤ n ∧ n < 2^64 ∧ es.length = n+1 := by
  obtain ⟨_,_,testOk,_⟩ := site.branch
  rw [test,matchTest,SeedX86.layout,get] at testOk
  dsimp only [Bind.bind,Except.bind] at testOk
  split at testOk
  · rename_i eq
    rw [listGet_eq] at pick
    have lt := (List.getElem?_eq_some_iff.mp pick).1
    rw [Nat.eq_of_beq_eq_true eq] at lt
    generalize es.length = n at lt testOk ⊢
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ n =>
      refine ⟨n,Nat.le_of_lt_succ lt,?_,rfl⟩
      generalize cl.disc = disc at testOk non
      cases disc with
      | unit => exact False.elim (non rfl)
      | tag => exact dispatchBound testOk
      | nicheZero =>
        dsimp only at testOk
        split at testOk
        · rename_i same
          cases Nat.succ.inj (Nat.eq_of_beq_eq_true same)
          rw [Nat.pow_succ]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
            (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        · cases testOk
  · cases testOk

theorem matchInputs {tid i one cap specs e mid}
    (b : BranchAt prog ct a ft live ssa es (.brMatch tid i one cap specs) env tab x z ls)
    (regs : LiveRegs live r.regs clean.regs)
    (site : VerifiedSite prog a (.branch (.brMatch tid i one cap specs) es))
    (raw : RawMachine.matchArm prog ft clean tid i specs = some (k,mid))
    (pick : listGet es k = some e) :
    NarrowInputs prog q ft clean a es (.brMatch tid i one cap specs) := by
  obtain ⟨arm,_,hit,ctx⟩ := CursorPass.corresponding b.checked.trace b.nar pick
  obtain ⟨⟨ty,own,l,h⟩,ad,nar⟩ := option_bind_some b.nar
  cases ty <;> try contradiction
  obtain ⟨cl,get,nar⟩ := option_bind_some nar
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  obtain ⟨eq,non⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have no : cl.disc ≠ .unit := fun same => by rw [same] at non; cases non
  cases Nat.eq_of_beq_eq_true eq
  obtain ⟨t,read,ad⟩ := option_bind_some ad
  cases t <;> try contradiction
  obtain ⟨_,_,ad⟩ := option_bind_some ad
  obtain ⟨_,_,ad⟩ := option_bind_some ad
  cases ad
  have ty := b.checked.scope.agrees _ _ read
  rw [Verify.index_layouts b.checked.index] at get
  rw [RawMachine.matchArm,ty,b.width] at raw
  dsimp only [Bind.bind,Option.bind] at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  rw [get] at raw
  obtain ⟨⟨loc,off⟩,ptr,raw⟩ := option_bind_some raw
  obtain ⟨bs,bytes,raw⟩ := option_bind_some raw
  obtain ⟨idx,disc,raw⟩ := option_bind_some raw
  obtain ⟨ar,ha,raw⟩ := option_bind_some raw
  obtain ⟨n,le,bound,count⟩ := matchBound site get no ha
  have len := SoundnessMemPack.Transfer.readSize bytes
  have block : ∃ blk, clean.heap.getBlock loc = some blk := by
    unfold RawHeap.readBytes at bytes
    split at bytes
    · contradiction
    · exact ⟨_,by assumption⟩
  obtain ⟨blk,block⟩ := block
  cases own <;> cases specs <;> try contradiction
  · obtain ⟨spec,atSpec,raw⟩ := option_bind_some raw
    cases raw
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,[],ty,get,ptr,block,bytes,len,disc,le,bound,ha,count,b.data hit ?_⟩
    intro o pre dst tst cur entry
    cases entry
    exact ⟨rfl,pre,b.retains regs tst cur (fun _ m => nomatch m),.cell atSpec rfl⟩
  · obtain ⟨ds,atSpec,raw⟩ := option_bind_some raw
    obtain ⟨_,check,raw⟩ := option_bind_some raw
    cases raw
    have length := Nat.eq_of_beq_eq_true (passedGuard check)
    obtain ⟨_,_,h1⟩ := option_bind_some nar
    obtain ⟨_,_,h12⟩ := option_bind_some h1
    obtain ⟨_,map,h2⟩ := option_bind_some h12
    cases h2
    obtain ⟨⟨_,_⟩,pair,edge⟩ := CursorPass.mapAt map hit
    obtain ⟨hd,harm⟩ := CursorPass.zipped pair
    rw [listGet_eq] at atSpec ha
    cases hd.symm.trans atSpec
    cases harm.symm.trans ha
    obtain ⟨_,_,edge⟩ := option_bind_some edge
    obtain ⟨_,fields,edge⟩ := option_bind_some edge
    cases edge
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,ds.zip ar.fields,ty,get,ptr,block,bytes,len,disc,le,bound,
      (by rw [listGet_eq]; exact ha),count,b.data hit ?_⟩
    intro o pre dst tst cur entry
    obtain ⟨_,_,_,_,_,_,_,_,_,pass,_⟩ := b.cursor tst cur
    refine ⟨⟨_,_,_,get,ha,atSpec,rfl⟩,pre,b.retains regs tst cur (fun _ m => nomatch m),
      .pool (by rw [listGet_eq]; exact atSpec) length ?_⟩
    rw [armEntry,SeedX86.layout,get] at entry
    dsimp only [Bind.bind,Except.bind] at entry
    rw [ha] at entry
    dsimp only at entry
    rw [atSpec] at entry
    dsimp only at entry
    split at entry <;> cases entry
    apply projects pass.inv.ok fields
    intro j m
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (b.checked.scope.bound (b.checked.scope.mem read))
      (ctx.low _ m))
    obtain ⟨_,val⟩ := (ctx.domain j).mpr (.inl m)
    have typed := CursorPass.agree ctx.trace.agrees _ _ val
    rw [← b.checked.raw] at typed
    exact ⟨ne,pass.inv.lt typed⟩

open SoundnessMemPack

def InBounds (heap : RawHeap) (loc off : Nat) :=
  ∃ block, heap.getBlock loc = some block ∧ off ≤ block.size

theorem InBounds.word {heap loc off} (h : InBounds heap loc off)
    (wf : heap.wellFormed .w64 = true) :
    ∃ w, RegAddr heap loc off w ∧ w.toNat ≠ 0 := by
  obtain ⟨blk,get,le⟩ := h
  obtain ⟨_,pos,lt,_⟩ := block_geometry wf get
  have bound : blk.baseAddr + off < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) lt
  refine ⟨_,⟨blk,get,rfl⟩,?_⟩
  rw [uint64_toNat_ofNat_lt bound]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))

theorem nicheValue {fuel v loc off g heap e cur}
    (idx : Verify.index prog = some env)
    (has : slotHasNiche env.packIndex true fuel v = true)
    (good : GoodVal prog g heap (PackEntry.armInst e) cur cur (v.mapPool e.ref) (.ptr loc off)) :
    InBounds heap.raw loc off := by
  induction fuel generalizing e v with
  | zero | succ fuel ih =>
    cases v <;> try cases has
    case ptr.refl =>
      obtain ⟨_,_,_,_,get,_,_,_,le,bd,_⟩ := good.1
      exact ⟨_,get,Nat.le_trans le bd⟩
    case closure.refl =>
      obtain ⟨_,get,lt,_⟩ := good.1
      exact ⟨_,get,Nat.le_of_lt lt⟩
    all_goals
      rename_i k ps pv j d o
      cases d <;> cases o <;> try cases has
      obtain ⟨en,ref,slot,own⟩ := good.2
      obtain ⟨_,_,_,pid,_⟩ := ref.toLogRef
      obtain ⟨pd,a,sat,_⟩ := OwnedEntry.unfold own
      have get := sat.decl
      rw [pid] at get
      rw [slotHasNiche,index_packs idx,get] at has
      dsimp only [Option.any] at has
      cases hd : pd.disc <;> rw [hd] at has <;> try cases has
      cases ha : pd.arms with
      | nil => rw [ha] at has; cases has
      | cons b bs =>
        cases bs with
        | cons => rw [ha] at has; cases has
        | nil =>
          rw [ha] at has
          have arm := sat.arm
          rw [ha] at arm
          have ab := List.mem_singleton.mp (List.mem_of_getElem? ((listGet_eq ..).symm.trans arm))
          subst b
          dsimp only at has
          cases hv : listGet a.valTypes j with
          | none => rw [hv] at has; cases has
          | some v =>
            rw [hv] at has
            exact ih has (entryValue own sat hv slot)

theorem nicheBound {pd arm g t act ps pv slots deps owner mid en rest pid j i loc off}
    (idx : Verify.index prog = some env) (shape : packShape env pd = true)
    (inp : Opening.Input prog g sc t act pd arm pid ps pv slots deps owner mid en rest)
    (disc : pd.disc = .nicheNull j)
    (pick : listGet slots j = some i) (read : t.regs.find? i = some (.ptr loc off)) :
    InBounds sc.heap.raw loc off := by
  obtain ⟨_,_,hr,ref,atZ,valid⟩ := inp.args _ _ ((listGet_eq ..).symm.trans pick)
  cases hr.symm.trans read
  cases Phi.sameEntry inp.ref ref rfl
  have own : OwnedEntry prog sc.heap g.pools g.atoms g.log (Opening.atView t deps j i) en := by
    have tr := inp.transfer
    cases owner with
    | own => exact valid
    | ro r =>
      obtain ⟨_,hit,fr⟩ := valid
      obtain ⟨_,_,_,look,outer⟩ := tr
      cases hit.symm.trans look
      exact (fr outer.live).owned
  have declared := inp.sat.arm
  have dg := inp.sat.disc
  rw [disc] at dg
  rcases dg with ⟨_,bad⟩|⟨eq,_⟩
  · cases bad.symm.trans atZ
  rw [eq] at declared
  rw [packShape,disc] at shape
  split at shape <;> try contradiction
  rename_i a b e arms
  cases e
  rw [arms] at declared
  cases declared
  have has := (Bool.and_eq_true_iff.mp shape).2
  cases get : listGet arm.valTypes j <;> rw [get] at has
  · cases has
  · exact nicheValue idx has (entryValue own inp.sat get atZ)

theorem nullBounds {pid ps pv tag src tok specs pd j i loc off}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brOpenPack pid ps pv tag src tok specs) es)
    (get : prog.packs.lookup? pid = some pd) (disc : pd.disc = .nicheNull j)
    (pick : listGet src j = some i) (read : r.regs.find? i = some (.ptr loc off)) :
    InBounds clean.heap loc off := by
  obtain ⟨t,_,_,_,_,act,rfl,_⟩ := h.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,_,_,nar,_⟩ := tr.branch_inv
  obtain ⟨_,decl,nar⟩ := option_bind_some nar
  rw [index_packs act.idx,get] at decl
  cases decl
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨⟨_,_,_⟩,inp,_⟩ := option_bind_some nar
  have shape := (Static.pack_valid act.idx (checkedPacks act.idx wf.verified)
    ((index_packs act.idx pid).trans get)).1
  obtain ⟨_,_,_,input,_⟩ := SoundnessBranch.Pack.input (SoundnessBranch.context act) get
    (by rw [disc]; intro e; cases e) shape inp
  rw [← h.bisim.heap]
  exact nicheBound act.idx shape input disc pick read

theorem packRoute {pid ps pv tag src tok specs pd e}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brOpenPack pid ps pv tag src tok specs) es)
    (get : prog.packs.lookup? pid = some pd)
    (visible : ∀ i ∈ src, i ∈ live)
    (run : RawMachine.packArm clean tag src pd.disc = some k)
    (pick : listGet es k = some e) :
    ∃ xs, PackTest clean (targets a) src tag pd.disc xs k ∧
      ∀ i n, pd.disc = .tag → xs = .loadPrivateSpill i .rax :: switchCode (targets a) n →
        es.length = n+1 := by
  obtain ⟨site,_⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have lt := (List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans pick)).1
  generalize disc : pd.disc = dis at run ⊢
  cases dis with
  | unit =>
    cases run
    exact ⟨_,.unit,fun _ _ bad => by cases bad⟩
  | tag =>
    cases tag with
    | none => cases run
    | some i =>
      rw [RawMachine.packArm] at run
      dsimp only [Bind.bind,Option.bind] at run
      cases read : RawMachine.word clean i <;> rw [read] at run <;> cases run
      obtain ⟨out,_,tst,_⟩ := site.branch
      rw [test] at tst
      unfold packTest at tst
      rw [pack,get] at tst
      dsimp only [Bind.bind,Except.bind] at tst
      split at tst
      · rw [disc] at tst
        dsimp only at tst
        cases count : es.length with
        | zero => rw [count] at lt; exact False.elim (Nat.not_lt_zero _ lt)
        | succ n =>
          rw [count] at lt
          have bound : n < 2^64 := by
            have emit : SeedX86.dispatch ((a.cursor.reserve es.length).emit (.loadPrivateSpill i .rax))
                a.cursor.labels.size (n+1) = .ok out := by rw [← count]; exact tst
            exact dispatchBound emit
          refine ⟨_,.tag read (Nat.le_of_lt_succ lt) bound,?_⟩
          intro j m _ codes
          have same := (List.cons.inj codes).2
          cases n <;> cases m <;> cases same <;> rfl
      · cases tst
  | nicheZero j =>
    obtain ⟨_,hit,run⟩ := option_bind_some run
    obtain ⟨_,word,run⟩ := option_bind_some run
    cases run
    exact ⟨_,.zero hit word,fun _ _ bad => by cases bad⟩
  | nicheNull j =>
    obtain ⟨i,hit,run⟩ := option_bind_some run
    obtain ⟨v,read,run⟩ := option_bind_some run
    cases v <;> try contradiction
    case word =>
      obtain ⟨_,gd,run⟩ := option_bind_some run
      cases run
      exact ⟨_,.null hit read (Nat.eq_of_beq_eq_true (passedGuard gd)),fun _ _ bad => by cases bad⟩
    cases run
    have mem := visible i (List.mem_of_getElem? ((listGet_eq ..).symm.trans hit))
    have bounds := nullBounds h wf solo budget eq get disc hit ((h.bisim.regs.agree i mem).symm.trans read)
    obtain ⟨_,addr,ne⟩ := bounds.word h.sim.control.sim.heap.wellFormed
    exact ⟨_,.ptr hit read addr ne,fun _ _ bad => by cases bad⟩

theorem openInputs {pid ps pv tag src tok specs e mid}
    (b : BranchAt prog ct a ft live ssa es (.brOpenPack pid ps pv tag src tok specs) env tab x z ls)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brOpenPack pid ps pv tag src tok specs) es)
    (raw : RawMachine.narrow prog ft choice clean (.brOpenPack pid ps pv tag src tok specs) = some (k,mid))
    (pick : listGet es k = some e) :
    NarrowInputs prog q ft clean a es (.brOpenPack pid ps pv tag src tok specs) := by
  obtain ⟨arm,_,hit,ctx⟩ := CursorPass.corresponding b.checked.trace b.nar pick
  obtain ⟨pd,get,nar⟩ := option_bind_some b.nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨⟨deps,o,z⟩,inp,nar⟩ := option_bind_some nar
  obtain ⟨_,map,done⟩ := option_bind_some nar
  cases done
  obtain ⟨⟨ar,spec⟩,pair,step⟩ := CursorPass.mapAt map hit
  obtain ⟨ha,hs⟩ := CursorPass.zipped pair
  have valid := (Static.pack_valid b.checked.index (checkedPacks b.checked.index b.verified) get).2
    ar (List.mem_of_getElem? ha)
  have pdOk := (Verify.index_packs b.checked.index pid).symm.trans get
  let bind := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (Opening.projectArm env ar ps spec.binders deps o >>= bind) = some arm := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨vals,zeros,caps⟩,proj,edge⟩ := option_bind_some norm
  obtain ⟨_,gd,edge⟩ := option_bind_some edge
  obtain ⟨_,len,edge⟩ := option_bind_some edge
  cases edge
  have n : spec.valDsts.length = vals.length := Nat.eq_of_beq_eq_true (passedGuard gd)
  have both := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (passedGuard len)).1
  have nz := both
  rw [List.length_append,List.length_append,n] at nz
  have m := Nat.add_left_cancel nz
  obtain ⟨reps,erased⟩ := OpenAccess.projection valid proj
  have typed := ctx.typed
  have low := ctx.low
  dsimp only at typed low
  rw [SoundnessBranch.Pack.zipAppend n,← b.checked.raw] at typed
  rw [LexicalCall.zipNames both,StepPass.packIn inp] at low
  obtain ⟨visible,_⟩ := b.checked.scope.packIn inp
  have fresh : ∀ i ∈ spec.valDsts, i ∉ src := fun i mi ms =>
    Nat.not_le_of_lt (b.checked.scope.bound (visible i ms)) (low i (List.mem_append.mpr (.inl mi)))
  have proof : ∀ i ∈ spec.zeroWitDsts, ∃ t, ft.valTy i = some t ∧ valRep t = .erased := by
    intro i mi
    rw [← LexicalCall.zipNames m] at mi
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mi
    rw [List.getElem?_map] at hj
    cases hd : (spec.zeroWitDsts.zip zeros)[j]? <;> rw [hd] at hj <;> cases hj
    have mem := List.mem_of_getElem? hd
    exact ⟨_,typed _ (List.mem_append.mpr (.inr mem)),erased _ (List.of_mem_zip mem).2⟩
  obtain ⟨_,pd',raw⟩ := option_bind_some raw
  cases pd'.symm.trans pdOk
  obtain ⟨_,route,raw⟩ := option_bind_some raw
  obtain ⟨_,chosen,raw⟩ := option_bind_some raw
  obtain ⟨_,unpack,raw⟩ := option_bind_some raw
  cases raw
  rw [listGet_eq] at chosen
  cases chosen.symm.trans hs
  obtain ⟨vs,read,_⟩ := option_bind_some unpack
  obtain ⟨xs,testOk,count⟩ := packRoute h wf solo budget eq pdOk visible route pick
  have shape := OpenAccess.sources b.checked.scope h.names h.bisim.scope inp
  obtain ⟨site,ctrl⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have le : spec.valDsts.length ≤ src.length := by
    obtain ⟨_,_,tst,lo,pfx,keep⟩ := site.branch
    have g := Grows.test tst
    have room := g.labels
    rw [(reserve_spec _ _).1] at room
    have start := (site.start.trans (Grows.reserve _ _)).trans g
    obtain ⟨_,_,_,_,_,entry,_⟩ := pickArm lo start site.start.labels room pfx keep pick
    rw [Nat.zero_add,armEntry,hs] at entry
    dsimp only [Bind.bind,Except.bind] at entry
    rw [pack,pdOk] at entry
    change SeedX86.unpack pd _ k src spec.valDsts spec.zeroWitDsts = _ at entry
    rw [SeedX86.unpack,ha] at entry
    dsimp only [Bind.bind,Except.bind] at entry
    split at entry
    · rename_i gd
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp gd).2
    · cases entry
  refine ⟨_,_,_,_,_,pdOk,testOk,count,(listGet_eq ..).trans hs,read,
    PackedAccess.flat ctrl.regs read (fun i m => shape i (List.mem_of_mem_take m)),le,
    fun i m j => fresh i m (List.mem_of_mem_take j),b.data hit ?_⟩
  intro out pre dst tst cur entry
  obtain ⟨_,_,_,_,_,_,_,_,_,pass,sep,_⟩ := b.cursor tst cur
  have slots : ∀ i ∈ src, pre.words i = [i] := by
    intro i mem
    rw [Out.words,pass.keeps _ (b.checked.scope.bound (visible _ mem))]
    exact shape i mem
  obtain ⟨names,distinct,words,pairs⟩ := OpenAccess.pairs pass.inv sep
    (fun p m => typed p (List.mem_append.mpr (.inl m))) reps (PackedAccess.single valid
      (PackedAccess.packWords ctrl.sim.program pdOk (List.mem_of_getElem? ha)))
    slots fresh le n
  obtain ⟨_,_,zero⟩ := OpenAccess.witnesses names distinct proof
  rw [armEntry,hs] at entry
  dsimp only [Bind.bind,Except.bind] at entry
  rw [pack,pdOk] at entry
  change SeedX86.unpack pd pre k src spec.valDsts spec.zeroWitDsts = _ at entry
  rw [SeedX86.unpack,ha] at entry
  dsimp only [Bind.bind,Except.bind] at entry
  split at entry <;> cases entry
  exact ⟨⟨_,_,_,pdOk,hs,ha,pairs,rfl⟩,_,_,b.retains h.bisim.regs tst cur (fun _ m => nomatch m),words,zero⟩

end BranchAt
end ComplexBranches

section NarrowShadow
open Verify

theorem StackCovered.alloc {ww : WordWidth} {g h stack fs base n al l}
    (h0 : StackCovered h stack fs) (alloc : h.allocBlock ww base n al false = some (l,g)) :
    StackCovered g stack fs := by
  intro k b get alive st
  cases Nat.decEq k l with
  | isTrue eq =>
    rw [eq,(RawHeap.alloc_fresh alloc).2.2.2] at get
    cases get
    cases st
  | isFalse ne =>
    rw [ViewHeap.alloc_other alloc ne] at get
    exact h0 k b get alive st

def Narrowed (z : Ctx) (ls : List Verify.Arm) (ft : RawFuncTypes)
    (saved : List (List VReg)) (clean : RawState) (k : Nat) (y : RawState)
    (run : Option (Nat × RawState)) :=
  ∃ b scope names shadow, listGet ls k = some b ∧ LiveScope z ft scope ∧
    run = some (k,shadow) ∧ RegBisim ((b.vs.map Prod.fst).reverse ++ scope) names saved y shadow ∧
    StackCovered shadow.heap clean.hwStack clean.callStack

namespace Narrowed
variable {env : Env} {x z : Ctx} {ls : List Verify.Arm} {k : Nat}
  {c : NarrowCond} {es : List Expr} {tab : FuncTypes}

theorem binary {d t ok v}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live)
    (run : RawMachine.binary r ok d v = some (k,y)) :
    Narrowed x [{vs := [(d,t)]},{}] ft saved clean k y (RawMachine.binary clean ok d v) := by
  cases ok <;> cases run
  · exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
  · exact ⟨_,_,_,_,rfl,scope,rfl,inv.put d v,cover⟩

theorem test {i j d}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live) :
    (narrow env x es.length (.brLt i j d) = some (z,ls) →
      RawMachine.narrow prog ft choice r (.brLt i j d) = some (k,y) →
      Narrowed z ls ft saved clean k y (RawMachine.narrow prog ft choice clean (.brLt i j d))) ∧
    (narrow env x es.length (.brLe i j d) = some (z,ls) →
      RawMachine.narrow prog ft choice r (.brLe i j d) = some (k,y) →
      Narrowed z ls ft saved clean k y (RawMachine.narrow prog ft choice clean (.brLe i j d))) := by
  constructor
  all_goals
    intro nar run
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    obtain ⟨_,gd,nar⟩ := option_bind_some nar
    cases nar
    have vi : x.val i = some env.word := of_decide_eq_true (passedGuard gd)
    obtain ⟨v,hv,run⟩ := option_bind_some run
    obtain ⟨w,hw,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.word (scope.mem vi),inv.word (scope.mem read),hv,hw]
    exact binary inv cover scope run

theorem ordinary
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live)
    (nar : narrow env x es.length c = some (z,ls))
    (run : RawMachine.narrow prog ft choice r c = some (k,y))
    (pick : ∃ b, listGet ls k = some b)
    (simple : match c with
      | .brLtIdx .. | .brAllocCell .. | .brMatch .. | .brOpenPack .. | .brSpawn .. => False
      | _ => True) :
    Narrowed z ls ft saved clean k y (RawMachine.narrow prog ft choice clean c) := by
  cases c <;> try contradiction
  case brLt => exact (test inv cover scope).1 nar run
  case brLe => exact (test inv cover scope).2 nar run
  case brHasFeat f d =>
    cases nar
    have same := congrArg RawState.caps inv.same
    change r.caps = clean.caps at same
    rw [RawMachine.narrow,same] at run
    cases run
    rw [RawMachine.narrow]
    cases clean.caps f <;> exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
  case brSwitch i n =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i rep
    cases rep <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨b,hit⟩ := pick
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans hit)
    have eq := (List.mem_replicate.mp mem).2
    subst b
    obtain ⟨v,get,run⟩ := option_bind_some run
    cases run
    rw [RawMachine.narrow,inv.word (scope.mem read),get]
    exact ⟨_,_,_,_,hit,scope,rfl,inv,cover⟩
  case brNz i d =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    obtain ⟨v,hv,run⟩ := option_bind_some run
    obtain ⟨_,ty,run⟩ := option_bind_some run
    cases ty.symm.trans (scope.agrees _ _ read)
    rw [RawMachine.narrow,inv.word (scope.mem read),hv,scope.agrees _ _ read]
    cases t <;> try contradiction
    case bits rep =>
      cases rep <;> try contradiction
      obtain ⟨_,_,nar⟩ := option_bind_some nar
      cases nar
      exact binary inv cover scope run
    cases nar
    exact binary inv cover scope run
  case brTakeBytes i size m one tail =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i stride l h
    cases stride <;> try contradiction
    rename_i stride; cases stride <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨v,get,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.word (scope.mem read),get]
    dsimp only [Bind.bind,Option.bind]
    try dsimp only at run
    split at run
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨_,bind,run⟩ := option_bind_some run
      cases run
      obtain ⟨_,bd,bis⟩ := inv.bind bind
      rw [bd]
      obtain ⟨_,_,fin⟩ := option_bind_some bd
      cases fin
      exact ⟨_,_,_,_,rfl,scope,rfl,bis,cover⟩
    · rename_i h
      rw [ite_eq_right h]
      cases run
      exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
  case brUnconsLen i m eq one tail =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    cases nar
    obtain ⟨v,get,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.word (scope.mem read),get]
    dsimp only [Bind.bind,Option.bind]
    try dsimp only at run
    split at run
    · rename_i h
      rw [ite_eq_left h]
      cases run
      exact ⟨_,_,_,_,rfl,scope,rfl,inv.put _ _,cover⟩
    · rename_i h
      rw [ite_eq_right h]
      obtain ⟨_,bind,run⟩ := option_bind_some run
      cases run
      obtain ⟨_,bd,bis⟩ := inv.bind bind
      rw [bd]
      obtain ⟨_,_,fin⟩ := option_bind_some bd
      cases fin
      exact ⟨_,_,_,_,rfl,scope,rfl,bis,cover⟩
  case brDivLen i stride d =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i n l h
    cases n <;> try contradiction
    rename_i n
    cases n <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨v,hv,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.word (scope.mem read),hv]
    exact binary inv cover scope run
  case brAligned i al d =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty own l h
    cases own <;> try contradiction
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨v,hv,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.addrNat (scope.mem read),hv]
    exact binary inv cover scope run
  case brAdj i n j d =>
    obtain ⟨t,ri,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty own l h
    cases own <;> try contradiction
    obtain ⟨t,rj,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty' own' l' h'
    cases own' <;> try contradiction
    obtain ⟨_,gd,nar⟩ := option_bind_some nar
    cases nar
    have rn : x.val n = some (.len 1 l h) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).2
    obtain ⟨⟨_,_⟩,pi,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,pj,run⟩ := option_bind_some run
    obtain ⟨_,hv,run⟩ := option_bind_some run
    rw [RawMachine.narrow,inv.ptr (scope.mem ri),inv.ptr (scope.mem rj),inv.word (scope.mem rn),pi,pj,hv]
    exact binary inv cover scope run
  case brPoolCastPod ty i j d n =>
    obtain ⟨t,read,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i src own l h
    cases own <;> try contradiction
    obtain ⟨_,gd,nar⟩ := option_bind_some nar
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp g
    have vj : x.val j = some (.len 1 l h) := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
    obtain ⟨_,size,run⟩ := option_bind_some run
    obtain ⟨_,align,run⟩ := option_bind_some run
    obtain ⟨_,hv,run⟩ := option_bind_some run
    rw [RawMachine.narrow,size,align,inv.word (scope.mem vj),inv.addrNat (scope.mem read),hv]
    dsimp only [Bind.bind,Option.bind]
    try dsimp only at run
    split at run
    · rename_i byte
      rw [ite_eq_left byte,inv.regs.agree _ (scope.mem read)]
      obtain ⟨_,get,run⟩ := option_bind_some run
      rw [get]
      dsimp only [Bind.bind,Option.bind]
      split at run
      · rename_i yes
        rw [ite_eq_left yes]
        obtain ⟨_,bind,run⟩ := option_bind_some run
        cases run
        obtain ⟨_,bd,bis⟩ := inv.bind bind
        rw [bd]
        obtain ⟨_,_,fin⟩ := option_bind_some bd
        cases fin
        exact ⟨_,_,_,_,rfl,scope,rfl,bis,cover⟩
      · rename_i no
        rw [ite_eq_right no]
        cases run
        exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
    rename_i large
    rw [ite_eq_right large]
    obtain ⟨_,ha,run⟩ := option_bind_some run
    rw [ha]
    dsimp only [Bind.bind,Option.bind]
    try dsimp only at run
    split at run
    · rename_i h
      rw [ite_eq_left h]
      cases run
      exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
    · rename_i h
      rw [ite_eq_right h]
      obtain ⟨_,get,run⟩ := option_bind_some run
      obtain ⟨_,bind,run⟩ := option_bind_some run
      cases run
      obtain ⟨_,bd,bis⟩ := inv.bind bind
      rw [inv.regs.agree _ (scope.mem read),get]
      dsimp only [Bind.bind,Option.bind]
      rw [bd]
      obtain ⟨_,_,fin⟩ := option_bind_some bd
      cases fin
      exact ⟨_,_,_,_,rfl,scope,rfl,bis,cover⟩

theorem indices {i j len l h low one high rem}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live)
    (nar : narrow env x es.length (.brLtIdx i j len l h low one high rem) = some (z,ls))
    (ag : ∀ i v, z.val i = some v → ft.valTy i = some v)
    (run : RawMachine.narrow prog ft choice r (.brLtIdx i j len l h low one high rem) = some (k,y)) :
    Narrowed z ls ft saved clean k y
      (RawMachine.narrow prog ft choice clean (.brLtIdx i j len l h low one high rem)) := by
  obtain ⟨t,read,nar⟩ := option_bind_some nar
  cases t <;> try contradiction
  rename_i stride first stop
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  obtain ⟨u,fr,nar⟩ := option_bind_some nar
  obtain ⟨_,bind,nar⟩ := option_bind_some nar
  cases nar
  let mid := if x.stackPos.contains first.baseVar || x.stackPos.contains stop.baseVar
    then {u with stackPos := l :: h :: u.stackPos} else u
  have vs : mid.vs = x.vs := by
    have eq := congrArg Ctx.vs (Ctx.fresh_inv fr).2.2
    unfold mid; split <;> exact eq
  have cur : LiveScope mid ft live := scope.rebase (by intro j; rw [Ctx.val,vs]; rfl)
  obtain ⟨_,_,fold⟩ := option_bind_some bind
  obtain ⟨after,_⟩ := cur.valFold fold ag
  obtain ⟨gi,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have vi : x.val i = some (.idx stride first stop) := of_decide_eq_true gi
  have vj : x.val j = some (.idx stride first stop) := of_decide_eq_true gj
  obtain ⟨v,hv,run⟩ := option_bind_some run
  obtain ⟨w,hw,run⟩ := option_bind_some run
  obtain ⟨size,sz,run⟩ := option_bind_some run
  obtain ⟨_,splitIdx,run⟩ := option_bind_some run
  obtain ⟨_,bd,bis⟩ := inv.bind splitIdx
  rw [RawMachine.narrow,inv.word (scope.mem read),inv.word (scope.mem vi),inv.word (scope.mem vj),
    hv,hw,sz]
  dsimp only [Bind.bind,Option.bind]
  unfold RawMachine.splitIndex
  rw [bd]
  dsimp only [Option.bind]
  obtain ⟨_,_,done⟩ := option_bind_some bd
  cases done
  split at run
  · rename_i eq
    rw [ite_eq_left eq]
    cases run
    exact ⟨_,_,_,_,rfl,after,rfl,bis,cover⟩
  · rename_i eq
    rw [ite_eq_right eq]
    split at run <;> rename_i cmp
    · rw [ite_eq_left cmp]
      cases run
      exact ⟨_,_,_,_,rfl,after,rfl,bis.put _ _,cover⟩
    · rw [ite_eq_right cmp]
      cases run
      exact ⟨_,_,_,_,rfl,after,rfl,bis.put _ _,cover⟩

theorem allocation {i j minA cell lo hi len ptr al mem base}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live)
    (nar : narrow env x es.length (.brAllocCell i j minA cell lo hi len ptr al mem base) = some (z,ls))
    (run : RawMachine.narrow prog ft choice r (.brAllocCell i j minA cell lo hi len ptr al mem base) =
      some (k,y)) :
    Narrowed z ls ft saved clean k y
      (RawMachine.narrow prog ft choice clean (.brAllocCell i j minA cell lo hi len ptr al mem base)) := by
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨g,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have vi : x.val i = some .nz := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  have vj : x.val j = some env.word := of_decide_eq_true gj
  obtain ⟨w,hw,run⟩ := option_bind_some run
  rw [RawMachine.narrow,inv.word (scope.mem vi),inv.word (scope.mem vj),hw,← inv.addr]
  dsimp only [Bind.bind,Option.bind]
  dsimp only at run
  split at run
  · rename_i fail
    rw [ite_eq_left fail]
    cases run
    exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
  · rename_i ok
    rw [ite_eq_right ok]
    obtain ⟨v,hv,run⟩ := option_bind_some run
    rw [hv]
    dsimp only [Option.bind]
    let addr := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)
    unfold RawMachine.allocate at run ⊢
    rw [← inv.heap,← inv.addr]
    cases alloc : r.heap.allocBlock prog.wordWidth addr v.toNat w.toNat false with
    | none =>
      unfold addr at alloc
      rw [alloc] at run
      cases run
      exact ⟨_,_,_,_,rfl,scope,rfl,inv,cover⟩
    | some p =>
      obtain ⟨l,g⟩ := p
      have covered := cover.alloc ((congrArg (fun h : RawHeap => h.allocBlock prog.wordWidth addr v.toNat w.toNat false)
        inv.heap.symm).trans alloc)
      have next : RegBisim live ssa saved {r with heap := g,nextAddr := max r.nextAddr (addr+v.toNat)}
          {clean with heap := g,nextAddr := max r.nextAddr (addr+v.toNat)} :=
        ⟨inv.scope,inv.regs,inv.frames,congrArg (fun st : RawState =>
          {st with heap := g,nextAddr := max r.nextAddr (addr+v.toNat)}) inv.same⟩
      unfold addr at alloc
      rw [alloc] at run
      cases run
      exact ⟨_,_,_,_,rfl,scope,rfl,((next.put len (RawMachine.num v.toNat)).put ptr (.ptr l 0)).put al .zeroSlot,
        covered⟩

theorem packArm {pd pid ps pv tag src tok deps owner}
    (inv : RegBisim live ssa saved r clean)
    (scope : LiveScope x ft live)
    (inp : packIn x pd pid ps pv tag src tok = some (deps,owner,z)) :
    RawMachine.packArm clean tag src pd.disc = RawMachine.packArm r tag src pd.disc := by
  have vis := (scope.packIn inp).1
  cases disc : pd.disc with
  | unit => rfl
  | tag =>
    cases tag with
    | none => rfl
    | some i =>
      obtain ⟨_,_,go⟩ := option_bind_some inp
      dsimp only at go
      cases read : x.val i <;> rw [read] at go
      · cases go
      · rw [RawMachine.packArm,RawMachine.packArm]
        dsimp only [Bind.bind,Option.bind]
        rw [inv.word (scope.mem read)]
  | nicheNull j | nicheZero j =>
    rw [RawMachine.packArm,RawMachine.packArm]
    cases hit : listGet src j with
    | none => rfl
    | some i =>
      have mem := vis i (List.mem_of_getElem? ((listGet_eq ..).symm.trans hit))
      dsimp only [Bind.bind,Option.bind]
      first | rw [inv.word mem] | rw [inv.regs.agree _ mem]

theorem openPack {pid ps pv tag src tok specs b}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live) (idx : Verify.index prog = some env)
    (nar : narrow env x es.length (.brOpenPack pid ps pv tag src tok specs) = some (z,ls))
    (hit : listGet ls k = some b)
    (run : RawMachine.narrow prog ft choice r (.brOpenPack pid ps pv tag src tok specs) = some (k,y)) :
    Narrowed z ls ft saved clean k y
      (RawMachine.narrow prog ft choice clean (.brOpenPack pid ps pv tag src tok specs)) := by
  obtain ⟨pd,get,nar⟩ := option_bind_some nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨⟨deps,o,z⟩,inp,nar⟩ := option_bind_some nar
  obtain ⟨_,map,done⟩ := option_bind_some nar
  cases done
  obtain ⟨⟨ar,spec⟩,pair,step⟩ := CursorPass.mapAt map hit
  obtain ⟨ha,hs⟩ := CursorPass.zipped pair
  have pdOk := (Verify.index_packs idx pid).symm.trans get
  let bind := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (SoundnessMemPack.Opening.projectArm env ar ps spec.binders deps o >>= bind) = some b := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold SoundnessMemPack.Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨_,_,_⟩,_,edge⟩ := option_bind_some norm
  obtain ⟨_,_,edge⟩ := option_bind_some edge
  obtain ⟨_,len,edge⟩ := option_bind_some edge
  cases edge
  have both := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (passedGuard len)).1
  obtain ⟨visible,scope'⟩ := scope.packIn inp
  obtain ⟨_,pd',run⟩ := option_bind_some run
  cases pd'.symm.trans pdOk
  obtain ⟨_,route,run⟩ := option_bind_some run
  obtain ⟨_,chosen,run⟩ := option_bind_some run
  obtain ⟨_,unpack,run⟩ := option_bind_some run
  cases run
  cases chosen.symm.trans ((listGet_eq ..).trans hs)
  obtain ⟨vs,read,bind⟩ := option_bind_some unpack
  obtain ⟨_,bd,bis⟩ := inv.bind bind
  obtain ⟨_,_,done⟩ := option_bind_some bd
  cases done
  rw [RawMachine.narrow,pdOk]
  dsimp only [Bind.bind,Option.bind]
  rw [packArm inv scope inp,route]
  dsimp only
  rw [(listGet_eq ..).trans hs]
  dsimp only [RawMachine.unpack]
  unfold RawMachine.values at read ⊢
  rw [inv.regs.reads (fun i m => visible i (List.mem_of_mem_take m)),read]
  dsimp only [Bind.bind,Option.bind]
  rw [bd]
  refine ⟨_,_,(spec.valDsts ++ spec.zeroWitDsts).reverse ++ ssa,_,hit,scope',rfl,?_,cover⟩
  dsimp only
  rw [LexicalCall.zipNames both]
  exact bis

open Branch

theorem fields {ps owner l loc off} {xs : List Projection} {vs}
    (inv : RegBisim live ssa saved r clean)
    (run : xs.mapM (fun ((u,v),f) => do
      let (a,b) ← fieldVals env ps owner l f
      return [(u,a),(v,b)]) = some vs) :
    RegBisim ((vs.flatten.map Prod.fst).reverse ++ live)
      ((vs.flatten.map Prod.fst).reverse ++ ssa) saved (fieldsAt loc off r xs) (fieldsAt loc off clean xs) ∧
      (fieldsAt loc off clean xs).heap = clean.heap := by
  induction xs generalizing r clean live ssa vs with
  | nil => cases run; exact ⟨inv,rfl⟩
  | cons p xs ih =>
    obtain ⟨⟨d,w⟩,field⟩ := p
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,run⟩ := option_bind_some run
    cases run
    obtain ⟨⟨_,_⟩,get,hd⟩ := option_bind_some hd
    cases hd
    rw [List.flatten_cons,List.map_append,List.reverse_append,List.append_assoc,List.append_assoc]
    exact ih ((inv.put d (.ptr loc (off+field.off))).put w .zeroSlot) tl

theorem matchArm {tid i one cap specs b}
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (scope : LiveScope x ft live) (index : Verify.index prog = some env)
    (nar : narrow env x es.length (.brMatch tid i one cap specs) = some (z,ls))
    (hit : listGet ls k = some b)
    (run : RawMachine.matchArm prog ft r tid i specs = some (k,y)) :
    Narrowed z ls ft saved clean k y (RawMachine.matchArm prog ft clean tid i specs) := by
  obtain ⟨⟨ty,own,l,h⟩,ad,nar⟩ := option_bind_some nar
  cases ty <;> try contradiction
  obtain ⟨cl,get,nar⟩ := option_bind_some nar
  obtain ⟨_,gd,nar⟩ := option_bind_some nar
  obtain ⟨t,read,ad⟩ := option_bind_some ad
  cases t <;> try contradiction
  obtain ⟨_,_,ad⟩ := option_bind_some ad
  obtain ⟨_,_,ad⟩ := option_bind_some ad
  cases ad
  have ty := scope.agrees _ _ read
  rw [RawMachine.matchArm,ty] at run ⊢
  dsimp only [Bind.bind,Option.bind] at run ⊢
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  obtain ⟨_,decl,run⟩ := option_bind_some run
  obtain ⟨⟨loc,off⟩,ptr,run⟩ := option_bind_some run
  obtain ⟨bs,bytes,run⟩ := option_bind_some run
  obtain ⟨idx,disc,run⟩ := option_bind_some run
  obtain ⟨ar,ha,rest⟩ := option_bind_some run
  rw [inv.ptr (scope.mem read),← inv.heap,guarded,decl,ptr]
  dsimp only [Bind.bind,Option.bind]
  rw [bytes]
  dsimp only [Bind.bind,Option.bind]
  rw [disc]
  dsimp only [Bind.bind,Option.bind]
  rw [ha]
  rw [index_layouts index] at get
  cases decl.symm.trans get
  have run := rest
  cases own <;> cases specs <;> try contradiction
  · obtain ⟨spec,atSpec,run⟩ := option_bind_some run
    cases run
    obtain ⟨v,read,nar⟩ := option_bind_some nar
    cases v <;> try contradiction
    obtain ⟨_,use,nar⟩ := option_bind_some nar
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    obtain ⟨_,map,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨⟨_,_⟩,_,edge⟩ := CursorPass.mapAt map hit
    obtain ⟨_,_,bind⟩ := option_bind_some edge
    obtain ⟨_,_,bind⟩ := option_bind_some bind
    cases bind
    have vs := Ctx.take_preserves_vs (Ctx.useC_iff.mp use)
    dsimp only [Bind.bind,Option.bind]
    rw [atSpec]
    exact ⟨_,_,_,_,hit,scope.rebase (by intro i; unfold Ctx.val; rw [vs]),rfl,inv,cover⟩
  · obtain ⟨ds,atSpec,run⟩ := option_bind_some run
    obtain ⟨_,check,run⟩ := option_bind_some run
    cases run
    obtain ⟨_,_,nar⟩ := option_bind_some nar
    obtain ⟨_,map,nar⟩ := option_bind_some nar
    cases nar
    obtain ⟨⟨_,_⟩,pair,edge⟩ := CursorPass.mapAt map hit
    obtain ⟨hd,harm⟩ := CursorPass.zipped pair
    cases hd.symm.trans ((listGet_eq ..).symm.trans atSpec)
    cases harm.symm.trans ((listGet_eq ..).symm.trans ha)
    obtain ⟨_,_,edge⟩ := option_bind_some edge
    obtain ⟨_,fs,edge⟩ := option_bind_some edge
    cases edge
    dsimp only [Bind.bind,Option.bind]
    rw [atSpec]
    dsimp only
    rw [check]
    obtain ⟨bis,heap⟩ := fields (loc := loc) (off := off) inv fs
    exact ⟨_,_,_,_,hit,scope,rfl,bis,heap.symm ▸ cover⟩

theorem branch
    (inv : RegBisim live ssa saved r clean) (cover : StackCovered clean.heap clean.hwStack clean.callStack)
    (b : BranchAt prog ct a ft live ssa es c env tab x z ls)
    (run : RawMachine.narrow prog ft choice r c = some (k,y))
    (pick : ∃ e, listGet es k = some e) :
    Narrowed z ls ft saved clean k y (RawMachine.narrow prog ft choice clean c) := by
  obtain ⟨_,pick⟩ := pick
  obtain ⟨arm,_,hit,_⟩ := CursorPass.corresponding b.checked.trace b.nar pick
  have scope := b.checked.scope
  cases c with
  | brSpawn => cases b.safe.1
  | brOpenPack => exact openPack inv cover scope b.checked.index b.nar hit run
  | brMatch => exact matchArm inv cover scope b.checked.index b.nar hit run
  | brAllocCell => exact allocation inv cover scope b.nar run
  | brLtIdx =>
    refine indices inv cover scope b.nar ?_ run
    obtain ⟨_,_,_,check,ag,_⟩ := b.checked.trace.branch_inv
    cases check.symm.trans b.nar
    rw [b.checked.raw]
    exact CursorPass.agree ag
  | _ => exact ordinary inv cover scope b.nar run ⟨_,hit⟩ trivial

theorem scopeAfter {b : Verify.Arm} {w f e}
    (ctx : CursorPass.ArmContext env f tab z b e w) (raw : ft = tab.toRaw)
    (before : LiveScope z ft live) :
    LiveScope w ft ((b.vs.map Prod.fst).reverse ++ live) := by
  refine ⟨?_,?_⟩
  · intro j
    rw [ctx.domain,List.mem_append,List.mem_reverse,before.names]
  · rw [raw]
    exact CursorPass.agree ctx.trace.agrees

open VerifiedSite

theorem address {i v} (wf : clean.heap.wellFormed .w64 = true)
    (addr : RawMachine.addrNat clean i = some v) :
    v < 2^64 ∧ ∃ val, clean.regs.find? i = some val ∧ WordImage clean.heap val (UInt64.ofNat v) := by
  obtain ⟨⟨l,off⟩,ptr,addr⟩ := option_bind_some addr
  obtain ⟨b,get,addr⟩ := option_bind_some addr
  obtain ⟨_,gd,addr⟩ := option_bind_some addr
  cases addr
  obtain ⟨val,read,ptr⟩ := option_bind_some ptr
  cases val <;> try contradiction
  cases ptr
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left (passedGuard gd) _) (block_geometry wf get).2.2.1,
    _,read,.ptr ⟨b,get,rfl⟩⟩

/-- The spill contains a pointer even when a byte-aligned cast never tests its address. -/
theorem poolPointer {ty i j d n}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brPoolCastPod ty i j d n) es) :
    ∃ v, RawMachine.addrNat r i = some v := by
  obtain ⟨t,_,_,_,_,act,rfl,_⟩ := h.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,_,_,nar,_⟩ := tr.branch_inv
  obtain ⟨src,read,nar⟩ := option_bind_some nar
  cases src <;> try contradiction
  rename_i u owner lo hi
  cases owner <;> try contradiction
  obtain ⟨val,get,sat,_⟩ := act.act.regsSat _ _ read
  cases val <;> try contradiction
  obtain ⟨_,_,_,_,block,_,_,_,le,bd,_⟩ := sat
  exact ⟨_,SoundnessBranch.addressOf (h := sc.heap) get block (Nat.le_trans le bd)⟩

theorem adjacent {i n j d left right vi vj v}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brAdj i n j d) es)
    (pi : RawMachine.ptr r i = some (left,vi)) (pj : RawMachine.ptr r j = some (right,vj))
    (hv : RawMachine.word r n = some v) :
    left = right ∧ ∃ b, clean.heap.getBlock left = some b ∧
      b.baseAddr+vi+v.toNat < 2^64 ∧ b.baseAddr+vj < 2^64 := by
  obtain ⟨t,_,_,a',_,act,rfl,_⟩ := h.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,_,_,nar,_⟩ := tr.branch_inv
  obtain ⟨t1,ri,nar⟩ := option_bind_some nar
  cases t1 <;> try contradiction
  rename_i ty own l hi
  cases own <;> try contradiction
  rename_i cell
  obtain ⟨t2,rj,nar⟩ := option_bind_some nar
  cases t2 <;> try contradiction
  rename_i ty' own' l' h'
  cases own' <;> try contradiction
  obtain ⟨_,gd,_⟩ := option_bind_some nar
  obtain ⟨same,len⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  obtain ⟨ce,_,_⟩ := of_decide_eq_true same
  cases ce
  have vn : a'.ctx.val n = some (.len 1 l hi) := of_decide_eq_true len
  obtain ⟨u,read,sat,_⟩ := act.act.regsSat _ _ ri
  obtain ⟨u',read',sat',_⟩ := act.act.regsSat _ _ rj
  obtain ⟨w,readW,valid,_⟩ := act.act.regsSat _ _ vn
  unfold RawMachine.ptr at pi pj
  unfold RawMachine.word at hv
  dsimp only [Solo.project] at pi pj hv
  rw [read] at pi
  rw [read'] at pj
  rw [readW] at hv
  cases u <;> try contradiction
  cases u' <;> try contradiction
  cases w <;> try contradiction
  cases pi; cases pj; cases hv
  obtain ⟨b,stop,_,_,get,own,first,last,_,le,_⟩ := sat
  obtain ⟨b',_,_,_,get',own',_,_,le',bd',_⟩ := sat'
  have ci : a'.inst.evalNom .cell cell = some b.loc := own
  have cj : a'.inst.evalNom .cell cell = some b'.loc := own'
  rw [← h.bisim.heap]
  obtain ⟨loc,_,bound,_⟩ := block_geometry (SoundnessBranch.context act).heap.heap.geometry get
  have bound := Nat.lt_of_lt_of_le bound prog.wordWidth.maxAddr_le_u64
  have same := loc.symm.trans ((Option.some.inj (ci.symm.trans cj)).trans
    (block_geometry (SoundnessBranch.context act).heap.heap.geometry get').1)
  cases same
  cases get.symm.trans get'
  obtain ⟨_,start,finish,_⟩ := valid
  cases start.symm.trans first
  rw [Nat.one_mul] at finish
  cases finish.symm.trans last
  refine ⟨rfl,_,get,?_,Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans le' bd') _) bound⟩
  rw [Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) bound

theorem indexBound {i j len l h low one high rem v w size}
    (seed : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brLtIdx i j len l h low one high rem) es)
    (vi : RawMachine.word r i = some v) (wj : RawMachine.word r j = some w)
    (sz : RawMachine.word r len = some size) :
    v.toNat < size.toNat ∧ w.toNat < size.toNat := by
  obtain ⟨t,_,_,a',_,act,rfl,_⟩ := seed.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,_,_,nar,_⟩ := tr.branch_inv
  obtain ⟨ty,read,nar⟩ := option_bind_some nar
  cases ty <;> try contradiction
  rename_i stride first stop
  obtain ⟨_,gd,_⟩ := option_bind_some nar
  obtain ⟨gi,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have bound {p n} (slot : a'.ctx.val p = some (.idx stride first stop))
      (raw : RawMachine.word (Solo.project sc t t.expr) p = some n) : n.toNat < size.toNat := by
    obtain ⟨val,get,sat,_⟩ := act.act.regsSat _ _ slot
    obtain ⟨word,rd,valid,_⟩ := act.act.regsSat _ _ read
    unfold RawMachine.word at raw sz
    dsimp only [Solo.project] at raw sz
    rw [get] at raw
    rw [rd] at sz
    cases val <;> try cases raw
    cases word <;> try cases sz
    obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sat
    obtain ⟨_,first,last',_,_⟩ := valid
    cases Option.some.inj (first.symm.trans hb)
    have same := Nat.eq_of_mul_eq_mul_left pos
      (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
    subst count
    exact le
  exact ⟨bound (of_decide_eq_true gi) vi,bound (of_decide_eq_true gj) wj⟩

theorem allocWords {i j minA cell lo hi len ptr al mem base}
    (seed : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch (.brAllocCell i j minA cell lo hi len ptr al mem base) es) :
    ∃ v w, RawMachine.word r i = some v ∧ RawMachine.word r j = some w := by
  obtain ⟨t,_,_,a',_,act,rfl,_⟩ := seed.select wf solo budget
  have tr := act.trace
  change t.expr = _ at eq
  rw [eq] at tr
  obtain ⟨_,_,_,nar,_⟩ := tr.branch_inv
  obtain ⟨_,gd,_⟩ := option_bind_some nar
  obtain ⟨g,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have vi : a'.ctx.val i = some .nz := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  have vj := of_decide_eq_true gj
  obtain ⟨u,read,sat,_⟩ := act.act.regsSat _ _ vi
  obtain ⟨u',read',sat',_⟩ := act.act.regsSat _ _ vj
  cases u <;> try contradiction
  cases u' <;> try contradiction
  unfold RawMachine.word
  dsimp only [Solo.project]
  rw [read,read']
  exact ⟨_,_,rfl,rfl⟩

theorem allocLive {i j minA cell lo hi len ptr al mem base}
    (scope : LiveScope x ft live)
    (nar : narrow env x es.length (.brAllocCell i j minA cell lo hi len ptr al mem base) = some (z,ls)) :
    i ∈ live ∧ j ∈ live := by
  obtain ⟨_,gd,_⟩ := option_bind_some nar
  obtain ⟨g,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
  have vi : x.val i = some .nz := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  have vj : x.val j = some env.word := of_decide_eq_true gj
  exact ⟨scope.mem vi,scope.mem vj⟩

theorem inputs {e mid}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (eq : r.expr = .branch c es)
    (b : BranchAt prog ct a ft live ssa es c env tab x z ls)
    (run : RawMachine.narrow prog ft choice clean c = some (k,mid))
    (pick : listGet es k = some e) :
    NarrowInputs prog q ft clean a es c := by
  obtain ⟨site,ctrl⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  have regs := h.bisim.regs
  have scope := b.checked.scope
  cases c with
  | brSpawn => cases b.safe.1
  | brHasFeat f d =>
    have same := congrArg RawState.caps h.bisim.same
    change r.caps = clean.caps at same
    have nar := b.nar
    cases nar
    refine ⟨by rw [← same,solo.baseline],b.data (b := {}) rfl ?_⟩
    intro o pre u tst cur entry
    cases entry
    exact ⟨rfl,b.retains regs tst cur (fun _ m => nomatch m)⟩
  | brSwitch =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.switch regs read site
  | brNz =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.nz regs read
  | brLt | brLe =>
    obtain ⟨_,vi,run⟩ := option_bind_some run
    obtain ⟨_,wj,_⟩ := option_bind_some run
    first | exact (BranchAt.compare regs vi wj).1 b | exact (BranchAt.compare regs vi wj).2 b
  | brTakeBytes =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.takeBytes regs read
  | brUnconsLen =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.uncons regs read
  | brDivLen =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.divLen regs read site
  | brAligned =>
    obtain ⟨_,read,_⟩ := option_bind_some run
    exact b.aligned regs read (address ctrl.sim.heap.wellFormed read).1 site
  | brPoolCastPod =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,word,run⟩ := option_bind_some run
    obtain ⟨_,addr⟩ := poolPointer h wf solo budget eq
    obtain ⟨_,read,_⟩ := option_bind_some b.nar
    rw [← h.bisim.addrNat (scope.mem read)] at addr
    obtain ⟨lt,_,get,image⟩ := address ctrl.sim.heap.wellFormed addr
    exact b.cast regs addr lt get image word site
  | brAdj i n j d =>
    obtain ⟨t,ri,nar⟩ := option_bind_some b.nar
    cases t <;> try contradiction
    rename_i ty own l hi
    cases own <;> try contradiction
    obtain ⟨t,rj,nar⟩ := option_bind_some nar
    cases t <;> try contradiction
    rename_i ty' own' l' h'
    cases own' <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some nar
    have vn : x.val n = some (.len 1 l hi) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (passedGuard gd)).2
    obtain ⟨⟨_,_⟩,pi,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,pj,run⟩ := option_bind_some run
    obtain ⟨_,word,_⟩ := option_bind_some run
    obtain ⟨same,_,blk,left,right⟩ := adjacent h wf solo budget eq
      ((h.bisim.ptr (scope.mem ri)).symm.trans pi) ((h.bisim.ptr (scope.mem rj)).symm.trans pj)
      ((h.bisim.word (scope.mem vn)).symm.trans word)
    cases same
    exact b.adj regs pi pj word blk left right
  | brLtIdx i j len l hi low one high rem =>
    obtain ⟨ty,read,nar⟩ := option_bind_some b.nar
    cases ty <;> try contradiction
    rename_i stride first stop
    obtain ⟨_,gd,_⟩ := option_bind_some nar
    obtain ⟨gi,gj⟩ := Bool.and_eq_true_iff.mp (passedGuard gd)
    have ri : x.val i = some (.idx stride first stop) := of_decide_eq_true gi
    have rj : x.val j = some (.idx stride first stop) := of_decide_eq_true gj
    obtain ⟨_,vi,run⟩ := option_bind_some run
    obtain ⟨_,wj,run⟩ := option_bind_some run
    obtain ⟨_,sz,_⟩ := option_bind_some run
    obtain ⟨lt,lt'⟩ := indexBound h wf solo budget eq
      ((h.bisim.word (scope.mem ri)).symm.trans vi) ((h.bisim.word (scope.mem rj)).symm.trans wj)
      ((h.bisim.word (scope.mem read)).symm.trans sz)
    exact b.index regs vi wj sz lt lt'
  | brAllocCell =>
    obtain ⟨_,_,vi,wj⟩ := allocWords h wf solo budget eq
    obtain ⟨mi,mj⟩ := allocLive scope b.nar
    exact b.alloc regs ((h.bisim.word mi).trans vi) ((h.bisim.word mj).trans wj) site ctrl
  | brMatch => exact b.matchInputs regs site run pick
  | brOpenPack => exact b.openInputs h wf solo budget eq run pick

end Narrowed
end NarrowShadow

section VerifyControl
open Verify
namespace VerifyFlow

/-- Ordinary verifier steps preserve both control tables and every live
value. Adapt the control projection of the stack proof in ConcProgress
to track the growing value array at the same time. -/
abbrev ScopeKey := Table Verify.Ports × Option Verify.Ports × Array (Option V)
def key (x : Ctx) : ScopeKey := (x.joins,x.loop,x.vs)

structure Ext (after before : ScopeKey) : Prop where
  joins : after.1 = before.1
  loop : after.2.1 = before.2.1
  size : before.2.2.size ≤ after.2.2.size
  known : ∀ i t, before.2.2.getD i none = some t → after.2.2.getD i none = some t

theorem Ext.refl {a : ScopeKey} : Ext a a := ⟨rfl,rfl,Nat.le_refl _,fun _ _ h => h⟩

theorem Ext.trans {a b c} (ab : Ext a b) (bc : Ext b c) : Ext a c :=
  ⟨ab.joins.trans bc.joins,ab.loop.trans bc.loop,Nat.le_trans bc.size ab.size,
    fun i t h => ab.known i t (bc.known i t h)⟩

theorem Ext.includes {x z : Ctx} {more} (ext : Ext (key z) (key x))
    (before : LiveScope x ft live) (after : LiveScope z ft more) :
    ∀ i ∈ live, i ∈ more := by
  intro i m
  obtain ⟨_,read⟩ := (before.names i).mp m
  exact after.mem (ext.known i _ read)

private def Post {α : Type} (P : α → Prop) (o : Option α) := ∀ v, o = some v → P v
private abbrev Keeps (x : Ctx) := Post (fun y => Ext (key y) (key x))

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

private theorem Post.fold {α β : Type} {k : β → ScopeKey} {ls : List α} {f : β → α → Option β}
    {x : β} (step : ∀ y a, Post (fun z => Ext (k z) (k y)) (f y a)) :
    Post (fun z => Ext (k z) (k x)) (ls.foldlM f x) := by
  induction ls generalizing x with
  | nil => exact Post.ret Ext.refl
  | cons a ls ih =>
    rw [List.foldlM_cons]
    exact (step x a).bind fun y eq z h => (ih z h).trans eq

end VerifyFlow
open VerifyFlow
local macro "argK" : tactic => `(tactic| (refine Post.any ?_; intro))
local macro "matchK" : tactic => `(tactic| (split <;> try exact Post.fail))
namespace VerifyFlow
namespace Scope
variable {x : Ctx} {env : Env}

private theorem val {i v} : Keeps x (x.bindV i v) := by
  intro y bind
  have b := bind
  obtain ⟨_,_,done⟩ := option_bind_some b
  cases done
  refine ⟨rfl,rfl,?_,?_⟩
  · dsimp only [key]; rw [Array.size_push]; exact Nat.le_succ _
  intro j t read
  have lt : j < x.vs.size := by
    change x.val j = some t at read
    unfold Ctx.val Array.getD at read
    split at read
    · assumption
    · contradiction
  rw [← (Ctx.bindV_inv bind).1] at lt
  exact (Ctx.bindV_val_ne bind (Nat.ne_of_lt lt)).trans read

private theorem cap {i v} : Keeps x (x.bindC i v) :=
  by
    refine Post.any ?_; intro
    split <;> repeat first | exact Post.ret Ext.refl | refine Post.any ?_; intro

private theorem take {i} : Post (fun t => Ext (key t.2) (key x)) (x.take i) :=
  Post.any fun _ => Post.ret Ext.refl

private theorem use {i t} : Keeps x (x.useC i t) :=
  take.bind fun _ eq => Post.any fun _ => Post.ret eq

private theorem fresh {q} : Keeps x (x.fresh q) :=
  Post.any fun _ => Post.any fun _ => Post.ret Ext.refl

private theorem vals {is ts} : Keeps x (x.bindVs is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => val

private theorem caps {is ts} : Keeps x (x.bindCs is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => cap

private theorem consume {is ts} : Keeps x (x.consume is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => use

private theorem pack {pd k ps pv tag slots tok dep owner} :
    Keeps x (packOut x pd k ps pv tag slots tok dep owner) := by
  refine Post.any ?_; intro
  refine fresh.bind fun y hy => ?_
  refine Post.bind (P := fun z => Ext (key z) (key y)) (Post.fold (k := key) fun _ _ => val) ?_
  intro z hz
  refine Post.bind (P := fun a => Ext (key a) (key z)) (Post.fold (k := key) fun _ _ => val) ?_
  intro a ha b h
  exact ((Post.fold (k := key) (fun _ _ => cap) b h).trans ha).trans (hz.trans hy)

private theorem unpack {pd k ps pv tag slots tok} :
    Post (fun a => Ext (key a.2.2) (key x)) (packIn x pd k ps pv tag slots tok) := by
  refine Post.any ?_; intro
  dsimp
  repeat first
    | exact Post.fail
    | exact Post.ret Ext.refl
    | refine Post.bind (P := fun z => Ext (key z) (key x)) (Post.fold (k := key) fun _ _ => use) ?_
      exact fun _ h => Post.ret h
    | refine Post.any ?_; (intro)
    | split

private theorem accessKey {r o c ts f out w} :
    Post (fun a => Ext (key a.2.2.2) (key x)) (access env x r o c ts f out w) := by
  refine Post.any ?_; rintro ⟨_,_,_,_⟩
  refine Post.any ?_; intro
  split
  · exact use.bind fun _ h => cap.bind fun _ e => Post.ret (e.trans h)
  · refine Post.any ?_; intro; split
    · refine Post.any ?_; intro; exact Post.ret Ext.refl
    · exact Post.fail
  · split
    · refine Post.any ?_; intro; exact Post.ret Ext.refl
    · split <;> (refine Post.any ?_; intro; exact Post.ret Ext.refl)
  · exact Post.fail

private theorem chain {o : Option Ctx} {y : Ctx} (k : Keeps y o) (eq : Ext (key y) (key x)) :
    Keeps x o := fun z h => (k z h).trans eq

local macro "takeK" : tactic => `(tactic| (refine Post.bind take ?_; rintro ⟨_,_⟩ _))
local macro "selectK" : tactic => `(tactic|
  (refine Post.bind take ?_; intro a; split <;> intro <;> try exact Post.fail))
local macro "endK" h:ident : tactic => `(tactic|
  (refine chain $h ?_; first | exact Ext.refl | assumption | (solve_by_elim [Ext.trans])))

private theorem divideKey {t i a b u v} : Keeps x (divide env x t i a b u v) := by
  takeK; iterate 4 argK
  refine Post.bind cap ?_; intro _ _
  argK; endK cap

private theorem appendKey {t i j k} : Keeps x (appendMem env x t i j k) := by
  takeK; takeK; (iterate 5 argK); endK cap

private theorem splitKey {i o fs ds t} : Keeps x (splitFields env x i o fs ds t) := by
  selectK; (iterate 4 argK); endK caps

private theorem joinKey {t c m fs ds o d ps a} :
    Keeps x (joinFields env x t c m fs ds o d ps a) := by
  argK; matchK; iterate 4 argK
  exact consume.bind fun _ h => chain cap h

private theorem phaseKey {b v o i r j} : Keeps x (phase env x b v o i r j) := by
  argK; matchK
  dsimp
  split <;> try exact Post.fail
  all_goals
    repeat first | exact use.bind fun _ h => chain cap h | argK

private theorem castKey {t dst r i j ps} : Keeps x (castMem env x t dst r i j ps) := by
  argK; matchK; selectK; argK
  dsimp
  repeat first
    | refine Post.bind val ?_; intro _ _; endK cap
    | argK
    | matchK

private theorem ghostKey (op : GhostOp) : Keeps x (ghost env x op) := by
  cases op with
  | castPosVal => (iterate 3 argK); exact val
  | castPosCap => argK; takeK; argK; argK; endK cap
  | alignWeaken => argK; matchK; argK; exact val
  | alignStep => argK; matchK; argK; matchK; argK; exact val
  | memSplit | reclaimSplit => exact divideKey
  | joinMem | joinReclaim => exact appendKey
  | splitCap => takeK; (iterate 5 argK); endK caps
  | joinCap => takeK; takeK; (iterate 5 argK); endK cap
  | dupImm => takeK; argK; endK caps
  | dropImm => takeK; argK; refine Post.ret ?_; assumption
  | splitFields | splitUninitVariant => exact splitKey
  | joinFields | joinVariant => exact joinKey
  | dropTag | padUninit | uninitPad | dropMem | emptyMem | poolDestroy | redeem =>
    selectK; argK; endK cap
  | castMem => exact castKey (ps := some (_,_))
  | uncastMem _ _ a =>
    cases a with
    | none => argK; matchK; argK; exact val
    | some a => cases a; exact castKey (ps := none)
  | brandNew => argK; endK cap
  | dropBrand => selectK; refine Post.ret ?_; assumption
  | poolNew => exact fresh.bind fun _ h => chain cap h
  | staticCap => unfold Verify.ghost; exact cap
  | deposit =>
    argK; matchK; selectK; argK
    split
    · argK; refine Post.bind val ?_; intro _ _; endK cap
    · matchK; argK; refine Post.bind val ?_; intro _ _; endK cap
  | reclaimUninit => argK; matchK; selectK; argK; endK cap
  | promoteAtomic | demoteAtomic => exact phaseKey

private theorem readKey {t ds pk d o} : Keeps x (dataOut env x t ds pk d o) := by
  unfold dataOut
  split
  · exact vals
  · argK; exact pack
  · exact Post.fail

private theorem writeKey {t vs tok} : Keeps x (dataIn env x t vs tok) := by
  unfold dataIn
  split
  · argK; exact Post.ret Ext.refl
  · matchK; argK; matchK; argK
    refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h; argK; exact Post.ret h
  · exact Post.fail

private theorem closureKey {d sid idx ptr o c xs} :
    Keeps x (closure env x d sid idx ptr o c xs) := by
  argK; matchK; argK; matchK; argK; matchK
  iterate 5 argK
  matchK; argK; exact val

private theorem allocKey {c l h a len r al} : Keeps x (alloc x c l h a len r al) :=
  Post.any fun _ => fresh.bind fun _ h => chain vals h

private theorem memKey (op : MemOp) : Keeps x (memory env x op) := by
  cases op <;> unfold Verify.memory
  case load | take =>
    refine Post.bind accessKey ?_; rintro ⟨_,_,_,_⟩ h; exact chain readKey h
  case store | put =>
    refine Post.bind accessKey ?_; rintro ⟨_,_,_,_⟩ h; exact chain writeKey h
  case putTag => argK; matchK; argK; argK; exact use.bind fun _ h => chain cap h
  case mkPack => (iterate 5 argK); exact consume.bind fun _ h => chain pack h
  case openPack =>
    argK; matchK
    refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h
    dsimp at h ⊢
    split
    · argK; argK
      exact fresh.bind fun _ a => vals.bind fun _ b => vals.bind fun _ c =>
        chain caps (c.trans (b.trans (a.trans h)))
    · argK
      exact fresh.bind fun _ a => vals.bind fun _ b => vals.bind fun _ c =>
        chain caps (c.trans (b.trans (a.trans h)))
  case splitCut | splitIdxPos =>
    argK; matchK; argK; refine Post.bind fresh ?_; intro y h
    split <;> exact chain vals h
  case lenJoin | ptrJoin => argK; matchK; argK; matchK; argK; exact val
  case lenBytes => argK; matchK; argK; exact val
  case oneLen => argK; matchK; exact val
  case zeroLen => argK; argK; split <;> first | exact val | exact Post.fail
  case ptrSplit => argK; matchK; argK; argK; exact vals
  case ptrField => argK; exact vals
  case pushStack =>
    argK; selectK; refine Post.bind allocKey ?_; intro _ _
    endK caps
  case popStack =>
    selectK; argK
    refine Post.bind use ?_; intro _ _
    refine Post.bind use ?_; intro _ _
    endK cap
  case freeCell => selectK; argK; endK use
  case staticPtr =>
    argK; refine Post.bind fresh ?_; intro _ h; argK; exact chain vals h
  case mkFnPtr => argK; argK; exact val
  case mkClosure => exact closureKey

private theorem atomKey {e ds pk dep} : Keeps x (atomOut env x e ds pk dep) := by
  unfold atomOut
  split
  · argK; exact vals
  · exact readKey

private theorem effectKey (op : EffectOp) : Keeps x (effects env x op) := by
  cases op with
  | ioEmit | mmioStore | cpuRelax => argK; exact Post.ret Ext.refl
  | mmioLoad => argK; exact val
  | atomicLoad => argK; argK; exact atomKey
  | atomicStore | atomicWaitEq => argK; argK; exact Post.ret Ext.refl
  | atomicRmw => argK; argK; exact Post.fold (k := key) fun _ _ => val
  | atomicCas => argK; argK; exact atomKey.bind fun _ h => chain val h
  | fence => argK; argK; exact vals

theorem instr (op : Instr) : Keeps x (step env x op) := by
  cases op with
  | pure => argK; exact val
  | ghost op => exact ghostKey op
  | mem op => exact memKey op
  | effect op => exact effectKey op

private theorem inputsKey {sig vs cs σ} : Keeps x (inputs x sig vs cs σ) :=
  Post.any fun _ => Post.any fun _ => consume

private theorem outKey {sig vs cs σ q} : Keeps x (outputs x sig vs cs σ q) := by
  argK; refine Post.bind fresh ?_; intro _ _
  refine Post.bind vals ?_; intro _ _
  argK; endK caps

theorem callerKey {t vs cs ds es σ q} : Keeps x (caller env x t vs cs ds es σ q) := by
  argK
  exact inputsKey.bind fun _ h => chain outKey h

theorem doneKey {port vs cs w} : Keeps x (complete x port vs cs w) :=
  Post.bind (P := fun y => Ext (key y) (key x)) (Post.any fun _ => Post.any fun _ => consume)
    fun _ h => Post.any fun _ => Post.ret h

theorem portsKey {vs cs q tc tp} : Keeps x (bindPorts env x vs cs q tc tp) := by
  refine Post.bind fresh ?_; intro y hy; argK
  refine Post.bind (P := fun z => Ext (key z) (key y)) ?_ ?_
  · exact Post.fold (k := key) fun _ _ => val
  · intro z hz; exact chain (Post.fold (k := key) fun _ _ => cap) (hz.trans hy)

theorem narrowKey {n} (op : NarrowCond) :
    Post (fun a => Ext (key a.1) (key x)) (narrow env x n op) := by
  cases op <;> unfold narrow
  case brHasFeat => exact Post.ret Ext.refl
  case brSwitch => argK; matchK; argK; exact Post.ret Ext.refl
  case brNz => argK; split <;> first | exact Post.fail | exact Post.ret Ext.refl | (argK; exact Post.ret Ext.refl)
  case brLt | brLe | brAligned | brDivLen | brTakeBytes => argK; matchK; argK; exact Post.ret Ext.refl
  case brUnconsLen => argK; matchK; exact Post.ret Ext.refl
  case brLtIdx =>
    argK; matchK; argK; refine Post.bind fresh ?_; intro _ h
    split <;> exact vals.bind fun _ e => Post.ret (e.trans h)
  case brAdj => argK; matchK; argK; matchK; argK; exact Post.ret Ext.refl
  case brPoolCastPod => argK; matchK; argK; argK; exact Post.ret Ext.refl
  case brAllocCell | brSpawn => argK; exact Post.ret Ext.refl
  case brMatch =>
    argK; matchK; argK; argK; split
    · argK; matchK; refine Post.bind use ?_; intro _ h; argK; argK; exact Post.ret h
    · argK; argK; exact Post.ret Ext.refl
    · exact Post.fail
  case brOpenPack =>
    argK; argK; refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h; argK; exact Post.ret h

end Scope
end VerifyFlow
end VerifyControl

section ArmAdvance
open Verify VerifiedSite
variable {env : Env} {x z : Ctx} {ls : List Verify.Arm} {k : Nat}
  {c : NarrowCond} {es : List Expr} {tab : FuncTypes}

theorem SeedX86.ScopeExt.arm {src dst l n o pre endOut}
    (ext : ScopeExt src dst)
    (run : armCursor prog src o c l n es k = some (pre,endOut)) :
    armCursor prog dst o c l n es k = some (pre,endOut) := by
  induction es generalizing o n k with
  | nil => cases k <;> cases run
  | cons hd tl ih =>
    cases k with
    | zero => exact run
    | succ k =>
      rw [armCursor] at run ⊢
      split at run
      · rename_i u entry
        split at run
        · rename_i body
          rw [ext.weaken body]
          exact ih run
        · cases run
      · cases run

theorem VerifiedSite.exactArm {e o pre dst}
    (pick : listGet es k = some e)
    (tst : test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok o)
    (cur : armCursor prog a.ctx o c a.cursor.labels.size 0 es k = some (pre,dst))
    (src : SeedX86.Scope)
    (lex : VerifiedSite prog (a.withScope src a.cursor) (.branch c es))
    (ext : ScopeExt src a.ctx) :
    VerifiedSite prog (a.withScope src dst) e ∧
    VerifiedSite prog (a.withScope a.ctx dst) e := by
  obtain ⟨_,_,testOk,lo,pfx,keep⟩ := lex.branch
  have g := Grows.test testOk
  have room := g.labels
  rw [(reserve_spec _ _).1] at room
  have start := (lex.start.trans (Grows.reserve _ _)).trans g
  obtain ⟨_,_,loc,_,_,_,_,ok⟩ := pickArm lo start lex.start.labels room pfx keep pick
  cases testOk.symm.trans tst
  cases (ext.arm loc).symm.trans cur
  exact ⟨ok,ok.weaken ext⟩

structure Along (x z : Ctx) (live ssa bound names : List VReg) (o dst : Out)
    (r y : RawState) : Prop extends Further x z live ssa bound names o dst where
  joins : z.joins = x.joins
  loop : z.loop = x.loop
  targets : y.joins = r.joins
  levels : y.joinLoops = r.joinLoops
  head : y.loopTarget = r.loopTarget

theorem VerifiedSite.branchBound {o pre dst e}
    (closed : prog.externs = []) (work : WorkBound prog a (.branch c es))
    (pick : listGet es k = some e)
    (tst : test prog (a.cursor.reserve es.length) a.cursor.labels.size es.length c = .ok o)
    (cur : armCursor prog a.ctx o c a.cursor.labels.size 0 es k = some (pre,dst)) :
    WorkBound prog (a.withScope a.ctx dst) e := by
  obtain ⟨stop,lo,le,inc⟩ := work
  rw [lower] at lo
  dsimp only at lo
  split at lo
  · cases lo
  dsimp only [Bind.bind, Except.bind] at lo
  rw [tst] at lo
  dsimp only at lo
  obtain ⟨_,body,fit,room⟩ := CursorPass.armBound closed
    (show lowerArms prog a.ctx o c a.cursor.labels.size 0 es = .ok stop from lo) cur pick
  exact ⟨_,body,Nat.le_trans fit le,room.trans inc⟩

theorem RunningSeed.armAdvance {src : SeedX86.Scope}
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .branch c es)
    (b : BranchAt prog ct a ft live ssa es c env tab x z ls)
    (lex : LexicalCode prog a x r src)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) :
    ∃ w post shadow t bound names, CheckedAt prog ct a.src ft bound y.expr env tab w ∧
      Separate post ∧ PhysExec q mm rt s (.running t) ∧
      RunningSeed rt.zone prog q types y shadow t (a.withScope a.ctx post) ft bound names saved ∧
      LexicalCode prog (a.withScope a.ctx post) w y src ∧
      Along x w live ssa bound names a.cursor post r y := by
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  dsimp only [Bind.bind,Option.bind] at go
  obtain ⟨⟨idx,mid⟩,nar,go⟩ := option_bind_some go
  obtain ⟨e,get,go⟩ := option_bind_some go
  cases go
  obtain ⟨arm,scope,_,shadow,sel,liveZ,run,bis,cover⟩ :=
    Narrowed.branch h.bisim h.covered b nar ⟨e,get⟩
  have input := Narrowed.inputs h wf solo budget eq b run get
  have room := h.bisim.budget b.width budget.toSufficientBudget b.closed
    (by intro i j m cell l hi len ptr al mem base arms he
        cases eq.symm.trans he
        exact Narrowed.allocLive b.checked.scope b.nar)
    (by intro _ _ _ _ _ _ _ _ he; cases eq.symm.trans he)
  obtain ⟨site,ctrl⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,regs,g,addr,post,t,hit,pin,phys,pos,keep,values,stable,img⟩ :=
    Tracked.runBranch (mm := mm) (rt := rt) site ctrl room input
  cases Option.some.inj (hit.symm.trans run)
  obtain ⟨o,pre,tst,cur⟩ := pin c ctrl.expr
  obtain ⟨_,w,_,_,names,sel',pick,ctx,visibleNames,prior,_,last,sep⟩ := b.cursor tst cur
  cases sel'.symm.trans sel
  cases pick.symm.trans get
  have original := lex.site
  rw [eq] at original
  obtain ⟨orig,body⟩ := VerifiedSite.exactArm get tst cur src original lex.ext
  have work := h.work
  rw [ctrl.expr] at work
  have fit := VerifiedSite.branchBound b.closed work get tst cur
  have next := Narrowed.scopeAfter ctx b.checked.raw liveZ
  let bound := (arm.vs.map Prod.fst).reverse ++ scope
  let target := {clean with regs := regs,heap := g,nextAddr := addr,expr := e}
  have rel : RegBisim bound names saved {mid with expr := e} target := by
    have old := bis.atExpr e
    refine ⟨?_,old.regs,old.frames,old.same⟩
    intro i mem
    obtain ⟨_,known⟩ := (next.names i).mp mem
    exact visibleNames _ _ known
  have here := body.here (q := q) (fid := clean.funcId) ctrl.linked
  have frame : SeedCells g t.sp a.fn.frameBytes clean.hwStack := by rw [keep.sp]; exact stable.cells ctrl.cells
  have frames : ActiveFrames rt.zone prog q types a g t saved clean.callStack := by
    obtain ⟨_,geom,rest⟩ := h.frames
    unfold ActiveFrames
    rw [keep.mem,keep.sp,keep.bp,keep.callers]
    exact ⟨_,geom.transport (fun _ _ => rfl),rest.transport stable (fun _ _ _ _ => rfl)⟩
  have after : RunningSeed rt.zone prog q types {mid with expr := e} target t
      (a.withScope a.ctx post) ft bound names saved := by
    refine ⟨rel,⟨⟨⟨ctrl.sim.program,?_,img,ctrl.sim.running,
      .body (a.withScope a.ctx post) ctrl.linked pos here ctrl.labels values frame,?_,?_,?_⟩,
      rfl,ctrl.linked,pos,here,ctrl.labels,values,frame⟩,body,h.sim.built,h.sim.get⟩,
      last.inv,fit,frames,?_,cover,?_⟩
    · change CodeAddrsOk prog g.codeAddrs
      rw [stable.code]
      exact ctrl.sim.addresses
    · rw [keep.mem,keep.callers]; exact stable.stack ctrl.sim.stack rfl (fun _ _ => rfl)
    · rw [keep.trace]; exact ctrl.sim.io
    · rw [keep.trace]; exact ctrl.sim.mmio
    · rw [keep.mem]; exact h.linked
    · rw [keep.sp]; exact h.occupiedAfter stable
  have ext := VerifyFlow.Scope.narrowKey c _ b.nar
  have joins : w.joins = x.joins := ctx.joins.trans ext.joins
  have head : mid.loopTarget = r.loopTarget := bis.labels.2.2.trans h.bisim.labels.2.2.symm
  refine ⟨w,post,target,t,bound,names,
    ⟨b.checked.index,b.checked.get,b.checked.raw,next,ctx.trace,ctx.check⟩,sep,phys,after,
    ⟨orig,lex.ext,by change a.headOk prog src mid.loopTarget; rw [head]; exact lex.head,
      fun i miss => lex.absent i (joins ▸ miss)⟩,
    ⟨⟨Nat.le_trans ext.size ctx.size,?_,?_,?_⟩,joins,ctx.loop.trans ext.loop,
      bis.labels.1.trans h.bisim.labels.1.symm,bis.labels.2.1.trans h.bisim.labels.2.1.symm,head⟩⟩
  · intro i mem
    exact List.mem_append.mpr (.inr (ext.includes b.checked.scope liveZ i mem))
  · exact fun i mem => last.includes _ (prior.includes i mem)
  · intro i lt
    rw [Out.words,last.keeps i lt,prior.keeps i lt]
    rfl

end ArmAdvance

section LexicalPaths
variable {env : Verify.Env} {x z : Verify.Ctx} {tab : FuncTypes}
  {src ctx : SeedX86.Scope} {post : Out} {bound names : List VReg}

theorem LabelMap.trim {other other' : SeedX86.Scope} {head}
    (m : LabelMap src ctx r y) (vis : ScopeExt other {src with head := other.head})
    (orig : other'.joins = other.joins) (cc : other'.cc = other.cc) :
    LabelMap other other' {r with loopTarget := head} {y with loopTarget := head} := by
  refine ⟨cc,?_⟩
  intro i val h
  rw [orig]
  exact ⟨h,(m.lookup _ _ (vis.lookup _ _ h)).2⟩

def Jumps (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes) (env : Verify.Env)
    (tab : FuncTypes) (a : SeedSite) (x : Verify.Ctx) (r : RawState) (live ssa : List VReg) (j : JoinId) :=
  ∃ ps body outer full dst l t src head,
    JoinAt prog ct ft env tab a x r live ssa j ps body outer full dst l t src head ∧
    (∀ i ∈ (ps.map Prod.fst).reverse ++ outer, i < x.vs.size) ∧
    (∀ i, t.joins.get i = none → src.joins.lookup i = none) ∧
    Paths prog ct ft env tab (a.withScope src dst) t {r with loopTarget := head}
      ((ps.map Prod.fst).reverse ++ outer) full

theorem Jumps.later {j port}
    (jump : Jumps prog ct ft env tab a x r live ssa j)
    (pass : Further x z live ssa bound names a.cursor post)
    (map : LabelMap a.ctx ctx r y)
    (keep : z.joins.get j = some port) (old : x.joins.get j = some port) :
    Jumps prog ct ft env tab (a.withScope ctx post) z y bound names j := by
  obtain ⟨ps,body,outer,full,dst,l,t,src,head,h,small,no,path⟩ := jump
  obtain ⟨_,hit,ty⟩ := h.port
  cases hit.symm.trans old
  obtain ⟨lookup,eq,level⟩ := map.lookup _ _ h.lookup
  refine ⟨ps,body,outer,full,dst,l,t,src,head,⟨eq.trans h.target,level.trans h.loop,
    ⟨_,keep,ty⟩,lookup,h.label,h.original,h.work,h.header,?_,h.check,h.distinct,h.typed,
    fun i m => pass.grows _ (h.available i m),fun i m => pass.includes _ (h.known i m),
    fun i m => (h.same _ m).trans (pass.keeps _ (small i m)).symm,h.valid,h.scope,h.separate⟩,
    fun i m => Nat.lt_of_lt_of_le (small i m) pass.size,no,?_⟩
  · exact ⟨map.cc.trans h.visible.cc,rfl,fun _ _ look =>
      (map.lookup _ _ (h.visible.lookup _ _ look)).1⟩
  · exact Paths.move (a := a.withScope src dst) (ctx := src) path (Further.refl _ _ _ _) (map.trim h.visible rfl rfl) rfl rfl rfl rfl

theorem Paths.jump {j port}
    (path : Paths prog ct ft env tab a x r live ssa)
    (pick : x.joins.get j = some port) : Jumps prog ct ft env tab a x r live ssa j := by
  induction path with
  | start empty => rw [empty] at pick; cases pick
  | move _ pass map _ _ js _ ih | loop _ pass map js _ _ _ _ ih =>
    have old := pick
    rw [js] at old
    exact (ih old).later pass map pick old
  | @join _ _ _ _ _ _ _ _ _ _ _ i _ _ _ _ _ _ _ _ _ pass map _ _ js _ h small no body ih _ =>
    cases Nat.decEq j i with
    | isTrue eq =>
      subst j
      exact ⟨_,_,_,_,_,_,_,_,_,h,small,no,body⟩
    | isFalse ne =>
      have old := pick
      rw [js,Verify.Table.get_put_ne _ _ ne] at old
      exact (ih old).later pass map pick old

def Cycle (prog : Prog) (ct : ProgTypes) (ft : RawFuncTypes) (env : Verify.Env)
    (tab : FuncTypes) (a : SeedSite) (x : Verify.Ctx) (r : RawState) (live ssa : List VReg) :=
  ∃ ps body outer full dst l t src,
    ScopeExt src a.ctx ∧
    LoopAt prog ct ft env tab (a.withScope src a.cursor) x r.loopTarget live ssa ps body outer full dst l t ∧
    (∀ i ∈ (ps.map Prod.fst).reverse ++ outer, i < x.vs.size) ∧
    (∀ i, t.joins.get i = none → src.joins.lookup i = none) ∧ a.headOk prog src r.loopTarget ∧
    Paths prog ct ft env tab (a.withScope src dst) t r ((ps.map Prod.fst).reverse ++ outer) full

theorem Cycle.later
    (loop : Cycle prog ct ft env tab a x r live ssa)
    (pass : Further x z live ssa bound names a.cursor post)
    (map : LabelMap a.ctx ctx r y)
    (head : ctx.head = a.ctx.head) (raw : y.loopTarget = r.loopTarget)
    (keep : z.loop = x.loop) :
    Cycle prog ct ft env tab (a.withScope ctx post) z y bound names := by
  obtain ⟨ps,body,outer,full,dst,l,t,src,vis,h,small,no,header,path⟩ := loop
  obtain ⟨_,hit,ty⟩ := h.port
  refine ⟨ps,body,outer,full,dst,l,t,src,⟨map.cc.trans vis.cc,head.trans vis.head,
    fun _ _ look => (map.lookup _ _ (vis.lookup _ _ look)).1⟩,
    ⟨raw.trans h.headEq,⟨_,keep.trans hit,ty⟩,h.restored,h.atHead,h.label,h.site,h.work,
     h.check,h.distinct,h.typed,fun i m => pass.grows _ (h.available i m),
     fun i m => pass.includes _ (h.known i m),
     fun i m => (h.same _ m).trans (pass.keeps _ (small i m)).symm,h.valid,h.scope,h.separate⟩,
    fun i m => Nat.lt_of_lt_of_le (small i m) pass.size,no,by rw [raw]; exact header,?_⟩
  exact Paths.move (a := a.withScope src dst) (ctx := src) path (Further.refl _ _ _ _)
    ⟨rfl,fun _ _ look => ⟨look,(map.lookup _ _ (vis.lookup _ _ look)).2⟩⟩ rfl raw rfl rfl

theorem Paths.cycle {port}
    (path : Paths prog ct ft env tab a x r live ssa)
    (pick : x.loop = some port) : Cycle prog ct ft env tab a x r live ssa := by
  induction path with
  | start _ empty => rw [empty] at pick; cases pick
  | move _ pass map head raw _ loop ih | join _ pass map head raw _ loop _ _ _ _ ih _ =>
    rw [loop] at pick
    exact (ih pick).later pass map head raw loop
  | loop old pass map js h no header same _ =>
    subst_vars
    have new := Paths.loop old pass map js h no header rfl
    exact ⟨_,_,_,_,_,_,_,_,ScopeExt.refl _,h,fun _ m => h.check.scope.bound m,no,header,
      new⟩

theorem LoopAt.extend {head ps body outer full dst l t}
    (h : LoopAt prog ct ft env tab a x head live ssa ps body outer full dst l t)
    (vis : ScopeExt a.ctx ctx) :
    LoopAt prog ct ft env tab (a.withScope ctx a.cursor) x head live ssa ps body outer full dst l t := by
  obtain ⟨stop,lo,fit⟩ := h.work
  exact ⟨h.headEq,h.port,h.restored,vis.head.trans h.atHead,h.label,h.site.weaken vis,
    ⟨stop,vis.weaken lo,fit⟩,h.check,h.distinct,h.typed,h.available,h.known,h.same,
    h.valid,h.scope,h.separate⟩

theorem JoinAt.extend {j ps body outer full dst l t head}
    (h : JoinAt prog ct ft env tab a x r live ssa j ps body outer full dst l t src head)
    (vis : ScopeExt a.ctx ctx) :
    JoinAt prog ct ft env tab (a.withScope ctx a.cursor) x r live ssa j ps body outer full dst l t src head :=
  ⟨h.target,h.loop,h.port,vis.lookup _ _ h.lookup,h.label,h.original,h.work,h.header,
    ⟨vis.cc.trans h.visible.cc,rfl,fun _ _ look => vis.lookup _ _ (h.visible.lookup _ _ look)⟩,
    h.check,h.distinct,h.typed,h.available,h.known,h.same,h.valid,h.scope,h.separate⟩

theorem RunningSeed.reindex {zone}
    (h : RunningSeed zone prog q types r clean s a ft live ssa saved)
    (sub : ∀ i ∈ live, i ∈ names) (inv : SSA ft a.cursor names) :
    RunningSeed zone prog q types r clean s a ft live names saved :=
  ⟨⟨sub,h.bisim.regs,h.bisim.frames,h.bisim.same⟩,h.sim,inv,h.work,h.frames,h.linked,h.covered,h.occupied⟩

theorem Positioned.step {i next}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .step i next) (sep : Separate a.cursor)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (safe : Solo.Safe (.step i next)) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have c := p.check
  rw [eq] at c
  obtain ⟨z,post,shadow,t,bound,_,⟨_,_,same,check,emit⟩,atY,disj,exec,new⟩ :=
    h.direct raw eq c sep budget wf solo
  cases eq.symm.trans same
  have atom : (Prog.detects Prog.Feature.atomics (.step i next) ||
      Prog.uses Prog.Feature.atomics next) = false := safe.2
  obtain ⟨no,_⟩ := Bool.or_eq_false_iff.mp atom
  have scope : CursorScope x ssa := fun _ _ hit => h.bisim.scope _ (c.scope.mem hit)
  obtain ⟨names,pass⟩ := StepPass.instr h.sim.control.sim.program.width scope h.names c.scope.agrees atY.scope.agrees
    c.index h.sim.control.sim.program.verified
    (by cases i <;> first | exact no | (rename_i op; cases op <;> exact no)) check emit
  have ext := VerifyFlow.Scope.instr i _ check
  have same := h.stepStack raw eq
  have js : y.joins = r.joins := congrArg (fun t => t.2.1) same
  have lp : y.joinLoops = r.joinLoops := congrArg (fun t => t.2.2.1) same
  have head : y.loopTarget = r.loopTarget := congrArg (fun t => t.2.2.2) same
  have inv := new.reindex (names := names) (fun j m => by
    obtain ⟨_,hit⟩ := (atY.scope.names j).mp m
    exact pass.scope _ _ hit) pass.inv
  have site := p.lex.site
  rw [eq] at site
  obtain ⟨_,hit,cont,_⟩ := site.splitStep
  cases hit.symm.trans emit
  have path := Paths.move (ctx := src) (post := post) (bound := bound) (names := names)
    p.path (z := z) (y := y) ⟨pass.grows,ext.includes c.scope atY.scope,pass.includes,
      by intro j lt; rw [Out.words,pass.keeps _ lt]; rfl⟩
    (LabelMap.same rfl rfl js lp) rfl head ext.joins ext.loop
  refine ⟨t,exec,_,_,_,_,_,_,_,_,src,inv,disj,atY,⟨?_,p.lex.ext,?_,?_⟩,path⟩
  · rw [h.nextExpr raw eq]; exact cont
  · rw [head]; exact p.lex.head
  · intro j miss
    apply p.lex.absent
    have eq : z.joins = x.joins := ext.joins
    rw [← eq]; exact miss

theorem Positioned.branch {c es}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .branch c es) (sep : Separate a.cursor)
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone)
    (safe : Solo.Safe (.branch c es)) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have check := p.check
  rw [eq] at check
  obtain ⟨_,_,_,nar,_⟩ := check.trace.branch_inv
  have progOk := h.sim.control.sim.program
  obtain ⟨_,_,_,_,_,_,next,distinct,run,new,lex,ext⟩ := h.armAdvance raw eq
    ⟨check,safe,progOk.verified,progOk.width,progOk.closed,nar,h.bisim.scope,h.names,sep⟩ p.lex wf solo budget
  have path := Paths.move (ctx := src) p.path ext.toFurther
    (LabelMap.same rfl rfl ext.targets ext.levels) rfl ext.head ext.joins ext.loop
  exact ⟨_,run,_,_,_,_,_,_,_,_,_,new,distinct,next,lex,path⟩

theorem Positioned.jump {j args caps w}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .jmp j args caps w) (sep : Separate a.cursor) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have check := p.check
  rw [eq] at check
  obtain ⟨_,ok⟩ := check.check
  rw [Verify.verifyExpr] at ok
  obtain ⟨port,hit,_⟩ := option_bind_some ok
  obtain ⟨_,_,_,_,dst,_,_,ctx,_,target,_,absent,path⟩ := p.path.jump hit
  have link := target.extend p.lex.ext
  obtain ⟨_,_,run,e,head,js,lp,_,new⟩ := h.jumpTo raw eq check sep link
  have later := Paths.move (ctx := ctx) path (Further.refl _ _ _ _)
    (LabelMap.same rfl rfl js lp) rfl head rfl rfl
  refine ⟨_,run,_,_,_,_,_,_,_,_,ctx,new,target.separate,?_,⟨?_,link.visible,?_,absent⟩,later⟩
  · rw [e]; exact target.check
  · rw [e]; exact target.original
  · rw [head]; exact target.header

theorem Positioned.cont {args caps w}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .contLoop args caps w) (sep : Separate a.cursor) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have check := p.check
  rw [eq] at check
  obtain ⟨_,ok⟩ := check.check
  rw [Verify.verifyExpr] at ok
  obtain ⟨port,hit,_⟩ := option_bind_some ok
  obtain ⟨_,_,_,_,dst,_,_,ctx,vis,target,_,absent,header,path⟩ := p.path.cycle hit
  have link := vis.trans p.lex.ext
  obtain ⟨_,_,run,e,js,lp,new,loop⟩ := h.contLoop raw eq check sep (target.extend link)
  have head := loop.headEq.trans target.headEq.symm
  have later := Paths.move (ctx := ctx) path (Further.refl _ _ _ _)
    (LabelMap.same rfl rfl js lp) rfl head rfl rfl
  refine ⟨_,run,_,_,_,_,_,_,_,_,ctx,new,target.separate,?_,⟨?_,link,?_,absent⟩,later⟩
  · rw [e]; exact target.check
  · rw [e]; exact target.site
  · rw [head]; exact header

theorem WorkBound.restrict {e context}
    (h : WorkBound prog a e) (ext : ScopeExt context a.ctx)
    (site : VerifiedSite prog (a.withScope context a.cursor) e) :
    WorkBound prog (a.withScope context a.cursor) e := by
  obtain ⟨_,lo,fit⟩ := h
  obtain ⟨_,run,_⟩ := site.region
  cases (ext.weaken run).symm.trans lo
  exact ⟨_,run,fit⟩

theorem Positioned.loop {args caps w ps cs noms body}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (raw : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .loop args caps w ps cs noms body) (sep : Separate a.cursor) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have c := p.check
  rw [eq] at c
  obtain ⟨mid,z,tc,tp,port,rfl,rfl,rfl,done,bind,agree,trace⟩ := c.trace.loop_inv
  obtain ⟨stop,run⟩ := c.check
  rw [Verify.verifyExpr] at run
  obtain ⟨_,done',run⟩ := option_bind_some run
  cases done.symm.trans done'
  obtain ⟨_,bind',run⟩ := option_bind_some run
  cases bind.symm.trans bind'
  obtain ⟨vs,ok⟩ := Lexical.complete done
  obtain ⟨scope,nd,lo,ty⟩ := LiveScope.ports (ft := ft) (live := live)
    (c.scope.rebase (by intro j; change mid.val j = _; rw [Verify.Ctx.val,vs]; rfl)) bind
    (by intro i v read; rw [c.raw,FuncTypes.toRaw_valTy]; exact agree.values _ _ read)
  change ∀ j ∈ ps.map Prod.fst, mid.vs.size ≤ j at lo
  rw [vs] at lo
  have check : CheckedAt prog ct a.src ft ((ps.map Prod.fst).reverse ++ live) body env tab z :=
    ⟨c.index,c.get,c.raw,scope,trace,stop,run⟩
  have joins : z.joins = x.joins :=
    (Lexical.bindScope bind).1.trans (VerifyFlow.Scope.doneKey _ done).joins
  have size := CursorPass.portsSize bind
  change mid.vs.size ≤ z.vs.size at size
  rw [vs] at size
  have port : ∃ t, z.loop = some t ∧ t.vs = ps.map Prod.snd :=
    ⟨_,(Lexical.bindScope bind).2,rfl⟩
  obtain ⟨out,shadow,t,par,exec,_,distinct,next⟩ := h.loop raw eq c.scope sep lo ty ok nd
  have site := p.lex.site
  rw [eq] at site
  obtain ⟨_,par',label,_,dest⟩ := site.loop
  cases par.symm.trans par'
  have go := h.transition raw
  have getFt : types.get r.funcId = some ft := by rw [h.bisim.func,h.sim.get]
  rw [RawMachine.transition,getFt,eq] at go
  obtain ⟨expr,head,js,lp⟩ := rawJump_fields (r := {r with loopTarget := some (ps.map Prod.fst,body)})
    (args := args) (v := ps.map Prod.fst) (body := body) (y := y) go
  let l := a.cursor.labels.size
  let orig := {src with head := some (l,ps)}
  let ctx := {a.ctx with head := some (l,ps)}
  let dst := out.mark l
  let bound := (ps.map Prod.fst).reverse ++ live
  let names := (ps.map Prod.fst).reverse ++ ssa
  have ext : ScopeExt orig ctx := ⟨p.lex.ext.cc,rfl,p.lex.ext.lookup⟩
  have labelOK : a.headOk prog orig y.loopTarget := by
    rw [head]
    exact ⟨l,ps,dst,rfl,rfl,label,VerifiedSite.atScope (a := a) dest h.sim.control.linked⟩
  have missing : ∀ i, z.joins.get i = none → orig.joins.lookup i = none :=
    fun i m => p.lex.absent i (joins ▸ m)
  have mark : SameSlots out dst := ⟨rfl,rfl⟩
  have target : LoopAt prog ct ft env tab (a.withScope orig dst) z y.loopTarget bound names ps body
      live names dst l z := by
    have work := next.work
    rw [← next.bisim.expr,expr] at work
    exact ⟨head,port,port,rfl,label,dest,work.restrict ext dest,check,nd,ty,
      fun _ m => List.mem_append.mpr (.inr m),fun _ m => List.mem_append.mpr (.inl (List.mem_reverse.mpr m)),
      fun _ _ => rfl,next.names,next.bisim.scope,distinct.same mark⟩
  have pass : CursorPass ft x.vs.size a.cursor dst ssa names :=
    ((((CursorPass.refl h.names).same (show SameSlots a.cursor (a.cursor.reserve 1) from ⟨rfl,rfl⟩)).ports
      lo ty).same (SameSlots.parallel par)).same mark
  have progress : Further x z live ssa bound names a.cursor dst :=
    ⟨size,target.available,pass.includes,by intro i lt; rw [Out.words,pass.keeps _ lt]; rfl⟩
  have path := Paths.loop (ctx := orig) p.path progress (LabelMap.same rfl rfl js lp) joins
    target missing labelOK rfl
  refine ⟨_,exec,_,_,_,_,_,_,_,_,orig,next,target.separate,?_,⟨?_,ext,labelOK,missing⟩,path⟩
  · rw [expr]; exact check
  · rw [expr]; exact dest

theorem Positioned.jp {j ps caps noms body cont}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (rawStep : stepRaw prog types mm noRawExtern lim choice r = .ok y)
    (eq : r.expr = .jp j ps caps noms body cont) (sep : Separate a.cursor)
    (safe : Solo.Safe (.jp j ps caps noms body cont)) (closed : prog.externs = []) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t saved := by
  have c := p.check
  rw [eq] at c
  have lex := p.lex
  have verified := h.sim.control.sim.program.verified
  have rawEq := c.raw
  subst ft
  let l := a.cursor.labels.size
  let base := (a.cursor.reserve 1).ports ps
  let ctx := {a.ctx with joins := (j,l,ps)::a.ctx.joins}
  let orig := {src with joins := (j,l,ps)::src.joins}
  let b := a.withScope ctx base
  let raw := joinState r j ps body cont
  let names := (ps.map Prod.fst).reverse ++ ssa
  have th : (Prog.uses Prog.Feature.threads body ||
    Prog.uses Prog.Feature.threads cont) = false := safe.1
  have atms : (Prog.uses Prog.Feature.atomics body ||
    Prog.uses Prog.Feature.atomics cont) = false := safe.2
  obtain ⟨t,z,tc,tp,rfl,rfl,bind,ag,bt,ok,_,tr⟩ := c.trace.jp_inv
  let js := {x.toScope with joins := x.joins.put j (Verify.ports ps caps noms
    (if x.names.stackCells.isEmpty then [] else noms.cells)
    (if x.stackPos.isEmpty then [] else noms.pos))}
  let start := z.unwind js x.undo
  have old := SoundnessControl.Checkpoint.restore (x := x) bind ok js x.undo
  have track : Verify.Ctx.Recorded x t.arrays t.undo := LambekSpec.SoundnessControl.Checkpoint.portsTrack bind Verify.Ctx.Recorded.start
  have le := CursorPass.restoreSize track ok js x.undo

  obtain ⟨stop,check⟩ := c.check
  rw [Verify.verifyExpr] at check
  obtain ⟨_,gd,check⟩ := option_bind_some check
  obtain ⟨_,bind',check⟩ := option_bind_some check
  cases bind.symm.trans bind'
  obtain ⟨_,body',check⟩ := option_bind_some check
  cases ok.symm.trans body'
  have miss := Option.isNone_iff_eq_none.mp (passedGuard gd)
  have fresh := lex.absent j miss
  have eqHead := h.bisim.labels.2.2
  have head : a.headOk prog ctx clean.loopTarget := by
    rw [← eqHead]
    exact lex.head.weaken (lex.ext.add fresh l ps)
  obtain ⟨scope,nd,lo,ty⟩ := LiveScope.ports (ft := tab.toRaw) (live := live)
    (c.scope.rebase (by intro i; rfl)) bind (CursorPass.agree ag)
  obtain ⟨go,disjoint,new⟩ := h.jp (mm := mm) (lim := lim) (choice := choice) eq c.scope sep lo ty head
  have site := lex.site
  rw [eq] at site
  obtain ⟨u,run,label,bodySite,contSite⟩ := site.joinLayout
  have sc : CursorScope start ((ps.map Prod.fst).reverse ++ ssa) :=
    fun i v seen => List.mem_append.mpr (.inr (h.bisim.scope i (c.scope.mem
      (v := v) ((old.vals i).symm.trans seen))))
  obtain ⟨full,pass⟩ := CursorPass.lowerFlow c.index h.sim.control.sim.program.width verified closed cont start
    (a.withScope orig base) u _ tr
    ⟨(Bool.or_eq_false_iff.mp th).2,(Bool.or_eq_false_iff.mp atms).2⟩ sc new.names run

  cases rawStep.symm.trans go
  have distinct := ((Emission.lower closed run).slots new.names.ok disjoint).2
  have size := CursorPass.portsSize bind
  have prior : CursorPass tab.toRaw x.vs.size a.cursor base ssa names :=
    ((CursorPass.refl h.names).same (show SameSlots a.cursor (a.cursor.reserve 1) from
      ⟨rfl,rfl⟩)).ports lo ty
  have ext := (ScopeExt.refl src).add fresh l ps
  have mapping : LabelMap src orig r raw := by
    refine ⟨rfl,?_⟩
    intro i v hit
    have ne : i ≠ j := by intro e; subst i; rw [fresh] at hit; cases hit
    exact ⟨ext.lookup _ _ hit,SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_ne _ _ ne⟩
  have absent : ∀ i, start.joins.get i = none → orig.joins.lookup i = none := by
    intro i absent
    change (x.joins.put j _).get i = none at absent
    cases Nat.decEq i j with
    | isTrue same =>
      subst i
      rw [Verify.Table.get_put_same] at absent
      cases absent
    | isFalse ne =>
      rw [Verify.Table.get_put_ne _ _ ne] at absent
      unfold orig
      dsimp only
      rw [List.lookup_cons,show (i == j) = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true ne)]
      exact lex.absent _ absent

  have mark : SameSlots u (u.mark l) := ⟨rfl,rfl⟩
  have target : JoinAt prog ct tab.toRaw env tab (a.withScope orig base) start raw live names j ps
      body live full (u.mark l) l t src r.loopTarget := by
    refine ⟨SortedMap.find?_insert_same _ _ _,SortedMap.find?_insert_same _ _ _,
      ⟨_,Verify.Table.get_put_same _ _ _,rfl⟩,?_,label,bodySite,?_,lex.head,
      ext,⟨c.index,c.get,rfl,scope,bt,z,ok⟩,nd,ty,fun _ m => m,
      fun i m => List.mem_append.mpr (.inl (List.mem_reverse.mpr m)),?_,
      pass.inv.same mark,?_,distinct.same mark⟩
    · change ((j,l,ps)::src.joins).lookup j = _
      rw [List.lookup_cons,nat_beq_self]
    · obtain ⟨stop,lo,fit⟩ := h.work
      have visible := lex.ext.cons j l ps
      have run' := visible.weaken run
      rw [← h.bisim.expr,eq,lower] at lo
      change ((lower prog ctx base cont).bind (fun t => lower prog a.ctx (t.mark l) body)) = .ok stop at lo
      change lower prog ctx base cont = .ok u at run'
      rw [run'] at lo
      obtain ⟨out,bodyRun,_⟩ := bodySite.region
      have ext := lex.ext.weaken bodyRun
      change lower prog a.ctx (u.mark l) body = .ok stop at lo
      cases ext.symm.trans lo
      exact ⟨_,bodyRun,fit⟩
    · intro i m
      change u.words i = base.words i
      rw [Out.words,pass.keeps _ (Nat.lt_of_lt_of_le (scope.bound m) le)]
      rfl
    · intro i hit
      apply pass.includes
      rcases List.mem_append.mp hit with p|v
      · exact List.mem_append.mpr (.inl p)
      · exact List.mem_append.mpr (.inr (h.bisim.scope i v))

  have key := Lexical.bindScope bind
  have sub : Further x t live ssa ((ps.map Prod.fst).reverse ++ live) full a.cursor (u.mark l) := by
    refine ⟨size,fun _ m => List.mem_append.mpr (.inr m),
      fun _ m => pass.includes _ (prior.includes _ m),?_⟩
    intro i lt
    change u.words i = a.cursor.words i
    rw [Out.words,pass.keeps _ (Nat.lt_of_lt_of_le lt (Nat.le_trans size le))]
    change (base.words i) = _
    rw [Out.words,prior.keeps _ lt]
    rfl
  have bodyPath := Paths.move (ctx := src) p.path sub (show LabelMap src src r {raw with loopTarget := r.loopTarget} from ⟨rfl,fun _ _ m => ⟨m,(mapping.lookup _ _ m).2⟩⟩) rfl rfl key.1 key.2
  have progress : Further x start live ssa live names a.cursor base :=
    ⟨Nat.le_trans size le,fun _ m => m,prior.includes,
      by intro i lt; rw [Out.words,prior.keeps _ lt]; rfl⟩
  have path := Paths.join (ctx := orig) p.path progress mapping rfl rfl rfl rfl target
    (fun _ m => Nat.lt_of_lt_of_le (scope.bound m) le)
    (fun i m => lex.absent i (key.1 ▸ m)) bodyPath
  exact ⟨s,.refl _,_,_,_,_,_,_,_,_,orig,new,disjoint,
    ⟨c.index,c.get,rfl,c.scope.rebase old.vals,tr,stop,check⟩,
    ⟨contSite,lex.ext.cons j l ps,lex.head.weaken ext,absent⟩,path⟩

end LexicalPaths

section FinalBridge

theorem Positioned.continuation {env tab x src target args caps ds outs sub fresh next}
    (p : Positioned prog ct ft env tab a x r live ssa src)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (eq : r.expr = .call target args caps ds outs sub fresh next) :
    Continuation prog ct ft a r live ssa target args ds next := by
  intro post inv
  have c := p.check
  have site := p.lex.site
  rw [eq] at c site
  obtain ⟨actual,b⟩ := h.sim.atExpr (h.bisim.expr.symm.trans eq)
  obtain ⟨_,_,_,res,_⟩ := actual.callCode b
  obtain ⟨_,_,_,_,_,z,run,ok⟩ := c.call h.names h.bisim.scope b.sim.program.closed res
  have pass := CursorPass.call c.scope h.names h.bisim.scope ok.scope.agrees c.index
    b.sim.program.closed run inv
  have ext := VerifyFlow.Scope.callerKey _ run
  have joins : z.joins = x.joins := ext.joins
  have path := Paths.move (ctx := src) (post := post) (bound := ds.reverse ++ live)
    (names := ds.reverse ++ ssa) p.path (z := z) (y := {r with expr := next})
    ⟨pass.grows,ext.includes c.scope ok.scope,pass.includes,
      by intro j lt; rw [Out.words,pass.keeps _ lt]; rfl⟩
    (LabelMap.same rfl rfl rfl rfl) rfl rfl ext.joins ext.loop
  refine ⟨env,tab,z,src,ok,⟨?_,p.lex.ext,p.lex.head,
    fun i m => p.lex.absent i (joins ▸ m)⟩,path⟩
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  change lower prog src a.cursor (.call target args caps ds outs sub fresh next) = .ok stop at lo
  rw [lower,inv] at lo
  have g := Grows.invoke inv
  exact ⟨site.start.trans g,stop,lo,pfx,fun i le => keep i (Nat.le_trans g.labels le)⟩

/-- A running boundary steps the real Solo thread, the unpruned raw state and
the linked physical machine together. Only the shadow's dead bindings disappear. -/
theorem step_seed_verified {env tab x src}
    (wf : ConcStateWf prog ct sc) (solo : SoloSim prog sc r)
    (h : RunningSeed rt.zone prog q types r clean s a ft live ssa saved)
    (sep : Separate a.cursor) (p : Positioned prog ct ft env tab a x r live ssa src)
    (budget : PhysStepBudget prog q lim choice r s a rt.zone) (mm : RawMmioOracle) :
    ∃ sc' ev y, stepConc prog ct mm noExtern lim sc choice.toSolo = .ok sc' ev ∧
      stepRaw prog types mm noRawExtern lim choice r = .ok y ∧
      ConcStateWf prog ct sc' ∧ SoloSim prog sc' y ∧
      ((∃ o out, PhysExec q mm rt s out ∧ y.outcome? = some o ∧ SeedOutcome y.heap o out) ∨
       ∃ t frames, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t frames) := by
  have closed := h.sim.control.sim.program.closed
  obtain ⟨sc',ev,y,step,raw,wf',proj⟩ := solo.advance h.running h.sim.control.sim.program.width wf closed h.sim.built budget mm
  refine ⟨_,_,_,step,raw,wf',proj,?_⟩
  have finish (final : Finishes prog q types mm rt lim choice r s) :
      ∃ o out, PhysExec q mm rt s out ∧ y.outcome? = some o ∧ SeedOutcome y.heap o out := by
    obtain ⟨_,_,_,go,ex,done,out⟩ := final
    cases raw.symm.trans go
    exact ⟨_,_,ex,done,out⟩
  have more {frames} (res : ∃ t, PhysExec q mm rt s (.running t) ∧
      Located prog q types ct rt.zone y t frames) :
      ∃ t frames, PhysExec q mm rt s (.running t) ∧ Located prog q types ct rt.zone y t frames := by
    obtain ⟨_,ex,new⟩ := res
    exact ⟨_,_,ex,new⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,safe⟩ := h.select wf solo budget
  have c := p.check
  generalize eq : r.expr = e at c safe
  cases e with
  | exit => exact .inl (finish (h.exit raw eq c budget))
  | trap => exact .inl (finish (h.bisim.finishTrap h.sim eq))
  | ret =>
    cases saved with
    | nil => exact .inl (finish (h.finishMain raw eq c wf solo budget))
    | cons caller rest =>
      exact .inr (more (h.resumeAny raw eq c wf.collected budget wf solo))
  | step => exact .inr (more (p.step h raw eq sep wf solo budget safe))
  | branch => exact .inr (more (p.branch h raw eq sep wf solo budget safe))
  | jp => exact .inr (more (p.jp h raw eq sep safe closed))
  | jmp => exact .inr (more (p.jump h raw eq sep))
  | loop => exact .inr (more (p.loop h raw eq sep))
  | contLoop => exact .inr (more (p.cont h raw eq sep))
  | call =>
    obtain ⟨_,ex,new,_⟩ := h.callAny raw eq c wf.collected sep (p.continuation h eq) wf solo budget
    exact .inr ⟨_,_,ex,new⟩
  | tailCall =>
    obtain ⟨_,ex,new,_⟩ := h.tailAny raw eq c wf.collected wf solo budget
    exact .inr ⟨_,_,ex,new⟩
  | threadJoin => cases safe.1

/-- The prologue needs room and a linked image. Alignment for the body is
already checked by each step budget. In particular a frame with alignment
at most 16 subtracts eight modulo sixteen, so its entry pointer can have
the residue left by a hardware call. -/
theorem seedX86_solo_sound_of_entry {f : Func}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some sc) (ir : initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (room : ∀ a, EntrySite prog q r a → EntryBudget rt.zone (seedStart r m rsp) a.fn)
    (linked : LinkedCodeImage q m.code)
    (space : BodyBudget prog q types mm rt lim cs r (seedStart r m rsp))
    (done : (runRaw prog types mm noRawExtern lim cs r).outcome? = some o) :
    ∃ out, PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  obtain ⟨wf,soloSim⟩ := SoloSim.initWf verified solo collect ic ir addresses main quant values caps
  obtain ⟨t,a,ft,enter,h,sep,empty,space⟩ := RunningSeed.enterFrom ⟨verified,solo,closed,lowered⟩
    built ir addresses image initial room linked space
  obtain ⟨env,tab,x,context,c⟩ := CheckedAt.main h collect ir
  have inv : Located prog q types ct rt.zone r t [] :=
    ⟨_,_,_,_,_,_,_,_,_,h,sep,h.atEntry empty context c⟩
  suffices ∃ out, PhysExec q mm rt t out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out by
    obtain ⟨_,run,result⟩ := this
    exact ⟨_,enter.trans run,result⟩
  refine run_of_preservation (I := fun _ raw phys =>
      ∃ frames, Located prog q types ct rt.zone raw phys frames)
    closed ?_ ⟨_,inv⟩ ⟨wf,soloSim,_,_,_,_,_,_,h,sep⟩ space done
  intro _ _ _ old cur _ _ _ _ _ raw wf' sim' now
  obtain ⟨_,_,_,_,_,_,_,_,_,_,state,distinct,place⟩ := old
  obtain ⟨_,_,_,_,go,_,_,next⟩ := step_seed_verified cur.1 cur.2.1 state distinct place
    (now _ _ _ _ _ _ state) mm
  cases raw.symm.trans go
  rcases next with ⟨_,_,ex,finished,result⟩ | ⟨u,frames,run,new⟩
  · exact .inl ⟨_,_,_,raw,ex,finished,result⟩
  · refine .inr ⟨u,run,?_,frames,new⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,next,ok,_⟩ := new
    exact ⟨wf',sim',_,_,_,_,_,_,next,ok⟩

/-- Soundness of the linked program for the actual unpruned raw run. -/
theorem seedX86_solo_sound_verified {f : Func}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some sc) (ir : initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : PhysRunBudget prog q types mm rt lim cs r (seedStart r m rsp))
    (done : (runRaw prog types mm noRawExtern lim cs r).outcome? = some o) :
    ∃ out, PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out :=
  seedX86_solo_sound_of_entry verified solo closed lowered collect built ic ir main quant values
    caps addresses image initial budget.entry budget.linked budget.body done

/-- The schedule-specific form only needs room for the allocation choices
made by this thread. -/
theorem seedX86_schedule_sound_verified {f : Func} {schedule : List SchedChoice}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some sc)
    (ir : initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : PhysRunBudget prog q types mm rt lim (schedule.map SchedChoice.toRaw) r (seedStart r m rsp))
    (zero : ∀ c ∈ schedule, c.tid = 0)
    (done : (runSteps prog ct mm noExtern lim sc schedule).outcome = some o.toConc) :
    ∃ out, PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim (schedule.map SchedChoice.toRaw) r).heap o out := by
  obtain ⟨inv,proj⟩ := init_solo_sim solo ic ir
  have rel := runSteps_solo_sim (collectRawProgTypes_agree collect built) inv proj mm lim schedule zero
  exact seedX86_solo_sound_verified verified solo closed lowered collect built ic ir
    main quant values caps addresses image initial budget
    ((rel.outcome_iff o).mp done)

/-- Composition with the existential one-thread collapse. Since collapse
forgets the schedule, the budget covers the raw witnesses of this outcome. -/
theorem seedX86_conc_solo_sound_verified {f : Func}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some sc)
    (ir : initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : ∀ cs, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o →
      PhysRunBudget prog q types mm rt lim cs r (seedStart r m rsp))
    (done : ∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps prog ct mm noExtern lim sc cs).outcome = some o.toConc) :
    ∃ cs out, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o ∧
      PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  obtain ⟨cs,raw⟩ := (conc_solo_collapse solo collect built ic ir mm lim o).mp done
  obtain ⟨out,run,result⟩ := seedX86_solo_sound_verified verified solo closed lowered collect built ic ir
    main quant values caps addresses
    image initial (budget cs raw) raw
  exact ⟨cs,out,raw,run,result⟩

end FinalBridge

end LambekBackend
