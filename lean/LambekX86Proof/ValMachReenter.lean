import LambekX86Proof.ValMachHeader

/-! A jump rebinds the body parameters and restores the lexical loop.
Both incoming edges of a loop use the same argument transfer. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)
open LambekProof (Reached EntryCaps)

variable {x : Verify.Ctx} {c : Ctx} {r out : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {l : Header}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {xs : List VReg}

def Header.rawLoop (l : Header) := if l.retained then some l.rawTarget else l.raw.loopTarget
def Header.machLoop (l : Header) := if l.retained then some l.machTarget else l.mach.loopTarget
def Header.resume (l : Header) (lp : Labels) : Labels :=
  {lp with loop := if l.retained then some l.path else l.labels.loop}

theorem Header.retag (l : Header) :
    l.beginCtx = {loopCtx l.ctx l.params with loopFrames := l.beginCtx.loopFrames} := by
  unfold Header.beginCtx
  split <;> rfl

def CursorAt (p : Prog) (types : RawProgTypes) (limit : Nat) (r : RawState) (path : BranchPath) (lp : Labels) :=
  Reached (source p types limit) (EntryCaps (source p types limit))
    ⟨r,⟨path,lp.loop,lp.joins⟩,lp.callers⟩

theorem Header.Valid.locate {limit} (h : Header.Valid p types plan env f l)
    (id : out.funcId = l.raw.funcId) (pc : out.expr = l.body)
    (reach : CursorAt p types limit out l.path lp) :
    Located p types limit plan out l.beginCtx lp := by
  have hit := reach
  obtain ⟨g,found,body⟩ := h.lookup
  refine ⟨_,hit,h.fid.trans id.symm,h.sites,h.path,
    ⟨g,?_,body.trans (congrArg some pc.symm)⟩,?_,h.image⟩
  · change p.lookupFunc? out.funcId = some g
    rw [id,found]
  change types.get out.funcId = _
  rw [id,h.ft]

theorem Header.Valid.reenter {w : ExistsWits} (h : Header.Valid p types plan env f l)
    {high : Nat} (now : Current p types a r s c x f.numVals high) (stored : Storage c.frames.size r s.toMSSACore)
    (stack : Stack p types plan env f r s lp)
    (active : ∀ r s, Active p types a plan env f r s → R r s)
    (io : r.ioLog = s.ioLog)
    (trace : Traced env f c x r.expr)
    (keep : Captures l.outer l.ctx l.raw x c r) (pres : Retains l.ctx l.mach s) (id : r.funcId = l.raw.funcId)
    (inc : Includes l.outer l.raw l.mach l.labels x r s lp)
    (roots : c.frames = l.ctx.frames)
    (prev : Saved p types plan env f l)
    (input : x.args xs ((l.params.map Prod.snd).map w.substVal) = true)
    (live : LiveArgs c r xs) (ready : c.available (c.live xs) = true)
    (safe : Safe p types out)
    (step : RawMachine.transition p types zeroMmio noRawExtern a.stackLimit {} r = some out)
    (jump : RawMachine.jump {r with loopTarget := l.rawLoop} l.rawTarget xs = some out)
    (reach : CursorAt p types a.stackLimit out l.path (l.resume lp))
    (ctrl : s.control a =
      MSSACore.jump {s.toMSSACore with loopTarget := l.machLoop} l.machTarget (c.live xs))
    (endPc : ∀ i e, s.expr ≠ .step i e) :
    Replay (source p types a.stackLimit) a R r s 0 := by
  obtain ⟨vs,read,bound⟩ := option_bind_some jump
  obtain ⟨rs,bind,outEq⟩ := option_bind_some bound
  change RawMachine.bindVals r.regs (l.params.map Prod.fst) vs = some rs at bind
  obtain ⟨_,verified,bound⟩ := h.valid
  have lim := Nat.le_trans (h.scalar.grows verified) bound
  obtain ⟨ws,ts,get,put,regs⟩ :=
    rebindBank h.saved keep now roots pres h.ready lim h.params trace input live ready read bind
  cases outEq
  let t := {s with regs := ts,expr := l.code,loopTarget := l.machLoop}
  have go : MSSAStep a s t := by
    rw [MSSAStep,stepMSSA,now.run]
    dsimp only
    rw [MSSACore.transition]
    split
    · rename_i eq
      exact False.elim (endPc _ _ eq)
    rw [ctrl,MSSACore.jump]
    have vals : MSSACore.values {s.toMSSACore with loopTarget := l.machLoop}
        (c.live xs) = some ws := get
    rw [vals]
    dsimp only [Option.bind_eq_bind,Option.bind_some,Header.machTarget]
    rw [put]
    simp only [Option.bind_some,Option.pure_def,Option.map_some,List.append_nil]
    rfl
  let y := {r with regs := rs,expr := l.body,loopTarget := l.rawLoop}
  have before := h.saved.restore now.toLocal.bank keep pres (.inl h.ready) roots
  have holds : Retains l.ctx l.mach t :=
    pres.trans (Retains.bind before h.params lim put (.refl _)) (fun _ hit => hit)
  have new : Current p types a y t l.beginCtx l.entry f.numVals l.start.tmp := by
    have bank : Bank l.entry (l.ctx.bind ((LambekBackend.ValMach.ports l.params).map Prod.fst))
        y t.toMSSACore f.numVals l.start.tmp := regs.change rfl rfl rfl rfl rfl rfl
    have back : Bank l.entry l.beginCtx y t.toMSSACore f.numVals l.start.tmp := by
      rw [l.retag]
      exact ((bank.child 0).retag (some l.ctx.frames)).retag _
    have store : Storage l.beginCtx.frames.size y t.toMSSACore := by
      rw [l.retag]
      unfold loopCtx
      rcases child (l.ctx.bind ((LambekBackend.ValMach.ports l.params).map Prod.fst)) 0 with same|same <;> rw [same] <;>
        exact {stored with levels := by rw [stored.levels.symm,roots]; rfl}
    have empty : l.beginCtx.pending = .nil ∧ l.beginCtx.effects = [] ∧ l.beginCtx.epoch = 0 := by
      rw [l.retag]
      unfold loopCtx
      rcases child (l.ctx.bind ((LambekBackend.ValMach.ports l.params).map Prod.fst)) 0 with same|same <;> rw [same] <;> exact h.empty
    have rr : ReadyRoots l.beginCtx := by
      rw [l.retag]
      unfold loopCtx
      rcases child (l.ctx.bind ((LambekBackend.ValMach.ports l.params).map Prod.fst)) 0 with same|same <;> rw [same] <;>
        exact h.ready.extend rfl (readyBind l.ctx _)
    exact ⟨back.localState empty store io,safe,by change types.get r.funcId = _; rw [id,h.ft],now.run,now.mmio,now.quiet,
      store.lag,rr,now.range.params h.params lim bind,now.caps⟩
  have again := h.locate (out := {r with regs := rs,expr := l.body,loopTarget := l.rawLoop}) id rfl reach
  refine .edge (running now.raw now.run io now.mmio) (c := {}) ⟨now.raw,step,now.mmio,List.prefix_refl _⟩ go
    (active _ _ ⟨_,_,_,l.start,new,io,again,stack.change (.refl _) rfl rfl rfl rfl,?_,h.trace,h.scalar,h.valid,h.checked⟩)

  have fromOld : Captures l.outer l.ctx r l.entry l.beginCtx
      {r with regs := rs,expr := l.body,loopTarget := l.rawLoop} :=
    by
      have base := h.params.keep (out := y) bind rfl (.refl _)
      rw [l.retag]
      exact {base with}
  have cap : Captures l.outer l.ctx l.raw l.entry l.beginCtx y :=
    ⟨fromOld.ft,fromOld.grows,fun i lt => (fromOld.regs i lt).trans (keep.regs i lt),keep.heap,fromOld.ready⟩
  have sub : Includes l.outer l.raw l.mach l.labels l.entry y t (l.resume lp) := by
    constructor
    intro j target hit
    obtain ⟨_,facts⟩ := inc.agree _ _ hit
    exact ⟨by rw [h.joins]; exact hit,facts⟩
  have outer : Back p types plan env f l.outer l.ctx l.raw l.mach l.labels := prev
  have sites : l.beginCtx.joinFrames = l.ctx.joinFrames := by
    rw [l.retag]
    exact childJoins _ _
  refine Back.pack ?_ (outer.parts.2.extend cap holds id sub h.joins sites)
  cases eq : l.retained with
  | true =>
    refine .inr (.inr ⟨l,h,eq,?_,⟨cap,holds,id,?_,?_,?_,?_⟩,sub,prev⟩)
    · simp [Header.resume,eq]
    · change l.rawLoop = _
      simp [Header.rawLoop,eq]
    · change l.machLoop = _
      simp [Header.machLoop,eq]
    · rw [h.binding,eq]; rfl
    · simp [Header.beginCtx,eq,loopCtx]
  | false =>
    refine outer.parts.1.extend cap holds id sub ?_ ?_ ?_ ?_ ?_
    · simp [Header.resume,eq]
    · change l.rawLoop = _
      simp [Header.rawLoop,eq]
    · change l.machLoop = _
      simp [Header.machLoop,eq]
    · rw [h.binding,eq]; rfl
    · simp only [Header.beginCtx,eq,Bool.false_eq_true,↓reduceIte,childLoop]
      rfl

end LambekX86Proof.ValMach
