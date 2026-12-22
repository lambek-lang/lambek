import LambekX86Proof.ValMachOriginMoves
import LambekX86Proof.ValMachLoop
import LambekX86Proof.ValMachMoves

/-! Enter an erased loop without flushing the pending instructions.
Only the source advances, so the body remains in the same finite trail. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr atLoop ports)

variable {x y : Verify.Ctx} {c : Ctx} {r out root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}

def erasedCtx (c : Ctx) (xs : List VReg) (ps : ValPorts) : Ctx :=
  { (c.moves (xs.filter c.runtime) ((ports ps).map Prod.fst)).child with loopFrames := none }

theorem Current.moves {low high} {ps vs xs} {w : ExistsWits} (h : Current p types a r s c x low high) (lim : y.vs.size ≤ low)
    (trace : Traced env f c x r.expr)
    (params : Parameters c x ps y)
    (input : x.args xs ((ps.map Prod.snd).map w.substVal) = true)
    (live : LiveArgs c r xs) (get : RawMachine.values r xs = some vs)
    (bound : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some out.regs)
    (sameHeap : out.heap = r.heap) (hw : out.hwStack = r.hwStack) (safe : Safe p types out) (id : out.funcId = r.funcId) (_io : out.ioLog = r.ioLog)
    (caps : out.caps = r.caps) (mmio : out.mmioLog = r.mmioLog)
    (same : ∀ n, shadow s out n = shadow s r n) (storage : Lag c.frames.size out s.toMSSACore) :
    Current p types a out s (erasedCtx c xs ps) y low high := by
  obtain ⟨v,hv⟩ := h.words
  obtain ⟨fit,rep⟩ := transferFits trace hv h.aliases live input get
  have bits := projected rep get
  have updated : Bank x c r {s.toMSSACore with heap := r.heap} low high := by
    refine ⟨h.aliases,h.bound,h.words,h.supply.fits,h.supply.room,h.routed.known,?_⟩
    intro w sc
    obtain ⟨z,fill,tr,facts,av⟩ := h.toLocal.bank.known w sc
    refine ⟨z,fill,tr,facts,fun i hit => ?_⟩
    exact Extends.word h.stack.heap rfl (av i hit)
  obtain ⟨ts,bind⟩ := bindExists (rs := s.regs) fit.length
  have reg := updated.bind params lim fit (.refl _) bits bits bound bind
  let d := c.moves (xs.filter c.runtime) ((ports ps).map Prod.fst)
  have st : SameSite c d ∧ d.aliases = c.aliases ∧ d.ready = c.ready := moveStable c c _ _
  have al : Aliases d out := reg.aliases.change st.2.1 st.1.ft rfl
  have bd : Bound d y := h.bound.change st.2.1 params.bounds.1
  have table : types.get out.funcId = some d.ft := by rw [id,st.1.ft,h.table]
  have build : Supply a s d out y low high := by
    refine ⟨lim,h.supply.room,?_⟩
    intro w hw'
    obtain ⟨v,fill,real⟩ := h.supply.realize w (params.scoped sameHeap bound hw')
    have hv := fill.scoped lim hw'
    have old := params.scoped sameHeap bound hv
    obtain ⟨num,b⟩ := real.equations
    have use := old.represents h.aliases h.bound live (by
      intro i mem
      obtain ⟨_,hit⟩ := argType input mem
      exact valBound hit)
    have eq := Option.some.inj ((projected use get).symm.trans (params.project sameHeap bound fit hv))
    refine ⟨v,fill,(real.tracked.moves b.facts eq).replace rfl rfl hw (by rw [sameHeap]; exact .refl _),
      ⟨num,?_⟩,fun j hit => real.available j (st.2.2 ▸ hit)⟩
    rw [same]
    exact b.moves eq
  have routed : Routed y d out s.toMSSACore := by
    have cap := params.keep (r := r) (out := out) bound rfl (by rw [sameHeap]; exact .refl _)
    have old : Routed y c out s.toMSSACore := h.routed.change cap.grows cap.regs rfl rfl rfl rfl
    refine old.moves h.aliases (xs := xs.filter c.runtime) (ds := (ports ps).map Prod.fst)
      ?_ (fun _ m => (params.range m).2) cap.grows cap.regs
      ((rawSlots rep get).trans (params.rawSlots sameHeap bound fit).symm)
    intro i mem
    obtain ⟨_,hit⟩ := argType input (List.mem_filter.mp mem).1
    exact valBound hit
  have levels : d.frames.size = out.hwStack.length := by
    have eq : d.frames = c.frames := moveFrames c c _ _
    rw [eq,storage.levels]
  have roots : ReadyRoots d := h.roots.extend (moveFrames c c _ _) (fun _ hit => st.2.2 ▸ hit)
  have rg : RawRange out low := h.range.params params lim bound
  change Current p types a out s {d.child with loopFrames := none} y low high
  rcases LambekX86Proof.ValMach.child d 0 with same|same <;> rw [same] <;>
    refine ⟨⟨{al with},bd,(by unfold WordEnv; rw [sameHeap]; exact reg.words),{routed with},lim,h.supply.room,?_⟩,
      safe,table,h.run,mmio.trans h.mmio,h.quiet,{storage with levels := levels},roots,rg,caps.trans h.caps⟩
  all_goals
    intro v hv
    obtain ⟨w,fill,real⟩ := build.realize v hv
    obtain ⟨num,b⟩ := real.equations
    exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),
      ⟨num,⟨{b.facts with},b.history,b.bounded,b.epoch⟩⟩,real.available⟩

theorem erasedSite (c : Ctx) (xs : List VReg) (ps : ValPorts) : SameSite c.child (erasedCtx c xs ps) := by
  have same := (moveStable c c (xs.filter c.runtime) ((ports ps).map Prod.fst)).1.under
  exact ⟨same.ft,same.fid,same.path,same.plan,same.image⟩

theorem Current.erase {xs cs w ps ks q body}
    (now : Current p types a r s c x f.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (trace : Traced env f c x r.expr)
    (back : Back p types plan env f x c r s lp)
    (pc : r.expr = .loop xs cs w ps ks q body)
    (upper : y.vs.size ≤ f.numVals) (grow : Grows env f body)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) (gone : atLoop (ports ps) s.expr = false) :
    ∃ r' x' lp', r'.expr = body ∧ Current p types a r' s (erasedCtx c xs ps) x' f.numVals u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Located p types a.stackLimit plan r' (erasedCtx c xs ps) lp' ∧
      Stack p types plan env f r' s lp' ∧ Back p types plan env f x' (erasedCtx c xs ps) r' s lp' ∧
      Traced env f (erasedCtx c xs ps) x' r'.expr ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr (erasedCtx c xs ps) u r'.expr s.expr = some z := by
  obtain ⟨entry,_,_,_,joinsEq,params,input,childTr,bodyValid⟩ := loopTypes pc trace valid
  rw [pc] at chk
  have checked := erasedLoop chk gone
  obtain ⟨path,here⟩ := loc
  obtain ⟨out,go,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have hit := here.reached.step {}
  simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
    source,go,Option.map_some,Option.getD_some,LambekProof.follow] at hit
  have jump := go
  rw [RawMachine.transition,pc,now.table] at jump
  simp only [Option.bind_eq_bind,Option.bind_some] at jump
  obtain ⟨vs,get,bound⟩ := option_bind_some jump
  obtain ⟨rs,bind,outEq⟩ := option_bind_some bound
  cases outEq
  have same := erasedSite c xs ps
  have base : c.child.ft = c.ft ∧ c.child.fid = c.fid ∧ c.child.plan = c.plan := by
    unfold Ctx.child
    split <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨_,entry,{lp with loop := some (path ++ [0])},rfl,?_,⟨now.raw,go,now.mmio,List.prefix_refl _⟩,
    Nat.le_succ _,?_,stack.change (.refl _) rfl rfl rfl rfl,?_,?_,bodyValid,checked⟩
  · exact now.moves (Nat.le_trans (grow bodyValid) upper) trace params input (now.safe.liveEntry now.table now.raw pc) get bind rfl rfl safe
      rfl rfl rfl rfl (fun _ => rfl) {now.stack with}
  · obtain ⟨g,found,lookup⟩ := here.lookup
    refine ⟨_,hit,same.fid.trans (base.2.1.trans here.fid),?_,childPath here.path same,
      ⟨g,found,subtreeAppend lookup ?_⟩,?_,same.image.trans ((childImage c 0).trans here.image)⟩
    · rw [same.plan,same.fid,base.2.2,base.2.1,here.sites]
    · change LambekProof.subtree [0] r.expr = some body
      rw [pc]; rfl
    · exact now.table.trans (congrArg some (same.ft.trans base.1).symm)
  · refine Back.pack (.inr (.inl rfl)) (back.parts.2.extend ?_ (.refl _ _) rfl ?_ joinsEq ?_)
    · have kept := params.keep (out := {r with regs := rs}) (r := r) bind rfl (.refl _)
      refine ⟨same.ft.trans base.1,kept.grows,kept.regs,.refl _,?_⟩
      intro i ready
      let d := c.moves (xs.filter c.runtime) ((ports ps).map Prod.fst)
      have eq : d.ready = c.ready := (moveStable c c (xs.filter c.runtime) ((ports ps).map Prod.fst)).2.2
      change d.child.ready.get i = _
      rcases LambekX86Proof.ValMach.child d 0 with same|same <;> rw [same] <;> exact eq.symm ▸ ready
    · constructor
      intro j t get
      exact ⟨by rw [joinsEq]; exact get,rfl,rfl,rfl,rfl⟩
    · let d := c.moves (xs.filter c.runtime) ((ports ps).map Prod.fst)
      exact (childJoins d 0).trans (congrArg Prod.snd
        (moveMarks c c (xs.filter c.runtime) ((ports ps).map Prod.fst)))
  obtain ⟨ft,eq,tr⟩ := childTr
  exact ⟨ft,eq.trans (same.ft.trans base.1).symm,tr⟩

end LambekX86Proof.ValMach
