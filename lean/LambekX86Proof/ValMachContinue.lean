import LambekX86Proof.ValMachReenter

/-! Checked loop continuations. A removed binder has no allowed back
edges. A retained binder supplies its saved cursor and register context. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {x y : Verify.Ctx} {c : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}

theorem Flow.reset {m : MSSAState} {d : Ctx} (site : SameSite c d)
    (mach : m.loopTarget = s.loopTarget) (saved : m.joins = s.joins) (calls : m.callStack = s.callStack)
    (tag : marks d = marks c) (cap : Captures x c r x d r) :
    Flow env f x c r s x d r m := by
  refine ⟨cap,rfl,rfl,mach,rfl,rfl,saved,rfl,tag,⟨rfl,calls⟩,?_⟩
  rintro ⟨ft,eq,tr⟩
  exact ⟨ft,eq.trans site.ft.symm,tr⟩

theorem Current.cont {xs cs w}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x f.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (back : Back p types plan env f x c r s lp) (trace : Traced env f c x r.expr)
    (active : ∀ r s, Active p types a plan env f r s → R r s)
    (pc : r.expr = .contLoop xs cs w)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨target,loop,complete⟩ := option_bind_some valid
  rw [pc] at chk
  obtain ⟨t,check,frames,ready⟩ := continueChecked chk
  obtain ⟨m,path,done,log,site,_,machine,saved,calls,tag,cap,pres,stored,reset⟩ := now.flush check
  have flow : Flow env f x c r s x t r m := .reset site machine saved calls tag cap
  rcases (back.next flow pres).parts.1 with none|gone|⟨l,h,kept,pathEq,held,inc,prev⟩
  · rw [none] at loop; cases loop
  · rw [gone] at frames; cases frames
  rw [held.bind] at loop
  cases loop
  have input := transferArgs complete
  rw [h.ports] at input
  have cur : Current p types a r m t x f.numVals u.tmp := reset m.expr
  have live := cur.safe.liveLoop cur.table cur.raw pc
  obtain ⟨out,go,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have jump := go
  rw [RawMachine.transition,pc,now.table] at jump
  simp only [Option.bind_eq_bind,Option.bind_some,held.raw] at jump
  have changeRaw : {r with loopTarget := some l.rawTarget} = r := by rw [← held.raw]
  have changeMach : {m.toMSSACore with loopTarget := some l.machTarget} = m.toMSSACore := by
    rw [← held.mach]
  have reach : CursorAt p types a.stackLimit out l.path (l.resume lp) := by
    obtain ⟨path,here⟩ := loc
    have hit := here.reached.step {}
    simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
      source,go,Option.map_some,Option.getD_some,LambekProof.follow,pathEq,Option.getD_some] at hit
    simp only [Header.resume,kept,↓reduceIte]
    exact hit
  obtain ⟨ft,eq,tr⟩ := trace
  apply trail.zip path.star io cur.run now.raw (k := 0)
  refine h.reenter cur stored (stack.change (.refl _) rfl calls rfl rfl) active log ⟨ft,eq.trans site.ft.symm,tr⟩ held.cap held.pres
    held.fid inc (Option.some.inj (frames.symm.trans held.roots)) prev input live ready safe go ?_ reach ?_ ?_
  · rw [Header.rawLoop,ite_eq_left kept,changeRaw]; exact jump
  · rw [Header.machLoop,ite_eq_left kept,changeMach,MSSACore.control,done,held.mach]
    rfl
  · simp [done]

end LambekX86Proof.ValMach
