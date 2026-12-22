import LambekX86Proof.ValMachContinue

/-! A jump restores the saved source cursor and both lexical loop targets. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {x y : Verify.Ctx} {c : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}

theorem Safe.liveJump {j xs cs w} (safe : Safe p types r)
    (table : types.get r.funcId = some c.ft) (run : r.status = .running)
    (pc : r.expr = .jmp j xs cs w) : LiveArgs c r xs := by
  obtain ⟨_,_,_,typed⟩ := safe.typed run table
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  exact typed.live (transferArgs ok)

theorem Current.goto {j xs cs w}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x f.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (back : Back p types plan env f x c r s lp) (trace : Traced env f c x r.expr)
    (active : ∀ r s, Active p types a plan env f r s → R r s)
    (pc : r.expr = .jmp j xs cs w)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨target,loop,complete⟩ := option_bind_some valid
  rw [pc] at chk
  obtain ⟨t,check,frames,ready⟩ := jumpChecked chk
  obtain ⟨m,path,done,log,site,_,machine,saved,calls,tag,cap,pres,stored,reset⟩ := now.flush check
  have flow : Flow env f x c r s x t r m := .reset site machine saved calls tag cap
  obtain ⟨l,h,gone,rfl,held,prev⟩ := (back.next flow pres).parts.2 j target loop
  have input := transferArgs complete
  rw [h.ports] at input
  have cur : Current p types a r m t x f.numVals u.tmp := reset m.expr
  have live := cur.safe.liveJump cur.table cur.raw pc
  obtain ⟨out,go,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have jump := go
  rw [RawMachine.transition,pc,now.table] at jump
  simp only [Option.bind_eq_bind,Option.bind_some,held.raw,held.restore,Option.getD_some] at jump
  have reach : CursorAt p types a.stackLimit out l.path (l.resume lp) := by
    obtain ⟨path,here⟩ := loc
    have hit := here.reached.step {}
    simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
      source,go,Option.map_some,Option.getD_some,LambekProof.follow,held.path] at hit
    simp only [Header.resume,gone,Bool.false_eq_true,↓reduceIte]
    exact hit
  obtain ⟨ft,eq,tr⟩ := trace
  apply trail.zip path.star io cur.run now.raw (k := 0)
  refine h.reenter cur stored (stack.change (.refl _) rfl calls rfl rfl) active log ⟨ft,eq.trans site.ft.symm,tr⟩ held.cap held.pres
    held.fid held.outer (Option.some.inj (frames.symm.trans held.roots)) prev input live ready safe go ?_ reach ?_ ?_
  · simp only [Header.rawLoop,gone,Bool.false_eq_true,↓reduceIte]
    exact jump
  · simp only [Header.machLoop,gone,Bool.false_eq_true,↓reduceIte,MSSACore.control,done,
      held.machine,Option.bind_eq_bind,Option.bind_some]
  · simp [done]

end LambekX86Proof.ValMach
