import LambekX86Proof.ValMachContinue

/-! Initial entry to a retained loop. Verification supplies the full
parameter vector, including the proof slots erased at the machine edge. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr atLoop ports)

variable {x y : Verify.Ctx} {c d : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}

theorem loopTypes {xs cs w ps ks q body}
    (pc : r.expr = .loop xs cs w ps ks q body)
    (trace : Traced env f c x r.expr)
    (valid : Verify.verifyExpr env f x r.expr = some y) :
    ∃ (b : Verify.Ctx) (t : Verify.Ports), t.vs = ps.map Prod.snd ∧ b.loop = some (t : Verify.Ports) ∧
      b.joins = x.joins ∧ Parameters c x ps b ∧ x.args xs ((ps.map Prod.snd).map w.substVal) = true ∧
      Traced env f c b body ∧ Verify.verifyExpr env f b body = some y := by
  obtain ⟨ft,eq,tr⟩ := trace
  rw [pc] at tr
  obtain ⟨a,b,tc,tp,t,rfl,rfl,rfl,act,bind,_,child⟩ := tr.loop_inv
  rw [pc,Verify.verifyExpr] at valid
  dsimp only at valid
  rw [act] at valid
  simp only [Option.bind_eq_bind,Option.bind_some,bind] at valid
  have next : Traced env f c b body := ⟨ft,eq,child⟩
  obtain ⟨i,j,hi,hj,fold,all⟩ := Parameters.of_bind bind next
  exact ⟨b,_,rfl,congrArg Prod.fst (bindLoop bind).2,
    (congrArg Prod.snd (bindLoop bind).2).trans (congrArg Prod.snd (completeSize act).2),⟨i,j,hi.trans (completeSize act).1,hj,fold,all⟩,
    transferArgs act,next,valid⟩

theorem SameSite.under (h : SameSite c d) : SameSite c.child d.child := by
  unfold Ctx.child
  rw [h.plan]
  split
  · exact ⟨h.ft,h.fid,h.path,h.plan,h.image⟩
  · exact ⟨h.ft,h.fid,congrArg (0 :: ·) h.path,rfl,h.image⟩

theorem SameSite.thenSite {e} (h : SameSite c d) (next : SameSite d e) : SameSite c e :=
  ⟨next.ft.trans h.ft,next.fid.trans h.fid,next.path.trans h.path,next.plan.trans h.plan,next.image.trans h.image⟩

theorem childPath {path : BranchPath} (ok : c.plan ≠ [] → c.path.reverse = path)
    (h : SameSite c.child d) (ne : d.plan ≠ []) : d.path.reverse = path ++ [0] := by
  rw [h.path]
  rw [h.plan] at ne
  unfold Ctx.child at ne ⊢
  split at ne
  · rename_i empty
    exact False.elim (ne (List.isEmpty_iff.mp empty))
  split
  · contradiction
  rw [List.reverse_cons,ok ne]

theorem Current.kept {xs cs w ps ks q body}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x f.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (trace : Traced env f c x r.expr)
    (back : Back p types plan env f x c r s lp)
    (active : ∀ r s, Active p types a plan env f r s → R r s)
    (pc : r.expr = .loop xs cs w ps ks q body) (scalar : ScalarTree body)
    (bound : y.vs.size ≤ f.numVals)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) (kept : atLoop (ports ps) s.expr = true) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨d,b,check,ready,checked⟩ := keptLoop chk kept
  obtain ⟨m,run,done,log,site,_,mach,saved,calls,tag,cap,pres,stored,reset⟩ := now.flush check
  have cur : Current p types a r m d x f.numVals u.tmp := reset m.expr
  obtain ⟨ft,eq,tr⟩ := trace
  have trace : Traced env f d x r.expr := ⟨ft,eq.trans site.ft.symm,tr⟩
  obtain ⟨entry,t,portsEq,binding,joinsEq,params,input,childTr,bodyValid⟩ := loopTypes pc trace valid
  obtain ⟨path,here⟩ := loc
  let l : Header := ⟨x,d,r,m,ps,entry,t,body,b,path ++ [0],lp,true,u⟩
  have h : Header.Valid p types plan env f l := by
    have same := site.under.thenSite (loopSame d ps)
    have base : c.child.ft = c.ft ∧ c.child.fid = c.fid ∧ c.child.plan = c.plan := by
      unfold Ctx.child
      split <;> exact ⟨rfl,rfl,rfl⟩
    refine ⟨portsEq,binding,joinsEq,cur.toLocal.bank,cur.roots,cur.range,params,?_,scalar,?_,⟨z,checked⟩,⟨y,bodyValid,bound⟩,
      ?_,?_,childPath here.path same,?_,?_,same.image.trans ((childImage c 0).trans here.image)⟩
    · obtain ⟨_,_,real⟩ := now.model
      obtain ⟨_,block⟩ := real.equations
      exact cleared (block.scan check)
    · obtain ⟨ft,eq,tr⟩ := childTr
      exact ⟨ft,eq.trans (by rw [(show l.beginCtx.ft = (loopCtx d ps).ft from rfl),(loopSame d ps).ft]; unfold Ctx.child; split <;> rfl),tr⟩
    · exact same.fid.trans (base.2.1.trans here.fid)
    · change (loopCtx d ps).plan = plan.filter (·.1 == (loopCtx d ps).fid)
      rw [same.plan,same.fid,base.2.2,base.2.1,here.sites]
    · obtain ⟨g,found,hit⟩ := here.lookup
      refine ⟨g,found,subtreeAppend hit ?_⟩
      change LambekProof.subtree [0] r.expr = some body
      rw [pc]; rfl
    · change types.get r.funcId = some (loopCtx d ps).ft
      rw [same.ft,base.1,now.table]
  obtain ⟨out,go,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have jump := go
  rw [RawMachine.transition,pc,now.table] at jump
  have reach : CursorAt p types a.stackLimit out l.path (l.resume lp) := by
    have hit := here.reached.step {}
    simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
      source,go,Option.map_some,Option.getD_some,LambekProof.follow] at hit
    exact hit
  apply trail.zip run.star io cur.run now.raw (k := 0)
  refine h.reenter cur stored (stack.change (.refl _) rfl calls rfl rfl) active log trace (.refl ..) (.refl _ _) rfl (.refl ..) rfl
    (back.next (.reset site mach saved calls tag cap) pres) input (cur.safe.liveEntry cur.table cur.raw pc)
    ready safe go jump reach ?_ ?_
  · rw [MSSACore.control,done]; rfl
  · simp [done]

end LambekX86Proof.ValMach
