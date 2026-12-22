import LambekX86Proof.ValMachArmCursor
import LambekX86Proof.ValMachInstall
import LambekX86Proof.ValMachGoto

/-! The two children of a join see different lexical scopes. Only the
continuation can jump to the newly declared target. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr atLoop ports)

variable {x y : Verify.Ctx} {c d : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}
  {l : Header} {j : JoinId} {e : Expr} {b : MSSAExpr}

theorem childKeys (c : Ctx) (k) :
    (c.child k).ft = c.ft ∧ (c.child k).fid = c.fid ∧ (c.child k).plan = c.plan := by
  unfold Ctx.child
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem childLookup {path : BranchPath} (k) (ok : c.plan ≠ [] → c.path.reverse = path)
    (ne : (c.child k).plan ≠ []) : (c.child k).path.reverse = path ++ [k] := by
  unfold Ctx.child at ne ⊢
  split at ne
  · rename_i empty
    exact False.elim (ne (List.isEmpty_iff.mp empty))
  split
  · contradiction
  rw [List.reverse_cons,ok ne]

theorem Current.join {ps ks q body}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x f.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (trace : Traced env f c x r.expr) (back : Back p types plan env f x c r s lp)
    (active : ∀ r s, Active p types a plan env f r s → R r s)
    (pc : r.expr = .jp j ps ks q body e) (shape : ScalarTree body) (cont : ScalarTree e)
    (bound : y.vs.size ≤ f.numVals)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨d,code,next,v,check,checked,rest⟩ := joinChecked chk
  obtain ⟨m,run,done,log,site,_,mach,saved,calls,tag,cap,pres,stored,reset⟩ := now.flush check
  have cur : Current p types a r m d x f.numVals u.tmp := reset m.expr
  have flow : Flow env f x c r s x d r m := .reset site mach saved calls tag cap
  obtain ⟨entry,verified,k,t,portsEq,binding,params,bodyTrace,bodyValid,bSize,fresh,le,loop,js,tr,verifiedNext⟩ :=
    joinTypes pc shape (flow.trace trace) valid
  obtain ⟨path,here⟩ := loc
  have lim := Nat.le_trans (cont.grows verifiedNext) bound
  let l : Header := ⟨x,d,r,m,ps,entry,t,body,code,path ++ [0],lp,false,u⟩
  have atPath : d.plan ≠ [] → d.path.reverse = path := by
    rw [site.plan,site.path]
    exact here.path
  have keys : d.plan = plan.filter (·.1 == d.fid) := by rw [site.plan,site.fid,here.sites]
  have fid : d.fid = r.funcId := site.fid.trans here.fid
  obtain ⟨g,found,hit⟩ := here.lookup
  have h : Header.Valid p types plan env f l := by
    have key := loopSame d ps
    have same : SameSite d.child l.beginCtx := ⟨key.ft,key.fid,key.path,key.plan,key.image⟩
    have base := childKeys d 0
    refine ⟨portsEq,congrArg Prod.fst binding,congrArg Prod.snd binding,cur.toLocal.bank,cur.roots,cur.range,params,?_,shape,
      ?_,⟨v,checked⟩,⟨verified,bodyValid,by rw [bSize]; exact lim⟩,same.fid.trans (base.2.1.trans fid),?_,
      childPath atPath same,⟨g,found,subtreeAppend hit ?_⟩,?_,
      same.image.trans ((childImage d 0).trans (site.image.trans here.image))⟩
    · obtain ⟨_,_,real⟩ := now.model
      obtain ⟨_,block⟩ := real.equations
      exact cleared (block.scan check)
    · obtain ⟨ft,eq,child⟩ := bodyTrace
      exact ⟨ft,eq.trans (same.ft.trans base.1).symm,child⟩
    · rw [same.plan,same.fid,base.2.2,base.2.1,keys]
    · change LambekProof.subtree [0] r.expr = some body
      rw [pc]; rfl
    · exact cur.table.trans (congrArg some (same.ft.trans base.1).symm)
  obtain ⟨out,go,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have eq := go
  rw [RawMachine.transition,pc,now.table] at eq
  cases eq
  have step : MSSAStep a m (l.machNext j next) := by
    rw [MSSAStep,stepMSSA,cur.run]
    simp only [MSSACore.transition,done,MSSACore.control,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.map_some,List.append_nil]
    rfl
  have reached := here.reached.step {}
  simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
    source,go,Option.map_some,Option.getD_some,LambekProof.follow] at reached
  have child : Located p types a.stackLimit plan (l.rawNext j e) (l.ctxNext j) (l.labelsNext j) := by
    have base := childKeys d 1
    refine ⟨path ++ [1],?_,base.2.1.trans fid,?_,childLookup 1 atPath,
      ⟨g,found,subtreeAppend hit ?_⟩,cur.table.trans (congrArg some base.1.symm),
      (childImage d 1).trans (site.image.trans here.image)⟩
    · simpa only [source,l,Header.rawNext,Header.rawTarget,Header.labelsNext,LambekProof.Cursor.child,now.raw] using reached
    · change (d.child 1).plan = plan.filter (·.1 == (d.child 1).fid)
      rw [base.2.2,base.2.1,keys]
    · change LambekProof.subtree [1] r.expr = some e
      rw [pc]; rfl
  have prev := back.next flow pres
  obtain ⟨ft,eq,tr⟩ := tr
  apply trail.zip run.star io cur.run now.raw (k := 0)
  exact .edge (running now.raw cur.run log now.mmio) (c := {}) ⟨now.raw,go,now.mmio,List.prefix_refl _⟩ step
    (active _ _ ⟨k,_,_,v,(h.next cur stored safe le log lim).widen (advances body checked),log,child,stack.change (.refl _) rfl calls rfl rfl,h.install rfl prev fresh le loop js,
      ⟨ft,eq.trans (childKeys d 1).1.symm,tr⟩,cont,⟨_,verifiedNext,bound⟩,⟨z,rest⟩⟩)

end LambekX86Proof.ValMach
