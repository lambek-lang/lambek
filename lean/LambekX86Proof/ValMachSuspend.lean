import LambekX86Proof.ValMachJoin
import LambekX86Proof.ValMachLayout
import LambekX86Proof.ValMachCall

/-! Suspend the lexical context at a call. The continuation is checked
with the return ports installed and the new names fresh. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr ports)

variable {c : Ctx} {r : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {x y : Verify.Ctx}
  {env : Verify.Env} {plan : CertLivePlan} {lp : Labels} {f : Func}
  {u z : Cursor} {k : CallTarget} {σ : CallSubst} {q : NomQuant}
  {xs cs ds es : List Nat} {e : Expr} {code : MSSAExpr}

theorem callChecked
    (chk : checkExpr c u (.call k xs cs ds es σ q e) s.expr = some z) :
    ∃ t h ys abi m, c.flush s.expr = some (t,.call h ys (t.live ds) abi m) ∧
      CallOK t k xs h ys ∧ checkExpr (t.bind (t.live ds)).child u e m = some z := by
  rw [checkExpr] at chk
  obtain ⟨⟨t,b⟩,flush,chk⟩ := option_bind_some chk
  cases b <;> try contradiction
  obtain ⟨_,g,body⟩ := option_bind_some chk
  obtain ⟨ok,eq⟩ := (Bool.and_eq_true ..).mp (guarded g)
  cases beq_iff_eq.mp eq
  exact ⟨_,_,_,_,_,flush,callOK ok,body⟩

def rawSave (r : RawState) (ds : List Nat) (e : Expr) : RawFrame :=
  ⟨r.funcId,r.regs,r.joins,r.joinLoops,r.loopTarget,r.hwStack,ds,e⟩

def machSave (s : MSSAState) (ds : List Nat) (m : MSSAExpr) : MSSAFrame :=
  ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,m⟩

theorem Current.suspend {path}
    (now : Current p types a r s c x f.numVals u.tmp) (stored : Storage c.frames.size r s.toMSSACore)
    (loc : Site p types a.stackLimit plan ⟨r,⟨path,lp.loop,lp.joins⟩,lp.callers⟩ c)
    (stack : Stack p types plan env f r s lp)
    (back : Back p types plan env f x c r s lp)
    (trace : Traced env f c x r.expr)
    (clean : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (pc : r.expr = .call k xs cs ds es σ q e) (shape : ScalarTree e)
    (bound : y.vs.size ≤ f.numVals)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr (c.bind (c.live ds)).child u e code = some z) :
    ∃ sig fs, Verify.resolve env x σ k = some (sig,fs) ∧
      Chain p types plan env (layout sig.retVals) r.heap
        (rawSave r ds e :: r.callStack) (machSave s (c.live ds) code :: s.callStack)
        (⟨path ++ [0],lp.loop,lp.joins⟩ :: lp.callers) := by
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨entry,act,body⟩ := option_bind_some valid
  obtain ⟨sig,fs,τ,ps,b,d,get,ids,tys,start,finish,fold,ctrl⟩ := callerPorts act
  obtain ⟨ft,eq,tr⟩ := trace
  rw [pc] at tr
  obtain ⟨_,act',_,childTr⟩ := tr.call_inv
  rw [act] at act'
  cases act'
  have params : Parameters c x ps entry := by
    refine ⟨b,d,start,finish,fold,?_⟩
    intro j ty mem
    have here : Traced env f c entry e := ⟨ft,eq,childTr⟩
    apply here.values
    rw [Verify.Ctx.val,← finish]
    suffices ∀ {a b : Verify.Ctx} {ps : ValPorts},
        ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b →
        (j,ty) ∈ ps → b.val j = some ty from this fold mem
    intro a b ps run
    induction ps generalizing a with
    | nil => intro m; cases m
    | cons p ps ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨t,put,rest⟩ := option_bind_some run
      intro m
      rcases List.mem_cons.mp m with rfl|m
      · exact bindOld (Verify.Ctx.bindV_val_same put) rest
      exact ih rest m
  have portsEq := params.live now.bound
  rw [ids] at portsEq
  let l : Header := ⟨x,c,r,s,ps,entry,⟨ps.map Prod.snd,[],{},[],[]⟩,e,code,path ++ [0],lp,false,u⟩
  have h : Header.Valid p types plan env f l := by
    have key := loopSame c ps
    have same : SameSite c.child l.beginCtx := ⟨key.ft,key.fid,key.path,key.plan,key.image⟩
    have base := childKeys c 0
    obtain ⟨g,found,hit⟩ := loc.lookup
    rw [portsEq] at chk
    refine ⟨rfl,congrArg Prod.fst ctrl,congrArg Prod.snd ctrl,now.toLocal.bank,now.roots,now.range,params,clean,shape,
      ⟨ft,eq.trans (same.ft.trans base.1).symm,childTr⟩,⟨z,chk⟩,⟨y,body,bound⟩,
      same.fid.trans (base.2.1.trans loc.fid),?_,childPath loc.path same,
      ⟨g,found,subtreeAppend hit ?_⟩,now.table.trans (congrArg some (same.ft.trans base.1).symm),
      same.image.trans ((childImage c 0).trans loc.image)⟩
    · rw [same.plan,same.fid,base.2.2,base.2.1,loc.sites]
    · change LambekProof.subtree [0] r.expr = some e
      rw [pc]; rfl
  have slots : layout (l.params.map Prod.snd) = layout sig.retVals := by
    change layout (ps.map Prod.snd) = _
    rw [tys,layoutSubst]
  refine ⟨sig,fs,get,?_⟩
  have rawEq : rawSave r ds e = l.rawFrame := by
    change rawSave r ds e = rawSave r (ps.map Prod.fst) e
    rw [ids]
  rw [rawEq,portsEq]
  exact .push l rfl h back slots stored (.refl _) stack

end LambekX86Proof.ValMach
