import LambekX86Proof.ValMachResolve

/-! Recover the callee and the erasure of its argument vector from the
concrete soundness model, before taking the raw control transition. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.SoundnessControl
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {s : ConcState} {t : ThreadState} {f : Func} {xs : List VReg}
  {vs : List RawVal} {k : CallTarget} {rs : RegEnv} {r : RawState}
  {c : Ctx} {types : RawProgTypes} {env : Verify.Env} {x : Verify.Ctx}

inductive Invoke (k : CallTarget) (xs : List VReg) (cs : List CapVar) (σ : CallSubst) :
    Expr → Prop where
  | call {ds es q e} : Invoke k xs cs σ (.call k xs cs ds es σ q e)
  | tail {w} : Invoke k xs cs σ (.tailCall k xs cs σ w)

variable {cs : List CapVar} {σ : CallSubst}

theorem Invoke.resolve {e y} (pc : Invoke k xs cs σ e)
    (ok : Verify.verifyExpr env f x e = some y) :
    ∃ sig fs z, Verify.resolve env x σ k = some (sig,fs) ∧ Verify.inputs x sig xs cs σ = some z := by
  cases pc with
  | call =>
    rw [Verify.verifyExpr] at ok
    obtain ⟨_,act,_⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,get,act⟩ := option_bind_some act
    obtain ⟨_,args,_⟩ := option_bind_some act
    exact ⟨_,_,_,get,args⟩
  | tail =>
    rw [Verify.verifyExpr,Verify.tail] at ok
    case x_2 => rintro id rfl; cases ok
    obtain ⟨⟨_,_⟩,get,act⟩ := option_bind_some ok
    iterate 2 obtain ⟨_,_,act⟩ := option_bind_some act
    obtain ⟨_,args,_⟩ := option_bind_some act
    exact ⟨_,_,_,get,args⟩

theorem Safe.liveCall (safe : Safe p types r) (table : types.get r.funcId = some c.ft)
    (run : r.status = .running) (pc : Invoke k xs cs σ r.expr) : LiveArgs c r xs := by
  obtain ⟨_,_,_,typed⟩ := safe.typed run table
  obtain ⟨_,chk⟩ := typed.checked
  obtain ⟨_,_,_,_,args⟩ := pc.resolve chk
  obtain ⟨_,g,_⟩ := option_bind_some args
  exact typed.live ((Bool.and_eq_true ..).mp (guarded g)).2

theorem fitsWritten {ps : ValPorts} {base : RegEnv}
    (nd : (ps.map Prod.fst).Nodup)
    (bound : RawMachine.bindVals base (ps.map Prod.fst) vs = some rs)
    (sat : ∀ j ty, (j,ty) ∈ ps → ∃ a, rs.find? j = some a ∧
      if ty.isZeroSlot then a = .zeroSlot else a ≠ .zeroSlot) : Fits ps vs := by
  have before {ds : List VReg} {rs base : RegEnv} {ys : List RawVal} (j)
      (no : j ∉ ds) (ok : RawMachine.bindVals base ds ys = some rs) :
      rs.find? j = base.find? j := by
    induction ds generalizing base ys with
    | nil => cases ys <;> cases ok; rfl
    | cons i ds ih =>
      cases ys with
      | nil => contradiction
      | cons a ys =>
        simp only [List.mem_cons,not_or] at no
        rw [ih (base := base.insert i a) (ys := ys) no.2 ok,SortedMap.find?_insert_ne _ _ no.1]
  induction ps generalizing base vs with
  | nil => cases vs <;> cases bound; trivial
  | cons port ps ih =>
    cases vs with
    | nil => contradiction
    | cons a vs =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨_,hit,ok⟩ := sat port.1 port.2 (.head _)
      rw [before (base := base.insert port.1 a) (ys := vs) _ no bound,
        SortedMap.find?_insert_same] at hit
      cases hit
      exact ⟨ok,ih (base := base.insert port.1 a) tail bound (fun j ty m => sat j ty (.tail _ m))⟩

structure Called (p : Prog) (r : RawState) (k : CallTarget) (xs : List VReg)
    (f : Func) (rs : RegEnv) : Prop extends Landing p r k xs f rs where
  fit : ∀ vs, RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some rs → Fits f.paramVals vs

theorem resolveUnique {a b : Verify.Ctx} {sig fs sig' fs'}
    (agree : ∀ i u v, a.val i = some u → b.val i = some v → u = v)
    (left : Verify.resolve env a σ k = some (sig,fs))
    (right : Verify.resolve env b σ k = some (sig',fs')) : sig = sig' := by
  cases k with
  | direct | extern => exact (Prod.mk.inj (Option.some.inj (left.symm.trans right))).1
  | indirect i | closure i =>
    rw [Verify.resolve] at left right
    have left' := left
    obtain ⟨u,l,_⟩ := option_bind_some left
    obtain ⟨v,r,_⟩ := option_bind_some right
    have eq := agree i u v l r
    rw [l,eq,← r] at left'
    exact (Prod.mk.inj (Option.some.inj (left'.symm.trans right))).1

theorem Safe.called {sig fs caller}
    (idx : Verify.index p = some env) (table : types.get r.funcId = some c.ft)
    (trace : Traced env caller c x r.expr) (resolved : Verify.resolve env x σ k = some (sig,fs))
    (safe : Safe p types r) (run : r.status = .running)
    (pc : Invoke k xs cs σ r.expr) (internal : Entry.Internal k) :
    ∃ f rs, Called p r k xs f rs ∧ f.retVals = sig.retVals := by
  obtain ⟨ct,s,agree,ss,proj,wf⟩ := safe
  have running : s.status = .running := by
    rw [proj.status] at run
    cases h : s.status <;> rw [h] at run <;> first | rfl | cases run
  obtain ⟨t,get,live,_⟩ := ss.thread
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  change Invoke k xs cs σ t.expr at pc
  obtain ⟨done,joined⟩ := live.ready running
  have ad : AdmissibleChoice p s ({} : RawChoice).toSolo := by
    refine ⟨running,t,get,live.tid,done,joined,?_⟩
    generalize t.expr = e at pc ⊢
    cases pc <;> trivial
  obtain ⟨e,g,a,ft,act⟩ := SoundnessControl.select wf ad get
  have same := Option.some.inj (act.idx.symm.trans idx)
  subst e
  obtain ⟨_,chk⟩ := act.check
  obtain ⟨_,_,_,target,args⟩ := pc.resolve chk
  obtain ⟨_,ready⟩ := SoundnessControl.Complete.prepare act
  obtain ⟨_,_,_,_,_,f,_,zs,d,plan⟩ := Entry.prepare act ready internal target args
  have here := landing live plan.lookup plan.run
  obtain ⟨_,_,_,entry,_⟩ := verifyProg_entry_agrees wf.verified wf.collected act.idx
    (List.mem_of_find?_eq_some plan.lookup)
  refine ⟨_,_,⟨here,?_⟩,plan.retVals.trans (congrArg FuncSig.retVals (resolveUnique ?_ target resolved))⟩
  case refine_2 =>
    intro i u v l hit
    change types.get t.funcId = some c.ft at table
    rw [agree,act.ty,Option.map_some,Option.some.injEq] at table
    have ok := trace.values hit
    rw [← table,FuncTypes.toRaw_valTy] at ok
    exact Option.some.inj ((act.trace.agrees.values _ _ l).symm.trans ok)
  intro vs bound
  apply fitsWritten (Entry.context entry).1 bound
  intro j ty mem
  obtain ⟨z,hit,sat,_⟩ := plan.vals j ty mem
  exact ⟨z,hit,fitSat (physicalLog act.idx wf.verified act.valid.history) sat⟩

end LambekX86Proof.ValMach
