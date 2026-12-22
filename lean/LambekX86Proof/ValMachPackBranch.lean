import LambekX86Proof.ValMachPackArms
import LambekX86Proof.ValMachPackTest

/-! Replay multi-arm pack elimination. Its predicate reads the old
environment. The selected payload is copied only after the control edge. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekBackend.ValMach (Cursor)

variable {env : Env} {x y : Ctx} {pid pv : Nat} {ps : List PoolRef}
  {tag tok : Option Nat} {xs : List Nat} {ss : List OpenPackArmSpec}
  {p : Prog} {types : RawProgTypes} {r : RawState} {c : LambekBackend.ValMach.Ctx}
  {es : List Expr} {f : Func}

theorem packBranch (img : c.p = p) (idx : index p = some env)
    (heap : r.heap.wellFormed .w64 = true) (safe : Safe p types r)
    (words : ∃ v, WordEnv r v) (aliases : Aliases c r)
    (trace : Traced env f c x (.branch (.brOpenPack pid ps pv tag xs tok ss) es))
    (valid : verifyExpr env f x (.branch (.brOpenPack pid ps pv tag xs tok ss) es) = some y)
    (shape : ∀ a ∈ es, ScalarTree a) :
    BranchInfo p c env f x y r (.brOpenPack pid ps pv tag xs tok ss) es := by
  intro k out e get nar
  obtain ⟨pd,decl,nar⟩ := option_bind_some nar
  obtain ⟨j,pick,nar⟩ := option_bind_some nar
  obtain ⟨spec,atSpec,nar⟩ := option_bind_some nar
  obtain ⟨b,unpack,nar⟩ := option_bind_some nar
  cases nar
  rw [verifyExpr] at valid
  obtain ⟨⟨mid,arms⟩,openOk,valid⟩ := option_bind_some valid
  obtain ⟨a,fold,valid⟩ := option_bind_some valid
  have indexed := (index_packs idx pid).trans decl
  have legal := (Static.pack_valid idx (safe.packs idx) indexed).2
  obtain ⟨frame,slots⟩ := openFrame openOk
  rw [listGet_eq] at atSpec
  obtain ⟨full,arm,hit,ids,zero⟩ := packArms openOk indexed legal atSpec
  obtain ⟨n,lo,hi,values,zeros⟩ := armInterval hit full fold ids
  rw [frame.vs] at lo
  obtain ⟨mem,l,endCtx,lim,upper,ok,loop,armTrace⟩ := (armsSize valid (fun e m => (shape e m).grows)).2 _ _ get
  have live : ∀ j ∈ xs, j < (frontier n).vs.size ∧ c.runtime j = true := by
    intro i m
    obtain ⟨_,ty,nz⟩ := slots i m
    exact ⟨by rw [frontier_size]; exact Nat.lt_of_lt_of_le (valBound ty) lo,
      by simp [LambekBackend.ValMach.Ctx.runtime,trace.values ty,nz]⟩
  have erased : ∀ j ∈ spec.zeroWitDsts, c.runtime j = false := by
    intro i m
    obtain ⟨ft,ty,checked⟩ := trace
    obtain ⟨_,_,u,atArm,act,bound,child⟩ := armContext (branchTrace openOk fold checked) get shape
    rw [hit] at atArm
    cases atArm
    obtain ⟨fresh,size⟩ := reserved fold full
    have nd : (arms.flatMap (fun t => t.vs.map Prod.fst)).Nodup := by
      rw [fresh]; exact List.nodup_range' ..
    obtain ⟨w,port,z⟩ := zero i m
    have upper : i < u.vs.size := by
      have inside : i ∈ arms.flatMap (fun t => t.vs.map Prod.fst) :=
        List.mem_flatMap.mpr ⟨arm,memOfGet hit,List.mem_map.mpr ⟨_,port,rfl⟩⟩
      rw [fresh] at inside
      obtain ⟨d,lt,eq⟩ := List.mem_range'.mp inside
      simp only [Nat.one_mul] at eq
      rw [size] at bound
      apply Nat.lt_of_lt_of_le _ bound
      rw [eq]
      exact Nat.add_lt_add_left lt _
    have declared := child.agrees.values _ _ (activateMember act port upper (armUnique hit nd))
    simp [LambekBackend.ValMach.Ctx.runtime,← ty,FuncTypes.toRaw_valTy,declared,z]
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans get)
  have cond := packTest (ps := ps) (pv := pv) (tok := tok) (specs := ss)
    heap aliases (img.symm ▸ decl) pick lt
  have unchanged : {out with regs := r.regs} = r := by
    obtain ⟨_,_,unpack⟩ := option_bind_some unpack
    obtain ⟨_,_,unpack⟩ := option_bind_some unpack
    cases unpack
    rfl
  refine ⟨mem,l,endCtx,upper,ok,loop.trans ((reserveLoop fold).trans frame.control),
    fun ft h => armTrace ft (branchTrace openOk fold h),(by have h := congrArg RawState.funcId unchanged; exact h),
    (by have h := congrArg RawState.ioLog unchanged; exact h),?_,plainTest cond⟩
  intro t u z d drop same al _ entry
  have eq : some (t.moves xs spec.valDsts,u) = some (d,z) := by
    cases drop <;> simpa only [LambekBackend.ValMach.Ctx.entry,atSpec,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,↓reduceIte,Bool.false_eq_true] using entry
  cases eq
  obtain ⟨_,word⟩ := words
  have batch := Batch.unpack values zeros word al (xs := xs)
    (by unfold LambekBackend.ValMach.Ctx.runtime; rw [same.ft]; exact live)
    (by unfold LambekBackend.ValMach.Ctx.runtime; rw [same.ft]; exact erased) unpack
  refine ⟨rfl,(Batch.grow r t (by rw [frontier_size]; exact lo)).trans (batch.trans ?_)⟩
  exact Batch.grow _ _ (by rw [frontier_size]; exact Nat.le_trans hi lim)

end LambekX86Proof.ValMach
