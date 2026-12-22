import LambekX86Proof.ValFlatPreserveOrder

/-! Extract the invocation of the recursive lowerer for a reachable
expression. In a single version, recursion can change AVX liveness,
but cannot switch functions, frames or allocation point tables. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

def Emitted (ctx : Ctx) (bs : List NativeBlock) (e : MSSAExpr) : Prop :=
  ∃ avx env s t, NativeLower.expr {ctx with avxActive := avx} env s e = .ok t ∧ Committed t bs

variable {bs : List NativeBlock} {ctx : Ctx} {e b : MSSAExpr} {env : Scope} {s t : Out}

private theorem armRun {es ls} (done : Committed t bs) (hit : b ∈ es)
    (ok : NativeLower.arms ctx env s ls es = .ok t) :
    ∃ u v, NativeLower.expr ctx env u b = .ok v ∧ Committed v bs := by
  induction es generalizing ls s with
  | nil => contradiction
  | cons a es ih =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,body,rest⟩ := bindResult ok
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨_,_,body,done.arms rest⟩
      exact ih later rest

theorem Emitted.inside (sub : Inside e b) (whole : Emitted ctx bs b) : Emitted ctx bs e := by
  induction sub with
  | here => exact whole
  | step _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,next⟩ := bindResult run
    exact ih ⟨_,_,_,_,next,done⟩
  | call _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,setup⟩ := bindResult run
    obtain ⟨_,_,args⟩ := bindResult setup
    obtain ⟨_,_,next⟩ := bindResult args
    exact ih ⟨_,_,_,_,next,done⟩
  | join _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,next⟩ := bindResult run
    exact ih ⟨avx,_,_,_,next,done⟩
  | loop _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,next⟩ := bindResult run
    simp only [bindTarget] at next
    split at next <;> exact ih ⟨_,_,_,_,next,done⟩
  | jpLeft _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    simp only [bindTarget] at run
    split at run
    all_goals
      obtain ⟨_,_,more⟩ := bindResult run
      obtain ⟨⟨_,_⟩,_,body⟩ := bindResult more
      exact ih ⟨_,_,_,_,body,done⟩
  | jpRight _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,next,more⟩ := bindResult run
    obtain ⟨⟨_,_⟩,atBinder,body⟩ := bindResult more
    exact ih ⟨avx,_,_,_,next,done.before ((Extends.entered atBinder).trans (.expression body))⟩
  | arm member _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,more⟩ := bindResult run
    obtain ⟨_,_,arms⟩ := bindResult more
    obtain ⟨_,_,child,committed⟩ := armRun done member arms
    exact ih ⟨avx,_,_,_,child,committed⟩
  | spawnLeft _ ih | spawnRight _ ih =>
    obtain ⟨avx,env,s,t,ok,done⟩ := whole
    rw [NativeLower.expr] at ok
    obtain ⟨⟨c,u⟩,_,run⟩ := bindResult ok
    obtain ⟨_,_,more⟩ := bindResult run
    obtain ⟨⟨_,_⟩,_,args⟩ := bindResult more
    dsimp only at args
    split at args <;> try contradiction
    obtain ⟨_,_,both⟩ := bindResult args
    obtain ⟨_,left,right⟩ := bindResult both
    first
      | exact ih ⟨avx,_,_,_,left,done.before (.expression right)⟩
      | exact ih ⟨avx,_,_,_,right,done⟩

theorem Emitted.point (emit : Emitted ctx bs e) :
    ∃ avx env s t c u pt saves,
      let start := {ctx with avxActive := avx}
      NativeLower.expr start env s e = .ok t ∧ Committed t bs ∧
      NativeLower.enter start s = .ok (c,u) ∧ ctx.points[s.site]? = some pt ∧
      pt.site = s.site ∧ temporaries ctx.abi ctx.f.classes ctx.h pt = some (c.ins,c.outs) ∧
      protect start s.site true = .ok saves ∧ u = {s.emit saves with site := s.site+1} := by
  obtain ⟨avx,env,s,t,ok,done⟩ := emit
  have run := ok
  unfold NativeLower.expr at run
  obtain ⟨⟨c,u⟩,entered,_⟩ := bindResult run
  obtain ⟨pt,saves,rest⟩ := enterPoint entered
  exact ⟨avx,env,s,t,c,u,pt,saves,ok,done,entered,rest⟩

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {state : MSSAState}

theorem Reached.emitted (path : Reached view l m base state)
    (ok : checkFlatX86 view m = true) (layout : flatLayout view m = some l)
    (single : ∀ fn ∈ m.funcs, (requirements m fn).dispatchBmi2 m.arch fn = false ∧
      (requirements m fn).dispatchVnni = false)
    (scalar : ∀ f ∈ l.funcs, f.native.frame.usesAvx2 = false) :
    ∃ fn ∈ m.funcs, fn.id = state.funcId ∧ Inside state.expr fn.body ∧
      ∃ f ∈ l.funcs, f.native.id = fn.id ∧ ∃ fr out,
        frame m.arch fn (requirements m fn) = .ok fr ∧ f.native.frame = fr.spec ∧
        f.native.blocks = forwardJumps fn.id (completed out) ∧
        Emitted (initialCtx m fn fr) (completed out) state.expr := by
  obtain ⟨_,_,fn,src,id,site,f,dst,fnId,lower,_⟩ := path.lowered ok layout
  obtain ⟨bmi,vnni⟩ := single fn src
  obtain ⟨fr,c,s,entry,out,plan,spec,_,_,body,_,blocks⟩ :=
    singleVersion lower (checkFlatX86_iff.mp ok).1 bmi vnni (scalar f dst)
  refine ⟨fn,src,id,site,f,dst,fnId,fr,out,plan,spec,blocks,Emitted.inside site ?_⟩
  exact ⟨(initialCtx m fn fr).avxActive,{},_,_,body,.inl rfl⟩

end LambekX86Proof.Flat.Stitch
