import LambekX86Proof.ValFlatAnchoredLeafEnd
import LambekX86Proof.ValFlatAnchoredBody

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


/-- Only join continuations and ordinary steps can precede the first
block boundary in a leaf. The type of each jump target is witnessed
by the corresponding binder in the allocation schedule. -/
structure FirstLabels (m : MSSAProg) (fn : MSSAFunc) (env : RegAlloc.Env)
    (labels : NativeLower.Scope) : Prop where
  classes : env.cs = fn.classes
  back : env.back = none
  jumps : ∀ {j dst}, env.joins.get j = some dst →
    ∃ id pt, labels.joins.get j = some (id,dst.params) ∧ pt ∈ liveness m.arch fn ∧
      pt.defs = dst.params.map Prod.fst ∧ (dst.params.map Prod.fst).Nodup

theorem FirstLabels.initial : FirstLabels m fn (envFor m.arch fn) {} := by
  refine ⟨rfl,rfl,?_⟩
  intro j dst get
  simp [envFor,Live.nilGet] at get

theorem FirstLabels.extend {scope : NativeLower.Scope}
    (old : FirstLabels m fn env labels)
    (same : scope.joins = labels.joins) (site : pt ∈ liveness m.arch fn)
    (defs : pt.defs = ps.map Prod.fst) (nd : (ps.map Prod.fst).Nodup) :
    FirstLabels m fn (Live.joinEnv env j ps b)
      {scope with joins := scope.joins.put j (i,ps)} := by
  refine ⟨old.classes,old.back,?_⟩
  intro k dst get
  simp only [Live.joinEnv] at get
  simp only [same]
  by_cases eq : k = j
  · rw [eq,Verify.Table.get_put_same] at get
    cases Option.some.inj get
    exact ⟨i,pt,by rw [eq,Verify.Table.get_put_same],site,defs,nd⟩
  rw [Verify.Table.get_put_ne _ _ eq] at get ⊢
  exact old.jumps get

def FirstPath (m : MSSAProg) (fn : MSSAFunc) (fr : Frame)
    (bs : List NativeBlock) (e : MSSAExpr) :=
  Inside e fn.body ∧ ∃ c env labels seed prior s, ContextOK m fn fr c ∧
    Live.Here seed m fn env e prior s.site ∧ Budget m fn labels e ∧ Defs.Scope fn env e ∧
    FirstLabels m fn env labels ∧ Virgin s ∧ Script bs c labels s e

theorem FirstPath.step {op : MSSAInstr} (h : Leaf m fn fr) (ac : Alu.Context)
    (prog : ac.prog = m) (path : FirstPath m fn fr bs (.step op e)) :
    FirstPath m fn fr bs e := by
  subst m
  obtain ⟨sub,c,env,labels,seed,prior,s,ctx,pos,budget,scope,bound,start,out,run,done⟩ := path
  obtain ⟨pt,new,get,uses,defs,ordinary,fixedAt,_,_,_,_,_,_,_,_,whereAt⟩ := pos.step
  obtain ⟨single,_⟩ := Bool.and_eq_true_iff.mp (scalarInside ac.valid h.member sub)
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dh,scalar,temps,ys,save,rfl⟩ := ctx.enter get atSite
  obtain ⟨t,code,next⟩ := bindResult run
  have point := dh.ordinary h.member (List.mem_of_getElem? get) ordinary temps
  have opAt : Ordinary ac.prog d pt op := ⟨point,dh.arch,uses,defs,fixedAt⟩
  obtain ⟨xs,print,rfl⟩ := printed single dh.cold (scalar ordinary) code
  have mid := start.next (ys := ys) (by rw [h.noSave ac.valid save]; rfl)
  exact ⟨descend sub (.step .here),_,_,_,_,_,_,ctx.wide _,whereAt,budget.step,
    (Defs.stepped scope).2,bound,mid.emit (line opAt single print).frameless,_,next,done⟩

theorem FirstPath.join (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (path : FirstPath m fn fr bs (.jp j ps b e)) : FirstPath m fn fr bs e := by
  obtain ⟨sub,c,env,labels,seed,prior,s,ctx,pos,budget,scope,bound,start,out,run,done⟩ := path
  obtain ⟨_,more⟩ := Bool.and_eq_true_iff.mp (scalarInside ok h.member sub)
  obtain ⟨atPt,cont,atBind,_⟩ := pos.join more
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨_,_,_,ys,save,rfl⟩ := ctx.enter atPt.get atSite
  obtain ⟨v,next,run⟩ := bindResult run
  obtain ⟨⟨g,z⟩,entered,rest⟩ := bindResult run
  dsimp only at rest
  have finish := done.before ((Extends.entered entered).trans (.expression rest))
  obtain ⟨_,joins,back⟩ := ctx.bind labels s.fresh ps
  obtain ⟨defs,_,child⟩ := Defs.joined scope
  have mid := start.next (ys := ys) (by rw [h.noSave ok save]; rfl)
  refine ⟨descend sub (.jpRight .here),c,_,_,_,_,{s.emit ys with site := s.site+1,fresh := s.fresh+1},
    ctx,cont,(budget.join ⟨joins,back⟩ s.fresh).2,child,?_,⟨mid.empty,mid.label,mid.free⟩,
    _,next,finish⟩
  exact bound.extend joins (List.mem_of_getElem? atBind.get) rfl defs.unique

end LambekX86Proof.Flat.Stitch.Listing
