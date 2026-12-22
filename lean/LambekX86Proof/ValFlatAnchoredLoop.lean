import LambekX86Proof.ValFlatAnchoredHop

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins}

variable {xs : List Nat}

theorem Location.loop
    (loc : Location r fn fr f mem bs env labels seed prior (.loop xs ps b) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (member : fn ∈ m.funcs) (expr : s.expr = .loop xs ps b) :
    Hop r fn fr f mem bs prior seed.regions (seed.input (analyze env (.loop xs ps b))) s i rank hops xs := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  let next := Live.back env ps
  let p := Live.loopPt env xs ps (analyze next b)
  let pt := seed.stamp p
  let child := seed.loop p env.key
  obtain ⟨atPt,sub,inside⟩ := pos.loop
  have valid : checkScalarExpr m b = true := scalarInside r.valid member (descend loc.inside (.loop .here))
  obtain ⟨code,d,scope,t,dh,same,lab,site,rev,run,hit⟩ :=
    Script.loop (ctx := r.context f mem) (s := out) (pt := pt)
      ctx loc.id atPt.get valid script
  obtain ⟨space,budget⟩ := loc.budget.loop same out.fresh
  let inner := {scope with back := some (out.fresh,ps)}
  have fresh := lex.fresh
  rw [expr] at fresh
  obtain ⟨bound,defs⟩ := Defs.looped loc.scope
  have landing : Landing r fn fr f mem bs next inner child.caps seed.regions out.fresh ps b
      pt.through := by
    refine ⟨hit,fresh,bound,?_⟩
    refine ⟨pt,child,List.mem_of_getElem? atPt.get,rfl,rfl,List.Subset.refl _,
      rfl,rfl,rfl,sub,fun start size depth trail => ⟨descend loc.inside (.loop .here),budget,defs,loc.id,loc.spec,
      d,t,start,dh,by rw [site]; exact inside,run,?_⟩⟩
    unfold Cursor
    rw [lab,rev,List.reverse_singleton]
    exact ⟨cursor.book,trail,Linear.straight rfl,[],rfl,by intro _ _ _ _ h; simp at h,rfl⟩
  have incl : pt.liveIn ⊆ seed.input (analyze env (.loop xs ps b)) := by
    rw [analyze.eq_def]; exact atPt.input
  refine ⟨out,off,out.fresh,ps,b,some (ps.map Prod.fst,b),pt,.inl ⟨expr,rfl⟩,
    List.mem_of_getElem? atPt.get,rfl,?_,incl,atPt.saves (checkFlatX86_sw r.valid) member,
    rfl,cursor,code,space,next,inner,child.caps,pt.through,?_,landing,List.Subset.refl _⟩
  · rw [← lex.here.classes]; exact eq_of_beq atPt.bounds.1.valid
  exact .back lex.here ⟨rfl,rfl⟩ ⟨same,rfl⟩ landing

end LambekX86Proof.Flat.Stitch
