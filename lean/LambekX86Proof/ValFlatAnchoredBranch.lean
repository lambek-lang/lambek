import LambekX86Proof.ValFlatAnchoredArmPath
import LambekX86Proof.ValFlatAnchoredLocation
import LambekX86Proof.ValFlatAnchoredFork
import LambekX86Proof.ValFlatAnchoredSiteSave

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops : Nat} {active : MSSAState → Post}
  {q : MachCond} {es : List MSSAExpr}

theorem Location.branch
    (loc : Location r fn fr f mem bs env labels seed prior (.branch q es) i rank hops)
    (path : Reached view l m r.base s) (live : s.status = .running) (expr : s.expr = .branch q es)
    (old : AtBody r fn fr sp entry map env seed prior (.branch q es) s a v)
    (ip : a.rip = pc view r.base i)
    (next : ∀ e child j n h b y, Edge m {s with expr := e} s →
      e ∈ es → child.caps = seed.caps → child.locked = seed.locked →
      (seed.locked = true → child.regions = seed.regions ∧ child.locked = true) →
      Location r fn fr f mem bs env labels child seed.regions e j n h →
      AtBody r fn fr sp entry map env child seed.regions e {s with expr := e} b y →
      b.rip = pc view r.base j → Above r.fp v y (sp+fr.spec.bytes) →
      active {s with expr := e} b y ∧
        (Earlier rank hops n h → r.Fragment active {s with expr := e} b y)) :
    r.Fragment active s a v := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  have member := old.current.area.member
  have valid : checkScalarArms m es = true := scalarInside r.valid member loc.inside
  obtain ⟨arm,e,eval,chosen,edge⟩ := path.branch r.safe live expr
  obtain ⟨atPt,child,childPos,caps,same,locked,sub⟩ := pos.arm valid chosen
  obtain ⟨d,j,k,ys,loads,ls,xs,dok,point,save,reload,pre,body,fork⟩ :=
    Script.branch ctx member atPt.get rfl cursor valid script
  have incl : (seed.stamp (Live.branchPt q (analyzeArms env es))).liveIn ⊆
      seed.input (analyze env (.branch q es)) := by
    rw [analyze.eq_def]; exact atPt.input
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path (List.mem_of_getElem? atPt.get) incl
    (atPt.saves (checkFlatX86_sw r.valid) member) save pre ip ?_
  intro b y frame here keep
  rw [← dok.func,← dok.frame] at frame
  have id : d.f.id = f.native.id := by rw [dok.func,loc.id]
  refine .done (point.fork (e := e) dok.arch id rfl rfl path eval frame reload body here fork sub ?_)
  intro dest pick start n h trail a' z after rip above
  obtain ⟨hit,x,site,lab,rev,d',dh,run⟩ := fork.arm pick chosen
  rw [dok.func,dok.frame] at dh
  rw [dok.frame] at above
  have new : Location r fn fr f mem bs env labels child seed.regions e start n h := by
    refine ⟨descend loc.inside (.arm hit .here),loc.budget.arm hit,Defs.branched loc.scope hit,loc.id,loc.spec,
      d',x,start,dh,site.symm ▸ childPos,run,?_⟩
    unfold Cursor
    rw [lab,rev,List.reverse_nil]
    exact trail.atLabel cursor.book
  unfold AtPoint at after
  rw [dok.func,dok.frame] at after
  obtain ⟨paid,silent⟩ := next _ _ _ _ _ _ _ edge hit caps same locked new after rip
    (fun le h => above le (keep le h))
  exact ⟨Run.Fragment.again edge paid,fun lt => Run.Fragment.prepend (.single edge) (silent lt)⟩

end LambekX86Proof.Flat.Stitch
