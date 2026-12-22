import LambekX86Proof.ValFlatAnchoredLexical
import LambekX86Proof.ValFlatAnchoredJoinScript

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}

theorem binderEmpty {base : Nat} {pt : Point}
    (sw : verifySW m = true) (member : fn ∈ m.funcs)
    (hit : (liveness m.arch fn)[base]? = some pt)
    (index : pt.site = base) (lt : ∀ i ∈ pt.regions, i < base) :
    (fn.shrinkWrap.saves.lookup base).getD [] = [] := by
  have ne : pt.regions.head? ≠ some pt.site := fun eq =>
    Nat.lt_irrefl _ (index ▸ lt _ (List.mem_of_mem_head? eq))
  have h := Live.noSave sw member (List.mem_of_getElem? hit) ne
  rwa [index] at h

theorem joinLanding {id : Nat} {scope : NativeLower.Scope} {d : NativeLower.Ctx}
    {z : NativeLower.Out} {site : Nat} {branch : RegAlloc.Tree}
    (loc : Location r fn fr f mem bs env labels seed prior (.jp j ps b n) i rank hops)
    (budget : Budget m fn scope b) (fresh : Fresh env (.jp j ps b n)) (book : Book (r.context f mem) bs)
    (dest : id ∈ bs.map NativeBlock.id)
    (dh : ContextOK m fn fr d) (index : z.site = site+1) (rev : z.rev = []) (lab : z.label = id)
    (run : Script bs d scope z b)
    (atBind : (seed.bind branch).At m fn
      (.node (Live.binderPt ps (analyze env b)) [analyze env b]) seed.regions site)
    (inside : Live.Here ((seed.bind branch).child (Live.binderPt ps (analyze env b)))
      m fn env b seed.regions (site+1)) :
    Landing r fn fr f mem bs env scope seed.caps seed.regions id ps b
      (Live.fill seed.caps (binder ps (analyze env b)).input) := by
  obtain ⟨bound,bscope,_⟩ := Defs.joined loc.scope
  let bind := seed.bind branch
  let bp := Live.binderPt ps (analyze env b)
  have hit := atBind.get
  refine ⟨dest,fun _ h => fresh _ (.tail _ (List.mem_append_left _ h)),bound,?_⟩
  refine ⟨bind.stamp bp,bind.child bp,List.mem_of_getElem? hit,rfl,rfl,?_,rfl,rfl,rfl,
    List.Subset.refl _,fun start size depth trail => ⟨descend loc.inside (.jpLeft .here),budget,bscope,loc.id,loc.spec,
    d,z,start,dh,by rw [index]; exact inside,run,?_⟩⟩
  · exact fun _ h => atBind.input (Hint.live h)
  unfold Cursor
  rw [lab,rev,List.reverse_nil]
  exact trail.atLabel book

theorem joinLex {id : Nat} {scope : NativeLower.Scope} {branch : RegAlloc.Tree}
    (member : fn ∈ m.funcs) (pos : Inside (.jp j ps b n) fn.body)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (fresh : Fresh env (.jp j ps b n)) (same : ScopeMatch scope labels)
    (names : Live.Names env.key (binder ps (analyze env b)).input)
    (landing : Landing r fn fr f mem bs env scope seed.caps seed.regions id ps b
      (Live.fill seed.caps (binder ps (analyze env b)).input)) :
    Lexical r fn fr f mem bs (Live.joinEnv env j ps b)
      {scope with joins := scope.joins.put j (id,ps)} (seed.cont branch) seed.regions
      (Ctrl.install s j ps b n) := by
  have free : env.joins.get j = none := fresh j (.head _)
  refine Lexical.enter (.join (lex.here.insert free _) free same
    ⟨rfl,rfl⟩ (SortedMap.find?_insert_same ..) names landing) ?_ rfl rfl
  intro k hit
  have ne : k ≠ j := fun eq => Ctrl.join_fresh (c := r.context f mem) member pos
    (List.mem_append_right _ (eq ▸ hit))
  exact (Verify.Table.get_put_ne _ _ ne).trans (fresh _ (.tail _ (List.mem_append_right _ hit)))

theorem Location.joinAt
    (loc : Location r fn fr f mem bs env labels seed prior (.jp j ps b n) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (expr : s.expr = .jp j ps b n) (member : fn ∈ m.funcs) :
    ∃ pt siteId ys k child scope,
      pt ∈ liveness m.arch fn ∧
      pt.liveIn ⊆ seed.input (analyze env (.jp j ps b n)) ∧
      SW.savedAt fn.shrinkWrap pt =
        Live.saved fn prior ++ (fn.shrinkWrap.saves.lookup siteId).getD [] ∧
      SW.savedAt fn.shrinkWrap pt = Live.saved fn seed.regions ∧
      child.input (analyze (Live.joinEnv env j ps b) n) ⊆ pt.liveIn ∧
      Ctrl.sequence fr true ((fn.shrinkWrap.saves.lookup siteId).getD []) = .ok ys ∧
      Ctrl.AtCode (r.context f mem) i k ys ∧
      Location r fn fr f mem bs (Live.joinEnv env j ps b) scope child seed.regions n k rank hops ∧
      Lexical r fn fr f mem bs (Live.joinEnv env j ps b) scope child seed.regions
        (Ctrl.install s j ps b n) := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  have sw := checkFlatX86_sw r.valid
  have valid := scalarInside r.valid member loc.inside
  obtain ⟨body,more⟩ := Bool.and_eq_true_iff.mp valid
  let nextEnv := Live.joinEnv env j ps b
  let branch := analyze nextEnv n
  let p := Live.joinPoint branch
  obtain ⟨atPt,cont,atBind,inside⟩ := pos.join more
  have hit := atBind.get
  have noSave := binderEmpty sw member hit atBind.index atBind.lt
  obtain ⟨ys,k,scope,x,d,z,joins,back,save,span,site,advance,contRun,dh,index,rev,lab,run,dest⟩ :=
    Script.join (ctx := r.context f mem) (s := out) (b := b) (n := n) (ps := ps) (j := j)
      (pt := seed.stamp p) ctx member atPt.get hit noSave cursor valid script
  obtain ⟨_,_,nscope⟩ := Defs.joined loc.scope
  have fresh := lex.fresh
  rw [expr] at fresh
  obtain ⟨bodyRoom,contRoom⟩ := loc.budget.join ⟨joins,back⟩ out.fresh
  have landing := joinLanding loc bodyRoom fresh cursor.book dest dh index rev lab run atBind inside
  have names := Live.Names.binder (ps := ps) (Live.Names.expression b pos.bound lex.here.targets
    atBind.bounds.2.1 body)
  let t := Ctrl.install s j ps b n
  let extended := {scope with joins := scope.joins.put j (out.fresh,ps)}
  have location : Location r fn fr f mem bs nextEnv extended (seed.cont branch)
      seed.regions n k rank hops :=
    ⟨descend loc.inside (.jpRight .here),contRoom,nscope,loc.id,loc.spec,
      c,x,off,ctx,by rw [site]; exact cont,contRun,advance⟩
  have lexical := joinLex (branch := branch) member loc.inside lex fresh ⟨joins,back⟩ names landing
  have incl : (seed.stamp p).liveIn ⊆ seed.input (analyze env (.jp j ps b n)) := by
    rw [analyze.eq_def]; exact atPt.input
  refine ⟨seed.stamp p,out.site,ys,k,seed.cont branch,extended,List.mem_of_getElem? atPt.get,
    incl,atPt.saves sw member,rfl,?_,save,span,location,lexical⟩
  exact fun _ h => Hint.live (Live.memThrough.mpr ⟨h,by simp [Live.Seed.stamp,p,Live.joinPoint]⟩)

theorem Location.join
    (loc : Location r fn fr f mem bs env labels seed prior (.jp j ps b n) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (path : Reached view l m r.base s) (live : s.status = .running) (expr : s.expr = .jp j ps b n)
    (old : AtBody r fn fr sp entry map env seed prior (.jp j ps b n) s a v)
    (ip : a.rip = pc view r.base i)
    (next : ∀ t child labels' k u y,
      Edge m t s → t = Ctrl.install s j ps b n →
      Location r fn fr f mem bs (Live.joinEnv env j ps b) labels' child seed.regions n k rank hops →
      Lexical r fn fr f mem bs (Live.joinEnv env j ps b) labels' child seed.regions t →
      AtBody r fn fr sp entry map (Live.joinEnv env j ps b) child seed.regions n t u y →
      u.rip = pc view r.base k → Above r.fp v y (sp+fr.spec.bytes) →
      r.Fragment active t u y) : r.Fragment active s a v := by
  have member := old.current.area.member
  obtain ⟨pt,id,ys,k,child,scope,site,incl,save,saved,sub,plan,span,location,lexical⟩ :=
    loc.joinAt lex expr member
  let t := Ctrl.install s j ps b n
  have edge : Edge m t s := by
    refine ⟨Nat.le_refl _,fun _ _ => rfl,?_⟩
    intro cs _
    exact (Ctrl.jp_step (c := r.context f mem) (s := install s cs)
      member loc.inside live expr labels id WordWidth.w64.maxAddr).1
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path site incl save plan span ip ?_
  intro u y frame here keep
  rw [saved] at frame
  refine .done (Run.Fragment.prepend (.single edge)
    (next _ _ _ _ _ _ edge rfl location lexical ?_ here keep))
  refine ⟨{frame.current with area := {frame.current.area with}},frame.abi,frame.rsp,
    frame.saved,frame.hidden,?_⟩
  intro x mem
  obtain ⟨val,w,home,h,bits,get,rel⟩ := frame.regs x (sub mem)
  refine ⟨_,_,_,h,bits,get,?_⟩
  cases home with
  | reg g => cases g <;> exact rel
  | spill k cl => cases cl <;> exact rel
  | remat q =>
    cases q with
    | staticAddr => exact rel
    | roLoad _ addr => cases addr <;> exact rel
    | _ => exact rel

end LambekX86Proof.Flat.Stitch
