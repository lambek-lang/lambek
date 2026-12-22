import LambekX86Proof.ValFlatAnchoredErased

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp x d : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {core : MSSACore}

theorem silentThrough (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (update : Update s.toMSSACore op.defs core) :
    RegsRel r.fp v a core c.f c.fr sp pt.through := by
  have heap : core.heap = s.heap := by generalize op.defs = ds at update; cases update <;> rfl
  refine PointThrough ok.toPointOK old.regs ?_ (fun _ _ h => heap.symm ▸ h)
    (fun _ h => sameRecipe heap h) (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h)
  intro j hit
  apply update.find
  simpa [← ok.defs] using (List.mem_filter.mp hit).2

theorem silentFrame (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (update : Update s.toMSSACore op.defs core)
    (written : RegsRel r.fp v a core c.f c.fr sp op.defs) :
    AtPoint r c pt sp entry map pt.liveOut (after s core n []) a v := by
  refine ⟨update.current old.current _,old.abi,old.rsp,old.saved,old.hidden,afterRegs ?_⟩
  intro u mem
  by_cases hit : u ∈ op.defs
  · exact written u hit
  exact silentThrough ok old update u (List.mem_filter.mpr ⟨mem,by simp [ok.defs,hit]⟩)

theorem spillSlot {h : Homes} {k : Nat}
    (eq : NativeLower.homeSlot h x = some (.mem k)) :
    ∃ bank width, h[x]?.join = some (.spill k bank width) := by
  unfold NativeLower.homeSlot at eq
  split at eq <;> cases eq
  exact ⟨_,_,by assumption⟩

theorem coalesced (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (same : Listing.Coalesced c op)
    (step : stepMSSAInstr (machine m) s.toMSSACore op = some (core,[])) :
    AtPoint r c pt sp entry map pt.liveOut (after s core n []) a v := by
  obtain ⟨x,d,k,copy,left,right⟩ := same
  obtain ⟨bank,_,src⟩ := spillSlot left
  obtain ⟨other,_,dst⟩ := spillSlot right
  rw [ok.home] at src dst
  cases Hint.scalarSpill r.valid ok.member src
  cases Hint.scalarSpill r.valid ok.member dst
  have use : x ∈ pt.uses := by rw [ok.uses]; rcases copy with rfl|rfl <;> exact .head _
  have live : x ∈ pt.liveIn := List.mem_append_left _ (List.mem_eraseDups.mpr use)
  obtain ⟨val,w,loc,find,bits,hw,atLoc⟩ := old.regs x live
  cases Option.some.inj (hw.symm.trans src)
  have ds : op.defs = [d] := by rcases copy with rfl|rfl <;> rfl
  have eq : core = s.put d val := by
    rcases copy with rfl|rfl <;> rw [stepMSSAInstr,find] at step <;> cases step <;> rfl
  subst core
  apply silentFrame ok old
  · rw [ds]; exact .one _ _
  intro u mem
  rw [ds,List.mem_singleton] at mem
  subst u
  exact ⟨val,w,_,SortedMap.find?_insert_same ..,bits,dst,atLoc⟩

theorem rematFrame {q w} (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (scope : Defs.Scope c.f env (.step op n))
    (made : op.recipe = some (d,q)) (home : c.h[d]?.join = some (.remat w))
    (step : stepMSSAInstr (machine m) s.toMSSACore op = some (core,[])) :
    AtPoint r c pt sp entry map pt.liveOut (after s core n []) a v := by
  rw [ok.home] at home
  have recEq := Defs.rematerialized r.valid ok.member scope (Defs.recipeDef made) step home
  have found := (Defs.stepped scope).1.remat _ (Defs.recipeDef made) _ home
  simp only [made,Option.toList_some,List.mem_singleton,Prod.mk.injEq] at found
  cases found.2
  obtain ⟨family,_,ds⟩ := Listing.rematShape made (scalarHome r.valid ok.member home)
  have update := pureUpdate family step
  apply silentFrame ok old update
  intro u mem
  rw [ds,List.mem_singleton] at mem
  subst u
  have word : ∃ value, core.word d = some value := by
    unfold MSSAInstr.recipe at made
    have imm := scalarHome r.valid ok.member home
    split at made <;> cases made <;> try contradiction
    all_goals
      rw [stepMSSAInstr] at step
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
      repeat obtain ⟨_,_,step⟩ := step
      subst_vars
      simp [MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,mssaBits]
  obtain ⟨val,get⟩ := word
  obtain ⟨z,find,bits⟩ := Option.bind_eq_some_iff.mp get
  exact ⟨z,val.toBitVec,_,find,by simp [ValRel,bits],home,
    by rw [HomeRel,recEq,get]; rfl⟩

end LambekX86Proof.Flat.Stitch
