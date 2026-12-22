import LambekX86Proof.ValFlatAnchoredUserStore

/-! A stack address is materialized by LEA. Only a destination spill can
fault here. Allocating a block does not initialize its payload. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j k d size al p : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {g : RawHeap} {fn : MSSAFunc} {fr : NativeLower.Frame}

theorem Current.fresh (cur : Current r fn fr sp map s v) : map s.heap.nextLoc = none := by
  by_cases miss : map s.heap.nextLoc = none
  · exact miss
  obtain ⟨_,get,_⟩ := cur.area.heap.domain _ miss
  rw [cur.area.index.fresh] at get
  contradiction

theorem TextSafe.push (safe : TextSafe r s.heap map) (cur : Current r fn fr sp map s v)
    (step : s.heap.allocBlock .w64 (sp+p) size al true = some (s.heap.nextLoc,g)) :
    TextSafe r g map := by
  intro i b live writable j held
  by_cases eq : i = s.heap.nextLoc
  · subst i
    cases Option.some.inj (live.1.symm.trans (RawHeap.alloc_fresh step).2.2.2)
    rw [cur.fresh] at held
    change sp+p ≤ j ∧ j < sp+p+size at held
    have := cur.text
    omega
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  have found := live.1
  unfold RawHeap.getBlock at found
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm eq)] at found
  exact safe _ _ ⟨found,live.2⟩ writable _ held

theorem Ordinary.localAlloc (ok : Ordinary m c pt (.stackAlloc k size al d))
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.stackAlloc k size al d) n)
    (inside : Inside (.step (.stackAlloc k size al d) n) c.f.body)
    (scope : Defs.Scope c.f env (.step (.stackAlloc k size al d) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c (.stackAlloc k size al d) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ p g, let t := after s (Mem.pushed s.toMSSACore k size al d (sp+p) g) n []
      c.fr.stack.lookup k = some p →
      s.heap.allocBlock .w64 (sp+p) size al true = some (s.heap.nextLoc,g) →
      Edge m t s → ∀ e z, AtPoint r c pt sp entry map pt.liveOut t e z →
      e.rip = pc view r.base j → Above r.fp v z (sp+c.fr.spec.bytes) →
      r.block Q e z) : r.block Q a v := by
  obtain ⟨_,_,_,pre,lower,save,rfl⟩ := print.normal ok scope (fun h => h)
  obtain ⟨mid,front,spill⟩ := cut span
  obtain ⟨_,loads,work⟩ := cut front
  refine ok.reloads old pre loads ip ?_
  intro b start loaded
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  obtain ⟨dst,rd,_⟩ := ok.output (x := d) (by rw [ok.defs]; exact .head _)
  have area := old.current.area
  refine .step (.ofStep (Run.localStep (fn := c.f) (map := map) (cursor := sp-headroom)
    path live (by rw [rsp]; exact area) old.current.code start (window work) expr inside rd lower
    (Q := r.block Q) ?_)) (fun _ _ h => h)
  intro p g get
  rw [rsp]
  intro addr u step edge post rel
  let result := {b.set (reg dst) (Bits.ofNat 64 addr) with rip := pc view r.base mid}
  let core := Mem.pushed s.toMSSACore k size al d addr g
  have cur : Current r c.f c.fr sp map u v := by
    obtain ⟨q,find,_,fits,_⟩ := (LocalLayout.fromFrame ok.arch area.plan).1.slot
      (stackCovers ok.arch inside) (scalarStackAlloc r.valid area.member inside)
    cases Option.some.inj (get.symm.trans find)
    refine {old.current with
      area := post
      resident := old.current.resident.push (by have := old.current.floor; omega) step old.current.fresh
      part := old.current.part.push step old.current.fresh (Nat.le_add_right sp p) (by
        have := area.hi; unfold addr; omega)
      vacant := old.current.vacant.push step old.current.fresh (.inl (Nat.le_add_right sp p))
      image := imagePreserved old.current.image (.alloc step)
      ambient := {old.current.ambient with trace := ?_}}
    simpa [u,after] using old.current.ambient.trace
  have assigned : Alu.Assigned c (.stackAlloc k size al d) core b.gpr result.gpr := by
    constructor
    · intro x hit
      cases List.mem_singleton.mp hit
      obtain ⟨word,hw,eq⟩ := Option.map_eq_some_iff.mp rel
      refine ⟨dst,word,rd,?_,?_⟩
      · simp only [core,Mem.pushed,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same]
        exact hw
      exact (Table.get_set_self ..).trans eq.symm
    intro g _ other
    exact (Table.get_set' ..).trans (ite_eq_right (other d (.head _) dst rd))
  have done := ok.afterHeap (t := u) (d := result) old loaded assigned cur (by
    intro x hit
    have ne : x ≠ d := by simpa [ok.defs,MSSAInstr.defs] using (List.mem_filter.mp hit).2
    exact SortedMap.find?_insert_ne _ _ ne) (.alloc step) (.alloc step) (fun _ h => h)
  refine commitValue (path.step edge) ok.toPointOK ok.defs ⟨d,rfl⟩ ?_ done assigned.1 save
    spill rfl (next p g get step edge)
  intro x hit q home
  exact ((Defs.stepped scope).1.impossible hit home).elim

end LambekX86Proof.Flat.Stitch
