import LambekX86Proof.ValFlatTemplatesAluFrame
import LambekX86Proof.EndToEndEntry
import LambekX86Proof.EndToEndTrap

/-! Recover the exact source addresses from the loaded ELF. Startup code
lies outside the function-pointer domain. -/
namespace LambekX86Proof.Flat
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

variable {v : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {p : Prog} {plan : CertLivePlan} {ω : Type} {h launch} {s : Closed interface State ω}

private theorem placement {text off fs gs} (placed : Placed v text off fs gs) :
    (gs.map FlatFunc.start).Nodup ∧ ∀ g ∈ gs, off ≤ g.start ∧ v.entryOff + g.start < v.textEnd := by
  suffices (gs.map FlatFunc.start).Nodup ∧ off + v.entryOff ≤ v.textEnd ∧
      ∀ g ∈ gs, off ≤ g.start ∧ v.entryOff + g.start < v.textEnd from ⟨this.1,this.2.2⟩
  induction placed with
  | done last => exact ⟨.nil,by omega,by simp⟩
  | next here _ ih =>
    obtain ⟨eq,lt⟩ := mainBounds here
    obtain ⟨nd,last,all⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,by omega,?_⟩
    · intro mem
      obtain ⟨g,hg,e⟩ := List.mem_map.mp mem
      have := (all g hg).1
      omega
    intro g mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨by omega,by omega⟩
    exact ⟨by have := (all g later).1; omega,(all g later).2⟩

private theorem addresses (mach : checkMach p m plan = true)
    (layout : flatLayout v m = some l) (image : InitialLayout v base h launch s) :
    CodeAddrsOk p (codeMap v l m base) := by
  obtain ⟨_,loaded⟩ := image
  obtain ⟨_,checked⟩ := ValMach.checked mach
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed layout
  obtain ⟨distinct,bounds⟩ := placement placed
  have ids : (codeMap v l m base).map Prod.fst = m.funcs.map MSSAFunc.id := by
    simpa [Stitch.textOffsets,codeMap,Function.comp_def] using (Stitch.textIds layout).1
  have keys := ids.symm ▸ (Stitch.textIds layout).2
  refine ⟨keys,?_,?_,?_⟩
  · have nd : ((l.funcs.map FlatFunc.start).take m.funcs.length).Nodup := distinct.take
    rw [← List.map_take] at nd
    have inj : Function.Injective (fun n => base + (origin v + n)) := by
      intro a b e; exact Nat.add_left_cancel (Nat.add_left_cancel e)
    have mapped : (((l.funcs.take m.funcs.length).map FlatFunc.start).map
        (fun n => base + (origin v + n))).Nodup := List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) (show List.Pairwise (· ≠ ·) _ from nd)
    simpa [codeMap,Function.comp_def,List.map_take] using mapped
  · intro x mem
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp mem
    have lt := (bounds g (List.mem_of_mem_take found)).2
    have low := loaded.low
    rw [loaded.parsed.size] at low
    rw [checked.width]
    change 0 < base + (v.baseVaddr + v.entryOff + g.start) ∧
      base + (v.baseVaddr + v.entryOff + g.start) < 2 ^ 64
    have := loaded.parsed.offset
    omega
  intro f mem
  have hit : p.lookupFunc? f.id = some f := by
    rw [← Verify.index_functions checked.index]
    exact (Verify.Table.make_get_mem (Verify.index_sound checked.index).funcs _ _).mpr
      (List.mem_map.mpr ⟨_,mem,rfl⟩)
  obtain ⟨g,get,_⟩ := checked.lookup hit
  have present : f.id ∈ (codeMap v l m base).map Prod.fst := by
    rw [ids]
    exact List.mem_map.mpr ⟨g,List.mem_of_find?_eq_some get,eq_of_beq (List.find?_some (p := fun g : MSSAFunc => g.id == f.id) get)⟩
  obtain ⟨⟨id,addr⟩,inside,e⟩ := List.mem_map.mp present
  change id = f.id at e
  subst id
  exact ⟨addr,Ctrl.Link.lookup keys inside⟩

private theorem heap (entry : entryOK p = true) (mach : checkMach p m plan = true)
    (flat : checkFlatX86 v m = true) (layout : flatLayout v m = some l)
    (image : InitialLayout v base h launch s) :
    0 < base + l.roAddr ∧
    ∃ raw, RawHeap.initStaticHeap p (codeMap v l m base) (base + l.roAddr) = some raw := by
  obtain ⟨_,loaded⟩ := image
  obtain ⟨_,checked⟩ := ValMach.checked mach
  obtain ⟨_,_,_,_,link⟩ := flatLayout_lower layout
  have static := (checkFlatX86_data flat layout).1
  simp only [Flat.link,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
    Option.bind_eq_some_iff,Option.map_eq_some_iff] at link
  obtain ⟨⟨⟨_,dyn⟩,_⟩,_,_,_,_,_,_,eq⟩ := link
  constructor
  · rw [← eq]
    let a := m.statics.foldl (fun a s => max a s.align) 4096
    have le (ss : List StaticDecl) (n : Nat) :
        n ≤ ss.foldl (fun a s => max a s.align) n := by
      induction ss generalizing n with
      | nil => exact Nat.le_refl _
      | cons s ss ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)
    have bound : 4096 ≤ a := le _ _
    have one := Alu.align_ge v.textEnd 4096 (by decide)
    have two := Alu.align_ge (v.baseVaddr + align v.textEnd 4096) a (by omega)
    have := loaded.parsed.inside
    change 0 < base + NativeLower.alignUp (v.baseVaddr + align v.textEnd 4096) a
    unfold align at *
    omega
  by_cases empty : p.statics = []
  · unfold RawHeap.initStaticHeap RawHeap.staticsOk
    rw [empty]
    exact ⟨_,rfl⟩
  have fixed : base = 0 := by
    apply loaded.fixed
    rw [dyn,checked.statics]
    have test := (Bool.and_eq_true_iff.mp entry).2
    simpa [empty] using test
  subst base
  refine ⟨l.heap,?_⟩
  unfold staticHeap RawHeap.initStaticHeap RawHeap.staticsOk at static
  unfold RawHeap.initStaticHeap RawHeap.staticsOk codeMap
  simp only [Nat.zero_add,checked.width,← checked.statics]
  exact static

theorem RawInput.of_checks (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (closed : p.hasExtern = false) (entry : entryOK p = true) (mach : checkMach p m plan = true)
    (flat : checkFlatX86 v m = true) (layout : flatLayout v m = some l)
    (image : InitialLayout v base h launch s) : RawInput p v l m base := by
  obtain ⟨types,built⟩ := (collectRawProgTypes_iff p).mp (verifyProg_collectProgTypes ver)
  obtain ⟨f,main,ports⟩ := Entry.ports entry
  obtain ⟨pos,_,stat⟩ := heap entry mach flat layout image
  obtain ⟨r,init⟩ := Entry.initRaw pos main ports stat
  obtain ⟨_,conc,_,eq⟩ := Entry.liftRaw solo init
  refine ⟨solo,closed,Flat.addresses mach layout image,types,f,r,built,main,init,?_⟩
  rw [← Entry.heapEq eq]
  exact ports.init conc

end LambekX86Proof.Flat
