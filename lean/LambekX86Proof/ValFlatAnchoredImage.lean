import LambekX86Proof.ValFlatAnchoredData
import LambekX86Proof.ValFlatBodyImage

namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

namespace Statics
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {id loc : Nat} {b : AllocBlock}

def offset (l : FlatLayout) (loc : Nat) :=
  ((l.heap.getBlock loc).map (fun b => b.baseAddr - l.roAddr)).getD 0

def image (m : MSSAProg) (l : FlatLayout) : ImageOffsets :=
  ⟨textOffsets m l,l.heap.staticLocs.map (fun p => (p.1,offset l p.2))⟩

theorem findOffset (m : MSSAProg) (l : FlatLayout) (id : Nat) :
    (image m l).data.lookup id = (l.heap.staticLocs.lookup id).map (offset l) := by
  unfold image
  dsimp only
  generalize l.heap.staticLocs = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.lookup_cons,List.lookup_cons]
    cases test : id == x.1 <;> first | exact ih | rfl

theorem linkFacts (layout : flatLayout view m = some l) :
    (∀ s ∈ m.statics, s.bytes ≠ []) ∧ (view.isDyn = true → ∀ s ∈ m.statics, s.relocs = []) := by
  obtain ⟨_,_,_,_,link⟩ := flatLayout_lower layout
  simp only [Flat.link,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at link
  refine ⟨fun s mem => (link.1.1.1.2 s mem).2,?_⟩
  intro dyn d mem
  have ok := link.1.1.2.symm.trans dyn
  exact List.isEmpty_iff.mp (List.all_eq_true.mp ok d mem)

theorem nonzero {p : Prog} {h : RawHeap} {s : StaticDecl}
    (valid : h.staticsOk p = true) (mem : s ∈ p.statics)
    (bytes : s.bytes ≠ []) (find : h.staticLocs.lookup s.id = some loc)
    (get : h.getBlock loc = some b) : 0 < b.size := by
  have all := (Bool.and_eq_true_iff.mp valid).2
  have ok := List.all_eq_true.mp all s mem
  simp only [find,get,bind,Option.bind_some,Option.isSome_iff_exists,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,guarded⟩ := ok
  simp [guard] at guarded
  rw [guarded.2.2.1]
  exact List.length_pos_iff.mpr bytes

theorem raw (r : Run view l m) : AddressRel view 0 (image m l) l.heap := by
  obtain ⟨init,link,ro⟩ := checkFlatX86_data r.valid r.layout
  have dir := directory init
  have wf := (parts init).2.1
  have size : ∀ i b, l.heap.getBlock i = some b → b.bytes.length = b.size :=
    fun _ _ hit => ((shape wf).2.1 _ (BlockIndex.member hit)).2
  refine ⟨rawCode r.valid r.layout,r.textBounds,?_,?_⟩
  · intro id loc find
    have hitId : id ∈ m.statics.map StaticDecl.id := List.mem_reverse.mp (dir.2.1 _ _ find)
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hitId
    obtain ⟨i,b,pre,bs,post,hit,get,base,rel,eq⟩ := data link size d mem
    cases Option.some.inj (hit.symm.trans find)
    obtain ⟨st,_,live,_⟩ := dir.2.2 _ (BlockIndex.member get)
    have nz := nonzero (parts init).2.2 mem ((linkFacts r.layout).1 _ mem) find get
    have len := rel.length.trans (size _ _ get)
    have nonempty : l.roBytes ≠ [] := by
      intro empty
      have := congrArg List.length (eq.symm.trans empty)
      simp only [List.length_append,List.length_nil] at this
      omega
    refine ⟨b,pre.length,l.roOff,l.roAddr,l.roBytes,?_,?_,⟨get,live⟩,st,?_,?_,?_⟩
    · rw [findOffset,find,Option.map_some]
      simp [offset,get,base]
    · rw [ro]; simp [FlatLayout.roRange,nonempty]
    · rw [Nat.zero_add]; exact base
    · rw [eq,List.length_append,List.length_append,len]; omega
    · rw [eq,List.append_assoc,List.drop_left,← len,List.take_left]
      exact rel
  intro id off hit
  rw [findOffset] at hit
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp hit
  rw [h]; rfl

theorem initialShift (main : r.Main fn t) : Shift r.base l.heap t.heap := by
  have rawHeap := (checkFlatX86_data r.valid r.layout).1
  obtain ⟨_,init⟩ := main.init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
  obtain ⟨_,_,_,_,_,heap,_,_,rfl⟩ := init
  refine installBoth (fun _ mem => staticBias r.layout r.image mem) ?_ rawHeap heap
  cases dyn : view.isDyn with
  | true => exact .inr ((linkFacts r.layout).2 dyn)
  | false =>
    have zero := r.image.fixed dyn
    exact .inl ⟨zero,by simp [codeMap,zero]⟩

theorem loaded (main : r.Main fn t) : AddressRel view r.base (image m l) t.heap := by
  have rel := initialShift main
  have old := raw r
  refine ⟨initialCode main.init,r.textBounds,?_,?_⟩
  · intro id loc hit
    rw [rel.locs] at hit
    obtain ⟨b,n,file,addr,bs,find,range,live,st,eq,endp,seq⟩ := old.statics _ _ hit
    refine ⟨shift r.base b,n,file,addr,bs,find,range,⟨?_,live.2⟩,st,?_,endp,seq⟩
    · rw [rel.get,live.1]; rfl
    simp [shift,eq,Nat.add_assoc]
  intro id off hit
  rw [rel.locs]
  exact old.complete _ _ hit

end Statics
end LambekX86Proof.Flat.Stitch
