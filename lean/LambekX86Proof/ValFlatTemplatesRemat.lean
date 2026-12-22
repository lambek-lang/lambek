import LambekX86Proof.ValFlatTemplatesBase

/-! The static addresses used for rematerialization survive changes to
the dynamic heap and all control transfers, including stack unwinding. -/
namespace LambekX86Proof.Flat
open LambekBackend LambekSpec

structure KeepsImage (h g : RawHeap) : Prop where
  code : g.codeAddrs = h.codeAddrs
  statics : g.staticLocs = h.staticLocs
  blocks : ∀ l b, h.getBlock l = some b → b.isStatic = true → g.getBlock l = some b

namespace KeepsImage
variable {h g : RawHeap} {a : MSSAMachine} {s t : MSSACore}

theorem refl (h : RawHeap) : KeepsImage h h := ⟨rfl,rfl,fun _ _ get _ => get⟩

theorem trans {z : RawHeap} (first : KeepsImage h g) (next : KeepsImage g z) :
    KeepsImage h z :=
  ⟨next.code.trans first.code,next.statics.trans first.statics,
    fun l b get st => next.blocks l b (first.blocks l b get st) st⟩

theorem alloc {addr size align stack l}
    (ok : h.allocBlock .w64 addr size align stack = some (l,g)) : KeepsImage h g := by
  refine ⟨?_,?_,fun _ _ get _ => RawHeap.alloc_preserves ok get⟩
  all_goals unfold RawHeap.allocBlock at ok; split at ok <;> cases ok <;> rfl

theorem write {l off xs} (ok : h.writeBytes l off xs = some g) : KeepsImage h g := by
  refine ⟨?_,?_,fun _ _ get st => RawHeap.static_preserved get st (.inl ok)⟩
  all_goals
    unfold RawHeap.writeBytes at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok <;> rfl

theorem free {l} (ok : h.freeBlock l = some g) : KeepsImage h g := by
  refine ⟨?_,?_,fun _ _ get st => RawHeap.static_preserved (xs := []) (off := 0) get st (.inr ok)⟩
  all_goals
    unfold RawHeap.freeBlock at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok <;> rfl

theorem push {limit k n al d} (ok : s.push limit k n al d = some t) : KeepsImage s.heap t.heap := by
  simp only [MSSACore.push] at ok
  split at ok
  · cases ok; exact refl _
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,⟨_,_⟩,step,rfl⟩ := ok
    exact alloc step

theorem pop {k} (ok : s.pop k = some t) : KeepsImage s.heap t.heap := by
  unfold MSSACore.pop at ok
  split at ok <;> try contradiction
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,step,rfl⟩ := ok
  exact free step

theorem freeCell {x} (ok : s.free x = some t) : KeepsImage s.heap t.heap := by
  simp only [MSSACore.free,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,step,rfl⟩ := ok
  exact free step

theorem allocCell (s : MSSACore) (n al minA d : Nat) :
    KeepsImage s.heap (s.alloc n al minA d).heap := by
  simp only [MSSACore.alloc,Id.run,pure]
  split
  · split
    · exact alloc (by assumption)
    · exact refl _
  · exact refl _

theorem instruction {i log} (step : stepMSSAInstr a s i = some (t,log)) :
    KeepsImage s.heap t.heap := by
  cases i <;> simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at step <;> try contradiction
  all_goals
    repeat (apply Exists.elim step; clear step; intro _ step; obtain ⟨heq,step⟩ := step)
    try obtain ⟨rfl,_⟩ := step
    first | exact refl _ | exact allocCell .. | skip
  case stackAlloc => exact push heq
  case stackFree => exact pop heq
  case freeCell => exact freeCell heq
  case store =>
    split at step <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,store,rfl,_⟩ := step
    exact write store

theorem enter {m k xs} (ok : s.enter m k xs = some t) : t.heap = s.heap := by
  cases k <;> simp only [MSSACore.enter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Option.bind_none,Option.bind_some] at ok <;> try contradiction
  all_goals
    repeat obtain ⟨_,_,ok⟩ := ok
    rfl

theorem jump {target xs} (ok : s.jump target xs = some t) : t.heap = s.heap := by
  simp only [MSSACore.jump,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  rfl

theorem resume {xs} (ok : s.resume xs = some t) : t.heap = s.heap := by
  simp only [MSSACore.resume,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    repeat obtain ⟨_,_,ok⟩ := ok
    rfl

theorem control (ok : s.control a = some t) : t.heap = s.heap := by
  unfold MSSACore.control at ok
  split at ok <;> try contradiction
  case h_1 =>
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · have h := enter ok; exact h
  case h_4 =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    have h := jump ok; exact h
  case h_5 => have h := jump ok; exact h
  case h_8 => exact resume ok
  all_goals
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    repeat obtain ⟨_,_,ok⟩ := ok
    first | rfl | exact enter ok | exact jump ok

theorem step {u w : MSSAState} (ok : MSSAStep a u w) : KeepsImage u.heap w.heap := by
  unfold MSSAStep stepMSSA at ok
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold MSSACore.transition at h
  split at h
  · obtain ⟨⟨_,_⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    have same := instruction hi; exact same
  · obtain ⟨_,hc,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    change KeepsImage u.heap _
    exact (control hc).symm ▸ refl _

theorem star {u w : MSSAState} (ok : MSSAStar a u w) : KeepsImage u.heap w.heap := by
  induction ok with
  | refl => exact refl _
  | cons h _ ih => exact (step h).trans ih

end KeepsImage

variable {s t : MSSAState} {a : MSSAMachine} {view : ElfView} {base : Nat}
  {img : ImageOffsets} {q : RematRecipe}

theorem imagePreserved (image : AddressRel view base img s.heap)
    (keep : KeepsImage s.heap t.heap) : AddressRel view base img t.heap := by
  refine ⟨keep.code.trans image.code,image.bounds,?_,?_⟩
  · intro id l lookup
    rw [keep.statics] at lookup
    obtain ⟨b,off,file,addr,bs,data,ro,⟨get,alive⟩,st,rest⟩ := image.statics id l lookup
    exact ⟨b,off,file,addr,bs,data,ro,⟨keep.blocks _ _ get st,alive⟩,st,rest⟩
  · rw [keep.statics]; exact image.complete

theorem immutableRecipe (image : AddressRel view base img s.heap)
    (keep : KeepsImage s.heap t.heap) (imm : immutableRemat q = true) :
    recipe t.toMSSACore q = recipe s.toMSSACore q := by
  cases q with
  | imm => rfl
  | fnAddr => simp only [recipe,keep.code]
  | staticAddr i d =>
    simp only [recipe,evalAddr,keep.statics]
    cases h : s.heap.staticLocs.lookup i with
    | none => rfl
    | some l =>
      obtain ⟨b,_,_,_,_,_,_,⟨get,_⟩,st,_⟩ := image.statics i l h
      simp only [bind,Option.bind_some,mssaBits,get,keep.blocks l b get st]
  | roLoad | roLoadVec => contradiction

theorem immutableRemat_step (image : AddressRel view base img s.heap)
    (step : MSSAStep a s t) (imm : immutableRemat q = true) :
    recipe t.toMSSACore q = recipe s.toMSSACore q :=
  immutableRecipe image (KeepsImage.step step) imm

theorem immutableRemat_star (image : AddressRel view base img s.heap)
    (steps : MSSAStar a s t) (imm : immutableRemat q = true) :
    recipe t.toMSSACore q = recipe s.toMSSACore q :=
  immutableRecipe image (KeepsImage.star steps) imm

end LambekX86Proof.Flat
