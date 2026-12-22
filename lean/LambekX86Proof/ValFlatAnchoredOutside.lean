import LambekX86Proof.ValFlatAnchoredStableHeap

/-! A user write may target a caller's local block. Only frame the
intervals that are disjoint from all writable source blocks. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem StackFault

variable {fp : Footprint} {v y : V} {h g : RawHeap} {map : HeapMap} {w : IntWidth}
  {x z : UInt64} {dest : IntRegs} {first top cursor l off lo hi e : Nat} {log : List UInt64}

def Protected (h : RawHeap) (map : HeapMap) (lo hi : Nat) :=
  ∀ i b, Live h i b → b.isStatic = false → ∀ j, HeapMap.holds b (map i) j → j < lo ∨ hi ≤ j

def Framed (fp : Footprint) (h : RawHeap) (map : HeapMap) (v y : V) :=
  ∀ {kind la bs}, Protected h map la (la + List.length bs) →
    PointsTo v.kernel.space fp v.mem kind la bs → PointsTo y.kernel.space fp y.mem kind la bs

theorem Replacement.protectedRange (edit : Replacement h g) (old : Protected h map lo hi) :
    Protected g map lo hi := by
  intro i c live mutableBlock j held
  obtain ⟨d,prior,base,size,_,st⟩ := edit.old i c live
  apply old i d prior (st.trans mutableBlock) j
  cases eq : map i <;> simpa only [eq,HeapMap.holds,base,size] using held

theorem Framed.keep (out : Framed fp h map v y) {kind la bs} (openSlot : Vacant h map lo hi)
    (left : lo ≤ la) (right : la + List.length bs ≤ hi)
    (held : PointsTo v.kernel.space fp v.mem kind la bs) :
    PointsTo y.kernel.space fp y.mem kind la bs := by
  apply out _ held
  intro i b live _ j mem
  have := openSlot _ _ live _ mem
  omega

namespace WriteResult
variable (post : WriteResult fp v first top cursor g map w x z dest dest y)
include post

theorem outside (heap : PendingHeapRel fp v cursor top h map) (idx : Indexed h)
    (ptr : resolvePtr h x = some (.ptr l off))
    (step : h.writeBytes l off (encodeWidth w z) = some g) : Framed fp h map v y := by
  unfold RawHeap.writeBytes at step
  split at step <;> try contradiction
  rename_i b hit
  split at step <;> try contradiction
  rename_i valid
  have live : Live h l b := ⟨hit,valid.1⟩
  have addr := resolved idx ptr live
  have len := valid.2.2.1
  obtain ⟨_,_,res,_,u,path,rfl⟩ := post
  have apart : u.kernel.space.Apart := res.pages.apart
  intro kind la bs free old
  have before : PointsTo u.kernel.space fp u.mem kind la bs := by
    rcases path with rfl|grew
    · exact old
    exact grew.keep old
  by_cases nil : bs.length = 0
  · have eq := List.length_eq_zero_iff.mp nil
    subst bs
    exact ⟨by simp⟩
  unfold written
  rw [← Mem.bytes]
  apply before.store_outside apart
  rw [List.length_map]
  change la + bs.length ≤ x.toNat ∨ x.toNat + (encodeWidth w z).length ≤ la
  by_cases left : la + bs.length ≤ x.toNat
  · exact .inl left
  right
  apply Nat.le_of_not_gt
  intro overlap
  rw [← addr] at overlap left
  have pos : 0 < (encodeWidth w z).length := by
    rw [encodeWidth_length]; cases w <;> decide
  let j := max la (b.baseAddr+off)
  have jl : b.baseAddr+off ≤ j := Nat.le_max_right ..
  have ja : la ≤ j := Nat.le_max_left ..
  have je : j < la + bs.length := Nat.max_lt.mpr ⟨by omega,by omega⟩
  have jh : j < b.baseAddr + b.size := Nat.max_lt.mpr ⟨by omega,by omega⟩
  have held := heap.covers live (j-b.baseAddr) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at held
  have := free _ _ live valid.2.1 j held
  omega

theorem ambient (old : Ambient fp first top cursor log v) : Ambient fp first top cursor log y := by
  obtain ⟨_,_,res,_,u,path,rfl⟩ := post
  refine ⟨res,?_,?_,?_⟩
  · apply storeHeap
    rcases path with rfl|grew
    · exact old.ready
    exact grew.heap old.ready
  · rcases path with rfl|grew
    · exact old.spare
    exact grew.spare old.spare
  · change TraceRel u log
    rcases path with rfl|grew
    · exact old.trace
    unfold TraceRel
    rw [grew.same.2.1]
    exact old.trace

theorem below (old : ImageBelow e v) (pos : 0 < e) : ImageBelow e y := by
  obtain ⟨_,_,_,_,u,path,rfl⟩ := post
  rcases path with rfl|grew
  · exact {old with }
  exact {old.grow pos grew with }

end WriteResult
end LambekX86Proof.Flat.Stitch
