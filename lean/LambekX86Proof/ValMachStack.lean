import LambekX86Proof.ValMachSource

/-! A colour is the depth at which its allocation was pushed. Frame identities
are lexical, but locations and padded sizes are determined at run time. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

def colours : List (Loc × Nat) → MSSASlots
  | [] => []
  | (l,n)::xs => (xs.length,l,n) :: colours xs

theorem colours_fresh (xs : List (Loc × Nat)) {k} (ge : xs.length ≤ k) : (colours xs).lookup k = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨l,n⟩ := pair
    rw [List.length_cons] at ge
    have ne : k ≠ xs.length := by omega
    rw [colours,List.lookup_cons,show (k == xs.length) = false by simp [ne]]
    exact ih (by omega)

structure Storage (depth : Nat) (r : RawState) (s : MSSACore) : Prop where
  heap : s.heap = r.heap
  next : s.nextAddr = r.nextAddr
  used : s.stackUsed = r.stackUsed
  levels : depth = r.hwStack.length
  slots : s.stackSlots = colours r.hwStack
  status : s.status = r.status

variable {depth : Nat} {r y : RawState} {s : MSSACore}

theorem Storage.empty (h : Storage 0 r s) : r.hwStack = [] ∧ s.stackSlots = [] := by
  have eq := List.length_eq_zero_iff.mp h.levels.symm
  exact ⟨eq,by rw [h.slots,eq]; rfl⟩

private theorem reserve {addr n a len ptr al}
    (ok : RawMachine.allocate .w64 r addr n a true len ptr al = some y) :
    ∃ heap, r.heap.allocBlock .w64 addr n a true = some (r.heap.nextLoc,heap) ∧
      y.heap = heap ∧ y.nextAddr = max r.nextAddr (addr+n) ∧ y.status = r.status := by
  unfold RawMachine.allocate at ok
  obtain ⟨⟨l,g⟩,alloc,out⟩ := option_bind_some ok
  obtain ⟨_,rfl,_,_⟩ := RawHeap.alloc_fresh alloc
  unfold RawMachine.bind at out
  obtain ⟨_,_,res⟩ := option_bind_some out
  cases res
  exact ⟨g,alloc,rfl,rfl,rfl⟩

theorem Storage.push (h : Storage depth r s) {limit n a len ptr al}
    (run : r.status = .running)
    (raw : RawMachine.push .w64 r limit s.choice n a len ptr al = some y) :
    ∃ t, s.push limit depth n a ptr = some t ∧
      ((y.status = .trapped ∧ t.status = .trapped) ∨
       (y.status = .running ∧ Storage (depth+1) y t ∧ t.attempts = s.attempts+1 ∧
        t.regs.find? ptr = some (.ptr r.heap.nextLoc 0))) := by
  unfold RawMachine.push at raw
  unfold MSSACore.push
  rw [h.used,h.next,h.heap,h.slots,h.levels]
  dsimp only at raw ⊢
  split at raw
  · rename_i overflow
    rw [ite_eq_left overflow]
    cases raw
    exact ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩
  · rename_i fits
    obtain ⟨u,ok,eq⟩ := option_bind_some raw
    obtain ⟨g,alloc,heap,next,status⟩ := reserve ok
    cases eq
    rw [ite_eq_right fits]
    simp only [colours_fresh _ (Nat.le_refl _),Option.isNone_none,guard,↓reduceIte,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some,alloc]
    refine ⟨_,rfl,.inr ⟨status.trans run,⟨heap.symm,next.symm,rfl,rfl,rfl,
      h.status.trans status.symm⟩,rfl,?_⟩⟩
    exact SortedMap.find?_insert_same ..

theorem released {x} (raw : RawMachine.release r x true = some y) :
    ∃ l n rest b, r.hwStack = (l,n)::rest ∧ r.heap.getBlock l = some b ∧
      b.isStack = true ∧ r.heap.freeBlock l = some y.heap ∧
      y.hwStack = rest ∧ y.stackUsed = r.stackUsed-n ∧
      y.nextAddr = r.nextAddr ∧ y.status = r.status ∧
      y = {r with heap := y.heap, hwStack := rest, stackUsed := r.stackUsed-n} := by
  unfold RawMachine.release at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  split at raw <;> try contradiction
  obtain ⟨b,get,raw⟩ := option_bind_some raw
  obtain ⟨_,ok,raw⟩ := option_bind_some raw
  have stack := guarded ok
  simp only [Bool.and_eq_true,beq_iff_eq] at stack
  obtain ⟨g,free,raw⟩ := option_bind_some raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  rename_i k n rest slots
  obtain ⟨_,top,out⟩ := option_bind_some raw
  have eq := beq_iff_eq.mp (guarded top)
  subst k
  cases out
  exact ⟨_,_,_,b,slots,get,stack.2,free,rfl,rfl,rfl,rfl,rfl⟩

theorem Storage.pop (h : Storage depth r s) {x}
    (raw : RawMachine.release r x true = some y) :
    0 < depth ∧ ∃ t, s.pop (depth-1) = some t ∧ Storage (depth-1) y t ∧ t.regs = s.regs := by
  obtain ⟨l,n,rest,b,slots,get,stack,free,hw,used,next,status,_⟩ := released raw
  rw [h.levels,slots,List.length_cons,Nat.add_sub_cancel]
  refine ⟨Nat.succ_pos _,?_⟩
  unfold MSSACore.pop
  rw [h.slots,slots,colours,h.heap]
  simp only [get,stack,beq_self_eq_true,Bool.and_self,Option.bind_eq_bind,Option.bind_some,
    guard,↓reduceIte,Option.pure_def,free]
  exact ⟨_,rfl,⟨rfl,h.next.trans next.symm,by rw [used,h.used],by rw [hw],
    by rw [hw],h.status.trans status.symm⟩,rfl⟩

end LambekX86Proof.ValMach
