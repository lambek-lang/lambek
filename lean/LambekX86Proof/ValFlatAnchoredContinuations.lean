import LambekX86Proof.ValFlatAnchoredRetention

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

/-- No user-visible stack block intersects this private interval.
Addresses are absolute, so the property survives a change of RSP. -/
def PrivateRange (h : RawHeap) (lo hi : Nat) :=
  ∀ i b, Live h i b → b.isStack = true → ∀ j, b.baseAddr ≤ j → j < b.baseAddr + b.size →
    j < lo ∨ hi ≤ j

theorem PrivateRange.sub (old : PrivateRange h low high) {x z : Nat}
    (l : low ≤ x) (u : z ≤ high) : PrivateRange h x z := by
  intro i b live stack j left right
  have := old i b live stack j left right
  exact this.imp (fun lt => Nat.lt_of_lt_of_le lt l) (Nat.le_trans u)

theorem Retention.privateRange (keep : Retention limit h g) (old : PrivateRange h low high)
    (le : limit ≤ low) : PrivateRange g low high := by
  intro i b live stack j left right
  by_cases lt : j < low
  · exact .inl lt
  have enough := Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_of_not_gt lt)) right
  obtain ⟨c,hit,st,bc,nc⟩ := keep.prior i b live stack (Nat.lt_of_lt_of_le enough (Nat.add_le_add_left (Nat.le_max_right ..) _))
  exact old i c hit st j (by rw [bc]; exact left) (by rw [bc,nc]; exact right)

theorem PrivateRange.vacant (old : PrivateRange h low high)
    (part : Partition h map sp top v)
    (lo : v.kernel.stack.low * pageBytes ≤ low) (hi : high ≤ top) :
    Vacant h map low high := by
  intro i b live j held
  have p := part i b live
  split at p
  · rename_i stack
    rw [p.1] at held
    exact old i b live stack j held.1 held.2
  have := p.2 j held
  omega

structure Preserved (fp : Footprint) (limit top : Nat) (h : RawHeap) (v : V)
    (g : RawHeap) (y : V) : Prop where
  heap : Retention limit h g
  frame : ∀ {kind la bs}, limit ≤ la → la + List.length bs ≤ top →
    PrivateRange h la (la + List.length bs) →
    PointsTo v.kernel.space fp v.mem kind la bs → PointsTo y.kernel.space fp y.mem kind la bs

variable {u : RawHeap} {z : V}

theorem Preserved.above (keep : Above fp v y limit) :
    Preserved fp limit top h v h y :=
  ⟨.refl _ _,fun lo _ _ => keep lo⟩

theorem Preserved.refl (fp limit top h v) : Preserved fp limit top h v h v :=
  .above (fun _ held => held)

theorem Preserved.raise (old : Preserved fp limit top h v g y) (le : limit ≤ low) :
    Preserved fp low top h v g y :=
  ⟨old.heap.raise le,fun lo => old.frame (Nat.le_trans le lo)⟩

theorem Preserved.trans (left : Preserved fp limit top h v g y)
    (right : Preserved fp limit top g y u z) : Preserved fp limit top h v u z :=
  ⟨left.heap.trans right.heap,fun lo hi safe held =>
    right.frame lo hi (left.heap.privateRange safe lo) (left.frame lo hi safe held)⟩

theorem Change.preserved (post : Change fp low top h map v g updated y)
    (part : Partition h map sp top v) (bound : low ≤ limit)
    (mapped : v.kernel.stack.low * pageBytes ≤ limit) : Preserved fp limit top h v g y := by
  refine ⟨post.heap.retain.raise bound,?_⟩
  intro kind la bs lo hi safe held
  have outside := safe.vacant part (Nat.le_trans mapped lo) hi
  exact post.frame (Nat.le_trans bound lo) hi (fun _ _ live _ => outside _ _ live) held

theorem Preserved.interval (post : Preserved fp limit top h v g y) (le : limit ≤ low)
    (hi : high ≤ top) (free : PrivateRange h low high) : Interval fp v y low high :=
  fun l u => post.frame (Nat.le_trans le l) (Nat.le_trans u hi) (free.sub l u)

theorem Coverage.privateRange (cover : Coverage limit h ss)
    (locals : Locals (requirements m fn).stack fr sp h ss)
    (after : ∀ k off, fr.stack.lookup k = some off → low ≤ off)
    (bound : sp+low ≤ limit) : PrivateRange h high (sp+low) := by
  intro i b live stack j left right
  rcases cover _ _ live stack with hi|⟨k,cost,mem⟩
  · right
    exact Nat.le_trans bound (Nat.le_trans hi left)
  obtain ⟨off,c,get,prior,_,base,_⟩ := locals.slot _ _ _ mem
  cases Option.some.inj (prior.1.symm.trans live.1)
  have := after _ _ get
  right
  exact Nat.le_trans (Nat.add_le_add_left this _) (by rwa [← base])

end LambekX86Proof.Flat.Stitch
