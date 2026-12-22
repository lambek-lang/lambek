import LambekX86Proof.ValMachPopEvent
import LambekX86Proof.ValMachBatch
import LambekX86Proof.ValMachPackTypes

/-! Common register extension for stack and heap allocations. Both
allocate a length, a physical pointer, and an erased alignment proof. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {x y : Verify.Ctx} {c : Ctx} {v : Values}
  {len ptr al l : Nat} {n addr : UInt64}

def born (r : RawState) (len ptr al l : Nat) (n : UInt64) :=
  RawMachine.put (RawMachine.put (RawMachine.put r len (.word n)) ptr (.ptr l 0)) al .zeroSlot

theorem WordEnv.zero (words : WordEnv r v) (d) : WordEnv (RawMachine.put r d .zeroSlot) v := by
  intro i a hit
  change (r.regs.insert d .zeroSlot).find? i = some a at hit
  by_cases id : i = d
  · subst i
    rw [SortedMap.find?_insert_same] at hit
    exact .inr (Option.some.inj hit.symm)
  rw [SortedMap.find?_insert_ne _ _ id] at hit
  exact words _ _ hit

theorem Aliases.extra {d a} (aliases : Aliases c r) (bd : Bound c x)
    (fresh : x.vs.size ≤ d) (zero : a = .zeroSlot → c.runtime d = false) :
    Aliases c (RawMachine.put r d a) :=
  aliases.install (bd.change rfl (y := frontier d) (by rw [frontier_size]; exact fresh))
    (frontier_size d).symm rfl rfl (fun _ _ => rfl) (.inl (bd.new fresh)) zero

structure Birth (x y : Verify.Ctx) (c : Ctx) (r out : RawState) (len ptr : Nat)
    (n addr : UInt64) : Prop where
  aliases : Aliases c out
  words : ∃ v, WordEnv out v
  bound : Bound c y
  captures : Captures x c r y c out
  before : ∀ v, Scoped out y v → Scoped r x v ∧ v len = n ∧ v ptr = addr

theorem birth (seg : Segment x y [len,ptr,al]) (zero : c.runtime al = false)
    (aliases : Aliases c r) (bd : Bound c x) (words : ∃ v, WordEnv r v)
    (heap : Extends r.heap out.heap) (bits : mssaBits out.heap (.ptr l 0) = some addr)
    (regs : out.regs = (born r len ptr al l n).regs) :
    Birth x y c r out len ptr n addr := by
  have ids := seg.names
  have size := seg.size
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids size
  have held (i) (lt : i < x.vs.size) : out.regs.find? i = r.regs.find? i := by
    simp only [regs,born,RawMachine.put,SortedMap.find?_insert_ne _ _ (show i ≠ al by omega),
      SortedMap.find?_insert_ne _ _ (show i ≠ ptr by omega),
      SortedMap.find?_insert_ne _ _ (show i ≠ len by omega)]
  have ok : Aliases c (born r len ptr al l n) :=
    ((aliases.extra bd (by omega) (by intro h; cases h)).extra bd (by omega)
      (by intro h; cases h)).extra bd (by omega) (fun _ => zero)
  refine ⟨ok.change rfl rfl regs,?_,bd.change rfl seg.grow,
    ⟨rfl,seg.grow,held,heap,fun _ h => h⟩,?_⟩
  · obtain ⟨v,hv⟩ := words
    have old : WordEnv {r with heap := out.heap} v := fun i a h => (hv i a h).imp_left heap.bits
    obtain ⟨_,first⟩ := old.put (val := .word n) (w := n) rfl len
    obtain ⟨w,last⟩ := first.put (val := .ptr l 0) bits ptr
    refine ⟨w,?_⟩
    unfold WordEnv
    rw [regs]
    exact last.zero al
  intro v hv
  refine ⟨hv.prior words heap seg.grow held,hv.read (i := len) (by rw [ids.1,size]; exact Nat.lt_add_of_pos_right (by decide)) ?_,?_⟩
  · simp only [regs,born,RawMachine.put,SortedMap.find?_insert_ne _ _ (show len ≠ al by omega),
      SortedMap.find?_insert_ne _ _ (show len ≠ ptr by omega),SortedMap.find?_insert_same]
  have get : out.regs.find? ptr = some (.ptr l 0) := by
    simp only [regs,born,RawMachine.put,SortedMap.find?_insert_ne _ _ (show ptr ≠ al by omega),
      SortedMap.find?_insert_same]
  rcases hv ptr (by omega) _ get with eq|no
  · exact Option.some.inj (eq.symm.trans bits)
  cases no

end LambekX86Proof.ValMach
