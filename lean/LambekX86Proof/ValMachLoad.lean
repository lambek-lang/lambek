import LambekX86Proof.ValMachRead
import LambekX86Proof.ValMachSlotList

/-! Load replay at a fixed register frontier. Each component load
records a required read in the current scheduling block. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c : Ctx} {x y : Verify.Ctx} {p k l o i d : Nat}
  {v : Values} {h : RawHeap} {a : RawVal}

structure Base (r : RawState) (x : Verify.Ctx) (c : Ctx) (p l o : Nat) : Prop where
  live : p < x.vs.size
  ptr : r.regs.find? p = some (.ptr l o)
  geometry : r.heap.wellFormed .w64 = true

theorem Base.bits (b : Base r x c p l o) (sc : Scoped r x v) (al : Aliases c r)
    (bound : Bound c x) : mssaBits r.heap (.ptr l o) = some (v (c.reg p)) := by
  have bit := (sc p b.live _ b.ptr).resolve_right (by intro err; cases err)
  rw [sc.bits al bound b.ptr bit b.live]
  exact bit

theorem offsetBits {w n bs j} (bits : mssaBits h (.ptr l o) = some w)
    (read : h.readBytes l (o+j) n = some bs) :
    mssaBits h (.ptr l (o+j)) = some (w + UInt64.ofNat j) := by
  unfold RawHeap.readBytes at read
  split at read <;> try contradiction
  rename_i b get
  split at read <;> try contradiction
  rename_i ok
  rw [mssaBits,get] at bits ⊢
  obtain ⟨_,hit,bits⟩ := option_bind_some bits
  cases hit
  obtain ⟨_,_,eq⟩ := option_bind_some bits
  cases eq
  simp only [Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (show o+j ≤ b.size by omega),
    ← Nat.add_assoc,UInt64.ofNat_add]
  rfl

theorem Base.next {off w} (b : Base r x c p l o) (fresh : d = x.vs.size)
    (le : d < y.vs.size) : Base (RawMachine.put r d a) y (c.load p k off d w) p l o := by
  have lt : p < d := fresh.symm ▸ b.live
  refine ⟨Nat.lt_trans lt le,?_,b.geometry⟩
  · rw [RawMachine.put,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt lt),b.ptr]

theorem Base.load {width : IntWidth} {bs w} (b : Base r x c p l o) (fresh : d = x.vs.size)
    (le : d < y.vs.size) (get : r.heap.readBytes l (o+i) width.byteWidth = some bs)
    (decode : decodeWidth width bs = some w) (bits : mssaBits r.heap a = some w) :
    Batch x c r y (c.load p k i d width) (RawMachine.put r d a) := by
  apply Batch.localOp (Nat.le_of_eq fresh.symm) le bits (.no (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))
  intro v hv al bd eq tr facts machine s
  refine ⟨(fun tr facts => tr.regular facts trivial (by intro _ _ he; cases he) (by intro _ _ _ _ he; cases he)),?_⟩
  intro num
  rw [← eq] at decode
  have addr : Addresses c v (shadow s r num).toMSSACore :=
    ⟨(tr.addr facts).stack,(tr.addr facts).base,(tr.addr facts).sib,(tr.addr facts).rip⟩
  exact addr.read b.geometry get (offsetBits (b.bits hv al bd) get) decode k

end LambekX86Proof.ValMach
