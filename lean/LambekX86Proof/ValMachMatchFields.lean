import LambekX86Proof.ValMachMatchAddr
import LambekX86Proof.ValMachMatchType

/-! Each projected pool field produces an address and an erased
singleton witness. A whole arm is a sequence of these pairs. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)
open LambekSpec.SoundnessBranch.Match (ports Dest)

def projectFields (c : Ctx) (ptr : Nat) (xs : List Dest) :=
  xs.foldl (fun t ((d,_),f) => t.add (.leaAddr (c.addr ptr f.off) d)) c

def rawFields (r : RawState) (l o : Nat) (xs : List Dest) :=
  xs.foldl (fun y ((d,one),f) => RawMachine.field y l o f d one) r

variable {x y : Verify.Ctx} {c : Ctx} {r : RawState} {l o ptr : Nat} {xs : List Dest}

theorem rawFields_change :
    {rawFields r l o xs with regs := r.regs} = r := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (r := RawMachine.field r l o x.2 x.1.1 x.1.2)
    exact congrArg (fun s : RawState => {s with regs := r.regs}) h

theorem Batch.fields {env ps owner lo rows} {b : AllocBlock}
    (base : ArmBase x y c) (live : ptr < x.vs.size)
    (raw : r.regs.find? ptr = some (.ptr l o)) (read : r.heap.getBlock l = some b)
    (le : ∀ kv ∈ xs, o+kv.2.off ≤ b.size)
    (run : xs.mapM (ports env ps owner lo) = some rows)
    (ids : rows.flatten.map Prod.fst = List.range' x.vs.size rows.flatten.length)
    (room : x.vs.size + rows.flatten.length ≤ y.vs.size)
    (zero : ∀ kv ∈ rows.flatten, kv.2.isZeroSlot = true → c.runtime kv.1 = false) :
    Batch x c r y (projectFields c ptr xs) (rawFields r l o xs) := by
  induction xs generalizing c r x rows with
  | nil =>
    cases run
    exact Batch.grow _ _ room
  | cons pair xs ih =>
    obtain ⟨⟨d,w⟩,f⟩ := pair
    rw [Verify.mapM_cons] at run
    obtain ⟨_,head,run⟩ := option_bind_some run
    obtain ⟨ws,tail,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨⟨_,_⟩,vals,head⟩ := option_bind_some head
    cases head
    obtain ⟨_,_,vals⟩ := option_bind_some vals
    cases vals
    simp only [List.flatten_cons,List.cons_append,List.nil_append,List.length_cons,List.map_cons,
      List.range'_succ,List.cons.injEq] at ids room zero
    let m := frontier (x.vs.size+2)
    let op := MSSAInstr.leaAddr (c.addr ptr f.off) d
    have grow : x.vs.size ≤ m.vs.size := by simp [m,frontier_size]
    have fresh : x.vs.size ≤ d := by omega
    have bound : d < y.vs.size := by omega
    have seg : Segment (frontier x.vs.size) m [d,w] := by
      exact ⟨by simp [frontier_size,List.range'_succ,ids.1,ids.2.1],by simp [m,frontier_size],rfl⟩
    have first : Batch x c r m (c.add op) (RawMachine.field r l o f d w) := by
      apply (Batch.grow r c (y := frontier x.vs.size) (by rw [frontier_size]; exact Nat.le_refl _)).trans
      exact Batch.field seg (zero _ (.tail _ (.head _)) rfl) (by rw [frontier_size]; exact live)
        raw read (le _ (.head _))
    have same : ∀ off, (c.add op).addr ptr off = c.addr ptr off := base.address fresh bound live
    have next : Batch m (c.add op) (RawMachine.field r l o f d w) y
        (projectFields (c.add op) ptr xs) (rawFields (RawMachine.field r l o f d w) l o xs) := by
      refine ih (c := c.add op) (r := RawMachine.field r l o f d w) (base.leaNext fresh bound grow) (Nat.lt_of_lt_of_le live grow) ?_ read
        (fun kv h => le kv (.tail _ h)) tail ?_ ?_ ?_
      · rw [RawMachine.field,RawMachine.put,RawMachine.put,
          SortedMap.find?_insert_ne _ _ (by omega : ptr ≠ w),SortedMap.find?_insert_ne _ _ (by omega : ptr ≠ d)]
        exact raw
      · rw [show m.vs.size = x.vs.size + 2 from frontier_size _]; exact ids.2.2
      · rw [show m.vs.size = x.vs.size + 2 from frontier_size _]; omega
      · intro kv mem z
        rw [Ctx.runtime,first.same.ft]
        exact zero _ (.tail _ (.tail _ mem)) z
    unfold projectFields at next
    simp only [same] at next
    exact first.trans next

end LambekX86Proof.ValMach
