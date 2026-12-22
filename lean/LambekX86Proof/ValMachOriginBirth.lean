import LambekX86Proof.ValMachBirth
import LambekX86Proof.ValMachOriginPort

/-! Initial provenance of a newly allocated root. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {s t : MSSACore} {c : Ctx} {x y z : Verify.Ctx}
  {len ptr al l : Nat} {n : UInt64}

theorem Known.born (h : Known x c r s)
    (seg : Segment x z [len,ptr,al]) (le : z.vs.size ≤ y.vs.size)
    (regs : out.regs = (ValMach.born r len ptr al l n).regs)
    (hit : t.regs.find? ptr = some (.ptr l 0))
    (other : ∀ i, i ≠ ptr → t.regs.find? i = s.regs.find? i) :
    Known y (c.bind [ptr]) out t := by
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  intro i ready b get
  change (c.ready.put ptr ()).get i = _ at ready
  by_cases eq : i = ptr
  · subst i
    rw [hit] at get
    cases get
    intro j k _
    refine ⟨by omega,?_⟩
    intro a read
    simp only [regs,ValMach.born,RawMachine.put,
      SortedMap.find?_insert_ne _ _ (by omega : ptr ≠ al),SortedMap.find?_insert_same] at read
    cases read
    exact .refl _
  rw [other i eq] at get
  rw [Verify.Table.get_put_ne _ _ eq] at ready
  apply (h _ ready _ get).transport (Nat.le_trans seg.grow le)
  intro j lt
  simp only [regs,ValMach.born,RawMachine.put,
    SortedMap.find?_insert_ne _ _ (by omega : j ≠ al),
    SortedMap.find?_insert_ne _ _ (by omega : j ≠ ptr),
    SortedMap.find?_insert_ne _ _ (by omega : j ≠ len)]

theorem allocatedLength {i} (seg : Segment x z [len,ptr,al]) (le : z.vs.size ≤ y.vs.size)
    (regs : out.regs = (born r len ptr al l n).regs) :
    CopyRule y out (.movReg i len) := by
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  rintro j d (eq|eq|⟨_,eq⟩) <;> cases eq
  refine ⟨by omega,?_⟩
  intro a b read
  simp only [regs,born,RawMachine.put,
    SortedMap.find?_insert_ne _ _ (by omega : len ≠ al),
    SortedMap.find?_insert_ne _ _ (by omega : len ≠ ptr),
    SortedMap.find?_insert_same] at read
  cases read

end LambekX86Proof.ValMach
