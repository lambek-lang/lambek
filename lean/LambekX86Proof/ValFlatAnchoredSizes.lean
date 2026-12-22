import LambekX86Proof.ValFlatAnchoredScript

/-! Recover the byte width of every physical spill, including when
several disjoint lifetimes use the same spill number. -/
namespace LambekX86Proof.Flat.Stitch.Spill
open LambekBackend RegAlloc

abbrev Entries := List (Nat × AllocLoc)

def count (xs : Entries) :=
  xs.foldl (fun m (_,l) => match l with | .spill k .. => max m (k+1) | _ => m) 0

def scan (cs : Classes) (xs : Entries) (a : Array Nat) : Array Nat := Id.run do
  let mut sizes := a
  for (x,l) in xs do
    if let .spill k .. := l then
      let n := (cls cs x).bytes .w64
      sizes := sizes.modify k (max · n)
  return sizes

def emit (a : Array Nat) (is : List Nat) (start : Nat) (acc : Layout) : Layout := Id.run do
  let mut off := start
  let mut rev := acc
  for i in is do
    let n := a[i]?.getD 0
    if n > 0 then
      let pos := off + (n - off % n) % n
      off := pos + n
      rev := (i,pos,n)::rev
  return rev.reverse

theorem decompose (cs : Classes) (xs : Entries) :
    layout .w64 cs xs = emit (scan cs xs (Array.replicate (count xs) 0))
      (List.range (count xs)) 0 [] := by rfl

def Sized (a : Array Nat) := ∀ j : Nat, a[j]?.getD 0 = 0 ∨ a[j]?.getD 0 = 8

variable {cs : Classes} {xs : Entries} {a : Array Nat} {m : MSSAProg} {view : ElfView}
  {fn : MSSAFunc}

theorem Sized.modify (old : Sized a) (k : Nat) : Sized (a.modify k (max · 8)) := by
  intro j
  rw [Array.getElem?_modify]
  split
  · have h := old j
    cases get : a[j]? with
    | none => exact .inl rfl
    | some n =>
      rw [get] at h
      change n = 0 ∨ n = 8 at h
      rcases h with rfl|rfl <;> exact .inr rfl
  exact old j

theorem Sized.scan (old : Sized a) (cl : ∀ x, cls cs x = .gpr) :
    Sized (Spill.scan cs xs a) := by
  induction xs generalizing a with
  | nil => exact old
  | cons p xs ih =>
    obtain ⟨x,l⟩ := p
    simp only [Spill.scan,List.forIn_cons]
    cases l with
    | spill k b w =>
      rw [cl]
      exact ih (old.modify k)
    | _ => exact ih old

def Words (slots : Layout) := ∀ x ∈ slots, x.2.2 = 8

theorem Sized.words (sz : Sized a) (is : List Nat) (start : Nat) (acc : Layout)
    (old : Words acc) : Words (emit a is start acc) := by
  induction is generalizing start acc with
  | nil =>
    change Words acc.reverse
    exact fun x h => old _ (List.mem_reverse.mp h)
  | cons i is ih =>
    simp only [emit,List.forIn_cons]
    split
    · rename_i pos
      have eq := (sz i).resolve_left (Nat.ne_of_gt pos)
      apply ih
      intro x h
      rcases List.mem_cons.mp h with rfl|hit
      · exact eq
      exact old _ hit
    exact ih _ _ old

theorem size (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs) :
    Words fn.spillLayout := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checkFlatX86_alloc ok)).2 fn member
  have v3 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [V3.valid,Bool.and_eq_true] at v3
  have slots := v3.1.1.1.1.2
  rw [(checkFlatX86_iff.mp ok).1] at slots
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp slots).1).2
  change fn.spillLayout = layout .w64 fn.classes fn.alloc at eq
  rw [eq,decompose]
  have init : Sized (Array.replicate (count fn.alloc) 0) := by
    intro j
    simp [Array.getElem?_replicate]
    split <;> simp
  exact (init.scan (scalarClass ok member)).words _ _ _ (by simp [Words])

end LambekX86Proof.Flat.Stitch.Spill
