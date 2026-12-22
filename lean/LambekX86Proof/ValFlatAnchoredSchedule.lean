import LambekX86Proof.ValFlatAnchoredRename

/-! Resolve the logical cycle temporary as a register or a stack cell.
The search for a source width always gives a scalar on this fragment. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower

def Scalar (ms : List HomeMove) := ∀ m ∈ ms, m.2.2 = VClass.gpr

def temp : HomeSlot → HomeSlot
  | .reg r => if r.bank == .gpr then .reg (scratch r.arch) else .temp
  | _ => .temp

def expand : HomeSlot → List Pair → List HomeMove
  | _, [] => []
  | t, (s,d)::ms =>
    let u := if d = .temp then temp s else t
    (if s = .temp then u else s, if d = .temp then u else d,.gpr) :: expand u ms

abbrev State := HomeSlot × Array HomeMove

private def scan (edges : List HomeMove) (p : Pair) (st : State) : Id (ForInStep State) := do
  let (s,d) := p
  let save := d == .temp
  let edge := edges.find? fun (x,y,_) => if save then x == s else y == d
  let cl := (edge.map (·.2.2)).getD .gpr
  let mut tmp := st.1
  if save then tmp := temp s
  return .yield (tmp,st.2.push (if s == .temp then tmp else s, if save then tmp else d, cl))

private theorem run {edges : List HomeMove} (scalar : Scalar edges)
    (ps : List Pair) (t : HomeSlot) (out : Array HomeMove) :
    (forIn ps (t,out) (scan edges) : Id State).run.2.toList =
      out.toList ++ expand t ps := by
  induction ps generalizing t out with
  | nil => simp [expand]
  | cons p ps ih =>
    obtain ⟨s,d⟩ := p
    have cl : ∀ q : HomeMove → Bool, ((edges.find? q).map (·.2.2)).getD .gpr = VClass.gpr := by
      intro q
      cases h : edges.find? q with
      | none => rfl
      | some x => exact scalar x (List.mem_of_find?_eq_some h)
    rw [List.forIn_cons]
    conv => lhs; arg 1; arg 1; arg 1; arg 1; simp only [scan,cl,beq_iff_eq]
    by_cases h : d = .temp
    · subst d
      simp only [expand,↓reduceIte,pure_bind]
      rw [ih]
      simp
    · simp only [expand,h,↓reduceIte,pure_bind]
      rw [ih]
      simp

theorem scalarSchedule {ms : List HomeMove} (scalar : Scalar ms) :
    scheduleHomes ms = expand .temp
      (Copies.schedule .temp (Mem.homePairs ms).length (Mem.homePairs ms)) := by
  let edges := ms.filter fun m => m.1 != m.2.1
  have narrow : Scalar edges := fun m h => scalar m (List.mem_filter.mp h).1
  exact run narrow _ .temp #[]

namespace Emb
variable (e : Emb)

private theorem pairs (ms : List HomeMove) :
    Mem.homePairs (ms.map e.move) = (Mem.homePairs ms).map e.pair := by
  let edges := ms.filter fun m => m.1 != m.2.1
  have filter : (ms.map e.move).filter (fun m => m.1 != m.2.1) = edges.map e.move := by
    rw [List.filter_map]
    apply congrArg (List.map e.move)
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr; simp only [Function.comp_apply,move,bne_iff_ne,Ne,eq]
  let isMem := fun m : HomeMove => match m.2.1 with | .mem _ => true | _ => false
  have test : ∀ a, isMem (e.move a) = isMem a := by
    rintro ⟨s,d,c⟩; cases d <;> rfl
  have classify : ∀ (ps : List HomeMove) (p : HomeMove → Bool),
      (∀ a, p (e.move a) = p a) → (ps.map e.move).filter p = (ps.filter p).map e.move := by
    intro ps p stable
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => stable x)
  let project := fun a : HomeMove => (a.1,a.2.1)
  have projectEq : ∀ ps : List HomeMove, (ps.map e.move).map project =
      (ps.map project).map e.pair := by
    intro ps; rw [List.map_map,List.map_map]; rfl
  let cut := (ms.map e.move).filter (fun m => m.1 != m.2.1)
  change ((cut.partition isMem).1 ++ (cut.partition isMem).2).map project =
      (((edges.partition isMem).1 ++ (edges.partition isMem).2).map project).map e.pair
  unfold cut
  rw [filter,List.partition_eq_filter_filter,List.partition_eq_filter_filter,
    classify _ isMem test,classify _ (Bool.not ∘ isMem) (by intro x; simp only [Function.comp_apply,test])]
  dsimp only
  rw [
    ← List.map_append,projectEq]

theorem expanded (ps : List Pair) (t : HomeSlot) :
    expand (e.slot t) (ps.map e.pair) = (expand t ps).map e.move := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s,d⟩ := p
    have tmp : temp (e.slot s) = e.slot (temp s) := by
      cases s <;> simp only [temp,slot]
      split <;> rfl
    simp only [List.map_cons,pair,expand,same,tmp,move]
    split <;> split <;> rw [ih]

theorem cycles {ms : List HomeMove} (scalar : Scalar ms) :
    cycleBytes .w64 (scheduleHomes (ms.map e.move)) =
      cycleBytes .w64 (scheduleHomes ms) := by
  have wide : Scalar (ms.map e.move) := by
    intro a h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact scalar x hx
  rw [scalarSchedule scalar,scalarSchedule wide,e.pairs,List.length_map,e.schedule,
    show expand .temp _ = _ from e.expanded _ .temp]
  suffices ∀ (xs : List HomeMove) (n : Nat), (xs.map e.move).foldl (fun n m =>
      if m.2.1 == .temp then max n (m.2.2.abiBytes .w64) else n) n =
      xs.foldl (fun n m => if m.2.1 == .temp then max n (m.2.2.abiBytes .w64) else n) n from this _ _
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons a xs ih => intro n; rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]; simp only [move,beq_iff_eq,same]

end Emb
end LambekX86Proof.Flat.Stitch.Copy
