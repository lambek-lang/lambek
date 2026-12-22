import LambekX86Proof.ValMachBatch

/-! The length tests introduce at most one runtime register. The witness
before it is an erased value, and different arms reserve disjoint names. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

inductive Measure : NarrowCond → VReg → Prop where
  | uncons {n m eq one tail} : Measure (.brUnconsLen n m eq one tail) n
  | take {n k m one tail} : Measure (.brTakeBytes n k m one tail) n
  | divide {n k d} : Measure (.brDivLen n k d) n

def names : NarrowCond → List VReg
  | .brUnconsLen _ _ eq one tail => [eq,one,tail]
  | .brTakeBytes _ _ _ one tail => [one,tail]
  | .brDivLen _ _ d => [d]
  | _ => []

open LambekSpec.Verify
variable {env : Env} {x y : Ctx} {j n k : Nat} {q : NarrowCond} {arms : List Arm}

def erasedName : NarrowCond → Nat → Option VReg
  | .brUnconsLen _ _ eq _ _, 0 => some eq
  | .brUnconsLen _ _ _ one _, 1 | .brTakeBytes _ _ _ one _, 0 => some one
  | _,_ => none

theorem Measure.types (sh : Measure q j) (ok : narrow env x n q = some (y,arms)) :
    x = y ∧ j < x.vs.size ∧ (∀ s d, q = .brDivLen j s d → 0 < s) ∧
    (∀ a ∈ arms, a.shared = false) ∧ arms.flatMap (fun a => a.vs.map Prod.fst) = names q ∧
    ∀ k a i, listGet arms k = some a → erasedName q k = some i →
      ∃ t ps, a.vs = (i,t)::ps ∧ t.isZeroSlot = true := by
  cases sh with
  | uncons =>
    rw [narrow] at ok
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨rfl,valBound get,(by intros; contradiction),?_,rfl,?_⟩
    · simp
    intro k a i hit eq
    match k with
    | 0 | 1 =>
      cases hit
      cases eq
      exact ⟨_,_,rfl,rfl⟩
    | _+2 => cases hit
  | take =>
    rw [narrow] at ok
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    refine ⟨rfl,valBound get,(by intros; contradiction),?_,rfl,?_⟩
    · simp
    intro k a i hit eq
    cases k with
    | zero => cases hit; cases eq; exact ⟨_,_,rfl,rfl⟩
    | succ => cases eq
  | divide =>
    rw [narrow] at ok
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨_,g,ok⟩ := option_bind_some ok
    cases ok
    refine ⟨rfl,valBound get,?_,?_,rfl,?_⟩
    · intro s d eq; cases eq; exact guarded g
    · simp
    intro k a i hit eq
    cases eq

theorem reserveNames {a : Arm} (ok : reserve x a = some y) (full : a.shared = false) :
    a.vs.map Prod.fst = List.range' x.vs.size a.vs.length ∧ y.vs.size = x.vs.size + a.vs.length := by
  rw [reserve,full] at ok
  simp only [Bool.false_eq_true,↓reduceIte] at ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,vs,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  generalize a.vs = ps at vs ⊢
  generalize x.vs = ar at vs ⊢
  dsimp only
  induction ps generalizing ar with
  | nil => cases vs; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at vs
    obtain ⟨_,act,tail⟩ := option_bind_some vs
    obtain ⟨_,g,act⟩ := option_bind_some act
    cases act
    obtain ⟨eq,sz⟩ := ih _ tail
    simp only [Array.size_push] at eq sz
    simp only [List.map_cons,List.length_cons,List.range'_succ,eq,Nat.beq_eq.mp (guarded g)]
    have hit := Nat.beq_eq.mp (guarded g)
    exact ⟨trivial,by omega⟩

theorem reserved (ok : arms.foldlM reserve x = some y) (full : ∀ a ∈ arms, a.shared = false) :
    let ds := arms.flatMap (fun a => a.vs.map Prod.fst)
    ds = List.range' x.vs.size ds.length ∧ y.vs.size = x.vs.size + ds.length := by
  induction arms generalizing x with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons a arms ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨t,one,rest⟩ := option_bind_some ok
    obtain ⟨eq,size⟩ := reserveNames one (full a (.head _))
    obtain ⟨more,last⟩ := ih rest (fun b m => full b (.tail _ m))
    dsimp only
    rw [List.flatMap_cons,List.length_append,List.length_map,← List.range'_append,Nat.one_mul,eq,← size,← more,last,← Nat.add_assoc,← size]
    exact ⟨rfl,rfl⟩

theorem activateMember {a : Arm} {i : Nat} {t : V} (act : activate x a = some y)
    (mem : (i,t) ∈ a.vs) (lt : i < y.vs.size)
    (unique : (a.vs.map Prod.fst).Nodup) : y.val i = some t := by
  obtain ⟨b,_,_,get,_⟩ := activate_inv act
  obtain ⟨before,after,vs⟩ := List.append_of_mem mem
  rw [get,vs,List.foldl_append] at lt
  rw [Ctx.val,get,vs,List.foldl_append]
  rw [vs,List.map_append] at unique
  have nd := (List.nodup_append.mp unique).2.1
  rw [List.map_cons,List.nodup_cons] at nd
  generalize before.foldl installPort b.vs = ar at *
  rw [List.foldl_cons,installPort] at lt ⊢
  have keep (xs : ValPorts) (us : Array (Option V)) (ne : i ∉ xs.map Prod.fst) :
      (xs.foldl installPort us).size = us.size ∧
      (xs.foldl installPort us).getD i none = us.getD i none := by
    induction xs generalizing us with
    | nil => exact ⟨rfl,rfl⟩
    | cons p xs ih =>
      rw [List.foldl_cons]
      obtain ⟨size,eq⟩ := ih _ (fun m => ne (.tail _ m))
      rw [size,eq,installPort,Array.size_setIfInBounds]
      have diff : i ≠ p.1 := fun e => ne (e.symm ▸ List.Mem.head _)
      rw [Array.setIfInBounds]
      split
      · simp [Array.getD]
        split
        · apply Array.getElem_set_ne <;> first | assumption | exact diff.symm | exact diff
        rfl
      exact ⟨rfl,rfl⟩
  obtain ⟨size,eq⟩ := keep after (ar.setIfInBounds i (some t)) nd.1
  rw [size,Array.size_setIfInBounds] at lt
  rw [eq]
  simp [Array.getD,lt]

end LambekX86Proof.ValMach
