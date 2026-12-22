import LambekX86Proof.ValMachFrame

/-! Value intervals reserved by pack construction. The optional tag
precedes the slots in the verifier and follows them in the raw binding. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {env : Env} {x y : Ctx} {k i pv : Nat} {ps : List PoolRef}
  {w : ExistsWits} {tag tok : Option Nat} {ds xs zs cs : List Nat}

structure Segment (x y : Ctx) (ds : List Nat) : Prop where
  names : ds = List.range' x.vs.size ds.length
  size : y.vs.size = x.vs.size + ds.length
  ctrl : targets y = targets x

theorem Segment.grow (h : Segment x y ds) : x.vs.size ≤ y.vs.size := by
  rw [h.size]
  exact Nat.le_add_right _ _

theorem Segment.before {z} (h : Segment x y ds) (g : Frame z x) : Segment z y ds :=
  ⟨by rw [← g.vs]; exact h.names,by rw [← g.vs]; exact h.size,h.ctrl.trans g.control⟩

theorem Segment.after {z} (h : Segment x y ds) (g : Frame y z) : Segment x z ds :=
  ⟨h.names,by rw [g.vs]; exact h.size,g.control.trans h.ctrl⟩

theorem Segment.fold {α : Type} {xs : List α} {id : α → Nat} {ty : α → V}
    (run : xs.foldlM (fun t a => t.bindV (id a) (ty a)) x = some y) :
    Segment x y (xs.map id) := by
  induction xs generalizing x with
  | nil => cases run; exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,bind,tail⟩ := option_bind_some run
    obtain ⟨fresh,size,_,control⟩ := Defines.bind bind
    obtain ⟨names,last,ctrl⟩ := ih tail
    rw [size,fresh] at names last
    refine ⟨?_,?_,ctrl.trans control⟩
    · rw [List.map_cons,List.length_cons,List.range'_succ,fresh]
      exact congrArg (List.cons _) names
    rw [List.map_cons,List.length_cons,last]
    omega

theorem Segment.bind {ts} (ok : x.bindVs ds ts = some y) : Segment x y ds := by
  obtain ⟨_,check,run⟩ := option_bind_some ok
  have len := Nat.beq_eq.mp (guarded check)
  have cut := Segment.fold (xs := ds.zip ts) (id := Prod.fst) (ty := Prod.snd) run
  rw [List.map_fst_zip (Nat.le_of_eq len)] at cut
  exact cut

theorem firsts {α : Type} (xs : List α) (n : Nat) :
    (xs.zipIdx n).map Prod.fst = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons i xs ih => rw [List.zipIdx_cons,List.map_cons,ih]

theorem packTypes (ok : memory env x (.mkPack k ps i pv w tag ds tok xs zs cs) = some y) :
    ∃ pd arm vals zeros caps z, env.packIndex.get k = some pd ∧ listGet pd.arms i = some arm ∧
      armTypes ps arm w [] = some (vals,zeros,caps) ∧ x.args xs vals = true ∧
      Segment x z tag.toList ∧ Segment z y ds := by
  obtain ⟨pd,get,ok⟩ := option_bind_some ok
  obtain ⟨arm,hit,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨⟨vals,zeros,caps⟩,types,ok⟩ := option_bind_some ok
  obtain ⟨_,inputs,ok⟩ := option_bind_some ok
  obtain ⟨_,consume,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,fresh,ok⟩ := option_bind_some ok
  obtain ⟨z,tagBind,ok⟩ := option_bind_some ok
  obtain ⟨t,slots,token⟩ := option_bind_some ok
  have frame := (Frame.consume consume).trans (Frame.fresh fresh)
  have tags := Segment.fold (xs := tag.toList) (id := id)
    (ty := fun _ => .packTag k ps pv .own) tagBind
  rw [List.map_id_fun] at tags
  have names := Segment.fold (xs := ds.zipIdx) (id := Prod.fst)
    (ty := fun a => .packSlot k ps pv a.2 false .own) slots
  rw [firsts] at names
  have endFrame : Frame t y := by
    cases tok with
    | none => cases token; exact .refl _
    | some =>
      rw [Option.toList_some,List.foldlM_cons] at token
      obtain ⟨_,act,out⟩ := option_bind_some token
      cases out
      exact Frame.bind act
  exact ⟨pd,arm,vals,zeros,caps,z,get,hit,types,(Bool.and_eq_true_iff.mp (guarded inputs)).1,
    tags.before frame,names.after endFrame⟩

end LambekX86Proof.ValMach
