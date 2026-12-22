import LambekX86Proof.ValFlatAnchoredBack

/-! No live-in list can contain a future loop key. In particular removing
one copy of the current key at a loop binder removes every occurrence. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

structure Names (key : Nat) (xs : List Nat) : Prop where
  range : Ranged key xs
  unique : xs.Nodup

structure Targets (env : RegAlloc.Env) : Prop where
  joins : ∀ j dst, env.joins.get j = some dst → Names env.key dst.captures
  loop : ∀ dst, env.back = some dst → Names env.key dst.captures

variable {key : Nat} {xs ys : List Nat} {ps : MPorts} {env : RegAlloc.Env} {j : Nat}

theorem Names.nil : Names key [] := ⟨(fun _ h => nomatch h),List.nodup_nil⟩

theorem Names.weaken (h : Names key xs) : Names (key+1) xs :=
  ⟨fun _ mem => Nat.lt_succ_of_lt (h.range _ mem),h.unique⟩

theorem Names.filter (h : Names key xs) (p : Nat → Bool) : Names key (xs.filter p) :=
  ⟨fun _ mem => h.range _ (List.mem_filter.mp mem).1,h.unique.filter _⟩

theorem Names.merge (l : Names key xs) (r : Names key ys) : Names key (unionLive xs ys) := by
  constructor
  · intro i mem
    exact (union .. |>.mp mem).elim (l.range i) (r.range i)
  apply List.nodup_append.mpr
  refine ⟨l.unique,r.unique.filter _,?_⟩
  rintro i hit u mem rfl
  have bad := (List.mem_filter.mp mem).2
  simp [hit] at bad

theorem Names.erase (h : Names (key+1) xs) : Names key (xs.erase key) := by
  refine ⟨?_,h.unique.erase _⟩
  intro i mem
  have := h.range _ (List.mem_of_mem_erase mem)
  have ne : i ≠ key := fun eq => (List.Nodup.not_mem_erase h.unique) (eq ▸ mem)
  omega

theorem Names.input {p : Point} (xs : Ranged key p.uses)
    (ys : Names key p.liveOut) : Names key p.liveIn := by
  refine Names.merge ⟨?_,Shrink.unique _⟩ (ys.filter _)
  exact fun _ hit => xs _ (List.mem_eraseDups.mp hit)

theorem Targets.initial (arch : ArchId) (f : MSSAFunc) : Targets (envFor arch f) := by
  refine ⟨?_,fun _ h => nomatch h⟩
  intro j dst hit
  simp [envFor,nilGet] at hit

theorem Targets.more (h : Targets env) (ps : MPorts) : Targets (back env ps) := by
  refine ⟨fun j t get => (h.joins j t get).weaken,?_⟩
  intro t get
  cases Option.some.inj get
  exact ⟨fun i hit => by cases List.mem_singleton.mp hit; exact Nat.lt_succ_self _,
    by simp⟩

theorem Targets.join (h : Targets env) (cap : Names env.key xs) (j : Nat) (ps : MPorts) :
    Targets {env with joins := env.joins.put j ⟨ps,xs⟩} := by
  refine ⟨?_,h.loop⟩
  intro i dst get
  change (env.joins.put j ⟨ps,xs⟩).get i = _ at get
  by_cases eq : i = j
  · subst i
    rw [Verify.Table.get_put_same] at get
    cases get
    exact cap
  rw [Verify.Table.get_put_ne _ _ eq] at get
  exact h.joins _ _ get

end LambekX86Proof.Flat.Stitch.Live
