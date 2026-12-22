import LambekX86Proof.ValMachTransfer

/-! Slot erasure at function boundaries. A package can contain earlier
packages. The chronological log makes physicality inductive, including
the padding introduced by a short arm. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {p : Prog} {pools : PoolTable} {log : PackLog} {env : Verify.Env}
  {h : RawHeap} {i : Inst} {ty : Verify.V}

theorem memOfGet {α : Type} {xs : List α} {k a} (hit : listGet xs k = some a) : a ∈ xs := by
  induction xs generalizing k with
  | nil => cases k <;> cases hit
  | cons _ xs ih =>
    cases k with
    | zero => cases hit; exact .head _
    | succ k => exact .tail _ (ih hit)

def Physical (log : PackLog) : Prop := ∀ e ∈ log, RawVal.zeroSlot ∉ e.slotVals

theorem zeroSat (ok : Physical log) (sat : ConcValSat p h pools log i ty .zeroSlot) :
    ty.isZeroSlot = true := by
  cases ty with
  | bits b => cases b <;> cases sat
  | packSlot =>
    obtain ⟨e,⟨_,_,_,get,_⟩,slot⟩ := sat
    exact False.elim (ok e (memOfGet get) (memOfGet slot))
  | _ => first | rfl | cases sat

theorem physicalPayload {ts xs} (ok : Physical log)
    (sat : ConcPayloadSat p h pools log i ts xs)
    (live : ∀ t ∈ ts, t.isZeroSlot = false) : RawVal.zeroSlot ∉ xs := by
  induction sat with
  | nil => simp
  | pad _ ih => simp [ih live]
  | cons head _ ih =>
    intro mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      exact Bool.false_ne_true ((live _ (.head _)).symm.trans (zeroSat ok head))
    exact ih (fun t m => live t (.tail _ m)) tail

theorem physicalLog (idx : Verify.index p = some env) (verified : verifyProg p = .ok ())
    (wf : ConcPackLogWf p pools log) : Physical log := by
  have packs : Verify.packsOK env = true := by
    rw [verifyProg,idx] at verified
    dsimp only at verified
    cases sc : Verify.schemaOK env <;> rw [sc] at verified
    · cases verified
    cases pk : Verify.packsOK env <;> first | rfl | rw [pk] at verified; cases verified
  induction wf with
  | nil => intro e m; cases m
  | @append l e pd a h _ sat ih =>
    intro z mem
    rcases List.mem_append.mp mem with prev|last
    · exact ih z prev
    cases List.mem_singleton.mp last
    obtain ⟨past,ext,pl,_⟩ := sat.payload
    have old : Physical past := by
      intro entry m
      obtain ⟨tail,rfl⟩ := ext
      exact ih entry (List.mem_append_left tail m)
    apply physicalPayload old pl
    have valid := (Verify.Static.pack_valid idx packs
      ((Verify.index_packs idx _).trans sat.decl)).2 a (memOfGet sat.arm)
    unfold Verify.validArm at valid
    obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp valid
    obtain ⟨_,g,_⟩ := option_bind_some run
    have check := guarded g
    simp only [Bool.and_eq_true] at check
    intro t mem
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
    have nz := List.any_eq_false.mp (Bool.not_eq_true' _ |>.mp check.1.2) v m
    have eq : v.isZeroSlot = false := by simpa using nz
    cases v <;> exact eq

theorem fitSat {a} (ok : Physical log) (sat : ConcValSat p h pools log i ty a) :
    if ty.isZeroSlot then a = .zeroSlot else a ≠ .zeroSlot := by
  by_cases eq : a = .zeroSlot
  · subst a
    simp only [zeroSat ok sat,↓reduceIte]
  simp [runtimeSat sat eq,eq]

end LambekX86Proof.ValMach
