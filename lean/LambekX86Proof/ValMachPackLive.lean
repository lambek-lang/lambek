import LambekX86Proof.ValMachPayload
import LambekX86Proof.ValMachPackTypes

/-! A validated arm cannot copy an erased witness into a machine
slot. Substitution and dependency annotations preserve slot erasure. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {env : Env} {x : Ctx} {p : Prog} {types : RawProgTypes} {r : RawState}
  {c : LambekBackend.ValMach.Ctx} {f : Func} {e : Expr}
  {xs : List Nat} {vals : List V}

theorem Safe.packs (h : Safe p types r) (idx : index p = some env) :
    packsOK env = true := by
  obtain ⟨_,_,_,_,_,wf⟩ := h
  have ok := wf.verified
  rw [verifyProg,idx] at ok
  dsimp only at ok
  cases sc : schemaOK env <;> rw [sc] at ok
  · cases ok
  cases pk : packsOK env <;> first | rfl | rw [pk] at ok; cases ok

theorem mapMHit {α β : Type} {fn : α → Option β} {as : List α} {bs : List β} {b}
    (run : as.mapM fn = some bs) (mem : b ∈ bs) : ∃ a ∈ as, fn a = some b := by
  induction as generalizing bs with
  | nil => cases run; cases mem
  | cons a as ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,hit,run⟩ := option_bind_some run
    obtain ⟨_,next,ok⟩ := option_bind_some run
    cases ok
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨a,.head _,hit⟩
    obtain ⟨u,mem,eq⟩ := ih next m
    exact ⟨u,.tail _ mem,eq⟩

theorem packArgs {pd arm ps w zeros caps}
    (valid : validArm env pd arm = true)
    (types : armTypes ps arm w [] = some (vals,zeros,caps)) :
    ∀ t ∈ vals, t.isZeroSlot = false := by
  obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨_,g,_⟩ := option_bind_some run
  have check := guarded g
  simp only [Bool.and_eq_true] at check
  obtain ⟨_,map,types⟩ := option_bind_some types
  obtain ⟨_,_,types⟩ := option_bind_some types
  cases types
  intro t mem
  obtain ⟨⟨v,j⟩,inside,put⟩ := mapMHit map mem
  have hit : v ∈ arm.valTypes := by
    rw [← firsts arm.valTypes 0]
    exact List.mem_map.mpr ⟨(v,j),inside,rfl⟩
  have nz := List.any_eq_false.mp (Bool.not_eq_true' _ |>.mp check.1.2) v hit
  have eq : v.isZeroSlot = false := by simpa using nz
  have keep {d v} (h : depVal d v = some t) : t.isZeroSlot = v.isZeroSlot := by
    unfold depVal at h
    split at h <;> (try split at h) <;> cases h <;> rfl
  rw [keep put]
  cases v <;> exact eq

theorem Traced.physicalArgs (trace : Traced env f c x e)
    (args : x.args xs vals = true) (phys : ∀ t ∈ vals, t.isZeroSlot = false) :
    ∀ j ∈ xs, j < x.vs.size ∧ c.runtime j = true := by
  induction xs generalizing vals with
  | nil => intro _ h; cases h
  | cons j xs ih =>
    cases vals with
    | nil => simp [Ctx.args] at args
    | cons t ts =>
      simp only [Ctx.args,List.length_cons,beq_iff_eq,Nat.succ.injEq,
        List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at args
      intro i hit
      rcases List.mem_cons.mp hit with rfl|tail
      · have get := of_decide_eq_true args.2.1
        exact ⟨valBound get,by simp [LambekBackend.ValMach.Ctx.runtime,trace.values get,phys t (.head _)]⟩
      exact ih (vals := ts) (by simp only [Ctx.args,Bool.and_eq_true,beq_iff_eq,args.1,args.2.2,
        and_self]) (fun u m => phys u (.tail _ m)) i tail

end LambekX86Proof.ValMach
