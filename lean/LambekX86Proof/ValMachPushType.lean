import LambekX86Proof.ValMachPackTypes

/-! The three fresh names at a successful allocation consist of the
byte count, root pointer and an erased alignment witness. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekBackend.ValMach (checkExpr)

variable {env : Env} {x y : Ctx} {n a cell lo hi brand len ptr al i j frame mem : Nat}

theorem pushTypes
    (ok : memory env x (.pushStack n a cell lo hi brand len ptr al i j frame mem) = some y) :
    Segment x y [len,ptr,al] ∧ y.val al = some (.align cell (.var lo) a) := by
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,take,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,alloc,bind⟩ := option_bind_some ok
  obtain ⟨_,_,alloc⟩ := option_bind_some alloc
  obtain ⟨_,fresh,alloc⟩ := option_bind_some alloc
  have seg := (Segment.bind alloc).before ((Frame.take take).trans (Frame.fresh fresh))
  have finish := Frame.binds bind
  refine ⟨⟨seg.names,by rw [finish.vs]; exact seg.size,finish.control.trans seg.ctrl⟩,?_⟩
  have ids := seg.names
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids
  have h₁ : al ≠ len := by omega
  have h₂ : al ≠ ptr := by omega
  rw [Ctx.val,finish.vs]
  have get := (Ctx.bindVs_inv alloc).2.2.2.2 al
  simp [List.lookup_cons,show (al == len) = false by simp [h₁],
    show (al == ptr) = false by simp [h₂]] at get
  exact get

theorem pushChecked {c : LambekBackend.ValMach.Ctx} {u z e m}
    (chk : checkExpr c u (.step (.mem (.pushStack n a cell lo hi brand len ptr al i j frame mem)) e)
      m = some z) :
    ∃ t rest, c.flush m = some (t,.step (.stackAlloc t.frames.size n a ptr) rest) ∧
      t.ready.get ptr = none ∧ checkExpr (t.pushed n a len ptr).child u e rest = some z := by
  rw [checkExpr] at chk
  obtain ⟨⟨t,b⟩,scan,chk⟩ := option_bind_some chk
  cases b <;> try contradiction
  obtain ⟨_,test,next⟩ := option_bind_some chk
  have ok := guarded test
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  rw [ok.1.1] at scan
  exact ⟨_,_,scan,ok.1.2,next⟩

end LambekX86Proof.ValMach
