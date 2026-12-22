import LambekX86Proof.ValMachAccessType

/-! Writing a tag changes a capability and preserves value scope. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c : Ctx} {x y : Verify.Ctx} {env : Verify.Env}
  {ptr l o d tag tid one cap dst high : Nat} {w : IntWidth} {g : RawHeap}

theorem tagType (ok : Verify.memory env x (.putTag tid tag ptr one cap dst) = some y) :
    Frame x y ∧ ptr < x.vs.size := by
  rw [Verify.memory] at ok
  obtain ⟨_,addr,ok⟩ := option_bind_some ok
  obtain ⟨_,get,addr⟩ := option_bind_some addr
  split at addr <;> try contradiction
  split at ok <;> try contradiction
  iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,use,bind⟩ := option_bind_some ok
  exact ⟨(Frame.use use).trans (.bind bind),valBound get⟩

end LambekX86Proof.ValMach
