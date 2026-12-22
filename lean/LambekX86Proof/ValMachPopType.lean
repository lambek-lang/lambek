import LambekX86Proof.ValMachFrame

/-! A release consumes capabilities without extending the value context. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekSpec.Verify

theorem popFrame {env : Env} {x y : Ctx} {p i f m j}
    (ok : memory env x (.popStack p i f m j) = some y) : Frame x y := by
  obtain ⟨_,take,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,top,ok⟩ := option_bind_some ok
  obtain ⟨_,mem,ok⟩ := option_bind_some ok
  exact (Frame.take take).trans ((Frame.use top).trans ((Frame.use mem).trans (Frame.bind ok)))

end LambekX86Proof.ValMach
