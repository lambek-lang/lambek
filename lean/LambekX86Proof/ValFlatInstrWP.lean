import LambekX86Proof.MemControlWP

namespace X86.User.WpEnv
open Insn

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {g src : Gpr} {factor : U64}

/-- Three-operand IMUL reads its source before writing its destination.
The low product is independent of signedness and the old destination. -/
theorem Computes.imulImm
    (k : ∀ f, Q { a.set g (a.gpr.get src * factor) with flags := f } x.mem) :
    s.Computes (.arithmetic (.imulImm .b64 g (.reg (.low src)) factor .set)) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (.undefine fun _ => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.imulImm : Sets (.arithmetic (.imulImm .b64 g (.reg (.low src)) factor .set)) g
    fun t => t.get src * factor :=
  fun _ _ _ _ k => .imulImm k

end X86.User.WpEnv
