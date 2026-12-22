import LambekX86Proof.ValMachPushState
import LambekX86Proof.ValMachIdentity

/-! Enter the block after a successful stack request. The allocation has
materialized the pointer. The count remains an ordinary pending literal. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def withRoot (c : Ctx) (n align ptr : Nat) : Ctx :=
  {c.bind [ptr] with facts := c.facts.put ptr (.stackAlloc c.frames.size n align ptr),
                     frames := c.frames.push ptr}

variable {c : Ctx} {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {a : MSSAMachine} {n align len ptr al : Nat} {rest : MSSAExpr} {e : Expr}
  {x y : Verify.Ctx} {g : RawHeap} {v : Values}

theorem Facts.root (h : Facts c v) : Facts (withRoot c n align ptr) v := by
  apply factsOf
  intro i op get
  unfold withRoot at get
  dsimp only at get
  by_cases eq : i = ptr
  · subst i
    rw [Verify.Table.get_put_same] at get
    cases get
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro d ds
    cases ds
    rfl
  rw [Verify.Table.get_put_ne _ _ eq] at get
  exact h.get get

theorem Tracks.root {k} (tr : Tracks c v r) (more : Extends r.heap g)
    (levels : c.frames.size = r.hwStack.length)
    (aligned : (v ptr).toNat % align = 0)
    (bits : mssaBits g (.ptr r.heap.nextLoc 0) = some (v ptr)) :
    Tracks (withRoot c n align ptr) v (stackRaw r e g k n align len ptr al) := by
  constructor
  · intro j d hit
    change (c.frames.push ptr)[j]? = _ at hit
    rw [Array.getElem?_push] at hit
    split at hit
    · rename_i eq
      cases hit
      subst j
      refine ⟨_,rawPaddedStackBytes n align,?_,bits⟩
      simp only [stackRaw,colours,List.lookup_cons,levels,beq_self_eq_true]
    rename_i ne
    obtain ⟨l,size,slot,read⟩ := tr.roots _ _ hit
    refine ⟨l,size,?_,more.bits read⟩
    rw [levels] at ne
    simp only [stackRaw,colours,List.lookup_cons,show (j == r.hwStack.length) = false by simp [ne],slot]
  intro j ins get
  unfold withRoot at get
  dsimp only at get
  by_cases eq : j = ptr
  · subst j
    rw [Verify.Table.get_put_same] at get
    cases get
    constructor <;> intros <;> try contradiction
    rename_i eq
    cases eq
    exact aligned
  rw [Verify.Table.get_put_ne _ _ eq] at get
  exact (tr.shape get).more more

theorem pushStorage (st : Storage c.frames.size r s.toMSSACore) (k) :
    Storage (c.pushed n align len ptr).frames.size (stackRaw r e g k n align len ptr al)
      (stackMach s rest g r.heap.nextLoc k n align ptr c.frames.size).toMSSACore := by
  refine ⟨rfl,?_,?_,?_,?_,st.status⟩
  · simp only [stackMach,stackRaw,st.next]
  · simp only [stackMach,stackRaw,st.used]
  · rw [Ctx.pushed,addFrames]
    simp only [Array.size_push,stackRaw,List.length_cons,st.levels]
  · simp only [stackMach,stackRaw,st.levels,st.slots,colours]

end LambekX86Proof.ValMach
