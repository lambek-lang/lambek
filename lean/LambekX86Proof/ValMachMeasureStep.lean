import LambekX86Proof.ValMachRemainder

/-! Interpret both materialized tests and certificate-selected arms. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {j k n : Nat} {q : NarrowCond} {p : Prog} {c : Ctx} {r b : RawState}
  {x y : Verify.Ctx}

structure Limits (q : NarrowCond) (j k : Nat) (x y : Verify.Ctx) (c : Ctx) : Prop where
  src : j < x.vs.size
  pos : ∀ s d, q = .brDivLen j s d → 0 < s
  fresh : names q = List.range' x.vs.size (names q).length
  le : x.vs.size + (names q).length ≤ y.vs.size
  zero : ∀ i, erasedName q k = some i → c.runtime i = false

def LengthArm (q : NarrowCond) (k : Nat) (x y : Verify.Ctx) (r b : RawState) (c : Ctx) : Prop :=
  ∀ {t u z d erased}, SameSite c t → t.entry u q k erased = some (d,z) →
    z = u ∧ Batch x t r y d b

theorem measureZero (w : UInt64) :
    MachCond.compareArm .eq .u64 w (UInt64.ofNat 0) false = some (MachCond.arm (w.toNat == 0)) := by
  have eq : evalAluOp .eq .u64 w (UInt64.ofNat 0) = if w.toNat == 0 then 1 else 0 := by
    change UInt64.ofNat ((if w.toNat % 2^64 == 0 then 1 else 0) % 2^64) = _
    rw [Nat.mod_eq_of_lt w.toNat_lt]
    split <;> rfl
  rw [MachCond.compareArm,eq]
  cases (w.toNat == 0) <;> rfl

theorem Measure.step (sh : Measure q j) (lim : Limits q j k x y c)
    (nar : RawMachine.narrow p c.ft {} r q = some (k,b)) :
    b.funcId = r.funcId ∧ b.ioLog = r.ioLog ∧ LengthArm q k x y r b c ∧
    ∃ cond, (∀ u n, c.test u q n = some (c,u,cond)) ∧
      ∀ v, Reads c v r → condition v cond = some k := by
  obtain ⟨lt,pos,fresh,le,zero⟩ := lim
  cases sh with
  | @uncons _ _ eq one tail =>
    simp only [names,List.length_cons,List.length_nil,List.range'_succ,List.range'_zero,List.cons.injEq] at fresh le
    obtain ⟨fe,fo,ft,_⟩ := fresh
    obtain ⟨w,read,nar⟩ := option_bind_some nar
    dsimp only at nar
    split at nar
    · rename_i yes
      cases nar
      refine ⟨rfl,rfl,?_,.cmpImm .eq (c.reg j) 0,fun _ _ => rfl,?_⟩
      · intro t u z d erased same entry
        cases erased <;> cases entry <;>
          exact ⟨rfl,.proof (by rw [fe]; omega) (by rw [fe]; omega) (by
            unfold Ctx.runtime; rw [same.ft]; exact zero eq rfl)⟩
      intro v reads
      rw [condition,reads.word read,measureZero,yes]
      rfl
    · rename_i no
      cases nar
      have enough : 1 ≤ w.toNat := Nat.one_le_iff_ne_zero.mpr (fun e => no (beq_iff_eq.mpr e))
      refine ⟨rfl,rfl,?_,.cmpImm .eq (c.reg j) 0,fun _ _ => rfl,?_⟩
      · intro t u z d erased same entry
        cases erased <;> cases entry <;>
          exact ⟨rfl,Batch.subtract (one := one) (d := tail) read lt enough (by rw [fo]; omega)
            (by rw [fo,ft]; omega) (by rw [ft]; omega) (by unfold Ctx.runtime; rw [same.ft]; exact zero one rfl)⟩
      intro v reads
      rw [condition,reads.word read,measureZero,Bool.eq_false_iff.mpr no]
      rfl
  | @take _ n _ one tail =>
    simp only [names,List.length_cons,List.length_nil,List.range'_succ,List.range'_zero,List.cons.injEq] at fresh le
    obtain ⟨fo,ft,_⟩ := fresh
    obtain ⟨w,read,nar⟩ := option_bind_some nar
    dsimp only at nar
    split at nar
    · rename_i enough
      cases nar
      refine ⟨rfl,rfl,?_,.atLeast (c.reg j) n,fun _ _ => rfl,?_⟩
      · intro t u z d erased same entry
        cases erased <;> cases entry <;>
          exact ⟨rfl,Batch.subtract (one := one) (d := tail) read lt enough (by rw [fo]; omega)
            (by rw [fo,ft]; omega) (by rw [ft]; omega) (by unfold Ctx.runtime; rw [same.ft]; exact zero one rfl)⟩
      intro v reads
      rw [condition,reads.word read,decide_eq_true enough]
      rfl
    · rename_i no
      cases nar
      refine ⟨rfl,rfl,?_,.atLeast (c.reg j) n,fun _ _ => rfl,?_⟩
      · intro t u z d erased _ entry
        cases erased <;> cases entry
        exact ⟨rfl,Batch.grow _ _ (by omega)⟩
      intro v reads
      rw [condition,reads.word read,decide_eq_false no]
      rfl
  | @divide _ n dst =>
    simp only [names,List.length_cons,List.length_nil,List.range'_succ,List.range'_zero,List.cons.injEq] at fresh le
    obtain ⟨w,read,nar⟩ := option_bind_some nar
    obtain ⟨fd,_⟩ := fresh
    dsimp only [RawMachine.binary] at nar
    split at nar
    · rename_i yes
      cases nar
      refine ⟨rfl,rfl,?_,.divisible (c.reg j) n,fun _ _ => rfl,?_⟩
      · intro t u z d erased _ entry
        cases erased <;> cases entry <;>
          exact ⟨rfl,Batch.quotient read lt (pos n dst rfl) (by rw [fd]; omega) (by rw [fd]; omega)⟩
      intro v reads
      rw [condition,reads.word read,yes]
      rfl
    · rename_i no
      cases nar
      refine ⟨rfl,rfl,?_,.divisible (c.reg j) n,fun _ _ => rfl,?_⟩
      · intro t u z d erased _ entry
        cases erased <;> cases entry
        exact ⟨rfl,Batch.grow _ _ (by omega)⟩
      intro v reads
      rw [condition,reads.word read,Bool.eq_false_iff.mpr no]
      rfl

end LambekX86Proof.ValMach
