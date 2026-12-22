import LambekX86Proof.ValMachStep

/-! Construction of the arithmetic interpretation used by the scheduler.
Folding through a move retains the defining name of the old equation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {v : Values} {c : Ctx} {i : MSSAInstr} {d r : Nat}

theorem cmpBit {op} (cmp : MachCond.isComparison op = true) (w : IntWidth) (x y) :
    Bit (evalAluOp op w x y) := by
  cases op <;> try cases cmp
  all_goals
    simp only [evalAluOp]
    split <;> cases w <;> first | exact .inl rfl | exact .inr rfl

theorem mulWord (x y : UInt64) : evalAluOp .mul .u64 x y = x*y := by
  change UInt64.ofNat ((x.toNat % 2^64 * (y.toNat % 2^64)) % 2^64) = x*y
  rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
  exact UInt64.ofNat_toNat (x := x*y)

structure Fact (v : Values) (r : Nat) (i : MSSAInstr) : Prop where
  copy : ∀ {d}, i.defs = [d] → v r = v d
  literal : ∀ {x d}, i = .movImm x d → v r = x
  ptr : ∀ {x y d}, i = .ptrEq x y d → Bit (v r)
  alu : ∀ {op w x y d}, i = .alu op w x y d → v r = evalAluOp op w (v x) (v y)

theorem Facts.get (h : Facts c v) (get : c.facts.get r = some i) : Fact v r i := by
  refine ⟨h.copy get,?_,?_,?_⟩
  · rintro x d rfl
    apply h.literal
    rw [Ctx.literal,get]
  · rintro x y d rfl
    apply h.boolean
    rw [Ctx.boolean,get]
  · rintro op w x y d rfl
    exact h.alu get

theorem factsOf (h : ∀ {r i}, c.facts.get r = some i → Fact v r i) : Facts c v := by
  constructor
  · intro r n lit
    unfold Ctx.literal at lit
    split at lit <;> try contradiction
    rename_i get
    cases lit
    exact (h get).literal rfl
  · intro r b
    unfold Ctx.boolean at b
    split at b <;> try contradiction
    · rename_i get
      exact (h get).ptr rfl
    · rename_i get
      rw [(h get).alu rfl]
      exact cmpBit b _ _ _
  · exact fun get defs => (h get).copy defs
  · exact fun get => (h get).alu rfl

private theorem copied (h : Facts c v) (eq : v d = v r) (fallback : Fact v d i) :
    Fact v d ((c.facts.get r).getD i) := by
  cases get : c.facts.get r with
  | none => exact fallback
  | some j =>
    have f := h.get get
    exact ⟨fun defs => eq.trans (f.copy defs),fun e => eq.trans (f.literal e),
      fun e => eq.symm ▸ f.ptr e,fun e => eq.trans (f.alu e)⟩

private theorem literalFact {k} (eq : v d = k) : Fact v d (.movImm k d) := by
  refine ⟨?_,?_,by intros; contradiction,by intros; contradiction⟩
  · intro x defs
    cases defs
    rfl
  · rintro x j h
    cases h
    exact eq

theorem Facts.fold (h : Facts c v) (src : Fact v d i) (defs : i.defs = [d])
    (eq : Equation v false (fun _ => True) i) : Fact v d (c.fact i) := by
  unfold Ctx.fact
  split
  · cases defs
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro x e
    cases e
    rfl
  · cases defs
    exact copied h eq src
  · cases defs
    exact copied h eq src
  · cases defs
    split
    · rename_i bit
      rw [Equation,bitTrunc (h.boolean bit)] at eq
      exact copied h eq src
    exact src
  · cases defs
    split
    · rename_i left right
      rw [Equation,h.literal left,h.literal right,mulWord] at eq
      exact literalFact eq
    exact src
  · cases defs
    rename_i k r
    cases lit : c.literal r with
    | none => exact src
    | some x =>
      rw [Equation,h.literal lit,immNat,IntWidth.trunc64_u64,mulWord] at eq
      exact literalFact eq
  · exact src

theorem added (c : Ctx) (i : MSSAInstr) : (c.add i).facts =
    match i.defs with
    | [d] => c.facts.put d (c.fact i)
    | _ => c.facts := by
  unfold Ctx.add
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ => split <;> rfl
  | [_] => dsimp only; split <;> split <;> rfl

theorem Facts.add (h : Facts c v) (src : ∀ d, i.defs = [d] → Fact v d i)
    (eq : Equation v false (fun _ => True) i) : Facts (c.add i) v := by
  apply factsOf
  intro r j get
  rw [added] at get
  split at get
  · rename_i d defs
    by_cases same : r = d
    · subst r
      rw [Verify.Table.get_put_same] at get
      cases get
      exact h.fold (src _ defs) defs eq
    rw [Verify.Table.get_put_ne _ _ same] at get
    exact h.get get
  · exact h.get get

end LambekX86Proof.ValMach
