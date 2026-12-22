import LambekX86Proof.ValMachArithmetic

/-! Interpretation of every accepted pure instruction. The equation may
be instantiated after later SSA names receive their values. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c t : Ctx} {v : Values}

structure Reads (c : Ctx) (v : Values) (r : RawState) : Prop where
  word : ∀ {i a}, RawMachine.word r i = some a → v (c.reg i) = a
  addr : ∀ {i a}, RawMachine.addr r i = some a → v (c.reg i) = a

theorem WordEnv.reads (h : WordEnv r v) (aliases : Aliases c r) : Reads c v r := by
  constructor
  · intro i a eq
    unfold RawMachine.word at eq
    obtain ⟨x,get,act⟩ := option_bind_some eq
    cases x <;> try contradiction
    cases act
    exact (h.alias aliases i).trans (h.read get)
  · intro i a eq
    obtain ⟨_,_,get,bits⟩ := readAddr eq
    rcases h _ _ get with val|no
    · exact (h.alias aliases i).trans (Option.some.inj (val.symm.trans bits))
    cases no

structure Uses (c : Ctx) (v : Values) (r : RawState) (args : List VReg) : Prop where
  word : ∀ {i a}, RawMachine.word r i = some a → i ∈ args → v (c.reg i) = a
  addr : ∀ {i a}, RawMachine.addr r i = some a → i ∈ args → v (c.reg i) = a

private theorem eqWord (x y : UInt64) :
    UInt64.ofNat (if x.toNat = y.toNat then 1 else 0) = evalAluOp .eq .u64 x y := by
  change _ = UInt64.ofNat ((if x.toNat % 2^64 == y.toNat % 2^64 then 1 else 0) % 2^64)
  rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
  simp only [beq_iff_eq]
  split <;> rfl

theorem pureEquation {op args d val}
    (chk : c.pureStep d op args = some t)
    (raw : RawMachine.evalPure .w64 c.ft r op args = some val) :
    ∃ w i, val = .word w ∧ t = c.add i ∧ i.defs = [d] ∧
      ∀ v, Uses c v r args → v d = w → Arithmetic v i := by
  unfold Ctx.pureStep at chk
  have pick := chk
  clear chk
  dsimp only at pick
  split at pick <;> try contradiction
  · cases pick
    cases raw
    exact ⟨_,_,rfl,rfl,rfl,fun _ _ h => .literal h⟩
  · cases pick
    obtain ⟨_,get,out⟩ := option_bind_some raw
    cases out
    refine ⟨_,_,rfl,rfl,rfl,fun v read h => .unop ?_⟩
    rw [read.word get (by simp),h]
  · cases pick
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp raw
    exact ⟨_,_,rfl,rfl,rfl,fun _ read h => .mov (h.trans (read.word get (by simp)).symm)⟩
  · cases pick
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp raw
    exact ⟨_,_,rfl,rfl,rfl,fun _ read h => .mov (h.trans (read.addr get (by simp)).symm)⟩
  · cases pick
    obtain ⟨_,left,raw⟩ := option_bind_some raw
    obtain ⟨_,right,out⟩ := option_bind_some raw
    cases out
    refine ⟨_,_,rfl,rfl,rfl,fun _ read h => .ptr ?_⟩
    rw [read.addr left (by simp),read.addr right (by simp),h,eqWord]
  · cases pick
    obtain ⟨_,b,raw⟩ := option_bind_some raw
    obtain ⟨_,left,raw⟩ := option_bind_some raw
    obtain ⟨_,right,out⟩ := option_bind_some raw
    cases out
    refine ⟨_,_,rfl,rfl,rfl,fun _ read h => .select ?_⟩
    rw [read.word b (by simp),read.word left (by simp),read.word right (by simp),h]
  · obtain ⟨ty,lookup,pick⟩ := option_bind_some pick
    split at pick <;> try contradiction
    cases pick
    rw [RawMachine.evalPure,lookup] at raw
    dsimp only [Option.bind_eq_bind,Option.bind_some] at raw
    obtain ⟨_,left,raw⟩ := option_bind_some raw
    obtain ⟨_,right,out⟩ := option_bind_some raw
    cases out
    refine ⟨_,_,rfl,rfl,rfl,fun _ read h => .alu ?_⟩
    rw [read.word left (by simp),read.word right (by simp),h]
  · cases pick
    obtain ⟨_,right,raw⟩ := option_bind_some raw
    obtain ⟨_,nz,raw⟩ := option_bind_some raw
    obtain ⟨_,left,out⟩ := option_bind_some raw
    cases out
    refine ⟨_,_,rfl,rfl,rfl,fun _ read h => .div ?_ ?_⟩
    · rw [read.word right (by simp)]
      exact guarded nz
    rw [read.word left (by simp),read.word right (by simp),h]

theorem stable (c : Ctx) (i : MSSAInstr) :
    (c.add i).aliases = c.aliases ∧ (c.add i).ft = c.ft ∧ (c.add i).ready = c.ready ∧
    (c.add i).frames = c.frames := by
  unfold Ctx.add
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ => split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | [_] => dsimp only; split <;> split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem child (c : Ctx) (i : Nat) :
    c.child i = c ∨ c.child i = {c with path := i::c.path} := by
  unfold Ctx.child
  split <;> simp

end LambekX86Proof.ValMach
