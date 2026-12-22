import LambekX86Proof.ValMachOriginPut
import LambekX86Proof.ValMachTracks
import LambekX86Proof.ValMachStop
import LambekX86Proof.ValMachFlow

/-! Replay a scalar prefix of arbitrary length. The interpretation of the
source prefix is parametric in the values of still unbound SSA names. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

structure Prefix (p : Prog) (types : RawProgTypes) (a : MSSAMachine) (r : RawState)
    (s : MSSAState) (c : Ctx) (x : Verify.Ctx) : Prop where
  safe : Safe p types r
  table : types.get r.funcId = some c.ft
  aliases : Aliases c r
  bound : Bound c x
  words : ∃ v, WordEnv r v
  run : s.status = .running
  mmio : r.mmioLog = []
  quiet : s.mmioLog = []
  stack : Lag c.frames.size r s.toMSSACore
  tracked : Tracked x c r
  routed : Routed x c r s.toMSSACore
  equations : ∀ v, Scoped r x v →
    ∃ num, Block (model a v) v (Within s) ⟨s,0⟩ (finish (shadow s r num) c) c ∧ Available c v s.toMSSACore

end LambekX86Proof.ValMach
