import LambekX86Proof.ValMachAllocEntry
import LambekX86Proof.ValMachCurrentBranch

/-! The allocation instruction and its test implement one source edge. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {s : MSSAState} {t : MSSACore}
  {c : Ctx} {x : Verify.Ctx} {low high len ptr al k j b minA : Nat} {n align : UInt64}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {ms : List MSSAExpr} {m : MSSAExpr}

def atControl (s : MSSAState) (t : MSSACore) (m : MSSAExpr) : MSSAState :=
  ⟨{t with expr := m},s.ioLog,s.mmioLog⟩

theorem Current.allocStep (h : Current p types a r s c x low high)
    (ready : c.available [c.reg j,c.reg b] = true)
    (pc : s.expr = .step (.allocCell (c.reg j) (c.reg b) minA ptr) (.branch (.testNz ptr) ms))
    (size : RawMachine.word r j = some n) (ar : RawMachine.word r b = some align) :
    MSSAStep a s (atControl s (s.alloc n.toNat align.toNat minA ptr) (.branch (.testNz ptr) ms)) := by
  obtain ⟨v,hv,real⟩ := h.model
  have inp := real.available.read ready
  have read := hv.reads h.aliases
  have one := inp (c.reg j) (.head _)
  have two := inp (c.reg b) (.tail _ (.head _))
  rw [read.word size] at one
  rw [read.word ar] at two
  simp only [atControl,MSSAStep,stepMSSA,h.run,MSSACore.transition,pc,stepMSSAInstr,
    one,two,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,List.append_nil]

theorem Attempt.testStep (att : Attempt c.frames.size r s.toMSSACore len ptr al k n out t)
    (live : s.status = .running) (get : listGet ms k = some m) :
    MSSAStep a (atControl s t (.branch (.testNz ptr) ms)) (atControl s t m) := by
  have run : t.status = .running := by
    have eq := congrArg MSSACore.status att.mach
    exact eq.trans live
  have test := (att.atExpr (.branch (.testNz ptr) ms)).test
  rw [MSSAStep,stepMSSA,show (atControl s t (.branch (.testNz ptr) ms)).status = .running from run]
  simp only [atControl,MSSACore.transition,MSSACore.control,test,
    Option.bind_eq_bind,Option.bind_some,get,Option.pure_def,Option.map_some,List.append_nil]

end LambekX86Proof.ValMach
