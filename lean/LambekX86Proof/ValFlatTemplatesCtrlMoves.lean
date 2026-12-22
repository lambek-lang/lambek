import LambekX86Proof.ValFlatTemplatesCtrlInvoke
import LambekX86Proof.ValFlatTemplatesCtrlReload
import LambekX86Proof.ValFlatTemplatesMemEdge

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {s : MSSAState} {dst : MSSACore} {limit : Nat} {ctx : NativeLower.Ctx}
  {p : Plan} {args : List MVReg} {ps : MPorts} {body next : MSSAExpr} {id : Nat}
  {fn : MSSAFunc} {env : NativeLower.Scope} {key : JoinId}


variable {kind : MCallTarget} {sig : CallABI} {xs : NativeLower.Code} {P : Post}

def ResultWP (c : Context) (ctx : NativeLower.Ctx) (args : List MVReg) (sig : CallABI)
    (xs : NativeLower.Code) (P : Post) (a : IntRegs) (v : V) :=
  match sig.returnABI with
  | .direct => Mem.AbiWP c.view c.layout c.fn c.base c.fp P a v (Mem.sendPlan ctx args sig.rets .sp)
  | .bare => Mem.AbiWP c.view c.layout c.fn c.base c.fp P a v (Mem.sendPlan ctx args sig.rets .incoming)
  | .sret _ => Mem.copyWP c.view c.layout c.fn c.base c.fp P xs a v

/-- Sret has no register permutation. Its hidden-pointer reload, staging
copies and stores are interpreted by the scalar copy WP in emission order. -/
theorem returns_block
    (code : Code c.view c.base c.fp v) (apart : v.kernel.space.Apart)
    (ip : a.rip = c.pcAt i) (arch : ctx.arch = .x86_64)
    (lower : NativeLower.returns ctx args sig = .ok xs) (span : AtCode c i j xs)
    (wp : ResultWP c ctx args sig xs P a v)
    (k : ∀ t y, Code c.view c.base c.fp y → y.kernel.space.Apart → P t y →
      c.wp Q {t with rip := c.pcAt j} y) : c.wp Q a v := by
  unfold ResultWP at wp
  cases h : sig.returnABI with
  | direct | bare =>
    rw [NativeLower.returns,h] at lower
    rw [h] at wp
    exact Mem.sendValues c.ready code apart ip arch (window span) k lower wp
  | sret =>
    rw [h] at wp
    exact Mem.copyBlock c.ready code apart ip (window span) wp k

theorem transfer_block {sp size} {nextState : MSSAState}
    (code : Code c.view c.base c.fp v) (apart : v.kernel.space.Apart)
    (ip : a.rip = c.pcAt i) (arch : ctx.arch = .x86_64)
    (step : MSSAStep ⟨c.prog,limit⟩ s nextState)
    (lower : NativeLower.edgeMoves ctx args ps = .ok xs)
    (label : Label c p id) (layout : Layout c p j)
    (span : AtCode c i j (xs ++ p.finish [.x (.jmp (p.fn,id))]))
    (wp : ∀ slots, Mem.destinations ctx ps = .ok slots →
      Mem.EdgeWP c.view c.layout c.fn c.base c.fp P ctx sp size a v args slots)
    (room : ∀ t y, Code c.view c.base c.fp y → y.kernel.space.Apart → P t y →
      ∀ z, Changes (t.gpr.get .rsp) y z → Room c (t.gpr.get .rsp) z)
    (k : ∀ t y off u flags z, P t y → MSSAStep ⟨c.prog,limit⟩ s nextState →
      Target c (p.dest id) off → Keeps t.gpr u → Changes (t.gpr.get .rsp) y z →
      c.wp Q ⟨u,c.pcAt off,flags⟩ z) : c.wp Q a v := by
  obtain ⟨mid,moves,jump⟩ := cut span
  refine Mem.edgeMoves c.ready code apart ip arch (window moves) ?_ lower wp
  intro t y cy dy post
  exact go label layout jump (room t y cy dy post) fun off u flags z =>
    k t y off u flags z post step

end Ctrl
end LambekX86Proof.Flat
