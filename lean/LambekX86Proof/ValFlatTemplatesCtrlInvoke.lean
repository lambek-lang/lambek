import LambekX86Proof.ValFlatTemplatesCtrlABI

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


variable {kind : MCallTarget} {sig : CallABI} {ds : List MVReg}
  {img : ImageOffsets} {xs : NativeLower.Code}

def pushedCaller (s : MSSAState) (ds : List MVReg) (next : MSSAExpr) : MSSACore :=
  { s.toMSSACore with
    callStack := ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,next⟩ :: s.callStack
    stackUsed := s.stackUsed + rawCallFrameOverhead .w64 }

structure Linked (c : Context) (img : ImageOffsets) (id : FuncId) : Prop where
  placed : ∃ off, (id,off) ∈ img.text ∧
    c.layout.heap.codeAddrs.lookup id = some (origin c.view+off)
  low : ∀ off, (id,off) ∈ img.text → (c.pcAt off).toNat < 2^47

structure Entered (c : Context) (img : ImageOffsets) (s : MSSAState) (dst : MSSACore)
    (kind : MCallTarget) (args : List MVReg) (sig : CallABI) (limit off : Nat) : Prop where
  step : MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩
  target : (dst.funcId,off) ∈ img.text
  image : AddressRel c.view c.base img dst.heap
  abi : ∃ g ∈ c.prog.funcs, g.id = dst.funcId ∧ dst.expr = g.body ∧
    g.params.length = args.length ∧ ((∀ id, kind ≠ .direct id) → g.abi = sig)

theorem invoke_block {sp old}
    (member : fn ∈ c.prog.funcs) (path : Inside (.call kind args ds sig next) fn.body)
    (run : s.status = .running) (expr : s.expr = .call kind args ds sig next)
    (room : s.stackUsed + rawCallFrameOverhead .w64 ≤ limit)
    (enter : (pushedCaller s ds next).enter c.prog kind args = some dst)
    (image : AddressRel c.view c.base img s.heap) (linked : Linked c img dst.funcId)
    (ready : Prepared (pushedCaller s ds next) a kind)
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind false = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (slot : Slot c.fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : ∀ off, Entered c img s dst kind args sig limit off →
      let y := storeAt v sp (c.pcAt j)
      ReturnSlot c.fp y sp (c.pcAt j) →
        c.wp Q {a.set .rsp sp with rip := c.pcAt off} y) : c.wp Q a v := by
  obtain ⟨off,mem,link⟩ := internal_target (c := c) (src := pushedCaller s ds next) image
    (fun _ h => h.symm ▸ linked.placed) enter ready
  have inside : ∀ id, kind ≠ .extern id := by rintro _ rfl; contradiction
  have step := callStep run expr inside room enter
  refine call_block arch lower span code ip link (linked.low _ mem) slot apart rsp
    (k off ⟨step,mem,?_,checked_abi member (Or.inl path) enter⟩)
  exact imagePreserved (s := s) (t := ⟨dst,s.ioLog,s.mmioLog⟩) image (KeepsImage.step step)

theorem tail_invoke_block
    (member : fn ∈ c.prog.funcs) (path : Inside (.tailCall kind args sig) fn.body)
    (run : s.status = .running) (expr : s.expr = .tailCall kind args sig)
    (empty : s.stackSlots = []) (enter : s.enter c.prog kind args = some dst)
    (image : AddressRel c.view c.base img s.heap) (linked : Linked c img dst.funcId)
    (ready : Prepared s.toMSSACore a kind)
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind true = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (k : ∀ off, Entered c img s dst kind args sig limit off →
      c.wp Q {a with rip := c.pcAt off} v) : c.wp Q a v := by
  obtain ⟨off,mem,link⟩ := internal_target (c := c) image
    (fun _ h => h.symm ▸ linked.placed) enter ready
  have step := tailStep (limit := limit) run expr empty enter
  refine tailCall_block arch lower span code ip link (linked.low _ mem)
    (k off ⟨step,mem,?_,checked_abi (ds := []) (next := .trap) member (Or.inr path) enter⟩)
  exact imagePreserved (s := s) (t := ⟨dst,s.ioLog,s.mmioLog⟩) image (KeepsImage.step step)

end Ctrl
end LambekX86Proof.Flat
