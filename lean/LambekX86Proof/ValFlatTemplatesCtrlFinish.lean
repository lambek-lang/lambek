import LambekX86Proof.ValFlatTemplatesCtrlSetup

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


open LambekBackend.RegAlloc
variable {sig : CallABI} {xs restore : NativeLower.Code} {pt : Point}
  {root ptr target : U64} {entry b : IntRegs} {src : MSSAState}

/-- The result area lives in the caller's frame. Direct-result registers
must survive restoration of the callee-saved bank. -/
def Delivered (c : Context) (s : MSSAState) (args : List MVReg) (sig : CallABI)
    (ptr : U64) (a : IntRegs) (v : V) :=
  ∀ (n : Nat) x, args[n]? = some x → ∃ (w : UInt64) (slot : CallSlot), s.word x = some w ∧ sig.rets[n]? = some slot ∧
    match slot with
    | .reg (.x86Gpr r) .gpr =>
      reg r ≠ .rsp ∧ ¬ CalleeSaved (reg r) ∧ a.gpr.get (reg r) = w.toBitVec
    | .mem off .gpr => PointsTo v.kernel.space c.fp v.mem .read
        (addrAt ptr off).toNat (Bits.toBytes w.toBitVec)
    | _ => False

theorem Delivered.keep (h : Delivered c s args sig ptr a v) (kept : KeepsResults a b) :
    Delivered c s args sig ptr b v := by
  intro n x hx
  obtain ⟨w,slot,read,hit,held⟩ := h n x hx
  refine ⟨_,_,read,hit,?_⟩
  split at held
  · obtain ⟨ns,nc,eq⟩ := held
    exact ⟨ns,nc,(kept _ ns nc).trans eq⟩
  · exact held
  · contradiction

structure Results (c : Context) (ctx : NativeLower.Ctx) (pt : Point) (s : MSSAState)
    (args : List MVReg) (sig : CallABI) (entry : IntRegs) (target root ptr : U64)
    (a : IntRegs) (v : V) : Prop where
  frame : FrameRel c.prog c.fp v s.heap ctx.f pt ctx.fr s.stackSlots entry a target
  stack : CallersRel c.prog c.fp v s.heap root s.callStack entry target
  aligned : (a.gpr.get .rsp).toNat % 8 = 0
  above : c.base+c.view.baseVaddr+c.view.textBytes.length ≤ (a.gpr.get .rsp).toNat
  values : Delivered c s args sig ptr a v

theorem resume_block (code : Code c.view c.base c.fp v) (apart : v.kernel.space.Apart)
    (ip : a.rip = c.pcAt i) (arch : ctx.arch = .x86_64)
    (run : s.status = .running) (expr : s.expr = .ret args sig) (resume : s.resume args = some dst)
    (lower : NativeLower.returns ctx args sig = .ok xs)
    (exit : pt.terminal = true) (cal : Callees (SW.restoredAt ctx.f.shrinkWrap pt))
    (plan : NativeLower.protect ctx pt.site false = .ok restore)
    (span : AtCode c i j (xs ++ (restore ++ NativeLower.epilogue .x86_64 ctx.fr ++
      NativeLower.retCode .x86_64)))
    (wp : ResultWP c ctx args sig xs (resumeAt c
      (Results c ctx pt s args sig entry target root ptr)) a v)
    (k : ∀ (b : IntRegs) (y : V), MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩ →
      Code c.view c.base c.fp y → CallersRel c.prog c.fp y s.heap root s.callStack entry target →
      (entry.gpr.get .rsp).toNat < 2^47 → b.rip = target →
      b.gpr.get .rsp = entry.gpr.get .rsp + 8#64 → PreservesCallee entry b →
      Delivered c s args sig ptr b y → c.wp Q b y) : c.wp Q a v := by
  obtain ⟨mid,send,leave⟩ := cut span
  refine returns_block code apart ip arch lower send wp fun t y cy dy post => ?_
  have h := post mid
  have area := saveArea_frame cy dy h.aligned h.above h.frame
  exact return_block h.frame area exit cal plan leave rfl fun b address sp kept callee =>
    k b y (resume_step (c := c) run expr resume) cy h.stack h.frame.ret.low address sp
      callee (h.values.keep kept)

theorem direct_main {x xs more w words top}
    (init : Initial c.view c.layout c.prog c.base src)
    (reach : MSSAStar ⟨c.prog,WordWidth.w64.maxAddr⟩ src s)
    (trace : TraceRel v s.ioLog) (run : s.status = .running)
    (expr : s.expr = .ret (x::xs) sig) (empty : s.stackSlots = []) (root : s.callStack = [])
    (head : s.word x = some w) (tail : xs.mapM s.word = some words)
    (first : sig.rets = .reg (.x86Gpr .rax) .gpr :: more)
    (values : Delivered c s (x::xs) sig ptr a v)
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt 63)
    (sp : a.gpr.get .rsp = stackAt top 0) :
    MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base) a v := by
  obtain ⟨_,slot,read,hit,held⟩ := values 0 x rfl
  cases Option.some.inj (read.symm.trans head)
  rw [first,List.getElem?_cons_zero] at hit
  cases Option.some.inj hit
  exact returnFromMSSA init reach trace run expr empty root head tail ip sp code held.2.2

theorem sret_head {x xs more w}
    (first : sig.rets = .mem 0 .gpr :: more)
    (head : s.word x = some w) (values : Delivered c s (x::xs) sig ptr a v) :
    PointsTo v.kernel.space c.fp v.mem .read ptr.toNat (Bits.toBytes w.toBitVec) := by
  obtain ⟨_,slot,read,hit,held⟩ := values 0 x rfl
  cases Option.some.inj (read.symm.trans head)
  rw [first,List.getElem?_cons_zero] at hit
  cases Option.some.inj hit
  have eq : addrAt ptr 0 = ptr := BitVec.add_zero _
  rw [← eq]
  exact held

theorem startup_post {g bp saved off w rest top}
    (init : Initial c.view c.layout c.prog c.base src)
    (reach : MSSAStar ⟨c.prog,WordWidth.w64.maxAddr⟩ src s)
    (trace : TraceRel v s.ioLog) (halt : s.status = .halted (.word w :: rest))
    (done : WrapperReturn c g bp saved off a v w)
    (ret : WrapperReturn c g bp saved off a v w →
      (∀ z : IntRegs, z.rip = c.pcAt 63 → z.gpr.get .rsp = stackAt top 0 →
        z.gpr.get .rax = w.toBitVec → MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base) z v) →
      c.wp (MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base)) a v) :
    c.wp (MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base)) a v :=
  ret done fun _ ip sp result => mainReturn init reach trace halt ip sp done.code result

end Ctrl
end LambekX86Proof.Flat
