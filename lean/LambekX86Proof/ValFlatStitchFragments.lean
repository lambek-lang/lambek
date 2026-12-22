import LambekX86Proof.ValFlatStitch
import LambekX86Proof.ValFlatStitchProgress

/-! Composition rules for scalar templates and zero-byte instructions.
An empty prefix delegates physical productivity to the continuation.
The replay edge is retained in both cases. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {active : MSSAState → Post} {t u : MSSAState} {a : IntRegs} {v : V}

theorem Fragment.seq {P : Post} (steps : r.block P a v)
    (tail : ∀ b y, P b y → r.Fragment active t b y) : r.Fragment active t a v := by
  cases steps with
  | done h => exact tail _ _ h
  | step head more =>
    intro σ plan i scope k
    refine head σ plan i scope fun b y post => k b y ((more _ _ post).seq ?_)
    exact fun d z h => .step (tail d z h) fun _ _ block => block

theorem Fragment.instr {op next} (path : Reached view l m r.base t)
    (live : t.status = .running) (expr : t.expr = .step op next)
    (ordinary : ¬Replay.UsesChoice op)
    (template : ∀ core log, stepMSSAInstr (machine m) t.toMSSACore op = some (core,log) →
      Reached view l m r.base (after t core next log) →
      r.block (r.Fragment active (after t core next log)) a v) :
    r.Fragment active t a v := by
  obtain ⟨core,log,step,edge⟩ := path.ordinary r.safe live expr ordinary
  exact Fragment.prepend (.single edge)
    (Fragment.seq (template core log step (path.step edge)) fun _ _ h => h)

/-- Consume the exact cursor and register facts supplied by the
arithmetic templates. No virtual step is postulated at the next cut. -/
theorem Fragment.alu {f : FlatFunc} {mem : f ∈ l.funcs} {op next}
    {ctx : NativeLower.Ctx} {i j : Nat} {regs : FileRegs} {flags : _root_.X86.Flags}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .step op next) (ordinary : ¬Replay.UsesChoice op)
    (template : ∀ core log, stepMSSAInstr (machine m) t.toMSSACore op = some (core,log) →
      Done (r.context f mem) i j v regs ctx op t.toMSSACore core log)
    (tail : ∀ core, stepMSSAInstr (machine m) t.toMSSACore op = some (core,[]) →
      Reached view l m r.base (after t core next []) → core.heap = t.heap →
      ∀ u y flags, Code view r.base r.fp y → Assigned ctx op core regs u →
        dirty (regs.get .rsp).toNat ctx.fr.temp (needsTemp op) v y →
        r.Fragment active (after t core next []) ⟨u,pc view r.base j,flags⟩ y) :
    r.Fragment active t ⟨regs,pc view r.base i,flags⟩ v := by
  refine Fragment.instr path live expr ordinary ?_
  intro core log step reach
  obtain ⟨heap,rfl,exec⟩ := template core log step
  exact .ofBlock (exec fun u y flags code out =>
    .done (tail core step reach heap u y flags code out.1 out.2))

theorem Fragment.branch {q arms} (path : Reached view l m r.base t)
    (live : t.status = .running) (expr : t.expr = .branch q arms)
    (template : ∀ arm body, evalMachCond t.toMSSACore q = some arm →
      LambekSpec.listGet arms arm = some body → Reached view l m r.base {t with expr := body} →
      r.block (r.Fragment active {t with expr := body}) a v) : r.Fragment active t a v := by
  obtain ⟨arm,body,test,selected,edge⟩ := path.branch r.safe live expr
  exact Fragment.prepend (.single edge)
    (Fragment.seq (template arm body test selected (path.step edge)) fun _ _ h => h)

theorem Fragment.root {x xs ports word} {f : FlatFunc} {mem : f ∈ l.funcs}
    {sp : U64} {i j : Nat}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .ret (x :: xs) ports) (root : t.callStack = [])
    (trace : TraceRel v t.ioLog) (head : t.word x = some word)
    (result : a.gpr.get .rax = word.toBitVec)
    (span : Ctrl.AtCode (r.context f mem) i j (NativeLower.retCode .x86_64))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (rsp : a.gpr.get .rsp = sp) (up : sp + 8#64 = stackAt r.x.rsp 0)
    (slot : ReturnSlot r.fp v sp (pc view r.base 63)) : r.Fragment active t a v := by
  obtain ⟨empty,_,_,_,more,_⟩ := path.returnRoot r.safe live expr root
  exact Fragment.finish (returnMain (c := r.context f mem) path trace live expr empty root
    head more result span code ip rsp up slot)

theorem Fragment.exit {x} {f : FlatFunc} {mem : f ∈ l.funcs} {sp : U64} {i j : Nat}
    (path : Reached view l m r.base t) (live : t.status = .running) (expr : t.expr = .exit x)
    (trace : TraceRel v t.ioLog)
    (result : ∀ w, t.word x = some w → a.gpr.get .rdi = w.toBitVec)
    (span : Ctrl.AtCode (r.context f mem) i j
      (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (pages : StackPages r.fp v r.x.frames r.x.rsp)
    (probe : Probe r.fp v r.x.frames r.x.rsp sp)
    (above : r.base + view.baseVaddr + view.textBytes.length ≤ sp.toNat)
    (rsp : a.gpr.get .rsp = sp + 8#64) : r.Fragment active t a v := by
  obtain ⟨w,read,_⟩ := path.exit r.safe live expr
  exact Stitch.exit (c := r.context f mem) path trace live expr read (result w read)
    span code ip pages probe above rsp rfl

end LambekX86Proof.Flat.Stitch.Run
