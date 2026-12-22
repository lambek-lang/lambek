import LambekX86Proof.ValFlatStitchEnter
import LambekX86Proof.ValFlatStitchStep

namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

/-- Fixed data of a loaded program. The kernel and registers at later
cuts vary independently of the original closed state. -/
structure Run (view : ElfView) (l : FlatLayout) (m : MSSAProg) where
  ω : Type
  W : World interface ω
  e : Evidence
  h : Host
  launch : Launch
  base : Nat
  s : Closed interface State ω
  x : ProcessImage
  valid : checkFlatX86 view m = true
  layout : flatLayout view m = some l
  ready : ReadyHost e h .any launch W
  outputOpen : 1 ∈ launch.descriptors
  image : InitialImage view base h launch s x
  safe : Safe view l m base

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg}

namespace Run
variable (r : Run view l m)

abbrev fp := r.s.kernel.space.footprint
abbrev spec := goal view l m r.base
abbrev block := LinuxBlock r.h.config r.fp r.W r.spec

def context (f : FlatFunc) (mem : f ∈ l.funcs) : Alu.Context :=
  ⟨view,m,l,f,r.base,r.fp,r.ω,r.W,r.h,r.e,r.launch,r.spec,r.ready,r.valid,r.layout,mem⟩

structure MainState (fn : MSSAFunc) (t : MSSAState) : Prop where
  init : Initial view l m r.base t
  func : t.funcId = fn.id
  expr : t.expr = fn.body
  regs : t.regs = .empty
  root : t.callStack = []
  slots : t.stackSlots = []
  stackUsed : t.stackUsed = 0
  running : t.status = .running
  blank : t.ioLog = []
  attempts : t.attempts = 0

def First (t : MSSAState) : Post := fun b y =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ a v,
    m.funcs.find? (·.id == m.main) = some fn ∧ fn.cc ≠ .bare ∧ fn.params = [] ∧
    f.start = l.mainOff ∧
    ((f.native.id = m.main ∧ fn.abi.sretBytes = 0 ∧ fn.abi.returnABI = .direct ∧
      ∃ cl rest, fn.abi.rets = .reg (.x86Gpr .rax) cl :: rest) ∨
     (NativeLower.startup .x86_64 fn f.native.id = .ok f.native ∧
      8 ≤ fn.abi.sretBytes ∧ fn.abi.returnABI = .sret (.x86Gpr .r10) ∧
      ∃ rest, fn.abi.rets = .mem 0 .gpr :: rest)) ∧
    r.MainState fn t ∧ TraceRel y t.ioLog ∧
    MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
    Body (r.context f mem) r.x.frames r.x.rsp a v b y

theorem initial {fn : MSSAFunc} (found : m.funcs.find? (·.id == m.main) = some fn)
    (params : fn.params = []) : ∃ t, r.MainState fn t := by
  obtain ⟨t,init⟩ := r.safe.1 (fun _ => {})
  have src : Initial view l m r.base t := ⟨_,init⟩
  refine ⟨t,?_⟩
  simp only [initMSSAStateWith,found,List.map_nil,
    bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
  obtain ⟨_,_,_,rfl,_,_,_,regs,rfl⟩ := init
  rw [params] at regs
  cases regs
  exact ⟨src,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem first :
    r.block (fun b y => ∃ j, AtCut view l m r.base r.First j b y)
      (intRegs r.x.regs) r.s.machine.view := by
  obtain ⟨fn,f,found,cc,params,mem,start,_,_,abi⟩ := entryScript r.valid r.layout
  obtain ⟨t,init⟩ := r.initial found params
  refine (Startup.start r.valid r.layout r.ready r.image r.safe).seq ?_
  rintro a v ⟨entry,gap⟩
  let c := r.context f mem
  refine (LinuxBlock.ofBlock (enter (c := c) start entry gap)).seq ?_
  intro b y body
  have trace : TraceRel y t.ioLog := by
    have empty := body.2.2.2.1.silent
    unfold TraceRel
    rw [empty,init.blank]
    exact ⟨rfl,rfl⟩
  exact .done ⟨t,Reached.initial init.init,fn,f,mem,a,v,found,cc,params,start,abi,
    init,trace,entry,body⟩

end Run
end LambekX86Proof.Flat.Stitch
