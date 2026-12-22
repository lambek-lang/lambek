import LambekX86Proof.ValFlatStitchLink

/-! Composition at the boundary between MSSA and the Linux execution.
A fragment may consume multiple virtual instructions, including instructions
with empty native templates. Each cycle starts with a physical attempt. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg}

namespace Run
variable (r : Run view l m)

def CutRel (active : MSSAState → Post) (s : MSSAState) : Post := fun a v =>
  r.First s a v ∨ active s a v

abbrev resume (active : MSSAState → Post) (t : MSSAState) :=
  Next view l m r.base r.fp r.x.rsp active t

def Fragment (active : MSSAState → Post) (t : MSSAState) : Post :=
  fun a v => LinuxAttempt r.h.config r.fp r.W r.spec a v (r.block (r.resume active t))

variable {r} {active : MSSAState → Post} {t u : MSSAState} {a : IntRegs} {v : V}

/-- Prefix a nonempty virtual path to a continuation. No physical
instruction is needed for an erased instruction. -/
theorem Fragment.prepend (progress : Progress m u t) (tail : r.Fragment active u a v) :
    r.Fragment active t a v := by
  intro σ plan i scope k
  refine tail σ plan i scope fun b y block => k b y (block.seq ?_)
  rintro c z (done | ⟨w,edges,back⟩)
  · exact .done (.inl done)
  exact .done (.inr ⟨w,edges.trans progress,back⟩)

/-- Use a mapped template even when the remaining continuation may
include Linux page faults. A changed cursor witnesses productivity. -/
theorem Fragment.mapped {P : Post}
    (steps : Block r.h.config r.fp r.W r.spec P a v) (nonempty : ¬P a v)
    (tail : ∀ b y, P b y → r.block (r.resume active t) b y) : r.Fragment active t a v := by
  cases steps with
  | done h => exact (nonempty h).elim
  | step head more =>
    exact (LinuxAdvance.ofStep head).thenBlock fun b y h =>
      (LinuxBlock.ofBlock (more b y h)).seq tail

theorem Fragment.access {sp : U64} {P : Post}
    (head : StackAccess r.h.config r.fp r.W r.spec a v sp P)
    (tail : ∀ b y, P b y → r.block (r.resume active t) b y) :
    r.Fragment active t a v :=
  (LinuxAdvance.ofStackAccess head).thenBlock tail

theorem Fragment.finish
    (done : LinuxAttempt r.h.config r.fp r.W r.spec a v
      (r.block (MainPost view r.base r.fp r.x.rsp r.spec))) : r.Fragment active t a v := by
  intro σ plan i scope k
  exact done σ plan i scope fun b y block =>
    k b y (block.seq fun _ _ h => .done (.inl h))

theorem Fragment.trap (path : Reached view l m r.base t)
    (run : t.status = .running) (trap : t.expr = .trap) : r.Fragment active t a v := by
  obtain ⟨_,init,reach⟩ := path.fixed
  exact False.elim (trapUnreachable init reach r.safe run trap)

theorem Fragment.again (step : Edge m u t) (back : active u a v) :
    r.block (r.resume active t) a v :=
  .done (.inr ⟨u,.single step,back⟩)

/-- The wrapper has no virtual counterpart. Its first LEA witnesses
physical progress. Its CALL crosses the guard before entering user code. -/
theorem Fragment.wrapper {fn : MSSAFunc} {f : FlatFunc} {b : IntRegs} {y : V}
    {mem : f ∈ l.funcs} (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (start : NativeLower.startup .x86_64 fn f.native.id = .ok f.native)
    (found : m.funcs.find? (·.id == m.main) = some fn)
    (small : stackNeed f.native ≤ pageBytes) (path : Reached view l m r.base t)
    (trace : TraceRel y t.ioLog)
    (k : ∀ dest g off sp (u : IntRegs) z, (fn.id,dest) ∈ textOffsets m l →
      u.rip = pc view r.base dest → u.gpr.get .rsp = sp →
      sp.toNat + 8 = (b.gpr.get .rsp).toNat →
      u.gpr.get .r10 = Ctrl.resultPtr g (stackAt r.x.rsp 16) →
      CallResult (r.context f mem) r.x.frames r.x.rsp y sp (pc view r.base off) z →
      TraceRel z t.ioLog →
      ReturnCode (r.context f mem) g r.x.rsp off (a.gpr.get .rbp) →
      r.block (r.resume active t) u z) : r.Fragment active t b y := by
  let c := r.context f mem
  let img : ImageOffsets := ⟨textOffsets m l,[]⟩
  have linked := functionTarget c (img := img) (fn := fn) here.2.2.2.1.code
    (List.mem_of_find?_eq_some found) rfl
  obtain ⟨dest,whereAt,addr⟩ := linked.placed
  refine wrapperCall (c := c) entry here start small addr (linked.low _ whereAt)
    (path.abort trace) ?_
  intro g off sp u z ip rsp offset result done ret
  refine k dest g off sp u z whereAt ip rsp offset result done ?_ ret
  unfold TraceRel
  rw [done.trace]
  exact trace

def Preserved (r : Run view l m) (active : MSSAState → Post) : Prop :=
  ∀ t a v, Reached view l m r.base t → r.CutRel active t a v → r.Fragment active t a v

theorem simulate (closed : r.Preserved active) :
    LinuxCuts view l m r.base r.h.config r.fp r.W (intRegs r.x.regs) r.s.machine.view := by
  refine cuts (s := r.s) (x := r.x) r.valid r.layout r.ready (r.CutRel active)
    (r.first.seq ?_) ?_
  · rintro a v ⟨t,path,entry⟩
    exact .done ⟨t,path,.inl entry⟩
  intro t a v path here σ plan i scope k
  refine closed t a v path here σ plan i scope fun b y block => k b y (block.seq ?_)
  rintro c z (done | ⟨u,edges,back⟩)
  · exact .done (.inl done)
  exact .done (.inr ⟨u,edges,.inr back⟩)

end Run

theorem linuxBlocks (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (body : ∀ r : Run view l m, ∃ active, r.Preserved active) : LinuxBlocks view l m := by
  apply LinuxCuts.toBlocks
  intro ω W e h launch base s x ready outputOpen image safe
  let r : Run view l m :=
    ⟨ω,W,e,h,launch,base,s,x,ok,eq,ready,outputOpen,image,safe⟩
  obtain ⟨active,closed⟩ := body r
  exact Run.simulate closed

end LambekX86Proof.Flat.Stitch
