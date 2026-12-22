import LambekX86Proof.ValFlatPreserveFirst

/-! Retain the checked end of the actual prologue. A slice of the
remaining code does not determine its origin when a branch falls through. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl Startup

def Anchored (c : Context) (b : IntRegs) : Prop :=
  ∃ i, AtCode c c.fn.start i (NativeLower.prologue .x86_64 (entryFrame c.fn.native)) ∧
    b.rip = c.pcAt i

variable {c : Context} {first top : Nat} {a : IntRegs} {v : V}

theorem enterAnchored (start : c.fn.start = c.layout.mainOff)
    (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (guarded : StackGuard v) : c.wp
      (fun b y => Body c first top a v b y ∧ Anchored c b) a v := by
  obtain ⟨ip,sp,room,stack,ret⟩ := entry
  let g := entryFrame c.fn.native
  let bp := stackAt top 16
  have above : c.base + c.view.bssVaddr ≤ bp.toNat := by
    have low := stack.before
    rw [stack.addr]
    omega
  have space : FrameSpace c g a v bp :=
    ⟨fun _ => stack.slot 16 room (by decide),fun _ => Nat.le_trans stack.after above,
      fun _ => sp.trans (stack.up 8 (by decide)).symm,stack.apart⟩
  obtain ⟨block,tail,rest,i,j,blocks,id,code,prol,more⟩ := entryPrologue c g rfl rfl
  rw [← start] at ip
  refine prologue_block prol stack.code ip space fun _ held flags => .done ?_
  refine ⟨?_,i,prol,rfl⟩
  refine ⟨rfl,rfl,held,?_,?_,?_,?_,block,tail,rest,i,j,blocks,id,code,rfl,more⟩
  · change Start.LoadedStack _ _ _ _ (pushed g bp a.gpr v) _ _
    unfold pushed
    split
    · exact stack.write _ _ above
    exact stack
  · change StackGuard (pushed g bp a.gpr v)
    unfold pushed
    split
    · exact guarded.store _ _
    exact guarded
  · change (pushed g bp a.gpr v).kernel.stack.low * pageBytes + 16 ≤ top
    unfold pushed
    split <;> exact room
  · change ReturnSlot c.fp (pushed g bp a.gpr v) _ _
    unfold pushed
    split
    · have enough : 16 ≤ top := Nat.le_trans (Nat.le_add_left _ _) room
      refine {ret with held := ?_}
      exact ret.held.store_outside stack.apart (more := (a.gpr.get .rbp).toBytes)
        (start := bp.toNat) (.inr (by rw [toBytes8,stack.addr,stack.addr]; omega))
    exact ret

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg}

namespace Run
variable (r : Run view l m)

def AnchoredFirst (t : MSSAState) : Post := fun b y =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ a v,
    r.Main fn t ∧
    f.start = l.mainOff ∧
    ((f.native.id = m.main ∧ fn.abi.sretBytes = 0 ∧ fn.abi.returnABI = .direct ∧
      ∃ cl rest, fn.abi.rets = .reg (.x86Gpr .rax) cl :: rest) ∨
     (NativeLower.startup .x86_64 fn f.native.id = .ok f.native ∧
      8 ≤ fn.abi.sretBytes ∧ fn.abi.returnABI = .sret (.x86Gpr .r10) ∧
      ∃ rest, fn.abi.rets = .mem 0 .gpr :: rest)) ∧
    TraceRel y t.ioLog ∧
    MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
    Body (r.context f mem) r.x.frames r.x.rsp a v b y ∧ Anchored (r.context f mem) b

theorem AnchoredFirst.stackGuard {r : Run view l m} {t b y} (h : r.AnchoredFirst t b y) : StackGuard y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,body,_⟩ := h
  exact body.stackGuard

theorem firstAnchored :
    r.block (fun b y => ∃ j, AtCut view l m r.base r.AnchoredFirst j b y)
      (intRegs r.x.regs) r.s.machine.view := by
  obtain ⟨fn,f,found,cc,params,mem,start,_,_,abi⟩ := entryScript r.valid r.layout
  obtain ⟨t,init⟩ := r.initial found params
  refine (Startup.start r.valid r.layout r.ready r.image r.safe).seq ?_
  rintro a v ⟨entry,gap⟩
  let c := r.context f mem
  refine (LinuxBlock.ofBlock (enterAnchored (c := c) start entry gap)).seq ?_
  rintro b y ⟨body,anchor⟩
  have trace : TraceRel y t.ioLog := by
    have empty := body.2.2.2.1.silent
    unfold TraceRel
    rw [empty,init.blank]
    exact ⟨rfl,rfl⟩
  exact .done ⟨t,Reached.initial init.init,fn,f,mem,a,v,⟨init,found,cc,params⟩,
    start,abi,trace,entry,body,anchor⟩

structure AnchoredTransfers (active : MSSAState → Post) : Prop where
  entry : ∀ t a v, Reached view l m r.base t → r.AnchoredFirst t a v →
    r.Fragment active t a v
  body : ∀ t a v, Reached view l m r.base t → active t a v → r.Fragment active t a v

variable {r} {active : MSSAState → Post}

theorem AnchoredTransfers.simulate (closed : r.AnchoredTransfers active) :
    LinuxCuts view l m r.base r.h.config r.fp r.W (intRegs r.x.regs) r.s.machine.view := by
  refine cuts (s := r.s) (x := r.x) r.valid r.layout r.ready (fun t a v => r.AnchoredFirst t a v ∨ active t a v)
    (r.firstAnchored.seq ?_) ?_
  · rintro a v ⟨t,path,entry⟩
    exact .done ⟨t,path,.inl entry⟩
  intro t a v path here σ plan i scope k
  have step : r.Fragment active t a v :=
    here.elim (closed.entry t a v path) (closed.body t a v path)
  refine step σ plan i scope fun b y block => k b y (block.seq ?_)
  rintro c z (done | ⟨u,edges,back⟩)
  · exact .done (.inl done)
  exact .done (.inr ⟨u,edges,.inr back⟩)

end Run

theorem anchoredBlocks (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (body : ∀ r : Run view l m, ∃ active, r.AnchoredTransfers active) : LinuxBlocks view l m := by
  apply LinuxCuts.toBlocks
  intro ω W e h launch base s x ready outputOpen image safe
  let r : Run view l m :=
    ⟨ω,W,e,h,launch,base,s,x,ok,eq,ready,outputOpen,image,safe⟩
  obtain ⟨active,closed⟩ := body r
  exact closed.simulate

end LambekX86Proof.Flat.Stitch

namespace LambekX86Proof
open LambekBackend Flat.Stitch

theorem checkFlatX86_sound_of_anchored {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (steps : ∀ l, flatLayout view m = some l →
      ∀ r : Run view l m, ∃ active, r.AnchoredTransfers active) : FlatSim view m :=
  checkFlatX86_sound_of_linuxBlocks ok fun l eq => anchoredBlocks ok eq (steps l eq)

end LambekX86Proof
