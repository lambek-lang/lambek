import LambekX86Proof.ValFlatAnchoredLower
import LambekX86Proof.ValFlatBodyPrologue
import LambekX86Proof.ValFlatStackGuardGrow

/-! Preserve the stack guard across the startup call and retain the actual
user prologue span for both forms of the entry ABI. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a b : IntRegs} {v y : V} {c : Context}
  {first top : Nat} {active : MSSAState → Post}

theorem CallResult.guard {sp ret}
    (call : CallResult c first top v sp ret y)
    (guarded : StackGuard v) (heap : HeapReady v) : StackGuard y := by
  obtain ⟨z,path,rfl⟩ := call.written
  rcases path with rfl | grew
  · exact guarded.store _ _
  exact (guarded.grow heap grew).store _ _

theorem runAnchoredPrologue (c : Context)
    (room : PushSpace c.fp v (c.base + c.view.baseVaddr + c.view.textBytes.length)
      (a.gpr.get .rsp)) (apart : v.kernel.space.Apart)
    (guarded : StackGuard v) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt c.fn.start) :
    c.wp (fun b y => StackGuard y ∧ Anchored c b ∧ ∃ bp, Prologue c a v bp b y) a v := by
  obtain ⟨bp,addr,align,above,slot⟩ := room
  have up : a.gpr.get .rsp = bp + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · exact addr.symm
    change bp.toNat + 8 < 2^64
    rw [addr]
    exact (a.gpr.get .rsp).isLt
  let g := entryFrame c.fn.native
  have space : FrameSpace c g a v bp :=
    ⟨fun _ => slot,fun _ => above,fun _ => up,apart⟩
  obtain ⟨block,tail,rest,i,j,blocks,id,body,start,more⟩ := entryPrologue c g rfl rfl
  refine prologue_block start code ip space fun cy held flags => .done ?_
  refine ⟨?_,⟨i,start,rfl⟩,bp,addr,align,above,rfl,rfl,held,cy,block,tail,rest,i,j,blocks,id,body,rfl,more⟩

  change StackGuard (pushed g bp a.gpr v)
  unfold pushed
  split
  · exact guarded.store _ _
  exact guarded

namespace Run

/-- Keep the call's memory transition so static bytes and the syscall
filter can be transported from the original loaded stack. -/
def StartupCall (r : Run view l m) (t : MSSAState) : Post := fun u z =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ a v b y off,
    r.Main fn t ∧ NativeLower.startup .x86_64 fn f.native.id = .ok f.native ∧
    MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
    Body (r.context f mem) r.x.frames r.x.rsp a v b y ∧
    (u.gpr.get .rsp).toNat + 8 = (b.gpr.get .rsp).toNat ∧
    CallResult (r.context f mem) r.x.frames r.x.rsp y (u.gpr.get .rsp) (pc view r.base off) z

theorem Fragment.guardedIndirect {fn : MSSAFunc} {f : FlatFunc} {mem : f ∈ l.funcs}
    {a : IntRegs} {v : V}
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (start : NativeLower.startup .x86_64 fn f.native.id = .ok f.native)
    (main : r.Main fn t)
    (size : 8 ≤ fn.abi.sretBytes) (abi : fn.abi.returnABI = .sret (.x86Gpr .r10))
    (rets : ∃ rest, fn.abi.rets = .mem 0 .gpr :: rest)
    (small : stackNeed f.native ≤ pageBytes) (path : Reached view l m r.base t)
    (trace : TraceRel y t.ioLog)
    (k : ∀ u z, r.CheckedIndirect t u z → r.StartupCall t u z → StackGuard z →
       r.block (r.resume active t) u z) :
    r.Fragment active t b y := by
  let c := r.context f mem
  let img : ImageOffsets := ⟨textOffsets m l,[]⟩
  have stack := here.2.2.2.1
  have linked := functionTarget c (img := img) (fn := fn) stack.code
    (List.mem_of_find?_eq_some main.found) rfl
  obtain ⟨dest,whereAt,addrFn⟩ := linked.placed
  have low := linked.low _ whereAt
  obtain ⟨user,member,eq⟩ := List.mem_map.mp whereAt
  obtain ⟨id,addrUser⟩ := Prod.mk.inj eq
  have bp := (here.wrapperBase entry small (Body.wrapperLink (c := c) start)).1
  obtain ⟨g,i,j,plan,specEq,link,ip,spEq,span⟩ := here.wrapperPlan start
  let sp := Bits.ofNat 64 ((b.gpr.get .rsp).toNat-8)
  obtain ⟨offset,probe,above⟩ := here.slotBelow entry small (d := 8) (by decide)
  have rsp : b.gpr.get .rsp = sp + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · exact offset.symm
    · change sp.toNat + 8 < 2^64
      rw [offset]
      exact (b.gpr.get .rsp).isLt
  obtain ⟨_,slot⟩ := stack.slot 16 here.2.2.2.2.2.1 (by decide)
  have topEq : stackAt r.x.rsp 16+8#64+8#64 = stackAt r.x.rsp 0 := by
    rw [stack.up 8 (by decide),stack.up 0 (by decide)]
  let post : NativeLower.Code := [.x (.loadMem .u64 .rax .rsp g.result)] ++
    NativeLower.epilogue .x86_64 g ++ NativeLower.retCode .x86_64
  have codeEq : suffix g fn.id = [.x (.leaDisp .r10 .rsp g.result)] ++
      ([.x (.callDirect fn.id)] ++ post) := by
    simp only [suffix,post,List.append_assoc,List.cons_append,List.nil_append]
  rw [codeEq] at span
  obtain ⟨mid,lea,more⟩ := cut (c := c) (i := i) (j := j) span
  obtain ⟨off,call,ret⟩ := cut (c := c) (i := mid) (j := j) more
  obtain ⟨_,addr,rfl⟩ := fixed lea rfl rfl
  refine LinuxAttempt.ofStep (.compute (addr.fetch stack.code ip c.ready rfl) fun _ _ _ _ _ =>
    .leaBase (.step (directCall (c := c) (dest := dest) (rel := .func fn.id)
      call (by rw [address,addrFn]; rfl) stack.code rfl low (StackPages.loaded stack)
      probe above rsp (path.abort trace) ?_) (fun _ _ block => block)))
  intro z done
  refine k _ z ⟨fn,f,mem,user,g,off,sp,a.gpr.get .rbp,main,List.mem_of_mem_take member,
    id,start,plan,specEq,link,
    here.pushSpace entry small (Body.wrapperLink (c := c) start) offset done,size,abi,rets,?_,rfl,?_,rsp.symm.trans spEq,congrArg (· + _) spEq,?_,
    here.wrapperFrame entry start small offset done,
    wrapperReturn ret link slot.aligned slot.low topEq⟩ ⟨fn,f,mem,a,v,b,y,off,main,start,entry,here,offset,done⟩ ?_
  · rw [addrUser]; rfl
  · exact bp
  · unfold TraceRel
    rw [done.trace]
    exact trace

  · exact done.guard here.stackGuard stack.heap


/-- Use a common cursor at the first user instruction after either prologue.
The wrapper case retains the plan which fixes the address of the buffer. -/
def UserStart (r : Run view l m) (t : MSSAState) : Post := fun b y =>
  StackGuard y ∧ TraceRel y t.ioLog ∧
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs),
    r.Main fn t ∧ f.native.id = fn.id ∧ Anchored (r.context f mem) b ∧
    ∃ a v bp, Prologue (r.context f mem) a v bp b y ∧
      ((MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
        Body (r.context f mem) r.x.frames r.x.rsp a v b y ∧ bp = stackAt r.x.rsp 16 ∧
        fn.abi.returnABI = .direct ∧ fn.abi.sretBytes = 0 ∧
        ∃ cl rest, fn.abi.rets = .reg (.x86Gpr .rax) cl :: rest) ∨
       (r.CheckedIndirect t a v ∧ r.StartupCall t a v ∧ a.rip = pc view r.base f.start ∧ StackGuard v))

theorem AnchoredFirst.user (path : Reached view l m r.base t) (first : r.AnchoredFirst t b y)
    (tail : ∀ u z, r.UserStart t u z → r.Fragment active t u z) : r.Fragment active t b y := by
  obtain ⟨fn,f,mem,a,v,main,_,entryABI,trace,entry,here,anchor⟩ := first
  rcases entryABI with ⟨id,zero,reg,rets⟩|⟨start,size,abi,rets⟩
  · have hit := List.find?_some main.found
    have owner : fn.id = m.main := eq_of_beq hit
    refine tail b y ⟨here.stackGuard,trace,fn,f,mem,main,id.trans owner.symm,anchor,
      a,v,stackAt r.x.rsp 16,?_,.inl ⟨entry,here,rfl,reg,zero,rets⟩⟩
    obtain ⟨regs,push,held,stack,_,room,_,cursor⟩ := here
    have enough : 16 ≤ r.x.rsp := Nat.le_trans (Nat.le_add_left _ _) room
    have align := stack.aligned
    refine ⟨?_,?_,?_,regs,push,held,stack.code,cursor⟩
    · rw [entry.2.1,stack.addr,stack.addr]; omega
    · rw [stack.addr]; omega
    · apply Nat.le_trans stack.after
      have := stack.before
      rw [stack.addr]
      omega
  refine Fragment.guardedIndirect entry here start main size abi rets (r.small f mem)
    path trace ?_
  intro u z checked call guarded
  have keep := checked
  obtain ⟨g,_,_,user,_,_,_,_,userMain,dst,id,_,_,_,_,room,_,_,_,ip,sp,_,_,_,log,
    frame,_⟩ := checked
  rw [← sp] at room
  refine (LinuxBlock.ofBlock (runAnchoredPrologue (r.context user dst) (a := u) room
    frame.reservation.pages.apart guarded frame.code ip)).seq ?_
  rintro d w ⟨guarded',atUser,bp,prol⟩
  refine .step (tail d w ⟨guarded',?_,g,user,dst,userMain,id,atUser,u,z,bp,prol,
    .inr ⟨keep,call,ip,guarded⟩⟩) (fun _ _ block => block)
  unfold TraceRel
  rw [prol.trace]
  exact log

end Run
end LambekX86Proof.Flat.Stitch
