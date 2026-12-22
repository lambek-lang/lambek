import LambekX86Proof.ValFlatPreserveWrapper

/-! Enter the main function at a checked native site. The direct path has
already executed the prologue. The indirect path has executed the wrapper
CALL and still owes the main prologue. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {active : MSSAState → Post} {b : IntRegs} {y : V}

namespace Run
variable (r)

structure Main (fn : MSSAFunc) (t : MSSAState) : Prop extends r.MainState fn t where
  found : m.funcs.find? (·.id == m.main) = some fn
  cc : fn.cc ≠ .bare
  params : fn.params = []

def Direct (t : MSSAState) : Post := fun b y =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ a v,
    r.Main fn t ∧ f.native.id = m.main ∧ f.start = l.mainOff ∧
    fn.abi.sretBytes = 0 ∧ fn.abi.returnABI = .direct ∧
    (∃ cl rest, fn.abi.rets = .reg (.x86Gpr .rax) cl :: rest) ∧
    TraceRel y t.ioLog ∧ MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
    Body (r.context f mem) r.x.frames r.x.rsp a v b y ∧
    Reservation r.fp y r.x.frames r.x.rsp ((b.gpr.get .rsp).toNat-headroom)

def Indirect (t : MSSAState) : Post := fun u z =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs) (user : FlatFunc),
    ∃ g off sp saved, r.Main fn t ∧ user ∈ l.funcs ∧ user.native.id = fn.id ∧
    NativeLower.startup .x86_64 fn f.native.id = .ok f.native ∧
    8 ≤ fn.abi.sretBytes ∧ fn.abi.returnABI = .sret (.x86Gpr .r10) ∧
    (∃ rest, fn.abi.rets = .mem 0 .gpr :: rest) ∧
    u.rip = pc view r.base user.start ∧ u.gpr.get .rsp = sp ∧
    u.gpr.get .rbp = stackAt r.x.rsp 16 ∧
    sp + 8#64 = reserved g (stackAt r.x.rsp 16) ∧
    u.gpr.get .r10 = resultPtr g (stackAt r.x.rsp 16) ∧ TraceRel z t.ioLog ∧
    WrapperFrame (r.context f mem) r.x.frames r.x.rsp off sp saved z ∧
    ReturnCode (r.context f mem) g r.x.rsp off saved

variable {r}

/-- Keep the physical RBP and the exact stack adjustment. Both are needed
when returning from the user's function to the wrapper. -/
theorem Fragment.indirect {fn : MSSAFunc} {f : FlatFunc} {mem : f ∈ l.funcs}
    {a : IntRegs} {v : V}
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (start : NativeLower.startup .x86_64 fn f.native.id = .ok f.native)
    (main : r.Main fn t)
    (size : 8 ≤ fn.abi.sretBytes) (abi : fn.abi.returnABI = .sret (.x86Gpr .r10))
    (rets : ∃ rest, fn.abi.rets = .mem 0 .gpr :: rest)
    (small : stackNeed f.native ≤ pageBytes) (path : Reached view l m r.base t)
    (trace : TraceRel y t.ioLog)
    (k : ∀ u z, r.Indirect t u z → r.block (r.resume active t) u z) :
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
  obtain ⟨g,i,j,link,ip,spEq,span⟩ := here.wrapperCode start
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
    id,start,size,abi,rets,?_,rfl,?_,rsp.symm.trans spEq,congrArg (· + _) spEq,?_,
    here.wrapperFrame entry start small offset done,
    wrapperReturn ret link slot.aligned slot.low topEq⟩
  · rw [addrUser]; rfl
  · exact bp
  · unfold TraceRel
    rw [done.trace]
    exact trace

theorem Fragment.first (path : Reached view l m r.base t) (cut : r.First t b y)
    (small : ∀ f ∈ l.funcs, f.start = l.mainOff → stackNeed f.native ≤ pageBytes)
    (direct : r.Direct t b y → r.Fragment active t b y)
    (indirect : ∀ u z, r.Indirect t u z → r.block (r.resume active t) u z) :
    r.Fragment active t b y := by
  obtain ⟨fn,f,mem,a,v,found,cc,params,whereAt,abi,init,trace,entry,here⟩ := cut
  have main : r.Main fn t := ⟨init,found,cc,params⟩
  have size := small f mem whereAt
  rcases abi with ⟨id,zero,reg,rets⟩ | ⟨start,bytes,sret,rets⟩
  · exact direct ⟨fn,f,mem,a,v,main,id,whereAt,zero,reg,rets,trace,entry,here,
      here.reserve entry size⟩
  exact Fragment.indirect entry here start main bytes sret rets size path trace indirect

end Run
end LambekX86Proof.Flat.Stitch
