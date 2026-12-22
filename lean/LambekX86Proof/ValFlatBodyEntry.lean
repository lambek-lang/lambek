import LambekX86Proof.ValFlatBodySpace

/-! Entry to a user function. Keep the actual wrapper frame chosen by
the lowerer across the call. The continuation alone only describes what
happens *if* the wrapper can read a result word. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a b : IntRegs} {v y : V} {fn : MSSAFunc} {c : Context}
  {first top : Nat} {active : MSSAState → Post}

theorem Run.small (r : Run view l m) (f : FlatFunc) (mem : f ∈ l.funcs) :
    stackNeed f.native ≤ pageBytes :=
  (checkFlatX86_page r.valid r.layout mem).2

def WrapperPlan (fn : MSSAFunc) (g : NativeLower.Frame) : Prop :=
  NativeLower.frame .x86_64 {fn with shrinkWrap := {}, spillLayout := [], alloc := []}
    {results := fn.abi.sretBytes, resultAlign := NativeLower.slotAlignment .x86_64 fn.abi.rets,
     calls := true} true = .ok g

theorem Body.wrapperPlan (here : Body c first top a v b y)
    (start : NativeLower.startup .x86_64 fn c.fn.native.id = .ok c.fn.native) :
    ∃ g i j, WrapperPlan fn g ∧ c.fn.native.frame = g.spec ∧ g.link = true ∧
      b.rip = c.pcAt i ∧ b.gpr.get .rsp = reserved g (stackAt top 16) ∧
      AtCode c i j (suffix g fn.id) := by
  have link := Body.wrapperLink (c := c) start
  unfold NativeLower.startup at start
  obtain ⟨g,plan,more⟩ := bindResult start
  obtain ⟨init,addr,last⟩ := bindResult more
  have initEq : init = [.x (.leaDisp .r10 .rsp g.result)] := (Except.ok.inj addr).symm
  subst init
  have spec := congrArg NativeFunc.frame (Except.ok.inj last).symm
  change c.fn.native.frame = g.spec at spec
  have layout : c.fn.native.blocks =
      [⟨0, NativeLower.prologue .x86_64 g ++ suffix g fn.id⟩] := by
    rw [← Except.ok.inj last]
    simp only [suffix,List.append_assoc]
    rfl
  have on : g.link = true := by
    cases h : g.link with
    | true => rfl
    | false => simp [linked,layout,NativeLower.prologue,h,suffix] at link
  obtain ⟨greg,_,_,_,_,_,_,block,tail,rest,i,j,blocks,_,code,ip,span⟩ := here
  have same : NativeLower.prologue .x86_64 (entryFrame c.fn.native) =
      NativeLower.prologue .x86_64 g := by
    simp only [NativeLower.prologue,entryFrame,link,on,spec]
  rw [blocks] at layout
  rw [(List.cons.inj layout).1,same] at code
  cases List.append_cancel_left code
  refine ⟨g,i,j,plan,spec,on,ip,?_,span⟩
  rw [greg]
  simp only [entered,entryFrame,link,↓reduceIte,Table.get_set_self,reserved,spec]

namespace Run

def CheckedIndirect (r : Run view l m) (t : MSSAState) : Post := fun u z =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs) (user : FlatFunc),
    ∃ g off sp saved, r.Main fn t ∧ user ∈ l.funcs ∧ user.native.id = fn.id ∧
    NativeLower.startup .x86_64 fn f.native.id = .ok f.native ∧
    WrapperPlan fn g ∧ f.native.frame = g.spec ∧ g.link = true ∧
    PushSpace r.fp z (r.base + view.baseVaddr + view.textBytes.length) sp ∧
    8 ≤ fn.abi.sretBytes ∧ fn.abi.returnABI = .sret (.x86Gpr .r10) ∧
    (∃ rest, fn.abi.rets = .mem 0 .gpr :: rest) ∧
    u.rip = pc view r.base user.start ∧ u.gpr.get .rsp = sp ∧
    u.gpr.get .rbp = stackAt r.x.rsp 16 ∧
    sp + 8#64 = reserved g (stackAt r.x.rsp 16) ∧
    u.gpr.get .r10 = resultPtr g (stackAt r.x.rsp 16) ∧ TraceRel z t.ioLog ∧
    WrapperFrame (r.context f mem) r.x.frames r.x.rsp off sp saved z ∧
    ReturnCode (r.context f mem) g r.x.rsp off saved

theorem CheckedIndirect.forget (h : r.CheckedIndirect t a v) : r.Indirect t a v := by
  obtain ⟨fn,f,mem,user,g,off,sp,saved,main,dst,id,start,_,_,_,_,rest⟩ := h
  exact ⟨fn,f,mem,user,g,off,sp,saved,main,dst,id,start,rest⟩

theorem Fragment.checkedIndirect {fn : MSSAFunc} {f : FlatFunc} {mem : f ∈ l.funcs}
    {a : IntRegs} {v : V}
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (start : NativeLower.startup .x86_64 fn f.native.id = .ok f.native)
    (main : r.Main fn t)
    (size : 8 ≤ fn.abi.sretBytes) (abi : fn.abi.returnABI = .sret (.x86Gpr .r10))
    (rets : ∃ rest, fn.abi.rets = .mem 0 .gpr :: rest)
    (small : stackNeed f.native ≤ pageBytes) (path : Reached view l m r.base t)
    (trace : TraceRel y t.ioLog)
    (k : ∀ u z, r.CheckedIndirect t u z → r.block (r.resume active t) u z) :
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
    wrapperReturn ret link slot.aligned slot.low topEq⟩
  · rw [addrUser]; rfl
  · exact bp
  · unfold TraceRel
    rw [done.trace]
    exact trace

/-- Allow a stronger invariant at body cuts while using the original
startup and termination argument. -/
theorem preserved_of_entries
    (direct : ∀ t a v, Reached view l m r.base t → r.Direct t a v →
      r.Fragment active t a v)
    (indirect : ∀ t a v, Reached view l m r.base t → r.CheckedIndirect t a v →
      r.block (r.resume active t) a v)
    (body : ∀ t a v, Reached view l m r.base t → active t a v →
      t.expr ≠ .trap → r.Fragment active t a v)
    (running : ∀ t a v, active t a v → t.status = .running) :
    r.Preserved active := by
  rintro t a v path (first|here)
  · obtain ⟨fn,f,mem,u,z,found,cc,params,whereAt,abi,init,trace,entry,here⟩ := first
    have main : r.Main fn t := ⟨init,found,cc,params⟩
    have size := r.small f mem
    rcases abi with ⟨id,zero,reg,rets⟩ | ⟨start,bytes,sret,rets⟩
    · exact direct _ _ _ path ⟨fn,f,mem,u,z,main,id,whereAt,zero,reg,rets,trace,entry,here,
        here.reserve entry size⟩
    exact Fragment.checkedIndirect entry here start main bytes sret rets size path trace
      (fun b y => indirect t b y path)
  by_cases bad : t.expr = .trap
  · exact Fragment.trap path (running _ _ _ here) bad
  exact body _ _ _ path here bad

end Run
end LambekX86Proof.Flat.Stitch
