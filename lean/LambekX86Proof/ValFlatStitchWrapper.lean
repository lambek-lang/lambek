import LambekX86Proof.ValFlatStitchPending

/-! The indirect-result startup wrapper is entered after its prologue.
Its LEA does not probe the reservation. Its CALL may grow the stack. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {c : Context} {first top : Nat} {a b : IntRegs} {v y : V}
  {main : MSSAFunc} {g : NativeLower.Frame} {i j dest : Nat} {Q : Post}

def suffix (g : NativeLower.Frame) (id : Nat) : NativeLower.Code :=
  [.x (.leaDisp .r10 .rsp g.result)] ++
    [.x (.callDirect id),.x (.loadMem .u64 .rax .rsp g.result)] ++
    NativeLower.epilogue .x86_64 g ++ NativeLower.retCode .x86_64

theorem Body.wrapperCode (here : Body c first top a v b y)
    (start : NativeLower.startup .x86_64 main c.fn.native.id = .ok c.fn.native) :
    ∃ g i j, g.link = true ∧ b.rip = c.pcAt i ∧
      b.gpr.get .rsp = reserved g (stackAt top 16) ∧ AtCode c i j (suffix g main.id) := by
  obtain ⟨greg,_,_,_,_,_,_,block,tail,rest,i,j,blocks,_,code,ip,span⟩ := here
  have valid := (Bool.and_eq_true_iff.mp
    ((checkFlatX86_checked c.valid c.placed).2.2 _ c.member)).1
  obtain ⟨g,on,spec,layout⟩ := startupBody start valid
  have link : linked c.fn.native = true := by
    simp only [frameOK,Bool.and_eq_true,Bool.or_eq_true] at valid
    rcases valid.2 with hit|bad
    · exact hit
    simp [layout,calls,NativeLower.intel] at bad
  rw [blocks] at layout
  have head := (List.cons.inj layout).1
  have same : NativeLower.prologue .x86_64 (entryFrame c.fn.native) =
      NativeLower.prologue .x86_64 g := by
    simp only [NativeLower.prologue,entryFrame,link,on,spec]
  have wrapperEq : block.code = NativeLower.prologue .x86_64 g ++ suffix g main.id := by
    rw [head]
    simp only [suffix,NativeLower.epilogue,on,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      List.append_assoc]
    rfl
  rw [wrapperEq,same] at code
  cases List.append_cancel_left code
  refine ⟨g,i,j,on,ip,?_,span⟩
  rw [greg]
  simp only [entered,entryFrame,link,↓reduceIte,Table.get_set_self,reserved,spec]

def ReturnCode (c : Context) (g : NativeLower.Frame) (top off : Nat) (saved : U64) :=
  ∀ (u : IntRegs) z w, WrapperReturn c g (stackAt top 16) saved off u z w →
    ∀ P : Post, (∀ t : IntRegs, t.rip = c.pcAt 63 → t.gpr.get .rsp = stackAt top 0 →
      t.gpr.get .rax = w.toBitVec → P t z) → c.wp P u z

theorem wrapperReturn {off : Nat} {saved : U64}
    (span : AtCode c off j ([.x (.loadMem .u64 .rax .rsp g.result)] ++
      NativeLower.epilogue .x86_64 g ++ NativeLower.retCode .x86_64))
    (link : g.link = true) (aligned : (stackAt top 16).toNat % 8 = 0)
    (low : (stackAt top 16).toNat < 2^47)
    (topEq : stackAt top 16+8#64+8#64 = stackAt top 0) : ReturnCode c g top off saved := by
  obtain ⟨_,pre,ret⟩ := cut span
  obtain ⟨_,load,leave⟩ := cut pre
  obtain ⟨_,get,rfl⟩ := fixed load rfl rfl
  intro u z w done P post
  refine sretLoad (result := w.toBitVec) (disp := Bits.ofInt 64 (Int.ofNat g.result))
    c.ready done.code get done.ip (congrArg (· + _) done.spEq)
    done.aligned done.low done.result ?_
  refine epilogue_block (bp := stackAt top 16) (saved := saved) leave done.code rfl
    (fun _ => ⟨done.bpEq,aligned,low,done.savedBP⟩) ?_
  simp only [link,↓reduceIte]
  obtain ⟨_,eq,sl,_⟩ := ret
  cases eq
  exact doRet c.ready (sl.fixed c.valid c.placed c.member).1 done.code rfl rfl done.ret
    (post _ rfl topEq rfl)

theorem wrapperCall (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y)
    (start : NativeLower.startup .x86_64 main c.fn.native.id = .ok c.fn.native)
    (small : stackNeed c.fn.native ≤ pageBytes)
    (fn : c.layout.heap.codeAddrs.lookup main.id = some (origin c.view + dest))
    (low : (c.pcAt dest).toNat < 2^47)
    (abort : c.goal.post y.trace (.killed SIGSEGV))
    (k : ∀ g off sp (u : IntRegs) z, u.rip = c.pcAt dest → u.gpr.get .rsp = sp →
      sp.toNat + 8 = (b.gpr.get .rsp).toNat →
      u.gpr.get .r10 = resultPtr g (stackAt top 16) →
      CallResult c first top y sp (c.pcAt off) z →
      ReturnCode c g top off (a.gpr.get .rbp) →
      LinuxBlock c.host.config c.fp c.world c.goal Q u z) :
    LinuxAttempt c.host.config c.fp c.world c.goal b y
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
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
  have stack := here.2.2.2.1
  obtain ⟨_,slot⟩ := stack.slot 16 here.2.2.2.2.2.1 (by decide)
  have topEq : stackAt top 16+8#64+8#64 = stackAt top 0 := by
    rw [stack.up 8 (by decide),stack.up 0 (by decide)]
  let post : NativeLower.Code := [.x (.loadMem .u64 .rax .rsp g.result)] ++
    NativeLower.epilogue .x86_64 g ++ NativeLower.retCode .x86_64
  have codeEq : suffix g main.id = [.x (.leaDisp .r10 .rsp g.result)] ++
      ([.x (.callDirect main.id)] ++ post) := by
    simp only [suffix,post,List.append_assoc,List.cons_append,List.nil_append]
  rw [codeEq] at span
  obtain ⟨mid,lea,more⟩ := cut (c := c) (i := i) (j := j) span
  obtain ⟨off,call,ret⟩ := cut (c := c) (i := mid) (j := j) more
  obtain ⟨_,addr,rfl⟩ := fixed lea rfl rfl
  refine LinuxAttempt.ofStep (.compute (addr.fetch stack.code ip c.ready rfl) fun _ _ _ _ _ =>
    .leaBase (.step (directCall (c := c) (dest := dest) (rel := .func main.id)
      call (by rw [address,fn]; rfl) stack.code rfl low (StackPages.loaded stack)
      probe above rsp abort ?_) (fun _ _ block => block)))
  intro z done
  exact k g off sp _ z rfl rfl offset (congrArg (· + _) spEq) done
    (wrapperReturn ret link slot.aligned slot.low topEq)

end LambekX86Proof.Flat.Stitch
