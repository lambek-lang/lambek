import LambekX86Proof.ValFlatTemplatesCtrlCall

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {g : NativeLower.Frame} {bp sp : U64} {id : FuncId} {top : Nat}

def wrapper (g : NativeLower.Frame) (id : FuncId) :=
  NativeLower.prologue .x86_64 g ++ [NativeInstr.x (.leaDisp .r10 .rsp g.result)] ++
    [NativeInstr.x (.callDirect id),.x (.loadMem .u64 .rax .rsp g.result)] ++
    NativeLower.epilogue .x86_64 g ++ NativeLower.retCode .x86_64

theorem startup_slice {main : MSSAFunc}
    (start : NativeLower.startup .x86_64 main c.fn.native.id = .ok c.fn.native)
    (placed : layoutFunc c.text c.fn.start c.fn.native = some c.fn) :
    ∃ g j, g.link = true ∧ c.fn.native.frame = g.spec ∧
      AtCode c c.fn.start j (wrapper g main.id) := by
  have valid := (Bool.and_eq_true_iff.mp
    ((checkFlatX86_checked c.valid c.placed).2.2 _ c.member)).1
  obtain ⟨g,link,frame,blocks⟩ := startupBody start valid
  have eq : c.fn.native.blocks = [⟨0,wrapper g main.id⟩] := by
    rw [blocks]
    simp only [wrapper,NativeLower.epilogue,link,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rfl
  have single : c.fn.labels = [(0,c.fn.start)] := by
    generalize he : c.fn.start = off at placed ⊢
    generalize hf : c.fn.native = fn at placed eq
    unfold layoutFunc at placed
    rw [eq] at placed
    simp only [List.forIn_cons,List.forIn_nil,bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at placed
    obtain ⟨_,_,⟨labels,rev,stop⟩,loop,_,guarded,last⟩ := placed
    obtain ⟨_,⟨⟨n,xs⟩,_,rfl⟩,finish⟩ := loop
    cases finish
    have entry : [(0,off+n)].lookup 0 = some off := by
      simp [guard] at guarded
      rw [guarded.2.1]; rfl
    rw [← last]
    exact congrArg (fun x => [(0,x)]) (Option.some.inj entry)
  obtain ⟨pos,n,xs,h,mem,sl,_⟩ := layoutBlock placed (by rw [eq]; exact .head _)
  rw [single] at mem
  have same := congrArg Prod.snd (List.mem_singleton.mp mem)
  change pos+n = c.fn.start at same
  rw [same] at sl
  simp only [blockCode,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,_,ts,map,_,rfl⟩ := h
  exact ⟨g,_,link,frame,ts.flatten,by rw [native,map]; rfl,sl,rfl⟩

def resultPtr (g : NativeLower.Frame) (bp : U64) :=
  reserved g bp + Bits.ofInt 64 (Int.ofNat g.result)

structure WrapperReturn (c : Context) (g : NativeLower.Frame) (bp saved : U64)
    (off : Nat) (a : IntRegs) (v : V) (w : UInt64) : Prop where
  code : Code c.view c.base c.fp v
  ip : a.rip = c.pcAt off
  bpEq : a.gpr.get .rbp = bp
  spEq : a.gpr.get .rsp = reserved g bp
  aligned : (resultPtr g bp).toNat % 8 = 0
  low : (resultPtr g bp).toNat < 2^47
  result : PointsTo v.kernel.space c.fp v.mem .read (resultPtr g bp).toNat (Bits.toBytes w.toBitVec)
  savedBP : PointsTo v.kernel.space c.fp v.mem .read bp.toNat saved.toBytes
  ret : ReturnSlot c.fp v (bp+8#64) (c.pcAt 63)

theorem startup_wrapper_block {old}
    (span : AtCode c i j (wrapper g id)) (link : g.link = true)
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (space : FrameSpace c g a v bp)
    (fn : c.layout.heap.codeAddrs.lookup id = some (origin c.view + dest))
    (low : (c.pcAt dest).toNat < 2^47)
    (slot : Slot c.fp (pushed g bp a.gpr v) sp old) (rsp : reserved g bp = sp + 8#64)
    (topEq : bp+8#64+8#64 = stackAt top 0)
    (main : ∀ (b : IntRegs) y off, b.rip = c.pcAt dest → b.gpr.get .rsp = sp →
      b.gpr.get .r10 = resultPtr g bp → ReturnSlot c.fp y sp (c.pcAt off) →
      (∀ a' v' w, WrapperReturn c g bp (a.gpr.get .rbp) off a' v' w →
        (∀ z : IntRegs, z.rip = c.pcAt 63 → z.gpr.get .rsp = stackAt top 0 →
          z.gpr.get .rax = w.toBitVec → Q z v') → c.wp Q a' v') →
      c.wp Q b y) : c.wp Q a v := by
  unfold wrapper at span
  obtain ⟨_,pre,ret⟩ := cut span
  obtain ⟨_,pre,leave⟩ := cut pre
  obtain ⟨_,pre,body⟩ := cut pre
  obtain ⟨_,enter,lea⟩ := cut pre
  obtain ⟨_,call,load⟩ := cut (xs := [.x (.callDirect id)])
    (ys := [.x (.loadMem .u64 .rax .rsp g.result)]) body
  obtain ⟨_,get,rfl⟩ := fixed load rfl rfl
  obtain ⟨_,addr,rfl⟩ := fixed lea rfl rfl
  have aligned := (space.room link).choose_spec.aligned
  have below := (space.room link).choose_spec.low
  refine prologue_block enter code ip space fun cy _ flags =>
    .compute (addr.fetch cy rfl c.ready rfl) fun _ _ _ _ _ => .leaBase ?_
  have apart : (pushed g bp a.gpr v).kernel.space.Apart := by
    simp only [pushed,link,↓reduceIte]; exact space.apart
  have r : (entered g bp a.gpr).get .rsp = reserved g bp := by
    simp [entered,link,Table.get_set_self]
  refine direct_call (rel := .func id) call (by rw [address,fn]; rfl) cy rfl low slot apart
    (r.trans rsp) fun back => main _ _ _ rfl rfl (congrArg (· + _) r) back ?_
  intro b y w done post
  refine sretLoad (result := w.toBitVec) (disp := Bits.ofInt 64 (Int.ofNat g.result))
    c.ready done.code get done.ip (congrArg (· + _) done.spEq)
    done.aligned done.low done.result ?_
  refine epilogue_block (bp := bp) (saved := a.gpr.get .rbp) leave done.code rfl
    (fun _ => ⟨done.bpEq,aligned,below,done.savedBP⟩) ?_
  simp only [link,↓reduceIte]
  obtain ⟨_,eq,sl,_⟩ := ret
  cases eq
  exact doRet c.ready (sl.fixed c.valid c.placed c.member).1 done.code rfl rfl done.ret
    (post _ rfl topEq rfl)

end Ctrl
end LambekX86Proof.Flat
