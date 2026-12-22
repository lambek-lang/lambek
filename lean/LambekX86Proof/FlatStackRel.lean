import LambekX86Proof.FlatStackRelRegs
import LambekX86Proof.RuntimeStack

namespace LambekX86Proof
open X86 X86.User X86.User.Linux LambekSpec LambekBackend LambekBackend.RegAlloc RuntimeWP

/-- Offsets in text are measured from the runtime entry, as in pc.
Offsets of statics are relative to the read-only segment. -/
structure ImageOffsets where
  text : List (FuncId × Nat)
  data : List (Nat × Nat)

structure AddressRel (view : ElfView) (imgBase : Nat) (layout : ImageOffsets)
    (h : RawHeap) : Prop where
  code : h.codeAddrs = layout.text.map fun (id,off) =>
    (id,imgBase + view.baseVaddr + (view.entryOff + off))
  bounds : ∀ id off, (id,off) ∈ layout.text → view.entryOff + off < view.textBytes.length
  statics : ∀ id l, h.staticLocs.lookup id = some l →
    ∃ b off file addr bs, layout.data.lookup id = some off ∧
      view.roRange = some (file,addr,bs) ∧ Live h l b ∧ b.isStatic = true ∧
      b.baseAddr = imgBase + addr + off ∧ off + b.size ≤ bs.length ∧
      BytesRel b.bytes ((bs.drop off).take b.size)
  complete : ∀ id off, layout.data.lookup id = some off → (h.staticLocs.lookup id).isSome

def TraceRel (v : V) (log : List UInt64) : Prop :=
  soloTraceOk v.trace = true ∧ output 1#64 v.trace = formatIoLog log

/-- A linked frame reserves the saved RBP above its rounded allocation.
A frameless leaf sees the return word at its unchanged RSP. -/
structure FrameRel (p : MSSAProg) (f : Footprint) (v : V) (h : RawHeap)
    (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (slots : MSSASlots)
    (entry a : IntRegs) (target : U64) : Prop where
  member : fn ∈ p.funcs
  point : pt ∈ liveness p.arch fn
  plan : NativeLower.frame p.arch fn (NativeLower.needs p.arch fn.classes (homes fn) {} fn.body)
    = .ok fr
  ret : ReturnSlot f v (entry.gpr.get .rsp) target
  callerAlign : ((entry.gpr.get .rsp).toNat + 8) % 16 = 0
  linked : fr.link = true →
    (a.gpr.get .rbp).toNat + 8 = (entry.gpr.get .rsp).toNat ∧
    PointsTo v.kernel.space f v.mem .read (a.gpr.get .rbp).toNat (entry.gpr.get .rbp).toBytes ∧
    (a.gpr.get .rsp).toNat % fr.spec.align = 0 ∧
    ∃ pad, pad ≤ fr.spec.align - 16 ∧
      (a.gpr.get .rsp).toNat + fr.spec.bytes + pad = (a.gpr.get .rbp).toNat
  leaf : fr.link = false → fr.spec.bytes = 0 ∧ a.gpr.get .rsp = entry.gpr.get .rsp ∧
    a.gpr.get .rbp = entry.gpr.get .rbp
  frame : Scratch f v (a.gpr.get .rsp).toNat ((a.gpr.get .rsp).toNat + fr.spec.bytes)
  saved : SavedRel f v fr (a.gpr.get .rsp).toNat (entry.set .rbp (a.gpr.get .rbp)) a
    (SW.savedAt fn.shrinkWrap pt)
  saveSlots : ∀ r off, fr.saved.lookup r = some off → off % 8 = 0 ∧ off + 8 ≤ fr.spec.bytes
  spills : SpillLayout fr
  spillSlots : ∀ i off : Nat, fr.spills[i]? = some off → off % 8 = 0 ∧ off + 8 ≤ fr.spec.bytes
  locals : ∀ k l padded, (k,l,padded) ∈ slots → ∃ off b,
    fr.stack.lookup k = some off ∧ Live h l b ∧ b.isStack = true ∧
    b.baseAddr = (a.gpr.get .rsp).toNat + off ∧ off + b.size ≤ fr.spec.bytes ∧
    padded = rawPaddedStackBytes b.size b.align

def suspended (h : RawHeap) (c : MSSAFrame) : MSSACore :=
  { heap := h, funcId := c.funcId, expr := c.nextExpr, regs := c.regs, joins := c.joins,
    loopTarget := c.loopTarget, stackSlots := c.stackSlots, nextAddr := 0 }

/-- The caller snapshot is related only at the names live through the
call. Its RIP is the return PC in the younger frame. -/
inductive CallersRel (p : MSSAProg) (f : Footprint) (v : V) (h : RawHeap) (root : U64) :
    List MSSAFrame → IntRegs → U64 → Prop
  | nil {entry} : CallersRel p f v h root [] entry root
  | cons {c : MSSAFrame} {cs} {entry : IntRegs} {ret caller parent target}
      {fn : MSSAFunc} {pt : Point} {fr}
      (id : fn.id = c.funcId) (cross : pt.cross = true)
      (frame : FrameRel p f v h fn pt fr c.stackSlots parent caller target)
      (regs : RegsRel f v caller (suspended h c) fn fr (caller.gpr.get .rsp).toNat pt.through)
      (link : caller.rip = ret)
      (sp : (entry.gpr.get .rsp).toNat + 8 = (caller.gpr.get .rsp).toNat)
      (keep : PreservesCallee caller entry)
      (tail : CallersRel p f v h root cs parent target) :
      CallersRel p f v h root (c::cs) entry ret

structure StackRel (p : MSSAProg) (f : Footprint) (v : V) (s : MSSACore)
    (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (a : IntRegs) (root : U64) : Prop where
  active : fn.id = s.funcId
  frames : ∃ entry ret, FrameRel p f v s.heap fn pt fr s.stackSlots entry a ret ∧
    CallersRel p f v s.heap root s.callStack entry ret
  used : s.stackUsed = (s.stackSlots.map (·.2.2)).sum +
    (s.callStack.map fun c => rawCallFrameOverhead .w64 + (c.stackSlots.map (·.2.2)).sum).sum
  complete : ∀ l b, Live s.heap l b → b.isStack = true →
    ∃ k n, (k,l,n) ∈ s.stackSlots ++ s.callStack.flatMap MSSAFrame.stackSlots

/-- Keep transient push space below the actual aligned frame. The emit
stub separately requires 40 bytes including CALL. -/
structure StackRoom (f : Footprint) (v : V) (h : RawHeap) (m : HeapMap) (sp : Nat) : Prop where
  low : sp ≤ taskSize
  headroom : 24 ≤ sp
  pushes : Scratch f v (sp-24) sp
  separate : ∀ l b, Live h l b → ∀ j, HeapMap.holds b (m l) j → j < sp-24 ∨ sp ≤ j

structure FlatStackRel (view : ElfView) (imgBase : Nat) (layout : ImageOffsets)
    (p : MSSAProg) (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (root : U64)
    (f : Footprint) (m : HeapMap) (s : MSSAState) (a : IntRegs) (v : V) : Prop where
  arch : p.arch = .x86_64
  code : Code view imgBase f v
  image : AddressRel view imgBase layout s.heap
  ready : HeapReady v
  apart : v.kernel.space.Apart
  spare : Spare f v
  heap : HeapRel f v s.heap m
  stack : StackRel p f v s.toMSSACore fn pt fr a root
  regs : RegsRel f v a s.toMSSACore fn fr (a.gpr.get .rsp).toNat pt.liveIn
  trace : TraceRel v s.ioLog
  room : StackRoom f v s.heap m (a.gpr.get .rsp).toNat

variable {v y : V} {a b : IntRegs} {f : Footprint} {m : HeapMap} {s : MSSAState}
  {p : MSSAProg} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {sp tmp ptr base len size align result : U64} {l top : Nat} {g : RawHeap}

theorem TraceRel.refused {log call} (r : TraceRel v log)
    (which : call = Sysno.mmap ∨ call = .munmap) (err : Refused 0 call v y result) :
    TraceRel y log := by
  unfold TraceRel
  rcases err.2.2 with eq | ⟨_, _, _, eq⟩
  · rw [eq]; exact r
  rw [eq]
  refine ⟨soloTraceOk_append r.1 ?_, ?_⟩
  · rcases which with rfl | rfl <;> rfl
  · rw [output, List.flatMap_append]
    exact (List.append_nil _).trans r.2

/-- At stub entry the call has pushed its return PC. The allocation
point describes the caller, with spills addressed from its original SP. -/
structure CallLive (p : MSSAProg) (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame)
    (s : MSSAState) (f : Footprint) (v : V) (a : IntRegs) (top : Nat) : Prop where
  alloc : checkAlloc p = true
  arch : p.arch = .x86_64
  member : fn ∈ p.funcs
  point : pt ∈ liveness p.arch fn
  cross : pt.cross = true
  regs : RegsRel f v a s.toMSSACore fn fr top pt.through
  trace : TraceRel v s.ioLog

/-- After argument setup and the hardware push, project the live-in
relation to the names that must survive the runtime call. -/
theorem FlatStackRel.call {view imgBase layout root target}
    (r : FlatStackRel view imgBase layout p fn pt fr root f m s a v)
    (ok : checkAlloc p = true) (cross : pt.cross = true)
    (keep : PreservesCallee a b) (caller : sp.toNat + 8 = (a.gpr.get .rsp).toNat) :
    CallLive p fn pt fr s f (storeAt v sp target) b (a.gpr.get .rsp).toNat ∧
    HeapRel f (storeAt v sp target) s.heap m ∧
    StackRoom f (storeAt v sp target) s.heap m (a.gpr.get .rsp).toNat := by
  obtain ⟨_, _, frame, _⟩ := r.stack.frames
  have through : RegsRel f v a s.toMSSACore fn fr (a.gpr.get .rsp).toNat pt.through := by
    intro x hx
    apply r.regs x
    unfold Point.liveIn unionLive
    by_cases mem : x ∈ pt.uses.eraseDups
    · exact List.mem_append_left _ mem
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simp [mem]⟩)
  refine ⟨⟨ok, r.arch, frame.member, frame.point, cross,
    alloc_call_abi ok r.arch frame.member frame.point cross through keep ?_, r.trace⟩,
    r.heap.scratch r.apart ?_, {r.room with pushes := r.room.pushes.changeMem _}⟩
  · intro i off _ w held
    exact held.store_outside (start := sp.toNat) (more := target.toBytes) r.apart
      (.inr (by rw [toBytes8]; omega))
  · intro k c hc j hj
    have := r.room.separate k c hc j hj
    rw [toBytes8]; omega

namespace CallLive

variable (live : CallLive p fn pt fr s f v a top)
include live

/-- Null free and invalid allocation both return without a syscall. -/
theorem unchanged (keep : PreservesCallee a b) :
    RegsRel f v b s.toMSSACore fn fr top pt.through :=
  alloc_call_abi live.alloc live.arch live.member live.point live.cross live.regs keep
    fun _ _ _ _ h => h

theorem rt_io_emit {x : UInt64} (caller : sp.toNat + 8 = top)
    (heap : HeapRel f v s.heap m)
    (sep : ∀ l c, Live s.heap l c → ∀ j, HeapMap.holds c (m l) j →
      j < sp.toNat - 32 ∨ sp.toNat ≤ j)
    (above : Above f v y sp.toNat) (below : Below f v y (sp.toNat-32))
    (keep : PreservesCallee a b) (io : IoFrame f v y)
    (trace : ∃ tr, soloTraceOk tr = true ∧ y.trace = v.trace ++ tr)
    (out : output 1#64 y.trace = output 1#64 v.trace ++ formatU64Decimal x) :
    RegsRel f y b s.toMSSACore fn fr top pt.through ∧
    HeapRel f y s.heap m ∧ TraceRel y (s.ioLog ++ [x]) := by
  refine ⟨alloc_call_abi live.alloc live.arch live.member live.point live.cross live.regs keep
    (fun _ _ _ _ h => above (by omega) h), heap.move ?_, ?_⟩
  · intro k c hc
    refine ⟨io.limits, io.vdso, fun _ _ => by rw [io.pages], ?_⟩
    intro kind addr bs cov held
    by_cases high : sp.toNat ≤ addr
    · exact above high held
    by_cases empty : bs = []
    · rw [empty]; exact .nil
    have := List.length_pos_iff.mpr empty
    apply below _ held
    apply Classical.byContradiction
    intro bad
    have h := sep k c hc _ (cov (sp.toNat-32-addr) (by omega))
    omega
  · obtain ⟨_, ok, eq⟩ := trace
    exact ⟨by rw [eq]; exact soloTraceOk_append live.trace.1 ok, by
      rw [out, live.trace.2, formatIoLog_append]
      simp [formatIoLog]⟩

theorem rt_free_cell (heap : HeapRel f v s.heap m) (step : s.heap.freeBlock l = some g)
    (entry : m l = some (base,len))
    (sep : ∀ i off : Nat, fr.spills[i]? = some off → Outside base len (top+off) 8)
    (keep : PreservesCallee a b) (post : MemoryPost 0 v y)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result) :
    RegsRel f y b s.toMSSACore fn fr top pt.through ∧
    HeapRel f y g (m.put l none) ∧ TraceRel y s.ioLog := by
  refine ⟨alloc_call_abi live.alloc live.arch live.member live.point live.cross live.regs keep
    (fun i off eq w h => unmapFrame post out h (by rw [toBytes8]; exact sep i off eq)),
    heap.free step entry post out, ?_⟩
  rcases out with ok | err
  · unfold TraceRel; rw [ok.2.1]; exact live.trace
  exact live.trace.refused (.inr rfl) err

private theorem pushAlign (room : tmp.toNat+16 = top) (stack : StackRoom f v s.heap m top)
    (heap : HeapRel f v s.heap m) (apart : v.kernel.space.Apart) (align : U64) :
    HeapRel f (storeAt v tmp align) s.heap m ∧
    RegsRel f (storeAt v tmp align) a s.toMSSACore fn fr top pt.through := by
  refine ⟨heap.scratch apart ?_, ?_⟩
  · intro k c hc j hj
    have := stack.separate k c hc j hj
    rw [toBytes8]; omega
  · exact alloc_call_abi live.alloc live.arch live.member live.point live.cross live.regs
      (.refl _) fun _ _ _ _ held => held.store_outside (start := tmp.toNat)
        (more := align.toBytes) apart (.inr (by rw [toBytes8]; omega))

theorem rt_alloc_aligned (room : tmp.toNat+16 = top) (stack : StackRoom f v s.heap m top)
    (heap : HeapRel f v s.heap m) (apart : v.kernel.space.Apart)
    (step : s.heap.allocBlock .w64 ptr.toNat size.toNat align.toNat false = some (l,g))
    (alloc : Allocation f (storeAt v tmp align) y ptr base len size align)
    (keep : PreservesCallee a b) (mapped : Mapped (storeAt v tmp align) y ptr base len) :
    RegsRel f y b s.toMSSACore fn fr top pt.through ∧
    HeapRel f y g (m.put l (some (base,len))) ∧ TraceRel y s.ioLog := by
  obtain ⟨pushed, regs⟩ := live.pushAlign room stack heap apart align
  exact ⟨alloc_call_abi live.alloc live.arch live.member live.point live.cross regs keep
    (fun _ _ _ _ h => (alloc.frame h).2), pushed.alloc step alloc mapped,
    by unfold TraceRel; rw [alloc.silent]; exact live.trace⟩

theorem rt_alloc_refused (room : tmp.toNat+16 = top) (stack : StackRoom f v s.heap m top)
    (heap : HeapRel f v s.heap m) (apart : v.kernel.space.Apart)
    (post : MemoryPost 0 (storeAt v tmp align) y)
    (err : Refused 0 .mmap (storeAt v tmp align) y result) (keep : PreservesCallee a b) :
    RegsRel f y b s.toMSSACore fn fr top pt.through ∧
    HeapRel f y s.heap m ∧ TraceRel y s.ioLog := by
  obtain ⟨pushed, regs⟩ := live.pushAlign room stack heap apart align
  have trace : TraceRel (storeAt v tmp align) s.ioLog := live.trace
  exact ⟨alloc_call_abi live.alloc live.arch live.member live.point live.cross regs keep
    (fun _ _ _ _ h => mapFrame (len := 0#64) post (.inr err) h), pushed.refused post err,
    trace.refused (.inl rfl) err⟩

end CallLive

/-- No register postcondition exists on the nonreturning exit path. -/
theorem TraceRel.rt_exit {view imgBase e h A launch} {ω : Type} {W : World interface ω}
    {goal : TraceSpec interface} {log} (trace : TraceRel v log)
    (ready : ReadyHost e h A launch W) (bytes : ExitCode view)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase 318)
    (post : ObsTraceMatches (log.map LambekSpec.Passes.ObsEvent.io) v.trace →
      goal.post v.trace (.exited ((a.gpr.get .rdi).slice 0 8))) (Q : Post) :
    Block h.config f W goal Q a v :=
  RuntimeWP.rt_exit ready bytes code rip (post ((obsTraceMatches_io _ _).mpr trace)) Q

end LambekX86Proof
