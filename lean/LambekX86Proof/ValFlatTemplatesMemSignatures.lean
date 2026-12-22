import LambekX86Proof.ValFlatTemplatesMem

namespace LambekX86Proof.Flat
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem

/-! Public template signatures, checked against Lean's elaborated types. -/

/--
info: LambekX86Proof.Flat.Mem.load {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x y : UInt64}
  {xs : NativeLower.Code} {r : X86Reg} {w : IntWidth} {m : HeapMap} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) {limit d : Nat} {ro dep : Bool} {info : AccessInfo}
  (arch : c.arch = ArchId.x86_64) (src : Sources view l base s a c mode)
  (lower : NativeLower.access c false mode (NativeReg.x86Gpr r) w = Except.ok xs) (win : Window view p l f i j xs)
  (heap : HeapRel fp v s.heap m) (index : Indexed s.heap) (address : evalAddr s mode = some x)
  (legal : Legal w x.toBitVec) (ok : s.load w x = some y)
  (k :
    ∀ (t : IntRegs),
      t.rip = pc view base j →
        Kept a t →
          stepMSSAInstr { prog := p, stackLimit := limit } s (MSSAInstr.load w mode d ro dep info) =
              some (s.put d (RawVal.word y), []) →
            Block h.config fp W goal Q (t.set (reg r) y.toBitVec) v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.load

/--
info: LambekX86Proof.Flat.Mem.store {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x y : UInt64}
  {xs : NativeLower.Code} {r : X86Reg} {w : IntWidth} {m : HeapMap} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) {limit d loc off : Nat} {info : AccessInfo} {g : RawHeap}
  (arch : c.arch = ArchId.x86_64) (src : Sources view l base s a c mode)
  (lower : NativeLower.access c true mode (NativeReg.x86Gpr r) w = Except.ok xs) (win : Window view p l f i j xs)
  (heap : HeapRel fp v s.heap m) (index : Indexed s.heap) (apart : v.kernel.space.Apart)
  (address : evalAddr s mode = some x) (legal : Legal w x.toBitVec)
  (ptr : resolvePtr s.heap x = some (RawVal.ptr loc off)) (val : s.word d = some y)
  (rd : a.gpr.get (reg r) = y.toBitVec) (safe : reg r ≠ Gpr.r10 ∧ reg r ≠ Gpr.r11)
  (ok : s.heap.writeBytes loc off (encodeWidth w y) = some g)
  (k :
    ∀ (t : IntRegs) (z : V),
      t.rip = pc view base j →
        Kept a t →
          stepMSSAInstr { prog := p, stackLimit := limit } s (MSSAInstr.store w mode d info) =
              some
                ({ heap := g, funcId := s.funcId, expr := s.expr, regs := s.regs, joins := s.joins,
                    loopTarget := s.loopTarget, stackSlots := s.stackSlots, callStack := s.callStack,
                    stackUsed := s.stackUsed, nextAddr := s.nextAddr, status := s.status, caps := s.caps,
                    choices := s.choices, attempts := s.attempts },
                  []) →
            z = written v w x.toBitVec y.toBitVec → HeapRel fp z g m → Block h.config fp W goal Q t z) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.store

/--
info: LambekX86Proof.Flat.Mem.stackAlloc {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j n : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {m : HeapMap} {k d al off : Nat} {state : MSSAState} {fn : MSSAFunc}
  {pt : Point} {fr : NativeLower.Frame} {img : ImageOffsets} {root : U64} {limit : Nat} {r : X86Reg} {next : MSSAExpr}
  (ready : ReadyHost e h Allocator.any launch W) (rel : FlatStackRel view base img p fn pt fr root fp m state a v)
  (rip : a.rip = pc view base i) (path : Inside (MSSAExpr.step (MSSAInstr.stackAlloc k n al d) next) fn.body)
  (slot : List.lookup k fr.stack = some off)
  (win : Window view p l f i j [NativeInstr.x (PhysInstr.leaDisp r X86Reg.rsp ↑off)]) (link : fr.link = true)
  (power : fr.spec.align.isPowerOfTwo) (le : al ≤ fr.spec.align) (slotAlign : off % al = 0)
  (size : off + n ≤ fr.spec.bytes) (idx : Indexed state.heap) (fresh : state.heap.getBlock state.heap.nextLoc = none)
  (unused : List.lookup k state.stackSlots = none) (space : state.stackUsed + rawPaddedStackBytes n al ≤ limit)
  (sep :
    ∀ (l : LambekSpec.Loc) (b : AllocBlock),
      Live state.heap l b →
        ∀ (j : Nat),
          HeapMap.holds b (m l) j →
            j < Bits.toNat (a.gpr.get Gpr.rsp) + off ∨ Bits.toNat (a.gpr.get Gpr.rsp) + off + n ≤ j)
  (vacant :
    ∀ (l : LambekSpec.Loc) (b : AllocBlock),
      Live state.heap l b →
        Bits.toNat (a.gpr.get Gpr.rsp) + off + n ≤ b.baseAddr ∨
          b.baseAddr + b.size ≤ Bits.toNat (a.gpr.get Gpr.rsp) + off)
  (cont :
    have pos := Bits.toNat (a.gpr.get Gpr.rsp) + off;
    ∀ (g : RawHeap),
      List.lookup k fr.stack = some off →
        have t := pushed state.toMSSACore k n al d pos g;
        stepMSSAInstr { prog := p, stackLimit := limit } (Mem.choose state.toMSSACore { allocAddr := some pos })
              (MSSAInstr.stackAlloc k n al d) =
            some (t, []) →
          HeapRel fp v g m →
            ValRel g (RawVal.ptr state.heap.nextLoc 0) (Bits.ofNat 64 pos) →
              (∀ (i : LambekSpec.Loc) (b : AllocBlock), Live state.heap i b → Live g i b) →
                Block h.config fp W goal Q
                  (have __src := a.set (reg r) (Bits.ofNat 64 pos);
                  { gpr := __src.gpr, rip := pc view base j, flags := __src.flags })
                  v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.stackAlloc

/--
info: LambekX86Proof.Flat.Mem.stackAllocChecked {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host}
  {launch : Launch} {goal : TraceSpec interface} {Q : Post} {state : MSSAState} {fn : MSSAFunc} {pt : Point}
  {fr : NativeLower.Frame} {img : ImageOffsets} {root : U64} {limit : Nat} {r : X86Reg} {m : HeapMap} {k d al : Nat}
  {slot : FrameSlot} {next : MSSAExpr} (ready : ReadyHost e h Allocator.any launch W)
  (rel : FlatStackRel view base img p fn pt fr root fp m state a v) (rip : a.rip = pc view base i)
  (path : Inside (MSSAExpr.step (MSSAInstr.stackAlloc k n al d) next) fn.body) (spec : f.native.frame = fr.spec)
  (lookup : List.lookup k fr.stack = some slot.offset) (mem : slot ∈ fr.spec.slots) (sz : max 1 n ≤ slot.size)
  (align : slot.align.isPowerOfTwo) (le : al ≤ slot.align)
  (win : Window view p l f i j [NativeInstr.x (PhysInstr.leaDisp r X86Reg.rsp ↑slot.offset)]) (idx : Indexed state.heap)
  (fresh : state.heap.getBlock state.heap.nextLoc = none) (unused : List.lookup k state.stackSlots = none)
  (space : state.stackUsed + rawPaddedStackBytes n al ≤ limit)
  (others : OtherBlocks state.toMSSACore m fr (Bits.toNat (a.gpr.get Gpr.rsp)) slot)
  (cont :
    have pos := Bits.toNat (a.gpr.get Gpr.rsp) + slot.offset;
    ∀ (g : RawHeap),
      List.lookup k fr.stack = some slot.offset →
        have t := pushed state.toMSSACore k n al d pos g;
        stepMSSAInstr { prog := p, stackLimit := limit } (Mem.choose state.toMSSACore { allocAddr := some pos })
              (MSSAInstr.stackAlloc k n al d) =
            some (t, []) →
          HeapRel fp v g m →
            ValRel g (RawVal.ptr state.heap.nextLoc 0) (Bits.ofNat 64 pos) →
              (∀ (i : LambekSpec.Loc) (b : AllocBlock), Live state.heap i b → Live g i b) →
                Block h.config fp W goal Q
                  (have __src := a.set (reg r) (Bits.ofNat 64 pos);
                  { gpr := __src.gpr, rip := pc view base j, flags := __src.flags })
                  v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.stackAllocChecked

/--
info: LambekX86Proof.Flat.Mem.stackFree {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {goal : TraceSpec interface} {Q : Post}
  {m : HeapMap} {s : MSSACore} {k loc limit : Nat} {h : Host} {sz : Nat} {rest : List (Nat × Nat × Nat)}
  {b : AllocBlock} (win : Window view p l f i j []) (rip : a.rip = pc view base i) (rel : HeapRel fp v s.heap m)
  (slots : s.stackSlots = (k, loc, sz) :: rest) (live : Live s.heap loc b) (stack : b.isStack = true)
  (dynamic : b.isStatic = false)
  (cont :
    ∀ (t : MSSACore),
      stepMSSAInstr { prog := p, stackLimit := limit } s (MSSAInstr.stackFree k) = some (t, []) →
        t.stackSlots = rest →
          t.stackUsed = s.stackUsed - sz →
            HeapRel fp v t.heap m →
              (∀ (i : LambekSpec.Loc) (b : AllocBlock), Live s.heap i b → i ≠ loc → Live t.heap i b) →
                a.rip = pc view base j → Block h.config fp W goal Q a v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.stackFree

/--
info: LambekX86Proof.Flat.Mem.allocCell {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {img : ImageOffsets}
  {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame} {m : HeapMap} {s : MSSAState} {sp tmp : U64}
  {size al : UInt64} {x z min d limit : Nat} {old pad : List Byte} {r u dst : X86Reg}
  (ready : ReadyHost e h Allocator.any launch W) (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
  (rip : a.rip = pc view base i) (cross : pt.cross = true) (arch : c.arch = ArchId.x86_64)
  (upper : NativeLower.upper c = []) (rx : c.reg x = Except.ok (NativeReg.x86Gpr r))
  (rz : c.reg z = Except.ok (NativeReg.x86Gpr u)) (rd : c.reg d true = Except.ok (NativeReg.x86Gpr dst))
  (lower : NativeLower.alloc c x z min d = Except.ok xs) (win : Window view p l f i j xs) (readN : s.word x = some size)
  (readA : s.word z = some al) (valN : a.gpr.get (reg r) = size.toBitVec) (valA : a.gpr.get (reg u) = al.toBitVec)
  (idx : Indexed s.heap) (fresh : s.heap.getBlock s.heap.nextLoc = none)
  (empty :
    ∀ (i : LambekSpec.Loc) (block : AllocBlock),
      Live s.heap i block → block.size = 0 → Table.get v.kernel.pages (block.baseAddr / pageBytes) ≠ none)
  (slot : Slot fp v sp old) (topEq : Bits.toNat sp + 8 = Bits.toNat (a.gpr.get Gpr.rsp)) (scratch : Slot fp v tmp pad)
  (room : Bits.toNat tmp + 8 = Bits.toNat sp) (below : base + view.baseVaddr + view.textBytes.length ≤ Bits.toNat tmp)
  (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 Sysno.mmap v)
  (k :
    ∀ (ret : Nat),
      AllocPost view base ret p limit x z min d fn pt fr s fp m (Bits.toNat (a.gpr.get Gpr.rsp)) size.toBitVec sp
        fun t y =>
        Block h.config fp W goal Q
          (have __src := t.set (reg dst) (t.gpr.get Gpr.rax);
          { gpr := __src.gpr, rip := pc view base j, flags := __src.flags })
          y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.allocCell

/--
info: LambekX86Proof.Flat.Mem.freeCell {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {src : X86Reg}
  {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame} {m : HeapMap} {s : MSSAState}
  {sp : U64} {old : List Byte} {x : MVReg} {word : UInt64} {limit : Nat} (ready : ReadyHost e h Allocator.any launch W)
  (rel : FlatStackRel view base img p fn pt fr root fp m s a v) (rip : a.rip = pc view base i) (cross : pt.cross = true)
  (arch : c.arch = ArchId.x86_64) (lower : NativeLower.runtimeArgs c [NativeReg.x86Gpr src] = Except.ok xs)
  (arg : s.word x = some word) (val : a.gpr.get (reg src) = word.toBitVec) (slot : Slot fp v sp old)
  (size : Bits.toNat sp + 8 = Bits.toNat (a.gpr.get Gpr.rsp)) {loc : Nat} {block : AllocBlock} {g : RawHeap}
  {start len : U64} (win : Window view p l f i j (xs ++ [NativeInstr.x (PhysInstr.callExtern 0 "rt_free_cell")]))
  (below : base + view.baseVaddr + view.textBytes.length ≤ Bits.toNat sp) (live : Live s.heap loc block)
  (entry : m loc = some (start, len)) (index : Indexed s.heap)
  (pointer :
    SortedMap.find? s.regs x = some (RawVal.ptr loc 0) ∨
      SortedMap.find? s.regs x = some (RawVal.word word) ∧ resolvePtr s.heap word = some (RawVal.ptr loc 0))
  (free : s.heap.freeBlock loc = some g) (text : Outside start len (base + view.baseVaddr) view.textBytes.length)
  (ret : Outside start len (Bits.toNat sp) 8)
  (sep : ∀ (i off : Nat), fr.spills[i]? = some off → Outside start len (Bits.toNat (a.gpr.get Gpr.rsp) + off) 8)
  (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 Sysno.munmap v)
  (k :
    ∀ (t : IntRegs) (y : V),
      t.rip = pc view base j →
        t.gpr.get Gpr.rsp = sp + 8#64 →
          stepMSSAInstr { prog := p, stackLimit := limit } s.toMSSACore (MSSAInstr.freeCell x) =
              some
                (have __src := s.toMSSACore;
                  { heap := g, funcId := __src.funcId, expr := __src.expr, regs := __src.regs, joins := __src.joins,
                    loopTarget := __src.loopTarget, stackSlots := __src.stackSlots, callStack := __src.callStack,
                    stackUsed := __src.stackUsed, nextAddr := __src.nextAddr, status := __src.status,
                    caps := __src.caps, choices := __src.choices, attempts := __src.attempts },
                  []) →
            RegsRel fp y t s.toMSSACore fn fr (Bits.toNat (a.gpr.get Gpr.rsp)) pt.through →
              HeapRel fp y g (m.put loc none) →
                TraceRel y s.ioLog →
                  Code view base fp y →
                    Released (storeAt v sp (pc view base j)) y start len (t.gpr.get Gpr.rax) ∨
                        Refused 0 Sysno.munmap (storeAt v sp (pc view base j)) y (t.gpr.get Gpr.rax) →
                      Block h.config fp W goal Q t y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.freeCell

/--
info: LambekX86Proof.Flat.Mem.ioEmit {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {src : X86Reg}
  {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame} {m : HeapMap} {s : MSSAState}
  {sp : U64} {old : List Byte} {x : MVReg} {word : UInt64} {limit : Nat} (ready : ReadyHost e h Allocator.any launch W)
  (rel : FlatStackRel view base img p fn pt fr root fp m s a v) (rip : a.rip = pc view base i) (cross : pt.cross = true)
  (arch : c.arch = ArchId.x86_64) (lower : NativeLower.runtimeArgs c [NativeReg.x86Gpr src] = Except.ok xs)
  (arg : s.word x = some word) (val : a.gpr.get (reg src) = word.toBitVec) (slot : Slot fp v sp old)
  (size : Bits.toNat sp + 8 = Bits.toNat (a.gpr.get Gpr.rsp))
  (win : Window view p l f i j (xs ++ [NativeInstr.x (PhysInstr.callExtern 0 "rt_io_emit")]))
  (space : 32 ≤ Bits.toNat sp) (room : Scratch fp v (Bits.toNat sp - 32) (Bits.toNat sp))
  (below : base + view.baseVaddr + view.textBytes.length ≤ Bits.toNat sp - 32)
  (sep :
    ∀ (l : LambekSpec.Loc) (b : AllocBlock),
      Live s.heap l b → ∀ (j : Nat), HeapMap.holds b (m l) j → j < Bits.toNat sp - 32 ∨ Bits.toNat sp ≤ j)
  (permit : ∀ (tr : List (Event interface)), soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
  (k :
    ∀ (t : IntRegs) (y : V),
      t.rip = pc view base j →
        t.gpr.get Gpr.rsp = sp + 8#64 →
          stepMSSAInstr { prog := p, stackLimit := limit } s.toMSSACore (MSSAInstr.ioEmit x) =
              some (s.toMSSACore, [word]) →
            RegsRel fp y t s.toMSSACore fn fr (Bits.toNat (a.gpr.get Gpr.rsp)) pt.through →
              HeapRel fp y s.heap m →
                TraceRel y (s.ioLog ++ [word]) → Code view base fp y → Block h.config fp W goal Q t y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.ioEmit

end LambekX86Proof.Flat
