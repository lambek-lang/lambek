import LambekSpec.RawMachine
import LambekSpec.Base
import LambekSpec.SimdArith
import LambekBackend.ArchSpec

/-! Flat physical instructions and their sequential semantics. PCs index
instructions, so even barriers with an empty encoding have distinct PCs. -/

namespace LambekBackend
open LambekSpec

inductive CondCode where
  | eq | ne | lt | le | gt | ge | slt | sle | sgt | sge | sign | noSign | overflow | noOverflow
deriving DecidableEq, Repr

def Flags.holds (f : Flags) : CondCode → Bool
  | .eq => f.zf
  | .ne => !f.zf
  | .lt => f.cf
  | .le => f.cf || f.zf
  | .gt => !f.cf && !f.zf
  | .ge => !f.cf
  | .slt => f.sf != f.of
  | .sle => f.zf || f.sf != f.of
  | .sgt => !f.zf && f.sf == f.of
  | .sge => f.sf == f.of
  | .sign => f.sf
  | .noSign => !f.sf
  | .overflow => f.of
  | .noOverflow => !f.of

inductive LaneOp where
  | andnot | uaddSat | usubSat | saddSat | ssubSat | umulhi | smulhi
deriving DecidableEq, Repr

def LaneOp.bin : LaneOp → SimdBinOp
  | .andnot => .andnot | .uaddSat => .uaddSat | .usubSat => .usubSat
  | .saddSat => .saddSat | .ssubSat => .ssubSat | .umulhi => .umulhi | .smulhi => .smulhi

def LaneOp.eval (op : LaneOp) (w : IntWidth) (a b : UInt64) : UInt64 :=
  let sh : SimdShape := ⟨.v128,w⟩
  sh.wrap (binLane sh op.bin a b)

/-- Explicit operands for both banks. Private slots have no address operand.
The scale in a SIB is the multiplier (1, 2, 4 or 8). -/
inductive PhysInstr where
  | movImm (dst : X86Reg) (val : UInt64)
  | movReg (dst src : X86Reg)
  | leaRipStatic (dst : X86Reg) (staticId : Nat) (byteOff : Int)
  | leaRipFn (dst : X86Reg) (fid : FuncId)
  | leaDisp (dst base : X86Reg) (disp : Int)
  | leaSib (dst base idx : X86Reg) (scale : Nat) (disp : Int)
  | loadMem (w : IntWidth) (dst base : X86Reg) (disp : Int)
  | storeMem (w : IntWidth) (base : X86Reg) (disp : Int) (src : X86Reg)
  | loadPrivateSpill (slot : Nat) (dst : X86Reg)
  | storePrivateSpill (slot : Nat) (src : X86Reg)
  | movXmm (w : SimdWidth) (dst src : X86Xmm)
  | loadVec (w : SimdWidth) (dst : X86Xmm) (base : X86Reg) (disp : Int)
  | storeVec (w : SimdWidth) (base : X86Reg) (disp : Int) (src : X86Xmm)
  | loadPrivateVec (w : SimdWidth) (slot : Nat) (dst : X86Xmm)
  | storePrivateVec (w : SimdWidth) (slot : Nat) (src : X86Xmm)
  | alu (op : AluOp) (w : IntWidth) (dst src : X86Reg)
  | select (w : IntWidth)
  | lane (op : LaneOp) (w : IntWidth)
  | spillSimd (op : SimdOp) (src : List (List Nat)) (dst : List Nat)
  | unop (op : UnOp) (dst src : X86Reg)
  | divNz (isRem isSigned : Bool) (dst num den : X86Reg)
  | cmpReg (a b : X86Reg)
  | cmpImm (a : X86Reg) (imm : Int)
  | testReg (a b : X86Reg)
  | jmp (target : PC)
  | jcc (cond : CondCode) (target : PC)
  | jmpTable (idx : X86Reg) (targets : List PC)
  | callDirect (fid : FuncId)
  | callIndirect (fnReg : X86Reg)
  | callExtern (id : Nat) (name : String)
  | tailJmpDirect (fid : FuncId)
  | tailJmpIndirect (fnReg : X86Reg)
  | ret
  | trap
  | enterFrame (frameBytes maxAlign : Nat)
  | leaveFrame (frameBytes maxAlign : Nat)
  | pushReg (r : X86Reg)
  | popReg (r : X86Reg)
  | subRsp (bytes : Nat)
  | addRsp (bytes : Nat)
  | fence (kind : SyncFenceKind) (scope : SyncScope)
  | compilerFence
  | globalBarrier
  | atomicLoad (w : IntWidth) (ord : SyncOrder) (dst base : X86Reg) (disp : Int)
  | atomicStore (w : IntWidth) (ord : SyncOrder) (base : X86Reg) (disp : Int) (src : X86Reg)
  | atomicRmw (op : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder)
      (dstOld base : X86Reg) (disp : Int) (val : X86Reg)
  | atomicCas (w : IntWidth) (ord : SyncOrder) (dstOld dstOk base : X86Reg)
      (disp : Int) (exp des : X86Reg)
  | atomicCas128 (ord : SyncOrder) (dstOk base : X86Reg) (disp : Int)
  | cpuRelax
  | ioEmit (src : X86Reg)
  | mmioLoad (w : IntWidth) (dst addr : X86Reg)
  | mmioStore (w : IntWidth) (addr val : X86Reg)

/-- Only EncodeX86 may erase these. SC and DMA fences require hardware. -/
def PhysInstr.zeroByteFence : PhysInstr → Bool
  | .compilerFence => true
  | .fence .seqCst .system => false
  | .fence _ .system => true
  | _ => false

structure PhysStatic where
  id : Nat
  align : Nat
  bytes : List UInt8
  relocs : List StaticReloc := []

structure PhysExtern where
  id : Nat
  name : String
  cc : CallConv

structure PhysFunc where
  id : FuncId
  cc : CallConv := .fast
  frameBytes : Nat := 0
  maxAlign : Nat := 16
  spillSlots : Nat := 0
  instrs : List PhysInstr

structure PhysProg where
  statics : List PhysStatic := []
  externs : List PhysExtern := []
  funcs : List PhysFunc
  main : FuncId

def PhysProg.fetch (p : PhysProg) (pc : PC) : Option PhysInstr := do
  let f ← p.funcs.find? fun f => f.id == pc.1
  listGet f.instrs pc.2

/-! ## Memory

The linker supplies the shared image (including relocated read-only bytes)
and code addresses. The active thread's private slots form a separate factor
of the state. -/

/-- Finite maps for sparse bytes and vector registers. Replace the first
matching entry, extending the domain only for a fresh key. -/
private def lookupEntry {κ α : Type} [DecidableEq κ] (k : κ) : List (κ × α) → Option α
  | [] => none
  | (x, v) :: rest => if k = x then some v else lookupEntry k rest

private def setEntry {κ α : Type} [DecidableEq κ] (k : κ) (v : α) : List (κ × α) → List (κ × α)
  | [] => [(k, v)]
  | (x, y) :: rest =>
    if k = x then (k, v) :: rest else (x, y) :: setEntry k v rest

private theorem lookupEntry_set_same {κ α : Type} [DecidableEq κ]
    (entries : List (κ × α)) (k : κ) (v : α) :
    lookupEntry k (setEntry k v entries) = some v := by
  induction entries with
  | nil => exact ite_eq_left (rfl : k = k)
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    change lookupEntry k (if k = x then (k, v) :: rest else (x, y) :: setEntry k v rest) = _
    by_cases h : k = x
    · rw [ite_eq_left h]
      exact ite_eq_left (rfl : k = k)
    · rw [ite_eq_right h]
      exact (ite_eq_right h).trans ih

private theorem lookupEntry_set_ne {κ α : Type} [DecidableEq κ]
    (entries : List (κ × α)) (k x : κ) (v : α) (h : x ≠ k) :
    lookupEntry x (setEntry k v entries) = lookupEntry x entries := by
  induction entries with
  | nil => exact ite_eq_right h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    change lookupEntry x (if k = a then (k, v) :: rest else (a, b) :: setEntry k v rest) = _
    by_cases ha : k = a
    · rw [ite_eq_left ha]
      subst a
      exact (ite_eq_right h).trans (ite_eq_right h).symm
    · rw [ite_eq_right ha]
      exact congrArg (fun tail => if x = a then some b else tail) ih

abbrev SharedBytes := List (PhysAddr × UInt8)
abbrev PrivateSpills := List (Nat × List UInt8)

structure PhysMem where
  sharedBytes : SharedBytes := []
  privateSpills : PrivateSpills := []
  readOnlyRanges : List (PhysAddr × Nat) := []
  code : List (PC × PhysAddr) := []
  statics : List (Nat × PhysAddr) := []
deriving DecidableEq, Repr

namespace PhysMem

def readPrivateSpill (m : PhysMem) (slot : Nat) : Option (List UInt8) :=
  (m.privateSpills.find? fun x => x.1 == slot).map Prod.snd

def writePrivateSpill (m : PhysMem) (slot : Nat) (bs : List UInt8) : PhysMem :=
  { m with privateSpills := (slot, bs) :: m.privateSpills.filter (fun x => x.1 != slot) }

theorem writePrivateSpill_sharedBytes (m : PhysMem) (slot : Nat) (bs : List UInt8) :
    (m.writePrivateSpill slot bs).sharedBytes = m.sharedBytes := rfl

theorem readPrivateSpill_writePrivateSpill (m : PhysMem) (slot : Nat) (bs : List UInt8) :
    (m.writePrivateSpill slot bs).readPrivateSpill slot = some bs := by
  simp only [readPrivateSpill, writePrivateSpill, List.find?_cons, nat_beq_self]
  rfl

def getByte (bytes : SharedBytes) (a : PhysAddr) : Option UInt8 :=
  lookupEntry a bytes

def setByte (bytes : SharedBytes) (a : PhysAddr) (b : UInt8) : SharedBytes :=
  setEntry a b bytes

theorem getByte_setByte_same (bytes : SharedBytes) (a : PhysAddr) (b : UInt8) :
    getByte (setByte bytes a b) a = some b :=
  lookupEntry_set_same bytes a b

theorem getByte_setByte_ne (bytes : SharedBytes) (a x : PhysAddr) (b : UInt8) (h : x ≠ a) :
    getByte (setByte bytes a b) x = getByte bytes x :=
  lookupEntry_set_ne bytes a x b h

theorem setByte_length (bytes : SharedBytes) (a : PhysAddr) (b : UInt8) :
    (setByte bytes a b).length =
      if (getByte bytes a).isSome then bytes.length else bytes.length + 1 := by
  unfold setByte getByte
  induction bytes with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    change (if a = x then (a, b) :: rest else (x, y) :: setEntry a b rest).length =
      if (if a = x then some y else lookupEntry a rest).isSome then _ else _
    by_cases h : a = x
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, List.length_cons, ih, List.length_cons]
      cases (lookupEntry a rest).isSome <;> rfl

def readBytes (bytes : SharedBytes) (a : PhysAddr) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 => do
    let b ← getByte bytes a
    let rest ← readBytes bytes (a + 1) n
    return b :: rest

/-- Install bytes in increasing address order. No access to adjacent bytes. -/
def writeBytes (bytes : SharedBytes) (a : PhysAddr) : List UInt8 → SharedBytes
  | [] => bytes
  | b :: bs => writeBytes (setByte bytes a b) (a + 1) bs

theorem writeBytes_outside (bytes : SharedBytes) (a x : PhysAddr) (bs : List UInt8)
    (h : x < a ∨ a + bs.length ≤ x) :
    getByte (writeBytes bytes a bs) x = getByte bytes x := by
  induction bs generalizing bytes a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, ← Nat.succ_add] at h
    have ne : x ≠ a := by
      cases h with
      | inl l => exact Nat.ne_of_lt l
      | inr r => exact Nat.ne_of_gt (Nat.le_trans (Nat.le_add_right _ _) r)
    rw [writeBytes, ih _ _ (h.imp_left Nat.lt_succ_of_lt), getByte_setByte_ne _ _ _ _ ne]

theorem readBytes_writeBytes (bytes : SharedBytes) (a : PhysAddr) (bs : List UInt8) :
    readBytes (writeBytes bytes a bs) a bs.length = some bs := by
  induction bs generalizing bytes a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, writeBytes, readBytes,
      writeBytes_outside _ _ _ _ (.inl (Nat.lt_succ_self a)), getByte_setByte_same, ih]
    rfl

def writeSharedBytes (m : PhysMem) (a : PhysAddr) (bs : List UInt8) : PhysMem :=
  { m with sharedBytes := writeBytes m.sharedBytes a bs }

theorem writeSharedBytes_privateSpills (m : PhysMem) (a : PhysAddr) (bs : List UInt8) :
    (m.writeSharedBytes a bs).privateSpills = m.privateSpills := rfl

def read (m : PhysMem) (a : PhysAddr) (w : IntWidth) : Option UInt64 := do
  let bs ← readBytes m.sharedBytes a w.byteWidth
  decodeLE w bs

theorem read_writeLE (m : PhysMem) (a : PhysAddr) (w : IntWidth) (v : UInt64) :
    (m.writeSharedBytes a (encodeLE w v)).read a w = some (w.trunc64 v) := by
  have h := readBytes_writeBytes m.sharedBytes a (encodeLE w v)
  rw [encodeLE_length] at h
  simp only [read, writeSharedBytes, h]
  exact decodeLE_encodeLE w v

/-- Read-only spans are half-open, including the base and excluding the end. -/
def isReadOnly (ranges : List (PhysAddr × Nat)) (a : PhysAddr) : Bool :=
  match ranges with
  | [] => false
  | (base, len) :: rest => decide (base ≤ a ∧ a < base + len) || isReadOnly rest a

def writableBytes (ranges : List (PhysAddr × Nat)) (a : PhysAddr) : Nat → Bool
  | 0 => true
  | n + 1 => !isReadOnly ranges a && writableBytes ranges (a + 1) n

/-- A missing byte is uninitialized. Stores can initialize fresh heap or
stack bytes. The entire destination must be writable, even for failed CAS. -/
def writable (m : PhysMem) (a : PhysAddr) (n : Nat) : Bool :=
  decide (a + n ≤ 2^64) && writableBytes m.readOnlyRanges a n

def storeBytes (m : PhysMem) (a : PhysAddr) (bs : List UInt8) : Option PhysMem :=
  if m.writable a bs.length then some (m.writeSharedBytes a bs) else none

def store (m : PhysMem) (a : PhysAddr) (w : IntWidth) (v : UInt64) : Option PhysMem :=
  m.storeBytes a (encodeLE w v)

end PhysMem

namespace SeedX86

def setSlot (m : PhysMem) (d : Nat) (v : UInt64) :=
  m.writePrivateSpill d (encodeLE .u64 v)

end SeedX86

open SeedX86 in
def putWords (m : PhysMem) : List Nat → List UInt64 → PhysMem
  | d::ds,v::vs => putWords (setSlot m d v) ds vs
  | _,_ => m

/-- The spill macro gathers little-endian words, then scatters the result
into fresh slots. The encoder checks the arity, shape and disjointness. -/
def PhysMem.gather (m : PhysMem) (sh : SimdShape) (slots : List Nat) : Option RawVal := do
  let bytes ← slots.mapM m.readPrivateSpill
  return .vec sh (← decodeSimdBytes sh bytes.flatten)

def PhysMem.spillSimd (m : PhysMem) (op : SimdOp) (src : List (List Nat)) (dst : List Nat) :
    Option PhysMem := do
  let vs ← src.mapM (m.gather op.inputShape)
  match ← RawMachine.evalSimdOp op vs with
  | .word v => return putWords m dst [v]
  | .vec sh lanes =>
    let ws ← decodeSimdBytes ⟨sh.width,.u64⟩ (encodeSimdBytes sh lanes)
    return putWords m dst ws
  | _ => none

/-! ## Machine state and frame geometry -/

structure GprFile where
  rax : UInt64 := 0
  rcx : UInt64 := 0
  rdx : UInt64 := 0
  rbx : UInt64 := 0
  rsp : UInt64 := 0
  rbp : UInt64 := 0
  rsi : UInt64 := 0
  rdi : UInt64 := 0
  r8 : UInt64 := 0
  r9 : UInt64 := 0
  r10 : UInt64 := 0
  r11 : UInt64 := 0
  r12 : UInt64 := 0
  r13 : UInt64 := 0
  r14 : UInt64 := 0
  r15 : UInt64 := 0
deriving DecidableEq, Repr

namespace GprFile

def get (f : GprFile) : X86Reg → UInt64
  | .rax => f.rax | .rcx => f.rcx | .rdx => f.rdx | .rbx => f.rbx
  | .rsp => f.rsp | .rbp => f.rbp | .rsi => f.rsi | .rdi => f.rdi
  | .r8 => f.r8 | .r9 => f.r9 | .r10 => f.r10 | .r11 => f.r11
  | .r12 => f.r12 | .r13 => f.r13 | .r14 => f.r14 | .r15 => f.r15

def set (f : GprFile) (r : X86Reg) (v : UInt64) : GprFile :=
  match r with
  | .rax => { f with rax := v }
  | .rcx => { f with rcx := v }
  | .rdx => { f with rdx := v }
  | .rbx => { f with rbx := v }
  | .rsp => { f with rsp := v }
  | .rbp => { f with rbp := v }
  | .rsi => { f with rsi := v }
  | .rdi => { f with rdi := v }
  | .r8 => { f with r8 := v }
  | .r9 => { f with r9 := v }
  | .r10 => { f with r10 := v }
  | .r11 => { f with r11 := v }
  | .r12 => { f with r12 := v }
  | .r13 => { f with r13 := v }
  | .r14 => { f with r14 := v }
  | .r15 => { f with r15 := v }

theorem get_set_same (f : GprFile) (r : X86Reg) (v : UInt64) :
    (f.set r v).get r = v := by
  cases r <;> rfl

theorem get_set_ne (f : GprFile) (r x : X86Reg) (v : UInt64) (h : x ≠ r) :
    (f.set r v).get x = f.get x := by
  cases r <;> cases x <;> first | rfl | exact absurd rfl h

end GprFile

structure XmmFile where
  entries : List (X86Xmm × List UInt8) := []
deriving DecidableEq, Repr

namespace XmmFile

def get (f : XmmFile) (r : X86Xmm) : List UInt8 :=
  (lookupEntry r f.entries).getD []

def set (f : XmmFile) (r : X86Xmm) (bs : List UInt8) : XmmFile :=
  ⟨setEntry r bs f.entries⟩

theorem get_set_same (f : XmmFile) (r : X86Xmm) (bs : List UInt8) :
    (f.set r bs).get r = bs := by
  unfold get set
  rw [lookupEntry_set_same]
  rfl

theorem get_set_ne (f : XmmFile) (r x : X86Xmm) (bs : List UInt8) (h : x ≠ r) :
    (f.set r bs).get x = f.get x := by
  unfold get set
  rw [lookupEntry_set_ne _ _ _ _ h]

end XmmFile

/-- A saved instruction PC distinguishes co-located zero-byte barriers.
The return address itself is pushed into shared memory. -/
structure PhysCaller where
  pc : PC
  sp : PhysAddr
  spills : PrivateSpills
deriving DecidableEq

inductive PhysEvent where
  | emit (val : UInt64)
  | mmioRead (w : IntWidth) (addr val : UInt64)
  | mmioWrite (w : IntWidth) (addr val : UInt64)
  | fence (kind : SyncFenceKind) (scope : SyncScope)
  | compilerFence
  | globalBarrier
  | cpuRelax
  | atomicLoad (w : IntWidth) (ord : SyncOrder) (addr : PhysAddr) (val : UInt64)
  | atomicStore (w : IntWidth) (ord : SyncOrder) (addr : PhysAddr) (val : UInt64)
  | atomicRmw (op : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder) (addr : PhysAddr)
      (old new : UInt64)
  | atomicCas (ord : SyncOrder) (addr : PhysAddr) (old : List UInt8) (new : Option (List UInt8))
deriving DecidableEq

structure PhysState where
  gprs : GprFile := {}
  xmms : XmmFile := {}
  flags : Flags := {}
  flagsValid : Bool := false
  pc : PC := (0, 0)
  mem : PhysMem := {}
  callers : List PhysCaller := []
  traceRev : List PhysEvent := []
deriving DecidableEq

/-- A signed displacement acts by translation in the word ring. -/
def addDisp (a : Nat) : Int → UInt64
  | .ofNat n => UInt64.ofNat (a + n)
  | .negSucc n => UInt64.ofNat (a + 2^64 - ((n + 1) % 2^64))

namespace PhysState

def setGpr (s : PhysState) (dst : X86Reg) (v : UInt64) : PhysState :=
  { s with gprs := s.gprs.set dst v }

def setXmm (s : PhysState) (dst : X86Xmm) (bs : List UInt8) : PhysState :=
  { s with xmms := s.xmms.set dst bs }

def addr (s : PhysState) (base : X86Reg) (off : Int) : PhysAddr :=
  (addDisp (s.gprs.get base).toNat off).toNat

def sp (s : PhysState) : PhysAddr := (s.gprs.get .rsp).toNat

def push (s : PhysState) (v : UInt64) : Option PhysState := do
  guard (8 ≤ s.sp)
  let m ← s.mem.store (s.sp - 8) .u64 v
  return { s.setGpr .rsp (UInt64.ofNat (s.sp - 8)) with mem := m }

def pop (s : PhysState) (dst : X86Reg) : Option PhysState := do
  guard (s.sp + 8 < 2^64)
  let v ← s.mem.read s.sp .u64
  return (s.setGpr .rsp (UInt64.ofNat (s.sp + 8))).setGpr dst v

/-- Short frames use the ABI-padded subtraction supplied by the layout.
For a larger power of two, save rbp, establish rbp at that save and round
rsp down after reserving the frame. All cell offsets are relative to rsp. -/
def frameSP (base frameBytes maxAlign : Nat) : Nat :=
  let n := base - frameBytes
  if 16 < maxAlign then n / maxAlign * maxAlign else n

theorem frameSP_aligned (base frameBytes maxAlign : Nat) (h : 16 < maxAlign) :
    frameSP base frameBytes maxAlign % maxAlign = 0 := by
  unfold frameSP
  rw [ite_eq_left h, Nat.mul_mod_left]

theorem frameSP_le (base frameBytes maxAlign : Nat) :
    frameSP base frameBytes maxAlign ≤ base - frameBytes := by
  unfold frameSP
  split
  · exact Nat.div_mul_le_self _ _
  · exact Nat.le_refl _

private def reserveFrame (s : PhysState) (frameBytes maxAlign : Nat) : PhysState :=
  { s.setGpr .rsp (UInt64.ofNat (frameSP s.sp frameBytes maxAlign)) with flagsValid := false }

def enterFrame (s : PhysState) (frameBytes maxAlign : Nat) : Option PhysState := do
  if 16 < maxAlign then
    guard (maxAlign < 2^64 && (maxAlign &&& (maxAlign - 1)) == 0)
    let t ← s.push (s.gprs.get .rbp)
    guard (frameBytes ≤ t.sp)
    return (t.setGpr .rbp (t.gprs.get .rsp)).reserveFrame frameBytes maxAlign
  else
    guard (frameBytes ≤ s.sp)
    return s.reserveFrame frameBytes maxAlign

theorem enterFrame_aligned {s t : PhysState} {frameBytes maxAlign : Nat}
    (h : 16 < maxAlign) (ok : s.enterFrame frameBytes maxAlign = some t) :
    t.sp % maxAlign = 0 := by
  have aligned (u : PhysState) : (u.reserveFrame frameBytes maxAlign).sp % maxAlign = 0 := by
    have bound := Nat.lt_of_le_of_lt (Nat.le_trans (frameSP_le u.sp frameBytes maxAlign)
      (Nat.sub_le _ _)) (show u.sp < 2^64 from (u.gprs.get .rsp).toBitVec.isLt)
    change (UInt64.ofNat (frameSP u.sp frameBytes maxAlign)).toNat % maxAlign = 0
    rw [uint64_toNat_ofNat_lt bound, frameSP_aligned _ _ _ h]
  unfold enterFrame at ok
  rw [ite_eq_left h] at ok
  dsimp only [guard] at ok
  split at ok
  · dsimp only [bind, Option.bind] at ok
    cases hpush : s.push (s.gprs.get .rbp) with
    | none => rw [hpush] at ok; cases ok
    | some u =>
      rw [hpush] at ok
      dsimp only [Option.bind] at ok
      by_cases space : frameBytes ≤ u.sp
      · rw [ite_eq_left space] at ok
        cases ok
        exact aligned _
      · rw [ite_eq_right space] at ok
        cases ok
  · cases ok

def leaveFrame (s : PhysState) (frameBytes maxAlign : Nat) : Option PhysState := do
  if 16 < maxAlign then
    let base := (s.gprs.get .rbp).toNat
    guard (frameBytes ≤ base ∧ s.sp = frameSP base frameBytes maxAlign)
    (s.setGpr .rsp (s.gprs.get .rbp)).pop .rbp
  else
    guard (s.sp + frameBytes < 2^64)
    return { s.setGpr .rsp (UInt64.ofNat (s.sp + frameBytes)) with flagsValid := false }

end PhysState

/-! ## Sequential instruction semantics

A step consumes one logical PC. Invalid operands or a failed access give
no transition. External calls and volatile reads stop at a first-order
request carrying the continuation, to be resumed by the environment. -/

inductive PhysStep where
  | next (s : PhysState)
  | returned (s : PhysState)
  | trapped (s : PhysState)
  | external (decl : PhysExtern) (resume : PhysState)
  | mmioRead (w : IntWidth) (addr : UInt64) (dst : X86Reg) (resume : PhysState)

def PhysMem.codeAddr (m : PhysMem) (pc : PC) : Option PhysAddr :=
  (m.code.find? fun x => x.1 == pc).map Prod.snd

def PhysMem.resolveFn (m : PhysMem) (ptr : UInt64) : Option FuncId := do
  let entry ← m.code.find? fun x => x.1.2 == 0 && x.2 == ptr.toNat
  return entry.1.1

private def PhysMem.load (m : PhysMem) (a : PhysAddr) (w : IntWidth) : Option UInt64 := do
  guard (a + w.byteWidth ≤ 2^64)
  m.read a w

private def Flags.compareWords (x y : UInt64) : Flags :=
  let z := evalAluOp .sub .u64 x y
  let sx := decide (2^63 ≤ x.toNat)
  let sy := decide (2^63 ≤ y.toNat)
  let sz := decide (2^63 ≤ z.toNat)
  ⟨z.toNat == 0, decide (x.toNat < y.toNat), sz, sx != sy && sx != sz⟩

namespace PhysState

private def recordEvent (s : PhysState) (e : PhysEvent) : PhysState :=
  { s with traceRev := e :: s.traceRev }

def resumeMmio (s : PhysState) (w : IntWidth) (addr : UInt64) (dst : X86Reg)
    (input : UInt64) : PhysState :=
  let v := w.trunc64 input
  (s.setGpr dst v).recordEvent (.mmioRead w addr v)

private def jumpFn (s : PhysState) (fid : FuncId) : PhysState :=
  { s with pc := (fid, 0), flagsValid := false, mem := { s.mem with privateSpills := [] } }

private def call (s : PhysState) (fid : FuncId) : Option PhysState := do
  guard (s.sp % ArchId.x86_64.stackAlign = 0)
  let rip ← s.mem.codeAddr s.pc
  guard (rip < 2^64)
  let t ← s.push (UInt64.ofNat rip)
  return { t.jumpFn fid with callers := ⟨s.pc, t.sp, s.mem.privateSpills⟩ :: s.callers }

private def finish (s : PhysState) : Option PhysStep := do
  match s.callers with
  | [] => return .returned s
  | caller :: rest =>
    guard (s.sp = caller.sp ∧ s.sp + 8 < 2^64)
    let rip ← s.mem.read s.sp .u64
    guard (s.mem.codeAddr caller.pc = some rip.toNat)
    let t := s.setGpr .rsp (UInt64.ofNat (s.sp + 8))
    return .next { t with
      pc := caller.pc, callers := rest, flagsValid := false,
      mem := { t.mem with privateSpills := caller.spills } }

/-- A single compare/exchange transition for scalar CAS and CMPXCHG16B.
The failed path still requires writable backing. -/
private def cas (s : PhysState) (ord : SyncOrder) (a : PhysAddr) (expected desired : List UInt8)
    (dstOk : X86Reg) : Option (List UInt8 × PhysState) := do
  let n := expected.length
  guard (ord.validRmw && a % n == 0 && s.mem.writable a n)
  let old ← PhysMem.readBytes s.mem.sharedBytes a n
  let ok := decide (old = expected)
  let m := if ok then s.mem.writeSharedBytes a desired else s.mem
  let t := { s.setGpr dstOk (if ok then 1 else 0) with mem := m, flagsValid := false }
  return (old, t.recordEvent (.atomicCas ord a old (if ok then some desired else none)))

private def cas128 (s : PhysState) (ord : SyncOrder) (a : PhysAddr) (dstOk : X86Reg) :
    Option PhysState := do
  guard (dstOk ≠ .rax ∧ dstOk ≠ .rdx)
  let expected := encodeLE .u64 (s.gprs.get .rax) ++ encodeLE .u64 (s.gprs.get .rdx)
  let desired := encodeLE .u64 (s.gprs.get .rbx) ++ encodeLE .u64 (s.gprs.get .rcx)
  let (old, t) ← s.cas ord a expected desired dstOk
  let lo ← decodeLE .u64 (old.take 8)
  let hi ← decodeLE .u64 (old.drop 8)
  return (t.setGpr .rax lo).setGpr .rdx hi

private def vec (s : PhysState) (w : SimdWidth) (r : X86Xmm) : Option (List UInt8) := do
  let bs := s.xmms.get r
  guard (bs.length = w.byteSize)
  return bs

end PhysState

/-- Only explicit compare/test instructions produce branchable flags in
these templates. Arithmetic may expand to several hardware instructions. -/
def stepPhys (p : PhysProg) (s : PhysState) : Option PhysStep := do
  let i ← p.fetch s.pc
  let t := { s with pc := (s.pc.1, s.pc.2 + 1) }
  let r := s.gprs
  match i with
  | .movImm d v => return .next (t.setGpr d v)
  | .movReg d src => return .next (t.setGpr d (r.get src))
  | .leaRipStatic d id off =>
    let entry ← s.mem.statics.find? fun x => x.1 == id
    return .next (t.setGpr d (addDisp entry.2 off))
  | .leaRipFn d fid =>
    let a ← s.mem.codeAddr (fid, 0)
    guard (a < 2^64)
    return .next (t.setGpr d (UInt64.ofNat a))
  | .leaDisp d b off => return .next (t.setGpr d (addDisp (r.get b).toNat off))
  | .leaSib d b idx scale off =>
    guard (idx != .rsp && (scale == 1 || scale == 2 || scale == 4 || scale == 8))
    return .next (t.setGpr d (addDisp ((r.get b).toNat + (r.get idx).toNat * scale) off))
  | .loadMem w d b off =>
    let v ← s.mem.load (s.addr b off) w
    return .next (t.setGpr d v)
  | .storeMem w b off src =>
    let m ← s.mem.store (s.addr b off) w (r.get src)
    return .next { t with mem := m }
  | .loadPrivateSpill slot d =>
    let bs ← s.mem.readPrivateSpill slot
    let v ← decodeLE .u64 bs
    return .next (t.setGpr d v)
  | .storePrivateSpill slot src =>
    return .next { t with mem := s.mem.writePrivateSpill slot (encodeLE .u64 (r.get src)) }
  | .movXmm w d src => return .next (t.setXmm d (← s.vec w src))
  | .loadVec w d b off =>
    let a := s.addr b off
    guard (a + w.byteSize ≤ 2^64)
    let bs ← PhysMem.readBytes s.mem.sharedBytes a w.byteSize
    return .next (t.setXmm d bs)
  | .storeVec w b off src =>
    let m ← s.mem.storeBytes (s.addr b off) (← s.vec w src)
    return .next { t with mem := m }
  | .loadPrivateVec w slot d =>
    let bs ← s.mem.readPrivateSpill slot
    guard (bs.length = w.byteSize)
    return .next (t.setXmm d bs)
  | .storePrivateVec w slot src =>
    let bs ← s.vec w src
    return .next { t with mem := s.mem.writePrivateSpill slot bs }
  | .alu op w d src =>
    return .next { t.setGpr d (evalAluOp op w (r.get d) (r.get src)) with flagsValid := false }
  | .select w =>
    return .next { t.setGpr .rax (evalSelect w (r.get .rax) (r.get .rcx) (r.get .rdx))
      with flagsValid := false }
  | .lane op w =>
    return .next { t.setGpr .rax (op.eval w (r.get .rax) (r.get .rcx)) with flagsValid := false }
  | .spillSimd op src dst =>
    let m ← s.mem.spillSimd op src dst
    return .next { t with mem := m, flagsValid := false }
  | .unop op d src =>
    return .next { t.setGpr d (evalUnOp .w64 op (r.get src)) with flagsValid := false }
  | .divNz rem signed d num den =>
    guard ((r.get den).toNat ≠ 0)
    return .next { t.setGpr d (evalDivNz .w64 rem signed (r.get num) (r.get den)) with flagsValid := false }
  | .cmpReg a b =>
    return .next { t with flags := Flags.compareWords (r.get a) (r.get b), flagsValid := true }
  | .cmpImm a imm =>
    return .next { t with flags := Flags.compareWords (r.get a) (addDisp 0 imm), flagsValid := true }
  | .testReg a b =>
    let v := evalAluOp .and .u64 (r.get a) (r.get b)
    let f : Flags := { zf := v.toNat == 0, sf := decide (2^63 ≤ v.toNat) }
    return .next { t with flags := f, flagsValid := true }
  | .jmp pc => return .next { t with pc := pc }
  | .jcc cond pc =>
    guard s.flagsValid
    return .next (if s.flags.holds cond then { t with pc := pc } else t)
  | .jmpTable idx targets =>
    let pc ← listGet targets (r.get idx).toNat
    return .next { t with pc := pc }
  | .callDirect fid => return .next (← t.call fid)
  | .callIndirect fnReg => return .next (← t.call (← s.mem.resolveFn (r.get fnReg)))
  | .callExtern id name =>
    guard (s.sp % ArchId.x86_64.stackAlign = 0)
    let decl ← p.externs.find? fun x => x.id == id && decide (x.name = name)
    return .external decl { t with flagsValid := false }
  | .tailJmpDirect fid => return .next (t.jumpFn fid)
  | .tailJmpIndirect fnReg => return .next (t.jumpFn (← s.mem.resolveFn (r.get fnReg)))
  | .ret => s.finish
  | .trap => return .trapped s
  | .enterFrame n a => return .next (← t.enterFrame n a)
  | .leaveFrame n a => return .next (← t.leaveFrame n a)
  | .pushReg src => return .next (← t.push (r.get src))
  | .popReg d => return .next (← t.pop d)
  | .subRsp n =>
    guard (n ≤ s.sp)
    return .next { t.setGpr .rsp (UInt64.ofNat (s.sp - n)) with flagsValid := false }
  | .addRsp n =>
    guard (s.sp + n < 2^64)
    return .next { t.setGpr .rsp (UInt64.ofNat (s.sp + n)) with flagsValid := false }
  | .fence kind scope => return .next (t.recordEvent (.fence kind scope))
  | .compilerFence => return .next (t.recordEvent .compilerFence)
  | .globalBarrier => return .next (t.recordEvent .globalBarrier)
  | .atomicLoad w ord d b off =>
    let a := s.addr b off
    guard (ord.validLoad && a % w.byteWidth == 0)
    let v ← s.mem.load a w
    return .next ((t.setGpr d v).recordEvent (.atomicLoad w ord a v))
  | .atomicStore w ord b off src =>
    let a := s.addr b off
    guard (ord.validStore && a % w.byteWidth == 0)
    let v := w.trunc64 (r.get src)
    let m ← s.mem.store a w v
    return .next (PhysState.recordEvent { t with mem := m } (.atomicStore w ord a v))
  | .atomicRmw op w ord d b off src =>
    let a := s.addr b off
    guard (ord.validRmw && a % w.byteWidth == 0)
    let old ← s.mem.load a w
    let v := evalAtomicRmwOp w op old (r.get src)
    let m ← s.mem.store a w v
    let u := { t.setGpr d old with mem := m, flagsValid := false }
    return .next (u.recordEvent (.atomicRmw op w ord a old v))
  | .atomicCas w ord d ok b off exp des =>
    guard (d ≠ ok)
    let (bs, u) ← t.cas ord (s.addr b off) (encodeLE w (r.get exp)) (encodeLE w (r.get des)) ok
    return .next (u.setGpr d (← decodeLE w bs))
  | .atomicCas128 ord ok b off => return .next (← t.cas128 ord (s.addr b off) ok)
  | .cpuRelax => return .next (t.recordEvent .cpuRelax)
  | .ioEmit src => return .next (t.recordEvent (.emit (r.get src)))
  | .mmioLoad w d addr => return .mmioRead w (r.get addr) d t
  | .mmioStore w addr val =>
    return .next (t.recordEvent (.mmioWrite w (r.get addr) (w.trunc64 (r.get val))))

end LambekBackend
