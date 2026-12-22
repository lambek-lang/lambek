import LambekBackend.PhysMachineTSOProof
import LambekBackend.PhysMachineA64

namespace LambekBackend.PhysMachineTSOTests
open LambekSpec TsoLitmus

-- Later stores shadow only the bytes they cover.
#guard readTso { sharedBytes := [(3,0x44)] }
  [⟨0,[0x11,0,0x33]⟩,⟨1,[0x22]⟩] 0 .u32 == some 0x44332211

#guard match runTso (sb false) (initial 1) sbSchedule with
  | some { threads := [l,r], mem := m, .. } =>
    l.phys.pc.2 == 2 && r.phys.pc.2 == 2 && l.phys.gprs.rax == 0 && r.phys.gprs.rax == 0 &&
    m.read 0 .u8 == some 1 && m.read 1 .u8 == some 1
  | _ => false

#guard (runTso (sb true) (initial 1) [.issue 0,.issue 0]).isNone
#guard tsoSafe (sb true) sbOK 8 (initial 1)
#guard tsoSafe mp mpOK 8 (initial 42)

-- The release marker retires with data still in flight. The first flush
-- publishes only the data. A reader can later take the flag and read 42.
private def queued : List TsoAction := [.issue 0,.issue 0,.issue 0]
#guard match runTso mp (initial 42) (queued ++ [.flush 0]) with
  | some s => s.mem.read 0 .u8 == some 42 && s.mem.read 1 .u8 == some 0
  | _ => false
#guard match runTso mp (initial 42) (queued ++ [.flush 0,.flush 0,.issue 1,.issue 1,.issue 1]) with
  | some { threads := [_,r], .. } => r.phys.gprs.rdx == 1 && r.phys.gprs.rax == 42
  | _ => false

private def pending : TsoThread := { thread 0 7 with buf := [⟨0,[42]⟩] }

private def issue (i : PhysInstr) (t : TsoThread := pending) :=
  issueTso (program [i] []) (initial 1).mem [] t

#guard [PhysInstr.compilerFence,.fence .acquire .system,.fence .release .system,
    .fence .acqRel .system,.fence .storeStore .system].all fun i =>
  match issue i with
  | some u => u.thread.buf == pending.buf && u.mem.read 0 .u8 == some 0
  | none => false

#guard [PhysInstr.fence .acquire .dma,.fence .seqCst .system,.globalBarrier,
    .atomicStore .u8 .seqCst .rbx 0 .rcx,.atomicRmw .add .u8 .relaxed .rax .rbx 0 .rcx,
    .atomicCas .u8 .seqCst .rax .rdx .rbx 0 .rax .rcx,
    .atomicCas128 .seqCst .r8 .rbx 0].all fun i => i.drains && (issue i).isNone

#guard match issue (.atomicStore .u8 .seqCst .rbx 0 .rcx) (thread 0 7) with
  | some u => u.thread.buf.isEmpty && u.mem.read 0 .u8 == some 7
  | none => false

#guard match issue (.atomicStore .u8 .release .rbx 0 .rcx) with
  | some u => u.thread.buf == [⟨0,[42]⟩,⟨0,[7]⟩] && u.mem.read 0 .u8 == some 0
  | none => false

#guard match issue (.atomicLoad .u8 .seqCst .rax .rbx 0) with
  | some u => u.thread.phys.gprs.rax == 42 && u.thread.buf == pending.buf
  | none => false

#guard match runTso (program [.storeMem .u8 .rbx 0 .rcx,.loadMem .u8 .rax .rbx 0,
    .ioEmit .rax,.ret] []) {threads := [thread 0 7]}
    [.issue 0,.issue 0,.issue 0,.issue 0,.flush 0] with
  | some s => s.halted && s.trace == [7]
  | none => false

private def mpResult (release dep : Bool) (choice : Nat) :=
  A64Litmus.path (A64Litmus.initial release dep) [0,0,0,choice] >>= A64Litmus.outcome

#guard mpResult false false 1 == some (2,1,0)
#guard mpResult true false 1 == some (2,1,0)
#guard mpResult false true 1 == some (2,8,0)
#guard mpResult true true 0 == some (2,8,42)
#guard (mpResult true true 1).isNone
#guard A64Litmus.safe 4 (A64Litmus.initial true true)

-- An acquire orders even an independent address. DMB ISHLD after an
-- ordinary flag load has the same effect for this publication.
private def ordered (reader : List A64Instr) : A64State :=
  let s := A64Litmus.initial true false
  {s with threads := s.threads.map fun t =>
    if t.tid = 1 then {t with code := reader ++ [.ldrUoff .x64 (.reg .x5) (.reg .x0) 0]} else t}

#guard (A64Litmus.path (ordered [.ldar .x64 (.reg .x4) (.reg .x1)]) [0,0,0,1]).isNone
#guard (A64Litmus.path (ordered [.ldrUoff .x64 (.reg .x4) (.reg .x1) 0,.dmb .ishld])
    [0,0,0,0,1]).isNone

-- A syntactic zero computed from the flag still carries its event ID.
-- Replacing it by a fresh constant removes the dependency.
private def indexed (zero : A64Instr) : A64State :=
  let s := A64Litmus.initial true false
  let code := [A64Instr.ldrUoff .x64 (.reg .x4) (.reg .x1) 0, zero,
    .ldrReg .x64 (.reg .x5) (.reg .x0) (.reg .x6)]
  { s with threads := s.threads.map fun t => if t.tid = 1 then { t with code } else t }

private def depZero := indexed (.eorReg .w64 (.reg .x6) (.reg .x4) (.reg .x4))
private def freshZero := indexed (.movz .w64 (.reg .x6) 0 0)
#guard (A64Litmus.path depZero [0,0,0,0,0] >>= A64Litmus.outcome) == some (3,1,42)
#guard (A64Litmus.path depZero [0,0,0,0,1]).isNone
#guard (A64Litmus.path freshZero [0,0,0,0,1] >>= A64Litmus.outcome) == some (3,1,0)

private def racer (tid : Nat) (desired : UInt64) : A64Thread :=
  { tid, gprs := fun r => if r = .x2 then desired else 0
    code := [.ldxr .x64 false (.reg .x1) (.reg .x0),
      .stxr .x64 false (.reg .x3) (.reg .x2) (.reg .x0)] }

private def race : A64State := ⟨[⟨1,0,5,0,.x64⟩],[racer 0 7,racer 1 9]⟩

-- Two reservations on version 1. The second core wins and invalidates
-- the first, which subsequently fails without adding a version.
#guard match A64Litmus.path race [0,1,1] with
  | some ⟨m :: _,[l,r]⟩ => m.val == 9 && r.gprs .x3 == 0 && l.excl.isNone && r.excl.isNone
  | _ => false
#guard match A64Litmus.path race [0,1,1,0] with
  | some ⟨[m,_],[l,r]⟩ => m.id == 2 && m.val == 9 && l.gprs .x1 == 5 &&
    l.gprs .x3 == 1 && r.gprs .x3 == 0
  | _ => false

end LambekBackend.PhysMachineTSOTests
