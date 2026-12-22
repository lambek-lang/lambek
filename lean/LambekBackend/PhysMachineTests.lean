import LambekBackend.PhysMachine

namespace LambekBackend.PhysMachineTests
open LambekSpec

private def sample : PhysProg where
  statics := [{ id := 0, align := 8, bytes := List.replicate 8 0, relocs := [.fnPtr 0 7] }]
  externs := [{ id := 1, name := "putchar", cc := .sysv }]
  funcs := [{ id := 7, frameBytes := 96, maxAlign := 32, spillSlots := 1, instrs :=
    [.enterFrame 96 32, .storePrivateSpill 0 .rax, .storeMem .u16 .rsp 16 .rcx,
     .fence .release .system, .compilerFence, .loadPrivateSpill 0 .rdx, .leaveFrame 96 32, .ret] }]
  main := 7

theorem sample_entry : sample.fetch (sample.main, 0) = some (.enterFrame 96 32) := rfl

theorem markers_survive :
    sample.fetch (7, 3) = some (.fence .release .system) ∧
    sample.fetch (7, 4) = some .compilerFence ∧
    sample.fetch (7, 5) = some (.loadPrivateSpill 0 .rdx) := ⟨rfl, rfl, rfl⟩

theorem marker_kinds :
    [PhysInstr.compilerFence, .fence .acquire .system, .fence .release .system,
     .fence .acqRel .system, .fence .storeStore .system, .fence .seqCst .system,
     .fence .release .dma, .globalBarrier].map PhysInstr.zeroByteFence =
    [true, true, true, true, true, false, false, false] := rfl

private def runSteps (p : PhysProg) : Nat → PhysState → Option PhysState
  | 0, s => some s
  | n + 1, s => do
    let .next t ← stepPhys p s | none
    runSteps p n t

theorem marker_trace :
    (runSteps sample 2 { pc := (7, 3) }).map PhysState.traceRev =
      some [.compilerFence, .fence .release .system] := rfl

private def emptyMem : PhysMem := {}

theorem overwrite_in_place :
    let m := (emptyMem.writeSharedBytes 7 [1, 2, 3]).writeSharedBytes 8 [4]
    let f : XmmFile := {}
    let g := ((f.set .xmm2 [1]).set .xmm3 [2]).set .xmm2 [3]
    m.sharedBytes = [(7, 1), (8, 4), (9, 3)] ∧
    g.entries = [(.xmm2, [3]), (.xmm3, [2])] := ⟨rfl, rfl⟩

theorem read_only_boundaries :
    let m : PhysMem := { readOnlyRanges := [(6, 0), (8, 2)] }
    m.writable 6 2 = true ∧ m.store 7 .u16 42 = none ∧
    m.writable 9 1 = false ∧ m.writable 10 1 = true := ⟨rfl, rfl, rfl, rfl⟩

theorem spill_heap_same_index :
    let m := (emptyMem.writeSharedBytes 12 [1, 2]).writePrivateSpill 12 [3, 4]
    PhysMem.readBytes m.sharedBytes 12 2 = some [1, 2] ∧
    (m.writeSharedBytes 12 [5]).readPrivateSpill 12 = some [3, 4] := ⟨rfl, rfl⟩

theorem width_roundtrip (w : IntWidth) (v : UInt64) :
    (emptyMem.writeSharedBytes 8 (encodeLE w v)).read 8 w = some (w.trunc64 v) :=
  PhysMem.read_writeLE _ _ _ _

theorem narrow_store_keeps_neighbors :
    let m := emptyMem.writeSharedBytes 4 [0xaa, 0, 0, 0xbb]
    let t := m.writeSharedBytes 5 (encodeLE .u16 0x11223344)
    t.read 4 .u32 = some 0xbb3344aa ∧ t.read 5 .u16 = some 0x3344 ∧
    t.read 5 .u32 = none := ⟨rfl, rfl, rfl⟩

private def entry : PhysState :=
  let s : PhysState := { pc := (7, 0) }
  (((s.setGpr .rsp 4088).setGpr .rbp 77).setGpr .rax 42).setGpr .rcx 0x1234

theorem aligned32 : (entry.enterFrame 96 32).map PhysState.sp = some 3968 := rfl

theorem aligned64 : (entry.enterFrame 96 64).map PhysState.sp = some 3968 := rfl

theorem frame_roundtrip :
    (do
      let t ← entry.enterFrame 80 64
      let u ← t.leaveFrame 80 64
      return (t.sp, (t.gprs.get .rbp).toNat, u.sp, (u.gprs.get .rbp).toNat)) =
      some (3968, 4080, 4088, 77) := rfl

theorem stack_cell_and_spill :
    (do
      let t ← runSteps sample 7 entry
      return (t.sp, t.gprs.get .rdx, t.mem.read 3984 .u16, PhysMem.getByte t.mem.sharedBytes 3986)) =
      some (4088, 42, some 0x1234, none) := rfl

private def execute (is : List PhysInstr) (s : PhysState) : Option PhysState :=
  runSteps { funcs := [{ id := 0, instrs := is, spillSlots := 1 }], main := 0 } is.length s

theorem separate_banks :
    let bs := encodeSimdBytes ⟨.v128, .u64⟩ [11, 22]
    let s : PhysState := { mem := emptyMem.writeSharedBytes 32 bs }
    (do
      let t ← execute [.loadVec .v128 .xmm0 .rax 32, .storePrivateVec .v128 0 .xmm0,
        .loadPrivateVec .v128 0 .xmm15, .storeVec .v128 .rax 64 .xmm15] s
      return (t.gprs.get .rax, t.mem.read 64 .u64, t.mem.read 72 .u64,
        PhysMem.getByte t.mem.sharedBytes 80)) =
      some (0, some 11, some 22, none) := rfl

theorem atomic_guards :
    let s : PhysState := { mem := emptyMem.writeSharedBytes 0 [0, 1, 2, 3] }
    execute [.atomicLoad .u16 .acquire .rax .rbx 1] s = none ∧
    execute [.atomicStore .u16 .acquire .rbx 0 .rax] s = none ∧
    execute [.atomicCas128 .seqCst .r8 .rdi 8] s = none := ⟨rfl, rfl, rfl⟩

theorem locked_byte_add :
    (do
      let t ← execute [.movImm .rcx 2, .atomicRmw .add .u8 .acqRel .rdx .rax 1 .rcx]
        { mem := emptyMem.writeSharedBytes 0 [7, 255, 9] }
      return (t.gprs.get .rdx, PhysMem.readBytes t.mem.sharedBytes 0 3)) =
      some (255, some [7, 1, 9]) := rfl

theorem cas_high_byte_mismatch :
    (do
      let t ← execute [.movImm .rcx 0x1234, .movImm .rdx 0xabcd,
        .atomicCas .u16 .seqCst .rax .r8 .rdi 0 .rcx .rdx]
        { mem := emptyMem.writeSharedBytes 0 [0x34, 0x56] }
      return (t.gprs.get .rax, t.gprs.get .r8, t.mem.read 0 .u16)) =
      some (0x5634, 0, some 0x5634) := rfl

theorem cas128_read_only_tail :
    let m : PhysMem := { readOnlyRanges := [(31, 1)] }
    let s : PhysState := { mem := m.writeSharedBytes 16 (List.replicate 16 1) }
    execute [.atomicCas128 .seqCst .r8 .rdi 16] s = none := rfl

theorem cas128_halves :
    let s : PhysState := { mem := emptyMem.writeSharedBytes 16 (List.replicate 16 0) }
    (do
      let t ← execute [.movImm .rbx 5, .movImm .rcx 6,
        .atomicCas128 .seqCst .r8 .rdi 16, .atomicCas128 .acquire .r9 .rdi 16] s
      return (t.gprs.get .r8, t.gprs.get .r9, t.gprs.get .rax, t.gprs.get .rdx)) =
      some (1, 0, 5, 6) := rfl

private def packedSelect : Option (List UInt8) := do
  let m := (emptyMem.writePrivateSpill 1 (List.replicate 8 0xf0)).writePrivateSpill 4
    (List.replicate 8 0x0f)
  let m := (m.writePrivateSpill 2 (List.replicate 8 0xaa)).writePrivateSpill 5 (List.replicate 8 0xaa)
  let m := (m.writePrivateSpill 3 (List.replicate 8 0x55)).writePrivateSpill 6 (List.replicate 8 0x55)
  let t ← execute [.spillSimd (.select .v128) [[1,4],[2,5],[3,6]] [0,7]] {pc := (0,0),mem := m}
  return (← t.mem.readPrivateSpill 0) ++ (← t.mem.readPrivateSpill 7)

example : packedSelect = some (List.replicate 8 0xa5 ++ List.replicate 8 0x5a) := by decide +kernel

end LambekBackend.PhysMachineTests
