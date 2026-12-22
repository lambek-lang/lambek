import LambekText.ParseLirt
import LambekText.PrintLirt
import LambekBackend.EmitWasm
import LambekBackend.SeedAArch64Tests
import LambekBackend.Native.Tests
import LambekBackend.Native.V1V2Tests
import LambekBackend.Native.V3V4Tests
import LambekBackend.Native.ValMach

namespace LambekFixtureTests.Backend
open LambekSpec LambekBackend

private def arches := [ArchId.x86_64, .aarch64]

namespace Wasm

private def emits (p : Prog) : Bool :=
  (emitWasm p).toOption.any fun bs =>
    (bs.take 8).map UInt8.toNat == [0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00] && bs.length > 8

private def fixture (src : String) : Bool :=
  (LambekText.parseLirt src).toOption.any emits

#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")

private def rejectsSpawn (src : String) : Bool := Option.isSome do
  let p ← (LambekText.parseLirt src).toOption
  let _ ← (verifyProg p).toOption
  guard p.usesThreads
  let .error msg := emitWasm p | none
  guard (msg = "Wasm requires Solo (brSpawn/threadJoin unsupported)")

#guard rejectsSpawn (include_str "../../examples/m2/stack_borrow_spawn.lirt")

end Wasm

namespace SeedAArch64

private def fixture (src : String) : Bool :=
  (LambekText.parseLirt src).toOption.any SeedAArch64Tests.checkProg

#guard fixture (LambekText.printLirt VerifyTests.vectorDispatch)

private def wide := include_str "../../examples/m1/wide_take_bytes.lirt"
#guard fixture wide
#guard (LambekText.parseLirt wide).toOption.any fun p => !p.usesAddrObs

#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt")
#guard fixture (include_str "../../examples/m2/mp_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/sb_relaxed.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/iriw_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/iriw_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/arc_poolro_4th.lirt")
#guard fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt")

end SeedAArch64

namespace MSSA

open LambekBackend.MSSASanity

private def fixture (input : String) (c : RawChoice := {}) : Bool :=
  (LambekText.parseLirt input).toOption.any fun p => agrees p c

#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt") { allocSuccess := false }
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard (LambekText.parseLirt (include_str "../../examples/m1/box.lirt")).toOption.any fun p =>
  agrees p {} true

end MSSA

namespace Native

private def both (p : Prog) (opt := true) := arches.all fun a =>
  (compileNative a p [] opt).toOption.any fun r => checkPhys a r.allocated r.phys

private def fixture (input : String) := (LambekText.parseLirt input).toOption.any fun p => both p

#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/arc_poolro_4th.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/iriw_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/iriw_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt")
#guard fixture (include_str "../../examples/m2/mp_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/sb_relaxed.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt")

#guard fixture (include_str "../../examples/m2_hw/epoch_rcu_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/mp_dep_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_relaxed_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_seqcst_hw.lirt")

#guard arches.all fun a => Option.isSome do
  let p ← (LambekText.parseLirt (include_str "../../examples/m1/array.lirt")).toOption
  let r ← (compileNative a p).toOption
  let f ← r.phys.funcs.head?
  let code := f.blocks.flatMap (·.code)
  guard (code.any fun | .xv (.loadMemSib ..) | .av (.ldrRegScaled ..) => true | _ => false)
  guard (code.any fun | .xv (.storeMemSib ..) | .av (.strRegScaled ..) => true | _ => false)
  if a == .x86_64 then
    let (_,pos,_,chunk) ← (Phys.xfunc f).toOption
    guard (chunk.bytes.length % 16 == 0)
    let headers := f.blocks.filter fun b => match b.code with | .align16::_ => true | _ => false
    guard (headers.length == 2 && headers.all fun b =>
      (pos.lookup (f.id,b.id)).any fun n => (LinuxSyscalls.nativeBundle.bytes.length+n)%16 == 0)
  return ()

open LambekBackend.NativeTests (native32)

private def targets32 := [ArchId.thumbv8m,.armv6,.riscv32]

private def fixture32 (input : String) := (LambekText.parseLirt input).toOption.any fun p =>
  targets32.all fun a => (native32 a p).isSome && (native32 a p true).isSome

#guard fixture32 (include_str "../../examples/w32/box.lirt")
#guard fixture32 (include_str "../../examples/w32/option_box.lirt")
#guard fixture32 (include_str "../../examples/w32/stack_align32.lirt")

private def allCode (p : NativeArtifact) :=
  p.phys.funcs.flatMap fun f => f.blocks.flatMap NativeBlock.code

#guard targets32.all fun a => Option.isSome do
  let src ← (LambekText.parseLirt (include_str "../../examples/w32/vtable.lirt")).toOption
  let p ← native32 a src
  guard ((allCode p).any fun
    | .a32 (.word (.blx .r12)) | .t2 (.raw (.blx .r12)) | .rv (.word (.jalr .x1 .x5 0)) => true
    | _ => false)
  let f ← p.phys.funcs.head?
  match a with
  | .thumbv8m =>
    let (_,_,_,c) ← (Phys.t2func f).toOption
    guard (c.fixups.map T2Fixup.kind == [.movw16,.movt16])
  | .armv6 =>
    let (_,_,_,c) ← (Phys.a32func f).toOption
    guard (c.fixups.map Arm32Fixup.kind == [.pcAdd3,.pcAdd2,.pcAdd1,.pcAdd0])
  | .riscv32 =>
    let (_,_,_,c) ← (Phys.rv32func f).toOption
    guard (c.fixups.map RV32Fixup.kind == [.pcrelHi20,.pcrelLo12I])
  | _ => none

#guard Option.isSome do
  let src ← (LambekText.parseLirt (include_str "../../examples/w32/box.lirt")).toOption
  let p ← native32 .armv6 src
  let is := ((allCode p).filterMap fun | .a32 x => some x | _ => none).dropWhile
    (· != .word (.cmpImm .r1 0 4))
  guard (is.take 3 == [.word (.cmpImm .r1 0 4),.word (.movImm .cc .r1 0 0),
    .symBranch true (.runtime "rt_alloc_aligned")])

end Native

namespace Selection

open LambekBackend.V1V2Tests (run)

private def both (p : Prog) := arches.all fun arch => (run arch p).isSome
private def fixture (input : String) := (LambekText.parseLirt input).toOption.any both

#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/arc_poolro_4th.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/iriw_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/iriw_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt")
#guard fixture (include_str "../../examples/m2/mp_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/sb_relaxed.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt")
#guard fixture (include_str "../../examples/m2_hw/epoch_rcu_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/mp_dep_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_relaxed_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_seqcst_hw.lirt")

private def instructions (p : CapMachProg) :=
  (V2.trace p).filterMap fun
    | .instr i _ => some i
    | _ => none

private def selected (arch : ArchId) (input : String) : Option CapMachProg := do
  let src ← (LambekText.parseLirt input).toOption
  run arch src

private def fences (p : CapMachProg) :=
  (instructions p).filterMap fun
    | .fence k => some k
    | _ => none

-- An explicit gaining fence upgrades register 2 to an independent register.
-- The relaxed read adds no barrier of its own.
#guard arches.all fun arch =>
  (selected arch (include_str "../../examples/m2/mp_dep_fence.lirt")).any fun p =>
    fences p == [.mem .acquire .system] && (instructions p).contains (.depPreserve [0] [2]) &&
      (instructions p).any fun
        | .atomicLoad .u64 .relaxed _ 2 true m => m.scope == .system
        | _ => false

-- The hardware reader uses the dependent address directly.
#guard (selected .aarch64 (include_str "../../examples/m2_hw/mp_dep_hw.lirt")).any fun p =>
  let ops := instructions p
  (fences p).isEmpty && ops.contains (.depPreserve [10] [11]) &&
    ops.any fun
      | .load .u64 (.baseDisp 11 0) 13 true true _ => true
      | _ => false

#guard (selected .x86_64 (include_str "../../examples/m2/arc_poolro_4th.lirt")).any fun p =>
  p.funcs.any fun f => f.roPtrs.contains 3 && (instructions p).any fun
    | .load _ _ _ true _ m => m.ptr == 3 && !m.capDeps.isEmpty
    | _ => false

#guard arches.all fun arch =>
  (selected arch (include_str "../../examples/m1/array.lirt")).any fun p =>
    (instructions p).any fun
      | .leaAddr (.sib _ _ 8 0) _ => true
      | _ => false

-- The chase reads through two spatial splits. The initializer writes
-- through the same shape of split, so none of its pointers are immutable.
#guard (selected .x86_64 (include_str "../../examples/forest_chase/lbk_forest_bench.lirt")).any fun p =>
  p.funcs.any (fun f => f.id == 1 && f.roPtrs.isEmpty) &&
  p.funcs.any (fun f => f.id == 2 && f.roPtrs.contains 0 && f.roPtrs.contains 17) &&
  (instructions p).any fun
    | .load .u32 _ 19 true false m => m.ptr == 17 && m.capDeps == [6]
    | _ => false

end Selection

namespace Allocation

open LambekBackend.V3V4Tests (pipeline)

private def both (p : Prog) := arches.all fun arch => (pipeline arch p).toOption.isSome
private def fixture (input : String) := (LambekText.parseLirt input).toOption.any both

#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/arc_poolro_4th.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/iriw_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/iriw_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt")
#guard fixture (include_str "../../examples/m2/mp_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/sb_relaxed.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt")
#guard fixture (include_str "../../examples/m2_hw/epoch_rcu_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/mp_dep_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_relaxed_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_seqcst_hw.lirt")

end Allocation

namespace Machine

open LambekBackend.ValMach.Tests (edit)

private def selected (p : Prog) (plan : CertLivePlan := []) : Option MSSAProg := do
  return eraseProg (scheduleProg (← (selectProg .x86_64 p [] plan).toOption) false)

private def fixture (input : String) (plan : CertLivePlan := []) : Bool :=
  (LambekText.parseLirt input).toOption.any fun p => (selected p plan).any (checkMach p · plan)

#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/forest_chase/lbk_forest.lirt")
#guard fixture (include_str "../../examples/forest_chase/lean_forest.lirt")
#guard fixture (include_str "../../examples/forest_chase/isa_forest.lirt")
#guard fixture (include_str "../../examples/forest_chase/lbk_forest.lirt") [(2,[0,0],0)]

private def rejects (p : Prog) (change : MSSAExpr → MSSAExpr) : Bool :=
  (selected p).any fun m => checkMach p m &&
    !checkMach p { m with funcs := m.funcs.map fun g => { g with body := change g.body } }

#guard (LambekText.parseLirt (include_str "../../examples/m1/fib.lirt")).toOption.any fun p =>
  rejects p (edit fun | .alu a w x y d => some (.alu a w y x d) | i => some i) &&
  rejects p (edit fun | .alu _ w x y d => some (.alu .xor w x y d) | i => some i) &&
  rejects p (edit fun | .aluImm a w n x d => some (.aluImm a w (n+1) x d) | i => some i) &&
  rejects p (edit fun | .ioEmit _ => none | i => some i) &&
  [MSSAInstr.parCopy (.edge []), .spillStore 0 0 .gpr .v128, .spillLoad 0 0 .gpr .v128,
   .rematReload 0 (.imm 1), .atomicWaitEq .u64 (.baseDisp 0 0) 1 ⟨0,8,.system,false⟩,
   .simdOp (.splat ⟨.v128,.u64⟩) [0] 1 [], .mmioLoad .u64 0 1].all fun i =>
    rejects p (.step i ·)

#guard (LambekText.parseLirt (include_str "../../examples/m1/box.lirt")).toOption.any fun p =>
  rejects p (edit fun | .store .. => none | i => some i)

#guard (LambekText.parseLirt (include_str "../../examples/forest_chase/lbk_forest.lirt")).toOption.any fun p =>
  (selected p [(2,[0,0],0)]).any fun m =>
    !checkMach p m && !checkMach p m [(2,[0,0],1)] && !checkMach p m [(2,[0,0],0),(2,[0,0],0)]

end Machine

end LambekFixtureTests.Backend
