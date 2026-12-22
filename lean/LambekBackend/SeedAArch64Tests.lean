import LambekBackend.SeedAArch64
import LambekBackend.DecodeAArch64
import LambekSpec.ConcMachine
import LambekSpec.Verify
import LambekSpec.VerifyTests

namespace LambekBackend.SeedAArch64Tests
open LambekSpec

private def program (body : Expr) (n : Nat := 8) : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
    body, numVals := n, numCaps := 0, numPacks := 0 }
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

private def chunk (op : EffectOp) : Option A64Chunk := do
  let p := program (.step (.effect op) (.ret [] [] {}))
  let q ← (lowerSeedAArch64 p).toOption
  let [f] := q.funcs | none
  return f.chunk

-- Compare the entire sequence between the fixed prologue and epilogue.
private def body (op : EffectOp) : Option (List A64Instr) := do
  let code ← decodeStream (← chunk op).bytes
  return (code.drop 3).take (code.length - 6)

private def load (ty : AtomicTy PoolRef) (ord : SyncOrder) (ds := [2]) : EffectOp :=
  .atomicLoad ty ord .system 0 0 0 0 none none ds none

private def store (ty : AtomicTy PoolRef) (ord : SyncOrder) (xs := [1]) : EffectOp :=
  .atomicStore ty ord .system 0 0 xs 0 0 none none

private def widths : List (IntWidth × A64MemSize) :=
  [(.u8,.b8),(.u16,.h16),(.u32,.w32),(.u64,.x64)]

private def orders : List (SyncOrder × Bool × Bool) :=
  [(.relaxed,false,false),(.release,false,true),(.acquire,true,false),
   (.acqRel,true,true),(.seqCst,true,true)]

private def scalar (ty : AtomicTy PoolRef) (sz : A64MemSize) : Bool :=
  orders.all fun (ord,acq,rel) =>
    let read := if acq then A64Instr.ldar sz (.reg .x10) (.reg .x9)
                else .ldrUoff sz (.reg .x10) (.reg .x9) 0
    let write := if rel then A64Instr.stlr sz (.reg .x10) (.reg .x9)
                 else .strUoff sz (.reg .x10) (.reg .x9) 0
    body (load ty ord) == some [.ldur .x64 (.reg .x9) (.reg .x29) (-8), read,
                                .stur .x64 (.reg .x10) (.reg .x29) (-24)] &&
    body (store ty ord) == some [.ldur .x64 (.reg .x9) (.reg .x29) (-8),
                                 .ldur .x64 (.reg .x10) (.reg .x29) (-16), write]

#guard widths.all fun (w,sz) => scalar (.scalar w) sz
#guard scalar (.ptr 0 []) .x64

private def barrier (k : FenceKind) := EffectOp.fence k 0 [] []
#guard body (barrier .compiler) == some []
#guard body (barrier (.mem .acquire .system)) == some [.dmb .ishld]
#guard body (barrier (.mem .storeStore .system)) == some [.dmb .ishst]
#guard [SyncFenceKind.release,.acqRel,.seqCst].all fun k =>
  body (barrier (.mem k .system)) == some [.dmb .ish]
#guard body (barrier .globalExpedited) == some [.bl 0]
#guard (chunk (barrier .globalExpedited)).map A64Chunk.fixups ==
  some [⟨12,.branch26,.runtime "rt_global_barrier"⟩]
#guard body (.cpuRelax 0) == some [.yield]
#guard widths.all fun (w,_) =>
  let wait := EffectOp.atomicWaitEq w 0 0 1 0 0
  body wait == some [.ldur .x64 (.reg .x0) (.reg .x29) (-8),
                     .ldur .x64 (.reg .x1) (.reg .x29) (-16), .bl 0] &&
    (chunk wait).map A64Chunk.fixups == some [⟨20,.branch26,.runtime "rt_futex_wait_eq"⟩]

private def rmws : List AtomicRmwOp := [.add,.sub,.and,.or,.xor,.xchg]
#guard widths.all fun (w,sz) => orders.all fun (ord,acq,rel) => rmws.all fun op =>
  match body (.atomicRmw op w ord .system 0 0 1 (some 2) 0 0) with
  | some [_,_,.ldxr a x _ _,_,.stxr b y (.reg .x14) _ _,.cbnz .w32 (.reg .x14) (-3),_] =>
    a == sz && b == sz && x == acq && y == rel
  | _ => false

private def cas (ty : AtomicTy PoolRef) (weak : Bool) (succ fail : SyncOrder) : EffectOp :=
  match ty with
  | .pair128 _ => .atomicCas ty weak succ fail .system 0 0 [1,2] [3,4] [5,6] 7 0 0 none none none
  | _ => .atomicCas ty weak succ fail .system 0 0 [1] [2] [3] 4 0 0 none none none

#guard widths.all fun (w,sz) => orders.all fun (ord,acq,rel) =>
  [false,true].all fun weak =>
    match body (cas (.scalar w) weak ord .relaxed) with
    | some [_,_,_,.ldxr a x _ _,_,.bCond .ne 5,.stxr b y _ _ _,.cbnz .w32 _ (-4),
            .movz _ _ 1 0,.b 2,.movz _ _ 0 0,_,_] =>
      a == sz && b == sz && x == acq && y == rel
    | _ => false
#guard (body (cas (.ptr 0 []) false .release .acquire)).any fun code =>
  code.contains (.ldxr .x64 true (.reg .x10) (.reg .x9)) &&
  code.contains (.stxr .x64 true (.reg .x14) (.reg .x13) (.reg .x9))

#guard orders.all fun (ord,acq,rel) =>
  match body (load (.pair128 0) ord [1,2]), body (store (.pair128 0) ord [1,2]) with
  | some [_,.ldxp x _ _ _,.stxp false _ _ _ _,.cbnz .w32 _ (-2),_,_],
    some [_,_,_,.ldxp false _ _ _,.stxp y _ _ _ _,.cbnz .w32 _ (-2)] =>
    x == acq && y == rel
  | _, _ => false
#guard match body (cas (.pair128 0) false .release .acquire) with
  | some [_,_,_,_,_,.ldxp true _ _ _,_,.bCond .ne 7,_,.bCond .ne 5,
          .stxp true _ _ _ _,.cbnz .w32 _ (-6),_,.b 4,.stxp false _ _ _ _,
          .cbnz .w32 _ (-10),_,_,_,_] => true
  | _ => false

-- Both a multi-halfword frame size and the last slot exceed the
-- immediate fields. Check that the high halfword survives encoding.
#guard match lowerSeedAArch64 (program (.step (.pure (.const .u64 1) [] 8192)
    (.ret [8192] [] {})) 8193) with
  | .ok q => q.funcs.all fun f => (decodeStream f.chunk.bytes).any fun code =>
    code.contains (.movk .w64 (.reg .x15) 1 1) &&
    code.contains (.strUoff .x64 (.reg .x9) (.reg .x15) 0) &&
    code.contains (.ldrUoff .x64 (.reg .x0) (.reg .x15) 0)
  | _ => false

-- Match the public runtime contract on both sides of the relocation.
-- In particular the second result must survive a call that clobbers x1.
private def threadABI : Bool := Option.isSome do
  let ok := Expr.threadJoin 0 1 [1,2] [] {} (.ret [1,2] [] {})
  let p := program (.branch (.brSpawn 1 [] [] 0 0 0 1 {}) [ok,.trap 0])
  let some parent := p.funcs.head? | none
  let word : ValTy PoolRef := .bits (.int .u64)
  let child := { parent with id := 1, retVals := [word,word], body := .ret [1,2] [] {} }
  let q ← (lowerSeedAArch64 { p with funcs := [parent,child] }).toOption
  let [f,_] := q.funcs | none
  let [⟨_,.adrp21,.func 1⟩,⟨_,.addLo12,.func 1⟩,
       ⟨spawnOff,.branch26,.runtime "rt_spawn"⟩,
       ⟨joinOff,.branch26,.runtime "rt_join"⟩] := f.chunk.fixups | none
  let code ← decodeStream f.chunk.bytes
  let .bl 0 :: .cbz .w64 (.reg .x0) delta ::
      .stur .x64 (.reg .x0) (.reg .x29) (-8) :: _ := code.drop (spawnOff / 4) | none
  guard (code[spawnOff / 4 + 1 + delta.toNat]? == some (.brk 0))
  let .bl 0 :: .stur .x64 (.reg .x0) (.reg .x29) (-16) ::
      .ldur .x64 (.reg .x9) (.reg .x29) (-72) ::
      .stur .x64 (.reg .x9) (.reg .x29) (-24) :: _ := code.drop (joinOff / 4) | none
  return ()

#guard threadABI

private def linkedLater (f : A64Fixup) : Bool :=
  match f.kind, f.target with
  | .cond19, _ | _, .label _ | _, .pc .. => false
  | _, _ => true

def checkProg (p : Prog) : Bool := Option.isSome do
  let _ ← (verifyProg p).toOption
  let q ← (lowerSeedAArch64 p).toOption
  guard (q.main == p.main && q.funcs.map A64Func.id == p.funcs.map Func.id)
  guard (q.funcs.all fun f =>
    f.chunk.fixups.all linkedLater && (decodeStream f.chunk.bytes).any fun code =>
      !code.isEmpty && (encodeWords code).toOption.any fun bytes =>
        bytes.map UInt8.toNat == f.chunk.bytes.map UInt8.toNat)

#guard checkProg VerifyTests.vectorDispatch

end LambekBackend.SeedAArch64Tests
