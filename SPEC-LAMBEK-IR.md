# LambekIR — normative definitions and propositions

A typing context `Γ ∣ Δ` pairs Cartesian values Γ with strictly linear
separating capabilities Δ. Values are immutable SSA registers or zero-slot
witnesses. Capabilities occupy zero physical bits and must be threaded exactly
once. Contraction and weakening of eternal (`imm`) capabilities are explicit
(`dupImm`, `dropImm`). Surface affine and relevant types elaborate above this
calculus.

This specification is self-contained and defines the syntax, type system,
operational semantics, codecs, optimization pipeline, and backend verification
guarantees of LambekIR. The grammar gives ordered fields, with `[T]` for lists
and `T?` for options. Sections 1–4 define the core calculus and static verifier;
Section 5 covers sequential semantics, codecs, and baseline target models;
Section 6 summarizes the proved soundness, optimization, certificate, and
compilation theorems alongside the remaining open obligations; Section 7
collects the machine-checked [Lean interfaces](#7-checked-lean-interfaces).

**Trusted computing base.** `LambekCheck` audits every `.lean` module under
`LambekSpec`, `LambekBackend`, and `LambekProof` (enforced by a fail-closed
directory walk), including private definitions, generated declarations, and
tests. Each audited declaration must have its transitive axiom closure
contained in the standard Lean 4 axioms `{propext, Classical.choice,
Quot.sound}`, with no `Mathlib`, `sorry`, `admit`, custom axioms,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, user-written
`unsafe`/`partial`, or compiled-code overrides (`@[implemented_by]`,
`@[extern]`, `@[export]`, `@[init]`, `@[builtin_init]`). Every executable `def`
across those modules must additionally satisfy `!Lean.isNoncomputable` and have
a `Quot`-free LCNF `.base` body. Independently, `LambekX86Check` imports
`X86.Proofs.Proved` and `X86User.Proofs.Proved` (upstream `X86.checkProved`)
and audits every module under `LambekX86Proof` with the same `X86.checkProved`
invariants (using a shared-visited worklist DFS) plus the same
computability/LCNF check to connect certified x86-64 Linux ELF images to the
external `x86-model` ISA semantics. Executable linkers, object writers, host
emitters, frontends, standalone proof checkers, VMs, CLIs, and runtime stubs
(`LambekOracles`, `LambekEmit`, `LambekExtract`, `LambekLang`, `LambekKernel`,
`LambekVM`, `LambekTool`, `runtime/`) lie outside `LambekCheck`.

## 1. Scalar foundation

**Definition 1.1 — Representations.** `IntWidth` has cases `u8`, `u16`, `u32`,
`u64` of 1, 2, 4, 8 bytes. `BitsRep` is `int w`, `vec sh` or `float w`.
A `SimdShape` pairs `v128`, `v256` or `v512` with an integer lane width.
The lane count is the vector byte size divided by the lane byte width.
`FloatWidth` reserves `f32` and `f64`. Natural alignment equals byte size.

Each program chooses a `WordWidth` W. The default `w64` admits every
`BitsRep`. The `w32` profile admits only `u8`, `u16` and `u32`. A native word
has type `W.intWidth`, occupies `W.byteWidth` bytes, and ranges over
`[0, W.maxAddr)`. Common ABI register floors are `argGprFloor = 6`,
`argVecFloor = 8` for `w64` and `4`, `0` for `w32`. A stored pack slot or
relocation occupies one native word. The word width is constant across calls,
threads and heap updates.

**Proposition 1.2 — Little-endian round trips.** Encoding writes exactly
`w.byteWidth` low bytes, least significant first. Decoding accepts exactly that
length. The laws `decodeLE_encodeLE` and `encodeLE_decodeLE` are inverse up to truncation,
which is the identity at `u64`.

**Definition 1.3 — Scalar operations.** Let `n = w.bitWidth`, `M = 256^w.byteWidth`,
`S = 2^(n−1)`, `a = x.toNat mod M`, `b = y.toNat mod M` and `k = b mod n`.
Results are reduced modulo M before conversion to `UInt64`, except that `sext`
extends the signed pattern to the program’s native word width.

- `UnOp` comprises `bnot`, `trunc`, `sext`, `clz`, `ctz`, `bswap` and `popcnt`.
  Complement is `M−1−a`. `clz` and `ctz` count leading and trailing zero bits
  within the low `n` bits (returning `n` for zero); `bswap` reverses the
  `w.byteWidth` low bytes; `popcnt` counts set bits in the low `n` bits.
- `AluOp` comprises `add sub mul umulhi smulhi and or xor shl shr sar rol ror eq lt le slt sle`.
  Subtraction computes `a+M−b`. `umulhi` computes `⌊(a·b)/M⌋` and `smulhi`
  computes the high `n` bits of the signed `2n`-bit product reduced modulo `M`.
  Shifts use `k`. For `sar` with `a ≥ S`, OR the logical right shift with
  `M−2^(n−k)`. Rotations wrap displaced bits around the `n`-bit word. Both
  return `a` at `k = 0`. Comparisons yield `0` or `1`. Signed order compares
  the unsigned patterns after flipping their sign bits.
- `select w` takes a condition integer of any admitted width and two `w`-bit
  operands, returning the first operand truncated to `w` when the condition is
  nonzero and the second otherwise.
- `divNz` takes a nonzero native word divisor. Signed division truncates toward
  zero and a nonzero remainder has the dividend's sign. For patterns
  `W.halfAddr` and `W.maxAddr−1`, the signed quotient is `W.halfAddr` and
  the remainder is `0`.
- `AtomicRmwOp` computes the new pattern by `xchg` (`b`), `add`, `sub`, `and`,
  `or` or `xor`. The optional result register receives the old pattern.

**Definition 1.4 — SIMD.** `SimdValWf sh xs` requires exactly `sh.laneCount`
lanes, each fixed by `sh.lane.trunc64`. Lane zero starts at the lowest address.
Each lane uses the little-endian scalar codec. Decoding after encoding is the
identity on well-formed vectors. Successful decoding determines the bytes
uniquely. The operations reject ill-formed operands and out-of-range lane indices.

- `SimdBinOp` comprises wrapping arithmetic (`add`, `sub`, `mul`, `hadd`),
  saturating arithmetic (`uaddSat`, `usubSat`, `saddSat`, `ssubSat`), high-half
  multiplies (`umulhi`, `smulhi`), bitwise logic (`and`, `or`, `xor`, `andnot`
  as `~a & b`), extrema (`umin`, `umax`, `smin`, `smax`), and lane comparisons
  (`eq`, `lt`, `slt`, yielding all-ones `sh.laneMask` or `0` per lane).
  `hadd` concatenates the adjacent pair sums of the left operand and then the
  right operand.
- `SimdShiftOp` (`shl`, `shr`, `sar`) reduces the scalar shift count modulo the
  lane width.
- `SimdOp` comprises `bin`, `shift`, `splat`, `extract`, `insert`, `hsum`,
  `bitcast` (preserving total vector byte width), `permute` (byte-level
  pullback with out-of-range indices zero-extended), `alignr` (byte window at
  `0 < imm < w.byteSize` across `a ++ b`), `clmul` (64-bit carryless polynomial
  multiplication over `𝔽₂[x]` per 128-bit lane pair selected by `imm`),
  `bitmask` (lane sign bits packed into a native word), `widen` (low/high half
  signed or unsigned lane widening for `lane ≠ u64`), `narrow` (wrapping or
  signed/unsigned saturating narrowing across two vectors for `lane ≠ u8`),
  `dot4` (four-byte unsigned × signed/unsigned dot product into `u32` lanes),
  and `select` (bitwise byte-vector blend `(m & a) | (~m & b)`).
- Portable 128-bit SIMD operations require no ISA feature capability;
  `clmul v128` requires `[pclmul]`; 256-bit operations require `[avx2]`
  (`[avx2, vpclmul]` for `clmul`); 512-bit operations require `[avx512]`
  (`[avx512, vpclmul]` for `clmul`).

## 2. Nominal indices and partial commutative monoid

**Definition 2.1 — Names and substitution** (`LambekSpec.Index`).
`NomSort` ranges over `cell pool brand pack handle stack`. `NomMap α` has six
concrete fields of type α in that order. `get` and `set` select a field by sort.
Freshness, substitution and instantiation stability quantify over the sort.
Position and share expressions are separate indices.

```text
DeclPool ::= static | param idx
PackPool ::= static | param idx | local r
PoolRef  ::= static | var r
PosExpr  ::= var p | offset p k
```

Parameters use zero-based indices. `static` is a distinct atom. `DeclPool` scopes
layout fields, `PackPool` distinguishes outer parameters from arm-local pools,
and `PoolRef` scopes function signatures and bodies. Positions count bytes.

| Record | Ordered components and scope |
|---|---|
| `NomQuant` | `cells pools packs handles pos` bind fresh existentials. Brands, stack names and shares cannot occur as binders here. |
| `ExistsWits` | Exactly the five binder lists paired with witnesses of type `CellVar PoolRef PackVar HandleVar PosExpr`, respectively. |
| `FuncQuant` | `forallNoms` with empty stack component, `forallPos`, `forallShares`, then flat return `existsQuant`. |
| `CallSubst` | Universal substitutions for `cells pools brands packs handles pos shares`. Pool, position and share targets are `PoolRef PosExpr ShareExpr`. Stack names stay local. |

**Definition 2.2 — Permissions** (`LambekSpec.PCM`). A `PosDyadic` is an odd
positive numerator over a power of two, at most one. A `ShareExpr` is a nonempty
sum of an optional positive dyadic constant and strictly sorted variables with
positive `PosDyadicCoeff` coefficients. Interpret shares in `(0, 1]`.

```text
Perm       ::= empty | uninit | share d | atomic d obj | imm
ReadPerm   ::= share s | imm
MemPerm    ::= uninit | read ReadPerm
PoolMode   ::= rw | ro sync
PackOwner P ::= own | ro r
EffectKind ::= io | exit | mmio | tau | sync
IsaFeat    ::= cx16 | avx2 | fma3 | avx512 | neon | ssse3 | pclmul | vpclmul | vnni | popcnt
Key        ::= slot ℓ off | baseOwn ℓ | poolCap r | poolDead r | reclaim r ℓ off
             | brand r | effect e tid | feat f | opaqueCap oid tag
             | stackTop tid frameId | stackFrame ℓ | threadHandle tid
```

`empty` is the unit. Ordinary shares add when the sum is at most one. Atomic
shares add under the same bound only for the same object. `imm • imm = imm`.
All remaining non-unit products are undefined. In particular `uninit` and
`share 1` are exclusive. A world is a canonical `SortedFinMap Key Perm` with
unit entries omitted and pointwise partial composition. A fresh `frameId`
distinguishes simultaneous activations on one thread.

**Proposition 2.3 — Framing.** Write `a • b = c` for `PCM.op a b = some c`.
The operation is commutative and associative including undefined products.
A frame-preserving update `PCM.FPU a b` requires a product `b • f` for every
frame f admitting `a • f`. Exclusivity suffices. Cancellation applies only
where justified, since `imm` is idempotent. `WorldPerm.slotRange_split`
partitions contiguous bytes at any interior point or endpoint.
`WorldPerm.slotRange_op` lifts a permission product over the same byte range.

**Proposition 2.4 — Instantiation stability.** `InstStable Γ i j` asserts
agreement on all six nominal domains, positions and shares visible in Γ.
Setting a fresh name preserves agreement on Γ. Evaluation of a substituted
name agrees when the substitution is closed and the source is in scope or
in its domain. Closed positions and shares evaluate identically, including
failure. Stack names are invariant under call substitution.

## 3. Bunched types and storage

**Definition 3.1 — Types** (`LambekSpec.Syntax`). The same grammar is
parametric in pool atoms `P ∈ {DeclPool, PackPool, PoolRef}`. Here `ty` denotes
`ElemTy P`, `pools` denotes `[P]`, `o` denotes `Owner P`, `m` denotes `MemPerm`,
`p` in permission positions denotes `ReadPerm`, and `s` denotes `ShareExpr`.

```text
Owner P    ::= cell c | pool r dep
SlotRep    ::= word isNz | ptr | optPtr
DiscSpec   ::= unit | tag off w | nicheZero off
PackDisc   ::= unit | tag | nicheNull idx | nicheZero idx
ElemTy P   ::= bits rep align1 | data tid pools | pack pid pools reps
AtomicTy P ::= scalar w | pair128 tid | ptr pid pools

ValTy P ::= bits rep | nz | fnPtr sid | closure r sid envPoolIdx extraPools
          | mmioPtr w | ptr ty o lo hi | len stride lo hi | idx stride lo hi
          | cut stride lo hi | isOne stride lo hi | eqPos p1 p2 | ltPos lo hi
          | align c pos a | packTag pid pools pv owner
          | packSlot pid pools pv idx dep owner | threadId hVar

CapTy P ::= mem ty c lo hi m | pad c lo hi m
          | tagTok tid armIdx c lo hi discOff discLen m | base c lo hi
          | poolCap r p mode | poolDead r | reclaim r ty c lo hi m | brand r
          | packCap pid pools pv | stackTop depth st
          | stackFrame c lo hi prevDepth paddedBytes align prev next
          | effect e | feat f | opaque oid tag s send
          | atomic atomicTy c lo hi s | threadHandle hVar fn subst
```

Ranges are half-open byte intervals `[lo, hi)`. `len`, `idx` and `cut` use
positive strides, with indices strictly below length and cuts at most length.
`isOne` witnesses `hi−lo = stride`, `eqPos` witnesses positional equality,
`ltPos lo hi` witnesses `lo < hi`, and `align c pos a` witnesses that
power-of-two `a` divides `base(ℓ_c)+pos`. These four witnesses take zero slots.
`feat` has eternal permission. A `pair128` requires `w64` and a closed 16-byte Pod layout
aligned to 16 and `feat cx16`. An atomic pointer uses a Cartesian single-slot
`ptr` or `optPtr` pack of pool arity at most one.

**Definition 3.2 — Layout and existential packages.**

```text
FieldLayout     = (off, ty : ElemTy DeclPool)
ArmLayout       = (fields : [FieldLayout], pads : [Nat × Nat])
ContainerLayout = (byteSize, align, disc : DiscSpec, arms : [ArmLayout], poolArity)
PackArm         = (existsQuant : NomQuant, valTypes : [ValTy PackPool],
                   zeroValWits : [ValTy PackPool], hiddenCaps : [CapTy PackPool])
PackDecl        = (poolArity, disc : PackDisc, slotCount, arms : [PackArm], isSend, isSync)
Schema          = [TypeId × ContainerLayout]
PackTable       = [PackId × PackDecl]
SigTable        = [SigId × FuncSig]
```

**Validity 3.3 — Geometry and storage.**

1. Inline `data` edges are acyclic. Recursion crosses `pack`. Compute `isCopy`,
   `isPod`, `isSend` and `isSync` structurally for elements. A pack is Cartesian
   iff all arms have empty `hiddenCaps`. Check pack `isSend` and `isSync`
   coinductively across the table. Arm existentials exclude handles.
   `zeroValWits` contains only `isOne`, `eqPos`, `ltPos` and `align`.
   Zero-slot `.unit` packs are permitted only when linear (`!isCopy`) and are
   non-storable. `packShape` forwards null and zero niches recursively through
   acyclic `.unit` packs (`dep = false`, `owner = own`), and `Verify.geometry`
   resolves `nicheZero` recursively across acyclic `.unit` inline layouts and
   multi-slot stored packs.
2. `storableKind?` requires `slotCount ≠ 0` and admits `unit`, `nicheNull idx`
   and `nicheZero idx` with a pointwise join of slot representations across
   arms. Unused arm-0 slots accept zero for `word false` and null for `optPtr`.
   Unused `ptr` and `word true` slots are invalid.
3. Each stored pool pointer requires a nonempty range proof (`isOne`, `ltPos`,
   `idx` or `lo.delta < hi.delta`). At each byte offset `W.byteWidth*j`, all pointer arms
   agree on one target `DeclPool`. Only Cartesian packs can store outer pool
   parameter pointers. Supply the corresponding target pool capabilities on
   `load`, `store`, `put` and `take`. Linear storable packs restrict pointers
   to self-contained cells and static storage. Their hidden capabilities may
   include `reclaim`, `poolCap` and `atomic`.
4. `verifyStaticBytes` checks actual arm value types and typed relocations.
   A static pack must be Cartesian. The selected arm may bind positions only,
   determined by static pointer relocations and their extents. Check `fast`
   function signatures, integer bit-widths, nonzero words, aligned nonempty
   static ranges, `eqPos`, `isOne`, `len`, `idx`, `cut` and `ltPos` evidence,
   and zero-filled unused slots. Reject unconsumed relocations.

**Validity 3.4 — Separation, `PoolRo` borrowing and packability.** For
linear-pack memory, the only initialized `read` permission is `share 1`.
Fractional `read` and `read imm` require Cartesian elements. `MemPerm` has only
`uninit` and `read ReadPerm`.

- `poolNew r out rw` creates a mutable pool (`deposit` takes `isCopy ∧ isSend ∧
  isSync` cells and yields `reclaim r byte c lo hi uninit`; `store` requires
  `poolCap r (share 1) rw`).
- `poolNew r out (ro sync)` creates a reversible read-only borrow pool (`deposit`
  loans any initialized `mem ty c lo hi (read p)` — requiring `ty.isSync` when
  `sync = true` — and yields `reclaim r ty c lo hi (read p)`; `store` is
  forbidden; `poolDestroy` + `redeem` restores the exact original `mem ty c lo hi
  (read p)`). `staticCap` mints `poolCap static imm (ro true)`.
  `poolCap r (share s) mode` splits and joins symmetrically via `splitCap` and
  `joinCap`, and `poolCap _ _ (ro false)` is not `Send`.
- Loading a `!isCopy` stored pack from a `.ro` pool `r` yields `packSlot ... (ro r)`
  with no `packCap` (cannot be stored back to RAM). Opening it via `openPack` or
  `brOpenPack` supplies `poolCap r _ (ro _)` (non-consuming) and applies
  projection Φ_r: existential cell pointers backed by initialized `mem ty c lo
  hi' (read _)` in `hiddenCaps` (exact `hi' = hi` or `Vec` prefix `hi' = mid`
  with matching `len _ lo mid`) map to `ptr ty' (pool r dep) lo' hi'`, local
  owned `poolCap (local q)` maps to `r`, nested linear packs map to `owner = ro r`,
  erased-cell `align` witnesses are dropped, and `[]` capabilities are emitted.
  `uninit` and `atomic` hidden capabilities are never projected by Φ_r.
- `CapTy.packable` admits `atomic` and excludes `brand`, `stackTop`, `stackFrame`,
  `threadHandle` and `effect sync`. `CapTy.isSend` additionally excludes
  `effect exit`, `effect tau`, `poolCap _ _ (ro false)`, and `opaque _ _ _ false`.
  Dependent `packSlot` values are neither Send nor Sync. Pooled pointers and
  `.ro` pack handles require `isSync` to be `Send`. Both pack-opening forms
  propagate `dep = true` onto opened pool pointers and nested pack slots.

## 4. Instructions, control and modules

**Definition 4.1 — Instruction families.** The four alternatives of `Instr` are
`pure (op : PureOp) (args : [VReg]) (dst : VReg)`, `ghost (op : GhostOp)`,
`mem (op : MemOp)` and `effect (op : EffectOp)`. The following lists give
constructor names grouped by role. Centrality and write footprint are
properties of individual operations. `Instr.isCentral` permits exchange on
disjoint resources. It excludes tag invalidation, atomic phase changes,
stack pushes and pops, cell frees and every effect.

```text
PureOp   ::= const | toWord | unop | alu | divNz | ptrAddr | ptrEq | simd | select

GhostOp  ::= castPosVal | castPosCap | alignWeaken | alignStep
           | memSplit | joinMem | splitCap | joinCap | dupImm | dropImm
           | splitFields | joinFields | splitUninitVariant | dropTag | joinVariant
           | padUninit | uninitPad | dropMem | emptyMem | castMem | uncastMem
           | brandNew | dropBrand | poolNew | staticCap | deposit | reclaimUninit
           | joinReclaim | reclaimSplit | poolDestroy | redeem
           | promoteAtomic | demoteAtomic

MemOp    ::= load | store | put | take | putTag | mkPack | openPack
           | splitCut | splitIdxPos | lenJoin | lenBytes | oneLen | zeroLen
           | ptrSplit | ptrJoin | ptrField | pushStack | popStack | freeCell
           | staticPtr | mkFnPtr | mkClosure

EffectOp ::= ioEmit | mmioLoad | mmioStore | atomicLoad | atomicStore | atomicRmw
           | atomicCas | fence | atomicWaitEq | cpuRelax
```

- Pure operations are total, central and have an empty write footprint. Constants
  are scalar. Use SIMD splat for vectors. `simd` carries an explicit list
  `featCaps : [CapVar]` of required ISA feature capabilities matching
  `Verify.simdFeatures`; wide vector memory operations take a single optional
  `featCap`.
- Ghost operations require zero hardware instructions. Capability-only steps
  erase. Value casts and `deposit` may alias registers. `dropTag` is non-central.
  Atomic promotion and demotion change machine phase with explicit `ptr`,
  `one`, source, optional target pool and destination capabilities.
- `memSplit` partitions adjacent byte ranges. `splitCap` partitions shares.
  Their joins reverse the respective splits. `dropMem` requires Cartesian data.
  `castMem` requires a cell, alignment and length witnesses, and either
  uninitialized memory or readable Pod memory. `uncastMem` takes optional
  `(inCap, outCap)` for cells (`uninit` or readable Pod → `byte`), or `none`
  for `Owner.pool` (Pod → `byte`, preserving `dep`). `deposit` and
  `reclaimUninit` issue typed reclaim fragments (`byte, uninit` for `.rw`;
  exact `ty, read p` for `.ro`). `poolDestroy` transitions live authority to
  dead. `redeem` combines death evidence with a fragment to restore `mem ty c lo hi m`.
- Geometry and package operations have no write footprint. `load` is a central
  read. `store`, `put`, `take` and `putTag` are writes. `put` transfers
  ownership into storage and `take` recovers it. `mkPack` provides existential
  witnesses and `openPack` binds fresh names (or projects via Φ_r on `.ro`
  packs). `mkFnPtr` requires `f.cc = fast`. Stack operations and `freeCell` are
  non-central lifecycle operations.
- All effects are non-central. `SyncOrder` permits `relaxed acquire seqCst` on
  loads, `relaxed release seqCst` on stores (restricting `AtomicTy.ptr` stores
  to `release` or `seqCst`), and all five orders including `acqRel` on RMW. CAS
  uses an RMW success order (restricted to `release`, `acqRel` or `seqCst` for
  `AtomicTy.ptr`), a load failure order, and explicit optional `tgtPool`,
  `featCap` and `outPack` operands. A `relaxed` `atomicLoad`, or an `atomicCas`
  with `fail = relaxed` or `success ∈ {relaxed, release}`, marks returned
  pointers and pack slots `dep = true`.
  `FenceKind` is `compiler`, `mem kind scope` or `globalExpedited`. Memory
  fences carry `acquire release acqRel seqCst storeStore` and `system` or `dma`.
  A gaining fence (`acquire`, `acqRel`, `seqCst`, `globalExpedited`) may
  upgrade dependent sources (`dep = true`) to fresh independent destinations
  (`dep = false`).

**Definition 4.2 — Narrowing.** A `branch` binds the evidence of its selected
`NarrowCond` arm locally. These are the sixteen alternatives.

| Condition | Discrimination or evidence |
|---|---|
| `brSwitch` | Select one of `n` indexed arms or the default arm. |
| `brNz` | Refine a nonzero integer to `nz`, or a nonzero `len _ lo hi` to 0-slot `ltPos lo hi`. |
| `brLt`, `brLe` | Refine a value against length to an index or cut, respectively. |
| `brUnconsLen` | Bind endpoint equality for empty, or a middle position, one element and tail. |
| `brTakeBytes len k mid dstOne dstTail` | Require `len 1 lo hi` and `k > 0`. If `k ≤ len`, arm 0 binds fresh `mid` with `isOne k lo mid` and `len 1 mid hi`. Arm 1 binds nothing. |
| `brLtIdx` | Use three arms for index comparison and bind split positions, prefix, singleton, suffix and remaining index. |
| `brAdj` | Witness equality of adjacent endpoints. |
| `brAligned` | Witness `align c lo a` for a cell pointer. |
| `brDivLen` | Convert a byte length to a strided length on exact division. |
| `brPoolCastPod` | Check divisibility by the target stride. Check the pointer address only when alignment exceeds one. Explicitly byte-aligned bits and natural `u8` require no address observation. |
| `brAllocCell` | Require power-of-two `minAlign`, `bytes : nz`, and `alignReg : word`. On success (`alignReg` valid power of two with `minAlign ≤ alignReg` and allocation succeeds) bind a fresh cell and bounds, length, pointer, `align c (var lo) minAlign`, memory and base. Invalid alignment or OOM takes the failure arm. |
| `brMatch` | Split cell authority into tag, fields and pads, or retain pool authority and project dependent field pointers and singleton witnesses. |
| `brOpenPack` | Select a pack arm and open its existential values, witnesses and capabilities. |
| `brSpawn` | On success transfer arguments and bind a thread ID and linear handle. Failure leaves ownership with the caller. |
| `brHasFeat f dstCap` | Runtime ISA feature probe: arm 0 binds eternal `feat f` capability `dstCap`; arm 1 binds nothing. |

**Definition 4.3 — Join-point ANF.** Ports are ordered name/type pairs.
`subst` is a `CallSubst`, `fresh` and `ex` are `NomQuant`, and witness
arguments are `ExistsWits`.

```text
CallTarget ::= direct fn | indirect fnReg | closure clReg | extern id
CallConv   ::= fast | sysv | bare
Expr       ::= step i next
             | call target args caps outVals outCaps subst fresh next
             | threadJoin tid handle outVals outCaps fresh next
             | jp j paramVals paramCaps ex joinBody cont
             | loop initVals initCaps initWits paramVals paramCaps ex body
             | branch cond arms
             | jmp j argVals argCaps wits
             | contLoop nextVals nextCaps wits
             | tailCall target args caps subst wits
             | ret vals caps wits
             | exit code exitCap
             | trap tauCap
```

**Validity 4.4 — Transfers and lifetimes.**

1. `jp` declares a join whose incoming `jmp` edges explicitly pass all live
   capabilities. `loop.initCaps` consumes all of Δ. `contLoop` rebinds loop
   ports. Loop exits jump to enclosing joins. Witnesses instantiate the
   corresponding existential ports at every transfer.
2. Function entry mints `stackTop 0 s₀` for a fresh activation. `pushStack`
   advances the watermark and records the cell in `Ctx.names.stackCells`.
   `popStack` consumes the matching frame, current top and full uninitialized
   memory to restore the previous top. Stack capabilities cannot be sent,
   packed, or mentioned in signatures, externs or pack declarations.
3. `ret`, `tailCall` and `mkPack` reject stack cells and the base variables of
   their bounds (including midpoints derived via `brUnconsLen`, `brTakeBytes`, `splitCut`,
   `splitIdxPos` or `brLtIdx`) in witnesses, returned values and capabilities.
   Local `jp` and `loop` edges track tainted existential binders so loops and
   joins inside a `pushStack` block can thread stack cells and midpoints
   without allowing escape at `ret`, `tailCall` or `mkPack`. `ret` and
   `tailCall` require the original `stackTop 0 s₀`. Passing a stack cell
   pointer to `brSpawn` requires transfer of nonempty `mem` or `atomic`
   authority on that cell, blocking its pop until authority returns through
   `threadJoin`.
4. `tailCall` requires a matching calling convention, a non-extern target and
   a non-growing stack argument area. Indirect calls, closures and `mkFnPtr`
   restrict targets to `f.cc = fast`. Witness any caller existentials left
   unsatisfied by the callee. With `hasRec = false` the call graph must be
   acyclic. The stack bound for a tail transfer uses the maximum of the two frame requirements.
5. `brandNew` introduces a local brand. At `ret`, `tailCall`, `jp` and `loop`,
   `CapTy.closedIn` inspects `threadHandle.subst.brands` to prevent escape.

**Definition 4.5 — Program and linkage.** Function value and capability types
use `PoolRef`. `verifyProg` checks preorder-dense numbering from zero against
the three declared counts. Static bytes use typed relocations.

```text
StaticReloc ::= fnPtr off fid | staticPtr off sid byteOff
StaticDecl   = (id, align, elemTy : ElemTy DeclPool, bytes : [UInt8], relocs : [StaticReloc])
FuncSig      = (quant : FuncQuant, paramVals, paramCaps, retVals, retCaps)
ExternDecl   = (id, cc, name : String, sig : FuncSig, stackBytes)
Func         = (id, cc, quant : FuncQuant, paramVals, paramCaps, retVals, retCaps,
                body : Expr, numVals, numCaps, numPacks)
ModuleIface  = (exports : [String × FuncId × CallConv × FuncSig],
                imports : [String × Nat × CallConv × FuncSig], schema, packs, sigs)
Prog         = (schema, packs, sigs, statics : [StaticDecl], externs : [ExternDecl],
                funcs : [Func], main : FuncId, hasTau, hasRec, hasExtern, iface : ModuleIface?,
                wordWidth : WordWidth)
```

Functions default to `fast`, externs to `sysv` with empty name and zero
declared stack bytes. Program flags default to false and the interface is
optional. A signature contains types only. Function parameters pair these
types with SSA names.

**Validity 4.6 — Verification order.** `verifyProg` first indexes declarations
and rejects duplicate IDs and invalid pack dependencies. It checks layouts,
packs, the presence of main, signatures, static images, externs and linkage.
An interface must agree on schema, packs and sigs. Import and export names must be
nonempty and jointly distinct, with matching calling conventions and signatures.
A named extern must match its import name. Externs require `hasExtern`.

`Verify.checkFunc` numbers universal packs from zero and binds the implicit
`stackTop 0 0` immediately after the input capabilities. This token counts
towards `numCaps`. A join body precedes its continuation in verifier order.
A branch reserves all arm ports before checking bodies. Unwinding restores
lexical availability while retaining the counters for fresh definitions.
At a completed function the value, capability and pack counts must equal
`numVals`, `numCaps` and `numPacks`. After transfer, `ret` and `tailCall`
must leave exactly the initial stack top. `exit` and `trap` are true initial
objects: consuming the terminal effect capability completes the branch even
when other capabilities or stack frames remain live. Trapping requires `hasTau`.
The final graph check rejects recursion unless `hasRec` permits it.

## 5. Semantics, codecs, and baseline target models

**Definition 5.1 — Views and register dependencies.** A `View` is a finite
map from `(Loc, byteOff)` to timestamps, with default zero. Order is pointwise
and join takes the pointwise maximum. `joinRange` advances the half-open
interval `[off, off+n)` and `maxRange` takes its maximum, zero for an empty
interval. `RegDep acq` bounds active registers and every saved caller vector by
the acquisition view. A register write replaces its view. `joinDeps` takes the
join over operand registers. Jumps snapshot all arguments before binding fresh
parameters. Calls save live dependencies in order. Returns bind result
dependencies followed by the saved vector.

**Definition 5.2 — Heap and history.** A `RawHeap` records allocated blocks,
a fresh location counter and static and code addresses. Byte cells distinguish
uninitialized storage from initialized bytes. Successful writes preserve
static blocks and read back exactly. Successful allocation uses a fresh
location and preserves existing blocks. Successful static initialization
establishes `StateWf` for the empty environment, history and world.

A `PackEntry` records the pack ID, resolved pools, selected arm, slot values,
witness instantiation and inner world. `PackLogExt l m` means that `l` is a
prefix of `m`. `PackLogWf` checks each new entry and its hidden capabilities
against the earlier prefix. `StepWorld` pairs a frame-preserving update with
log extension. It is reflexive and transitive.

**Proposition 5.3 — Separation and log extension.** `ElemSat` returns the
inner world only. Bits contribute the unit. Inline data composes the active
arm's field worlds. A stored pack must match the bytes of an entry whose
hidden capabilities denote its inner world. `CapListDenote` composes worlds
with the PCM product. `StateWf` combines heap validity, well-formed history,
value satisfaction and capability denotation. At fixed heap, extending the
log preserves `LogRef`, `EntrySat`, `CapDenote` and `CapListDenote`.

`poolCap_share_split` partitions any shared `poolCap (.var r) (.share s) mode`
(both `.rw` and `.ro sync`) whenever the two evaluated sub-shares sum to the
evaluated share `s`. Distinct frame IDs on the same thread give compatible
stack-top worlds.

**Definition 5.4 — Program codecs.** The canonical binary `.lirb` format
(`LambekSpec.CodecBin`) starts with ASCII `LIRB` followed by byte `0x01` for
`w64` or `0x81` for `w32`. Natural numbers use unsigned LEB128; sum types carry
a zero-based 1-byte constructor tag; products concatenate fields in declaration
order; lists carry a length prefix; strings encode byte-counted UTF-8;
expressions are encoded in preorder; proof fields occupy zero bytes. The format
carries `wordWidth` only in the header, and `w64` encodings preserve the v1 wire
format. The human-readable `.lirt` text format (`LambekText`) sits outside
`LambekCheck` as an untrusted front-end representation over the same AST.

**Proposition 5.5 — Codec round trips.**
In `LambekSpec.CodecBinProof`, unsigned LEB128 and full program codecs form
exact left and right inverses (`decodeProgList_encodeProgList`,
`encodeProgList_decodeProgList`, `encodeProgList_injective`,
`decodeProg_encodeProg`, `encodeProg_decodeProg`).

**Definition 5.6 — Target architectures, physical state, and ABI.**
`ArchId` enumerates the five native targets: hosted 64-bit `x86_64` and
`aarch64` (`wordWidth = w64`, `stackAlign = 16`), hosted 32-bit Linux ARM EABI
`armv6` (`wordWidth = w32`, `stackAlign = 8`), and bare-metal 32-bit `thumbv8m`
(`wordWidth = w32`, `stackAlign = 8`) and `riscv32` (`wordWidth = w32`,
`stackAlign = 16`). Every target sets `redZoneBytes = 0`.

For x86-64, there are 16 GPRs and 16 vector registers, `r11` is reserved as
scalar scratch, and there are no implicit XMM scratch registers. `fast` and
`sysv` take GPR arguments in `rdi rsi rdx rcx r8 r9` and vector arguments in
`xmm0–7`, returning in `rax rdx` and `xmm0–1`. `bare` has no implicit register
ports. Spill size and alignment coincide at 8 bytes for GPRs and 16, 32 or 64
bytes for vectors. `PhysProg` addresses flat instructions by function ID and
instruction index. `PhysMem` separates shared bytes (including stack cells)
from private spills; write operations preserve the opposite component, and
reading back a scalar write yields the width-truncated value. Frame alignment
is `max 16 maxAlign`; for `maxAlign > 16`, entry saves `rbp` and aligns `rsp`
down after reserving the frame.

Dedicated ISA models specify ARMv8.0-A (`AArch64Spec`), ARMv6KZ A32
(`ARMv6Spec`), ARMv8-M Mainline Thumb-2 (`Thumb2Spec`), and Hazard3 RV32IMA +
Zba + Zbb + Zifencei + Zihintpause (`RV32Spec`), together with bijective
register and condition-code encodings.

**Definition 5.7 — Baseline seed lowering.** `lowerSeedX86` (x86-64) and
`lowerSeedAArch64` (ARMv8.0-A) require a verified input program and lower
structured ANF directly to flat physical code, resolving join and loop labels
and implementing simultaneous edge assignments. Capabilities and zero-slot
evidence erase. Labels still count barriers whose byte encoding is empty. The
solo seed runtime takes the failure arm of `brSpawn` and `brHasFeat`. An
unreachable join retains an acquire fence followed by a trap. Unsupported
operations or ABI overflows can fail lowering even after verification.

**Proposition 5.8 — Hardware instruction codecs.**

- x86-64 (`EncodeX86`, `DecodeX86`, `Native.VecX86`): successful scalar/frame
  encoding decodes to the hardware operations of canonical lowering with the
  same fixups (`decodeChunk_encodeAt`, `decodeChunk_encodeInstr`). Appending
  decodable chunks concatenates operations and rebases right fixups by the left
  byte length (`decodeChunk_append`). A standalone encoding has at most one
  4-byte relative fixup with addend `−4`. Decoding a scalar encoding mentions
  no XMM operands (`no_xmm_in_scalar_decode`). Compiler fences and system
  `acquire`, `release`, `acqRel`, and `storeStore` fences encode and decode to
  empty chunks; `seqCst` emits `mfence`; DMA `acquire` emits `lfence`,
  `release`/`storeStore` emit `sfence`, and `acqRel` emits `mfence`. Native
  x86-64 SIMD encodings invert cleanly (`decodeVecX86_encodeVecX86`,
  `encodeVecX86_prefix_injective`).
- ARMv8.0-A (`EncodeAArch64`, `DecodeAArch64`, `Native.VecAArch64`): 32-bit
  word and byte-stream codecs are bijective (`decodeWord_encodeWord`,
  `encodeWord_decodeWord`, `decodeAArch64_encodeAArch64`,
  `decodeStream_encodeWords`, `decodeChunkA64_encodeItems`), as are the NEON
  vector codecs (`decodeVecA64_encodeVecA64`, `encodeVecA64_decodeVecA64`).
- ARMv6KZ A32 (`EncodeARMv6`, `DecodeARMv6`): 32-bit word, byte, stream, and
  chunk codecs are bijective (`decodeARMv6Word_encodeARMv6Word`,
  `encodeARMv6Word_decodeARMv6Word`, `decodeARMv6Bytes_encodeARMv6Bytes`,
  `decodeARMv6Stream_encodeARMv6Words`, `decodeChunkARMv6_encodeItems`).
- ARMv8-M Thumb-2 (`EncodeThumb2`, `DecodeThumb2`): 16/32-bit variable-length
  encodings satisfy `encodeT2_length`, `decodeT2_encodeT2`, and
  `encodeT2_decodeT2`.
- RV32 (`EncodeRV32`, `DecodeRV32`): 32-bit word, byte, stream, and chunk
  codecs are bijective (`decodeRV32Word_encodeRV32Word`,
  `encodeRV32Word_decodeRV32Word`, `decodeRV32Bytes_encodeRV32Bytes`,
  `decodeRV32Stream_encodeRV32Words`, `decodeChunkRV32_encodeItems`).

**Implementation boundary 5.9 — Untrusted drivers, linkers, and runtimes.**
Outside `LambekCheck`, the host toolchain comprises:

- `LambekOracles`: ELF64 writers (`Elf64`, `Elf64A64`), ELF32 Linux/bare-metal
  writers (`Elf32Linux`, `Elf32Thumb`, `Elf32RiscV`), Darwin arm64 Mach-O writer
  (`MachO64A64`), RP2350 UF2 packager (`Rp2350`), parallel compilation driver
  (`ParCompile`, `NativeMain` / `lambek_native`), and fast binary I/O
  (`CodecBinFast`). ELF64 images without absolute static relocations use
  `ET_DYN`; absolute static relocations use `ET_EXEC` at fixed base `0x400000`
  since there is no startup relocator.
- `LambekEmit`: host LLVM IR emitter (`EmitLLVM`, consuming verified
  `RichFacts` metadata) and Wasm CLI wrapper (`WasmMain`).
- `LambekTool` (`lambek` CLI), `LambekExtract` (Lean 4 LCNF and Isabelle/HOL
  Thingol extractors), `LambekLang` (`.lbk` frontend and PSTT proof checker),
  `LambekVM` (executable interpreter and litmus runner), and `LambekKernel`
  (standalone `.kexp`/`.olean` proof checker).
- `runtime/`: freestanding syscall and bare-metal runtime bundles
  (`LinuxSyscalls`, `LinuxSyscallsA64`, `LinuxSyscallsArm32`, `CortexMRuntime`,
  `RiscVRuntime`, and LLVM runtime stubs). Linux `_start` aligns the stack, attempts best-effort
  expedited `membarrier` registration, invokes `main`, and exits via
  `exit_group`; the runtime supplies allocation/release, I/O, clock, futex,
  thread spawn/join, and global barrier stubs.

## 6. Verified theorems and open obligations

Sections 6.1–6.10 summarize the theorems currently proved and audited by
`LambekCheck` (and, where noted, `LambekX86Check`). Section 6.11 states the
remaining open obligations.

**Definition 6.1 — Execution predicates.** `ConcMachine` steps structured
`Expr` directly over a weak-memory `ViewHeap`. Package interpretation uses an
append-only `PackLog` and relational `ElemSat` and `CapDenote`. Let `P` be a
program with `verifyProg P = .ok ()`. Quantify over admissible schedules and
reachable states. Write `Solo` (`Solo.Program P`) for `!usesThreads ∧ !usesAtomics`.
Address observations (`usesAddrObs`) are `ptrAddr`, `ptrEq`, `brAligned`,
`brAdj`, and `brPoolCastPod ty` whenever `!ty.isAlign1`. The predicate
`Prog.noTrapAt stackSlotBytes P = true` requires `!hasTau`, an acyclic call
and spawn graph, and a per-thread static stack bound strictly below
`stackSlotBytes`. `ScheduleAddrFits` (and per-step `StepAddrFits`) require
virtual address headroom for `pushStack` allocations along running steps.

**Theorem 6.2 — Memory and type safety (`conc_sound_no_stuck`).**
Proved in `LambekSpec.Soundness` (with closed-entry corollaries
`conc_sound_no_stuck_closed`, `conc_sound_no_stuck_nullary`, and
`conc_sound_no_stuck_sync`). No admissible run of a verified program reaches
`.stuck`; per-thread stack overflow transitions to `.trapped`. The proof covers
recursion, indirect and closure calls, and recursive thread spawning.

**Theorem 6.3 — Trap freedom and progress (`conc_trap_free`, `conc_progress`).**
Proved in `LambekSpec.SoundnessProgress` (with `_nullary` and `_sync`
corollaries). Under `noTrapAt` and `ScheduleAddrFits` (respectively per-step
`StepAddrFits`), no admissible run reaches `.trapped`, and every nonterminated
well-formed state admits an admissible choice `c` yielding a `CleanStep` (no
trap and no stack overflow).

**Theorem 6.4 — Typed data-race freedom (`conc_typed_drf`).**
Proved in `LambekSpec.SoundnessDRF` (with `_nullary` and `_sync` corollaries).
Every finite admissible schedule of a verified closed program produces a
`Conc.TraceDRF` trace (`runTrace` returning `List Conc.TraceEvent`): conflicting
ordinary accesses linked by lifetime flow are ordered by `Conc.HB`.

**Theorem 6.5 — Solo collapse (`conc_solo_collapse`).**
Proved in `LambekSpec.ConcSoloCollapse`. Under `Solo.Program P` with no externs,
the schedule is single-threaded (`tid = 0`) and projects to deterministic
`RawHeap` execution with exact bidirectional outcome equivalence.

**Theorem 6.6 — Parallel determinism (`par_drf_deterministic_verified`).**
Proved in `LambekSpec.SoundnessDet` (with an end-to-end fork-join witness
`Det.Fork.verified`). Under `DetClosed P limit` (including `noTrapAt`,
`!usesIo ∧ !usesMmio ∧ !usesAtomics ∧ !hasTau ∧ !hasExtern ∧ !usesAddrObs`),
`DetSpace`, and deterministic allocation/spawn choices (`DetSchedule`), all
completed schedules produce equal final outcomes up to `Conc.NamingEquiv`
isomorphism of locations and thread IDs.

**Theorem 6.7 — Placement independence (`placement_independent`).**
Proved in `LambekSpec.SoundnessPlacement` (with `_sync`, `_outcomes`, and
`_sync_outcomes` corollaries). Under `!usesAddrObs ∧ !hasExtern` and
`AllocCompat` along two schedules, arbitrary valid heap/stack placements yield
`PlacementSim` and exact `OutcomesEquiv`.

**Theorem 6.8 — Certified metadata and verified optimization (`RichFacts`, `Passes`).**
- `LambekSpec.RichFacts`: `extractProgFacts_some_of_verifyProg` succeeds on
  every verified program and certifies `solo`, `noAddrObs`, exclusive `noalias`
  and `nonnull` parameter classes, static/read-only pool load pointers,
  dependent atomic destinations, `nz` values, alignment witnesses, and
  signature-matched tail calls.
- `LambekSpec.Passes`: the concurrent optimization pipeline
  `fullOptProg = algOptProg ∘ concMemOptProg ∘ localOptProg ∘ structOptProg`
  (as well as the standalone baseline `optProg`, certificate-transporting
  `fullOptWithPlan`, and plan-directed `certMemOptProg`) preserves `verifyProg`
  and refines `ConcMachine` (`optProg_refines`, `optProg_refines_closed`,
  `structOptProg_refines`, `concMemOptProg_refines`, `algOptProg_refines`,
  `fullOptProg_refines`, `fullOptWithPlan_refines`,
  `certMemOptProg_refines_solo`, `certMemOptProg_refines_conc`). Passes cover
  Cartesian framing/projection, direct-call inlining, loop rotation/unfolding,
  lexical constant propagation/folding and DCE, framed read CSE and
  pack-opening look-through, known-bits algebraic simplification, strength
  reduction, and dead-arm pruning while preserving synchronization barriers and
  `dep = true` syntactic address dependencies.

**Theorem 6.9 — Proof-carrying certificates (`LambekProof`).**
`LambekProof` provides weakest-precondition reasoning over `RawMachine`
(`RawWP`, `CallWP`), a sound verification-condition generator and replay engine
(`VCGen.vcgen_sound`, `VCGenReplay`), certified arithmetic/alignment/range fact
bundles (`CertFacts.ClosedCertFactBundle`), and sound dead-arm erasure plans
for both Solo (`DeadBranch.ClosedDeadArmBundle`) and concurrent
(`ConcDeadBranch.ConcDeadArmBundle`, `concDeadArmPlan_sound`) executions.

**Theorem 6.10 — Verified compilation, Wasm emission, machine-code ELF bridge, and weak-memory models.**
- **Seed lowering soundness (`LambekBackend.SeedX86Bridge`):**
  `seedX86_solo_sound_verified`, `seedX86_schedule_sound_verified`, and
  `seedX86_conc_solo_sound_verified` prove end-to-end Solo soundness from
  `ConcMachine` through `RawMachine` to `PhysMachine` for `lowerSeedX86`.
- **Validated multi-target native backend (`LambekBackend.Native`):**
  `compileNative` chains `fullOptWithPlan`, instruction selection (`ISel`, V1
  `checkISel`), dependency-preserving scheduling (V2 `checkSched`), spill and
  read-only rematerialization (V3 `checkSpill`), structured-MSSA chordal
  register allocation and shrink-wrapping (V4 `checkAlloc`, `verifySW`), and
  single-pass flattening to physical code (V5 `checkPhys`) across `x86_64`,
  `aarch64`, `thumbv8m`, and `riscv32`; `compileNativeCertified` additionally
  validates the allocated `MSSAProg` with `checkMach`. `compileNative_sound`
  and `compileNativeCertified_sound` certify all intermediate validation gates;
  `compileNative_zero_ghosts` proves zero emitted bytes for capability/ordering
  ghosts; `compileNative_zero_lse_aarch64` proves ARMv8.0-A LL/SC-only emission;
  and `compileNative_regdep_zero_barrier_{aarch64,thumbv8m,riscv32}` prove
  dependency-witnessed relaxed reads emit zero hardware barriers.
- **End-to-end Solo x86-64 Linux ELF bridge (`LambekX86Proof`, audited by
  `LambekX86Check`):** `checkMach_sound`, `checkFlatX86_sound`, and
  `lambek_native_elf_{partial,correct,plain_partial,plain_correct}` compose
  `fullOptProg_refines`, `checkMach`, `checkElfLayout`, and `checkFlatX86` to
  prove partial and total correctness of `compileNativeElfCertified` Linux
  ELF64 executables directly against the external `x86-model` ISA semantics
  (modulo `MatchesOrResourceAbort`).
- **Wasm32 backend (`LambekBackend.EmitWasm`):** `emitWasm_checked_input` and
  `emitWasm_verified` certify that successful emission requires a verified
  program and produces valid module framing.
- **Operational weak-memory hardware models:** `PhysMachineTSO` proves store-buffer
  forwarding (`readTso_own_write`, `flush_preserves_self_read`,
  `readTso_disjoint_write`), Solo collapse (`tso_solo_collapse`,
  `tso_solo_trace_eq`), and SB/MP litmus theorems (`sb_relaxed_reorders_in_tso`,
  `sb_mfence_forbids_zero_zero`, `mp_tso_forbids_stale_read`). `PhysMachineA64`
  proves LL/SC CAS progress (`a64_llsc_atomic_cas_progress`) and MP dependency
  ordering (`a64_mp_relaxed_allows_stale`, `a64_mp_stlr_regdep_forbids_stale`).

**Open obligations 6.11.** The following targets remain outside the current
proof closure:

1. Concurrent native compilation refinement connecting multi-threaded
   `ConcMachine` executions to `PhysMachineTSO` (`compileNative_tso_refines`)
   and to concurrent `PhysMachineA64`, `thumbv8m`, and `riscv32` models.
2. Behavioral refinement proofs for the host `EmitLLVM` backend, `EmitWasm`,
   `SeedAArch64`, and non-x86 native binary images.
3. Extending `LambekX86Proof` beyond the closed Solo scalar fragment of
   `compileNativeElfCertified` to SIMD/vector and multi-threaded x86-64 ELF
   binaries.

## 7. Checked Lean interfaces

The following excerpts give the ordered constructors, field types, principal
operations, and public theorem statements for §§1–6. Expand a module to see its
full signatures and hypotheses. Run `python3 tools/LeanOverview/spec_sync.py`
after building the libraries to verify every marked excerpt against the
compiled `.olean` interfaces. Names containing `?` or universe suffixes such as
`.{u}` fall outside the marker's identifier grammar; their signatures appear
separately within the same module and remain covered by `LambekCheck`.

### 7.1 Core calculus, verifier, semantics, and codecs

<details>
<summary><code>LambekSpec.Base</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Base -->
```text
LambekSpec.IntWidth : Type
  | u8 : LambekSpec.IntWidth
  | u16 : LambekSpec.IntWidth
  | u32 : LambekSpec.IntWidth
  | u64 : LambekSpec.IntWidth
LambekSpec.FloatWidth : Type
  | f32 : LambekSpec.FloatWidth
  | f64 : LambekSpec.FloatWidth
LambekSpec.SimdWidth : Type
  | v128 : LambekSpec.SimdWidth
  | v256 : LambekSpec.SimdWidth
  | v512 : LambekSpec.SimdWidth
LambekSpec.SimdShape : Type
  width : LambekSpec.SimdWidth
  lane : LambekSpec.IntWidth
LambekSpec.BitsRep : Type
  | int (w : LambekSpec.IntWidth) : LambekSpec.BitsRep
  | vec (sh : LambekSpec.SimdShape) : LambekSpec.BitsRep
  | float (w : LambekSpec.FloatWidth) : LambekSpec.BitsRep
LambekSpec.WordWidth : Type
  | w32 : LambekSpec.WordWidth
  | w64 : LambekSpec.WordWidth
LambekSpec.WordWidth.intWidth : LambekSpec.WordWidth → LambekSpec.IntWidth
LambekSpec.WordWidth.byteWidth (w : LambekSpec.WordWidth) : Nat
LambekSpec.WordWidth.bitWidth (w : LambekSpec.WordWidth) : Nat
LambekSpec.WordWidth.maxAddr (w : LambekSpec.WordWidth) : Nat
LambekSpec.WordWidth.halfAddr (w : LambekSpec.WordWidth) : Nat
LambekSpec.WordWidth.argGprFloor : LambekSpec.WordWidth → Nat
LambekSpec.WordWidth.argVecFloor : LambekSpec.WordWidth → Nat
LambekSpec.WordWidth.admitsInt (ww : LambekSpec.WordWidth) (w : LambekSpec.IntWidth) : Bool
LambekSpec.WordWidth.admitsBits (ww : LambekSpec.WordWidth) : LambekSpec.BitsRep → Bool
LambekSpec.WordWidth.byteWidth_pos (w : LambekSpec.WordWidth) : 0 < w.byteWidth
LambekSpec.WordWidth.byteWidth_le_8 (w : LambekSpec.WordWidth) : w.byteWidth ≤ 8
LambekSpec.WordWidth.maxAddr_le_u64 (w : LambekSpec.WordWidth) : w.maxAddr ≤ 2 ^ 64
LambekSpec.WordWidth.trunc64_word {w : LambekSpec.WordWidth} {v : UInt64}
    (h : v.toNat < w.maxAddr) : w.intWidth.trunc64 v = v
LambekSpec.UnOp : Type
  | bnot (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | trunc (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | sext (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | clz (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | ctz (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | bswap (w : LambekSpec.IntWidth) : LambekSpec.UnOp
  | popcnt (w : LambekSpec.IntWidth) : LambekSpec.UnOp
LambekSpec.AluOp : Type
  | add : LambekSpec.AluOp
  | sub : LambekSpec.AluOp
  | mul : LambekSpec.AluOp
  | umulhi : LambekSpec.AluOp
  | smulhi : LambekSpec.AluOp
  | and : LambekSpec.AluOp
  | or : LambekSpec.AluOp
  | xor : LambekSpec.AluOp
  | shl : LambekSpec.AluOp
  | shr : LambekSpec.AluOp
  | sar : LambekSpec.AluOp
  | rol : LambekSpec.AluOp
  | ror : LambekSpec.AluOp
  | eq : LambekSpec.AluOp
  | lt : LambekSpec.AluOp
  | le : LambekSpec.AluOp
  | slt : LambekSpec.AluOp
  | sle : LambekSpec.AluOp
LambekSpec.EffectKind : Type
  | io : LambekSpec.EffectKind
  | exit : LambekSpec.EffectKind
  | mmio : LambekSpec.EffectKind
  | tau : LambekSpec.EffectKind
  | sync : LambekSpec.EffectKind
LambekSpec.IsaFeat : Type
  | cx16 : LambekSpec.IsaFeat
  | avx2 : LambekSpec.IsaFeat
  | fma3 : LambekSpec.IsaFeat
  | avx512 : LambekSpec.IsaFeat
  | neon : LambekSpec.IsaFeat
  | ssse3 : LambekSpec.IsaFeat
  | pclmul : LambekSpec.IsaFeat
  | vpclmul : LambekSpec.IsaFeat
  | vnni : LambekSpec.IsaFeat
  | popcnt : LambekSpec.IsaFeat
LambekSpec.SyncOrder : Type
  | relaxed : LambekSpec.SyncOrder
  | acquire : LambekSpec.SyncOrder
  | release : LambekSpec.SyncOrder
  | acqRel : LambekSpec.SyncOrder
  | seqCst : LambekSpec.SyncOrder
LambekSpec.SyncScope : Type
  | system : LambekSpec.SyncScope
  | dma : LambekSpec.SyncScope
LambekSpec.SyncFenceKind : Type
  | acquire : LambekSpec.SyncFenceKind
  | release : LambekSpec.SyncFenceKind
  | acqRel : LambekSpec.SyncFenceKind
  | seqCst : LambekSpec.SyncFenceKind
  | storeStore : LambekSpec.SyncFenceKind
LambekSpec.AtomicRmwOp : Type
  | xchg : LambekSpec.AtomicRmwOp
  | add : LambekSpec.AtomicRmwOp
  | sub : LambekSpec.AtomicRmwOp
  | and : LambekSpec.AtomicRmwOp
  | or : LambekSpec.AtomicRmwOp
  | xor : LambekSpec.AtomicRmwOp
LambekSpec.CallConv : Type
  | fast : LambekSpec.CallConv
  | sysv : LambekSpec.CallConv
  | bare : LambekSpec.CallConv
LambekSpec.StaticReloc : Type
  | fnPtr (off : Nat) (fid : LambekSpec.FuncId) : LambekSpec.StaticReloc
  | staticPtr (off sid byteOff : Nat) : LambekSpec.StaticReloc
LambekSpec.ListPrefix {α : Type} (p l : List α) : Prop
LambekSpec.Loc : Type := Nat
LambekSpec.VReg : Type := Nat
LambekSpec.CapVar : Type := Nat
LambekSpec.CellVar : Type := Nat
LambekSpec.PoolVar : Type := Nat
LambekSpec.BrandVar : Type := Nat
LambekSpec.PackVar : Type := Nat
LambekSpec.HandleVar : Type := Nat
LambekSpec.StackVar : Type := Nat
LambekSpec.PosVar : Type := Nat
LambekSpec.ShareVar : Type := Nat
LambekSpec.TypeId : Type := Nat
LambekSpec.PackId : Type := Nat
LambekSpec.SigId : Type := Nat
LambekSpec.FuncId : Type := Nat
LambekSpec.JoinId : Type := Nat
LambekSpec.PhysAddr : Type := Nat
LambekSpec.PC : Type := LambekSpec.FuncId × Nat
LambekSpec.IntWidth.byteWidth : LambekSpec.IntWidth → Nat
LambekSpec.IntWidth.bitWidth (w : LambekSpec.IntWidth) : Nat
LambekSpec.IntWidth.mask (w : LambekSpec.IntWidth) : UInt64
LambekSpec.IntWidth.trunc64 (w : LambekSpec.IntWidth) (v : UInt64) : UInt64
LambekSpec.FloatWidth.byteWidth : LambekSpec.FloatWidth → Nat
LambekSpec.SimdWidth.byteSize : LambekSpec.SimdWidth → Nat
LambekSpec.SimdWidth.align (w : LambekSpec.SimdWidth) : Nat
LambekSpec.SimdShape.byteSize (sh : LambekSpec.SimdShape) : Nat
LambekSpec.SimdShape.align (sh : LambekSpec.SimdShape) : Nat
LambekSpec.SimdShape.laneBits (sh : LambekSpec.SimdShape) : Nat
LambekSpec.SimdShape.laneMask (sh : LambekSpec.SimdShape) : UInt64
LambekSpec.SimdShape.laneCount (sh : LambekSpec.SimdShape) : Nat
LambekSpec.BitsRep.byteSize : LambekSpec.BitsRep → Nat
LambekSpec.BitsRep.align (rep : LambekSpec.BitsRep) : Nat
LambekSpec.listGet {α : Type} : List α → Nat → Option α
LambekSpec.encodeBytesNat : Nat → Nat → List UInt8
LambekSpec.decodeBytesNat : List UInt8 → Nat
LambekSpec.encodeWidth (w : LambekSpec.IntWidth) (v : UInt64) : List UInt8
LambekSpec.decodeWidth (w : LambekSpec.IntWidth) (bs : List UInt8) : Option UInt64
LambekSpec.encodeLE (w : LambekSpec.IntWidth) (v : UInt64) : List UInt8 := LambekSpec.encodeWidth
LambekSpec.decodeLE (w : LambekSpec.IntWidth) (bs : List UInt8) : Option UInt64 := LambekSpec.decodeWidth
LambekSpec.UnOp.resultWidth (ww : LambekSpec.WordWidth) : LambekSpec.UnOp → LambekSpec.IntWidth
LambekSpec.evalUnOp (ww : LambekSpec.WordWidth) (op : LambekSpec.UnOp) (x : UInt64) : UInt64
LambekSpec.evalAluOp (op : LambekSpec.AluOp) (w : LambekSpec.IntWidth) (x y : UInt64) : UInt64
LambekSpec.evalDivNz (ww : LambekSpec.WordWidth) (isRem isSigned : Bool) (x y : UInt64) : UInt64
LambekSpec.SyncOrder.validLoad : LambekSpec.SyncOrder → Bool
LambekSpec.SyncOrder.validStore : LambekSpec.SyncOrder → Bool
LambekSpec.SyncOrder.validRmw : LambekSpec.SyncOrder → Bool
LambekSpec.SyncOrder.validCas (succOrd failOrd : LambekSpec.SyncOrder) : Bool
LambekSpec.evalAtomicRmwOp (w : LambekSpec.IntWidth) (op : LambekSpec.AtomicRmwOp)
    (old val : UInt64) : UInt64
LambekSpec.IntWidth.byteWidth_pos (w : LambekSpec.IntWidth) : 0 < w.byteWidth
LambekSpec.IntWidth.trunc64_u64 (v : UInt64) : LambekSpec.IntWidth.u64.trunc64 v = v
LambekSpec.SimdShape.laneCount_pos (sh : LambekSpec.SimdShape) : 0 < sh.laneCount
LambekSpec.SimdShape.laneCount_mul_byteWidth (sh : LambekSpec.SimdShape) :
    sh.laneCount * sh.lane.byteWidth = sh.width.byteSize
LambekSpec.SimdShape.laneCount_even (sh : LambekSpec.SimdShape) :
    sh.laneCount / 2 + sh.laneCount / 2 = sh.laneCount
LambekSpec.listPrefix_refl {α : Type} (l : List α) : LambekSpec.ListPrefix l l
LambekSpec.listPrefix_nil {α : Type} (l : List α) : LambekSpec.ListPrefix [] l
LambekSpec.listPrefix_trans {α : Type} {a b c : List α} (hab : LambekSpec.ListPrefix a b)
    (hbc : LambekSpec.ListPrefix b c) : LambekSpec.ListPrefix a c
LambekSpec.listPrefix_append_right {α : Type} (l r : List α) : LambekSpec.ListPrefix l (l ++ r)
LambekSpec.list_replicate_length {α : Type} (n : Nat) (v : α) : (List.replicate n v).length = n
LambekSpec.nat_beq_self (n : Nat) : (n == n) = true
LambekSpec.uint64_toNat_ofNat_lt {n : Nat} (hlt : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n
LambekSpec.encodeBytesNat_length (k n : Nat) : (LambekSpec.encodeBytesNat k n).length = k
LambekSpec.decodeBytesNat_lt (bs : List UInt8) : LambekSpec.decodeBytesNat bs < 256 ^ bs.length
LambekSpec.decodeBytesNat_encodeBytesNat (k n : Nat) :
    LambekSpec.decodeBytesNat (LambekSpec.encodeBytesNat k n) = n % 256 ^ k
LambekSpec.encodeBytesNat_decodeBytesNat (bs : List UInt8) :
    LambekSpec.encodeBytesNat bs.length (LambekSpec.decodeBytesNat bs) = bs
LambekSpec.encodeWidth_length (w : LambekSpec.IntWidth) (v : UInt64) :
    (LambekSpec.encodeWidth w v).length = w.byteWidth
LambekSpec.decodeWidth_encodeWidth (w : LambekSpec.IntWidth) (v : UInt64) :
    LambekSpec.decodeWidth w (LambekSpec.encodeWidth w v) = some (w.trunc64 v)
LambekSpec.decodeWidth_encodeWidth_u64 (v : UInt64) :
    LambekSpec.decodeWidth LambekSpec.IntWidth.u64
        (LambekSpec.encodeWidth LambekSpec.IntWidth.u64 v) =
      some v
LambekSpec.encodeWidth_decodeWidth {w : LambekSpec.IntWidth} {bs : List UInt8} {v : UInt64}
    (h : LambekSpec.decodeWidth w bs = some v) : LambekSpec.encodeWidth w v = bs
LambekSpec.encodeLE_length (w : LambekSpec.IntWidth) (v : UInt64) :
    (LambekSpec.encodeLE w v).length = w.byteWidth
LambekSpec.decodeLE_encodeLE (w : LambekSpec.IntWidth) (v : UInt64) :
    LambekSpec.decodeLE w (LambekSpec.encodeLE w v) = some (w.trunc64 v)
LambekSpec.decodeLE_encodeLE_u64 (v : UInt64) :
    LambekSpec.decodeLE LambekSpec.IntWidth.u64 (LambekSpec.encodeLE LambekSpec.IntWidth.u64 v) =
      some v
LambekSpec.encodeLE_decodeLE {w : LambekSpec.IntWidth} {bs : List UInt8} {v : UInt64}
    (h : LambekSpec.decodeLE w bs = some v) : LambekSpec.encodeLE w v = bs
LambekSpec.evalUnOp_trunc_idempotent (ww : LambekSpec.WordWidth) (w : LambekSpec.IntWidth)
    (x : UInt64) :
    LambekSpec.evalUnOp ww (LambekSpec.UnOp.trunc w)
        (LambekSpec.evalUnOp ww (LambekSpec.UnOp.trunc w) x) =
      LambekSpec.evalUnOp ww (LambekSpec.UnOp.trunc w) x
LambekSpec.evalUnOp_bnot_truncated (ww : LambekSpec.WordWidth) (w : LambekSpec.IntWidth)
    (x : UInt64) :
    w.trunc64 (LambekSpec.evalUnOp ww (LambekSpec.UnOp.bnot w) x) =
      LambekSpec.evalUnOp ww (LambekSpec.UnOp.bnot w) x
LambekSpec.evalUnOp_truncated (ww : LambekSpec.WordWidth) (op : LambekSpec.UnOp) (x : UInt64) :
    (LambekSpec.UnOp.resultWidth ww op).trunc64 (LambekSpec.evalUnOp ww op x) =
      LambekSpec.evalUnOp ww op x
```
<!-- LeanOverview END LambekSpec.Base -->

</details>

<details>
<summary><code>LambekSpec.SimdArith</code></summary>

<!-- LeanOverview BEGIN LambekSpec.SimdArith -->
```text
LambekSpec.SimdBinOp : Type
  | add : LambekSpec.SimdBinOp
  | sub : LambekSpec.SimdBinOp
  | and : LambekSpec.SimdBinOp
  | or : LambekSpec.SimdBinOp
  | xor : LambekSpec.SimdBinOp
  | umin : LambekSpec.SimdBinOp
  | umax : LambekSpec.SimdBinOp
  | smin : LambekSpec.SimdBinOp
  | smax : LambekSpec.SimdBinOp
  | eq : LambekSpec.SimdBinOp
  | lt : LambekSpec.SimdBinOp
  | slt : LambekSpec.SimdBinOp
  | hadd : LambekSpec.SimdBinOp
  | mul : LambekSpec.SimdBinOp
  | andnot : LambekSpec.SimdBinOp
  | uaddSat : LambekSpec.SimdBinOp
  | usubSat : LambekSpec.SimdBinOp
  | saddSat : LambekSpec.SimdBinOp
  | ssubSat : LambekSpec.SimdBinOp
  | umulhi : LambekSpec.SimdBinOp
  | smulhi : LambekSpec.SimdBinOp
LambekSpec.SimdShiftOp : Type
  | shl : LambekSpec.SimdShiftOp
  | shr : LambekSpec.SimdShiftOp
  | sar : LambekSpec.SimdShiftOp
LambekSpec.SimdOp : Type
  | bin (op : LambekSpec.SimdBinOp) (sh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | shift (op : LambekSpec.SimdShiftOp) (sh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | splat (sh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | extract (sh : LambekSpec.SimdShape) (idx : Nat) : LambekSpec.SimdOp
  | insert (sh : LambekSpec.SimdShape) (idx : Nat) : LambekSpec.SimdOp
  | hsum (sh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | bitcast (fromSh toSh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | permute (w : LambekSpec.SimdWidth) : LambekSpec.SimdOp
  | alignr (w : LambekSpec.SimdWidth) (imm : Nat) : LambekSpec.SimdOp
  | clmul (w : LambekSpec.SimdWidth) (imm : Nat) : LambekSpec.SimdOp
  | bitmask (sh : LambekSpec.SimdShape) : LambekSpec.SimdOp
  | widen (w : LambekSpec.SimdWidth) (lane : LambekSpec.IntWidth) (signed hi : Bool)
      : LambekSpec.SimdOp
  | narrow (w : LambekSpec.SimdWidth) (lane : LambekSpec.IntWidth) (satSigned : Option Bool)
      : LambekSpec.SimdOp
  | dot4 (w : LambekSpec.SimdWidth) (signedB : Bool) : LambekSpec.SimdOp
  | select (w : LambekSpec.SimdWidth) : LambekSpec.SimdOp
LambekSpec.SimdValWf (sh : LambekSpec.SimdShape) (lanes : List UInt64) : Prop
LambekSpec.SimdVec (sh : LambekSpec.SimdShape) : Type := { lanes // LambekSpec.SimdValWf sh lanes }
LambekSpec.wfVec (sh : LambekSpec.SimdShape) (lanes : List UInt64) : Bool
LambekSpec.encodeSimdBytes (sh : LambekSpec.SimdShape) : List UInt64 → List UInt8
LambekSpec.decodeSimdBytes (sh : LambekSpec.SimdShape) (bs : List UInt8) : Option (List UInt64)
LambekSpec.simdSplat (sh : LambekSpec.SimdShape) (v : UInt64) : List UInt64
LambekSpec.simdExtractLane (sh : LambekSpec.SimdShape) (a : List UInt64) (idx : Nat) : Option UInt64
LambekSpec.simdInsertLane (sh : LambekSpec.SimdShape) (a : List UInt64) (idx : Nat) (v : UInt64) :
    Option (List UInt64)
LambekSpec.SimdShape.wrap (sh : LambekSpec.SimdShape) (n : Nat) : UInt64
LambekSpec.simdBinOp (op : LambekSpec.SimdBinOp) (sh : LambekSpec.SimdShape) (a b : List UInt64) :
    Option (List UInt64)
LambekSpec.simdShift (op : LambekSpec.SimdShiftOp) (sh : LambekSpec.SimdShape) (a : List UInt64)
    (amt : UInt64) : Option (List UInt64)
LambekSpec.simdHsum (sh : LambekSpec.SimdShape) (a : List UInt64) : Option UInt64
LambekSpec.wfVec_iff {sh : LambekSpec.SimdShape} {lanes : List UInt64} :
    LambekSpec.wfVec sh lanes = true ↔ LambekSpec.SimdValWf sh lanes
LambekSpec.encodeSimdBytes_length {sh : LambekSpec.SimdShape} {xs : List UInt64}
    (h : LambekSpec.SimdValWf sh xs) : (LambekSpec.encodeSimdBytes sh xs).length = sh.byteSize
LambekSpec.decodeSimdBytes_some_iff {sh : LambekSpec.SimdShape} {bs : List UInt8} :
    (∃ xs, LambekSpec.decodeSimdBytes sh bs = some xs) ↔ bs.length = sh.byteSize
LambekSpec.decode_encode_simd {sh : LambekSpec.SimdShape} {xs : List UInt64}
    (h : LambekSpec.SimdValWf sh xs) :
    LambekSpec.decodeSimdBytes sh (LambekSpec.encodeSimdBytes sh xs) = some xs
LambekSpec.decodeSimdBytes_wf {sh : LambekSpec.SimdShape} {bs : List UInt8} {xs : List UInt64}
    (h : LambekSpec.decodeSimdBytes sh bs = some xs) : LambekSpec.SimdValWf sh xs
LambekSpec.encode_decode_simd {sh : LambekSpec.SimdShape} {bs : List UInt8} {xs : List UInt64}
    (h : LambekSpec.decodeSimdBytes sh bs = some xs) : LambekSpec.encodeSimdBytes sh xs = bs
LambekSpec.simdSplat_wf (sh : LambekSpec.SimdShape) (v : UInt64) :
    LambekSpec.SimdValWf sh (LambekSpec.simdSplat sh v)
LambekSpec.simdExtractLane_trunc {sh : LambekSpec.SimdShape} {a : List UInt64} {idx : Nat}
    {x : UInt64} (h : LambekSpec.simdExtractLane sh a idx = some x) : sh.lane.trunc64 x = x
LambekSpec.simdInsertLane_wf {sh : LambekSpec.SimdShape} {a b : List UInt64} {idx : Nat}
    {v : UInt64} (h : LambekSpec.simdInsertLane sh a idx v = some b) : LambekSpec.SimdValWf sh b
LambekSpec.simdExtract_splat (sh : LambekSpec.SimdShape) (v : UInt64) {idx : Nat}
    (hi : idx < sh.laneCount) :
    LambekSpec.simdExtractLane sh (LambekSpec.simdSplat sh v) idx = some (sh.lane.trunc64 v)
LambekSpec.simdExtract_insert_same {sh : LambekSpec.SimdShape} {a b : List UInt64} {idx : Nat}
    {v : UInt64} (h : LambekSpec.simdInsertLane sh a idx v = some b) :
    LambekSpec.simdExtractLane sh b idx = some (sh.lane.trunc64 v)
LambekSpec.simdExtract_insert_other {sh : LambekSpec.SimdShape} {a b : List UInt64} {i j : Nat}
    {v : UInt64} (h : LambekSpec.simdInsertLane sh a i v = some b) (hne : i ≠ j) :
    LambekSpec.simdExtractLane sh b j = LambekSpec.simdExtractLane sh a j
LambekSpec.SimdShape.wrap_toNat (sh : LambekSpec.SimdShape) (n : Nat) :
    (sh.wrap n).toNat = n % 256 ^ sh.lane.byteWidth
LambekSpec.SimdShape.wrap_trunc (sh : LambekSpec.SimdShape) (n : Nat) :
    sh.lane.trunc64 (sh.wrap n) = sh.wrap n
LambekSpec.simdBinOp_wf {op : LambekSpec.SimdBinOp} {sh : LambekSpec.SimdShape}
    {a b out : List UInt64} (h : LambekSpec.simdBinOp op sh a b = some out) :
    LambekSpec.SimdValWf sh out
LambekSpec.simdBinOp_add_comm (sh : LambekSpec.SimdShape) (a b : List UInt64) :
    LambekSpec.simdBinOp LambekSpec.SimdBinOp.add sh a b =
      LambekSpec.simdBinOp LambekSpec.SimdBinOp.add sh b a
LambekSpec.simdBinOp_and_comm (sh : LambekSpec.SimdShape) (a b : List UInt64) :
    LambekSpec.simdBinOp LambekSpec.SimdBinOp.and sh a b =
      LambekSpec.simdBinOp LambekSpec.SimdBinOp.and sh b a
LambekSpec.simdBinOp_or_comm (sh : LambekSpec.SimdShape) (a b : List UInt64) :
    LambekSpec.simdBinOp LambekSpec.SimdBinOp.or sh a b =
      LambekSpec.simdBinOp LambekSpec.SimdBinOp.or sh b a
LambekSpec.simdBinOp_xor_comm (sh : LambekSpec.SimdShape) (a b : List UInt64) :
    LambekSpec.simdBinOp LambekSpec.SimdBinOp.xor sh a b =
      LambekSpec.simdBinOp LambekSpec.SimdBinOp.xor sh b a
LambekSpec.simdShift_wf {op : LambekSpec.SimdShiftOp} {sh : LambekSpec.SimdShape}
    {a out : List UInt64} {amt : UInt64} (h : LambekSpec.simdShift op sh a amt = some out) :
    LambekSpec.SimdValWf sh out
LambekSpec.simdHsum_trunc {sh : LambekSpec.SimdShape} {a : List UInt64} {x : UInt64}
    (h : LambekSpec.simdHsum sh a = some x) : sh.lane.trunc64 x = x
LambekSpec.simdHsum_splat (sh : LambekSpec.SimdShape) (v : UInt64) :
    LambekSpec.simdHsum sh (LambekSpec.simdSplat sh v) = some (sh.wrap (sh.laneCount * v.toNat))
```
<!-- LeanOverview END LambekSpec.SimdArith -->

</details>

<details>
<summary><code>LambekSpec.PCM</code></summary>

<!-- LeanOverview BEGIN LambekSpec.PCM -->
```text
LambekSpec.PosDyadicCoeff : Type
  num : Nat
  exp : Int
  odd : self.num % 2 = 1
LambekSpec.PosDyadic : Type
  num : Nat
  exp : Nat
  odd : self.num % 2 = 1
  le : self.num ≤ 2 ^ self.exp
LambekSpec.ShareExpr : Type
  const : Option LambekSpec.PosDyadic
  terms : List (Nat × LambekSpec.PosDyadicCoeff)
  sorted : List.Pairwise (fun a b ↦ a.fst < b.fst) self.terms
  nonempty : self.const.isSome = true ∨ self.terms ≠ []
LambekSpec.Perm : Type
  | empty : LambekSpec.Perm
  | uninit : LambekSpec.Perm
  | share (d : LambekSpec.PosDyadic) : LambekSpec.Perm
  | atomic (d : LambekSpec.PosDyadic) (object : Nat × Nat := (0, 1)) : LambekSpec.Perm
  | imm : LambekSpec.Perm
LambekSpec.Key : Type
  | slot (ℓ off : Nat) : LambekSpec.Key
  | baseOwn (ℓ : Nat) : LambekSpec.Key
  | poolCap (r : Nat) : LambekSpec.Key
  | poolDead (r : Nat) : LambekSpec.Key
  | reclaim (r ℓ off : Nat) : LambekSpec.Key
  | brand (r : Nat) : LambekSpec.Key
  | effect (e : LambekSpec.EffectKind) (tid : Nat := 0) : LambekSpec.Key
  | feat (f : LambekSpec.IsaFeat) : LambekSpec.Key
  | opaqueCap (oid tag : Nat) : LambekSpec.Key
  | stackTop (tid frameId : Nat) : LambekSpec.Key
  | stackFrame (ℓ : Nat) : LambekSpec.Key
  | threadHandle (tid : Nat) : LambekSpec.Key
LambekSpec.SortedFinMap (K V : Type) [LambekSpec.LinOrd K] [LambekSpec.PCM V] [DecidableEq V] : Type
  entries : List (K × V)
  sorted : List.Pairwise (fun a b ↦ LambekSpec.LinOrd.lt a.fst b.fst) self.entries
  noEmpty : ∀ (p : K × V), p ∈ self.entries → p.snd ≠ LambekSpec.PCM.unit
LambekSpec.SortedMap (K V : Type) [LambekSpec.LinOrd K] : Type
  entries : List (K × V)
  sorted : List.Pairwise (fun a b ↦ LambekSpec.LinOrd.lt a.fst b.fst) self.entries
LambekSpec.PosDyadicCoeff.le (a b : LambekSpec.PosDyadicCoeff) : Prop
LambekSpec.Perm.IsCancel : LambekSpec.Perm → Prop
LambekSpec.ProtectedPerm (p : LambekSpec.Perm) : Prop
LambekSpec.ObservablePerm (p : LambekSpec.Perm) : Prop
LambekSpec.PosDyadicCoeff.one : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.half (c : LambekSpec.PosDyadicCoeff) : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.double (c : LambekSpec.PosDyadicCoeff) : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.scaleTo (c : LambekSpec.PosDyadicCoeff) (E : Int) : Nat
LambekSpec.PosDyadicCoeff.stripTwosFuel : Nat → Nat → Int → LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.stripTwos (n : Nat) (e : Int) : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.add (a b : LambekSpec.PosDyadicCoeff) : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadicCoeff.mul (a b : LambekSpec.PosDyadicCoeff) : LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadic.one : LambekSpec.PosDyadic
LambekSpec.PosDyadic.half (d : LambekSpec.PosDyadic) : LambekSpec.PosDyadic
LambekSpec.PosDyadic.halfOne : LambekSpec.PosDyadic
LambekSpec.PosDyadic.split (d : LambekSpec.PosDyadic) : LambekSpec.PosDyadic × LambekSpec.PosDyadic
LambekSpec.PosDyadic.mul (a b : LambekSpec.PosDyadic) : LambekSpec.PosDyadic
LambekSpec.PosDyadic.toCoeff (d : LambekSpec.PosDyadic) : LambekSpec.PosDyadicCoeff
LambekSpec.ShareExpr.constExpr (d : LambekSpec.PosDyadic) : LambekSpec.ShareExpr
LambekSpec.ShareExpr.one : LambekSpec.ShareExpr
LambekSpec.ShareExpr.half : LambekSpec.ShareExpr
LambekSpec.ShareExpr.varExpr (v : Nat) : LambekSpec.ShareExpr
LambekSpec.ShareExpr.addOptCoeff :
    Option LambekSpec.PosDyadicCoeff →
      Option LambekSpec.PosDyadicCoeff → Option LambekSpec.PosDyadicCoeff
LambekSpec.ShareExpr.evalTerms (ts : List (Nat × LambekSpec.PosDyadicCoeff))
    (env : Nat → LambekSpec.PosDyadic) : Option LambekSpec.PosDyadicCoeff
LambekSpec.ShareExpr.evalOptCoeff (e : LambekSpec.ShareExpr) (env : Nat → LambekSpec.PosDyadic) :
    Option LambekSpec.PosDyadicCoeff
LambekSpec.ShareExpr.eval (e : LambekSpec.ShareExpr) (env : Nat → LambekSpec.PosDyadic) :
    Option LambekSpec.PosDyadic
LambekSpec.ShareExpr.mergeTermsAux
    (rec1 : List (Nat × LambekSpec.PosDyadicCoeff) → List (Nat × LambekSpec.PosDyadicCoeff))
    (v1 : Nat) (c1 : LambekSpec.PosDyadicCoeff) (t1 : List (Nat × LambekSpec.PosDyadicCoeff)) :
    List (Nat × LambekSpec.PosDyadicCoeff) → List (Nat × LambekSpec.PosDyadicCoeff)
LambekSpec.ShareExpr.mergeTerms :
    List (Nat × LambekSpec.PosDyadicCoeff) →
      List (Nat × LambekSpec.PosDyadicCoeff) → List (Nat × LambekSpec.PosDyadicCoeff)
LambekSpec.ShareExpr.scaleTerms (c : LambekSpec.PosDyadicCoeff)
    (ts : List (Nat × LambekSpec.PosDyadicCoeff)) : List (Nat × LambekSpec.PosDyadicCoeff)
LambekSpec.ShareExpr.scale (d : LambekSpec.PosDyadic) (e : LambekSpec.ShareExpr) :
    LambekSpec.ShareExpr
LambekSpec.ShareExpr.substTerms (σ : Nat → LambekSpec.ShareExpr) :
    List (Nat × LambekSpec.PosDyadicCoeff) → Option (Option LambekSpec.ShareExpr)
LambekSpec.ShareExpr.subst (σ : Nat → LambekSpec.ShareExpr) (e : LambekSpec.ShareExpr) :
    Option LambekSpec.ShareExpr
LambekSpec.ShareExpr.mentions (s : Nat) (e : LambekSpec.ShareExpr) : Bool
LambekSpec.ShareExpr.varsIn (allowed : List Nat) (e : LambekSpec.ShareExpr) : Bool
LambekSpec.ShareExpr.isAlwaysTotal (e : LambekSpec.ShareExpr) : Bool
LambekSpec.Perm.isReadable : LambekSpec.Perm → Bool
LambekSpec.Perm.op : LambekSpec.Perm → LambekSpec.Perm → Option LambekSpec.Perm
LambekSpec.Perm.isProtected (p : LambekSpec.Perm) : Bool
LambekSpec.Perm.isObservable : LambekSpec.Perm → Bool
LambekSpec.Key.toTuple : LambekSpec.Key → Nat × Nat × Nat × Nat
LambekSpec.SortedFinMap.empty {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] : LambekSpec.SortedFinMap K V
LambekSpec.SortedFinMap.singleton {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (k : K) (v : V) : LambekSpec.SortedFinMap K V
LambekSpec.SortedFinMap.lookupList {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V] :
    List (K × V) → K → V
LambekSpec.SortedFinMap.lookup {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V] [DecidableEq V]
    (m : LambekSpec.SortedFinMap K V) (k : K) : V
LambekSpec.SortedFinMap.mergeListAux {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (rec1 : List (K × V) → Option (List (K × V))) (k1 : K) (v1 : V)
    (t1 : List (K × V)) : List (K × V) → Option (List (K × V))
LambekSpec.SortedFinMap.rangeEntries {K V : Type} (mkKey : Nat → K) (lo : Nat) :
    Nat → V → List (K × V)
LambekSpec.SortedFinMap.inRange {K : Type} [LambekSpec.LinOrd K] (mkKey : Nat → K) (lo : Nat) :
    Nat → K → Bool
LambekSpec.SortedFinMap.range {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V] [DecidableEq V]
    (mkKey : Nat → K) (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j))
    (lo hi : Nat) (v : V) : LambekSpec.SortedFinMap K V
LambekSpec.SortedMap.empty {K V : Type} [LambekSpec.LinOrd K] : LambekSpec.SortedMap K V
LambekSpec.SortedMap.insertList {K V : Type} [LambekSpec.LinOrd K] (k : K) (v : V) :
    List (K × V) → List (K × V)
LambekSpec.SortedMap.insert {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V)
    (k : K) (v : V) : LambekSpec.SortedMap K V
LambekSpec.SortedMap.eraseList {K V : Type} [LambekSpec.LinOrd K] (k : K) :
    List (K × V) → List (K × V)
LambekSpec.SortedMap.erase {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V)
    (k : K) : LambekSpec.SortedMap K V
LambekSpec.SortedMap.mapWithKeyList {K V W : Type} (f : K → V → W) : List (K × V) → List (K × W)
LambekSpec.SortedMap.mapWithKey {K V W : Type} [LambekSpec.LinOrd K] (f : K → V → W)
    (m : LambekSpec.SortedMap K V) : LambekSpec.SortedMap K W
LambekSpec.SortedMap.mapVals {K V W : Type} [LambekSpec.LinOrd K] (f : V → W)
    (m : LambekSpec.SortedMap K V) : LambekSpec.SortedMap K W
LambekSpec.SortedMap.dom {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V) : List K
LambekSpec.WorldPerm : Type := LambekSpec.SortedFinMap LambekSpec.Key LambekSpec.Perm
LambekSpec.WorldPerm.empty : LambekSpec.WorldPerm
LambekSpec.WorldPerm.slotPerm (ℓ off : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.slotRange (ℓ lo hi : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.basePerm (ℓ : Nat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.poolCapPerm (r : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.poolDeadPerm (r : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.reclaimPerm (r ℓ off : Nat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.reclaimRange (r ℓ lo hi : Nat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.brandPerm (r : Nat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.effectPerm (e : LambekSpec.EffectKind) (tid : Nat := 0) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.featPerm (f : LambekSpec.IsaFeat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.opaquePerm (oid tag : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.stackTopPerm (tid frameId : Nat) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.stackFramePerm (ℓ : LambekSpec.Loc) : LambekSpec.WorldPerm
LambekSpec.WorldPerm.threadHandlePerm (tid : Nat) : LambekSpec.WorldPerm
LambekSpec.option_map_bind {α β γ : Type} (o : Option α) (f : α → β) (g : β → Option γ) :
    Option.map f o >>= g = do
      let x ← o
      g (f x)
LambekSpec.option_bind_map {α β γ : Type} (o : Option α) (g : α → Option β) (f : β → γ) :
    (do
        let x ← o
        Option.map f (g x)) =
      Option.map f (o >>= g)
LambekSpec.mem_map_elim {α β : Type} {f : α → β} {l : List α} {y : β} (h : y ∈ List.map f l) :
    ∃ x, x ∈ l ∧ f x = y
LambekSpec.mem_map_of_mem {α β : Type} (f : α → β) {xs : List α} {x : α} :
    x ∈ xs → f x ∈ List.map f xs
LambekSpec.two_pow_pos (n : Nat) : 0 < 2 ^ n
LambekSpec.nat_eq_of_not_lt {a b : Nat} (h1 : ¬a < b) (h2 : ¬b < a) : a = b
LambekSpec.option_bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o >>= f = some y) : ∃ x, o = some x ∧ f x = some y
LambekSpec.PosDyadicCoeff.num_pos (c : LambekSpec.PosDyadicCoeff) : 0 < c.num
LambekSpec.PosDyadicCoeff.ext {a b : LambekSpec.PosDyadicCoeff} (hn : a.num = b.num)
    (he : a.exp = b.exp) : a = b
LambekSpec.PosDyadicCoeff.scaleTo_pos (c : LambekSpec.PosDyadicCoeff) (E : Int) : 0 < c.scaleTo E
LambekSpec.PosDyadicCoeff.scaleTo_shift (c : LambekSpec.PosDyadicCoeff) {E1 E2 : Int}
    (h1 : c.exp ≤ E1) (h2 : E1 ≤ E2) : c.scaleTo E2 = c.scaleTo E1 * 2 ^ (E2 - E1).toNat
LambekSpec.PosDyadicCoeff.eq_of_scaleTo_eq {a b : LambekSpec.PosDyadicCoeff} {E : Int}
    (ha : a.exp ≤ E) (hb : b.exp ≤ E) (h : a.scaleTo E = b.scaleTo E) : a = b
LambekSpec.PosDyadicCoeff.stripTwosFuel_exp_le (fuel n : Nat) (e : Int) (hn : 0 < n)
    (hle : n ≤ fuel) : (LambekSpec.PosDyadicCoeff.stripTwosFuel fuel n e).exp ≤ e
LambekSpec.PosDyadicCoeff.stripTwos_exp_le (n : Nat) (e : Int) (hn : 0 < n) :
    (LambekSpec.PosDyadicCoeff.stripTwos n e).exp ≤ e
LambekSpec.PosDyadicCoeff.scaleTo_stripTwosFuel (fuel n : Nat) (e E : Int) (hn : 0 < n)
    (hle : n ≤ fuel) (he : e ≤ E) :
    (LambekSpec.PosDyadicCoeff.stripTwosFuel fuel n e).scaleTo E = n * 2 ^ (E - e).toNat
LambekSpec.PosDyadicCoeff.scaleTo_stripTwos (n : Nat) (e E : Int) (hn : 0 < n) (he : e ≤ E) :
    (LambekSpec.PosDyadicCoeff.stripTwos n e).scaleTo E = n * 2 ^ (E - e).toNat
LambekSpec.PosDyadicCoeff.add_exp_le (a b : LambekSpec.PosDyadicCoeff) :
    (a.add b).exp ≤ max a.exp b.exp
LambekSpec.PosDyadicCoeff.scaleTo_add (a b : LambekSpec.PosDyadicCoeff) {E : Int} (ha : a.exp ≤ E)
    (hb : b.exp ≤ E) : (a.add b).scaleTo E = a.scaleTo E + b.scaleTo E
LambekSpec.PosDyadicCoeff.scaleTo_mul (a b : LambekSpec.PosDyadicCoeff) (Eb : Int) :
    (a.mul b).scaleTo (a.exp + Eb) = a.num * b.scaleTo Eb
LambekSpec.PosDyadicCoeff.add_comm (a b : LambekSpec.PosDyadicCoeff) : a.add b = b.add a
LambekSpec.PosDyadicCoeff.add_assoc (a b c : LambekSpec.PosDyadicCoeff) :
    (a.add b).add c = a.add (b.add c)
LambekSpec.PosDyadicCoeff.add_cancel {a b c : LambekSpec.PosDyadicCoeff} (h : a.add c = b.add c) :
    a = b
LambekSpec.PosDyadicCoeff.half_add_half (c : LambekSpec.PosDyadicCoeff) : c.half.add c.half = c
LambekSpec.PosDyadicCoeff.mul_one_left (a : LambekSpec.PosDyadicCoeff) :
    LambekSpec.PosDyadicCoeff.one.mul a = a
LambekSpec.PosDyadicCoeff.mul_one_right (a : LambekSpec.PosDyadicCoeff) :
    a.mul LambekSpec.PosDyadicCoeff.one = a
LambekSpec.PosDyadicCoeff.mul_comm (a b : LambekSpec.PosDyadicCoeff) : a.mul b = b.mul a
LambekSpec.PosDyadicCoeff.mul_assoc (a b c : LambekSpec.PosDyadicCoeff) :
    (a.mul b).mul c = a.mul (b.mul c)
LambekSpec.PosDyadicCoeff.mul_add (a b c : LambekSpec.PosDyadicCoeff) :
    a.mul (b.add c) = (a.mul b).add (a.mul c)
LambekSpec.PosDyadicCoeff.add_mul (a b c : LambekSpec.PosDyadicCoeff) :
    (a.add b).mul c = (a.mul c).add (b.mul c)
LambekSpec.PosDyadicCoeff.le_refl (a : LambekSpec.PosDyadicCoeff) : a.le a
LambekSpec.PosDyadicCoeff.le_iff_scaleTo {a b : LambekSpec.PosDyadicCoeff} {E : Int}
    (ha : a.exp ≤ E) (hb : b.exp ≤ E) : a.le b ↔ a.scaleTo E ≤ b.scaleTo E
LambekSpec.PosDyadicCoeff.le_trans {a b c : LambekSpec.PosDyadicCoeff} (hab : a.le b)
    (hbc : b.le c) : a.le c
LambekSpec.PosDyadicCoeff.le_add_left (a b : LambekSpec.PosDyadicCoeff) : a.le (a.add b)
LambekSpec.PosDyadicCoeff.le_add_right (a b : LambekSpec.PosDyadicCoeff) : b.le (a.add b)
LambekSpec.PosDyadicCoeff.not_add_le_left (a b : LambekSpec.PosDyadicCoeff) : ¬(a.add b).le a
LambekSpec.PosDyadicCoeff.not_add_le_right (a b : LambekSpec.PosDyadicCoeff) : ¬(a.add b).le b
LambekSpec.PosDyadicCoeff.le_add_le_add {a1 a2 b1 b2 : LambekSpec.PosDyadicCoeff} (h1 : a1.le b1)
    (h2 : a2.le b2) : (a1.add a2).le (b1.add b2)
LambekSpec.PosDyadicCoeff.le_mul_right (c : LambekSpec.PosDyadicCoeff)
    {a b : LambekSpec.PosDyadicCoeff} (hab : a.le b) : (c.mul a).le (c.mul b)
LambekSpec.PosDyadicCoeff.le_one_iff (c : LambekSpec.PosDyadicCoeff) :
    c.le LambekSpec.PosDyadicCoeff.one ↔ 0 ≤ c.exp ∧ c.num ≤ 2 ^ c.exp.toNat
LambekSpec.PosDyadic.ext {a b : LambekSpec.PosDyadic} (hn : a.num = b.num) (he : a.exp = b.exp) :
    a = b
LambekSpec.PosDyadic.toCoeff_inj {a b : LambekSpec.PosDyadic} (h : a.toCoeff = b.toCoeff) : a = b
LambekSpec.PosDyadic.toCoeff_one : LambekSpec.PosDyadic.one.toCoeff = LambekSpec.PosDyadicCoeff.one
LambekSpec.PosDyadic.toCoeff_half (d : LambekSpec.PosDyadic) : d.half.toCoeff = d.toCoeff.half
LambekSpec.PosDyadic.toCoeff_mul (a b : LambekSpec.PosDyadic) :
    (a.mul b).toCoeff = a.toCoeff.mul b.toCoeff
LambekSpec.PosDyadic.toCoeff_le_one (d : LambekSpec.PosDyadic) :
    d.toCoeff.le LambekSpec.PosDyadicCoeff.one
LambekSpec.PosDyadic.one_exclusive (b : LambekSpec.PosDyadic) :
    LambekSpec.PosDyadic.one.add? b = none
LambekSpec.PosDyadic.mul_one_left (a : LambekSpec.PosDyadic) : LambekSpec.PosDyadic.one.mul a = a
LambekSpec.PosDyadic.mul_one_right (a : LambekSpec.PosDyadic) : a.mul LambekSpec.PosDyadic.one = a
LambekSpec.PosDyadic.mul_comm (a b : LambekSpec.PosDyadic) : a.mul b = b.mul a
LambekSpec.PosDyadic.mul_assoc (a b c : LambekSpec.PosDyadic) : (a.mul b).mul c = a.mul (b.mul c)
LambekSpec.PosDyadic.mul_split (a b : LambekSpec.PosDyadic) :
    (a.mul b).split = (a.mul b.split.fst, a.mul b.split.snd)
LambekSpec.ShareExpr.ext {a b : LambekSpec.ShareExpr} (hc : a.const = b.const)
    (ht : a.terms = b.terms) : a = b
LambekSpec.ShareExpr.addOptCoeff_none_right (x : Option LambekSpec.PosDyadicCoeff) :
    LambekSpec.ShareExpr.addOptCoeff x none = x
LambekSpec.ShareExpr.addOptCoeff_comm (x y : Option LambekSpec.PosDyadicCoeff) :
    LambekSpec.ShareExpr.addOptCoeff x y = LambekSpec.ShareExpr.addOptCoeff y x
LambekSpec.ShareExpr.addOptCoeff_assoc (x y z : Option LambekSpec.PosDyadicCoeff) :
    LambekSpec.ShareExpr.addOptCoeff (LambekSpec.ShareExpr.addOptCoeff x y) z =
      LambekSpec.ShareExpr.addOptCoeff x (LambekSpec.ShareExpr.addOptCoeff y z)
LambekSpec.ShareExpr.addOptCoeff_map_mul (c : LambekSpec.PosDyadicCoeff)
    (x y : Option LambekSpec.PosDyadicCoeff) :
    Option.map c.mul (LambekSpec.ShareExpr.addOptCoeff x y) =
      LambekSpec.ShareExpr.addOptCoeff (Option.map c.mul x) (Option.map c.mul y)
LambekSpec.ShareExpr.evalTerms_isSome_of_ne_nil {ts : List (Nat × LambekSpec.PosDyadicCoeff)}
    (hne : ts ≠ []) (env : Nat → LambekSpec.PosDyadic) :
    ∃ x, LambekSpec.ShareExpr.evalTerms ts env = some x
LambekSpec.ShareExpr.evalOptCoeff_isSome (e : LambekSpec.ShareExpr)
    (env : Nat → LambekSpec.PosDyadic) : ∃ x, e.evalOptCoeff env = some x
LambekSpec.ShareExpr.eval_constExpr (d : LambekSpec.PosDyadic) (env : Nat → LambekSpec.PosDyadic) :
    (LambekSpec.ShareExpr.constExpr d).eval env = some d
LambekSpec.ShareExpr.eval_varExpr (v : Nat) (env : Nat → LambekSpec.PosDyadic) :
    (LambekSpec.ShareExpr.varExpr v).eval env = some (env v)
LambekSpec.ShareExpr.mergeTerms_nil_right (l1 : List (Nat × LambekSpec.PosDyadicCoeff)) :
    LambekSpec.ShareExpr.mergeTerms l1 [] = l1
LambekSpec.ShareExpr.mergeTerms_mem_fst (l1 l2 : List (Nat × LambekSpec.PosDyadicCoeff))
    (p : Nat × LambekSpec.PosDyadicCoeff) :
    p ∈ LambekSpec.ShareExpr.mergeTerms l1 l2 → (∃ c, (p.fst, c) ∈ l1) ∨ ∃ c, (p.fst, c) ∈ l2
LambekSpec.ShareExpr.mergeTerms_sorted {l1 l2 : List (Nat × LambekSpec.PosDyadicCoeff)}
    (h1 : List.Pairwise (fun a b ↦ a.fst < b.fst) l1)
    (h2 : List.Pairwise (fun a b ↦ a.fst < b.fst) l2) :
    List.Pairwise (fun a b ↦ a.fst < b.fst) (LambekSpec.ShareExpr.mergeTerms l1 l2)
LambekSpec.ShareExpr.mergeTerms_ne_nil {l1 l2 : List (Nat × LambekSpec.PosDyadicCoeff)}
    (h : l1 ≠ [] ∨ l2 ≠ []) : LambekSpec.ShareExpr.mergeTerms l1 l2 ≠ []
LambekSpec.ShareExpr.mergeTerms_comm (l1 l2 : List (Nat × LambekSpec.PosDyadicCoeff)) :
    LambekSpec.ShareExpr.mergeTerms l1 l2 = LambekSpec.ShareExpr.mergeTerms l2 l1
LambekSpec.ShareExpr.evalTerms_mergeTerms (l1 l2 : List (Nat × LambekSpec.PosDyadicCoeff))
    (env : Nat → LambekSpec.PosDyadic) :
    LambekSpec.ShareExpr.evalTerms (LambekSpec.ShareExpr.mergeTerms l1 l2) env =
      LambekSpec.ShareExpr.addOptCoeff (LambekSpec.ShareExpr.evalTerms l1 env)
        (LambekSpec.ShareExpr.evalTerms l2 env)
LambekSpec.ShareExpr.scaleTerms_sorted (c : LambekSpec.PosDyadicCoeff)
    {ts : List (Nat × LambekSpec.PosDyadicCoeff)} (hs : List.Pairwise (fun a b ↦ a.fst < b.fst) ts) :
    List.Pairwise (fun a b ↦ a.fst < b.fst) (LambekSpec.ShareExpr.scaleTerms c ts)
LambekSpec.ShareExpr.evalTerms_scaleTerms (c : LambekSpec.PosDyadicCoeff)
    (ts : List (Nat × LambekSpec.PosDyadicCoeff)) (env : Nat → LambekSpec.PosDyadic) :
    LambekSpec.ShareExpr.evalTerms (LambekSpec.ShareExpr.scaleTerms c ts) env =
      Option.map c.mul (LambekSpec.ShareExpr.evalTerms ts env)
LambekSpec.ShareExpr.evalOptCoeff_scale (d : LambekSpec.PosDyadic) (e : LambekSpec.ShareExpr)
    (env : Nat → LambekSpec.PosDyadic) :
    (LambekSpec.ShareExpr.scale d e).evalOptCoeff env = Option.map d.toCoeff.mul (e.evalOptCoeff env)
LambekSpec.ShareExpr.eval_scale (d : LambekSpec.PosDyadic) (e : LambekSpec.ShareExpr)
    (env : Nat → LambekSpec.PosDyadic) {v : LambekSpec.PosDyadic} (h : e.eval env = some v) :
    (LambekSpec.ShareExpr.scale d e).eval env = some (d.mul v)
LambekSpec.ShareExpr.mem_of_varsIn {allowed : List Nat} {e : LambekSpec.ShareExpr} {v : Nat}
    (h : LambekSpec.ShareExpr.varsIn allowed e = true)
    (hm : LambekSpec.ShareExpr.mentions v e = true) : v ∈ allowed
LambekSpec.ShareExpr.eval_congr {e : LambekSpec.ShareExpr} {env1 env2 : Nat → LambekSpec.PosDyadic}
    (h : ∀ (v : Nat), LambekSpec.ShareExpr.mentions v e = true → env1 v = env2 v) :
    e.eval env1 = e.eval env2
LambekSpec.ShareExpr.eval_subst_of_mentions {σ : Nat → LambekSpec.ShareExpr}
    {e e' : LambekSpec.ShareExpr} {env env' : Nat → LambekSpec.PosDyadic}
    (hσ : ∀ (v : Nat), LambekSpec.ShareExpr.mentions v e = true → (σ v).eval env = some (env' v))
    (hs : LambekSpec.ShareExpr.subst σ e = some e') : e'.eval env = e.eval env'
LambekSpec.ShareExpr.eval_subst {σ : Nat → LambekSpec.ShareExpr} {e e' : LambekSpec.ShareExpr}
    {env env' : Nat → LambekSpec.PosDyadic} (hσ : ∀ (v : Nat), (σ v).eval env = some (env' v))
    (hs : LambekSpec.ShareExpr.subst σ e = some e') : e'.eval env = e.eval env'
LambekSpec.ShareExpr.evalOptCoeff_mono (e : LambekSpec.ShareExpr)
    {env1 env2 : Nat → LambekSpec.PosDyadic}
    (henv : ∀ (v : Nat), (env1 v).toCoeff.le (env2 v).toCoeff) {x1 x2 : LambekSpec.PosDyadicCoeff}
    (h1 : e.evalOptCoeff env1 = some x1) (h2 : e.evalOptCoeff env2 = some x2) : x1.le x2
LambekSpec.ShareExpr.eval_of_isAlwaysTotal {e : LambekSpec.ShareExpr} (ht : e.isAlwaysTotal = true)
    (env : Nat → LambekSpec.PosDyadic) : ∃ d, e.eval env = some d
LambekSpec.ShareExpr.subst_varExpr (e : LambekSpec.ShareExpr) :
    LambekSpec.ShareExpr.subst LambekSpec.ShareExpr.varExpr e = some e
LambekSpec.Perm.isReadable_atomic (d : LambekSpec.PosDyadic) {k : Nat × Nat} :
    (LambekSpec.Perm.atomic d k).isReadable = false
LambekSpec.Perm.op_empty_left (x : LambekSpec.Perm) :
    LambekSpec.PCM.op LambekSpec.Perm.empty x = some x
LambekSpec.Perm.op_empty_right (x : LambekSpec.Perm) :
    LambekSpec.PCM.op x LambekSpec.Perm.empty = some x
LambekSpec.Perm.exclusive_share_one :
    LambekSpec.PCM.Exclusive (LambekSpec.Perm.share LambekSpec.PosDyadic.one)
LambekSpec.Perm.exclusive_atomic_one {k : Nat × Nat} :
    LambekSpec.PCM.Exclusive (LambekSpec.Perm.atomic LambekSpec.PosDyadic.one k)
LambekSpec.Perm.share_one_compat {p : LambekSpec.Perm} :
    LambekSpec.PCM.Compat (LambekSpec.Perm.share LambekSpec.PosDyadic.one) p ↔
      p = LambekSpec.Perm.empty
LambekSpec.Perm.atomic_one_compat {k : Nat × Nat} {p : LambekSpec.Perm} :
    LambekSpec.PCM.Compat (LambekSpec.Perm.atomic LambekSpec.PosDyadic.one k) p ↔
      p = LambekSpec.Perm.empty
LambekSpec.Perm.exclusive_uninit : LambekSpec.PCM.Exclusive LambekSpec.Perm.uninit
LambekSpec.Perm.imm_idem :
    LambekSpec.PCM.op LambekSpec.Perm.imm LambekSpec.Perm.imm = some LambekSpec.Perm.imm
LambekSpec.Perm.share_split_op (d : LambekSpec.PosDyadic) :
    LambekSpec.PCM.op (LambekSpec.Perm.share d.split.fst) (LambekSpec.Perm.share d.split.snd) =
      some (LambekSpec.Perm.share d)
LambekSpec.Perm.atomic_split_op (d : LambekSpec.PosDyadic) {k : Nat × Nat} :
    LambekSpec.PCM.op (LambekSpec.Perm.atomic d.split.fst k) (LambekSpec.Perm.atomic d.split.snd k) =
      some (LambekSpec.Perm.atomic d k)
LambekSpec.Perm.share_cancel {a b : LambekSpec.Perm} {d : LambekSpec.PosDyadic}
    {r : LambekSpec.Perm} (hac : LambekSpec.PCM.op a (LambekSpec.Perm.share d) = some r)
    (hbc : LambekSpec.PCM.op b (LambekSpec.Perm.share d) = some r) : a = b
LambekSpec.Perm.atomic_cancel {k : Nat × Nat} {a b : LambekSpec.Perm} {d : LambekSpec.PosDyadic}
    {r : LambekSpec.Perm} (hac : LambekSpec.PCM.op a (LambekSpec.Perm.atomic d k) = some r)
    (hbc : LambekSpec.PCM.op b (LambekSpec.Perm.atomic d k) = some r) : a = b
LambekSpec.Perm.uninit_cancel {a b r : LambekSpec.Perm}
    (hac : LambekSpec.PCM.op a LambekSpec.Perm.uninit = some r)
    (hbc : LambekSpec.PCM.op b LambekSpec.Perm.uninit = some r) : a = b
LambekSpec.Perm.op_cancel_of_isCancel {a b c r : LambekSpec.Perm} (hc : c.IsCancel)
    (hac : LambekSpec.PCM.op a c = some r) (hbc : LambekSpec.PCM.op b c = some r) : a = b
LambekSpec.Perm.fpu_uninit_to_share_one :
    LambekSpec.PCM.FPU LambekSpec.Perm.uninit (LambekSpec.Perm.share LambekSpec.PosDyadic.one)
LambekSpec.Perm.fpu_share_one_to_uninit :
    LambekSpec.PCM.FPU (LambekSpec.Perm.share LambekSpec.PosDyadic.one) LambekSpec.Perm.uninit
LambekSpec.Perm.fpu_share_one_to_atomic_one {k : Nat × Nat} :
    LambekSpec.PCM.FPU (LambekSpec.Perm.share LambekSpec.PosDyadic.one)
      (LambekSpec.Perm.atomic LambekSpec.PosDyadic.one k)
LambekSpec.Perm.fpu_atomic_one_to_share_one {k : Nat × Nat} :
    LambekSpec.PCM.FPU (LambekSpec.Perm.atomic LambekSpec.PosDyadic.one k)
      (LambekSpec.Perm.share LambekSpec.PosDyadic.one)
LambekSpec.Perm.fpu_share_one_to_imm :
    LambekSpec.PCM.FPU (LambekSpec.Perm.share LambekSpec.PosDyadic.one) LambekSpec.Perm.imm
LambekSpec.Perm.fpu_uninit_to_imm : LambekSpec.PCM.FPU LambekSpec.Perm.uninit LambekSpec.Perm.imm
LambekSpec.perm_op_share_left {d : LambekSpec.PosDyadic} {q r : LambekSpec.Perm}
    (hop : LambekSpec.PCM.op (LambekSpec.Perm.share d) q = some r) :
    ∃ d', r = LambekSpec.Perm.share d'
LambekSpec.perm_op_atomic_left {k : Nat × Nat} {d : LambekSpec.PosDyadic} {q r : LambekSpec.Perm}
    (hop : LambekSpec.PCM.op (LambekSpec.Perm.atomic d k) q = some r) :
    ∃ d', r = LambekSpec.Perm.atomic d' k
LambekSpec.perm_op_imm_left {q r : LambekSpec.Perm}
    (hop : LambekSpec.PCM.op LambekSpec.Perm.imm q = some r) : r = LambekSpec.Perm.imm
LambekSpec.observable_atomic (d : LambekSpec.PosDyadic) {k : Nat × Nat} :
    LambekSpec.ObservablePerm (LambekSpec.Perm.atomic d k)
LambekSpec.not_protected_atomic (d : LambekSpec.PosDyadic) {k : Nat × Nat} :
    ¬LambekSpec.ProtectedPerm (LambekSpec.Perm.atomic d k)
LambekSpec.ProtectedPerm.toObservable {p : LambekSpec.Perm} (hp : LambekSpec.ProtectedPerm p) :
    LambekSpec.ObservablePerm p
LambekSpec.Key.toTuple_injective (a b : LambekSpec.Key) (h : a.toTuple = b.toTuple) : a = b
LambekSpec.Key.stackTop_disjoint {tid1 tid2 f1 f2 : Nat} (h : (tid1, f1) ≠ (tid2, f2)) :
    LambekSpec.Key.stackTop tid1 f1 ≠ LambekSpec.Key.stackTop tid2 f2
LambekSpec.Key.effect_disjoint {e₁ e₂ : LambekSpec.EffectKind} {t₁ t₂ : Nat}
    (h : (e₁, t₁) ≠ (e₂, t₂)) : LambekSpec.Key.effect e₁ t₁ ≠ LambekSpec.Key.effect e₂ t₂
LambekSpec.Key.feat_disjoint {a b : LambekSpec.IsaFeat} (h : a ≠ b) :
    LambekSpec.Key.feat a ≠ LambekSpec.Key.feat b
LambekSpec.Key.slot_strictMono (ℓ : Nat) {i j : Nat} (h : i < j) :
    LambekSpec.LinOrd.lt (LambekSpec.Key.slot ℓ i) (LambekSpec.Key.slot ℓ j)
LambekSpec.Key.reclaim_strictMono (r ℓ : Nat) {i j : Nat} (h : i < j) :
    LambekSpec.LinOrd.lt (LambekSpec.Key.reclaim r ℓ i) (LambekSpec.Key.reclaim r ℓ j)
LambekSpec.SortedFinMap.lookupList_lt_head {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    {k k' : K} {v : V} {rest : List (K × V)} (hlt : LambekSpec.LinOrd.lt k k') :
    LambekSpec.SortedFinMap.lookupList ((k', v) :: rest) k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookupList_eq_head {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    (k : K) (v : V) (rest : List (K × V)) : LambekSpec.SortedFinMap.lookupList ((k, v) :: rest) k = v
LambekSpec.SortedFinMap.lookupList_gt_head {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    {k k' : K} {v : V} {rest : List (K × V)} (hgt : LambekSpec.LinOrd.lt k' k) :
    LambekSpec.SortedFinMap.lookupList ((k', v) :: rest) k = LambekSpec.SortedFinMap.lookupList rest k
LambekSpec.SortedFinMap.lookupList_of_lt_all {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    {k : K} {l : List (K × V)} (h : ∀ (p : K × V), p ∈ l → LambekSpec.LinOrd.lt k p.fst) :
    LambekSpec.SortedFinMap.lookupList l k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookupList_of_le_all {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    {k k0 : K} {l : List (K × V)} (hkle : LambekSpec.LinOrd.lt k k0 ∨ k = k0)
    (hall : ∀ (p : K × V), p ∈ l → LambekSpec.LinOrd.lt k0 p.fst) :
    LambekSpec.SortedFinMap.lookupList l k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.entries_eq_of_lookup_eq {K V : Type} [LambekSpec.LinOrd K]
    [LambekSpec.PCM V] (l1 l2 : List (K × V)) :
    List.Pairwise (fun a b ↦ LambekSpec.LinOrd.lt a.fst b.fst) l1 →
      List.Pairwise (fun a b ↦ LambekSpec.LinOrd.lt a.fst b.fst) l2 →
        (∀ (p : K × V), p ∈ l1 → p.snd ≠ LambekSpec.PCM.unit) →
          (∀ (p : K × V), p ∈ l2 → p.snd ≠ LambekSpec.PCM.unit) →
            (∀ (k : K),
                LambekSpec.SortedFinMap.lookupList l1 k = LambekSpec.SortedFinMap.lookupList l2 k) →
              l1 = l2
LambekSpec.SortedFinMap.ext {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V] [DecidableEq V]
    {a b : LambekSpec.SortedFinMap K V} (h : ∀ (k : K), a.lookup k = b.lookup k) : a = b
LambekSpec.SortedFinMap.lookup_empty {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (k : K) : LambekSpec.SortedFinMap.empty.lookup k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookup_singleton_eq {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (k : K) (v : V) : (LambekSpec.SortedFinMap.singleton k v).lookup k = v
LambekSpec.SortedFinMap.lookup_singleton_ne {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {k k' : K} (hne : k' ≠ k) (v : V) :
    (LambekSpec.SortedFinMap.singleton k v).lookup k' = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookup_singleton {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] [DecidableEq K] (k k' : K) (v : V) :
    (LambekSpec.SortedFinMap.singleton k v).lookup k' = if k' = k then v else LambekSpec.PCM.unit
LambekSpec.SortedFinMap.op_lookup {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b c : LambekSpec.SortedFinMap K V} (h : LambekSpec.PCM.op a b = some c)
    (k : K) : LambekSpec.PCM.op (a.lookup k) (b.lookup k) = some (c.lookup k)
LambekSpec.SortedFinMap.op_eq_none_iff {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b : LambekSpec.SortedFinMap K V} :
    LambekSpec.PCM.op a b = none ↔ ∃ k, LambekSpec.PCM.op (a.lookup k) (b.lookup k) = none
LambekSpec.SortedFinMap.compat_iff_lookup {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b : LambekSpec.SortedFinMap K V} :
    LambekSpec.PCM.Compat a b ↔ ∀ (k : K), LambekSpec.PCM.Compat (a.lookup k) (b.lookup k)
LambekSpec.SortedFinMap.fpu_singleton {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {k : K} {v1 v2 : V} (hv : LambekSpec.PCM.FPU v1 v2) :
    LambekSpec.PCM.FPU (LambekSpec.SortedFinMap.singleton k v1)
      (LambekSpec.SortedFinMap.singleton k v2)
LambekSpec.SortedFinMap.exclusive_singleton {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {k : K} {v : V} (hv : LambekSpec.PCM.Exclusive v)
    {f r : LambekSpec.SortedFinMap K V}
    (h : LambekSpec.PCM.op (LambekSpec.SortedFinMap.singleton k v) f = some r) :
    f.lookup k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.op_singleton_same {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (k : K) {v1 v2 v : V} (h : LambekSpec.PCM.op v1 v2 = some v) :
    LambekSpec.PCM.op (LambekSpec.SortedFinMap.singleton k v1)
        (LambekSpec.SortedFinMap.singleton k v2) =
      some (LambekSpec.SortedFinMap.singleton k v)
LambekSpec.SortedFinMap.lookup_cancel_at {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b c r : LambekSpec.SortedFinMap K V} {k : K}
    (hcancel :
      ∀ (x y z : V),
        LambekSpec.PCM.op x (c.lookup k) = some z → LambekSpec.PCM.op y (c.lookup k) = some z → x = y)
    (hac : LambekSpec.PCM.op a c = some r) (hbc : LambekSpec.PCM.op b c = some r) :
    a.lookup k = b.lookup k
LambekSpec.SortedFinMap.rangeEntries_mem {K V : Type} (mkKey : Nat → K) (lo n : Nat) (v : V)
    {p : K × V} (hp : p ∈ LambekSpec.SortedFinMap.rangeEntries mkKey lo n v) :
    ∃ i, lo ≤ i ∧ i < lo + n ∧ p = (mkKey i, v)
LambekSpec.SortedFinMap.rangeEntries_sorted {K V : Type} [LambekSpec.LinOrd K] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo n : Nat) (v : V) :
    List.Pairwise (fun a b ↦ LambekSpec.LinOrd.lt a.fst b.fst)
      (LambekSpec.SortedFinMap.rangeEntries mkKey lo n v)
LambekSpec.SortedFinMap.rangeEntries_noEmpty {K V : Type} [LambekSpec.PCM V] (mkKey : Nat → K)
    (lo n : Nat) {v : V} (hv : v ≠ LambekSpec.PCM.unit) (p : K × V) :
    p ∈ LambekSpec.SortedFinMap.rangeEntries mkKey lo n v → p.snd ≠ LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookupList_rangeEntries {K V : Type} [LambekSpec.LinOrd K]
    [LambekSpec.PCM V] (mkKey : Nat → K) (lo n : Nat) (v : V) (k : K) :
    LambekSpec.SortedFinMap.lookupList (LambekSpec.SortedFinMap.rangeEntries mkKey lo n v) k =
      if LambekSpec.SortedFinMap.inRange mkKey lo n k = true then v else LambekSpec.PCM.unit
LambekSpec.SortedFinMap.inRange_eq_true_iff {K : Type} [LambekSpec.LinOrd K] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo n : Nat) (k : K) :
    LambekSpec.SortedFinMap.inRange mkKey lo n k = true ↔ ∃ i, lo ≤ i ∧ i < lo + n ∧ k = mkKey i
LambekSpec.SortedFinMap.lookup_range {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo hi : Nat) (v : V)
    (k : K) :
    (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v).lookup k =
      if LambekSpec.SortedFinMap.inRange mkKey lo (hi - lo) k = true then v else LambekSpec.PCM.unit
LambekSpec.SortedFinMap.lookup_range_in {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) {lo hi i : Nat}
    (h1 : lo ≤ i) (h2 : i < hi) (v : V) :
    (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v).lookup (mkKey i) = v
LambekSpec.SortedFinMap.lookup_range_out {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) {lo hi : Nat} {k : K}
    (hout : ∀ (i : Nat), lo ≤ i → i < hi → k ≠ mkKey i) (v : V) :
    (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v).lookup k = LambekSpec.PCM.unit
LambekSpec.SortedFinMap.range_empty {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (p : Nat) (v : V) :
    LambekSpec.SortedFinMap.range mkKey ⋯ p p v = LambekSpec.SortedFinMap.empty
LambekSpec.SortedFinMap.range_singleton {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo : Nat) (v : V) :
    LambekSpec.SortedFinMap.range mkKey ⋯ lo (lo + 1) v =
      LambekSpec.SortedFinMap.singleton (mkKey lo) v
LambekSpec.SortedFinMap.range_split {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (v : V) :
    LambekSpec.PCM.op (LambekSpec.SortedFinMap.range mkKey ⋯ lo mid v)
        (LambekSpec.SortedFinMap.range mkKey ⋯ mid hi v) =
      some (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v)
LambekSpec.SortedFinMap.range_op {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo hi : Nat)
    {v1 v2 v : V} (hop : LambekSpec.PCM.op v1 v2 = some v) :
    LambekSpec.PCM.op (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v1)
        (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v2) =
      some (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v)
LambekSpec.SortedFinMap.range_fpu {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] (mkKey : Nat → K)
    (hmono : ∀ {i j : Nat}, i < j → LambekSpec.LinOrd.lt (mkKey i) (mkKey j)) (lo hi : Nat)
    {v1 v2 : V} (hv : LambekSpec.PCM.FPU v1 v2) :
    LambekSpec.PCM.FPU (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v1)
      (LambekSpec.SortedFinMap.range mkKey ⋯ lo hi v2)
LambekSpec.SortedMap.ext {K V : Type} [LambekSpec.LinOrd K] {a b : LambekSpec.SortedMap K V}
    (h : ∀ (k : K), a.find? k = b.find? k) : a = b
LambekSpec.SortedMap.mem_dom_iff {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V)
    (k : K) : k ∈ m.dom ↔ (m.find? k).isSome = true
LambekSpec.SortedMap.dom_mapWithKey {K V W : Type} [LambekSpec.LinOrd K] (f : K → V → W)
    (m : LambekSpec.SortedMap K V) : (LambekSpec.SortedMap.mapWithKey f m).dom = m.dom
LambekSpec.SortedMap.dom_sorted {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V) :
    List.Pairwise LambekSpec.LinOrd.lt m.dom
LambekSpec.SortedMap.insert_insert_same {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) (k : K) (v1 v2 : V) : (m.insert k v1).insert k v2 = m.insert k v2
LambekSpec.SortedMap.insert_insert_comm {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) {k1 k2 : K} (hne : k1 ≠ k2) (v1 v2 : V) :
    (m.insert k1 v1).insert k2 v2 = (m.insert k2 v2).insert k1 v1
LambekSpec.SortedMap.erase_insert_same {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) (k : K) (v : V) : (m.insert k v).erase k = m.erase k
LambekSpec.WorldPerm.lookup_slotRange_eq (ℓ lo hi off : Nat) (p : LambekSpec.Perm) :
    LambekSpec.SortedFinMap.lookup (LambekSpec.WorldPerm.slotRange ℓ lo hi p)
        (LambekSpec.Key.slot ℓ off) =
      if lo ≤ off ∧ off < hi then p else LambekSpec.Perm.empty
LambekSpec.WorldPerm.lookup_slotRange_ne {ℓ lo hi : Nat} {p : LambekSpec.Perm} {k : LambekSpec.Key}
    (hk : ∀ (off : Nat), lo ≤ off → off < hi → k ≠ LambekSpec.Key.slot ℓ off) :
    LambekSpec.SortedFinMap.lookup (LambekSpec.WorldPerm.slotRange ℓ lo hi p) k =
      LambekSpec.Perm.empty
LambekSpec.WorldPerm.lookup_reclaimRange_eq (r ℓ lo hi off : Nat) :
    LambekSpec.SortedFinMap.lookup (LambekSpec.WorldPerm.reclaimRange r ℓ lo hi)
        (LambekSpec.Key.reclaim r ℓ off) =
      if lo ≤ off ∧ off < hi then LambekSpec.Perm.share LambekSpec.PosDyadic.one
      else LambekSpec.Perm.empty
LambekSpec.WorldPerm.lookup_reclaimRange_ne {r ℓ lo hi : Nat} {k : LambekSpec.Key}
    (hk : ∀ (off : Nat), lo ≤ off → off < hi → k ≠ LambekSpec.Key.reclaim r ℓ off) :
    LambekSpec.SortedFinMap.lookup (LambekSpec.WorldPerm.reclaimRange r ℓ lo hi) k =
      LambekSpec.Perm.empty
LambekSpec.WorldPerm.slotRange_empty (ℓ p : Nat) (m : LambekSpec.Perm) :
    LambekSpec.WorldPerm.slotRange ℓ p p m = LambekSpec.WorldPerm.empty
LambekSpec.WorldPerm.slotRange_singleton (ℓ off : Nat) (m : LambekSpec.Perm) :
    LambekSpec.WorldPerm.slotRange ℓ off (off + 1) m = LambekSpec.WorldPerm.slotPerm ℓ off m
LambekSpec.WorldPerm.slotRange_split {ℓ lo mid hi : Nat} {m : LambekSpec.Perm} (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.slotRange ℓ lo mid m)
        (LambekSpec.WorldPerm.slotRange ℓ mid hi m) =
      some (LambekSpec.WorldPerm.slotRange ℓ lo hi m)
LambekSpec.WorldPerm.slotRange_op {ℓ lo hi : Nat} {m1 m2 m : LambekSpec.Perm}
    (h : LambekSpec.PCM.op m1 m2 = some m) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.slotRange ℓ lo hi m1)
        (LambekSpec.WorldPerm.slotRange ℓ lo hi m2) =
      some (LambekSpec.WorldPerm.slotRange ℓ lo hi m)
LambekSpec.WorldPerm.slotRange_fpu_uninit_to_share_one (ℓ lo hi : Nat) :
    LambekSpec.PCM.FPU (LambekSpec.WorldPerm.slotRange ℓ lo hi LambekSpec.Perm.uninit)
      (LambekSpec.WorldPerm.slotRange ℓ lo hi (LambekSpec.Perm.share LambekSpec.PosDyadic.one))
LambekSpec.WorldPerm.slotRange_fpu_share_one_to_uninit (ℓ lo hi : Nat) :
    LambekSpec.PCM.FPU
      (LambekSpec.WorldPerm.slotRange ℓ lo hi (LambekSpec.Perm.share LambekSpec.PosDyadic.one))
      (LambekSpec.WorldPerm.slotRange ℓ lo hi LambekSpec.Perm.uninit)
LambekSpec.WorldPerm.reclaimRange_empty (r ℓ p : Nat) :
    LambekSpec.WorldPerm.reclaimRange r ℓ p p = LambekSpec.WorldPerm.empty
LambekSpec.WorldPerm.reclaimRange_singleton (r ℓ off : Nat) :
    LambekSpec.WorldPerm.reclaimRange r ℓ off (off + 1) = LambekSpec.WorldPerm.reclaimPerm r ℓ off
LambekSpec.WorldPerm.reclaimRange_split {r ℓ lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.reclaimRange r ℓ lo mid)
        (LambekSpec.WorldPerm.reclaimRange r ℓ mid hi) =
      some (LambekSpec.WorldPerm.reclaimRange r ℓ lo hi)
LambekSpec.WorldPerm.poolCap_one_exclusive (r : Nat) {f tot : LambekSpec.WorldPerm}
    (h :
      LambekSpec.PCM.op
          (LambekSpec.WorldPerm.poolCapPerm r (LambekSpec.Perm.share LambekSpec.PosDyadic.one)) f =
        some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.poolCap r) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.poolCap_split_op (r : Nat) (d : LambekSpec.PosDyadic) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.poolCapPerm r (LambekSpec.Perm.share d.split.fst))
        (LambekSpec.WorldPerm.poolCapPerm r (LambekSpec.Perm.share d.split.snd)) =
      some (LambekSpec.WorldPerm.poolCapPerm r (LambekSpec.Perm.share d))
LambekSpec.WorldPerm.poolCap_imm_idem (r : Nat) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.poolCapPerm r LambekSpec.Perm.imm)
        (LambekSpec.WorldPerm.poolCapPerm r LambekSpec.Perm.imm) =
      some (LambekSpec.WorldPerm.poolCapPerm r LambekSpec.Perm.imm)
LambekSpec.WorldPerm.poolCap_one_fpu (r : Nat) (p : LambekSpec.Perm) :
    LambekSpec.PCM.FPU
      (LambekSpec.WorldPerm.poolCapPerm r (LambekSpec.Perm.share LambekSpec.PosDyadic.one))
      (LambekSpec.WorldPerm.poolCapPerm r p)
LambekSpec.WorldPerm.poolDead_uninit_to_imm (r : Nat) :
    LambekSpec.PCM.FPU (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.uninit)
      (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.imm)
LambekSpec.WorldPerm.poolDead_uninit_exclusive (r : Nat) {f tot : LambekSpec.WorldPerm}
    (h :
      LambekSpec.PCM.op (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.uninit) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.poolDead r) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.poolDead_imm_idem (r : Nat) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.imm)
        (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.imm) =
      some (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.imm)
LambekSpec.WorldPerm.poolDead_uninit_disj_imm (r : Nat) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.uninit)
        (LambekSpec.WorldPerm.poolDeadPerm r LambekSpec.Perm.imm) =
      none
LambekSpec.WorldPerm.slotPerm_uninit_to_share_one (ℓ off : Nat) :
    LambekSpec.PCM.FPU (LambekSpec.WorldPerm.slotPerm ℓ off LambekSpec.Perm.uninit)
      (LambekSpec.WorldPerm.slotPerm ℓ off (LambekSpec.Perm.share LambekSpec.PosDyadic.one))
LambekSpec.WorldPerm.slotPerm_share_one_to_uninit (ℓ off : Nat) :
    LambekSpec.PCM.FPU
      (LambekSpec.WorldPerm.slotPerm ℓ off (LambekSpec.Perm.share LambekSpec.PosDyadic.one))
      (LambekSpec.WorldPerm.slotPerm ℓ off LambekSpec.Perm.uninit)
LambekSpec.WorldPerm.slotPerm_share_one_exclusive (ℓ off : Nat) {f tot : LambekSpec.WorldPerm}
    (h :
      LambekSpec.PCM.op
          (LambekSpec.WorldPerm.slotPerm ℓ off (LambekSpec.Perm.share LambekSpec.PosDyadic.one)) f =
        some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.slot ℓ off) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.slotPerm_uninit_exclusive (ℓ off : Nat) {f tot : LambekSpec.WorldPerm}
    (h :
      LambekSpec.PCM.op (LambekSpec.WorldPerm.slotPerm ℓ off LambekSpec.Perm.uninit) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.slot ℓ off) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.basePerm_exclusive (ℓ : Nat) {f tot : LambekSpec.WorldPerm}
    (h : LambekSpec.PCM.op (LambekSpec.WorldPerm.basePerm ℓ) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.baseOwn ℓ) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.reclaimPerm_exclusive (r ℓ off : Nat) {f tot : LambekSpec.WorldPerm}
    (h : LambekSpec.PCM.op (LambekSpec.WorldPerm.reclaimPerm r ℓ off) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.reclaim r ℓ off) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.brandPerm_exclusive (r : Nat) {f tot : LambekSpec.WorldPerm}
    (h : LambekSpec.PCM.op (LambekSpec.WorldPerm.brandPerm r) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.brand r) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.effectPerm_exclusive {e : LambekSpec.EffectKind} {tid : Nat}
    {f tot : LambekSpec.WorldPerm}
    (h : LambekSpec.PCM.op (LambekSpec.WorldPerm.effectPerm e tid) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.effect e tid) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.stackTopPerm_exclusive {tid frameId : Nat} {f tot : LambekSpec.WorldPerm}
    (h : LambekSpec.PCM.op (LambekSpec.WorldPerm.stackTopPerm tid frameId) f = some tot) :
    LambekSpec.SortedFinMap.lookup f (LambekSpec.Key.stackTop tid frameId) = LambekSpec.Perm.empty
LambekSpec.WorldPerm.featPerm_idem (f : LambekSpec.IsaFeat) :
    LambekSpec.PCM.op (LambekSpec.WorldPerm.featPerm f) (LambekSpec.WorldPerm.featPerm f) =
      some (LambekSpec.WorldPerm.featPerm f)
LambekSpec.WorldPerm.singleton_disjoint {a b : LambekSpec.Key} (h : a ≠ b) (p q : LambekSpec.Perm) :
    LambekSpec.PCM.Compat (LambekSpec.SortedFinMap.singleton a p)
      (LambekSpec.SortedFinMap.singleton b q)
LambekSpec.WorldPerm.effectPerm_disjoint {e₁ e₂ : LambekSpec.EffectKind} {t₁ t₂ : Nat}
    (h : (e₁, t₁) ≠ (e₂, t₂)) :
    LambekSpec.PCM.Compat (LambekSpec.WorldPerm.effectPerm e₁ t₁)
      (LambekSpec.WorldPerm.effectPerm e₂ t₂)
LambekSpec.WorldPerm.stackTopPerm_disjoint {t₁ t₂ f₁ f₂ : Nat} (h : (t₁, f₁) ≠ (t₂, f₂)) :
    LambekSpec.PCM.Compat (LambekSpec.WorldPerm.stackTopPerm t₁ f₁)
      (LambekSpec.WorldPerm.stackTopPerm t₂ f₂)
LambekSpec.WorldPerm.featPerm_disjoint {a b : LambekSpec.IsaFeat} (h : a ≠ b) :
    LambekSpec.PCM.Compat (LambekSpec.WorldPerm.featPerm a) (LambekSpec.WorldPerm.featPerm b)
LambekSpec.WorldPerm.lookup_cancel_of_isCancel {a b c r : LambekSpec.WorldPerm} {k : LambekSpec.Key}
    (hc : (LambekSpec.SortedFinMap.lookup c k).IsCancel) (hac : LambekSpec.PCM.op a c = some r)
    (hbc : LambekSpec.PCM.op b c = some r) :
    LambekSpec.SortedFinMap.lookup a k = LambekSpec.SortedFinMap.lookup b k
```
<!-- LeanOverview END LambekSpec.PCM -->

Additional signatures outside the marker grammar

```text
LambekSpec.PCM.{u} (α : Type u) : Type u
  unit : α
  op : α → α → Option α
  op_comm : ∀ (a b : α), LambekSpec.PCM.op a b = LambekSpec.PCM.op b a
  op_assoc : ∀ (a b c : α),
      (do
          let ab ← LambekSpec.PCM.op a b
          LambekSpec.PCM.op ab c) =
        do
        let bc ← LambekSpec.PCM.op b c
        LambekSpec.PCM.op a bc
  op_unit_left : ∀ (a : α), LambekSpec.PCM.op LambekSpec.PCM.unit a = some a
LambekSpec.CancellativePCM.{u} (α : Type u) : Type u extends LambekSpec.PCM
  op_cancel : ∀ (a b c r : α), LambekSpec.PCM.op a c = some r → LambekSpec.PCM.op b c = some r → a = b
LambekSpec.LinOrd.{u} (α : Type u) : Type u
  lt : α → α → Prop
  decLt : DecidableRel LambekSpec.LinOrd.lt
  lt_irrefl : ∀ (a : α), ¬LambekSpec.LinOrd.lt a a
  lt_trans : ∀ {a b c : α}, LambekSpec.LinOrd.lt a b → LambekSpec.LinOrd.lt b c → LambekSpec.LinOrd.lt a c
  lt_trichotomy : ∀ (a b : α), LambekSpec.LinOrd.lt a b ∨ a = b ∨ LambekSpec.LinOrd.lt b a
LambekSpec.PCM.Compat.{u} {α : Type u} [LambekSpec.PCM α] (a b : α) : Prop
LambekSpec.PCM.Exclusive.{u} {α : Type u} [LambekSpec.PCM α] (a : α) : Prop
LambekSpec.PCM.FPU.{u} {α : Type u} [LambekSpec.PCM α] (a b : α) : Prop
LambekSpec.PosDyadic.ofCoeff? (c : LambekSpec.PosDyadicCoeff) : Option LambekSpec.PosDyadic
LambekSpec.PosDyadic.add? (a b : LambekSpec.PosDyadic) : Option LambekSpec.PosDyadic
LambekSpec.PosDyadic.coeffSub? (a b : LambekSpec.PosDyadicCoeff) : Option LambekSpec.PosDyadicCoeff
LambekSpec.PosDyadic.sub? (a b : LambekSpec.PosDyadic) : Option LambekSpec.PosDyadic
LambekSpec.ShareExpr.addConst? :
    Option LambekSpec.PosDyadic → Option LambekSpec.PosDyadic → Option (Option LambekSpec.PosDyadic)
LambekSpec.ShareExpr.add? (a b : LambekSpec.ShareExpr) : Option LambekSpec.ShareExpr
LambekSpec.ShareExpr.scaleConst? (c : LambekSpec.PosDyadicCoeff) :
    Option LambekSpec.PosDyadic → Option (Option LambekSpec.PosDyadic)
LambekSpec.ShareExpr.scaleCoeff? (c : LambekSpec.PosDyadicCoeff) (e : LambekSpec.ShareExpr) :
    Option LambekSpec.ShareExpr
LambekSpec.LinOrd.cmp.{u} {α : Type u} [LambekSpec.LinOrd α] (a b : α) : Ordering
LambekSpec.LinOrd.ofInjective.{u} {α β : Type u} [LambekSpec.LinOrd β] (f : α → β)
    (hinj : ∀ (a b : α), f a = f b → a = b) : LambekSpec.LinOrd α
LambekSpec.Key.ofTuple? : Nat × Nat × Nat × Nat → Option LambekSpec.Key
LambekSpec.SortedFinMap.mergeList? {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] : List (K × V) → List (K × V) → Option (List (K × V))
LambekSpec.SortedFinMap.merge? {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V] [DecidableEq V]
    (a b : LambekSpec.SortedFinMap K V) : Option (LambekSpec.SortedFinMap K V)
LambekSpec.SortedMap.findList? {K V : Type} [LambekSpec.LinOrd K] : List (K × V) → K → Option V
LambekSpec.SortedMap.find? {K V : Type} [LambekSpec.LinOrd K] (m : LambekSpec.SortedMap K V)
    (k : K) : Option V
LambekSpec.PCM.op_unit_right.{u} {α : Type u} [LambekSpec.PCM α] (a : α) :
    LambekSpec.PCM.op a LambekSpec.PCM.unit = some a
LambekSpec.PCM.fpu_of_exclusive.{u} {α : Type u} [LambekSpec.PCM α] {a b : α}
    (ha : LambekSpec.PCM.Exclusive a) : LambekSpec.PCM.FPU a b
LambekSpec.PCM.fpu_refl.{u} {α : Type u} [LambekSpec.PCM α] (a : α) : LambekSpec.PCM.FPU a a
LambekSpec.PCM.fpu_trans.{u} {α : Type u} [LambekSpec.PCM α] {a b c : α}
    (hab : LambekSpec.PCM.FPU a b) (hbc : LambekSpec.PCM.FPU b c) : LambekSpec.PCM.FPU a c
LambekSpec.PCM.compat_comm.{u} {α : Type u} [LambekSpec.PCM α] {a b : α} :
    LambekSpec.PCM.Compat a b ↔ LambekSpec.PCM.Compat b a
LambekSpec.PCM.compat_unit_left.{u} {α : Type u} [LambekSpec.PCM α] (a : α) :
    LambekSpec.PCM.Compat LambekSpec.PCM.unit a
LambekSpec.PCM.compat_unit_right.{u} {α : Type u} [LambekSpec.PCM α] (a : α) :
    LambekSpec.PCM.Compat a LambekSpec.PCM.unit
LambekSpec.PCM.op_assoc_right.{u} {α : Type u} [LambekSpec.PCM α] {a b c ab total : α}
    (h1 : LambekSpec.PCM.op a b = some ab) (h2 : LambekSpec.PCM.op ab c = some total) :
    ∃ bc, LambekSpec.PCM.op b c = some bc ∧ LambekSpec.PCM.op a bc = some total
LambekSpec.PCM.op_assoc_left.{u} {α : Type u} [LambekSpec.PCM α] {a b c bc total : α}
    (h1 : LambekSpec.PCM.op b c = some bc) (h2 : LambekSpec.PCM.op a bc = some total) :
    ∃ ab, LambekSpec.PCM.op a b = some ab ∧ LambekSpec.PCM.op ab c = some total
LambekSpec.PCM.fpu_frame.{u} {α : Type u} [LambekSpec.PCM α] {a b c ac : α}
    (hab : LambekSpec.PCM.FPU a b) (hac : LambekSpec.PCM.op a c = some ac) :
    ∃ bc, LambekSpec.PCM.op b c = some bc ∧ LambekSpec.PCM.FPU ac bc
LambekSpec.PosDyadic.ofCoeff?_eq_some_iff {c : LambekSpec.PosDyadicCoeff}
    {d : LambekSpec.PosDyadic} : LambekSpec.PosDyadic.ofCoeff? c = some d ↔ c = d.toCoeff
LambekSpec.PosDyadic.ofCoeff?_toCoeff (d : LambekSpec.PosDyadic) :
    LambekSpec.PosDyadic.ofCoeff? d.toCoeff = some d
LambekSpec.PosDyadic.ofCoeff?_eq_none_iff {c : LambekSpec.PosDyadicCoeff} :
    LambekSpec.PosDyadic.ofCoeff? c = none ↔ ¬c.le LambekSpec.PosDyadicCoeff.one
LambekSpec.PosDyadic.add?_eq_some_iff {a b c : LambekSpec.PosDyadic} :
    a.add? b = some c ↔ a.toCoeff.add b.toCoeff = c.toCoeff
LambekSpec.PosDyadic.add?_eq_none_iff {a b : LambekSpec.PosDyadic} :
    a.add? b = none ↔ ¬(a.toCoeff.add b.toCoeff).le LambekSpec.PosDyadicCoeff.one
LambekSpec.PosDyadic.add?_comm (a b : LambekSpec.PosDyadic) : a.add? b = b.add? a
LambekSpec.PosDyadic.add?_assoc (a b c : LambekSpec.PosDyadic) :
    (do
        let ab ← a.add? b
        ab.add? c) =
      do
      let bc ← b.add? c
      a.add? bc
LambekSpec.PosDyadic.add?_cancel {a b c r : LambekSpec.PosDyadic} (hac : a.add? c = some r)
    (hbc : b.add? c = some r) : a = b
LambekSpec.PosDyadic.add?_ne_right (a b : LambekSpec.PosDyadic) : a.add? b ≠ some b
LambekSpec.PosDyadic.add?_ne_left (a b : LambekSpec.PosDyadic) : a.add? b ≠ some a
LambekSpec.PosDyadic.split_add? (d : LambekSpec.PosDyadic) : d.split.fst.add? d.split.snd = some d
LambekSpec.PosDyadic.mul_add? (a : LambekSpec.PosDyadic) {b c bc : LambekSpec.PosDyadic}
    (h : b.add? c = some bc) : (a.mul b).add? (a.mul c) = some (a.mul bc)
LambekSpec.PosDyadic.coeffSub?_some_iff {a b c : LambekSpec.PosDyadicCoeff} :
    LambekSpec.PosDyadic.coeffSub? a b = some c ↔ b.add c = a
LambekSpec.PosDyadic.sub?_some_iff {a b c : LambekSpec.PosDyadic} :
    a.sub? b = some c ↔ b.add? c = some a
LambekSpec.PosDyadic.sub?_none_of_eq (a : LambekSpec.PosDyadic) : a.sub? a = none
LambekSpec.PosDyadic.sub?_one_add? {d c : LambekSpec.PosDyadic}
    (h : LambekSpec.PosDyadic.one.sub? d = some c) : d.add? c = some LambekSpec.PosDyadic.one
LambekSpec.ShareExpr.add?_comm (a b : LambekSpec.ShareExpr) : a.add? b = b.add? a
LambekSpec.ShareExpr.evalOptCoeff_add? {a b ab : LambekSpec.ShareExpr} (h : a.add? b = some ab)
    (env : Nat → LambekSpec.PosDyadic) :
    ab.evalOptCoeff env = LambekSpec.ShareExpr.addOptCoeff (a.evalOptCoeff env) (b.evalOptCoeff env)
LambekSpec.ShareExpr.eval_add? {a b ab : LambekSpec.ShareExpr} (h : a.add? b = some ab)
    (env : Nat → LambekSpec.PosDyadic) :
    ab.eval env = do
      let da ← a.eval env
      let db ← b.eval env
      da.add? db
LambekSpec.ShareExpr.eval_add?_bind (a b : LambekSpec.ShareExpr)
    (env : Nat → LambekSpec.PosDyadic) :
    (do
        let ab ← a.add? b
        ab.eval env) =
      do
      let da ← a.eval env
      let db ← b.eval env
      da.add? db
LambekSpec.ShareExpr.evalOptCoeff_scaleCoeff? {c : LambekSpec.PosDyadicCoeff}
    {e e' : LambekSpec.ShareExpr} (h : LambekSpec.ShareExpr.scaleCoeff? c e = some e')
    (env : Nat → LambekSpec.PosDyadic) : e'.evalOptCoeff env = Option.map c.mul (e.evalOptCoeff env)
LambekSpec.LinOrd.lt_asymm.{u} {α : Type u} [LambekSpec.LinOrd α] {a b : α}
    (h : LambekSpec.LinOrd.lt a b) : ¬LambekSpec.LinOrd.lt b a
LambekSpec.LinOrd.ne_of_lt.{u} {α : Type u} [LambekSpec.LinOrd α] {a b : α}
    (h : LambekSpec.LinOrd.lt a b) : a ≠ b
LambekSpec.LinOrd.eq_of_not_lt_of_not_lt.{u} {α : Type u} [LambekSpec.LinOrd α] {a b : α}
    (h1 : ¬LambekSpec.LinOrd.lt a b) (h2 : ¬LambekSpec.LinOrd.lt b a) : a = b
LambekSpec.Key.ofTuple?_toTuple (k : LambekSpec.Key) : LambekSpec.Key.ofTuple? k.toTuple = some k
LambekSpec.SortedFinMap.lookup_merge? {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b c : LambekSpec.SortedFinMap K V} (h : a.merge? b = some c) (k : K) :
    LambekSpec.PCM.op (a.lookup k) (b.lookup k) = some (c.lookup k)
LambekSpec.SortedFinMap.merge?_eq_none_elim {K V : Type} [LambekSpec.LinOrd K] [LambekSpec.PCM V]
    [DecidableEq V] {a b : LambekSpec.SortedFinMap K V} (h : a.merge? b = none) :
    ∃ k, LambekSpec.PCM.op (a.lookup k) (b.lookup k) = none
LambekSpec.SortedMap.find?_empty {K V : Type} [LambekSpec.LinOrd K] (k : K) :
    LambekSpec.SortedMap.empty.find? k = none
LambekSpec.SortedMap.find?_insert_same {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) (k : K) (v : V) : (m.insert k v).find? k = some v
LambekSpec.SortedMap.find?_insert_ne {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) {k k0 : K} (v : V) (hne : k0 ≠ k) :
    (m.insert k v).find? k0 = m.find? k0
LambekSpec.SortedMap.find?_erase_same {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) (k : K) : (m.erase k).find? k = none
LambekSpec.SortedMap.find?_erase_ne {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) {k k0 : K} (hne : k0 ≠ k) : (m.erase k).find? k0 = m.find? k0
LambekSpec.SortedMap.find?_mapWithKey {K V W : Type} [LambekSpec.LinOrd K] (f : K → V → W)
    (m : LambekSpec.SortedMap K V) (k : K) :
    (LambekSpec.SortedMap.mapWithKey f m).find? k = Option.map (f k) (m.find? k)
LambekSpec.SortedMap.find?_mapVals {K V W : Type} [LambekSpec.LinOrd K] (f : V → W)
    (m : LambekSpec.SortedMap K V) (k : K) :
    (LambekSpec.SortedMap.mapVals f m).find? k = Option.map f (m.find? k)
LambekSpec.SortedMap.find?_eq_some_iff_mem {K V : Type} [LambekSpec.LinOrd K]
    (m : LambekSpec.SortedMap K V) (k : K) (v : V) : m.find? k = some v ↔ (k, v) ∈ m.entries
```

</details>

<details>
<summary><code>LambekSpec.Index</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Index -->
```text
LambekSpec.NomSort : Type
  | cell : LambekSpec.NomSort
  | pool : LambekSpec.NomSort
  | brand : LambekSpec.NomSort
  | pack : LambekSpec.NomSort
  | handle : LambekSpec.NomSort
  | stack : LambekSpec.NomSort
LambekSpec.NomMap (α : Type) : Type
  cell : α
  pool : α
  brand : α
  pack : α
  handle : α
  stack : α
LambekSpec.DeclPool : Type
  | static : LambekSpec.DeclPool
  | param (idx : Nat) : LambekSpec.DeclPool
LambekSpec.PackPool : Type
  | static : LambekSpec.PackPool
  | param (idx : Nat) : LambekSpec.PackPool
  | local (r : LambekSpec.PoolVar) : LambekSpec.PackPool
LambekSpec.PoolRef : Type
  | static : LambekSpec.PoolRef
  | var (r : LambekSpec.PoolVar) : LambekSpec.PoolRef
LambekSpec.PosExpr : Type
  | var (p : LambekSpec.PosVar) : LambekSpec.PosExpr
  | offset (p : LambekSpec.PosVar) (k : Nat) : LambekSpec.PosExpr
LambekSpec.ReadPerm : Type
  | share (s : LambekSpec.ShareExpr) : LambekSpec.ReadPerm
  | imm : LambekSpec.ReadPerm
LambekSpec.MemPerm : Type
  | uninit : LambekSpec.MemPerm
  | read (p : LambekSpec.ReadPerm) : LambekSpec.MemPerm
LambekSpec.PoolMode : Type
  | rw : LambekSpec.PoolMode
  | ro (sync : Bool := true) : LambekSpec.PoolMode
LambekSpec.PackOwner (P : Type) : Type
  | own : LambekSpec.PackOwner P
  | ro (r : P) : LambekSpec.PackOwner P
LambekSpec.NomQuant : Type
  cells : List LambekSpec.CellVar := []
  pools : List LambekSpec.PoolVar := []
  packs : List LambekSpec.PackVar := []
  handles : List LambekSpec.HandleVar := []
  pos : List LambekSpec.PosVar := []
LambekSpec.ExistsWits : Type
  cells : List (LambekSpec.CellVar × LambekSpec.CellVar) := []
  pools : List (LambekSpec.PoolVar × LambekSpec.PoolRef) := []
  packs : List (LambekSpec.PackVar × LambekSpec.PackVar) := []
  handles : List (LambekSpec.HandleVar × LambekSpec.HandleVar) := []
  pos : List (LambekSpec.PosVar × LambekSpec.PosExpr) := []
LambekSpec.FuncQuant : Type
  forallNoms : LambekSpec.NomMap (List Nat)
  forallPos : List LambekSpec.PosVar := []
  forallShares : List LambekSpec.ShareVar := []
  existsQuant : LambekSpec.NomQuant := { }
LambekSpec.CallSubst : Type
  cells : List (LambekSpec.CellVar × LambekSpec.CellVar) := []
  pools : List (LambekSpec.PoolVar × LambekSpec.PoolRef) := []
  brands : List (LambekSpec.BrandVar × LambekSpec.BrandVar) := []
  packs : List (LambekSpec.PackVar × LambekSpec.PackVar) := []
  handles : List (LambekSpec.HandleVar × LambekSpec.HandleVar) := []
  pos : List (LambekSpec.PosVar × LambekSpec.PosExpr) := []
  shares : List (LambekSpec.ShareVar × LambekSpec.ShareExpr) := []
LambekSpec.NomScope : Type
  noms : LambekSpec.NomMap (List Nat)
  pos : List LambekSpec.PosVar := []
  shares : List LambekSpec.ShareVar := []
  stackCells : List LambekSpec.CellVar := []
LambekSpec.Inst : Type
  noms : LambekSpec.NomMap (LambekSpec.SortedMap Nat Nat)
  pos : LambekSpec.SortedMap LambekSpec.PosVar Nat := LambekSpec.SortedMap.empty
  shares : LambekSpec.SortedMap LambekSpec.ShareVar LambekSpec.PosDyadic := LambekSpec.SortedMap.empty
LambekSpec.InstStable (Γ : LambekSpec.NomScope) (i j : LambekSpec.Inst) : Prop
  noms : ∀ (s : LambekSpec.NomSort) (n : Nat), Γ.memNom s n = true → i.evalNom s n = j.evalNom s n
  pos : ∀ (p : LambekSpec.PosVar), Γ.pos.contains p = true → i.pos.find? p = j.pos.find? p
  shares : ∀ (v : LambekSpec.ShareVar), v ∈ Γ.shares → i.shares.find? v = j.shares.find? v
LambekSpec.NomSort.all : List LambekSpec.NomSort
LambekSpec.NomMap.get {α : Type} (m : LambekSpec.NomMap α) : LambekSpec.NomSort → α
LambekSpec.NomMap.set {α : Type} (m : LambekSpec.NomMap α) (s : LambekSpec.NomSort) (v : α) :
    LambekSpec.NomMap α
LambekSpec.NomMap.modify {α : Type} (m : LambekSpec.NomMap α) (s : LambekSpec.NomSort) (f : α → α) :
    LambekSpec.NomMap α
LambekSpec.NomMap.map {α β : Type} (f : α → β) (m : LambekSpec.NomMap α) : LambekSpec.NomMap β
LambekSpec.NomMap.zipWith {α β γ : Type} (f : α → β → γ) (m : LambekSpec.NomMap α)
    (n : LambekSpec.NomMap β) : LambekSpec.NomMap γ
LambekSpec.NomMap.all {α : Type} (m : LambekSpec.NomMap α) (p : α → Bool) : Bool
LambekSpec.NomMap.any {α : Type} (m : LambekSpec.NomMap α) (p : α → Bool) : Bool
LambekSpec.DeclPool.toPackPool : LambekSpec.DeclPool → LambekSpec.PackPool
LambekSpec.DeclPool.inst {P : Type} (staticP : P) (args : List P) : LambekSpec.DeclPool → Option P
LambekSpec.PackPool.inst (args : List LambekSpec.PoolRef)
    (locals : List (LambekSpec.PoolVar × LambekSpec.PoolRef)) :
    LambekSpec.PackPool → Option LambekSpec.PoolRef
LambekSpec.PoolRef.subst (σ : List (LambekSpec.PoolVar × LambekSpec.PoolRef)) :
    LambekSpec.PoolRef → LambekSpec.PoolRef
LambekSpec.PosExpr.baseVar : LambekSpec.PosExpr → LambekSpec.PosVar
LambekSpec.PosExpr.delta : LambekSpec.PosExpr → Nat
LambekSpec.PosExpr.shift (k : Nat) (e : LambekSpec.PosExpr) : LambekSpec.PosExpr
LambekSpec.PosExpr.substPos (σ : List (LambekSpec.PosVar × LambekSpec.PosExpr))
    (e : LambekSpec.PosExpr) : LambekSpec.PosExpr
LambekSpec.PackOwner.mapPool {P Q : Type} (f : P → Q) :
    LambekSpec.PackOwner P → LambekSpec.PackOwner Q
LambekSpec.substShare (σ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (e : LambekSpec.ShareExpr) : Option LambekSpec.ShareExpr
LambekSpec.ReadPerm.mapShare (f : LambekSpec.ShareExpr → Option LambekSpec.ShareExpr) :
    LambekSpec.ReadPerm → Option LambekSpec.ReadPerm
LambekSpec.ReadPerm.subst (σ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (p : LambekSpec.ReadPerm) : Option LambekSpec.ReadPerm
LambekSpec.MemPerm.isReadable : LambekSpec.MemPerm → Bool
LambekSpec.MemPerm.mapShare (f : LambekSpec.ShareExpr → Option LambekSpec.ShareExpr) :
    LambekSpec.MemPerm → Option LambekSpec.MemPerm
LambekSpec.MemPerm.subst (σ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (p : LambekSpec.MemPerm) : Option LambekSpec.MemPerm
LambekSpec.NomQuant.isEmpty (q : LambekSpec.NomQuant) : Bool
LambekSpec.NomQuant.append (q r : LambekSpec.NomQuant) : LambekSpec.NomQuant
LambekSpec.NomQuant.toNomSet (q : LambekSpec.NomQuant) : LambekSpec.NomMap (List Nat)
LambekSpec.ExistsWits.toCallSubst (w : LambekSpec.ExistsWits) : LambekSpec.CallSubst
LambekSpec.ExistsWits.domain (w : LambekSpec.ExistsWits) : LambekSpec.NomQuant
LambekSpec.NomSort.Atom : LambekSpec.NomSort → Type
LambekSpec.NomSort.var (s : LambekSpec.NomSort) : Nat → s.Atom
LambekSpec.CallSubst.bindings (σ : LambekSpec.CallSubst) (s : LambekSpec.NomSort) :
    List (Nat × s.Atom)
LambekSpec.CallSubst.substCell (σ : LambekSpec.CallSubst) (c : LambekSpec.CellVar) :
    LambekSpec.CellVar
LambekSpec.CallSubst.substBrand (σ : LambekSpec.CallSubst) (b : LambekSpec.BrandVar) :
    LambekSpec.BrandVar
LambekSpec.CallSubst.substPack (σ : LambekSpec.CallSubst) (p : LambekSpec.PackVar) :
    LambekSpec.PackVar
LambekSpec.CallSubst.substHandle (σ : LambekSpec.CallSubst) (h : LambekSpec.HandleVar) :
    LambekSpec.HandleVar
LambekSpec.CallSubst.substNom (σ : LambekSpec.CallSubst) (s : LambekSpec.NomSort) (n : Nat) : s.Atom
LambekSpec.NomScope.memNom (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) : Bool
LambekSpec.NomScope.addNom (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) :
    LambekSpec.NomScope
LambekSpec.NomScope.freshNom (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) : Bool
LambekSpec.NomScope.closedPoolRef (Γ : LambekSpec.NomScope) : LambekSpec.PoolRef → Bool
LambekSpec.NomScope.closedPosExpr (Γ : LambekSpec.NomScope) (e : LambekSpec.PosExpr) : Bool
LambekSpec.NomScope.closedAtom (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) : s.Atom → Bool
LambekSpec.NomScope.closedCallSubst (Γ : LambekSpec.NomScope) (σ : LambekSpec.CallSubst) : Bool
LambekSpec.NomScope.closedExistsWits (Γ : LambekSpec.NomScope) (w : LambekSpec.ExistsWits) : Bool
LambekSpec.Inst.evalNom (i : LambekSpec.Inst) (s : LambekSpec.NomSort) (n : Nat) : Option Nat
LambekSpec.Inst.setNom (i : LambekSpec.Inst) (s : LambekSpec.NomSort) (n v : Nat) : LambekSpec.Inst
LambekSpec.Inst.evalPoolRef (i : LambekSpec.Inst) : LambekSpec.PoolRef → Option LambekSpec.PoolRef
LambekSpec.Inst.evalAtom (i : LambekSpec.Inst) (s : LambekSpec.NomSort) : s.Atom → Option s.Atom
LambekSpec.Inst.evalPos (i : LambekSpec.Inst) (e : LambekSpec.PosExpr) : Option Nat
LambekSpec.Inst.evalShare (i : LambekSpec.Inst) (e : LambekSpec.ShareExpr) :
    Option LambekSpec.PosDyadic
LambekSpec.NomSort.mem_all (s : LambekSpec.NomSort) : s ∈ LambekSpec.NomSort.all
LambekSpec.NomMap.get_set_same {α : Type} (m : LambekSpec.NomMap α) (s : LambekSpec.NomSort)
    (v : α) : (m.set s v).get s = v
LambekSpec.NomMap.get_set_other {α : Type} (m : LambekSpec.NomMap α) {s t : LambekSpec.NomSort}
    (v : α) (h : t ≠ s) : (m.set s v).get t = m.get t
LambekSpec.NomMap.ext {α : Type} {m n : LambekSpec.NomMap α}
    (h : ∀ (s : LambekSpec.NomSort), m.get s = n.get s) : m = n
LambekSpec.NomMap.map_get {α β : Type} (f : α → β) (m : LambekSpec.NomMap α)
    (s : LambekSpec.NomSort) : (LambekSpec.NomMap.map f m).get s = f (m.get s)
LambekSpec.NomMap.map_id {α : Type} (m : LambekSpec.NomMap α) : LambekSpec.NomMap.map id m = m
LambekSpec.NomMap.map_comp {α β γ : Type} (f : α → β) (g : β → γ) (m : LambekSpec.NomMap α) :
    LambekSpec.NomMap.map g (LambekSpec.NomMap.map f m) = LambekSpec.NomMap.map (g ∘ f) m
LambekSpec.NomMap.zipWith_get {α β γ : Type} (f : α → β → γ) (m : LambekSpec.NomMap α)
    (n : LambekSpec.NomMap β) (s : LambekSpec.NomSort) :
    (LambekSpec.NomMap.zipWith f m n).get s = f (m.get s) (n.get s)
LambekSpec.DeclPool.inst_toPackPool (p : LambekSpec.DeclPool) (args : List LambekSpec.PoolRef)
    (locals : List (LambekSpec.PoolVar × LambekSpec.PoolRef)) :
    LambekSpec.PackPool.inst args locals p.toPackPool =
      LambekSpec.DeclPool.inst LambekSpec.PoolRef.static args p
LambekSpec.PoolRef.subst_nil (p : LambekSpec.PoolRef) : LambekSpec.PoolRef.subst [] p = p
LambekSpec.PosExpr.shift_zero (e : LambekSpec.PosExpr) : LambekSpec.PosExpr.shift 0 e = e
LambekSpec.PosExpr.baseVar_shift (k : Nat) (e : LambekSpec.PosExpr) :
    (LambekSpec.PosExpr.shift k e).baseVar = e.baseVar
LambekSpec.PosExpr.delta_shift (k : Nat) (e : LambekSpec.PosExpr) :
    (LambekSpec.PosExpr.shift k e).delta = e.delta + k
LambekSpec.PosExpr.shift_add (a b : Nat) (e : LambekSpec.PosExpr) :
    LambekSpec.PosExpr.shift b (LambekSpec.PosExpr.shift a e) = LambekSpec.PosExpr.shift (a + b) e
LambekSpec.PosExpr.substPos_nil (e : LambekSpec.PosExpr) : LambekSpec.PosExpr.substPos [] e = e
LambekSpec.PosExpr.substPos_shift (σ : List (LambekSpec.PosVar × LambekSpec.PosExpr)) (k : Nat)
    (e : LambekSpec.PosExpr) :
    LambekSpec.PosExpr.substPos σ (LambekSpec.PosExpr.shift k e) =
      LambekSpec.PosExpr.shift k (LambekSpec.PosExpr.substPos σ e)
LambekSpec.substShare_eq (σ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (e : LambekSpec.ShareExpr) :
    LambekSpec.substShare σ e =
      LambekSpec.ShareExpr.subst (fun v ↦ (List.lookup v σ).getD (LambekSpec.ShareExpr.varExpr v)) e
LambekSpec.substShare_nil (e : LambekSpec.ShareExpr) : LambekSpec.substShare [] e = some e
LambekSpec.ReadPerm.subst_nil (p : LambekSpec.ReadPerm) : LambekSpec.ReadPerm.subst [] p = some p
LambekSpec.ReadPerm.subst_comp (σ τ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (p : LambekSpec.ReadPerm) :
    LambekSpec.ReadPerm.subst σ p >>= LambekSpec.ReadPerm.subst τ =
      LambekSpec.ReadPerm.mapShare (fun e ↦ LambekSpec.substShare σ e >>= LambekSpec.substShare τ) p
LambekSpec.MemPerm.subst_nil (p : LambekSpec.MemPerm) : LambekSpec.MemPerm.subst [] p = some p
LambekSpec.MemPerm.subst_comp (σ τ : List (LambekSpec.ShareVar × LambekSpec.ShareExpr))
    (p : LambekSpec.MemPerm) :
    LambekSpec.MemPerm.subst σ p >>= LambekSpec.MemPerm.subst τ =
      LambekSpec.MemPerm.mapShare (fun e ↦ LambekSpec.substShare σ e >>= LambekSpec.substShare τ) p
LambekSpec.CallSubst.substNom_empty (s : LambekSpec.NomSort) (n : Nat) : { }.substNom s n = s.var n
LambekSpec.CallSubst.substNom_stack (σ : LambekSpec.CallSubst) (n : Nat) :
    σ.substNom LambekSpec.NomSort.stack n = n
LambekSpec.CallSubst.substNom_pool (σ : LambekSpec.CallSubst) (r : LambekSpec.PoolVar) :
    σ.substNom LambekSpec.NomSort.pool r = LambekSpec.PoolRef.subst σ.pools (LambekSpec.PoolRef.var r)
LambekSpec.NomScope.memNom_add_same (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) :
    (Γ.addNom s n).memNom s n = true
LambekSpec.NomScope.memNom_add_other (Γ : LambekSpec.NomScope) {s t : LambekSpec.NomSort}
    {n m : Nat} (h : t ≠ s ∨ m ≠ n) : (Γ.addNom s n).memNom t m = Γ.memNom t m
LambekSpec.NomScope.freshNom_add_same (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) :
    (Γ.addNom s n).freshNom s n = false
LambekSpec.NomScope.freshNom_add_other (Γ : LambekSpec.NomScope) {s t : LambekSpec.NomSort}
    {n m : Nat} (h : t ≠ s ∨ m ≠ n) : (Γ.addNom s n).freshNom t m = Γ.freshNom t m
LambekSpec.NomScope.closedAtom_var (Γ : LambekSpec.NomScope) (s : LambekSpec.NomSort) (n : Nat) :
    Γ.closedAtom s (s.var n) = Γ.memNom s n
LambekSpec.NomScope.closed_substNom {Γ : LambekSpec.NomScope} {σ : LambekSpec.CallSubst}
    (h : Γ.closedCallSubst σ = true) (s : LambekSpec.NomSort) (n : Nat)
    (hn : Γ.memNom s n = true ∨ (List.lookup n (σ.bindings s)).isSome = true) :
    Γ.closedAtom s (σ.substNom s n) = true
LambekSpec.NomScope.closed_substPos {Γ : LambekSpec.NomScope} {σ : LambekSpec.CallSubst}
    (h : Γ.closedCallSubst σ = true) {e : LambekSpec.PosExpr}
    (he : Γ.closedPosExpr e = true ∨ (List.lookup e.baseVar σ.pos).isSome = true) :
    Γ.closedPosExpr (LambekSpec.PosExpr.substPos σ.pos e) = true
LambekSpec.Inst.evalNom_set_same (i : LambekSpec.Inst) (s : LambekSpec.NomSort) (n v : Nat) :
    (i.setNom s n v).evalNom s n = some v
LambekSpec.Inst.evalNom_set_other (i : LambekSpec.Inst) {s t : LambekSpec.NomSort} {n m : Nat}
    (v : Nat) (h : t ≠ s ∨ m ≠ n) : (i.setNom s n v).evalNom t m = i.evalNom t m
LambekSpec.Inst.evalPos_shift (i : LambekSpec.Inst) (e : LambekSpec.PosExpr) (k : Nat) :
    i.evalPos (LambekSpec.PosExpr.shift k e) = Option.map (fun x ↦ x + k) (i.evalPos e)
LambekSpec.Inst.evalShare_eq (i : LambekSpec.Inst) (e : LambekSpec.ShareExpr)
    (env : LambekSpec.ShareVar → LambekSpec.PosDyadic)
    (h : ∀ (v : Nat), LambekSpec.ShareExpr.mentions v e = true → i.shares.find? v = some (env v)) :
    i.evalShare e = e.eval env
LambekSpec.InstStable.refl (Γ : LambekSpec.NomScope) (i : LambekSpec.Inst) :
    LambekSpec.InstStable Γ i i
LambekSpec.InstStable.symm {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) : LambekSpec.InstStable Γ j i
LambekSpec.InstStable.trans {Γ : LambekSpec.NomScope} {i j k : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) (h' : LambekSpec.InstStable Γ j k) : LambekSpec.InstStable Γ i k
LambekSpec.InstStable.set_fresh {Γ : LambekSpec.NomScope} (i : LambekSpec.Inst)
    {s : LambekSpec.NomSort} {n : Nat} (v : Nat) (hf : Γ.freshNom s n = true) :
    LambekSpec.InstStable Γ i (i.setNom s n v)
LambekSpec.InstStable.extend {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) (s : LambekSpec.NomSort) (n v : Nat) :
    LambekSpec.InstStable (Γ.addNom s n) (i.setNom s n v) (j.setNom s n v)
LambekSpec.InstStable.evalPoolRef {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) {p : LambekSpec.PoolRef} (hp : Γ.closedPoolRef p = true) :
    i.evalPoolRef p = j.evalPoolRef p
LambekSpec.InstStable.evalAtom {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) (s : LambekSpec.NomSort) (a : s.Atom)
    (ha : Γ.closedAtom s a = true) : i.evalAtom s a = j.evalAtom s a
LambekSpec.InstStable.substNom {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) {σ : LambekSpec.CallSubst} (hσ : Γ.closedCallSubst σ = true)
    (s : LambekSpec.NomSort) (n : Nat)
    (hn : Γ.memNom s n = true ∨ (List.lookup n (σ.bindings s)).isSome = true) :
    i.evalAtom s (σ.substNom s n) = j.evalAtom s (σ.substNom s n)
LambekSpec.InstStable.evalPos {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) {e : LambekSpec.PosExpr} (he : Γ.closedPosExpr e = true) :
    i.evalPos e = j.evalPos e
LambekSpec.InstStable.evalShare {Γ : LambekSpec.NomScope} {i j : LambekSpec.Inst}
    (h : LambekSpec.InstStable Γ i j) {e : LambekSpec.ShareExpr}
    (he : LambekSpec.ShareExpr.varsIn Γ.shares e = true) : i.evalShare e = j.evalShare e
```
<!-- LeanOverview END LambekSpec.Index -->

Additional signatures outside the marker grammar

```text
LambekSpec.FuncQuant.scope? (q : LambekSpec.FuncQuant) : Option LambekSpec.NomScope
```

</details>

<details>
<summary><code>LambekSpec.ConcView</code></summary>

<!-- LeanOverview BEGIN LambekSpec.ConcView -->
```text
LambekSpec.MaxNat : Type
  val : Nat
LambekSpec.View.le (a b : LambekSpec.View) : Prop
LambekSpec.View : Type := LambekSpec.SortedFinMap (LambekSpec.Loc × Nat) LambekSpec.MaxNat
LambekSpec.View.empty : LambekSpec.View
LambekSpec.View.get (v : LambekSpec.View) (k : LambekSpec.Loc × Nat) : Nat
LambekSpec.View.singleton (k : LambekSpec.Loc × Nat) (ts : Nat) : LambekSpec.View
LambekSpec.View.join (a b : LambekSpec.View) : LambekSpec.View
LambekSpec.View.range (l : LambekSpec.Loc) (off n ts : Nat) : LambekSpec.View
LambekSpec.View.joinRange (v : LambekSpec.View) (l : LambekSpec.Loc) (off n ts : Nat) :
    LambekSpec.View
LambekSpec.View.maxRange (v : LambekSpec.View) (l : LambekSpec.Loc) (off : Nat) : Nat → Nat
LambekSpec.View.ext {a b : LambekSpec.View} (eq : ∀ (k : LambekSpec.Loc × Nat), a.get k = b.get k) :
    a = b
LambekSpec.View.get_empty (k : LambekSpec.Loc × Nat) : LambekSpec.View.empty.get k = 0
LambekSpec.View.get_singleton (k : LambekSpec.Loc × Nat) (ts : Nat) :
    (LambekSpec.View.singleton k ts).get k = ts
LambekSpec.View.get_singleton_ne {k k' : LambekSpec.Loc × Nat} (ne : k' ≠ k) (ts : Nat) :
    (LambekSpec.View.singleton k ts).get k' = 0
LambekSpec.View.get_join (a b : LambekSpec.View) (k : LambekSpec.Loc × Nat) :
    (a.join b).get k = max (a.get k) (b.get k)
LambekSpec.View.get_range_in {l off n ts i : Nat} (lo : off ≤ i) (hi : i < off + n) :
    (LambekSpec.View.range l off n ts).get (l, i) = ts
LambekSpec.View.get_range_out {l off n ts : Nat} {k : LambekSpec.Loc × Nat}
    (out : ∀ (i : Nat), off ≤ i → i < off + n → k ≠ (l, i)) :
    (LambekSpec.View.range l off n ts).get k = 0
LambekSpec.View.singleton_le {k : LambekSpec.Loc × Nat} {ts : Nat} {a : LambekSpec.View} :
    (LambekSpec.View.singleton k ts).le a ↔ ts ≤ a.get k
LambekSpec.View.refl (a : LambekSpec.View) : a.le a
LambekSpec.View.trans {a b c : LambekSpec.View} (ab : a.le b) (bc : b.le c) : a.le c
LambekSpec.View.antisymm {a b : LambekSpec.View} (ab : a.le b) (ba : b.le a) : a = b
LambekSpec.View.bot (a : LambekSpec.View) : LambekSpec.View.empty.le a
LambekSpec.View.left (a b : LambekSpec.View) : a.le (a.join b)
LambekSpec.View.right (a b : LambekSpec.View) : b.le (a.join b)
LambekSpec.View.lub {a b c : LambekSpec.View} (x : a.le c) (y : b.le c) : (a.join b).le c
LambekSpec.View.join_comm (a b : LambekSpec.View) : a.join b = b.join a
LambekSpec.View.join_assoc (a b c : LambekSpec.View) : (a.join b).join c = a.join (b.join c)
LambekSpec.View.absorb {a b : LambekSpec.View} (h : b.le a) : a.join b = a
LambekSpec.View.join_self (a : LambekSpec.View) : a.join a = a
LambekSpec.View.join_empty (a : LambekSpec.View) : a.join LambekSpec.View.empty = a
LambekSpec.View.joinRange_le (a : LambekSpec.View) (l : LambekSpec.Loc) (off n ts : Nat) :
    a.le (a.joinRange l off n ts)
LambekSpec.View.join_mono {a b c d : LambekSpec.View} (ac : a.le c) (bd : b.le d) :
    (a.join b).le (c.join d)
LambekSpec.View.join_mono_left {a b : LambekSpec.View} (h : a.le b) (c : LambekSpec.View) :
    (a.join c).le (b.join c)
LambekSpec.View.join_mono_right (a : LambekSpec.View) {b c : LambekSpec.View} (h : b.le c) :
    (a.join b).le (a.join c)
LambekSpec.View.range_mono (l off n : Nat) {s t : Nat} (h : s ≤ t) :
    (LambekSpec.View.range l off n s).le (LambekSpec.View.range l off n t)
LambekSpec.View.joinRange_mono {a b : LambekSpec.View} (ab : a.le b) (l off n : Nat) {s t : Nat}
    (h : s ≤ t) : (a.joinRange l off n s).le (b.joinRange l off n t)
LambekSpec.View.empty_join (a : LambekSpec.View) : LambekSpec.View.empty.join a = a
LambekSpec.View.le_iff_join_eq {a b : LambekSpec.View} : a.le b ↔ a.join b = b
LambekSpec.View.maxRange_mono {a b : LambekSpec.View} (h : a.le b) (l off n : Nat) :
    a.maxRange l off n ≤ b.maxRange l off n
LambekSpec.View.le_refl (a : LambekSpec.View) : a.le a
LambekSpec.View.le_trans {a b c : LambekSpec.View} (ab : a.le b) (bc : b.le c) : a.le c
LambekSpec.View.le_antisymm {a b : LambekSpec.View} (ab : a.le b) (ba : b.le a) : a = b
LambekSpec.View.le_join_left (a b : LambekSpec.View) : a.le (a.join b)
LambekSpec.View.le_join_right (a b : LambekSpec.View) : b.le (a.join b)
LambekSpec.View.join_le {a b c : LambekSpec.View} (ac : a.le c) (bc : b.le c) : (a.join b).le c
LambekSpec.View.join_idem (a : LambekSpec.View) : a.join a = a
```
<!-- LeanOverview END LambekSpec.ConcView -->

Additional signatures outside the marker grammar

```text
LambekSpec.View.merge?_join (a b : LambekSpec.View) :
    LambekSpec.SortedFinMap.merge? a b = some (a.join b)
```

</details>

<details>
<summary><code>LambekSpec.RegDep</code></summary>

<!-- LeanOverview BEGIN LambekSpec.RegDep -->
```text
LambekSpec.RegDep (acq : LambekSpec.View) : Type
  regs : LambekSpec.SortedMap LambekSpec.VReg LambekSpec.View
  stack : List (List LambekSpec.View)
  bound : ∀ (r : LambekSpec.VReg), ((self.regs.find? r).getD LambekSpec.View.empty).le acq
  saved : ∀ (xs : List LambekSpec.View), xs ∈ self.stack → ∀ (v : LambekSpec.View), v ∈ xs → v.le acq
LambekSpec.RegDep.empty {a : LambekSpec.View} : LambekSpec.RegDep a
LambekSpec.RegDep.get {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg) :
    LambekSpec.View
LambekSpec.RegDep.grow {a b : LambekSpec.View} (d : LambekSpec.RegDep a) (h : a.le b) :
    LambekSpec.RegDep b
LambekSpec.RegDep.erase {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg) :
    LambekSpec.RegDep a
LambekSpec.RegDep.set {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg)
    (v : LambekSpec.View) (h : v.le a) : LambekSpec.RegDep a
LambekSpec.RegDep.copy {a : LambekSpec.View} (d : LambekSpec.RegDep a) (dst src : LambekSpec.VReg) :
    LambekSpec.RegDep a
LambekSpec.RegDep.clear {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) : LambekSpec.RegDep a
LambekSpec.RegDep.joinDeps {a : LambekSpec.View} (d : LambekSpec.RegDep a) :
    List LambekSpec.VReg → LambekSpec.View
LambekSpec.RegDep.snapshot {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) : List LambekSpec.View
LambekSpec.RegDep.pushFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (live : List LambekSpec.VReg) : LambekSpec.RegDep a
LambekSpec.RegDep.popFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a) : LambekSpec.RegDep a
LambekSpec.RegDep.jump {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps args : List LambekSpec.VReg) : LambekSpec.RegDep a
LambekSpec.RegDep.call {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps args live : List LambekSpec.VReg) : LambekSpec.RegDep a
LambekSpec.RegDep.ret {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps vals : List LambekSpec.VReg) : LambekSpec.RegDep a
LambekSpec.RegDep.get_empty {a : LambekSpec.View} (r : LambekSpec.VReg) :
    LambekSpec.RegDep.empty.get r = LambekSpec.View.empty
LambekSpec.RegDep.get_le {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg) :
    (d.get r).le a
LambekSpec.RegDep.get_grow {a b : LambekSpec.View} (d : LambekSpec.RegDep a) (h : a.le b)
    (r : LambekSpec.VReg) : (d.grow h).get r = d.get r
LambekSpec.RegDep.stack_grow {a b : LambekSpec.View} (d : LambekSpec.RegDep a) (h : a.le b) :
    (d.grow h).stack = d.stack
LambekSpec.RegDep.get_set {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg)
    (v : LambekSpec.View) (h : v.le a) : (d.set r v h).get r = v
LambekSpec.RegDep.get_other {a : LambekSpec.View} (d : LambekSpec.RegDep a) {k r : LambekSpec.VReg}
    (ne : k ≠ r) (v : LambekSpec.View) (h : v.le a) : (d.set r v h).get k = d.get k
LambekSpec.RegDep.set_mono {a b : LambekSpec.View} {d : LambekSpec.RegDep a}
    {e : LambekSpec.RegDep b} (de : ∀ (k : LambekSpec.VReg), (d.get k).le (e.get k))
    (r : LambekSpec.VReg) {v w : LambekSpec.View} (vw : v.le w) (hv : v.le a) (hw : w.le b)
    (k : LambekSpec.VReg) : ((d.set r v hv).get k).le ((e.set r w hw).get k)
LambekSpec.RegDep.get_erase {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg) :
    (d.erase r).get r = LambekSpec.View.empty
LambekSpec.RegDep.stack_set {a : LambekSpec.View} (d : LambekSpec.RegDep a) (r : LambekSpec.VReg)
    (v : LambekSpec.View) (h : v.le a) : (d.set r v h).stack = d.stack
LambekSpec.RegDep.listed {k : LambekSpec.VReg} {rs : List LambekSpec.VReg} (m : k ∈ rs) :
    (rs.any fun r ↦ decide (k = r)) = true
LambekSpec.RegDep.get_clear {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) (k : LambekSpec.VReg) :
    (d.clear rs).get k =
      if (rs.any fun r ↦ decide (k = r)) = true then LambekSpec.View.empty else d.get k
LambekSpec.RegDep.get_clear_of_mem {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    {rs : List LambekSpec.VReg} {k : LambekSpec.VReg} (m : k ∈ rs) :
    (d.clear rs).get k = LambekSpec.View.empty
LambekSpec.RegDep.stack_clear {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) : (d.clear rs).stack = d.stack
LambekSpec.RegDep.clear_le {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) (k : LambekSpec.VReg) : ((d.clear rs).get k).le (d.get k)
LambekSpec.RegDep.clear_mono {a b : LambekSpec.View} {d : LambekSpec.RegDep a}
    {e : LambekSpec.RegDep b} (de : ∀ (k : LambekSpec.VReg), (d.get k).le (e.get k))
    (rs : List LambekSpec.VReg) (k : LambekSpec.VReg) : ((d.clear rs).get k).le ((e.clear rs).get k)
LambekSpec.RegDep.get_le_joinDeps {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    {r : LambekSpec.VReg} {rs : List LambekSpec.VReg} (m : r ∈ rs) : (d.get r).le (d.joinDeps rs)
LambekSpec.RegDep.joinDeps_le {a b : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) (h : ∀ (r : LambekSpec.VReg), r ∈ rs → (d.get r).le b) :
    (d.joinDeps rs).le b
LambekSpec.RegDep.joinDeps_bound {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) : (d.joinDeps rs).le a
LambekSpec.RegDep.joinDeps_mono {a b : LambekSpec.View} {d : LambekSpec.RegDep a}
    {e : LambekSpec.RegDep b} (h : ∀ (r : LambekSpec.VReg), (d.get r).le (e.get r))
    (rs : List LambekSpec.VReg) : (d.joinDeps rs).le (e.joinDeps rs)
LambekSpec.RegDep.joinDeps_mono_regs {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    {rs ss : List LambekSpec.VReg} (h : ∀ (r : LambekSpec.VReg), r ∈ rs → r ∈ ss) :
    (d.joinDeps rs).le (d.joinDeps ss)
LambekSpec.RegDep.joinDeps_grow {a b : LambekSpec.View} (d : LambekSpec.RegDep a) (h : a.le b)
    (rs : List LambekSpec.VReg) : (d.grow h).joinDeps rs = d.joinDeps rs
LambekSpec.RegDep.snapshot_bound {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (rs : List LambekSpec.VReg) (v : LambekSpec.View) : v ∈ d.snapshot rs → v.le a
LambekSpec.RegDep.get_pushFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (live : List LambekSpec.VReg) (r : LambekSpec.VReg) : (d.pushFrame live).get r = d.get r
LambekSpec.RegDep.get_popFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (r : LambekSpec.VReg) : d.popFrame.get r = d.get r
LambekSpec.RegDep.stack_pushFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (live : List LambekSpec.VReg) : (d.pushFrame live).stack = d.snapshot live :: d.stack
LambekSpec.RegDep.stack_popFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a) :
    d.popFrame.stack = d.stack.tail
LambekSpec.RegDep.popFrame_pushFrame {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (live : List LambekSpec.VReg) : (d.pushFrame live).popFrame = d
LambekSpec.RegDep.jump_empty {a : LambekSpec.View} (ps args : List LambekSpec.VReg) :
    LambekSpec.RegDep.empty.jump ps args = LambekSpec.RegDep.empty
LambekSpec.RegDep.stack_jump {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps args : List LambekSpec.VReg) : (d.jump ps args).stack = d.stack
LambekSpec.RegDep.stack_call {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps args live : List LambekSpec.VReg) : (d.call ps args live).stack = d.snapshot live :: d.stack
LambekSpec.RegDep.stack_ret {a : LambekSpec.View} (d : LambekSpec.RegDep a)
    (ps vals : List LambekSpec.VReg) : (d.ret ps vals).stack = d.stack.tail
```
<!-- LeanOverview END LambekSpec.RegDep -->

</details>

<details>
<summary><code>LambekSpec.Syntax</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Syntax -->
```text
LambekSpec.Owner (P : Type) : Type
  | cell (c : LambekSpec.CellVar) : LambekSpec.Owner P
  | pool (r : P) (dep : Bool := false) : LambekSpec.Owner P
LambekSpec.SlotRep : Type
  | word (isNz : Bool) : LambekSpec.SlotRep
  | ptr : LambekSpec.SlotRep
  | optPtr : LambekSpec.SlotRep
LambekSpec.DiscSpec : Type
  | unit : LambekSpec.DiscSpec
  | tag (off : Nat) (w : LambekSpec.IntWidth) : LambekSpec.DiscSpec
  | nicheZero (off : Nat) : LambekSpec.DiscSpec
LambekSpec.PackDisc : Type
  | unit : LambekSpec.PackDisc
  | tag : LambekSpec.PackDisc
  | nicheNull (idx : Nat) : LambekSpec.PackDisc
  | nicheZero (idx : Nat) : LambekSpec.PackDisc
LambekSpec.ElemTy (P : Type) : Type
  | bits (rep : LambekSpec.BitsRep) (align1 : Bool := false) : LambekSpec.ElemTy P
  | data (tid : LambekSpec.TypeId) (pools : List P := []) : LambekSpec.ElemTy P
  | pack (pid : LambekSpec.PackId) (pools : List P := []) (reps : List LambekSpec.SlotRep)
      : LambekSpec.ElemTy P
LambekSpec.FieldLayout : Type
  off : Nat
  ty : LambekSpec.ElemTy LambekSpec.DeclPool
LambekSpec.ArmLayout : Type
  fields : List LambekSpec.FieldLayout
  pads : List (Nat × Nat)
LambekSpec.ContainerLayout : Type
  byteSize : Nat
  align : Nat
  disc : LambekSpec.DiscSpec
  arms : List LambekSpec.ArmLayout
  poolArity : Nat := 0
LambekSpec.AtomicTy (P : Type) : Type
  | scalar (w : LambekSpec.IntWidth) : LambekSpec.AtomicTy P
  | pair128 (tid : LambekSpec.TypeId) : LambekSpec.AtomicTy P
  | ptr (pid : LambekSpec.PackId) (pools : List P) : LambekSpec.AtomicTy P
LambekSpec.ValTy (P : Type) : Type
  | bits (rep : LambekSpec.BitsRep) : LambekSpec.ValTy P
  | nz : LambekSpec.ValTy P
  | fnPtr (sid : LambekSpec.SigId) : LambekSpec.ValTy P
  | closure (r : P) (sid : LambekSpec.SigId) (envPoolIdx : Nat) (extraPools : List (P × Nat) := [])
      : LambekSpec.ValTy P
  | mmioPtr (w : LambekSpec.IntWidth) : LambekSpec.ValTy P
  | ptr (ty : LambekSpec.ElemTy P) (o : LambekSpec.Owner P) (lo hi : LambekSpec.PosExpr)
      : LambekSpec.ValTy P
  | len (stride : Nat) (lo hi : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | idx (stride : Nat) (lo hi : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | cut (stride : Nat) (lo hi : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | isOne (stride : Nat) (lo hi : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | eqPos (p1 p2 : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | ltPos (lo hi : LambekSpec.PosExpr) : LambekSpec.ValTy P
  | align (c : LambekSpec.CellVar) (p : LambekSpec.PosExpr) (a : Nat) : LambekSpec.ValTy P
  | packTag (pid : LambekSpec.PackId) (pools : List P := []) (pv : LambekSpec.PackVar)
      (owner : LambekSpec.PackOwner P := LambekSpec.PackOwner.own) : LambekSpec.ValTy P
  | packSlot (pid : LambekSpec.PackId) (pools : List P := []) (pv : LambekSpec.PackVar) (idx : Nat)
      (dep : Bool := false) (owner : LambekSpec.PackOwner P := LambekSpec.PackOwner.own)
      : LambekSpec.ValTy P
  | threadId (hVar : LambekSpec.HandleVar) : LambekSpec.ValTy P
LambekSpec.CapTy (P : Type) : Type
  | mem (ty : LambekSpec.ElemTy P) (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr)
      (m : LambekSpec.MemPerm) : LambekSpec.CapTy P
  | pad (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr) (m : LambekSpec.MemPerm)
      : LambekSpec.CapTy P
  | tagTok (tid : LambekSpec.TypeId) (armIdx : Nat) (c : LambekSpec.CellVar)
      (lo hi : LambekSpec.PosExpr) (discOff discLen : Nat) (m : LambekSpec.MemPerm)
      : LambekSpec.CapTy P
  | base (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr) : LambekSpec.CapTy P
  | poolCap (r : P) (p : LambekSpec.ReadPerm) (mode : LambekSpec.PoolMode := LambekSpec.PoolMode.rw)
      : LambekSpec.CapTy P
  | poolDead (r : P) : LambekSpec.CapTy P
  | reclaim (r : P) (ty : LambekSpec.ElemTy P) (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr)
      (m : LambekSpec.MemPerm := LambekSpec.MemPerm.uninit) : LambekSpec.CapTy P
  | brand (r : LambekSpec.BrandVar) : LambekSpec.CapTy P
  | packCap (pid : LambekSpec.PackId) (pools : List P := []) (pv : LambekSpec.PackVar)
      : LambekSpec.CapTy P
  | stackTop (depth : Nat) (s : LambekSpec.StackVar) : LambekSpec.CapTy P
  | stackFrame (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr)
      (prevDepth paddedBytes align : Nat) (prev next : LambekSpec.StackVar) : LambekSpec.CapTy P
  | effect (e : LambekSpec.EffectKind) : LambekSpec.CapTy P
  | feat (f : LambekSpec.IsaFeat) : LambekSpec.CapTy P
  | opaque (oid tag : Nat) (p : LambekSpec.ShareExpr := LambekSpec.ShareExpr.one)
      (send : Bool := false) : LambekSpec.CapTy P
  | atomic (ty : LambekSpec.AtomicTy P) (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr)
      (p : LambekSpec.ShareExpr) : LambekSpec.CapTy P
  | threadHandle (hVar : LambekSpec.HandleVar) (fn : LambekSpec.FuncId)
      (subst : LambekSpec.CallSubst) : LambekSpec.CapTy P
LambekSpec.PackArm : Type
  existsQuant : LambekSpec.NomQuant := { }
  valTypes : List (LambekSpec.ValTy LambekSpec.PackPool)
  zeroValWits : List (LambekSpec.ValTy LambekSpec.PackPool) := []
  hiddenCaps : List (LambekSpec.CapTy LambekSpec.PackPool) := []
LambekSpec.PackDecl : Type
  poolArity : Nat := 0
  disc : LambekSpec.PackDisc
  slotCount : Nat
  arms : List LambekSpec.PackArm
  isSend : Bool := true
  isSync : Bool := true
LambekSpec.FuncSig : Type
  quant : LambekSpec.FuncQuant := { }
  paramVals : List (LambekSpec.ValTy LambekSpec.PoolRef)
  paramCaps : List (LambekSpec.CapTy LambekSpec.PoolRef)
  retVals : List (LambekSpec.ValTy LambekSpec.PoolRef)
  retCaps : List (LambekSpec.CapTy LambekSpec.PoolRef)
LambekSpec.StaticDecl : Type
  id : Nat
  align : Nat
  elemTy : LambekSpec.ElemTy LambekSpec.DeclPool
  bytes : List UInt8
  relocs : List LambekSpec.StaticReloc := []
LambekSpec.ExternDecl : Type
  id : Nat
  cc : LambekSpec.CallConv := LambekSpec.CallConv.sysv
  name : String := ""
  sig : LambekSpec.FuncSig
  stackBytes : Nat := 0
LambekSpec.PureOp : Type
  | const (w : LambekSpec.IntWidth) (val : UInt64) : LambekSpec.PureOp
  | toWord : LambekSpec.PureOp
  | unop (op : LambekSpec.UnOp) : LambekSpec.PureOp
  | alu (op : LambekSpec.AluOp) : LambekSpec.PureOp
  | divNz (isRem isSigned : Bool) : LambekSpec.PureOp
  | ptrAddr : LambekSpec.PureOp
  | ptrEq : LambekSpec.PureOp
  | simd (op : LambekSpec.SimdOp) (featCaps : List LambekSpec.CapVar := []) : LambekSpec.PureOp
  | select (w : LambekSpec.IntWidth) : LambekSpec.PureOp
LambekSpec.GhostOp : Type
  | castPosVal (dst eqReg src : LambekSpec.VReg) (sym : Bool) : LambekSpec.GhostOp
  | castPosCap (eqReg : LambekSpec.VReg) (sym : Bool) (inCap outCap : LambekSpec.CapVar)
      : LambekSpec.GhostOp
  | alignWeaken (dst src : LambekSpec.VReg) (a : Nat) : LambekSpec.GhostOp
  | alignStep (dst alignReg lenReg : LambekSpec.VReg) : LambekSpec.GhostOp
  | memSplit (inCap outLo outHi : LambekSpec.CapVar) (lenLo lenHi : LambekSpec.VReg)
      : LambekSpec.GhostOp
  | joinMem (capLo capHi outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | splitCap (inCap out1 out2 : LambekSpec.CapVar) (s1 s2 : LambekSpec.ShareExpr)
      : LambekSpec.GhostOp
  | joinCap (cap1 cap2 outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | dupImm (inCap out1 out2 : LambekSpec.CapVar) : LambekSpec.GhostOp
  | dropImm (inCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | splitFields (inCap : LambekSpec.CapVar) (one : LambekSpec.VReg)
      (outFields outPads : List LambekSpec.CapVar) : LambekSpec.GhostOp
  | joinFields (tid : LambekSpec.TypeId) (c : LambekSpec.CellVar) (m : LambekSpec.MemPerm)
      (inFields inPads : List LambekSpec.CapVar) (one : LambekSpec.VReg)
      (outCap : LambekSpec.CapVar) (pools : List LambekSpec.PoolRef := []) : LambekSpec.GhostOp
  | splitUninitVariant (tid : LambekSpec.TypeId) (armIdx : Nat) (inCap : LambekSpec.CapVar)
      (one : LambekSpec.VReg) (outTag : LambekSpec.CapVar)
      (outFields outPads : List LambekSpec.CapVar) : LambekSpec.GhostOp
  | dropTag (inTag outTag : LambekSpec.CapVar) : LambekSpec.GhostOp
  | joinVariant (tid : LambekSpec.TypeId) (armIdx : Nat) (c : LambekSpec.CellVar)
      (m : LambekSpec.MemPerm) (inTag : LambekSpec.CapVar)
      (inFields inPads : List LambekSpec.CapVar) (one : LambekSpec.VReg)
      (outCap : LambekSpec.CapVar) (pools : List LambekSpec.PoolRef := []) : LambekSpec.GhostOp
  | padUninit (inCap outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | uninitPad (inCap outCap : LambekSpec.CapVar) (m : LambekSpec.MemPerm) : LambekSpec.GhostOp
  | dropMem (inCap outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | emptyMem (toShare : Bool) (inCap outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | castMem (targetTy : LambekSpec.ElemTy LambekSpec.PoolRef)
      (dstPtr ptr alignR lenR : LambekSpec.VReg) (inCap outCap : LambekSpec.CapVar)
      : LambekSpec.GhostOp
  | uncastMem (dstPtr ptr : LambekSpec.VReg) (caps : Option (LambekSpec.CapVar × LambekSpec.CapVar))
      : LambekSpec.GhostOp
  | brandNew (r : LambekSpec.BrandVar) (outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | dropBrand (cv : LambekSpec.CapVar) : LambekSpec.GhostOp
  | poolNew (r : LambekSpec.PoolVar) (outCap : LambekSpec.CapVar)
      (mode : LambekSpec.PoolMode := LambekSpec.PoolMode.rw) : LambekSpec.GhostOp
  | staticCap (outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | deposit (dstPtr : LambekSpec.VReg) (poolCap : LambekSpec.CapVar) (ptr : LambekSpec.VReg)
      (memCap outReclaim : LambekSpec.CapVar) : LambekSpec.GhostOp
  | reclaimUninit (poolCap memCap outReclaim : LambekSpec.CapVar) : LambekSpec.GhostOp
  | joinReclaim (capLo capHi outCap : LambekSpec.CapVar) : LambekSpec.GhostOp
  | reclaimSplit (inCap outLo outHi : LambekSpec.CapVar) (lenLo lenHi : LambekSpec.VReg)
      : LambekSpec.GhostOp
  | poolDestroy (poolCap outDead : LambekSpec.CapVar) : LambekSpec.GhostOp
  | redeem (deadCap reclaimCap outMem : LambekSpec.CapVar) : LambekSpec.GhostOp
  | promoteAtomic (ptr one : LambekSpec.VReg) (src : LambekSpec.CapVar)
      (tgtPool : Option LambekSpec.CapVar) (dst : LambekSpec.CapVar) : LambekSpec.GhostOp
  | demoteAtomic (ptr one : LambekSpec.VReg) (src : LambekSpec.CapVar)
      (tgtPool : Option LambekSpec.CapVar) (dst : LambekSpec.CapVar) : LambekSpec.GhostOp
LambekSpec.MemOp : Type
  | load (ptr one : LambekSpec.VReg) (cap : LambekSpec.CapVar)
      (tgtPools : List LambekSpec.CapVar := []) (featCap : Option LambekSpec.CapVar := none)
      (dsts : List LambekSpec.VReg)
      (outPack : Option (LambekSpec.PackVar × Option LambekSpec.CapVar) := none) : LambekSpec.MemOp
  | store (ptr one : LambekSpec.VReg) (cap : LambekSpec.CapVar)
      (tgtPools : List LambekSpec.CapVar := []) (featCap : Option LambekSpec.CapVar := none)
      (vals : List LambekSpec.VReg) : LambekSpec.MemOp
  | put (ptr one : LambekSpec.VReg) (inCap outCap : LambekSpec.CapVar)
      (tgtPools : List LambekSpec.CapVar := []) (featCap : Option LambekSpec.CapVar := none)
      (vals : List LambekSpec.VReg) (inPackCap : Option LambekSpec.CapVar := none)
      : LambekSpec.MemOp
  | take (ptr one : LambekSpec.VReg) (inCap outCap : LambekSpec.CapVar)
      (tgtPools : List LambekSpec.CapVar := []) (featCap : Option LambekSpec.CapVar := none)
      (dsts : List LambekSpec.VReg)
      (outPack : Option (LambekSpec.PackVar × Option LambekSpec.CapVar) := none) : LambekSpec.MemOp
  | putTag (tid : LambekSpec.TypeId) (armIdx : Nat) (ptr one : LambekSpec.VReg)
      (inTag outTag : LambekSpec.CapVar) : LambekSpec.MemOp
  | mkPack (pid : LambekSpec.PackId) (pools : List LambekSpec.PoolRef) (armIdx : Nat)
      (pv : LambekSpec.PackVar) (wits : LambekSpec.ExistsWits) (tagDst : Option LambekSpec.VReg)
      (slotDsts : List LambekSpec.VReg) (capDst : Option LambekSpec.CapVar)
      (valArgs zeroWitArgs : List LambekSpec.VReg) (capArgs : List LambekSpec.CapVar)
      : LambekSpec.MemOp
  | openPack (pid : LambekSpec.PackId) (pools : List LambekSpec.PoolRef) (pv : LambekSpec.PackVar)
      (binders : LambekSpec.NomQuant) (slotSrcs : List LambekSpec.VReg)
      (capSrc : Option LambekSpec.CapVar) (valDsts zeroWitDsts : List LambekSpec.VReg)
      (capDsts : List LambekSpec.CapVar) : LambekSpec.MemOp
  | splitCut (dstLoLen dstHiLen : LambekSpec.VReg) (mid : LambekSpec.PosVar)
      (cutR lenR : LambekSpec.VReg) : LambekSpec.MemOp
  | splitIdxPos (dstPre dstOne dstPost : LambekSpec.VReg) (i0 i1 : LambekSpec.PosVar)
      (idxR lenR : LambekSpec.VReg) : LambekSpec.MemOp
  | lenJoin (dst len1 len2 : LambekSpec.VReg) : LambekSpec.MemOp
  | lenBytes (dst : LambekSpec.VReg) (stride : Nat) (lenR : LambekSpec.VReg) : LambekSpec.MemOp
  | oneLen (dst oneR : LambekSpec.VReg) : LambekSpec.MemOp
  | zeroLen (dst : LambekSpec.VReg) (stride : Nat) (anchorR : LambekSpec.VReg) (useHi : Bool)
      : LambekSpec.MemOp
  | ptrSplit (dstLo dstHi : LambekSpec.VReg) (stride : Nat) (ptr lenLo lenHi : LambekSpec.VReg)
      : LambekSpec.MemOp
  | ptrJoin (dst ptrLo ptrHi : LambekSpec.VReg) : LambekSpec.MemOp
  | ptrField (dstPtr dstOne : LambekSpec.VReg) (tid : LambekSpec.TypeId) (armIdx fieldIdx : Nat)
      (ptr one : LambekSpec.VReg) : LambekSpec.MemOp
  | pushStack (bytes align : Nat) (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosVar)
      (sNext : LambekSpec.StackVar) (dstLen dstPtr dstAlign : LambekSpec.VReg)
      (inTop outTop outFrame outMem : LambekSpec.CapVar) : LambekSpec.MemOp
  | popStack (ptr : LambekSpec.VReg) (inTop inFrame inMem outTop : LambekSpec.CapVar)
      : LambekSpec.MemOp
  | freeCell (ptr : LambekSpec.VReg) (baseCap memCap : LambekSpec.CapVar) : LambekSpec.MemOp
  | staticPtr (dstPtr dstLen : LambekSpec.VReg) (lo hi : LambekSpec.PosVar) (staticId : Nat)
      : LambekSpec.MemOp
  | mkFnPtr (dst : LambekSpec.VReg) (fid : LambekSpec.FuncId) (sid : LambekSpec.SigId)
      : LambekSpec.MemOp
  | mkClosure (dst : LambekSpec.VReg) (sid : LambekSpec.SigId) (envPoolIdx : Nat)
      (cellPtr cellOne : LambekSpec.VReg) (poolCap : LambekSpec.CapVar)
      (extraPools : List (LambekSpec.PoolRef × Nat) := []) : LambekSpec.MemOp
LambekSpec.FenceKind : Type
  | compiler : LambekSpec.FenceKind
  | mem (kind : LambekSpec.SyncFenceKind) (scope : LambekSpec.SyncScope) : LambekSpec.FenceKind
  | globalExpedited : LambekSpec.FenceKind
LambekSpec.EffectOp : Type
  | ioEmit (val : LambekSpec.VReg) (ioCap : LambekSpec.CapVar) : LambekSpec.EffectOp
  | mmioLoad (dst : LambekSpec.VReg) (w : LambekSpec.IntWidth) (addr : LambekSpec.VReg)
      (mmioCap : LambekSpec.CapVar) : LambekSpec.EffectOp
  | mmioStore (w : LambekSpec.IntWidth) (addr val : LambekSpec.VReg) (mmioCap : LambekSpec.CapVar)
      : LambekSpec.EffectOp
  | atomicLoad (ty : LambekSpec.AtomicTy LambekSpec.PoolRef) (ord : LambekSpec.SyncOrder)
      (scope : LambekSpec.SyncScope) (ptr one : LambekSpec.VReg) (cap syncCap : LambekSpec.CapVar)
      (tgtPool featCap : Option LambekSpec.CapVar) (dsts : List LambekSpec.VReg)
      (outPack : Option LambekSpec.PackVar) : LambekSpec.EffectOp
  | atomicStore (ty : LambekSpec.AtomicTy LambekSpec.PoolRef) (ord : LambekSpec.SyncOrder)
      (scope : LambekSpec.SyncScope) (ptr one : LambekSpec.VReg) (vals : List LambekSpec.VReg)
      (cap syncCap : LambekSpec.CapVar) (tgtPool featCap : Option LambekSpec.CapVar)
      : LambekSpec.EffectOp
  | atomicRmw (op : LambekSpec.AtomicRmwOp) (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder)
      (scope : LambekSpec.SyncScope) (ptr one val : LambekSpec.VReg)
      (dstOld : Option LambekSpec.VReg) (cap syncCap : LambekSpec.CapVar) : LambekSpec.EffectOp
  | atomicCas (ty : LambekSpec.AtomicTy LambekSpec.PoolRef) (isWeak : Bool)
      (succOrd failOrd : LambekSpec.SyncOrder) (scope : LambekSpec.SyncScope)
      (ptr one : LambekSpec.VReg) (exp des dstOld : List LambekSpec.VReg) (dstOk : LambekSpec.VReg)
      (cap syncCap : LambekSpec.CapVar) (tgtPool featCap : Option LambekSpec.CapVar)
      (outPack : Option LambekSpec.PackVar) : LambekSpec.EffectOp
  | fence (kind : LambekSpec.FenceKind) (syncCap : LambekSpec.CapVar)
      (upgradeSrcs : List LambekSpec.VReg := []) (upgradeDsts : List LambekSpec.VReg := [])
      : LambekSpec.EffectOp
  | atomicWaitEq (w : LambekSpec.IntWidth) (ptr one exp : LambekSpec.VReg)
      (cap syncCap : LambekSpec.CapVar) : LambekSpec.EffectOp
  | cpuRelax (syncCap : LambekSpec.CapVar) : LambekSpec.EffectOp
LambekSpec.Instr : Type
  | pure (op : LambekSpec.PureOp) (args : List LambekSpec.VReg) (dst : LambekSpec.VReg)
      : LambekSpec.Instr
  | ghost (op : LambekSpec.GhostOp) : LambekSpec.Instr
  | mem (op : LambekSpec.MemOp) : LambekSpec.Instr
  | effect (op : LambekSpec.EffectOp) : LambekSpec.Instr
LambekSpec.MatchArmSpec : Type
  outTag : LambekSpec.CapVar
  outFields : List LambekSpec.CapVar
  outPads : List LambekSpec.CapVar
LambekSpec.MatchArmSpecs : Type
  | cell (arms : List LambekSpec.MatchArmSpec) : LambekSpec.MatchArmSpecs
  | pool (arms : List (List (LambekSpec.VReg × LambekSpec.VReg))) : LambekSpec.MatchArmSpecs
LambekSpec.OpenPackArmSpec : Type
  binders : LambekSpec.NomQuant
  valDsts : List LambekSpec.VReg
  zeroWitDsts : List LambekSpec.VReg
  capDsts : List LambekSpec.CapVar
LambekSpec.NarrowCond : Type
  | brSwitch (scrut : LambekSpec.VReg) (numArms : Nat) : LambekSpec.NarrowCond
  | brNz (src dstNz : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brLt (val len dstIdx : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brLe (val len dstCut : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brUnconsLen (len : LambekSpec.VReg) (mid : LambekSpec.PosVar)
      (dstEq dstOne dstTail : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brTakeBytes (len : LambekSpec.VReg) (k : Nat) (mid : LambekSpec.PosVar)
      (dstOne dstTail : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brLtIdx (i j len : LambekSpec.VReg) (p0 p1 : LambekSpec.PosVar)
      (dstPre dstOne dstPost dstRemIdx : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brAdj (ptr1 len1 ptr2 dstEq : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brAligned (ptr : LambekSpec.VReg) (a : Nat) (dstAlign : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brDivLen (len : LambekSpec.VReg) (stride : Nat) (dstLen : LambekSpec.VReg)
      : LambekSpec.NarrowCond
  | brPoolCastPod (targetTy : LambekSpec.ElemTy LambekSpec.PoolRef)
      (ptr len dstPtr dstLen : LambekSpec.VReg) : LambekSpec.NarrowCond
  | brAllocCell (bytes alignReg : LambekSpec.VReg) (minAlign : Nat := 1) (c : LambekSpec.CellVar)
      (lo hi : LambekSpec.PosVar) (dstLen dstPtr dstAlign : LambekSpec.VReg)
      (memCap baseCap : LambekSpec.CapVar) : LambekSpec.NarrowCond
  | brMatch (tid : LambekSpec.TypeId) (ptr one : LambekSpec.VReg) (cap : LambekSpec.CapVar)
      (armSpecs : LambekSpec.MatchArmSpecs) : LambekSpec.NarrowCond
  | brOpenPack (pid : LambekSpec.PackId) (pools : List LambekSpec.PoolRef) (pv : LambekSpec.PackVar)
      (tagSrc : Option LambekSpec.VReg) (slotSrcs : List LambekSpec.VReg)
      (capSrc : Option LambekSpec.CapVar) (armSpecs : List LambekSpec.OpenPackArmSpec)
      : LambekSpec.NarrowCond
  | brSpawn (fn : LambekSpec.FuncId) (argVals : List LambekSpec.VReg)
      (argCaps : List LambekSpec.CapVar) (syncCap : LambekSpec.CapVar) (hVar : LambekSpec.HandleVar)
      (dstId : LambekSpec.VReg) (handle : LambekSpec.CapVar) (subst : LambekSpec.CallSubst)
      : LambekSpec.NarrowCond
  | brHasFeat (f : LambekSpec.IsaFeat) (dstCap : LambekSpec.CapVar) : LambekSpec.NarrowCond
LambekSpec.CallTarget : Type
  | direct (fn : LambekSpec.FuncId) : LambekSpec.CallTarget
  | indirect (fnReg : LambekSpec.VReg) : LambekSpec.CallTarget
  | closure (clReg : LambekSpec.VReg) : LambekSpec.CallTarget
  | extern (id : Nat) : LambekSpec.CallTarget
LambekSpec.Expr : Type
  | step (i : LambekSpec.Instr) (next : LambekSpec.Expr) : LambekSpec.Expr
  | call (target : LambekSpec.CallTarget) (args : List LambekSpec.VReg)
      (caps : List LambekSpec.CapVar) (outVals : List LambekSpec.VReg)
      (outCaps : List LambekSpec.CapVar) (subst : LambekSpec.CallSubst)
      (fresh : LambekSpec.NomQuant) (next : LambekSpec.Expr) : LambekSpec.Expr
  | threadJoin (tid : LambekSpec.VReg) (handle : LambekSpec.CapVar) (outVals : List LambekSpec.VReg)
      (outCaps : List LambekSpec.CapVar) (fresh : LambekSpec.NomQuant) (next : LambekSpec.Expr)
      : LambekSpec.Expr
  | jp (j : LambekSpec.JoinId) (paramVals : LambekSpec.ValPorts) (paramCaps : LambekSpec.CapPorts)
      (ex : LambekSpec.NomQuant) (joinBody cont : LambekSpec.Expr) : LambekSpec.Expr
  | loop (initVals : List LambekSpec.VReg) (initCaps : List LambekSpec.CapVar)
      (initWits : LambekSpec.ExistsWits) (paramVals : LambekSpec.ValPorts)
      (paramCaps : LambekSpec.CapPorts) (ex : LambekSpec.NomQuant) (body : LambekSpec.Expr)
      : LambekSpec.Expr
  | branch (cond : LambekSpec.NarrowCond) (arms : List LambekSpec.Expr) : LambekSpec.Expr
  | jmp (j : LambekSpec.JoinId) (argVals : List LambekSpec.VReg) (argCaps : List LambekSpec.CapVar)
      (wits : LambekSpec.ExistsWits) : LambekSpec.Expr
  | contLoop (nextVals : List LambekSpec.VReg) (nextCaps : List LambekSpec.CapVar)
      (wits : LambekSpec.ExistsWits) : LambekSpec.Expr
  | tailCall (target : LambekSpec.CallTarget) (args : List LambekSpec.VReg)
      (caps : List LambekSpec.CapVar) (subst : LambekSpec.CallSubst) (wits : LambekSpec.ExistsWits)
      : LambekSpec.Expr
  | ret (vals : List LambekSpec.VReg) (caps : List LambekSpec.CapVar) (wits : LambekSpec.ExistsWits)
      : LambekSpec.Expr
  | exit (code : LambekSpec.VReg) (exitCap : LambekSpec.CapVar) : LambekSpec.Expr
  | trap (tauCap : LambekSpec.CapVar) : LambekSpec.Expr
LambekSpec.Func : Type
  id : LambekSpec.FuncId
  cc : LambekSpec.CallConv := LambekSpec.CallConv.fast
  quant : LambekSpec.FuncQuant := { }
  paramVals : LambekSpec.ValPorts
  paramCaps : LambekSpec.CapPorts
  retVals : List (LambekSpec.ValTy LambekSpec.PoolRef)
  retCaps : List (LambekSpec.CapTy LambekSpec.PoolRef)
  body : LambekSpec.Expr
  numVals : Nat
  numCaps : Nat
  numPacks : Nat
LambekSpec.ModuleIface : Type
  exports : List (String × LambekSpec.FuncId × LambekSpec.CallConv × LambekSpec.FuncSig)
  imports : List (String × Nat × LambekSpec.CallConv × LambekSpec.FuncSig)
  schema : LambekSpec.Schema
  packs : LambekSpec.PackTable
  sigs : LambekSpec.SigTable := []
LambekSpec.Prog : Type
  schema : LambekSpec.Schema
  packs : LambekSpec.PackTable
  sigs : LambekSpec.SigTable
  statics : List LambekSpec.StaticDecl
  externs : List LambekSpec.ExternDecl
  funcs : List LambekSpec.Func
  main : LambekSpec.FuncId
  hasTau : Bool := false
  hasRec : Bool := false
  hasExtern : Bool := false
  iface : Option LambekSpec.ModuleIface := none
  wordWidth : LambekSpec.WordWidth := LambekSpec.WordWidth.w64
LambekSpec.Schema : Type := List (LambekSpec.TypeId × LambekSpec.ContainerLayout)
LambekSpec.PackTable : Type := List (LambekSpec.PackId × LambekSpec.PackDecl)
LambekSpec.SigTable : Type := List (LambekSpec.SigId × LambekSpec.FuncSig)
LambekSpec.ValPorts : Type := List (LambekSpec.VReg × LambekSpec.ValTy LambekSpec.PoolRef)
LambekSpec.CapPorts : Type := List (LambekSpec.CapVar × LambekSpec.CapTy LambekSpec.PoolRef)
LambekSpec.PackDecl.isCopy (pd : LambekSpec.PackDecl) : Bool
LambekSpec.ValTy.isZeroSlot {P : Type} : LambekSpec.ValTy P → Bool
LambekSpec.ValTy.isDep {P : Type} : LambekSpec.ValTy P → Bool
LambekSpec.ElemTy.isCopy {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable)
    (ty : LambekSpec.ElemTy P) : Bool
LambekSpec.ElemTy.isPod {P : Type} (sc : LambekSpec.Schema) (ty : LambekSpec.ElemTy P) : Bool
LambekSpec.ElemTy.isSend {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable)
    (ty : LambekSpec.ElemTy P) : Bool
LambekSpec.ElemTy.isSync {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable)
    (ty : LambekSpec.ElemTy P) : Bool
LambekSpec.ValTy.isSend {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable)
    (v : LambekSpec.ValTy P) : Bool
LambekSpec.ValTy.isSync {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable)
    (v : LambekSpec.ValTy P) : Bool
LambekSpec.CapTy.isImm {P : Type} : LambekSpec.CapTy P → Bool
LambekSpec.CapTy.allowedInSig {P : Type} : LambekSpec.CapTy P → Bool
LambekSpec.CapTy.packable {P : Type} : LambekSpec.CapTy P → Bool
LambekSpec.CapTy.isSend {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable) :
    LambekSpec.CapTy P → Bool
LambekSpec.CapTy.isSync {P : Type} (sc : LambekSpec.Schema) (packs : LambekSpec.PackTable) :
    LambekSpec.CapTy P → Bool
LambekSpec.PackTable.checkCoinductiveSendSync (packs : LambekSpec.PackTable)
    (sc : LambekSpec.Schema) : Bool
LambekSpec.GhostOp.isPureCapOnly : LambekSpec.GhostOp → Bool
LambekSpec.Instr.isGhost : LambekSpec.Instr → Bool
LambekSpec.Instr.isCentral : LambekSpec.Instr → Bool
LambekSpec.ElemTy.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.ElemTy LambekSpec.PoolRef → Bool
LambekSpec.AtomicTy.closedIn (Γ : LambekSpec.NomScope) :
    LambekSpec.AtomicTy LambekSpec.PoolRef → Bool
LambekSpec.Owner.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.Owner LambekSpec.PoolRef → Bool
LambekSpec.PackOwner.closedIn (Γ : LambekSpec.NomScope) :
    LambekSpec.PackOwner LambekSpec.PoolRef → Bool
LambekSpec.ValTy.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.ValTy LambekSpec.PoolRef → Bool
LambekSpec.ReadPerm.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.ReadPerm → Bool
LambekSpec.MemPerm.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.MemPerm → Bool
LambekSpec.CapTy.closedIn (Γ : LambekSpec.NomScope) : LambekSpec.CapTy LambekSpec.PoolRef → Bool
LambekSpec.ElemTy.mapPool {P Q : Type} (f : P → Q) : LambekSpec.ElemTy P → LambekSpec.ElemTy Q
LambekSpec.AtomicTy.mapPool {P Q : Type} (f : P → Q) : LambekSpec.AtomicTy P → LambekSpec.AtomicTy Q
LambekSpec.ValTy.mapPool {P Q : Type} (f : P → Q) (v : LambekSpec.ValTy P) : LambekSpec.ValTy Q
LambekSpec.CapTy.mapPool {P Q : Type} (f : P → Q) : LambekSpec.CapTy P → LambekSpec.CapTy Q
LambekSpec.CallSubst.substElem (σ : LambekSpec.CallSubst)
    (ty : LambekSpec.ElemTy LambekSpec.PoolRef) : LambekSpec.ElemTy LambekSpec.PoolRef
LambekSpec.CallSubst.substVal (σ : LambekSpec.CallSubst) (v : LambekSpec.ValTy LambekSpec.PoolRef) :
    LambekSpec.ValTy LambekSpec.PoolRef
LambekSpec.CallSubst.substCall (σ τ : LambekSpec.CallSubst) : Option LambekSpec.CallSubst
LambekSpec.CallSubst.substCap (σ : LambekSpec.CallSubst)
    (cap : LambekSpec.CapTy LambekSpec.PoolRef) : Option (LambekSpec.CapTy LambekSpec.PoolRef)
LambekSpec.ExistsWits.substElem (w : LambekSpec.ExistsWits)
    (ty : LambekSpec.ElemTy LambekSpec.PoolRef) : LambekSpec.ElemTy LambekSpec.PoolRef
LambekSpec.ExistsWits.substVal (w : LambekSpec.ExistsWits)
    (v : LambekSpec.ValTy LambekSpec.PoolRef) : LambekSpec.ValTy LambekSpec.PoolRef
LambekSpec.ExistsWits.substCap (w : LambekSpec.ExistsWits)
    (cap : LambekSpec.CapTy LambekSpec.PoolRef) : Option (LambekSpec.CapTy LambekSpec.PoolRef)
```
<!-- LeanOverview END LambekSpec.Syntax -->

Additional signatures outside the marker grammar

```text
LambekSpec.Schema.lookup? (sc : LambekSpec.Schema) (tid : LambekSpec.TypeId) :
    Option LambekSpec.ContainerLayout
LambekSpec.PackTable.lookup? (packs : LambekSpec.PackTable) (pid : LambekSpec.PackId) :
    Option LambekSpec.PackDecl
LambekSpec.SigTable.lookup? (sigs : LambekSpec.SigTable) (sid : LambekSpec.SigId) :
    Option LambekSpec.FuncSig
LambekSpec.Prog.lookupFunc? (p : LambekSpec.Prog) (id : LambekSpec.FuncId) : Option LambekSpec.Func
LambekSpec.Prog.lookupStatic? (p : LambekSpec.Prog) (id : Nat) : Option LambekSpec.StaticDecl
LambekSpec.Prog.lookupExtern? (p : LambekSpec.Prog) (id : Nat) : Option LambekSpec.ExternDecl
LambekSpec.ElemTy.byteSize? {P : Type} (ww : LambekSpec.WordWidth) (sc : LambekSpec.Schema) :
    LambekSpec.ElemTy P → Option Nat
LambekSpec.ElemTy.isAlign1 {P : Type} : LambekSpec.ElemTy P → Bool
LambekSpec.ElemTy.align? {P : Type} (ww : LambekSpec.WordWidth) (sc : LambekSpec.Schema) :
    LambekSpec.ElemTy P → Option Nat
```

</details>

<details>
<summary><code>LambekSpec.Verify</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Verify -->
```text
LambekSpec.Verify.Table (α : Type) : Type
  | nil : LambekSpec.Verify.Table α
  | node (v : Option α) (left right : LambekSpec.Verify.Table α) : LambekSpec.Verify.Table α
LambekSpec.Verify.Search : Type
  seen : LambekSpec.Verify.Table Bool := LambekSpec.Verify.Table.nil
  finished : List Nat := []
LambekSpec.Verify.Slot : Type
  rep : LambekSpec.SlotRep
  target : Option LambekSpec.DeclPool := none
LambekSpec.Verify.Env : Type extends LambekSpec.Prog
  layouts : LambekSpec.Verify.Table LambekSpec.ContainerLayout
  packIndex : LambekSpec.Verify.Table LambekSpec.PackDecl
  reps : LambekSpec.Verify.Reps
  sigIndex : LambekSpec.Verify.Table LambekSpec.FuncSig
  functions : LambekSpec.Verify.Table LambekSpec.Func
  foreign : LambekSpec.Verify.Table LambekSpec.ExternDecl
  constants : LambekSpec.Verify.Table LambekSpec.StaticDecl
LambekSpec.Verify.Image : Type
  bytes : Array UInt8
  reloc : LambekSpec.Verify.Table LambekSpec.StaticReloc
LambekSpec.Verify.Ports : Type
  vs : List LambekSpec.Verify.V
  cs : List LambekSpec.Verify.C
  ex : LambekSpec.NomQuant
  taintedCells : List Nat := []
  taintedPos : List Nat := []
LambekSpec.Verify.Scope : Type
  names : LambekSpec.NomScope := { }
  stackPos : List Nat := []
  nonempty : List (LambekSpec.PosExpr × LambekSpec.PosExpr) := []
  joins : LambekSpec.Verify.Table LambekSpec.Verify.Ports := LambekSpec.Verify.Table.nil
  loop : Option LambekSpec.Verify.Ports := none
  live : Nat := 0
  top : Option LambekSpec.CapVar := none
  floor : Nat := 0
LambekSpec.Verify.Edit : Type
  | val (r : Nat) : LambekSpec.Verify.Edit
  | cap (c : Nat) (old : Option LambekSpec.Verify.C) : LambekSpec.Verify.Edit
LambekSpec.Verify.Ctx : Type extends LambekSpec.Verify.Scope
  vs : Array (Option LambekSpec.Verify.V) := #[]
  cs : Array (Option LambekSpec.Verify.C) := #[]
  nextPack : Nat := 0
  undo : List LambekSpec.Verify.Edit := []
  calls : List Nat := []
LambekSpec.Verify.Address : Type
  ty : LambekSpec.Verify.E
  owner : LambekSpec.Owner LambekSpec.PoolRef
  lo : LambekSpec.PosExpr
  hi : LambekSpec.PosExpr
LambekSpec.Verify.Arm : Type
  vs : LambekSpec.ValPorts := []
  cs : LambekSpec.CapPorts := []
  q : LambekSpec.NomQuant := { }
  move : List Nat := []
  shared : Bool := false
  stackPos : List Nat := []
LambekSpec.Verify.V : Type := LambekSpec.ValTy LambekSpec.PoolRef
LambekSpec.Verify.C : Type := LambekSpec.CapTy LambekSpec.PoolRef
LambekSpec.Verify.E : Type := LambekSpec.ElemTy LambekSpec.PoolRef
LambekSpec.Verify.byte : LambekSpec.Verify.E
LambekSpec.Verify.Env.word (p : LambekSpec.Verify.Env) : LambekSpec.Verify.V
LambekSpec.Verify.full : LambekSpec.MemPerm
LambekSpec.Verify.pow2 (a : Nat) : Bool
LambekSpec.Verify.signature (f : LambekSpec.Func) : LambekSpec.FuncSig
LambekSpec.Verify.Table.read {α : Type} (k : Nat) : Nat → LambekSpec.Verify.Table α → Option α
LambekSpec.Verify.Table.insertAt {α : Type} (k : Nat) (x : α) :
    Nat → LambekSpec.Verify.Table α → LambekSpec.Verify.Table α
LambekSpec.Verify.Table.put {α : Type} (t : LambekSpec.Verify.Table α) (k : Nat) (x : α) :
    LambekSpec.Verify.Table α
LambekSpec.Verify.Table.get {α : Type} (t : LambekSpec.Verify.Table α) (k : Nat) : Option α
LambekSpec.Verify.Table.make {α : Type} (xs : List (Nat × α)) : Option (LambekSpec.Verify.Table α)
LambekSpec.Verify.unique (xs : List Nat) : Bool
LambekSpec.Verify.visit (g : LambekSpec.Verify.Table (List Nat)) :
    Nat → LambekSpec.Verify.Search → Nat → Option LambekSpec.Verify.Search
LambekSpec.Verify.order (xs : List (Nat × List Nat)) : Option (List Nat)
LambekSpec.Verify.acyclic (xs : List (Nat × List Nat)) : Bool
LambekSpec.Verify.extend (s : LambekSpec.NomScope) (q : LambekSpec.NomQuant) :
    Option LambekSpec.NomScope
LambekSpec.Verify.instantiates (s : LambekSpec.NomScope) (q : LambekSpec.FuncQuant)
    (σ : LambekSpec.CallSubst) : Bool
LambekSpec.Verify.witnesses (s : LambekSpec.NomScope) (q : LambekSpec.NomQuant)
    (w : LambekSpec.ExistsWits) : Bool
LambekSpec.Verify.rename (q r : LambekSpec.NomQuant) : Option LambekSpec.ExistsWits
LambekSpec.Verify.combine (σ : LambekSpec.CallSubst) (w : LambekSpec.ExistsWits) :
    LambekSpec.CallSubst
LambekSpec.Verify.strictRange (a : LambekSpec.PackArm) (l h : LambekSpec.PosExpr) : Bool
LambekSpec.Verify.owned (a : LambekSpec.PackArm) (c : LambekSpec.CellVar)
    (start : Option LambekSpec.PosExpr) : Bool
LambekSpec.Verify.poolSlot (copy : Bool) : LambekSpec.PackPool → Option LambekSpec.Verify.Slot
LambekSpec.Verify.Reps : Type := LambekSpec.Verify.Table (Array LambekSpec.Verify.Slot)
LambekSpec.Verify.slot (known : LambekSpec.Verify.Reps) (copy : Bool) (a : LambekSpec.PackArm) :
    LambekSpec.ValTy LambekSpec.PackPool → Option LambekSpec.Verify.Slot
LambekSpec.Verify.joinSlot (i k : Nat) (nullNiche : Bool) (a : Option LambekSpec.Verify.Slot)
    (b : LambekSpec.Verify.Slot) : Option LambekSpec.Verify.Slot
LambekSpec.Verify.storage (pd : LambekSpec.PackDecl)
    (known : LambekSpec.Verify.Reps := LambekSpec.Verify.Table.nil) :
    Option (List LambekSpec.Verify.Slot)
LambekSpec.Verify.packEdges (pd : LambekSpec.PackDecl) : List LambekSpec.PackId
LambekSpec.Verify.representations (ds : LambekSpec.Verify.Table LambekSpec.PackDecl)
    (ids : List Nat) : LambekSpec.Verify.Reps
LambekSpec.Verify.index (p : LambekSpec.Prog) : Option LambekSpec.Verify.Env
LambekSpec.Verify.Env.sizeOfElem (p : LambekSpec.Verify.Env) {P : Type} (t : LambekSpec.ElemTy P) :
    Option Nat
LambekSpec.Verify.Env.alignOfElem (p : LambekSpec.Verify.Env) {P : Type} (t : LambekSpec.ElemTy P) :
    Option Nat
LambekSpec.Verify.validElem (p : LambekSpec.Verify.Env) {P : Type} : LambekSpec.ElemTy P → Bool
LambekSpec.Verify.discRange (ww : LambekSpec.WordWidth) (d : LambekSpec.DiscSpec) (i : Nat) :
    Nat × Nat
LambekSpec.Verify.covers (size : Nat) :
    Nat → Nat → List (Nat × Nat) → List (Nat × Nat) → Nat × Nat → Bool
LambekSpec.Verify.elemHasNonZeroAt (p : LambekSpec.Verify.Env) :
    Nat → LambekSpec.ElemTy LambekSpec.DeclPool → Nat → Bool
LambekSpec.Verify.geometry (p : LambekSpec.Verify.Env) (cl : LambekSpec.ContainerLayout)
    (a : LambekSpec.ArmLayout) (i : Nat) : Bool
LambekSpec.Verify.layout (p : LambekSpec.Verify.Env) (cl : LambekSpec.ContainerLayout) : Bool
LambekSpec.Verify.edges (cl : LambekSpec.ContainerLayout) : List LambekSpec.TypeId
LambekSpec.Verify.atomicElem (p : LambekSpec.Verify.Env) :
    LambekSpec.AtomicTy LambekSpec.PoolRef → Option LambekSpec.Verify.E
LambekSpec.Verify.closureIndices (sig : LambekSpec.FuncSig) (idxs : List Nat) : Bool
LambekSpec.Verify.validV (p : LambekSpec.Verify.Env) (s : LambekSpec.NomScope)
    (v : LambekSpec.Verify.V) : Bool
LambekSpec.Verify.allowed (p : LambekSpec.Verify.Env) (t : LambekSpec.Verify.E) :
    LambekSpec.MemPerm → Bool
LambekSpec.Verify.validC (p : LambekSpec.Verify.Env) (s : LambekSpec.NomScope)
    (c : LambekSpec.Verify.C) : Bool
LambekSpec.Verify.validSig (p : LambekSpec.Verify.Env) (sig : LambekSpec.FuncSig) : Bool
LambekSpec.Verify.armRef (arity : Nat) : LambekSpec.PackPool → LambekSpec.PoolRef
LambekSpec.Verify.validArm (p : LambekSpec.Verify.Env) (pd : LambekSpec.PackDecl)
    (a : LambekSpec.PackArm) : Bool
LambekSpec.Verify.slotHasNiche (packs : LambekSpec.Verify.Table LambekSpec.PackDecl)
    (nullNiche : Bool) : Nat → LambekSpec.ValTy LambekSpec.PackPool → Bool
LambekSpec.Verify.packShape (p : LambekSpec.Verify.Env) (pd : LambekSpec.PackDecl) : Bool
LambekSpec.Verify.schemaOK (p : LambekSpec.Verify.Env) : Bool
LambekSpec.Verify.packsOK (p : LambekSpec.Verify.Env) : Bool
LambekSpec.Verify.atReloc : LambekSpec.StaticReloc → Nat
LambekSpec.Verify.Image.num (img : LambekSpec.Verify.Image) (off n : Nat) : Nat
LambekSpec.Verify.toStatic : LambekSpec.DeclPool → LambekSpec.PoolRef
LambekSpec.Verify.bindPos (env : LambekSpec.Verify.Table Nat) (x : LambekSpec.PosExpr) (v : Nat) :
    Option (LambekSpec.Verify.Table Nat)
LambekSpec.Verify.pos (env : LambekSpec.Verify.Table Nat) (x : LambekSpec.PosExpr) : Option Nat
LambekSpec.Verify.extent (ww : LambekSpec.WordWidth) (img : LambekSpec.Verify.Image)
    (off stride : Nat) (a : LambekSpec.PackArm) (l h : LambekSpec.PosExpr) : Option Nat
LambekSpec.Verify.staticSlot (p : LambekSpec.Verify.Env) (img : LambekSpec.Verify.Image) (off : Nat)
    (a : LambekSpec.PackArm) (env : LambekSpec.Verify.Table Nat × Nat)
    (entry : LambekSpec.ValTy LambekSpec.PackPool × Nat) : Option (LambekSpec.Verify.Table Nat × Nat)
LambekSpec.Verify.validStaticRange (ww : LambekSpec.WordWidth) (e : LambekSpec.Verify.Table Nat)
    (v : LambekSpec.ValTy LambekSpec.PackPool) (n : Nat) : Bool
LambekSpec.Verify.staticPack (p : LambekSpec.Verify.Env) (img : LambekSpec.Verify.Image)
    (off k : Nat) : Option Nat
LambekSpec.Verify.staticElement (p : LambekSpec.Verify.Env) (img : LambekSpec.Verify.Image) :
    Nat → Nat → LambekSpec.ElemTy LambekSpec.DeclPool → Option Nat
LambekSpec.Verify.staticArray (p : LambekSpec.Verify.Env) (img : LambekSpec.Verify.Image)
    (ty : LambekSpec.ElemTy LambekSpec.DeclPool) (stride fuel off count : Nat) : Option Nat
LambekSpec.Verify.staticOK (p : LambekSpec.Verify.Env) (s : LambekSpec.StaticDecl) : Bool
LambekSpec.Verify.Ctx.val (x : LambekSpec.Verify.Ctx) (r : Nat) : Option LambekSpec.Verify.V
LambekSpec.Verify.Ctx.cap (x : LambekSpec.Verify.Ctx) (c : Nat) : Option LambekSpec.Verify.C
LambekSpec.Verify.Ctx.has (x : LambekSpec.Verify.Ctx) (c : Nat) (t : LambekSpec.Verify.C) : Bool
LambekSpec.Verify.Ctx.isV (x : LambekSpec.Verify.Ctx) (r : Nat) (t : LambekSpec.Verify.V) : Bool
LambekSpec.Verify.Ctx.unwind (x : LambekSpec.Verify.Ctx) (s : LambekSpec.Verify.Scope)
    (prev : List LambekSpec.Verify.Edit) : LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.bindV (x : LambekSpec.Verify.Ctx) (i : Nat) (v : LambekSpec.Verify.V) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.bindC (x : LambekSpec.Verify.Ctx) (i : Nat) (c : LambekSpec.Verify.C) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.take (x : LambekSpec.Verify.Ctx) (i : Nat) :
    Option (LambekSpec.Verify.C × LambekSpec.Verify.Ctx)
LambekSpec.Verify.Ctx.useC (x : LambekSpec.Verify.Ctx) (i : Nat) (c : LambekSpec.Verify.C) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.bindVs (x : LambekSpec.Verify.Ctx) (ids : List Nat)
    (ts : List LambekSpec.Verify.V) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.bindCs (x : LambekSpec.Verify.Ctx) (ids : List Nat)
    (ts : List LambekSpec.Verify.C) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.args (x : LambekSpec.Verify.Ctx) (ids : List Nat)
    (ts : List LambekSpec.Verify.V) : Bool
LambekSpec.Verify.Ctx.consume (x : LambekSpec.Verify.Ctx) (ids : List Nat)
    (ts : List LambekSpec.Verify.C) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.fresh (x : LambekSpec.Verify.Ctx) (q : LambekSpec.NomQuant) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.Ctx.pool (x : LambekSpec.Verify.Ctx) (c : Nat) (r : LambekSpec.PoolRef) : Bool
LambekSpec.Verify.Ctx.poolRo (x : LambekSpec.Verify.Ctx) (c : Nat) (r : LambekSpec.PoolRef) : Bool
LambekSpec.Verify.Ctx.feat (x : LambekSpec.Verify.Ctx) (i : Option Nat)
    (f : Option LambekSpec.IsaFeat) : Bool
LambekSpec.Verify.Ctx.external (x : LambekSpec.Verify.Ctx) (σ : LambekSpec.CallSubst) : Bool
LambekSpec.Verify.Ctx.finish (x : LambekSpec.Verify.Ctx) : Bool
LambekSpec.Verify.feature : LambekSpec.BitsRep → Option LambekSpec.IsaFeat
LambekSpec.Verify.simd (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (args : List Nat)
    (op : LambekSpec.SimdOp) (f : List Nat) : Option LambekSpec.Verify.V
LambekSpec.Verify.pureType (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (op : LambekSpec.PureOp) (args : List Nat) : Option LambekSpec.Verify.V
LambekSpec.Verify.replacePos (a b e : LambekSpec.PosExpr) : LambekSpec.PosExpr
LambekSpec.Verify.castV (a b : LambekSpec.PosExpr) : LambekSpec.Verify.V → Option LambekSpec.Verify.V
LambekSpec.Verify.rerange (l h : LambekSpec.PosExpr) :
    LambekSpec.Verify.C → Option LambekSpec.Verify.C
LambekSpec.Verify.endpoints : LambekSpec.Verify.C → Option (LambekSpec.PosExpr × LambekSpec.PosExpr)
LambekSpec.Verify.share : LambekSpec.Verify.C → Option LambekSpec.ShareExpr
LambekSpec.Verify.reshare (q : LambekSpec.ShareExpr) :
    LambekSpec.Verify.C → Option LambekSpec.Verify.C
LambekSpec.Verify.partition (x : LambekSpec.Verify.Ctx) (s : Nat) (l h : LambekSpec.PosExpr)
    (i j : Nat) : Option LambekSpec.PosExpr
LambekSpec.Verify.horizontal (p : LambekSpec.Verify.Env) (ticket : Bool) :
    LambekSpec.Verify.C → Option Nat
LambekSpec.Verify.divide (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (ticket : Bool)
    (i a b u v : Nat) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.appendMem (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (ticket : Bool)
    (i j k : Nat) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.fieldType (ps : List LambekSpec.PoolRef) (f : LambekSpec.FieldLayout) :
    LambekSpec.Verify.E
LambekSpec.Verify.pieces (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (t : Nat)
    (ps : List LambekSpec.PoolRef) (c one : Nat) (m : LambekSpec.MemPerm) (i : Option Nat)
    (fs ds : List Nat) : Option (List LambekSpec.Verify.C)
LambekSpec.Verify.splitFields (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (src one : Nat) (fs ds : List Nat) (tag : Option (Nat × Nat × Nat)) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.joinFields (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (t c : Nat)
    (m : LambekSpec.MemPerm) (fs ds : List Nat) (one dst : Nat) (ps : List LambekSpec.PoolRef)
    (tag : Option (Nat × Nat)) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.targets (p : LambekSpec.Verify.Env) :
    LambekSpec.Verify.E → Option (List LambekSpec.PoolRef)
LambekSpec.Verify.authorities (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (ty : LambekSpec.Verify.E) (is : List Nat) : Bool
LambekSpec.Verify.phase (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (promote : Bool)
    (ptr one i : Nat) (target : Option Nat) (j : Nat) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.castMem (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.Verify.E) (dst ptr i j : Nat) (proofs : Option (Nat × Nat)) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.castPair (x : LambekSpec.Verify.Ctx) (r : Nat) (sym : Bool) :
    Option (LambekSpec.PosExpr × LambekSpec.PosExpr)
LambekSpec.Verify.ghost (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) :
    LambekSpec.GhostOp → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.depVal (dep : Bool) : LambekSpec.Verify.V → Option LambekSpec.Verify.V
LambekSpec.Verify.elemMapPoolM {P Q : Type} (f : P → Option Q) :
    LambekSpec.ElemTy P → Option (LambekSpec.ElemTy Q)
LambekSpec.Verify.armTypes (ps : List LambekSpec.PoolRef) (a : LambekSpec.PackArm)
    (w : LambekSpec.ExistsWits) (ds : List Bool) :
    Option (List LambekSpec.Verify.V × List LambekSpec.Verify.V × List LambekSpec.Verify.C)
LambekSpec.Verify.roArmTypes (p : LambekSpec.Verify.Env) (pool : LambekSpec.PoolRef)
    (ps : List LambekSpec.PoolRef) (a : LambekSpec.PackArm) (q : LambekSpec.NomQuant)
    (ds : List Bool) :
    Option (List LambekSpec.Verify.V × List LambekSpec.Verify.V × List LambekSpec.Verify.C)
LambekSpec.Verify.packOut (x : LambekSpec.Verify.Ctx) (pd : LambekSpec.PackDecl) (k : Nat)
    (ps : List LambekSpec.PoolRef) (pv : Nat) (tag : Option Nat) (slots : List Nat) (tok : Option Nat)
    (dep : Bool) (owner : LambekSpec.PackOwner LambekSpec.PoolRef := LambekSpec.PackOwner.own) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.packIn (x : LambekSpec.Verify.Ctx) (pd : LambekSpec.PackDecl) (k : Nat)
    (ps : List LambekSpec.PoolRef) (pv : Nat) (tag : Option Nat) (slots : List Nat)
    (tok : Option Nat) :
    Option (List Bool × LambekSpec.PackOwner LambekSpec.PoolRef × LambekSpec.Verify.Ctx)
LambekSpec.Verify.dataOut (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.Verify.E) (ds : List Nat) (pk : Option (Nat × Option Nat)) (dep : Bool)
    (owner : LambekSpec.PackOwner LambekSpec.PoolRef := LambekSpec.PackOwner.own) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.dataIn (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.Verify.E) (vs : List Nat) (tok : Option Nat) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.address (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (ptr one : Nat) :
    Option LambekSpec.Verify.Address
LambekSpec.Verify.access (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (ptr one cap : Nat)
    (ts : List Nat) (f out : Option Nat) (write : Bool) :
    Option
      (LambekSpec.Verify.E × Bool × LambekSpec.PackOwner LambekSpec.PoolRef × LambekSpec.Verify.Ctx)
LambekSpec.Verify.alloc (x : LambekSpec.Verify.Ctx) (c l h a len ptr al : Nat) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.fieldVals (p : LambekSpec.Verify.Env) (ps : List LambekSpec.PoolRef)
    (o : LambekSpec.Owner LambekSpec.PoolRef) (l : LambekSpec.PosExpr) (f : LambekSpec.FieldLayout) :
    Option (LambekSpec.Verify.V × LambekSpec.Verify.V)
LambekSpec.Verify.project (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t i j ptr one : Nat) : Option (LambekSpec.Verify.V × LambekSpec.Verify.V)
LambekSpec.Verify.closure (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (dst sid idx ptr one cap : Nat) (xs : List (LambekSpec.PoolRef × Nat)) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.memory (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) :
    LambekSpec.MemOp → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.atom (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.AtomicTy LambekSpec.PoolRef) (r o c sync : Nat) (feat : Option Nat) :
    Option LambekSpec.Verify.E
LambekSpec.Verify.atomOut (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.Verify.E) (ds : List Nat) (pk : Option Nat) (dep : Bool) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.atomIn (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t : LambekSpec.Verify.E) (vs : List Nat) : Bool
LambekSpec.Verify.gaining : LambekSpec.FenceKind → Bool
LambekSpec.Verify.independent : LambekSpec.Verify.V → Option LambekSpec.Verify.V
LambekSpec.Verify.effects (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) :
    LambekSpec.EffectOp → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.step (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) :
    LambekSpec.Instr → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.ports (vs : LambekSpec.ValPorts) (cs : LambekSpec.CapPorts)
    (ex : LambekSpec.NomQuant) (tc tp : List Nat := []) : LambekSpec.Verify.Ports
LambekSpec.Verify.transfer (x : LambekSpec.Verify.Ctx) (t : LambekSpec.Verify.Ports)
    (vs cs : List Nat) (w : LambekSpec.ExistsWits) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.inputs (x : LambekSpec.Verify.Ctx) (sig : LambekSpec.FuncSig) (vs cs : List Nat)
    (σ : LambekSpec.CallSubst) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.outputs (x : LambekSpec.Verify.Ctx) (sig : LambekSpec.FuncSig) (vs cs : List Nat)
    (σ : LambekSpec.CallSubst) (q : LambekSpec.NomQuant) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.child (p : LambekSpec.Verify.Env) (fn : Nat) : Option LambekSpec.FuncSig
LambekSpec.Verify.protectedArg (x : LambekSpec.Verify.Ctx) (cs : List Nat)
    (v : LambekSpec.Verify.V) : Bool
LambekSpec.Verify.implements (sig : LambekSpec.FuncSig) (f : LambekSpec.Func) : Bool
LambekSpec.Verify.resolve (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (σ : LambekSpec.CallSubst) :
    LambekSpec.CallTarget → Option (LambekSpec.FuncSig × List LambekSpec.Func)
LambekSpec.Verify.stackArgs (ww : LambekSpec.WordWidth) (cc : LambekSpec.CallConv)
    (vs : List LambekSpec.Verify.V) : Nat
LambekSpec.Verify.caller (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (target : LambekSpec.CallTarget) (vs cs ds es : List Nat) (σ : LambekSpec.CallSubst)
    (q : LambekSpec.NomQuant) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.minus (q w : LambekSpec.NomQuant) : LambekSpec.NomQuant
LambekSpec.Verify.tail (p : LambekSpec.Verify.Env) (f : LambekSpec.Func) (x : LambekSpec.Verify.Ctx)
    (target : LambekSpec.CallTarget) (vs cs : List Nat) (σ : LambekSpec.CallSubst)
    (w : LambekSpec.ExistsWits) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.armOf (vs : List Nat) (ts : List LambekSpec.Verify.V) (cs : List Nat)
    (us : List LambekSpec.Verify.C) (q : LambekSpec.NomQuant := { }) : Option LambekSpec.Verify.Arm
LambekSpec.Verify.spawn (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (fn : Nat)
    (vs cs : List Nat) (sync hv dst tok : Nat) (σ : LambekSpec.CallSubst) :
    Option LambekSpec.Verify.Arm
LambekSpec.Verify.openArms (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (k : Nat)
    (ps : List LambekSpec.PoolRef) (pv : Nat) (tag : Option Nat) (slots : List Nat) (tok : Option Nat)
    (specs : List LambekSpec.OpenPackArmSpec) :
    Option (LambekSpec.Verify.Ctx × List LambekSpec.Verify.Arm)
LambekSpec.Verify.matchArms (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (t r o cap : Nat) (specs : LambekSpec.MatchArmSpecs) :
    Option (LambekSpec.Verify.Ctx × List LambekSpec.Verify.Arm)
LambekSpec.Verify.binary (x : LambekSpec.Verify.Ctx) (vs : LambekSpec.ValPorts)
    (q : LambekSpec.NomQuant := { }) : Option (LambekSpec.Verify.Ctx × List LambekSpec.Verify.Arm)
LambekSpec.Verify.narrow (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx) (count : Nat) :
    LambekSpec.NarrowCond → Option (LambekSpec.Verify.Ctx × List LambekSpec.Verify.Arm)
LambekSpec.Verify.reserve (x : LambekSpec.Verify.Ctx) (a : LambekSpec.Verify.Arm) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.activate (x : LambekSpec.Verify.Ctx) (a : LambekSpec.Verify.Arm) :
    Option LambekSpec.Verify.Ctx
LambekSpec.Verify.bindPorts (p : LambekSpec.Verify.Env) (x : LambekSpec.Verify.Ctx)
    (vs : LambekSpec.ValPorts) (cs : LambekSpec.CapPorts) (q : LambekSpec.NomQuant)
    (tc tp : List Nat := []) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.complete (x : LambekSpec.Verify.Ctx) (t : LambekSpec.Verify.Ports)
    (vs cs : List Nat) (w : LambekSpec.ExistsWits) : Option LambekSpec.Verify.Ctx
LambekSpec.Verify.verifyExpr (p : LambekSpec.Verify.Env) (f : LambekSpec.Func)
    (x : LambekSpec.Verify.Ctx) : LambekSpec.Expr → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.verifyArms (p : LambekSpec.Verify.Env) (f : LambekSpec.Func)
    (x : LambekSpec.Verify.Ctx) :
    List LambekSpec.Expr → List LambekSpec.Verify.Arm → Option LambekSpec.Verify.Ctx
LambekSpec.Verify.checkFunc (p : LambekSpec.Verify.Env) (f : LambekSpec.Func) :
    Option (Nat × List Nat)
LambekSpec.Verify.distinctNames : List String → Bool
LambekSpec.Verify.links (p : LambekSpec.Verify.Env) (m : LambekSpec.ModuleIface) : Bool
LambekSpec.verifySchema (p : LambekSpec.Prog) : Bool
LambekSpec.verifyPacks (p : LambekSpec.Prog) : Bool
LambekSpec.verifyStaticBytes (p : LambekSpec.Prog) (s : LambekSpec.StaticDecl) : Bool
LambekSpec.verifyFunc (p : LambekSpec.Prog) (f : LambekSpec.Func) : Bool
LambekSpec.verifyProg (p : LambekSpec.Prog) : Except String Unit
```
<!-- LeanOverview END LambekSpec.Verify -->

Additional signatures outside the marker grammar

```text
LambekSpec.storableKind? (pd : LambekSpec.PackDecl)
    (known : LambekSpec.Verify.Reps := LambekSpec.Verify.Table.nil) : Option (List LambekSpec.SlotRep)
```

</details>

<details>
<summary><code>LambekSpec.PackSemantics</code></summary>

<!-- LeanOverview BEGIN LambekSpec.PackSemantics -->
```text
LambekSpec.RawVal : Type
  | word (v : UInt64) : LambekSpec.RawVal
  | vec (sh : LambekSpec.SimdShape) (lanes : List UInt64) : LambekSpec.RawVal
  | ptr (loc : LambekSpec.Loc) (off : Nat) : LambekSpec.RawVal
  | zeroSlot : LambekSpec.RawVal
LambekSpec.AllocBlock : Type
  loc : LambekSpec.Loc
  baseAddr : LambekSpec.PhysAddr
  size : Nat
  align : Nat
  bytes : List (Option UInt8)
  isStatic : Bool
  isStack : Bool
  alive : Bool
LambekSpec.RawHeap : Type
  blocks : List LambekSpec.AllocBlock := []
  nextLoc : LambekSpec.Loc := 0
  staticLocs : LambekSpec.StaticMap := []
  codeAddrs : List (LambekSpec.FuncId × LambekSpec.PhysAddr) := []
LambekSpec.PackEntry : Type
  pid : LambekSpec.PackId
  pools : List Nat
  armIdx : Nat
  slotVals : List LambekSpec.RawVal
  witnessInst : LambekSpec.Inst
  innerWorld : LambekSpec.WorldPerm
LambekSpec.StepWorld (w : LambekSpec.WorldPerm) (l : LambekSpec.PackLog) (w' : LambekSpec.WorldPerm)
  (l' : LambekSpec.PackLog) : Prop
  frame : LambekSpec.PCM.FPU w w'
  log : LambekSpec.PackLogExt l l'
LambekSpec.ByteRange : Type
  loc : LambekSpec.Loc
  lo : Nat
  hi : Nat
LambekSpec.PayloadSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (i : LambekSpec.Inst) : List (LambekSpec.ValTy LambekSpec.PoolRef) → List LambekSpec.RawVal → Prop
  | nil : LambekSpec.PayloadSat p h log i [] []
  | pad {xs : List LambekSpec.RawVal}
      : LambekSpec.PayloadSat p h log i [] xs → LambekSpec.PayloadSat p h log i [] (LambekSpec.RawVal.word 0 :: xs)
  | cons {t : LambekSpec.ValTy LambekSpec.PoolRef} {ts : List (LambekSpec.ValTy LambekSpec.PoolRef)}
      {x : LambekSpec.RawVal} {xs : List LambekSpec.RawVal}
      : LambekSpec.ValSat p h log i t x → LambekSpec.PayloadSat p h log i ts xs → LambekSpec.PayloadSat p h log i (t :: ts) (x :: xs)
LambekSpec.EntryShape (p : LambekSpec.Prog) (e : LambekSpec.PackEntry) (pd : LambekSpec.PackDecl)
  (a : LambekSpec.PackArm) : Prop
  decl : p.packs.lookup? e.pid = some pd
  arity : e.pools.length = pd.poolArity
  arm : LambekSpec.listGet pd.arms e.armIdx = some a
  count : e.slotVals.length = pd.slotCount
  disc : e.discOk pd.disc
  cartesian : pd.isCopy = true → e.innerWorld = LambekSpec.WorldPerm.empty
LambekSpec.EntrySat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (e : LambekSpec.PackEntry) (pd : LambekSpec.PackDecl) (a : LambekSpec.PackArm) : Prop extends LambekSpec.EntryShape
  payload : ∃ past,
      LambekSpec.PackLogExt past log ∧
        LambekSpec.PayloadSat p h past e.armInst
            (List.map (LambekSpec.ValTy.mapPool e.ref) a.valTypes) e.slotVals ∧
          ∀ (t : LambekSpec.ValTy LambekSpec.PackPool),
            t ∈ a.zeroValWits →
              LambekSpec.ValSat p h past e.armInst (LambekSpec.ValTy.mapPool e.ref t)
                LambekSpec.RawVal.zeroSlot
LambekSpec.ElemSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) : LambekSpec.Loc → Nat → LambekSpec.ElemTy Nat → LambekSpec.WorldPerm → Prop
  | bits {l : LambekSpec.Loc} {off : Nat} {b : LambekSpec.BitsRep} {a : Bool} {bs : List UInt8}
      : h.readBytes l off b.byteSize = some bs → LambekSpec.ElemSat p h log tid frameId l off (LambekSpec.ElemTy.bits b a)
          LambekSpec.WorldPerm.empty
  | data {l off : Nat} {t : LambekSpec.TypeId} {ps : List Nat} {cl : LambekSpec.ContainerLayout}
      {j : Nat} {arm : LambekSpec.ArmLayout} {w : LambekSpec.WorldPerm}
      : p.schema.lookup? t = some cl → ps.length = cl.poolArity → LambekSpec.RawHeap.discArm p.wordWidth h l off cl.disc = some j → LambekSpec.listGet cl.arms j = some arm → LambekSpec.FieldsSat p h log tid frameId l off ps arm.fields w → LambekSpec.ElemSat p h log tid frameId l off (LambekSpec.ElemTy.data t ps) w
  | pack {l : LambekSpec.Loc} {off k : Nat} {e : LambekSpec.PackEntry} {pd : LambekSpec.PackDecl}
      {a : LambekSpec.PackArm} {reps : List LambekSpec.SlotRep} {bs : List UInt8}
      : LambekSpec.listGet log k = some e → LambekSpec.EntrySat p h log e pd a → LambekSpec.StoredDisc reps pd.disc → reps.length = pd.slotCount → LambekSpec.RawHeap.slotBytes p.wordWidth h reps e.slotVals = some bs → h.readBytes l off (reps.length * p.wordWidth.byteWidth) = some bs → LambekSpec.CapListDenote p h log tid frameId e.armInst (e.caps a) e.innerWorld → LambekSpec.ElemSat p h log tid frameId l off (LambekSpec.ElemTy.pack e.pid e.pools reps)
          e.innerWorld
LambekSpec.FieldsSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) :
  LambekSpec.Loc → Nat → List Nat → List LambekSpec.FieldLayout → LambekSpec.WorldPerm → Prop
  | nil {l : LambekSpec.Loc} {off : Nat} {ps : List Nat}
      : LambekSpec.FieldsSat p h log tid frameId l off ps [] LambekSpec.WorldPerm.empty
  | cons {l : LambekSpec.Loc} {off : Nat} {ps : List Nat} {f : LambekSpec.FieldLayout}
      {fs : List LambekSpec.FieldLayout} {u : LambekSpec.ElemTy Nat} {x y w : LambekSpec.WorldPerm}
      : LambekSpec.resolveElem
            (LambekSpec.DeclPool.inst (LambekSpec.poolKey LambekSpec.PoolRef.static) ps) f.ty =
          some u → LambekSpec.ElemSat p h log tid frameId l (off + f.off) u x → LambekSpec.FieldsSat p h log tid frameId l off ps fs y → LambekSpec.PCM.op x y = some w → LambekSpec.FieldsSat p h log tid frameId l off ps (f :: fs) w
LambekSpec.ElemRangeSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) : LambekSpec.ByteRange → LambekSpec.ElemTy Nat → LambekSpec.WorldPerm → Prop
  | nil {l : LambekSpec.Loc} {off : Nat} {u : LambekSpec.ElemTy Nat}
      : LambekSpec.ElemRangeSat p h log tid frameId { loc := l, lo := off, hi := off } u
          LambekSpec.WorldPerm.empty
  | cons {l : LambekSpec.Loc} {off hi : Nat} {u : LambekSpec.ElemTy Nat} {s : Nat}
      {x y w : LambekSpec.WorldPerm}
      : LambekSpec.ElemTy.byteSize? p.wordWidth p.schema u = some s → 0 < s → LambekSpec.ElemSat p h log tid frameId l off u x → LambekSpec.ElemRangeSat p h log tid frameId { loc := l, lo := off + s, hi := hi } u y → LambekSpec.PCM.op x y = some w → LambekSpec.ElemRangeSat p h log tid frameId { loc := l, lo := off, hi := hi } u w
LambekSpec.CapDenote (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) :
  LambekSpec.Inst → LambekSpec.CapTy LambekSpec.PoolRef → LambekSpec.WorldPerm → Prop
  | flat {i : LambekSpec.Inst} {cap : LambekSpec.CapTy LambekSpec.PoolRef}
      {w : LambekSpec.WorldPerm}
      : LambekSpec.denoteFlatCap p.wordWidth i tid frameId cap = some w → LambekSpec.FlatSat p h i cap → LambekSpec.CapDenote p h log tid frameId i cap w
  | copy {i : LambekSpec.Inst} {t : LambekSpec.ElemTy LambekSpec.PoolRef} {c : LambekSpec.CellVar}
      {lo hi : LambekSpec.PosExpr} {r : LambekSpec.ByteRange} {u : LambekSpec.ElemTy Nat}
      {m : LambekSpec.ReadPerm} {w : LambekSpec.WorldPerm}
      : LambekSpec.Span p h i t c lo hi r u → LambekSpec.ElemTy.isCopy p.schema p.packs t = true → r.readWorld i m = some w → LambekSpec.ElemRangeSat p h log tid frameId r u LambekSpec.WorldPerm.empty → LambekSpec.CapDenote p h log tid frameId i
          (LambekSpec.CapTy.mem t c lo hi (LambekSpec.MemPerm.read m)) w
  | own {i : LambekSpec.Inst} {t : LambekSpec.ElemTy LambekSpec.PoolRef} {c : LambekSpec.CellVar}
      {lo hi : LambekSpec.PosExpr} {r : LambekSpec.ByteRange} {u : LambekSpec.ElemTy Nat}
      {inner w : LambekSpec.WorldPerm}
      : LambekSpec.Span p h i t c lo hi r u → LambekSpec.ElemTy.isCopy p.schema p.packs t = false → LambekSpec.ElemRangeSat p h log tid frameId r u inner → LambekSpec.PCM.op (r.world (LambekSpec.Perm.share LambekSpec.PosDyadic.one)) inner = some w → LambekSpec.CapDenote p h log tid frameId i
          (LambekSpec.CapTy.mem t c lo hi
            (LambekSpec.MemPerm.read (LambekSpec.ReadPerm.share LambekSpec.ShareExpr.one)))
          w
  | packCap {i : LambekSpec.Inst} {pid : LambekSpec.PackId} {ps : List LambekSpec.PoolRef}
      {v : LambekSpec.PackVar} {e : LambekSpec.PackEntry} {pd : LambekSpec.PackDecl}
      {a : LambekSpec.PackArm}
      : LambekSpec.LogRef log i pid ps v e → LambekSpec.EntrySat p h log e pd a → pd.isCopy = false → LambekSpec.CapListDenote p h log tid frameId e.armInst (e.caps a) e.innerWorld → LambekSpec.CapDenote p h log tid frameId i (LambekSpec.CapTy.packCap pid ps v) e.innerWorld
LambekSpec.CapListDenote (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) :
  LambekSpec.Inst → List (LambekSpec.CapTy LambekSpec.PoolRef) → LambekSpec.WorldPerm → Prop
  | nil {i : LambekSpec.Inst}
      : LambekSpec.CapListDenote p h log tid frameId i [] LambekSpec.WorldPerm.empty
  | cons {i : LambekSpec.Inst} {c : LambekSpec.CapTy LambekSpec.PoolRef}
      {cs : List (LambekSpec.CapTy LambekSpec.PoolRef)} {x y w : LambekSpec.WorldPerm}
      : LambekSpec.CapDenote p h log tid frameId i c x → LambekSpec.CapListDenote p h log tid frameId i cs y → LambekSpec.PCM.op x y = some w → LambekSpec.CapListDenote p h log tid frameId i (c :: cs) w
LambekSpec.PackLogWf (p : LambekSpec.Prog) : LambekSpec.PackLog → Prop
  | nil : LambekSpec.PackLogWf p []
  | append {l : LambekSpec.PackLog} {e : LambekSpec.PackEntry} {pd : LambekSpec.PackDecl}
      {a : LambekSpec.PackArm} {h : LambekSpec.RawHeap} {tid frameId : Nat}
      : LambekSpec.PackLogWf p l → LambekSpec.EntrySat p h l e pd a → LambekSpec.CapListDenote p h l tid frameId e.armInst (e.caps a) e.innerWorld → LambekSpec.PackLogWf p (l ++ [e])
LambekSpec.HeapSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (w : LambekSpec.WorldPerm) : Prop
  geometry : LambekSpec.RawHeap.wellFormed p.wordWidth h = true
  statics : h.staticsOk p = true
  slots : ∀ (l off : Nat),
      LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.slot l off) ≠ LambekSpec.Perm.empty →
        h.ownsByte l off (LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.slot l off))
  bases : ∀ (l : Nat),
      LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.baseOwn l) ≠ LambekSpec.Perm.empty →
        ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ b.isStatic = false ∧ b.isStack = false
  stacks : ∀ (l : Nat),
      LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.stackFrame l) ≠ LambekSpec.Perm.empty →
        ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ b.isStack = true
  tickets : ∀ (r l off : Nat),
      LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.reclaim r l off) ≠ LambekSpec.Perm.empty →
        h.ownsByte l off (LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.reclaim r l off))
  featImm : ∀ (f : LambekSpec.IsaFeat),
      LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.feat f) = LambekSpec.Perm.empty ∨
        LambekSpec.SortedFinMap.lookup w (LambekSpec.Key.feat f) = LambekSpec.Perm.imm
LambekSpec.StateWf (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
  (tid frameId : Nat) (i : LambekSpec.Inst) (regs : LambekSpec.RegEnv) (vals : LambekSpec.ValPorts)
  (caps : LambekSpec.CapPorts) (w : LambekSpec.WorldPerm) : Prop
  heap : LambekSpec.HeapSat p h w
  history : LambekSpec.PackLogWf p log
  values : ∀ (r : LambekSpec.VReg) (t : LambekSpec.ValTy LambekSpec.PoolRef),
      (r, t) ∈ vals →
        ∃ x, LambekSpec.SortedMap.find? regs r = some x ∧ LambekSpec.ValSat p h log i t x
  resources : LambekSpec.CapListDenote p h log tid frameId i (List.map Prod.snd caps) w
LambekSpec.PackLogExt (l₁ l₂ : LambekSpec.PackLog) : Prop
LambekSpec.ByteRange.live (r : LambekSpec.ByteRange) (h : LambekSpec.RawHeap) : Prop
LambekSpec.ByteRange.aligned (r : LambekSpec.ByteRange) (h : LambekSpec.RawHeap) (a : Nat) : Prop
LambekSpec.Span (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (i : LambekSpec.Inst)
    (t : LambekSpec.ElemTy LambekSpec.PoolRef) (c : LambekSpec.CellVar) (lo hi : LambekSpec.PosExpr)
    (r : LambekSpec.ByteRange) (u : LambekSpec.ElemTy Nat) : Prop
LambekSpec.LogRef (log : LambekSpec.PackLog) (i : LambekSpec.Inst) (pid : LambekSpec.PackId)
    (ps : List LambekSpec.PoolRef) (v : LambekSpec.PackVar) (e : LambekSpec.PackEntry) : Prop
LambekSpec.ValSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (log : LambekSpec.PackLog)
    (i : LambekSpec.Inst) : LambekSpec.ValTy LambekSpec.PoolRef → LambekSpec.RawVal → Prop
LambekSpec.PackEntry.discOk (e : LambekSpec.PackEntry) : LambekSpec.PackDisc → Prop
LambekSpec.StoredDisc (reps : List LambekSpec.SlotRep) : LambekSpec.PackDisc → Prop
LambekSpec.FlatSat (p : LambekSpec.Prog) (h : LambekSpec.RawHeap) (i : LambekSpec.Inst) :
    LambekSpec.CapTy LambekSpec.PoolRef → Prop
LambekSpec.RawHeap.ownsByte (h : LambekSpec.RawHeap) (l off : Nat) (m : LambekSpec.Perm) : Prop
LambekSpec.StaticMap : Type := List (Nat × LambekSpec.Loc)
LambekSpec.RegEnv : Type := LambekSpec.SortedMap LambekSpec.VReg LambekSpec.RawVal
LambekSpec.RawHeap.getBlock (h : LambekSpec.RawHeap) (l : LambekSpec.Loc) :
    Option LambekSpec.AllocBlock
LambekSpec.RawHeap.readBytes (h : LambekSpec.RawHeap) (l : LambekSpec.Loc) (off n : Nat) :
    Option (List UInt8)
LambekSpec.RawHeap.writeBytes (h : LambekSpec.RawHeap) (l : LambekSpec.Loc) (off : Nat)
    (xs : List UInt8) : Option LambekSpec.RawHeap
LambekSpec.RawHeap.freeBlock (h : LambekSpec.RawHeap) (l : LambekSpec.Loc) :
    Option LambekSpec.RawHeap
LambekSpec.RawHeap.allocBlock (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap)
    (addr size align : Nat) (stack : Bool := false) : Option (LambekSpec.Loc × LambekSpec.RawHeap)
LambekSpec.RawHeap.ptrWord (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap) (l : LambekSpec.Loc)
    (off : Nat) : Option UInt64
LambekSpec.RawHeap.wellFormed (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap) : Bool
LambekSpec.RawHeap.staticsOk (h : LambekSpec.RawHeap) (p : LambekSpec.Prog) : Bool
LambekSpec.RawHeap.initStaticHeap (p : LambekSpec.Prog)
    (code : List (LambekSpec.FuncId × LambekSpec.PhysAddr) := [])
    (start : LambekSpec.PhysAddr := 4096) : Option LambekSpec.RawHeap
LambekSpec.PackLog : Type := List LambekSpec.PackEntry
LambekSpec.slotRange (ℓ lo hi : Nat) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.poolKey : LambekSpec.PoolRef → Nat
LambekSpec.Inst.poolId (i : LambekSpec.Inst) (p : LambekSpec.PoolRef) : Option Nat
LambekSpec.Inst.readMode (i : LambekSpec.Inst) : LambekSpec.ReadPerm → Option LambekSpec.Perm
LambekSpec.Inst.flatMode (i : LambekSpec.Inst) : LambekSpec.MemPerm → Option LambekSpec.Perm
LambekSpec.Inst.byteRange (i : LambekSpec.Inst) (c : LambekSpec.CellVar)
    (lo hi : LambekSpec.PosExpr) : Option LambekSpec.ByteRange
LambekSpec.ByteRange.world (r : LambekSpec.ByteRange) (p : LambekSpec.Perm) : LambekSpec.WorldPerm
LambekSpec.AtomicTy.byteWidth {P : Type} (ww : LambekSpec.WordWidth) : LambekSpec.AtomicTy P → Nat
LambekSpec.denoteFlatCap (ww : LambekSpec.WordWidth) (inst : LambekSpec.Inst) (tid frameId : Nat) :
    LambekSpec.CapTy LambekSpec.PoolRef → Option LambekSpec.WorldPerm
LambekSpec.PackEntry.ref (e : LambekSpec.PackEntry) : LambekSpec.PackPool → LambekSpec.PoolRef
LambekSpec.PackEntry.armInst (e : LambekSpec.PackEntry) : LambekSpec.Inst
LambekSpec.PackEntry.caps (e : LambekSpec.PackEntry) (arm : LambekSpec.PackArm) :
    List (LambekSpec.CapTy LambekSpec.PoolRef)
LambekSpec.resolveElem {P : Type} (f : P → Option Nat) :
    LambekSpec.ElemTy P → Option (LambekSpec.ElemTy Nat)
LambekSpec.RawHeap.slotWord (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap) :
    LambekSpec.SlotRep → LambekSpec.RawVal → Option UInt64
LambekSpec.RawHeap.slotBytes (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap) :
    List LambekSpec.SlotRep → List LambekSpec.RawVal → Option (List UInt8)
LambekSpec.RawHeap.discArm (ww : LambekSpec.WordWidth) (h : LambekSpec.RawHeap) (l off : Nat) :
    LambekSpec.DiscSpec → Option Nat
LambekSpec.RawHeap.readBytes_writeBytes {h g : LambekSpec.RawHeap} {l off : Nat} {xs : List UInt8}
    (hw : h.writeBytes l off xs = some g) : g.readBytes l off xs.length = some xs
LambekSpec.RawHeap.static_preserved {h g : LambekSpec.RawHeap} {l k off : Nat} {xs : List UInt8}
    {b : LambekSpec.AllocBlock} (hb : h.getBlock k = some b) (hs : b.isStatic = true)
    (step : h.writeBytes l off xs = some g ∨ h.freeBlock l = some g) : g.getBlock k = some b
LambekSpec.RawHeap.alloc_fresh {ww : LambekSpec.WordWidth} {h g : LambekSpec.RawHeap}
    {addr size align l : Nat} {stack : Bool}
    (ha : LambekSpec.RawHeap.allocBlock ww h addr size align stack = some (l, g)) :
    h.getBlock l = none ∧
      l = h.nextLoc ∧
        g.nextLoc = l + 1 ∧
          g.getBlock l =
            some
              { loc := l, baseAddr := addr, size := size, align := align,
                bytes := List.replicate size none, isStatic := false, isStack := stack,
                alive := true }
LambekSpec.RawHeap.alloc_preserves {ww : LambekSpec.WordWidth} {h g : LambekSpec.RawHeap}
    {addr size align l k : Nat} {stack : Bool} {b : LambekSpec.AllocBlock}
    (ha : LambekSpec.RawHeap.allocBlock ww h addr size align stack = some (l, g))
    (hb : h.getBlock k = some b) : g.getBlock k = some b
LambekSpec.packLogExt_refl (l : LambekSpec.PackLog) : LambekSpec.PackLogExt l l
LambekSpec.packLogExt_trans {l m n : LambekSpec.PackLog} (a : LambekSpec.PackLogExt l m)
    (b : LambekSpec.PackLogExt m n) : LambekSpec.PackLogExt l n
LambekSpec.packLogExt_append (l suffix : LambekSpec.PackLog) : LambekSpec.PackLogExt l (l ++ suffix)
LambekSpec.PackLogExt.lookup {l m : LambekSpec.PackLog} (ext : LambekSpec.PackLogExt l m) {k : Nat}
    {e : LambekSpec.PackEntry} (a : LambekSpec.listGet l k = some e) : LambekSpec.listGet m k = some e
LambekSpec.StepWorld.refl (w : LambekSpec.WorldPerm) (l : LambekSpec.PackLog) :
    LambekSpec.StepWorld w l w l
LambekSpec.StepWorld.trans {w x y : LambekSpec.WorldPerm} {l m n : LambekSpec.PackLog}
    (a : LambekSpec.StepWorld w l x m) (b : LambekSpec.StepWorld x m y n) :
    LambekSpec.StepWorld w l y n
LambekSpec.stackTop_disjoint_frame {tid f g : Nat} (ne : f ≠ g) :
    LambekSpec.PCM.Compat (LambekSpec.WorldPerm.stackTopPerm tid f)
      (LambekSpec.WorldPerm.stackTopPerm tid g)
LambekSpec.ByteRange.share_join (r : LambekSpec.ByteRange) {p q d : LambekSpec.PosDyadic}
    (sum : p.add? q = some d) :
    LambekSpec.PCM.op (r.world (LambekSpec.Perm.share p)) (r.world (LambekSpec.Perm.share q)) =
      some (r.world (LambekSpec.Perm.share d))
LambekSpec.LogRef.mono_log {l m : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {pid : LambekSpec.PackId} {ps : List LambekSpec.PoolRef} {v : LambekSpec.PackVar}
    {e : LambekSpec.PackEntry} (a : LambekSpec.LogRef l i pid ps v e)
    (ext : LambekSpec.PackLogExt l m) : LambekSpec.LogRef m i pid ps v e
LambekSpec.EntrySat.mono_log {p : LambekSpec.Prog} {h : LambekSpec.RawHeap}
    {l m : LambekSpec.PackLog} {e : LambekSpec.PackEntry} {pd : LambekSpec.PackDecl}
    {a : LambekSpec.PackArm} (sat : LambekSpec.EntrySat p h l e pd a)
    (ext : LambekSpec.PackLogExt l m) : LambekSpec.EntrySat p h m e pd a
LambekSpec.CapDenote.mono_log {p : LambekSpec.Prog} {h : LambekSpec.RawHeap}
    {l m : LambekSpec.PackLog} {tid frameId : Nat} {i : LambekSpec.Inst}
    {cap : LambekSpec.CapTy LambekSpec.PoolRef} {w : LambekSpec.WorldPerm}
    (a : LambekSpec.CapDenote p h l tid frameId i cap w) (ext : LambekSpec.PackLogExt l m) :
    LambekSpec.CapDenote p h m tid frameId i cap w
LambekSpec.CapListDenote.mono_log {p : LambekSpec.Prog} {h : LambekSpec.RawHeap}
    {l m : LambekSpec.PackLog} {tid frameId : Nat} {i : LambekSpec.Inst}
    {cs : List (LambekSpec.CapTy LambekSpec.PoolRef)} {w : LambekSpec.WorldPerm}
    (a : LambekSpec.CapListDenote p h l tid frameId i cs w) (ext : LambekSpec.PackLogExt l m) :
    LambekSpec.CapListDenote p h m tid frameId i cs w
LambekSpec.poolCap_share_split {p : LambekSpec.Prog} {h : LambekSpec.RawHeap}
    {l : LambekSpec.PackLog} {tid frameId : Nat} {i : LambekSpec.Inst} {r : LambekSpec.PoolVar}
    {mode : LambekSpec.PoolMode} {w : LambekSpec.WorldPerm} {s a b : LambekSpec.ShareExpr}
    {d x y : LambekSpec.PosDyadic}
    (cap :
      LambekSpec.CapDenote p h l tid frameId i
        (LambekSpec.CapTy.poolCap (LambekSpec.PoolRef.var r) (LambekSpec.ReadPerm.share s) mode) w)
    (hs : i.evalShare s = some d) (ha : i.evalShare a = some x) (hb : i.evalShare b = some y)
    (sum : x.add? y = some d) :
    ∃ left right,
      LambekSpec.CapDenote p h l tid frameId i
          (LambekSpec.CapTy.poolCap (LambekSpec.PoolRef.var r) (LambekSpec.ReadPerm.share a) mode)
          left ∧
        LambekSpec.CapDenote p h l tid frameId i
            (LambekSpec.CapTy.poolCap (LambekSpec.PoolRef.var r) (LambekSpec.ReadPerm.share b) mode)
            right ∧
          LambekSpec.PCM.op left right = some w
LambekSpec.StateWf.initStatics {p : LambekSpec.Prog} {h : LambekSpec.RawHeap}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    (init : LambekSpec.RawHeap.initStaticHeap p code start = some h) :
    LambekSpec.StateWf p h [] 0 0 { } LambekSpec.SortedMap.empty [] [] LambekSpec.WorldPerm.empty
```
<!-- LeanOverview END LambekSpec.PackSemantics -->

</details>



<details>
<summary><code>LambekSpec.CodecBin</code></summary>

<!-- LeanOverview BEGIN LambekSpec.CodecBin -->
```text
LambekSpec.CodecBin.encodeProgList (p : LambekSpec.Prog) : LambekSpec.CodecBin.Bytes
LambekSpec.CodecBin.decodeProgList (bs : LambekSpec.CodecBin.Bytes) : Except String LambekSpec.Prog
LambekSpec.CodecBin.encodeProg (p : LambekSpec.Prog) : ByteArray
LambekSpec.CodecBin.decodeProg (bs : ByteArray) : Except String LambekSpec.Prog
```
<!-- LeanOverview END LambekSpec.CodecBin -->

</details>

<details>
<summary><code>LambekSpec.CodecBinProof</code></summary>

<!-- LeanOverview BEGIN LambekSpec.CodecBinProof -->
```text
LambekSpec.CodecBin.getVarNat_putVarNat (n : Nat) (ts : LambekSpec.CodecBin.Bytes) :
    LambekSpec.CodecBin.getVarNat (LambekSpec.CodecBin.putVarNat n ts) = some (n, ts)
LambekSpec.CodecBin.putVarNat_getVarNat {bs ts : LambekSpec.CodecBin.Bytes} {n : Nat}
    (h : LambekSpec.CodecBin.getVarNat bs = some (n, ts)) : LambekSpec.CodecBin.putVarNat n ts = bs
LambekSpec.CodecBin.decodeProgList_encodeProgList (p : LambekSpec.Prog) :
    LambekSpec.CodecBin.decodeProgList (LambekSpec.CodecBin.encodeProgList p) = Except.ok p
LambekSpec.CodecBin.encodeProgList_decodeProgList {bs : LambekSpec.CodecBin.Bytes}
    {p : LambekSpec.Prog} (h : LambekSpec.CodecBin.decodeProgList bs = Except.ok p) :
    LambekSpec.CodecBin.encodeProgList p = bs
LambekSpec.CodecBin.encodeProgList_injective {p q : LambekSpec.Prog}
    (h : LambekSpec.CodecBin.encodeProgList p = LambekSpec.CodecBin.encodeProgList q) : p = q
LambekSpec.CodecBin.decodeProg_encodeProg (p : LambekSpec.Prog) :
    LambekSpec.CodecBin.decodeProg (LambekSpec.CodecBin.encodeProg p) = Except.ok p
LambekSpec.CodecBin.encodeProg_decodeProg {bs : ByteArray} {p : LambekSpec.Prog}
    (h : LambekSpec.CodecBin.decodeProg bs = Except.ok p) : LambekSpec.CodecBin.encodeProg p = bs
```
<!-- LeanOverview END LambekSpec.CodecBinProof -->

</details>

### 7.2 Concurrent soundness, determinism, and placement independence

<details>
<summary><code>LambekSpec.Soundness</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Soundness -->
```text
LambekSpec.conc_sound_no_stuck {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {s₀ : LambekSpec.ConcState} {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle}
    {limit : Nat} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (init : LambekSpec.initConcState p args code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s₀.heap.raw log i w0 w)
    (hext : LambekSpec.ExternContract p types ext) (cs : List LambekSpec.SchedChoice)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      LambekSpec.ConcStateWf p types u ∧
        u.status ≠ LambekSpec.ConcStatus.stuck ∧
          ∀ (c : LambekSpec.SchedChoice),
            LambekSpec.AdmissibleChoice p u c →
              LambekSpec.stepConc p types mmio ext limit u c ≠ LambekSpec.StepResult.stuck
LambekSpec.conc_sound_no_stuck_closed {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {s₀ : LambekSpec.ConcState} {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle}
    {limit : Nat} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (init : LambekSpec.initConcState p args code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s₀.heap.raw log i w0 w) (closed : p.hasExtern = false)
    (cs : List LambekSpec.SchedChoice)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      LambekSpec.ConcStateWf p types u ∧
        u.status ≠ LambekSpec.ConcStatus.stuck ∧
          ∀ (c : LambekSpec.SchedChoice),
            LambekSpec.AdmissibleChoice p u c →
              LambekSpec.stepConc p types mmio ext limit u c ≠ LambekSpec.StepResult.stuck
LambekSpec.conc_sound_no_stuck_nullary {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {s₀ : LambekSpec.ConcState} {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle}
    {limit : Nat} {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)}
    {start : LambekSpec.PhysAddr} {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (closed : p.hasExtern = false) (cs : List LambekSpec.SchedChoice)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      LambekSpec.ConcStateWf p types u ∧
        u.status ≠ LambekSpec.ConcStatus.stuck ∧
          ∀ (c : LambekSpec.SchedChoice),
            LambekSpec.AdmissibleChoice p u c →
              LambekSpec.stepConc p types mmio ext limit u c ≠ LambekSpec.StepResult.stuck
```
<!-- LeanOverview END LambekSpec.Soundness -->

</details>

<details>
<summary><code>LambekSpec.SoundnessProgress</code></summary>

<!-- LeanOverview BEGIN LambekSpec.SoundnessProgress -->
```text
LambekSpec.ScheduleAddrFits (p : LambekSpec.Prog) (types : LambekSpec.ProgTypes)
    (mmio : LambekSpec.MmioOracle) (ext : LambekSpec.ExternOracle) (limit : Nat)
    (s : LambekSpec.ConcState) (cs : List LambekSpec.SchedChoice) : Prop
LambekSpec.conc_sound_no_stuck_sync {p : LambekSpec.Prog} {f : LambekSpec.Func}
    {s₀ : LambekSpec.ConcState} {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)}
    {start : LambekSpec.PhysAddr} {types : LambekSpec.ProgTypes} {mmio : LambekSpec.MmioOracle}
    {ext : LambekSpec.ExternOracle} {limit : Nat} {cs : List LambekSpec.SchedChoice}
    (ok : LambekSpec.verifyProg p = Except.ok ()) (col : LambekSpec.collectProgTypes p = some types)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (closed : p.hasExtern = false)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      LambekSpec.ConcStateWf p types u ∧
        u.status ≠ LambekSpec.ConcStatus.stuck ∧
          ∀ (c : LambekSpec.SchedChoice),
            LambekSpec.AdmissibleChoice p u c →
              LambekSpec.stepConc p types mmio ext limit u c ≠ LambekSpec.StepResult.stuck
LambekSpec.conc_trap_free {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p args code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : LambekSpec.ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ (pre : List LambekSpec.SchedChoice) (c : LambekSpec.SchedChoice)
        (tail : List LambekSpec.SchedChoice),
        cs = pre ++ c :: tail →
          have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
          u.status = LambekSpec.ConcStatus.running →
            ∃ s' ev,
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                LambekSpec.CleanStep s' ev) ∧
      (LambekSpec.runSteps p types mmio ext limit s₀ cs).status ≠ LambekSpec.ConcStatus.trapped
LambekSpec.conc_trap_free_nullary {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : LambekSpec.ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ (pre : List LambekSpec.SchedChoice) (c : LambekSpec.SchedChoice)
        (tail : List LambekSpec.SchedChoice),
        cs = pre ++ c :: tail →
          have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
          u.status = LambekSpec.ConcStatus.running →
            ∃ s' ev,
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                LambekSpec.CleanStep s' ev) ∧
      (LambekSpec.runSteps p types mmio ext limit s₀ cs).status ≠ LambekSpec.ConcStatus.trapped
LambekSpec.conc_trap_free_sync {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : LambekSpec.ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ (pre : List LambekSpec.SchedChoice) (c : LambekSpec.SchedChoice)
        (tail : List LambekSpec.SchedChoice),
        cs = pre ++ c :: tail →
          have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
          u.status = LambekSpec.ConcStatus.running →
            ∃ s' ev,
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                LambekSpec.CleanStep s' ev) ∧
      (LambekSpec.runSteps p types mmio ext limit s₀ cs).status ≠ LambekSpec.ConcStatus.trapped
LambekSpec.conc_progress {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p args code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      u.status = LambekSpec.ConcStatus.running →
        (∀ (tid : Nat),
            LambekSpec.AdmissibleChoice p u { tid := tid } →
              LambekSpec.StepAddrFits p.wordWidth u { tid := tid }) →
          ∃ c s' ev,
            LambekSpec.AdmissibleChoice p u c ∧
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                s'.status ≠ LambekSpec.ConcStatus.trapped ∧
                  ev.action ≠ LambekSpec.ConcAction.trap ∧
                    ev.action ≠ LambekSpec.ConcAction.stackOverflow
LambekSpec.conc_progress_nullary {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      u.status = LambekSpec.ConcStatus.running →
        (∀ (tid : Nat),
            LambekSpec.AdmissibleChoice p u { tid := tid } →
              LambekSpec.StepAddrFits p.wordWidth u { tid := tid }) →
          ∃ c s' ev,
            LambekSpec.AdmissibleChoice p u c ∧
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                s'.status ≠ LambekSpec.ConcStatus.trapped ∧
                  ev.action ≠ LambekSpec.ConcAction.trap ∧
                    ev.action ≠ LambekSpec.ConcAction.stackOverflow
LambekSpec.conc_progress_sync {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (safe : LambekSpec.Prog.noTrapAt limit p = true) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs)
    (pre tail : List LambekSpec.SchedChoice) :
    cs = pre ++ tail →
      have u := LambekSpec.runSteps p types mmio ext limit s₀ pre;
      u.status = LambekSpec.ConcStatus.running →
        (∀ (tid : Nat),
            LambekSpec.AdmissibleChoice p u { tid := tid } →
              LambekSpec.StepAddrFits p.wordWidth u { tid := tid }) →
          ∃ c s' ev,
            LambekSpec.AdmissibleChoice p u c ∧
              LambekSpec.stepConc p types mmio ext limit u c = LambekSpec.StepResult.ok s' ev ∧
                s'.status ≠ LambekSpec.ConcStatus.trapped ∧
                  ev.action ≠ LambekSpec.ConcAction.trap ∧
                    ev.action ≠ LambekSpec.ConcAction.stackOverflow
```
<!-- LeanOverview END LambekSpec.SoundnessProgress -->

</details>

<details>
<summary><code>LambekSpec.SoundnessDRF</code></summary>

<!-- LeanOverview BEGIN LambekSpec.SoundnessDRF -->
```text
LambekSpec.runTrace (p : LambekSpec.Prog) (types : LambekSpec.ProgTypes)
    (mmio : LambekSpec.MmioOracle) (ext : LambekSpec.ExternOracle) (limit : Nat)
    (s : LambekSpec.ConcState) : List LambekSpec.SchedChoice → List LambekSpec.Conc.TraceEvent
LambekSpec.conc_typed_drf {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {s₀ : LambekSpec.ConcState} {cs : List LambekSpec.SchedChoice} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p args code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs) :
    LambekSpec.Conc.TraceDRF (LambekSpec.runTrace p types mmio ext limit s₀ cs)
LambekSpec.conc_typed_drf_nullary {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {cs : List LambekSpec.SchedChoice} {s₀ : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs) :
    LambekSpec.Conc.TraceDRF (LambekSpec.runTrace p types mmio ext limit s₀ cs)
LambekSpec.conc_typed_drf_sync {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle} {limit : Nat}
    {cs : List LambekSpec.SchedChoice} {s₀ : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} (ok : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (closed : p.hasExtern = false)
    (init : LambekSpec.initConcState p [] code start = some s₀)
    (addr : LambekSpec.CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (sched : LambekSpec.AdmissibleSchedule p types mmio ext limit s₀ cs) :
    LambekSpec.Conc.TraceDRF (LambekSpec.runTrace p types mmio ext limit s₀ cs)
```
<!-- LeanOverview END LambekSpec.SoundnessDRF -->

</details>

<details>
<summary><code>LambekSpec.ConcSoloCollapse</code></summary>

<!-- LeanOverview BEGIN LambekSpec.ConcSoloCollapse -->
```text
LambekSpec.conc_solo_collapse {p : LambekSpec.Prog} {ct : LambekSpec.ProgTypes}
    {rt : LambekSpec.RawProgTypes} {s : LambekSpec.ConcState} {r : LambekSpec.RawState}
    (solo : LambekSpec.Solo.Program p) (hc : LambekSpec.collectProgTypes p = some ct)
    (hr : LambekSpec.RawProgTypes.build p = some rt) {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    (ic : LambekSpec.initConcState p args code start = some s)
    (ir : LambekSpec.initRawState p args code start = some r) (mm : LambekSpec.MmioOracle) (lim : Nat)
    (o : LambekSpec.RawOutcome) :
    (∃ cs,
        (∀ (c : LambekSpec.SchedChoice), c ∈ cs → c.tid = 0) ∧
          (LambekSpec.runSteps p ct mm LambekSpec.noExtern lim s cs).outcome = some o.toConc) ↔
      ∃ cs, (LambekSpec.runRaw p rt mm LambekSpec.noRawExtern lim cs r).outcome? = some o
```
<!-- LeanOverview END LambekSpec.ConcSoloCollapse -->

</details>

<details>
<summary><code>LambekSpec.SoundnessPlacement</code></summary>

<!-- LeanOverview BEGIN LambekSpec.SoundnessPlacement -->
```text
LambekSpec.placement_independent {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {f : LambekSpec.Func} {s t : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start₁ start₂ : LambekSpec.PhysAddr}
    {cs ds : List LambekSpec.SchedChoice} {mmio : LambekSpec.MmioOracle}
    {ext : LambekSpec.ExternOracle} {limit : Nat} (verified : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : LambekSpec.initConcState p [] code start₁ = some s)
    (right : LambekSpec.initConcState p [] code start₂ = some t)
    (codeOk : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp :
      LambekSpec.Placement.Along p types mmio ext limit (LambekSpec.AllocCompat p.wordWidth) s t cs
        ds) :
    have a := LambekSpec.runSteps p types mmio ext limit s cs;
    have b := LambekSpec.runSteps p types mmio ext limit t ds;
    LambekSpec.PlacementSim p a b ∧ a.outcome = b.outcome
LambekSpec.placement_independent_sync {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {f : LambekSpec.Func} {s t : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start₁ start₂ : LambekSpec.PhysAddr}
    {cs ds : List LambekSpec.SchedChoice} {mmio : LambekSpec.MmioOracle}
    {ext : LambekSpec.ExternOracle} {limit : Nat} (verified : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (vals : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : LambekSpec.initConcState p [] code start₁ = some s)
    (right : LambekSpec.initConcState p [] code start₂ = some t)
    (codeOk : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp :
      LambekSpec.Placement.Along p types mmio ext limit (LambekSpec.AllocCompat p.wordWidth) s t cs
        ds) :
    have a := LambekSpec.runSteps p types mmio ext limit s cs;
    have b := LambekSpec.runSteps p types mmio ext limit t ds;
    LambekSpec.PlacementSim p a b ∧ a.outcome = b.outcome
LambekSpec.placement_independent_outcomes {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {f : LambekSpec.Func} {s t : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start₁ start₂ : LambekSpec.PhysAddr}
    {cs ds : List LambekSpec.SchedChoice} {mmio : LambekSpec.MmioOracle}
    {ext : LambekSpec.ExternOracle} {limit : Nat} (verified : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : LambekSpec.initConcState p [] code start₁ = some s)
    (right : LambekSpec.initConcState p [] code start₂ = some t)
    (codeOk : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp :
      LambekSpec.Placement.Along p types mmio ext limit (LambekSpec.AllocCompat p.wordWidth) s t cs
        ds) :
    LambekSpec.OutcomesEquiv
      (fun o ↦ (LambekSpec.runSteps p types mmio ext limit s cs).outcome = some o) fun o ↦
      (LambekSpec.runSteps p types mmio ext limit t ds).outcome = some o
LambekSpec.placement_independent_sync_outcomes {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {f : LambekSpec.Func} {s t : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start₁ start₂ : LambekSpec.PhysAddr}
    {cs ds : List LambekSpec.SchedChoice} {mmio : LambekSpec.MmioOracle}
    {ext : LambekSpec.ExternOracle} {limit : Nat} (verified : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = { }) (vals : f.paramVals = [])
    (caps : f.paramCaps = [(0, LambekSpec.CapTy.effect LambekSpec.EffectKind.sync)])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : LambekSpec.initConcState p [] code start₁ = some s)
    (right : LambekSpec.initConcState p [] code start₂ = some t)
    (codeOk : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp :
      LambekSpec.Placement.Along p types mmio ext limit (LambekSpec.AllocCompat p.wordWidth) s t cs
        ds) :
    LambekSpec.OutcomesEquiv
      (fun o ↦ (LambekSpec.runSteps p types mmio ext limit s cs).outcome = some o) fun o ↦
      (LambekSpec.runSteps p types mmio ext limit t ds).outcome = some o
```
<!-- LeanOverview END LambekSpec.SoundnessPlacement -->

</details>

<details>
<summary><code>LambekSpec.SoundnessDet</code></summary>

<!-- LeanOverview BEGIN LambekSpec.SoundnessDet -->
```text
LambekSpec.DetSpace (p : LambekSpec.Prog) (types : LambekSpec.ProgTypes) (limit : Nat)
    (s : LambekSpec.ConcState) : Prop
LambekSpec.DetSchedule (p : LambekSpec.Prog) (types : LambekSpec.ProgTypes) (limit : Nat)
    (s : LambekSpec.ConcState) (cs : List LambekSpec.SchedChoice) : Prop
LambekSpec.par_drf_deterministic_verified {p : LambekSpec.Prog} {types : LambekSpec.ProgTypes}
    {limit : Nat} {f : LambekSpec.Func} {s : LambekSpec.ConcState}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {cs ds : List LambekSpec.SchedChoice} {o₁ o₂ : LambekSpec.ConcOutcome}
    (closed : LambekSpec.DetClosed p limit) (collected : LambekSpec.collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f) (quant : f.quant = { })
    (init : LambekSpec.initConcState p [] code start = some s)
    (addr : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (space : LambekSpec.DetSpace p types limit s) (sched₁ : LambekSpec.DetSchedule p types limit s cs)
    (sched₂ : LambekSpec.DetSchedule p types limit s ds)
    (out₁ :
      (LambekSpec.runSteps p types LambekSpec.zeroMmio LambekSpec.noExtern limit s cs).outcome =
        some o₁)
    (out₂ :
      (LambekSpec.runSteps p types LambekSpec.zeroMmio LambekSpec.noExtern limit s ds).outcome =
        some o₂) :
    LambekSpec.Conc.NamingEquiv o₁ o₂
LambekSpec.Det.Fork.verified :
    ∃ types s o₁ o₂,
      LambekSpec.collectProgTypes LambekSpec.Det.forkJoin = some types ∧
        LambekSpec.initConcState LambekSpec.Det.forkJoin [] [(0, 8), (1, 16)] = some s ∧
          LambekSpec.DetRunWf LambekSpec.Det.forkJoin types 1 s
              LambekSpec.Det.Fork.parentFirstSchedule ∧
            LambekSpec.DetRunWf LambekSpec.Det.forkJoin types 1 s
                LambekSpec.Det.Fork.childFirstSchedule ∧
              (LambekSpec.runSteps LambekSpec.Det.forkJoin types LambekSpec.zeroMmio
                      LambekSpec.noExtern 1 s LambekSpec.Det.Fork.parentFirstSchedule).outcome =
                  some o₁ ∧
                (LambekSpec.runSteps LambekSpec.Det.forkJoin types LambekSpec.zeroMmio
                        LambekSpec.noExtern 1 s LambekSpec.Det.Fork.childFirstSchedule).outcome =
                    some o₂ ∧
                  LambekSpec.Conc.NamingEquiv o₁ o₂
```
<!-- LeanOverview END LambekSpec.SoundnessDet -->

</details>

### 7.3 Certified metadata, optimization passes, and proof certificates

<details>
<summary><code>LambekSpec.RichFacts</code></summary>

<!-- LeanOverview BEGIN LambekSpec.RichFacts -->
```text
LambekSpec.RichFacts.PtrAliasClass : Type
  | exclusiveCell (c : LambekSpec.CellVar) : LambekSpec.RichFacts.PtrAliasClass
  | sharedCell (c : LambekSpec.CellVar) : LambekSpec.RichFacts.PtrAliasClass
  | staticPool : LambekSpec.RichFacts.PtrAliasClass
  | dynamicPool (r : LambekSpec.PoolVar) (mode : Option LambekSpec.PoolMode)
      : LambekSpec.RichFacts.PtrAliasClass
LambekSpec.RichFacts.PoolImmutKind : Type
  | staticEternal : LambekSpec.RichFacts.PoolImmutKind
  | reversibleRo (sync : Bool) : LambekSpec.RichFacts.PoolImmutKind
  | mutableRw : LambekSpec.RichFacts.PoolImmutKind
LambekSpec.RichFacts.extractProgFacts (p : LambekSpec.Prog) : Option LambekSpec.RichFacts.ProgFacts
LambekSpec.RichFacts.extractProgFacts_some_of_verifyProg {p : LambekSpec.Prog}
    (ok : LambekSpec.verifyProg p = Except.ok ()) :
    ∃ pf, LambekSpec.RichFacts.extractProgFacts p = some pf
LambekSpec.RichFacts.solo_iff {p : LambekSpec.Prog} {pf : LambekSpec.RichFacts.ProgFacts}
    (run : LambekSpec.RichFacts.extractProgFacts p = some pf) :
    pf.solo = true ↔ p.usesThreads = false ∧ p.usesAtomics = false
LambekSpec.RichFacts.noAddrObs_iff {p : LambekSpec.Prog} {pf : LambekSpec.RichFacts.ProgFacts}
    (run : LambekSpec.RichFacts.extractProgFacts p = some pf) :
    pf.noAddrObs = true ↔ p.usesAddrObs = false
LambekSpec.RichFacts.noaliasParams_exclusive {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {i : Nat}
    (m : i ∈ (LambekSpec.RichFacts.funcFacts env f ft).noaliasParams) :
    LambekSpec.RichFacts.ExclusiveAt env.packs (List.length env.packs) (List.map Prod.snd f.paramVals)
      (List.map Prod.snd f.paramCaps) i
LambekSpec.RichFacts.noaliasParams_disjoint {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {ts : LambekSpec.ProgTypes} {h : LambekSpec.ViewHeap}
    {log : LambekSpec.PackLog} {pools : LambekSpec.PoolTable} {atoms : LambekSpec.AtomicTable}
    {tid frame fid : Nat} {regs : LambekSpec.RegEnv} {cur : LambekSpec.View}
    {eff : LambekSpec.VReg → LambekSpec.View} {stk : List (LambekSpec.Loc × Nat)}
    {a : LambekSpec.Activation} {i j : Nat}
    (wf : LambekSpec.ActivationWf env.toProg ts h log pools atoms tid frame fid regs cur eff stk a)
    (entry : LambekSpec.ConcInit.EntryCtx env f a.ctx)
    (mi : i ∈ (LambekSpec.RichFacts.funcFacts env f ft).noaliasParams)
    (mj : j ∈ (LambekSpec.RichFacts.funcFacts env f ft).noaliasParams) (ne : i ≠ j) :
    ∃ r s,
      LambekSpec.RichFacts.ParamRange env.toProg log f a.inst i r ∧
        LambekSpec.RichFacts.ParamRange env.toProg log f a.inst j s ∧
          LambekSpec.RichFacts.DisjointBytes r s
LambekSpec.RichFacts.nonnullParams_nonnull {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {ts : LambekSpec.ProgTypes} {h : LambekSpec.ViewHeap}
    {log : LambekSpec.PackLog} {pools : LambekSpec.PoolTable} {atoms : LambekSpec.AtomicTable}
    {tid frame fid : Nat} {regs : LambekSpec.RegEnv} {cur : LambekSpec.View}
    {eff : LambekSpec.VReg → LambekSpec.View} {stk : List (LambekSpec.Loc × Nat)}
    {a : LambekSpec.Activation} {i : Nat}
    (wf : LambekSpec.ActivationWf env.toProg ts h log pools atoms tid frame fid regs cur eff stk a)
    (entry : LambekSpec.ConcInit.EntryCtx env f a.ctx)
    (heap : LambekSpec.RawHeap.wellFormed env.wordWidth h.raw = true)
    (m : i ∈ (LambekSpec.RichFacts.funcFacts env f ft).nonnullParams) :
    ∃ loc off b,
      LambekSpec.SortedMap.find? regs i = some (LambekSpec.RawVal.ptr loc off) ∧
        h.raw.getBlock loc = some b ∧ 0 < b.baseAddr + off ∧ b.baseAddr + off < env.wordWidth.maxAddr
LambekSpec.RichFacts.nzVals_runtime {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {v : LambekSpec.VReg} {p : LambekSpec.Prog}
    {ts : LambekSpec.ProgTypes} {h : LambekSpec.ViewHeap} {log : LambekSpec.PackLog}
    {pools : LambekSpec.PoolTable} {atoms : LambekSpec.AtomicTable} {tid frame fid : Nat}
    {regs : LambekSpec.RegEnv} {cur : LambekSpec.View} {eff : LambekSpec.VReg → LambekSpec.View}
    {stk : List (LambekSpec.Loc × Nat)} {a : LambekSpec.Activation}
    (m : v ∈ (LambekSpec.RichFacts.funcFacts env f ft).nzVals)
    (wf : LambekSpec.ActivationWf p ts h log pools atoms tid frame fid regs cur eff stk a)
    (ty : LambekSpec.Verify.Table.get ts fid = some ft) {t : LambekSpec.Verify.V}
    (live : a.ctx.val v = some t) :
    ∃ n, LambekSpec.SortedMap.find? regs v = some (LambekSpec.RawVal.word n) ∧ n.toNat ≠ 0
LambekSpec.RichFacts.alignFacts_witness {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {v : LambekSpec.VReg} {a : Nat}
    (m : (v, a) ∈ (LambekSpec.RichFacts.funcFacts env f ft).alignFacts) :
    ∃ t c l u w,
      ft.valTy v = some (LambekSpec.ValTy.ptr t (LambekSpec.Owner.cell c) l u) ∧
        ft.valTy w = some (LambekSpec.ValTy.align c l a)
LambekSpec.RichFacts.sigMatchTailCalls_match {env : LambekSpec.Verify.Env} {f : LambekSpec.Func}
    {ft : LambekSpec.FuncTypes} {k : LambekSpec.FuncId}
    (m : k ∈ (LambekSpec.RichFacts.funcFacts env f ft).sigMatchTailCalls) :
    LambekSpec.RichFacts.Site.tail k ∈ LambekSpec.RichFacts.sites f.body ∧
      ∃ g,
        env.functions.get k = some g ∧
          f.cc = g.cc ∧
            List.filterMap (LambekSpec.RichFacts.lowerVal env) (List.map Prod.snd f.paramVals) =
                List.filterMap (LambekSpec.RichFacts.lowerVal env) (List.map Prod.snd g.paramVals) ∧
              List.filterMap (LambekSpec.RichFacts.lowerVal env) f.retVals =
                List.filterMap (LambekSpec.RichFacts.lowerVal env) g.retVals
```
<!-- LeanOverview END LambekSpec.RichFacts -->

</details>

<details>
<summary><code>LambekSpec.Passes.Pipeline</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Passes.Pipeline -->
```text
LambekSpec.Passes.optProg (p : LambekSpec.Prog) : LambekSpec.Prog
LambekSpec.Passes.optProg_verify {p : LambekSpec.Prog} (h : LambekSpec.verifyProg p = Except.ok ()) :
    LambekSpec.verifyProg (LambekSpec.Passes.optProg p) = Except.ok ()
```
<!-- LeanOverview END LambekSpec.Passes.Pipeline -->

</details>

<details>
<summary><code>LambekSpec.Passes.Refines</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Passes.Refines -->
```text
LambekSpec.Passes.optProg_init {p : LambekSpec.Prog} {s : LambekSpec.ConcState}
    {args : List LambekSpec.RawVal} {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)}
    {start : LambekSpec.PhysAddr} {caps : LambekSpec.IsaFeat → Bool}
    (h : LambekSpec.verifyProg p = Except.ok ())
    (init : LambekSpec.initConcState p args code start caps = some s) :
    ∃ ts z,
      LambekSpec.collectProgTypes (LambekSpec.Passes.optProg p) = some ts ∧
        LambekSpec.initConcState (LambekSpec.Passes.optProg p) args code start caps = some z
LambekSpec.Passes.optProg_refines {p : LambekSpec.Prog} {types types' : LambekSpec.ProgTypes}
    {s s' : LambekSpec.ConcState} {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle}
    {limit : Nat} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (h : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (col' : LambekSpec.collectProgTypes (LambekSpec.Passes.optProg p) = some types')
    (init : LambekSpec.initConcState p args code start = some s)
    (init' : LambekSpec.initConcState (LambekSpec.Passes.optProg p) args code start = some s')
    (addr : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s.heap.raw log i w0 w)
    (hext : LambekSpec.ExternContract p types ext) (cs' : List LambekSpec.SchedChoice)
    (sched : LambekSpec.AdmissibleSchedule (LambekSpec.Passes.optProg p) types' mmio ext limit s' cs') :
    ∃ cs, LambekSpec.AdmissibleSchedule p types mmio ext limit s cs ∧
      (LambekSpec.runSteps (LambekSpec.Passes.optProg p) types' mmio ext limit s' cs').outcome =
        (LambekSpec.runSteps p types mmio ext limit s cs).outcome
LambekSpec.Passes.optProg_refines_closed {p : LambekSpec.Prog} {types types' : LambekSpec.ProgTypes}
    {s s' : LambekSpec.ConcState} {mmio : LambekSpec.MmioOracle} {ext : LambekSpec.ExternOracle}
    {limit : Nat} {args : List LambekSpec.RawVal}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {f : LambekSpec.Func} {log : LambekSpec.PackLog} {i : LambekSpec.Inst}
    {w0 w : LambekSpec.WorldPerm} (h : LambekSpec.verifyProg p = Except.ok ())
    (col : LambekSpec.collectProgTypes p = some types)
    (col' : LambekSpec.collectProgTypes (LambekSpec.Passes.optProg p) = some types')
    (init : LambekSpec.initConcState p args code start = some s)
    (init' : LambekSpec.initConcState (LambekSpec.Passes.optProg p) args code start = some s')
    (addr : LambekSpec.CodeAddrsOk p s.heap.raw.codeAddrs)
    (main : p.lookupFunc? p.main = some f)
    (entry : LambekSpec.InitEntryOk p f args s.heap.raw log i w0 w)
    (closed : p.hasExtern = false) (cs' : List LambekSpec.SchedChoice)
    (sched : LambekSpec.AdmissibleSchedule (LambekSpec.Passes.optProg p) types' mmio ext limit s' cs') :
    ∃ cs, LambekSpec.AdmissibleSchedule p types mmio ext limit s cs ∧
      (LambekSpec.runSteps (LambekSpec.Passes.optProg p) types' mmio ext limit s' cs').outcome =
        (LambekSpec.runSteps p types mmio ext limit s cs).outcome
```
<!-- LeanOverview END LambekSpec.Passes.Refines -->

</details>

<details>
<summary><code>LambekSpec.Passes.OptPipeline</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Passes.OptPipeline -->
```text
LambekSpec.Passes.fullOptProg (p : LambekSpec.Prog) : LambekSpec.Prog
LambekSpec.Passes.fullOptProg_verify {p : LambekSpec.Prog}
    (h : LambekSpec.verifyProg p = Except.ok ()) :
    LambekSpec.verifyProg (LambekSpec.Passes.fullOptProg p) = Except.ok ()
LambekSpec.Passes.fullOptProg_refines {p : LambekSpec.Prog} :
    LambekSpec.Passes.WfProgRefines p (LambekSpec.Passes.fullOptProg p)
LambekSpec.Passes.fullOptWithPlan (p : LambekSpec.Prog) (plan : LambekSpec.Passes.CertLivePlan) :
    LambekSpec.Prog × LambekSpec.Passes.CertLivePlan
LambekSpec.Passes.fullOptWithPlan_refines (p : LambekSpec.Prog)
    (plan : LambekSpec.Passes.CertLivePlan) :
    LambekSpec.Passes.WfProgRefines p (LambekSpec.Passes.fullOptWithPlan p plan).fst
```
<!-- LeanOverview END LambekSpec.Passes.OptPipeline -->

</details>

<details>
<summary><code>LambekSpec.Passes.CertMemOptProof</code></summary>

<!-- LeanOverview BEGIN LambekSpec.Passes.CertMemOptProof -->
```text
LambekSpec.Passes.certMemOptProg_refines_solo {p : LambekSpec.Prog}
    {plan : LambekSpec.Passes.CertLivePlan} (_ok : LambekSpec.verifyProg p = Except.ok ())
    (_bundle : LambekProof.ClosedDeadArmBundle p plan) :
    LambekSpec.Passes.WfProgRefines p (LambekSpec.Passes.certMemOptProg p plan)
LambekSpec.Passes.certMemOptProg_refines_conc {p : LambekSpec.Prog}
    {plan : LambekSpec.Passes.CertLivePlan} (_ok : LambekSpec.verifyProg p = Except.ok ())
    (_bundle : LambekProof.ConcDeadArmBundle p plan) :
    LambekSpec.Passes.WfProgRefines p (LambekSpec.Passes.certMemOptProg p plan)
```
<!-- LeanOverview END LambekSpec.Passes.CertMemOptProof -->

</details>

<details>
<summary><code>LambekProof.CertFacts</code></summary>

<!-- LeanOverview BEGIN LambekProof.CertFacts -->
```text
LambekProof.ArithWrapKind : Type
  | nuw : LambekProof.ArithWrapKind
  | nsw : LambekProof.ArithWrapKind
  | both : LambekProof.ArithWrapKind
LambekProof.CertFactSite : Type
  | noWrap (funcId : LambekSpec.FuncId) (path : LambekProof.BranchPath) (dst : LambekSpec.VReg)
      (kind : LambekProof.ArithWrapKind) : LambekProof.CertFactSite
  | align (funcId : LambekSpec.FuncId) (path : LambekProof.BranchPath) (reg : LambekSpec.VReg)
      (alignPow2 : Nat) : LambekProof.CertFactSite
  | range (funcId : LambekSpec.FuncId) (path : LambekProof.BranchPath) (reg : LambekSpec.VReg)
      (lo hi : Nat) : LambekProof.CertFactSite
LambekProof.ClosedCertFactBundle (p : LambekSpec.Prog) (facts : LambekProof.CertFactPlan) : Prop
  verified : LambekSpec.verifyProg p = Except.ok ()
  closed : p.hasExtern = false
  entry : ∃ args code start r s,
      LambekSpec.initRawState p args code start = some r ∧
        LambekSpec.initConcState p args code start = some s
  sound : LambekProof.CertFactsSound p facts
LambekProof.ClosedCertFactBundle.verifyProg {p : LambekSpec.Prog} {facts : LambekProof.CertFactPlan}
    (b : LambekProof.ClosedCertFactBundle p facts) : LambekSpec.verifyProg p = Except.ok ()
```
<!-- LeanOverview END LambekProof.CertFacts -->

</details>

<details>
<summary><code>LambekProof.ConcDeadBranch</code></summary>

<!-- LeanOverview BEGIN LambekProof.ConcDeadBranch -->
```text
LambekProof.ConcDeadArmBundle (p : LambekSpec.Prog) (sites : List (Nat × List Nat × Nat)) : Prop
LambekProof.concDeadArmPlan_sound {m : LambekProof.ConcMachine} {plan : LambekProof.DeadArmPlan}
    {pre : LambekProof.ConcAssertion} (cert : LambekProof.ConcDeadArmCert m plan pre)
    {s : LambekSpec.ConcState} (init : pre s) (cs : List LambekSpec.SchedChoice) :
    (LambekProof.runErasedConc m plan cs (LambekProof.ErasedConcMachine.ofConc s)).conc = m.run cs s
```
<!-- LeanOverview END LambekProof.ConcDeadBranch -->

</details>

<details>
<summary><code>LambekProof.VCGen</code></summary>

<!-- LeanOverview BEGIN LambekProof.VCGen -->
```text
LambekProof.vcgen_sound (p : LambekSpec.Prog) (types : LambekSpec.RawProgTypes)
    (plan : LambekProof.DeadArmPlan) (ann : LambekProof.LoopAnns) (vcs : List LambekProof.ArithVC)
    (hsolo : LambekSpec.Solo.Program p) (hnoext : p.hasExtern = false)
    (hver : LambekSpec.verifyProg p = Except.ok ())
    (hbuild : LambekSpec.RawProgTypes.build p = some types)
    (hcheck : LambekProof.checkDeadArmVCs p types plan ann = some vcs)
    (hvcs : ∀ (vc : LambekProof.ArithVC), vc ∈ vcs → vc.Holds) :
    LambekProof.ClosedDeadArmBundle p (List.map (fun a ↦ (a.funcId, a.path, a.liveArm)) plan)
```
<!-- LeanOverview END LambekProof.VCGen -->

</details>

### 7.4 Target architectures, ISA codecs, native validators, Wasm, and hardware memory models

<details>
<summary><code>LambekBackend.ArchSpec</code></summary>

<!-- LeanOverview BEGIN LambekBackend.ArchSpec -->
```text
LambekBackend.ArchId : Type
  | x86_64 : LambekBackend.ArchId
  | aarch64 : LambekBackend.ArchId
  | thumbv8m : LambekBackend.ArchId
  | riscv32 : LambekBackend.ArchId
  | armv6 : LambekBackend.ArchId
LambekBackend.ArchId.wordWidth : LambekBackend.ArchId → LambekSpec.WordWidth
LambekBackend.ArchId.isBareMetal : LambekBackend.ArchId → Bool
LambekBackend.RegBank : Type
  | gpr : LambekBackend.RegBank
  | vec : LambekBackend.RegBank
LambekBackend.X86Reg : Type
  | rax : LambekBackend.X86Reg
  | rcx : LambekBackend.X86Reg
  | rdx : LambekBackend.X86Reg
  | rbx : LambekBackend.X86Reg
  | rsp : LambekBackend.X86Reg
  | rbp : LambekBackend.X86Reg
  | rsi : LambekBackend.X86Reg
  | rdi : LambekBackend.X86Reg
  | r8 : LambekBackend.X86Reg
  | r9 : LambekBackend.X86Reg
  | r10 : LambekBackend.X86Reg
  | r11 : LambekBackend.X86Reg
  | r12 : LambekBackend.X86Reg
  | r13 : LambekBackend.X86Reg
  | r14 : LambekBackend.X86Reg
  | r15 : LambekBackend.X86Reg
LambekBackend.X86Xmm : Type
  | xmm0 : LambekBackend.X86Xmm
  | xmm1 : LambekBackend.X86Xmm
  | xmm2 : LambekBackend.X86Xmm
  | xmm3 : LambekBackend.X86Xmm
  | xmm4 : LambekBackend.X86Xmm
  | xmm5 : LambekBackend.X86Xmm
  | xmm6 : LambekBackend.X86Xmm
  | xmm7 : LambekBackend.X86Xmm
  | xmm8 : LambekBackend.X86Xmm
  | xmm9 : LambekBackend.X86Xmm
  | xmm10 : LambekBackend.X86Xmm
  | xmm11 : LambekBackend.X86Xmm
  | xmm12 : LambekBackend.X86Xmm
  | xmm13 : LambekBackend.X86Xmm
  | xmm14 : LambekBackend.X86Xmm
  | xmm15 : LambekBackend.X86Xmm
LambekBackend.PhysReg : Type
  | gpr (r : LambekBackend.X86Reg) : LambekBackend.PhysReg
  | xmm (r : LambekBackend.X86Xmm) : LambekBackend.PhysReg
LambekBackend.Flags : Type
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
LambekBackend.RegBank.slotBytes (bank : LambekBackend.RegBank) (width : LambekSpec.SimdWidth) : Nat
LambekBackend.RegBank.spillAlign (bank : LambekBackend.RegBank) (width : LambekSpec.SimdWidth) : Nat
LambekBackend.X86Reg.encoding : LambekBackend.X86Reg → Nat
LambekBackend.X86Reg.ofEncoding : Nat → Option LambekBackend.X86Reg
LambekBackend.X86Xmm.encoding : LambekBackend.X86Xmm → Nat
LambekBackend.X86Xmm.ofEncoding : Nat → Option LambekBackend.X86Xmm
LambekBackend.PhysReg.bank : LambekBackend.PhysReg → LambekBackend.RegBank
LambekBackend.PhysReg.encoding : LambekBackend.PhysReg → Nat
LambekBackend.ArchId.decodeReg (arch : LambekBackend.ArchId) (bank : LambekBackend.RegBank)
    (n : Nat) : Option LambekBackend.PhysReg
LambekBackend.x86ScratchGpr : LambekBackend.X86Reg
LambekBackend.x86ScratchXmms : List LambekBackend.X86Xmm
LambekBackend.x86ArgGprs : LambekSpec.CallConv → List LambekBackend.X86Reg
LambekBackend.x86ArgXmms : LambekSpec.CallConv → List LambekBackend.X86Xmm
LambekBackend.x86RetGprs : LambekSpec.CallConv → List LambekBackend.X86Reg
LambekBackend.x86RetXmms : LambekSpec.CallConv → List LambekBackend.X86Xmm
LambekBackend.x86CallerSavedGprs : LambekSpec.CallConv → List LambekBackend.X86Reg
LambekBackend.x86CalleeSavedGprs : LambekSpec.CallConv → List LambekBackend.X86Reg
LambekBackend.x86CallerSavedXmms : LambekSpec.CallConv → List LambekBackend.X86Xmm
LambekBackend.x86CalleeSavedXmms : LambekSpec.CallConv → List LambekBackend.X86Xmm
LambekBackend.x86StackPointer : LambekBackend.X86Reg
LambekBackend.x86FramePointer : LambekBackend.X86Reg
LambekBackend.ArchId.stackAlign : LambekBackend.ArchId → Nat
LambekBackend.ArchId.redZoneBytes : LambekBackend.ArchId → Nat
LambekBackend.frameAlignFor (maxAlign : Nat) : Nat
LambekBackend.RegBank.spillAlign_eq_slotBytes (bank : LambekBackend.RegBank)
    (width : LambekSpec.SimdWidth) : bank.spillAlign width = bank.slotBytes width
LambekBackend.X86Reg.encoding_lt (r : LambekBackend.X86Reg) : r.encoding < 16
LambekBackend.X86Reg.ofEncoding_encoding (r : LambekBackend.X86Reg) :
    LambekBackend.X86Reg.ofEncoding r.encoding = some r
LambekBackend.X86Reg.encoding_injective {a b : LambekBackend.X86Reg} (h : a.encoding = b.encoding) :
    a = b
LambekBackend.X86Xmm.encoding_lt (r : LambekBackend.X86Xmm) : r.encoding < 16
LambekBackend.X86Xmm.ofEncoding_encoding (r : LambekBackend.X86Xmm) :
    LambekBackend.X86Xmm.ofEncoding r.encoding = some r
LambekBackend.X86Xmm.encoding_injective {a b : LambekBackend.X86Xmm} (h : a.encoding = b.encoding) :
    a = b
LambekBackend.x86_decodeReg_encoding (r : LambekBackend.PhysReg) :
    LambekBackend.ArchId.x86_64.decodeReg r.bank r.encoding = some r
LambekBackend.x86_savedGprs_partition (cc : LambekSpec.CallConv) (r : LambekBackend.X86Reg) :
    r ∈ LambekBackend.x86CallerSavedGprs cc ∨ r ∈ LambekBackend.x86CalleeSavedGprs cc ↔
      r ≠ LambekBackend.x86StackPointer
LambekBackend.x86_savedGprs_disjoint (cc : LambekSpec.CallConv) (r : LambekBackend.X86Reg) :
    r ∈ LambekBackend.x86CallerSavedGprs cc → ¬r ∈ LambekBackend.x86CalleeSavedGprs cc
LambekBackend.x86_xmm_callerSaved (cc : LambekSpec.CallConv) (r : LambekBackend.X86Xmm) :
    r ∈ LambekBackend.x86CallerSavedXmms cc ∧ ¬r ∈ LambekBackend.x86CalleeSavedXmms cc
LambekBackend.x86_scratchGpr_callerSaved (cc : LambekSpec.CallConv) :
    LambekBackend.x86ScratchGpr ∈ LambekBackend.x86CallerSavedGprs cc
LambekBackend.x86_scratchGpr_disjoint (cc : LambekSpec.CallConv) :
    ¬LambekBackend.x86ScratchGpr ∈ LambekBackend.x86ArgGprs cc ∧
      ¬LambekBackend.x86ScratchGpr ∈ LambekBackend.x86RetGprs cc ∧
        ¬LambekBackend.x86ScratchGpr ∈ LambekBackend.x86CalleeSavedGprs cc
LambekBackend.x86_argGprs_nodup (cc : LambekSpec.CallConv) : (LambekBackend.x86ArgGprs cc).Nodup
LambekBackend.x86_argXmms_nodup (cc : LambekSpec.CallConv) : (LambekBackend.x86ArgXmms cc).Nodup
LambekBackend.x86_stack_abi :
    LambekBackend.ArchId.x86_64.stackAlign = 16 ∧
      LambekBackend.ArchId.x86_64.redZoneBytes = 0 ∧
        LambekBackend.x86StackPointer = LambekBackend.X86Reg.rsp ∧
          LambekBackend.x86FramePointer = LambekBackend.X86Reg.rbp
LambekBackend.frameAlignFor_standard {maxAlign : Nat} (h : maxAlign ≤ 16) :
    LambekBackend.frameAlignFor maxAlign = 16
LambekBackend.frameAlignFor_overaligned {maxAlign : Nat} (h : 16 < maxAlign) :
    LambekBackend.frameAlignFor maxAlign = maxAlign
```
<!-- LeanOverview END LambekBackend.ArchSpec -->

</details>

<details>
<summary><code>LambekBackend.PhysMachine</code></summary>

<!-- LeanOverview BEGIN LambekBackend.PhysMachine -->
```text
LambekBackend.CondCode : Type
  | eq : LambekBackend.CondCode
  | ne : LambekBackend.CondCode
  | lt : LambekBackend.CondCode
  | le : LambekBackend.CondCode
  | gt : LambekBackend.CondCode
  | ge : LambekBackend.CondCode
  | slt : LambekBackend.CondCode
  | sle : LambekBackend.CondCode
  | sgt : LambekBackend.CondCode
  | sge : LambekBackend.CondCode
  | sign : LambekBackend.CondCode
  | noSign : LambekBackend.CondCode
  | overflow : LambekBackend.CondCode
  | noOverflow : LambekBackend.CondCode
LambekBackend.PhysInstr : Type
  | movImm (dst : LambekBackend.X86Reg) (val : UInt64) : LambekBackend.PhysInstr
  | movReg (dst src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | leaRipStatic (dst : LambekBackend.X86Reg) (staticId : Nat) (byteOff : Int)
      : LambekBackend.PhysInstr
  | leaRipFn (dst : LambekBackend.X86Reg) (fid : LambekSpec.FuncId) : LambekBackend.PhysInstr
  | leaDisp (dst base : LambekBackend.X86Reg) (disp : Int) : LambekBackend.PhysInstr
  | leaSib (dst base idx : LambekBackend.X86Reg) (scale : Nat) (disp : Int)
      : LambekBackend.PhysInstr
  | loadMem (w : LambekSpec.IntWidth) (dst base : LambekBackend.X86Reg) (disp : Int)
      : LambekBackend.PhysInstr
  | storeMem (w : LambekSpec.IntWidth) (base : LambekBackend.X86Reg) (disp : Int)
      (src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | loadPrivateSpill (slot : Nat) (dst : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | storePrivateSpill (slot : Nat) (src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | movXmm (w : LambekSpec.SimdWidth) (dst src : LambekBackend.X86Xmm) : LambekBackend.PhysInstr
  | loadVec (w : LambekSpec.SimdWidth) (dst : LambekBackend.X86Xmm) (base : LambekBackend.X86Reg)
      (disp : Int) : LambekBackend.PhysInstr
  | storeVec (w : LambekSpec.SimdWidth) (base : LambekBackend.X86Reg) (disp : Int)
      (src : LambekBackend.X86Xmm) : LambekBackend.PhysInstr
  | loadPrivateVec (w : LambekSpec.SimdWidth) (slot : Nat) (dst : LambekBackend.X86Xmm)
      : LambekBackend.PhysInstr
  | storePrivateVec (w : LambekSpec.SimdWidth) (slot : Nat) (src : LambekBackend.X86Xmm)
      : LambekBackend.PhysInstr
  | alu (op : LambekSpec.AluOp) (w : LambekSpec.IntWidth) (dst src : LambekBackend.X86Reg)
      : LambekBackend.PhysInstr
  | select (w : LambekSpec.IntWidth) : LambekBackend.PhysInstr
  | lane (op : LambekBackend.LaneOp) (w : LambekSpec.IntWidth) : LambekBackend.PhysInstr
  | spillSimd (op : LambekSpec.SimdOp) (src : List (List Nat)) (dst : List Nat)
      : LambekBackend.PhysInstr
  | unop (op : LambekSpec.UnOp) (dst src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | divNz (isRem isSigned : Bool) (dst num den : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | cmpReg (a b : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | cmpImm (a : LambekBackend.X86Reg) (imm : Int) : LambekBackend.PhysInstr
  | testReg (a b : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | jmp (target : LambekSpec.PC) : LambekBackend.PhysInstr
  | jcc (cond : LambekBackend.CondCode) (target : LambekSpec.PC) : LambekBackend.PhysInstr
  | jmpTable (idx : LambekBackend.X86Reg) (targets : List LambekSpec.PC) : LambekBackend.PhysInstr
  | callDirect (fid : LambekSpec.FuncId) : LambekBackend.PhysInstr
  | callIndirect (fnReg : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | callExtern (id : Nat) (name : String) : LambekBackend.PhysInstr
  | tailJmpDirect (fid : LambekSpec.FuncId) : LambekBackend.PhysInstr
  | tailJmpIndirect (fnReg : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | ret : LambekBackend.PhysInstr
  | trap : LambekBackend.PhysInstr
  | enterFrame (frameBytes maxAlign : Nat) : LambekBackend.PhysInstr
  | leaveFrame (frameBytes maxAlign : Nat) : LambekBackend.PhysInstr
  | pushReg (r : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | popReg (r : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | subRsp (bytes : Nat) : LambekBackend.PhysInstr
  | addRsp (bytes : Nat) : LambekBackend.PhysInstr
  | fence (kind : LambekSpec.SyncFenceKind) (scope : LambekSpec.SyncScope) : LambekBackend.PhysInstr
  | compilerFence : LambekBackend.PhysInstr
  | globalBarrier : LambekBackend.PhysInstr
  | atomicLoad (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder)
      (dst base : LambekBackend.X86Reg) (disp : Int) : LambekBackend.PhysInstr
  | atomicStore (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder) (base : LambekBackend.X86Reg)
      (disp : Int) (src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | atomicRmw (op : LambekSpec.AtomicRmwOp) (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder)
      (dstOld base : LambekBackend.X86Reg) (disp : Int) (val : LambekBackend.X86Reg)
      : LambekBackend.PhysInstr
  | atomicCas (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder)
      (dstOld dstOk base : LambekBackend.X86Reg) (disp : Int) (exp des : LambekBackend.X86Reg)
      : LambekBackend.PhysInstr
  | atomicCas128 (ord : LambekSpec.SyncOrder) (dstOk base : LambekBackend.X86Reg) (disp : Int)
      : LambekBackend.PhysInstr
  | cpuRelax : LambekBackend.PhysInstr
  | ioEmit (src : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | mmioLoad (w : LambekSpec.IntWidth) (dst addr : LambekBackend.X86Reg) : LambekBackend.PhysInstr
  | mmioStore (w : LambekSpec.IntWidth) (addr val : LambekBackend.X86Reg) : LambekBackend.PhysInstr
LambekBackend.PhysStatic : Type
  id : Nat
  align : Nat
  bytes : List UInt8
  relocs : List LambekSpec.StaticReloc := []
LambekBackend.PhysExtern : Type
  id : Nat
  name : String
  cc : LambekSpec.CallConv
LambekBackend.PhysFunc : Type
  id : LambekSpec.FuncId
  cc : LambekSpec.CallConv := LambekSpec.CallConv.fast
  frameBytes : Nat := 0
  maxAlign : Nat := 16
  spillSlots : Nat := 0
  instrs : List LambekBackend.PhysInstr
LambekBackend.PhysProg : Type
  statics : List LambekBackend.PhysStatic := []
  externs : List LambekBackend.PhysExtern := []
  funcs : List LambekBackend.PhysFunc
  main : LambekSpec.FuncId
LambekBackend.PhysMem : Type
  sharedBytes : LambekBackend.SharedBytes := []
  privateSpills : LambekBackend.PrivateSpills := []
  readOnlyRanges : List (LambekSpec.PhysAddr × Nat) := []
  code : List (LambekSpec.PC × LambekSpec.PhysAddr) := []
  statics : List (Nat × LambekSpec.PhysAddr) := []
LambekBackend.GprFile : Type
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
LambekBackend.XmmFile : Type
  entries : List (LambekBackend.X86Xmm × List UInt8) := []
LambekBackend.PhysCaller : Type
  pc : LambekSpec.PC
  sp : LambekSpec.PhysAddr
  spills : LambekBackend.PrivateSpills
LambekBackend.PhysEvent : Type
  | emit (val : UInt64) : LambekBackend.PhysEvent
  | mmioRead (w : LambekSpec.IntWidth) (addr val : UInt64) : LambekBackend.PhysEvent
  | mmioWrite (w : LambekSpec.IntWidth) (addr val : UInt64) : LambekBackend.PhysEvent
  | fence (kind : LambekSpec.SyncFenceKind) (scope : LambekSpec.SyncScope) : LambekBackend.PhysEvent
  | compilerFence : LambekBackend.PhysEvent
  | globalBarrier : LambekBackend.PhysEvent
  | cpuRelax : LambekBackend.PhysEvent
  | atomicLoad (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder) (addr : LambekSpec.PhysAddr)
      (val : UInt64) : LambekBackend.PhysEvent
  | atomicStore (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder) (addr : LambekSpec.PhysAddr)
      (val : UInt64) : LambekBackend.PhysEvent
  | atomicRmw (op : LambekSpec.AtomicRmwOp) (w : LambekSpec.IntWidth) (ord : LambekSpec.SyncOrder)
      (addr : LambekSpec.PhysAddr) (old new : UInt64) : LambekBackend.PhysEvent
  | atomicCas (ord : LambekSpec.SyncOrder) (addr : LambekSpec.PhysAddr) (old : List UInt8)
      (new : Option (List UInt8)) : LambekBackend.PhysEvent
LambekBackend.PhysState : Type
  gprs : LambekBackend.GprFile := { }
  xmms : LambekBackend.XmmFile := { }
  flags : LambekBackend.Flags := { }
  flagsValid : Bool := false
  pc : LambekSpec.PC := (0, 0)
  mem : LambekBackend.PhysMem := { }
  callers : List LambekBackend.PhysCaller := []
  traceRev : List LambekBackend.PhysEvent := []
LambekBackend.PhysStep : Type
  | next (s : LambekBackend.PhysState) : LambekBackend.PhysStep
  | returned (s : LambekBackend.PhysState) : LambekBackend.PhysStep
  | trapped (s : LambekBackend.PhysState) : LambekBackend.PhysStep
  | external (decl : LambekBackend.PhysExtern) (resume : LambekBackend.PhysState)
      : LambekBackend.PhysStep
  | mmioRead (w : LambekSpec.IntWidth) (addr : UInt64) (dst : LambekBackend.X86Reg)
      (resume : LambekBackend.PhysState) : LambekBackend.PhysStep
LambekBackend.Flags.holds (f : LambekBackend.Flags) : LambekBackend.CondCode → Bool
LambekBackend.PhysInstr.zeroByteFence : LambekBackend.PhysInstr → Bool
LambekBackend.PhysProg.fetch (p : LambekBackend.PhysProg) (pc : LambekSpec.PC) :
    Option LambekBackend.PhysInstr
LambekBackend.SharedBytes : Type := List (LambekSpec.PhysAddr × UInt8)
LambekBackend.PrivateSpills : Type := List (Nat × List UInt8)
LambekBackend.PhysMem.readPrivateSpill (m : LambekBackend.PhysMem) (slot : Nat) : Option (List UInt8)
LambekBackend.PhysMem.writePrivateSpill (m : LambekBackend.PhysMem) (slot : Nat) (bs : List UInt8) :
    LambekBackend.PhysMem
LambekBackend.PhysMem.getByte (bytes : LambekBackend.SharedBytes) (a : LambekSpec.PhysAddr) :
    Option UInt8
LambekBackend.PhysMem.setByte (bytes : LambekBackend.SharedBytes) (a : LambekSpec.PhysAddr)
    (b : UInt8) : LambekBackend.SharedBytes
LambekBackend.PhysMem.readBytes (bytes : LambekBackend.SharedBytes) (a : LambekSpec.PhysAddr) :
    Nat → Option (List UInt8)
LambekBackend.PhysMem.writeBytes (bytes : LambekBackend.SharedBytes) (a : LambekSpec.PhysAddr) :
    List UInt8 → LambekBackend.SharedBytes
LambekBackend.PhysMem.writeSharedBytes (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (bs : List UInt8) : LambekBackend.PhysMem
LambekBackend.PhysMem.read (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (w : LambekSpec.IntWidth) : Option UInt64
LambekBackend.PhysMem.isReadOnly (ranges : List (LambekSpec.PhysAddr × Nat))
    (a : LambekSpec.PhysAddr) : Bool
LambekBackend.PhysMem.writable (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr) (n : Nat) : Bool
LambekBackend.PhysMem.storeBytes (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (bs : List UInt8) : Option LambekBackend.PhysMem
LambekBackend.PhysMem.store (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (w : LambekSpec.IntWidth) (v : UInt64) : Option LambekBackend.PhysMem
LambekBackend.GprFile.get (f : LambekBackend.GprFile) : LambekBackend.X86Reg → UInt64
LambekBackend.GprFile.set (f : LambekBackend.GprFile) (r : LambekBackend.X86Reg) (v : UInt64) :
    LambekBackend.GprFile
LambekBackend.XmmFile.get (f : LambekBackend.XmmFile) (r : LambekBackend.X86Xmm) : List UInt8
LambekBackend.XmmFile.set (f : LambekBackend.XmmFile) (r : LambekBackend.X86Xmm) (bs : List UInt8) :
    LambekBackend.XmmFile
LambekBackend.addDisp (a : Nat) : Int → UInt64
LambekBackend.PhysState.setGpr (s : LambekBackend.PhysState) (dst : LambekBackend.X86Reg)
    (v : UInt64) : LambekBackend.PhysState
LambekBackend.PhysState.setXmm (s : LambekBackend.PhysState) (dst : LambekBackend.X86Xmm)
    (bs : List UInt8) : LambekBackend.PhysState
LambekBackend.PhysState.addr (s : LambekBackend.PhysState) (base : LambekBackend.X86Reg)
    (off : Int) : LambekSpec.PhysAddr
LambekBackend.PhysState.sp (s : LambekBackend.PhysState) : LambekSpec.PhysAddr
LambekBackend.PhysState.push (s : LambekBackend.PhysState) (v : UInt64) :
    Option LambekBackend.PhysState
LambekBackend.PhysState.pop (s : LambekBackend.PhysState) (dst : LambekBackend.X86Reg) :
    Option LambekBackend.PhysState
LambekBackend.PhysState.frameSP (base frameBytes maxAlign : Nat) : Nat
LambekBackend.PhysState.enterFrame (s : LambekBackend.PhysState) (frameBytes maxAlign : Nat) :
    Option LambekBackend.PhysState
LambekBackend.PhysState.leaveFrame (s : LambekBackend.PhysState) (frameBytes maxAlign : Nat) :
    Option LambekBackend.PhysState
LambekBackend.PhysState.resumeMmio (s : LambekBackend.PhysState) (w : LambekSpec.IntWidth)
    (addr : UInt64) (dst : LambekBackend.X86Reg) (input : UInt64) : LambekBackend.PhysState
LambekBackend.stepPhys (p : LambekBackend.PhysProg) (s : LambekBackend.PhysState) :
    Option LambekBackend.PhysStep
LambekBackend.PhysMem.writePrivateSpill_sharedBytes (m : LambekBackend.PhysMem) (slot : Nat)
    (bs : List UInt8) : (m.writePrivateSpill slot bs).sharedBytes = m.sharedBytes
LambekBackend.PhysMem.readPrivateSpill_writePrivateSpill (m : LambekBackend.PhysMem) (slot : Nat)
    (bs : List UInt8) : (m.writePrivateSpill slot bs).readPrivateSpill slot = some bs
LambekBackend.PhysMem.getByte_setByte_same (bytes : LambekBackend.SharedBytes)
    (a : LambekSpec.PhysAddr) (b : UInt8) :
    LambekBackend.PhysMem.getByte (LambekBackend.PhysMem.setByte bytes a b) a = some b
LambekBackend.PhysMem.getByte_setByte_ne (bytes : LambekBackend.SharedBytes)
    (a x : LambekSpec.PhysAddr) (b : UInt8) (h : x ≠ a) :
    LambekBackend.PhysMem.getByte (LambekBackend.PhysMem.setByte bytes a b) x =
      LambekBackend.PhysMem.getByte bytes x
LambekBackend.PhysMem.setByte_length (bytes : LambekBackend.SharedBytes) (a : LambekSpec.PhysAddr)
    (b : UInt8) :
    List.length (LambekBackend.PhysMem.setByte bytes a b) =
      if (LambekBackend.PhysMem.getByte bytes a).isSome = true then List.length bytes
      else List.length bytes + 1
LambekBackend.PhysMem.writeBytes_outside (bytes : LambekBackend.SharedBytes)
    (a x : LambekSpec.PhysAddr) (bs : List UInt8) (h : x < a ∨ a + bs.length ≤ x) :
    LambekBackend.PhysMem.getByte (LambekBackend.PhysMem.writeBytes bytes a bs) x =
      LambekBackend.PhysMem.getByte bytes x
LambekBackend.PhysMem.readBytes_writeBytes (bytes : LambekBackend.SharedBytes)
    (a : LambekSpec.PhysAddr) (bs : List UInt8) :
    LambekBackend.PhysMem.readBytes (LambekBackend.PhysMem.writeBytes bytes a bs) a bs.length =
      some bs
LambekBackend.PhysMem.writeSharedBytes_privateSpills (m : LambekBackend.PhysMem)
    (a : LambekSpec.PhysAddr) (bs : List UInt8) :
    (m.writeSharedBytes a bs).privateSpills = m.privateSpills
LambekBackend.PhysMem.read_writeLE (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (w : LambekSpec.IntWidth) (v : UInt64) :
    (m.writeSharedBytes a (LambekSpec.encodeLE w v)).read a w = some (w.trunc64 v)
LambekBackend.GprFile.get_set_same (f : LambekBackend.GprFile) (r : LambekBackend.X86Reg)
    (v : UInt64) : (f.set r v).get r = v
LambekBackend.GprFile.get_set_ne (f : LambekBackend.GprFile) (r x : LambekBackend.X86Reg)
    (v : UInt64) (h : x ≠ r) : (f.set r v).get x = f.get x
LambekBackend.XmmFile.get_set_same (f : LambekBackend.XmmFile) (r : LambekBackend.X86Xmm)
    (bs : List UInt8) : (f.set r bs).get r = bs
LambekBackend.XmmFile.get_set_ne (f : LambekBackend.XmmFile) (r x : LambekBackend.X86Xmm)
    (bs : List UInt8) (h : x ≠ r) : (f.set r bs).get x = f.get x
LambekBackend.PhysState.frameSP_aligned (base frameBytes maxAlign : Nat) (h : 16 < maxAlign) :
    LambekBackend.PhysState.frameSP base frameBytes maxAlign % maxAlign = 0
LambekBackend.PhysState.frameSP_le (base frameBytes maxAlign : Nat) :
    LambekBackend.PhysState.frameSP base frameBytes maxAlign ≤ base - frameBytes
LambekBackend.PhysState.enterFrame_aligned {s t : LambekBackend.PhysState}
    {frameBytes maxAlign : Nat} (h : 16 < maxAlign) (ok : s.enterFrame frameBytes maxAlign = some t) :
    t.sp % maxAlign = 0
```
<!-- LeanOverview END LambekBackend.PhysMachine -->

</details>

<details>
<summary><code>LambekBackend.SeedX86</code></summary>

<!-- LeanOverview BEGIN LambekBackend.SeedX86 -->
```text
LambekBackend.lowerSeedX86 (prog : LambekSpec.Prog) : Except String LambekBackend.PhysProg
```
<!-- LeanOverview END LambekBackend.SeedX86 -->

</details>

<details>
<summary><code>LambekBackend.EncodeX86</code></summary>

<!-- LeanOverview BEGIN LambekBackend.EncodeX86 -->
```text
LambekBackend.RelocTarget : Type
  | pc (p : LambekSpec.PC) : LambekBackend.RelocTarget
  | static (id : Nat) (byteOff : Int) : LambekBackend.RelocTarget
  | func (fid : LambekSpec.FuncId) : LambekBackend.RelocTarget
  | extern (id : Nat) (name : String) : LambekBackend.RelocTarget
  | runtime (name : String) : LambekBackend.RelocTarget
  | jmpTable (targets : List LambekSpec.PC) : LambekBackend.RelocTarget
LambekBackend.Fixup : Type
  off : Nat
  target : LambekBackend.RelocTarget
  addend : Int := -4
LambekBackend.EncodedChunk : Type
  bytes : List UInt8
  fixups : List LambekBackend.Fixup := []
LambekBackend.X86.Scale : Type
  | one : LambekBackend.X86.Scale
  | two : LambekBackend.X86.Scale
  | four : LambekBackend.X86.Scale
  | eight : LambekBackend.X86.Scale
LambekBackend.X86.Op : Type
  | mov : LambekBackend.X86.Op
  | store : LambekBackend.X86.Op
  | zx : LambekBackend.X86.Op
  | sx : LambekBackend.X86.Op
  | lea : LambekBackend.X86.Op
  | imul : LambekBackend.X86.Op
  | bsr : LambekBackend.X86.Op
  | bsf : LambekBackend.X86.Op
  | add : LambekBackend.X86.Op
  | sub : LambekBackend.X86.Op
  | band : LambekBackend.X86.Op
  | bor : LambekBackend.X86.Op
  | bxor : LambekBackend.X86.Op
  | cmp : LambekBackend.X86.Op
  | test : LambekBackend.X86.Op
  | swap : LambekBackend.X86.Op
  | xadd : LambekBackend.X86.Op
  | cas : LambekBackend.X86.Op
LambekBackend.X86.Shift : Type
  | rol : LambekBackend.X86.Shift
  | ror : LambekBackend.X86.Shift
  | shl : LambekBackend.X86.Shift
  | shr : LambekBackend.X86.Shift
  | sar : LambekBackend.X86.Shift
LambekBackend.X86.Group : Type
  | bnot : LambekBackend.X86.Group
  | neg : LambekBackend.X86.Group
  | mul : LambekBackend.X86.Group
  | imul : LambekBackend.X86.Group
  | div : LambekBackend.X86.Group
  | idiv : LambekBackend.X86.Group
  | call : LambekBackend.X86.Group
  | jmp : LambekBackend.X86.Group
LambekBackend.X86.Immediate : Type
  | cmp : LambekBackend.X86.Immediate
  | add : LambekBackend.X86.Immediate
  | sub : LambekBackend.X86.Immediate
  | band : LambekBackend.X86.Immediate
LambekBackend.X86.Atom : Type
  | rr (op : LambekBackend.X86.Op) (w : LambekSpec.IntWidth) (r b : LambekBackend.X86.Reg)
      : LambekBackend.X86.Atom
  | mem (op : LambekBackend.X86.Op) (w : LambekSpec.IntWidth) (r b : LambekBackend.X86.Reg)
      (d : Int) (idx : LambekBackend.X86.Index := none) : LambekBackend.X86.Atom
  | movabs (r : LambekBackend.X86.Reg) (v : UInt64) : LambekBackend.X86.Atom
  | stack (pop : Bool) (r : LambekBackend.X86.Reg) : LambekBackend.X86.Atom
  | imm (op : LambekBackend.X86.Immediate) (r : LambekBackend.X86.Reg) (v : Int)
      : LambekBackend.X86.Atom
  | group (g : LambekBackend.X86.Group) (r : LambekBackend.X86.Reg) : LambekBackend.X86.Atom
  | shift (op : LambekBackend.X86.Shift) (w : LambekSpec.IntWidth) (r : LambekBackend.X86.Reg)
      : LambekBackend.X86.Atom
  | shiftImm (op : LambekBackend.X86.Shift) (w : LambekSpec.IntWidth) (r : LambekBackend.X86.Reg)
      (count : UInt8) : LambekBackend.X86.Atom
  | bswap (wide : Bool) (r : LambekBackend.X86.Reg) : LambekBackend.X86.Atom
  | setcc (cc : LambekBackend.CondCode) (r : LambekBackend.X86.Reg) : LambekBackend.X86.Atom
  | cas128 (b : LambekBackend.X86.Reg) (d : Int) : LambekBackend.X86.Atom
  | jne (disp : UInt8) : LambekBackend.X86.Atom
  | jmpShort (disp : UInt8) : LambekBackend.X86.Atom
  | cqo : LambekBackend.X86.Atom
  | ret : LambekBackend.X86.Atom
  | trap : LambekBackend.X86.Atom
  | pause : LambekBackend.X86.Atom
  | lfence : LambekBackend.X86.Atom
  | sfence : LambekBackend.X86.Atom
  | mfence : LambekBackend.X86.Atom
LambekBackend.X86.RelOp : Type
  | lea (r : LambekBackend.X86.Reg) : LambekBackend.X86.RelOp
  | call : LambekBackend.X86.RelOp
  | jmp : LambekBackend.X86.RelOp
  | jcc (cc : LambekBackend.CondCode) : LambekBackend.X86.RelOp
LambekBackend.X86.VecOp : Type
  | mov (w : LambekSpec.SimdWidth) (dst src : LambekBackend.X86Xmm) : LambekBackend.X86.VecOp
  | load (w : LambekSpec.SimdWidth) (dst : LambekBackend.X86Xmm) (base : LambekBackend.X86.Reg)
      (d : Int) : LambekBackend.X86.VecOp
  | store (w : LambekSpec.SimdWidth) (src : LambekBackend.X86Xmm) (base : LambekBackend.X86.Reg)
      (d : Int) : LambekBackend.X86.VecOp
LambekBackend.X86.Scalar : Type
  | plain (body : LambekBackend.X86.Code) : LambekBackend.X86.Scalar
  | rel (op : LambekBackend.X86.RelOp) (target : LambekBackend.RelocTarget)
      (before : LambekBackend.X86.Code := []) (after : LambekBackend.X86.Code := [])
      : LambekBackend.X86.Scalar
LambekBackend.X86.CanonInstr : Type
  | scalar (s : LambekBackend.X86.Scalar) : LambekBackend.X86.CanonInstr
  | vector (v : LambekBackend.X86.VecOp) : LambekBackend.X86.CanonInstr
LambekBackend.X86.Bytes : Type := List UInt8
LambekBackend.X86.Reg : Type := LambekBackend.X86Reg
LambekBackend.X86.Index : Type := Option (LambekBackend.X86.Reg × LambekBackend.X86.Scale)
LambekBackend.X86.address (r : Nat) (b : LambekBackend.X86.Reg) (d : Int)
    (idx : LambekBackend.X86.Index := none) (evex : Bool := false) : LambekBackend.X86.Bytes
LambekBackend.X86.Code : Type := List LambekBackend.X86.Atom
LambekBackend.X86.emit : LambekBackend.X86.Code → LambekBackend.X86.Bytes
LambekBackend.X86.relative (head : LambekBackend.X86.Bytes) (t : LambekBackend.RelocTarget)
    (tail : LambekBackend.X86.Bytes) : LambekBackend.EncodedChunk
LambekBackend.X86.Scalar.chunk : LambekBackend.X86.Scalar → LambekBackend.EncodedChunk
LambekBackend.X86.CanonInstr.chunk : LambekBackend.X86.CanonInstr → LambekBackend.EncodedChunk
LambekBackend.X86.fence : LambekSpec.SyncFenceKind → LambekSpec.SyncScope → LambekBackend.X86.Code
LambekBackend.X86.enter (n a : Nat) : LambekBackend.X86.Code
LambekBackend.X86.leave (n a : Nat) : LambekBackend.X86.Code
LambekBackend.X86.lower (frame : Option Nat) : LambekBackend.PhysInstr → LambekBackend.X86.CanonInstr
LambekBackend.X86.isScalar : LambekBackend.PhysInstr → Bool
LambekBackend.X86.CanonInstr.fieldsFit : LambekBackend.X86.CanonInstr → Bool
LambekBackend.X86.valid (frame : Option Nat) : LambekBackend.PhysInstr → Bool
LambekBackend.X86.encodeAt (frame : Option Nat) (i : LambekBackend.PhysInstr) :
    Except String LambekBackend.EncodedChunk
LambekBackend.encodeInstr (_fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr) :
    Except String LambekBackend.EncodedChunk
LambekBackend.Fixup.rebase (base : Nat) (f : LambekBackend.Fixup) : LambekBackend.Fixup
LambekBackend.encodeFunc (f : LambekBackend.PhysFunc) :
    Except String (List (LambekSpec.PC × Nat) × LambekBackend.EncodedChunk)
LambekBackend.encode_system_fence_empty (fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr)
    (h : i.zeroByteFence = true) : LambekBackend.encodeInstr fid i = Except.ok { bytes := [] }
LambekBackend.no_xmm_in_scalar_encode (frame : Option Nat) (i : LambekBackend.PhysInstr)
    (h : LambekBackend.X86.isScalar i = true) :
    ∃ code, LambekBackend.X86.lower frame i = LambekBackend.X86.CanonInstr.scalar code
LambekBackend.relative_fixup (head tail : LambekBackend.X86.Bytes) (t : LambekBackend.RelocTarget) :
    (LambekBackend.X86.relative head t tail).fixups = [{ off := List.length head, target := t }] ∧
      (LambekBackend.X86.relative head t tail).bytes.length = List.length head + 4 + List.length tail
LambekBackend.rebase_fixup (base : Nat) (f : LambekBackend.Fixup) :
    LambekBackend.Fixup.rebase base f =
      { off := base + f.off, target := f.target, addend := f.addend }
LambekBackend.rebase_fixup_compose (textBase funcBase : Nat) (f : LambekBackend.Fixup) :
    LambekBackend.Fixup.rebase textBase (LambekBackend.Fixup.rebase funcBase f) =
      LambekBackend.Fixup.rebase (textBase + funcBase) f
LambekBackend.encode_fixup_bounds (fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr)
    (c : LambekBackend.EncodedChunk) (h : LambekBackend.encodeInstr fid i = Except.ok c) :
    c.fixups = [] ∨ ∃ off t, c.fixups = [{ off := off, target := t }] ∧ off + 4 ≤ c.bytes.length
```
<!-- LeanOverview END LambekBackend.EncodeX86 -->

</details>

<details>
<summary><code>LambekBackend.DecodeX86</code></summary>

<!-- LeanOverview BEGIN LambekBackend.DecodeX86 -->
```text
LambekBackend.HwOp : Type
  | scalar (a : LambekBackend.X86.Atom) : LambekBackend.HwOp
  | rel (op : LambekBackend.X86.RelOp) (target : LambekBackend.RelocTarget) : LambekBackend.HwOp
  | vector (v : LambekBackend.X86.VecOp) : LambekBackend.HwOp
LambekBackend.DecodedChunk : Type
  ops : List LambekBackend.HwOp
  fixups : List LambekBackend.Fixup
LambekBackend.X86.CanonInstr.ops : LambekBackend.X86.CanonInstr → List LambekBackend.HwOp
LambekBackend.HwOp.xmms : LambekBackend.HwOp → List LambekBackend.X86Xmm
LambekBackend.EncodedChunk.append (a b : LambekBackend.EncodedChunk) : LambekBackend.EncodedChunk
LambekBackend.decodeChunk (c : LambekBackend.EncodedChunk) : Option LambekBackend.DecodedChunk
LambekBackend.decodeChunk_append (a b : LambekBackend.EncodedChunk)
    (x y : LambekBackend.DecodedChunk) (ha : LambekBackend.decodeChunk a = some x)
    (hb : LambekBackend.decodeChunk b = some y) :
    LambekBackend.decodeChunk (a.append b) =
      some
        { ops := x.ops ++ y.ops,
          fixups := x.fixups ++ List.map (LambekBackend.Fixup.rebase a.bytes.length) y.fixups }
LambekBackend.decodeChunk_encodeAt (frame : Option Nat) (i : LambekBackend.PhysInstr)
    (c : LambekBackend.EncodedChunk) (h : LambekBackend.X86.encodeAt frame i = Except.ok c) :
    LambekBackend.decodeChunk c =
      some { ops := (LambekBackend.X86.lower frame i).ops, fixups := c.fixups }
LambekBackend.decodeChunk_encodeInstr (fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr)
    (c : LambekBackend.EncodedChunk) (h : LambekBackend.encodeInstr fid i = Except.ok c) :
    LambekBackend.decodeChunk c =
      some { ops := (LambekBackend.X86.lower none i).ops, fixups := c.fixups }
LambekBackend.decode_system_fence_empty (fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr)
    (h : i.zeroByteFence = true) :
    LambekBackend.encodeInstr fid i = Except.ok { bytes := [] } ∧
      LambekBackend.decodeChunk { bytes := [] } = some { ops := [], fixups := [] } ∧
        (LambekBackend.X86.lower none i).ops = []
LambekBackend.no_xmm_in_scalar_decode (fid : LambekSpec.FuncId) (i : LambekBackend.PhysInstr)
    (c : LambekBackend.EncodedChunk) (d : LambekBackend.DecodedChunk)
    (sc : LambekBackend.X86.isScalar i = true) (enc : LambekBackend.encodeInstr fid i = Except.ok c)
    (dec : LambekBackend.decodeChunk c = some d) : List.flatMap LambekBackend.HwOp.xmms d.ops = []
```
<!-- LeanOverview END LambekBackend.DecodeX86 -->

</details>

<details>
<summary><code>LambekBackend.SeedX86Bridge</code></summary>

<!-- LeanOverview BEGIN LambekBackend.SeedX86Bridge -->
```text
LambekBackend.seedX86_solo_sound_verified {prog : LambekSpec.Prog} {q : LambekBackend.PhysProg}
    {types : LambekSpec.RawProgTypes} {ct : LambekSpec.ProgTypes} {sc : LambekSpec.ConcState}
    {r : LambekSpec.RawState} {lim : Nat} {rt : LambekBackend.SoloRuntimeContract}
    {mm : LambekSpec.RawMmioOracle} {cs : List LambekSpec.RawChoice} {o : LambekSpec.RawOutcome}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {m : LambekBackend.PhysMem} {rsp : UInt64} {f : LambekSpec.Func}
    (verified : LambekSpec.verifyProg prog = Except.ok ()) (solo : LambekSpec.Solo.Program prog)
    (closed : prog.externs = []) (lowered : LambekBackend.lowerSeedX86 prog = Except.ok q)
    (collect : LambekSpec.collectProgTypes prog = some ct)
    (built : LambekSpec.RawProgTypes.build prog = some types)
    (ic : LambekSpec.initConcState prog [] code start = some sc)
    (ir : LambekSpec.initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f) (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = []) (addresses : LambekSpec.CodeAddrsOk prog r.heap.codeAddrs)
    (image : LambekBackend.SeedHeap r.heap m rt.zone)
    (initial :
      ∀ (l : LambekSpec.Loc) (b : LambekSpec.AllocBlock),
        r.heap.getBlock l = some b → b.isStack = false)
    (budget :
      LambekBackend.PhysRunBudget prog q types mm rt lim cs r (LambekBackend.seedStart r m rsp))
    (done : (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim cs r).outcome? = some o) :
    ∃ out,
      LambekBackend.PhysExec q mm rt (LambekBackend.seedStart r m rsp) out ∧
        LambekBackend.SeedOutcome
          (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim cs r).heap o out
LambekBackend.seedX86_schedule_sound_verified {prog : LambekSpec.Prog} {q : LambekBackend.PhysProg}
    {types : LambekSpec.RawProgTypes} {ct : LambekSpec.ProgTypes} {sc : LambekSpec.ConcState}
    {r : LambekSpec.RawState} {lim : Nat} {rt : LambekBackend.SoloRuntimeContract}
    {mm : LambekSpec.RawMmioOracle} {o : LambekSpec.RawOutcome}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {m : LambekBackend.PhysMem} {rsp : UInt64} {f : LambekSpec.Func}
    {schedule : List LambekSpec.SchedChoice} (verified : LambekSpec.verifyProg prog = Except.ok ())
    (solo : LambekSpec.Solo.Program prog) (closed : prog.externs = [])
    (lowered : LambekBackend.lowerSeedX86 prog = Except.ok q)
    (collect : LambekSpec.collectProgTypes prog = some ct)
    (built : LambekSpec.RawProgTypes.build prog = some types)
    (ic : LambekSpec.initConcState prog [] code start = some sc)
    (ir : LambekSpec.initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f) (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = []) (addresses : LambekSpec.CodeAddrsOk prog r.heap.codeAddrs)
    (image : LambekBackend.SeedHeap r.heap m rt.zone)
    (initial :
      ∀ (l : LambekSpec.Loc) (b : LambekSpec.AllocBlock),
        r.heap.getBlock l = some b → b.isStack = false)
    (budget :
      LambekBackend.PhysRunBudget prog q types mm rt lim
        (List.map LambekSpec.SchedChoice.toRaw schedule) r (LambekBackend.seedStart r m rsp))
    (zero : ∀ (c : LambekSpec.SchedChoice), c ∈ schedule → c.tid = 0)
    (done :
      (LambekSpec.runSteps prog ct mm LambekSpec.noExtern lim sc schedule).outcome = some o.toConc) :
    ∃ out,
      LambekBackend.PhysExec q mm rt (LambekBackend.seedStart r m rsp) out ∧
        LambekBackend.SeedOutcome
          (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim
              (List.map LambekSpec.SchedChoice.toRaw schedule) r).heap
          o out
LambekBackend.seedX86_conc_solo_sound_verified {prog : LambekSpec.Prog} {q : LambekBackend.PhysProg}
    {types : LambekSpec.RawProgTypes} {ct : LambekSpec.ProgTypes} {sc : LambekSpec.ConcState}
    {r : LambekSpec.RawState} {lim : Nat} {rt : LambekBackend.SoloRuntimeContract}
    {mm : LambekSpec.RawMmioOracle} {o : LambekSpec.RawOutcome}
    {code : List (LambekSpec.FuncId × LambekSpec.PhysAddr)} {start : LambekSpec.PhysAddr}
    {m : LambekBackend.PhysMem} {rsp : UInt64} {f : LambekSpec.Func}
    (verified : LambekSpec.verifyProg prog = Except.ok ()) (solo : LambekSpec.Solo.Program prog)
    (closed : prog.externs = []) (lowered : LambekBackend.lowerSeedX86 prog = Except.ok q)
    (collect : LambekSpec.collectProgTypes prog = some ct)
    (built : LambekSpec.RawProgTypes.build prog = some types)
    (ic : LambekSpec.initConcState prog [] code start = some sc)
    (ir : LambekSpec.initRawState prog [] code start = some r)
    (main : prog.lookupFunc? prog.main = some f) (quant : f.quant = { }) (values : f.paramVals = [])
    (caps : f.paramCaps = []) (addresses : LambekSpec.CodeAddrsOk prog r.heap.codeAddrs)
    (image : LambekBackend.SeedHeap r.heap m rt.zone)
    (initial :
      ∀ (l : LambekSpec.Loc) (b : LambekSpec.AllocBlock),
        r.heap.getBlock l = some b → b.isStack = false)
    (budget :
      ∀ (cs : List LambekSpec.RawChoice),
        (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim cs r).outcome? = some o →
          LambekBackend.PhysRunBudget prog q types mm rt lim cs r (LambekBackend.seedStart r m rsp))
    (done :
      ∃ cs,
        (∀ (c : LambekSpec.SchedChoice), c ∈ cs → c.tid = 0) ∧
          (LambekSpec.runSteps prog ct mm LambekSpec.noExtern lim sc cs).outcome = some o.toConc) :
    ∃ cs out,
      (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim cs r).outcome? = some o ∧
        LambekBackend.PhysExec q mm rt (LambekBackend.seedStart r m rsp) out ∧
          LambekBackend.SeedOutcome
            (LambekSpec.runRaw prog types mm LambekSpec.noRawExtern lim cs r).heap o out
```
<!-- LeanOverview END LambekBackend.SeedX86Bridge -->

</details>

<details>
<summary><code>LambekBackend.AArch64Spec</code></summary>

<!-- LeanOverview BEGIN LambekBackend.AArch64Spec -->
```text
LambekBackend.A64Reg : Type
  | x0 : LambekBackend.A64Reg
  | x1 : LambekBackend.A64Reg
  | x2 : LambekBackend.A64Reg
  | x3 : LambekBackend.A64Reg
  | x4 : LambekBackend.A64Reg
  | x5 : LambekBackend.A64Reg
  | x6 : LambekBackend.A64Reg
  | x7 : LambekBackend.A64Reg
  | x8 : LambekBackend.A64Reg
  | x9 : LambekBackend.A64Reg
  | x10 : LambekBackend.A64Reg
  | x11 : LambekBackend.A64Reg
  | x12 : LambekBackend.A64Reg
  | x13 : LambekBackend.A64Reg
  | x14 : LambekBackend.A64Reg
  | x15 : LambekBackend.A64Reg
  | x16 : LambekBackend.A64Reg
  | x17 : LambekBackend.A64Reg
  | x18 : LambekBackend.A64Reg
  | x19 : LambekBackend.A64Reg
  | x20 : LambekBackend.A64Reg
  | x21 : LambekBackend.A64Reg
  | x22 : LambekBackend.A64Reg
  | x23 : LambekBackend.A64Reg
  | x24 : LambekBackend.A64Reg
  | x25 : LambekBackend.A64Reg
  | x26 : LambekBackend.A64Reg
  | x27 : LambekBackend.A64Reg
  | x28 : LambekBackend.A64Reg
  | x29 : LambekBackend.A64Reg
  | x30 : LambekBackend.A64Reg
LambekBackend.A64BaseReg : Type
  | reg (r : LambekBackend.A64Reg) : LambekBackend.A64BaseReg
  | sp : LambekBackend.A64BaseReg
LambekBackend.A64ValReg : Type
  | reg (r : LambekBackend.A64Reg) : LambekBackend.A64ValReg
  | xzr : LambekBackend.A64ValReg
LambekBackend.A64Cond : Type
  | eq : LambekBackend.A64Cond
  | ne : LambekBackend.A64Cond
  | cs : LambekBackend.A64Cond
  | cc : LambekBackend.A64Cond
  | mi : LambekBackend.A64Cond
  | pl : LambekBackend.A64Cond
  | vs : LambekBackend.A64Cond
  | vc : LambekBackend.A64Cond
  | hi : LambekBackend.A64Cond
  | ls : LambekBackend.A64Cond
  | ge : LambekBackend.A64Cond
  | lt : LambekBackend.A64Cond
  | gt : LambekBackend.A64Cond
  | le : LambekBackend.A64Cond
  | al : LambekBackend.A64Cond
  | nv : LambekBackend.A64Cond
LambekBackend.DmbOpt : Type
  | ishld : LambekBackend.DmbOpt
  | ishst : LambekBackend.DmbOpt
  | ish : LambekBackend.DmbOpt
  | sy : LambekBackend.DmbOpt
LambekBackend.A64Width : Type
  | w32 : LambekBackend.A64Width
  | w64 : LambekBackend.A64Width
LambekBackend.A64MemSize : Type
  | b8 : LambekBackend.A64MemSize
  | h16 : LambekBackend.A64MemSize
  | w32 : LambekBackend.A64MemSize
  | x64 : LambekBackend.A64MemSize
LambekBackend.A64RelocTarget : Type
  | label (id : Nat) : LambekBackend.A64RelocTarget
  | pc (fid : LambekSpec.FuncId) (idx : Nat) : LambekBackend.A64RelocTarget
  | func (fid : LambekSpec.FuncId) : LambekBackend.A64RelocTarget
  | static (id : Nat) (byteOff : Int) : LambekBackend.A64RelocTarget
  | runtime (name : String) : LambekBackend.A64RelocTarget
  | extern (id : Nat) (name : String) : LambekBackend.A64RelocTarget
LambekBackend.A64FixupKind : Type
  | branch26 : LambekBackend.A64FixupKind
  | cond19 : LambekBackend.A64FixupKind
  | adrp21 : LambekBackend.A64FixupKind
  | addLo12 : LambekBackend.A64FixupKind
LambekBackend.A64Fixup : Type
  off : Nat
  kind : LambekBackend.A64FixupKind
  target : LambekBackend.A64RelocTarget
LambekBackend.A64Chunk : Type
  bytes : List UInt8
  fixups : List LambekBackend.A64Fixup := []
LambekBackend.A64Instr : Type
  | addImm (w : LambekBackend.A64Width) (rd rn : LambekBackend.A64BaseReg) (imm12 : Nat)
      (shift12 : Bool) : LambekBackend.A64Instr
  | subImm (w : LambekBackend.A64Width) (rd rn : LambekBackend.A64BaseReg) (imm12 : Nat)
      (shift12 : Bool) : LambekBackend.A64Instr
  | addsImm (w : LambekBackend.A64Width) (rd : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (imm12 : Nat) (shift12 : Bool) : LambekBackend.A64Instr
  | subsImm (w : LambekBackend.A64Width) (rd : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (imm12 : Nat) (shift12 : Bool) : LambekBackend.A64Instr
  | movz (w : LambekBackend.A64Width) (rd : LambekBackend.A64ValReg) (imm16 hw : Nat)
      : LambekBackend.A64Instr
  | movk (w : LambekBackend.A64Width) (rd : LambekBackend.A64ValReg) (imm16 hw : Nat)
      : LambekBackend.A64Instr
  | movn (w : LambekBackend.A64Width) (rd : LambekBackend.A64ValReg) (imm16 hw : Nat)
      : LambekBackend.A64Instr
  | adr (rd : LambekBackend.A64ValReg) (imm21 : Int) : LambekBackend.A64Instr
  | adrp (rd : LambekBackend.A64ValReg) (imm21 : Int) : LambekBackend.A64Instr
  | addReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | subReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | addsReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | subsReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | andReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | andsReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | orrReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | eorReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | ornReg (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | lslv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | lsrv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | asrv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | rorv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | udiv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | sdiv (w : LambekBackend.A64Width) (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | clz (is64 : Bool) (rd rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | rbit (is64 : Bool) (rd rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | rev (is64 : Bool) (rd rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | rev16 (is64 : Bool) (rd rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | umulh (rd rn rm : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | smulh (rd rn rm : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | madd (w : LambekBackend.A64Width) (rd rn rm ra : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | msub (w : LambekBackend.A64Width) (rd rn rm ra : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | sbfm (w : LambekBackend.A64Width) (rd rn : LambekBackend.A64ValReg) (immr imms : Nat)
      : LambekBackend.A64Instr
  | ubfm (w : LambekBackend.A64Width) (rd rn : LambekBackend.A64ValReg) (immr imms : Nat)
      : LambekBackend.A64Instr
  | csel (w : LambekBackend.A64Width) (cond : LambekBackend.A64Cond)
      (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | csinc (w : LambekBackend.A64Width) (cond : LambekBackend.A64Cond)
      (rd rn rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | addExtSp (rd rn : LambekBackend.A64BaseReg) (rm : LambekBackend.A64ValReg)
      : LambekBackend.A64Instr
  | ldrUoff (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (imm12 : Nat) : LambekBackend.A64Instr
  | strUoff (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (imm12 : Nat) : LambekBackend.A64Instr
  | ldrswUoff (rt : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg) (imm12 : Nat)
      : LambekBackend.A64Instr
  | ldur (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (simm9 : Int) : LambekBackend.A64Instr
  | stur (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (simm9 : Int) : LambekBackend.A64Instr
  | ldrReg (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | strReg (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) (rm : LambekBackend.A64ValReg) : LambekBackend.A64Instr
  | stpOff (rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg) (simm7 : Int)
      : LambekBackend.A64Instr
  | ldpOff (rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg) (simm7 : Int)
      : LambekBackend.A64Instr
  | stpPre (rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg) (simm7 : Int)
      : LambekBackend.A64Instr
  | ldpPost (rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg) (simm7 : Int)
      : LambekBackend.A64Instr
  | b (imm26 : Int) : LambekBackend.A64Instr
  | bl (imm26 : Int) : LambekBackend.A64Instr
  | bCond (cond : LambekBackend.A64Cond) (imm19 : Int) : LambekBackend.A64Instr
  | cbz (w : LambekBackend.A64Width) (rt : LambekBackend.A64ValReg) (imm19 : Int)
      : LambekBackend.A64Instr
  | cbnz (w : LambekBackend.A64Width) (rt : LambekBackend.A64ValReg) (imm19 : Int)
      : LambekBackend.A64Instr
  | br (rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | blr (rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | ret (rn : LambekBackend.A64Reg) : LambekBackend.A64Instr
  | ldar (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) : LambekBackend.A64Instr
  | stlr (sz : LambekBackend.A64MemSize) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) : LambekBackend.A64Instr
  | ldxr (sz : LambekBackend.A64MemSize) (acquire : Bool) (rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) : LambekBackend.A64Instr
  | stxr (sz : LambekBackend.A64MemSize) (release : Bool) (rs rt : LambekBackend.A64ValReg)
      (rn : LambekBackend.A64BaseReg) : LambekBackend.A64Instr
  | ldxp (acquire : Bool) (rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg)
      : LambekBackend.A64Instr
  | stxp (release : Bool) (rs rt rt2 : LambekBackend.A64ValReg) (rn : LambekBackend.A64BaseReg)
      : LambekBackend.A64Instr
  | dmb (opt : LambekBackend.DmbOpt) : LambekBackend.A64Instr
  | isb : LambekBackend.A64Instr
  | yield : LambekBackend.A64Instr
  | nop : LambekBackend.A64Instr
  | svc (imm16 : Nat) : LambekBackend.A64Instr
  | brk (imm16 : Nat) : LambekBackend.A64Instr
LambekBackend.A64Reg.ofEncoding_encoding (r : LambekBackend.A64Reg) :
    LambekBackend.A64Reg.ofEncoding r.encoding = some r
```
<!-- LeanOverview END LambekBackend.AArch64Spec -->

</details>

<details>
<summary><code>LambekBackend.EncodeAArch64</code></summary>

<!-- LeanOverview BEGIN LambekBackend.EncodeAArch64 -->
```text
LambekBackend.encodeWord : LambekBackend.A64Instr → Except String Nat
LambekBackend.A64.encodeInstr (i : LambekBackend.A64Instr) : Except String (List UInt8)
LambekBackend.encodeWords (is : List LambekBackend.A64Instr) : Except String (List UInt8)
LambekBackend.A64Item : Type
  | raw (i : LambekBackend.A64Instr) : LambekBackend.A64Item
  | symBranch (link : Bool) (t : LambekBackend.A64RelocTarget) : LambekBackend.A64Item
  | symCond (cond : LambekBackend.A64Cond) (t : LambekBackend.A64RelocTarget)
      : LambekBackend.A64Item
  | symCbz (w : LambekBackend.A64Width) (nz : Bool) (rt : LambekBackend.A64ValReg)
      (t : LambekBackend.A64RelocTarget) : LambekBackend.A64Item
  | symAdrp (rd : LambekBackend.A64Reg) (t : LambekBackend.A64RelocTarget) : LambekBackend.A64Item
  | symAddLo12 (rd rn : LambekBackend.A64Reg) (t : LambekBackend.A64RelocTarget)
      : LambekBackend.A64Item
LambekBackend.encodeItems (items : List LambekBackend.A64Item) : Except String LambekBackend.A64Chunk
LambekBackend.patchBranch26 (word imm26 : Nat) : Nat
LambekBackend.patchCond19 (word imm19 : Nat) : Nat
LambekBackend.patchAdrp21 (word imm21 : Nat) : Nat
LambekBackend.patchAddLo12 (word addr : Nat) : Nat
```
<!-- LeanOverview END LambekBackend.EncodeAArch64 -->

</details>

<details>
<summary><code>LambekBackend.DecodeAArch64</code></summary>

<!-- LeanOverview BEGIN LambekBackend.DecodeAArch64 -->
```text
LambekBackend.decodeWord (word : Nat) : Option LambekBackend.A64Instr
LambekBackend.decodeBytes (bs : List UInt8) : Option LambekBackend.A64Instr
LambekBackend.decodeStream (bs : List UInt8) : Option (List LambekBackend.A64Instr)
LambekBackend.encodeWord_lt {i : LambekBackend.A64Instr} {w : Nat}
    (h : LambekBackend.encodeWord i = Except.ok w) : w < 4294967296
LambekBackend.decodeWord_encodeWord {i : LambekBackend.A64Instr} {w : Nat}
    (h : LambekBackend.encodeWord i = Except.ok w) : LambekBackend.decodeWord w = some i
LambekBackend.encodeWord_decodeWord {i : LambekBackend.A64Instr} {w : Nat}
    (h : LambekBackend.decodeWord w = some i) : LambekBackend.encodeWord i = Except.ok w
LambekBackend.decodeAArch64_encodeAArch64 {i : LambekBackend.A64Instr} {bs : List UInt8}
    (h : LambekBackend.A64.encodeInstr i = Except.ok bs) : LambekBackend.decodeBytes bs = some i
LambekBackend.decodeStream_encodeWords {is : List LambekBackend.A64Instr} {bs : List UInt8}
    (h : LambekBackend.encodeWords is = Except.ok bs) : LambekBackend.decodeStream bs = some is
LambekBackend.decodeChunkA64_encodeItems {items : List LambekBackend.A64Item}
    {c : LambekBackend.A64Chunk} (h : LambekBackend.encodeItems items = Except.ok c) :
    LambekBackend.decodeStream c.bytes = some (List.map LambekBackend.A64Item.placeholder items)
```
<!-- LeanOverview END LambekBackend.DecodeAArch64 -->

</details>

<details>
<summary><code>LambekBackend.SeedAArch64</code></summary>

<!-- LeanOverview BEGIN LambekBackend.SeedAArch64 -->
```text
LambekBackend.A64Func : Type
  id : LambekSpec.FuncId
  chunk : LambekBackend.A64Chunk
LambekBackend.A64Static : Type
  id : LambekBackend.StaticId
  align : Nat
  bytes : List UInt8
  relocs : List LambekSpec.StaticReloc
LambekBackend.A64Prog : Type
  main : LambekSpec.FuncId
  funcs : List LambekBackend.A64Func
  statics : List LambekBackend.A64Static
LambekBackend.lowerSeedAArch64 (p : LambekSpec.Prog) : Except String LambekBackend.A64Prog
```
<!-- LeanOverview END LambekBackend.SeedAArch64 -->

</details>

<details>
<summary><code>LambekBackend.RV32Spec</code></summary>

<!-- LeanOverview BEGIN LambekBackend.RV32Spec -->
```text
LambekBackend.RV32Reg : Type
  | x0 : LambekBackend.RV32Reg
  | x1 : LambekBackend.RV32Reg
  | x2 : LambekBackend.RV32Reg
  | x3 : LambekBackend.RV32Reg
  | x4 : LambekBackend.RV32Reg
  | x5 : LambekBackend.RV32Reg
  | x6 : LambekBackend.RV32Reg
  | x7 : LambekBackend.RV32Reg
  | x8 : LambekBackend.RV32Reg
  | x9 : LambekBackend.RV32Reg
  | x10 : LambekBackend.RV32Reg
  | x11 : LambekBackend.RV32Reg
  | x12 : LambekBackend.RV32Reg
  | x13 : LambekBackend.RV32Reg
  | x14 : LambekBackend.RV32Reg
  | x15 : LambekBackend.RV32Reg
  | x16 : LambekBackend.RV32Reg
  | x17 : LambekBackend.RV32Reg
  | x18 : LambekBackend.RV32Reg
  | x19 : LambekBackend.RV32Reg
  | x20 : LambekBackend.RV32Reg
  | x21 : LambekBackend.RV32Reg
  | x22 : LambekBackend.RV32Reg
  | x23 : LambekBackend.RV32Reg
  | x24 : LambekBackend.RV32Reg
  | x25 : LambekBackend.RV32Reg
  | x26 : LambekBackend.RV32Reg
  | x27 : LambekBackend.RV32Reg
  | x28 : LambekBackend.RV32Reg
  | x29 : LambekBackend.RV32Reg
  | x30 : LambekBackend.RV32Reg
  | x31 : LambekBackend.RV32Reg
LambekBackend.RV32Reg.ofEncoding_encoding (r : LambekBackend.RV32Reg) :
    LambekBackend.RV32Reg.ofEncoding r.encoding = some r
LambekBackend.RV32Cond.ofEncoding_encoding (r : LambekBackend.RV32Cond) :
    LambekBackend.RV32Cond.ofEncoding r.encoding = some r
LambekBackend.RV32Cond.invert_invert (c : LambekBackend.RV32Cond) : c.invert.invert = c
```
<!-- LeanOverview END LambekBackend.RV32Spec -->

</details>

<details>
<summary><code>LambekBackend.EncodeRV32</code></summary>

<!-- LeanOverview BEGIN LambekBackend.EncodeRV32 -->
```text
LambekBackend.encodeRV32Word : LambekBackend.RV32Instr → Except String Nat
LambekBackend.encodeRV32Bytes (i : LambekBackend.RV32Instr) : Except String (List UInt8)
LambekBackend.encodeRV32Words (is : List LambekBackend.RV32Instr) : Except String (List UInt8)
LambekBackend.encodeRV32Items (items : List LambekBackend.RV32Item) :
    Except String LambekBackend.RV32Chunk
LambekBackend.encodeRV32Word_lt {i : LambekBackend.RV32Instr} {w : Nat}
    (h : LambekBackend.encodeRV32Word i = Except.ok w) : w < 2 ^ 32
LambekBackend.encodeRV32Bytes_length {i : LambekBackend.RV32Instr} {bs : List UInt8}
    (h : LambekBackend.encodeRV32Bytes i = Except.ok bs) : bs.length = 4
```
<!-- LeanOverview END LambekBackend.EncodeRV32 -->

</details>

<details>
<summary><code>LambekBackend.DecodeRV32</code></summary>

<!-- LeanOverview BEGIN LambekBackend.DecodeRV32 -->
```text
LambekBackend.decodeRV32Word (word : Nat) : Option LambekBackend.RV32Instr
LambekBackend.decodeRV32Bytes (bs : List UInt8) : Option LambekBackend.RV32Instr
LambekBackend.decodeRV32Stream (bs : List UInt8) : Option (List LambekBackend.RV32Instr)
LambekBackend.decodeRV32Word_encodeRV32Word {i : LambekBackend.RV32Instr} {w : Nat}
    (h : LambekBackend.encodeRV32Word i = Except.ok w) : LambekBackend.decodeRV32Word w = some i
LambekBackend.encodeRV32Word_decodeRV32Word {i : LambekBackend.RV32Instr} {w : Nat}
    (h : LambekBackend.decodeRV32Word w = some i) : LambekBackend.encodeRV32Word i = Except.ok w
LambekBackend.decodeRV32Bytes_encodeRV32Bytes {i : LambekBackend.RV32Instr} {bs : List UInt8}
    (h : LambekBackend.encodeRV32Bytes i = Except.ok bs) : LambekBackend.decodeRV32Bytes bs = some i
LambekBackend.decodeRV32Stream_encodeRV32Words {is : List LambekBackend.RV32Instr} {bs : List UInt8}
    (h : LambekBackend.encodeRV32Words is = Except.ok bs) :
    LambekBackend.decodeRV32Stream bs = some is
LambekBackend.decodeChunkRV32_encodeItems {items : List LambekBackend.RV32Item}
    {c : LambekBackend.RV32Chunk} (h : LambekBackend.encodeRV32Items items = Except.ok c) :
    LambekBackend.decodeChunkRV32 c = some (List.map LambekBackend.RV32Item.placeholder items)
```
<!-- LeanOverview END LambekBackend.DecodeRV32 -->

</details>

<details>
<summary><code>LambekBackend.Thumb2Spec</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Thumb2Spec -->
```text
LambekBackend.T2ValReg : Type
  | r0 : LambekBackend.T2ValReg
  | r1 : LambekBackend.T2ValReg
  | r2 : LambekBackend.T2ValReg
  | r3 : LambekBackend.T2ValReg
  | r4 : LambekBackend.T2ValReg
  | r5 : LambekBackend.T2ValReg
  | r6 : LambekBackend.T2ValReg
  | r7 : LambekBackend.T2ValReg
  | r8 : LambekBackend.T2ValReg
  | r9 : LambekBackend.T2ValReg
  | r10 : LambekBackend.T2ValReg
  | r11 : LambekBackend.T2ValReg
  | r12 : LambekBackend.T2ValReg
  | lr : LambekBackend.T2ValReg
LambekBackend.T2Reg : Type
  | val (r : LambekBackend.T2ValReg) : LambekBackend.T2Reg
  | sp : LambekBackend.T2Reg
LambekBackend.T2Cond : Type
  | eq : LambekBackend.T2Cond
  | ne : LambekBackend.T2Cond
  | cs : LambekBackend.T2Cond
  | cc : LambekBackend.T2Cond
  | mi : LambekBackend.T2Cond
  | pl : LambekBackend.T2Cond
  | vs : LambekBackend.T2Cond
  | vc : LambekBackend.T2Cond
  | hi : LambekBackend.T2Cond
  | ls : LambekBackend.T2Cond
  | ge : LambekBackend.T2Cond
  | lt : LambekBackend.T2Cond
  | gt : LambekBackend.T2Cond
  | le : LambekBackend.T2Cond
LambekBackend.T2ValReg.ofEncoding_encoding (r : LambekBackend.T2ValReg) :
    LambekBackend.T2ValReg.ofEncoding r.encoding = some r
LambekBackend.T2Reg.ofEncoding_encoding (r : LambekBackend.T2Reg) :
    LambekBackend.T2Reg.ofEncoding r.encoding = some r
LambekBackend.T2Cond.ofEncoding_encoding (r : LambekBackend.T2Cond) :
    LambekBackend.T2Cond.ofEncoding r.encoding = some r
LambekBackend.T2Cond.invert_invert (c : LambekBackend.T2Cond) : c.invert.invert = c
```
<!-- LeanOverview END LambekBackend.Thumb2Spec -->

</details>

<details>
<summary><code>LambekBackend.EncodeThumb2</code></summary>

<!-- LeanOverview BEGIN LambekBackend.EncodeThumb2 -->
```text
LambekBackend.encodeT2Halfwords : LambekBackend.T2Instr → Except String LambekBackend.T2.Halfwords
LambekBackend.encodeT2Bytes (i : LambekBackend.T2Instr) : Except String (List UInt8)
LambekBackend.encodeT2_length {i : LambekBackend.T2Instr} {bs : List UInt8}
    (h : LambekBackend.encodeT2Bytes i = Except.ok bs) : bs.length = 2 * i.halfwords
```
<!-- LeanOverview END LambekBackend.EncodeThumb2 -->

</details>

<details>
<summary><code>LambekBackend.DecodeThumb2</code></summary>

<!-- LeanOverview BEGIN LambekBackend.DecodeThumb2 -->
```text
LambekBackend.decodeT2 (bs : List UInt8) : Option (LambekBackend.T2Instr × List UInt8)
LambekBackend.decodeT2_encodeT2 {i : LambekBackend.T2Instr} {bs : List UInt8}
    (h : LambekBackend.encodeT2Bytes i = Except.ok bs) (rest : List UInt8) :
    LambekBackend.decodeT2 (bs ++ rest) = some (i, rest)
LambekBackend.encodeT2_decodeT2 {i : LambekBackend.T2Instr} {bs rest : List UInt8}
    (h : LambekBackend.decodeT2 bs = some (i, rest)) :
    ∃ head, LambekBackend.encodeT2Bytes i = Except.ok head ∧ bs = head ++ rest
```
<!-- LeanOverview END LambekBackend.DecodeThumb2 -->

</details>

<details>
<summary><code>LambekBackend.Native.VecX86</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Native.VecX86 -->
```text
LambekBackend.encodeVecX86 : LambekBackend.VecX86Instr → LambekBackend.X86.Bytes
LambekBackend.decodeVecX86 (bs : LambekBackend.X86.Bytes) :
    Option (LambekBackend.VecX86Instr × LambekBackend.X86.Bytes)
LambekBackend.decodeVecX86_encodeVecX86 (i : LambekBackend.VecX86Instr)
    (rest : LambekBackend.X86.Bytes) :
    LambekBackend.decodeVecX86 (LambekBackend.encodeVecX86 i ++ rest) = some (i, rest)
LambekBackend.encodeVecX86_prefix_injective {i j : LambekBackend.VecX86Instr}
    {xs ys : LambekBackend.X86.Bytes}
    (h : LambekBackend.encodeVecX86 i ++ xs = LambekBackend.encodeVecX86 j ++ ys) : i = j ∧ xs = ys
LambekBackend.encodeVecX86_nonempty (i : LambekBackend.VecX86Instr) :
    LambekBackend.encodeVecX86 i ≠ []
```
<!-- LeanOverview END LambekBackend.Native.VecX86 -->

</details>

<details>
<summary><code>LambekBackend.Native.VecAArch64</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Native.VecAArch64 -->
```text
LambekBackend.encodeVecA64 (i : LambekBackend.VecA64Instr) : UInt32
LambekBackend.encodeVecA64Bytes (i : LambekBackend.VecA64Instr) : List UInt8
LambekBackend.decodeVecA64 (w : UInt32) : Option LambekBackend.VecA64Instr
LambekBackend.decodeVecA64Bytes : List UInt8 → Option (LambekBackend.VecA64Instr × List UInt8)
LambekBackend.decodeVecA64_encodeVecA64 (i : LambekBackend.VecA64Instr) :
    LambekBackend.decodeVecA64 (LambekBackend.encodeVecA64 i) = some i
LambekBackend.encodeVecA64_decodeVecA64 {w : UInt32} {i : LambekBackend.VecA64Instr}
    (h : LambekBackend.decodeVecA64 w = some i) : LambekBackend.encodeVecA64 i = w
LambekBackend.decodeVecA64Bytes_encodeVecA64Bytes (i : LambekBackend.VecA64Instr)
    (rest : List UInt8) :
    LambekBackend.decodeVecA64Bytes (LambekBackend.encodeVecA64Bytes i ++ rest) = some (i, rest)
LambekBackend.encodeVecA64Bytes_decodeVecA64Bytes {bs rest : List UInt8}
    {i : LambekBackend.VecA64Instr} (h : LambekBackend.decodeVecA64Bytes bs = some (i, rest)) :
    LambekBackend.encodeVecA64Bytes i ++ rest = bs
```
<!-- LeanOverview END LambekBackend.Native.VecAArch64 -->

</details>

<details>
<summary><code>LambekBackend.Native.V1V2</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Native.V1V2 -->
```text
LambekBackend.checkISel_ok {arch : LambekBackend.ArchId} {src : LambekSpec.Prog}
    {dst : LambekBackend.CapMachProg} {cert : LambekBackend.CertLivePlan}
    (h : LambekBackend.checkISel arch src dst cert = true) :
    LambekSpec.verifyProg src = Except.ok () ∧
      LambekBackend.V1.wellFormed arch src dst = true ∧
        ∃ ref,
          LambekBackend.selectProg arch src dst.deadArms dst.certLive = Except.ok ref ∧
            LambekBackend.V2.Rewrites (LambekBackend.V2.trace ref)
                (LambekBackend.scheduleBasis ref dst) ∧
              LambekBackend.V2.Exchanges (LambekBackend.scheduleBasis ref dst)
                (LambekBackend.V2.trace dst)
LambekBackend.checkSched_exchanges {arch : LambekBackend.ArchId}
    {before after : LambekBackend.CapMachProg}
    (h : LambekBackend.checkSched arch before after = true) :
    LambekBackend.V2.Rewrites (LambekBackend.V2.trace before)
        (LambekBackend.scheduleBasis before after) ∧
      LambekBackend.V2.Exchanges (LambekBackend.scheduleBasis before after)
        (LambekBackend.V2.trace after)
LambekBackend.checkSched_preserves_deps {arch : LambekBackend.ArchId}
    {before after : LambekBackend.CapMachProg} (h : LambekBackend.checkSched arch before after = true)
    {x y : LambekBackend.V2.Event} (dep : x.hazard y = true) :
    LambekBackend.V2.pair x y (LambekBackend.scheduleBasis before after) =
      LambekBackend.V2.pair x y (LambekBackend.V2.trace after)
LambekBackend.checkSched_preserves_roach_motel {arch : LambekBackend.ArchId}
    {before after : LambekBackend.CapMachProg} (h : LambekBackend.checkSched arch before after = true)
    {x : LambekBackend.V2.Event} (barrier : x.free = false) (y : LambekBackend.V2.Event) :
    LambekBackend.V2.pair x y (LambekBackend.scheduleBasis before after) =
      LambekBackend.V2.pair x y (LambekBackend.V2.trace after)
LambekBackend.checkSched_preserves_regdep {arch : LambekBackend.ArchId}
    {before after : LambekBackend.CapMachProg} (h : LambekBackend.checkSched arch before after = true)
    (i : LambekBackend.CapMachInstr) (y : LambekBackend.V2.Event) :
    LambekBackend.V2.pair (LambekBackend.V2.Event.instr i true) y
        (LambekBackend.scheduleBasis before after) =
      LambekBackend.V2.pair (LambekBackend.V2.Event.instr i true) y (LambekBackend.V2.trace after)
```
<!-- LeanOverview END LambekBackend.Native.V1V2 -->

</details>

<details>
<summary><code>LambekBackend.Native.V3V4</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Native.V3V4 -->
```text
LambekBackend.checkSpill_preserves_ro_remat {before : LambekBackend.CapMachProg}
    {after : LambekBackend.MSSAProg} (h : LambekBackend.checkSpill before after = true)
    {src : LambekBackend.CapMachFunc} {f : LambekBackend.MSSAFunc}
    (hf : (src, f) ∈ before.funcs.zip after.funcs) {x : LambekBackend.MVReg}
    {q : LambekBackend.RematRecipe} (hr : (x, q) ∈ LambekBackend.V3.reloads f.spilledExpr) :
    (x, q) ∈ f.roRemat ∧ (x, q) ∈ (LambekBackend.eraseFunc src).roRemat
LambekBackend.checkAlloc_no_interference {p : LambekBackend.MSSAProg}
    (h : LambekBackend.checkAlloc p = true) {f : LambekBackend.MSSAFunc} (hf : f ∈ p.funcs)
    {pt : LambekBackend.RegAlloc.Point} (hp : pt ∈ LambekBackend.RegAlloc.liveness p.arch f)
    {xs : List LambekBackend.MVReg} (hs : xs ∈ LambekBackend.V4.cliques pt)
    {x y : LambekBackend.MVReg} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    LambekBackend.V4.separate (LambekBackend.RegAlloc.homes f) x y = true
LambekBackend.checkAlloc_respects_abi {p : LambekBackend.MSSAProg}
    (h : LambekBackend.checkAlloc p = true) {f : LambekBackend.MSSAFunc} (hf : f ∈ p.funcs) :
    LambekBackend.V4.respectsABI p f (LambekBackend.RegAlloc.liveness p.arch f)
          (LambekBackend.RegAlloc.homes f) =
        true ∧
      ∀ (pt : LambekBackend.RegAlloc.Point),
        pt ∈ LambekBackend.RegAlloc.liveness p.arch f →
          pt.cross = true →
            ∀ (x : Nat),
              x ∈ pt.through →
                ∀ (r : LambekBackend.NativeReg),
                  LambekBackend.RegAlloc.regAt (LambekBackend.RegAlloc.homes f) x = some r →
                    r ∈ (LambekBackend.targetABI p.arch f.cc).calleeSaved
LambekBackend.verifySW_balanced {p : LambekBackend.MSSAProg} (h : LambekBackend.verifySW p = true)
    {f : LambekBackend.MSSAFunc} (hf : f ∈ p.funcs) {pt : LambekBackend.RegAlloc.Point}
    (hp : pt ∈ LambekBackend.RegAlloc.liveness p.arch f) :
    (∀ (r : LambekBackend.NativeReg),
        r ∈
            LambekBackend.RegAlloc.writes (LambekBackend.targetABI p.arch f.cc) f.classes
              (LambekBackend.RegAlloc.homes f) pt →
          r ∈ LambekBackend.SW.savedAt f.shrinkWrap pt) ∧
      LambekBackend.SW.restoredAt f.shrinkWrap pt =
        if pt.terminal = true then (LambekBackend.SW.savedAt f.shrinkWrap pt).reverse else []
```
<!-- LeanOverview END LambekBackend.Native.V3V4 -->

</details>

<details>
<summary><code>LambekBackend.Native.V5</code></summary>

<!-- LeanOverview BEGIN LambekBackend.Native.V5 -->
```text
LambekBackend.compileNative (arch : LambekBackend.ArchId) (p : LambekSpec.Prog)
    (deadArms : LambekBackend.DeadSites := []) (runOpt : Bool := true)
    (certLive : LambekBackend.CertLivePlan := []) : Except String LambekBackend.NativeArtifact
LambekBackend.compileNativeCertified (arch : LambekBackend.ArchId) (p : LambekSpec.Prog)
    (deadArms : LambekBackend.DeadSites := []) (runOpt : Bool := true)
    (certLive : LambekBackend.CertLivePlan := []) : Except String LambekBackend.NativeArtifact
LambekBackend.compileNative_sound {arch : LambekBackend.ArchId} {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative arch p dead opt cert = Except.ok out) :
    have res := if opt = true then LambekSpec.Passes.fullOptWithPlan p cert else (p, cert);
    LambekSpec.verifyProg p = Except.ok () ∧
      out.optimized = res.fst ∧
        LambekSpec.verifyProg out.optimized = Except.ok () ∧
          LambekBackend.selectProg arch out.optimized dead res.snd = Except.ok out.selected ∧
            LambekBackend.checkISel arch out.optimized out.selected res.snd = true ∧
              out.scheduled = LambekBackend.scheduleProg out.selected ∧
                LambekBackend.checkSched arch out.selected out.scheduled = true ∧
                  LambekBackend.allocateProg out.scheduled = Except.ok out.allocated ∧
                    LambekBackend.checkSpill out.scheduled out.allocated = true ∧
                      LambekBackend.checkAlloc out.allocated = true ∧
                        LambekBackend.verifySW out.allocated = true ∧
                          LambekBackend.lowerProg out.allocated = Except.ok out.phys ∧
                            LambekBackend.checkPhys arch out.allocated out.phys = true
LambekBackend.compileNativeCertified_sound {arch : LambekBackend.ArchId} {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNativeCertified arch p dead opt cert = Except.ok out) :
    have res := if opt = true then LambekSpec.Passes.fullOptWithPlan p cert else (p, cert);
    LambekSpec.verifyProg p = Except.ok () ∧
      out.optimized = res.fst ∧
        LambekSpec.verifyProg out.optimized = Except.ok () ∧
          out.scheduled = LambekBackend.scheduleProg out.selected false ∧
            LambekBackend.checkMach out.optimized out.allocated res.snd = true ∧
              LambekBackend.checkPhys arch out.allocated out.phys = true
LambekBackend.compileNative_checked {arch : LambekBackend.ArchId} {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative arch p dead opt cert = Except.ok out) :
    LambekBackend.checkPhys arch out.allocated out.phys = true
LambekBackend.compileNative_zero_ghosts {arch : LambekBackend.ArchId} {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative arch p dead opt cert = Except.ok out) :
    LambekBackend.V5.zeroGhosts out.phys = true
LambekBackend.compileNative_zero_lse_aarch64 {p : LambekSpec.Prog} {dead : LambekBackend.DeadSites}
    {opt : Bool} {cert : LambekBackend.CertLivePlan} {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative LambekBackend.ArchId.aarch64 p dead opt cert = Except.ok out) :
    LambekBackend.V5.zeroLSE out.phys = true
LambekBackend.compileNative_regdep_zero_barrier_aarch64 {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative LambekBackend.ArchId.aarch64 p dead opt cert = Except.ok out) :
    LambekBackend.V5.regdepZeroBarrier out.allocated out.phys = true
LambekBackend.compileNative_regdep_zero_barrier_thumbv8m {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative LambekBackend.ArchId.thumbv8m p dead opt cert = Except.ok out) :
    LambekBackend.V5.regdepZeroBarrier out.allocated out.phys = true
LambekBackend.compileNative_regdep_zero_barrier_riscv32 {p : LambekSpec.Prog}
    {dead : LambekBackend.DeadSites} {opt : Bool} {cert : LambekBackend.CertLivePlan}
    {out : LambekBackend.NativeArtifact}
    (h : LambekBackend.compileNative LambekBackend.ArchId.riscv32 p dead opt cert = Except.ok out) :
    LambekBackend.V5.regdepZeroBarrier out.allocated out.phys = true
```
<!-- LeanOverview END LambekBackend.Native.V5 -->

</details>

<details>
<summary><code>LambekBackend.EmitWasm</code></summary>

<!-- LeanOverview BEGIN LambekBackend.EmitWasm -->
```text
LambekBackend.emitWasm (p : LambekSpec.Prog)
    (certLive : List (LambekSpec.FuncId × List Nat × Nat) := []) : Except String (List UInt8)
LambekBackend.emitWasm_checked_input {p : LambekSpec.Prog}
    {certLive : List (LambekSpec.FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : LambekBackend.emitWasm p certLive = Except.ok bytes) :
    LambekSpec.verifyProg p = Except.ok () ∧ LambekSpec.ListPrefix LambekBackend.Wasm.header bytes
LambekBackend.emitWasm_verified {p : LambekSpec.Prog}
    {certLive : List (LambekSpec.FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : LambekBackend.emitWasm p certLive = Except.ok bytes) :
    LambekSpec.verifyProg p = Except.ok () ∧ LambekSpec.ListPrefix LambekBackend.Wasm.header bytes
```
<!-- LeanOverview END LambekBackend.EmitWasm -->

</details>

<details>
<summary><code>LambekBackend.PhysMachineTSOProof</code></summary>

<!-- LeanOverview BEGIN LambekBackend.PhysMachineTSOProof -->
```text
LambekBackend.readTso_empty (m : LambekBackend.PhysMem) (a : LambekSpec.PhysAddr)
    (w : LambekSpec.IntWidth) : LambekBackend.readTso m [] a w = m.read a w
LambekBackend.readTso_own_write (m : LambekBackend.PhysMem) (buf : List LambekBackend.StoreEntry)
    (a : LambekSpec.PhysAddr) (w : LambekSpec.IntWidth) (v : UInt64) :
    LambekBackend.readTso m (buf ++ [{ addr := a, bytes := LambekSpec.encodeLE w v }]) a w =
      some (w.trunc64 v)
LambekBackend.flush_preserves_self_read (m : LambekBackend.PhysMem) (e : LambekBackend.StoreEntry)
    (buf : List LambekBackend.StoreEntry) (a : LambekSpec.PhysAddr) (w : LambekSpec.IntWidth) :
    LambekBackend.readTso (e.commit m) buf a w = LambekBackend.readTso m (e :: buf) a w
LambekBackend.readTso_disjoint_write (m : LambekBackend.PhysMem)
    (buf : List LambekBackend.StoreEntry) (a : LambekSpec.PhysAddr) (w : LambekSpec.IntWidth)
    (e : LambekBackend.StoreEntry) (h : e.away a w.byteWidth) :
    LambekBackend.readTso m (buf ++ [e]) a w = LambekBackend.readTso m buf a w
LambekBackend.tso_solo_collapse {p : LambekBackend.PhysProg} {t : LambekBackend.TsoThread}
    {m : LambekBackend.PhysMem} {tr : List UInt64} {a : LambekBackend.TsoAction}
    {s : LambekBackend.TsoState}
    (h : LambekBackend.TsoStep p { mem := m, threads := [t], trace := tr } a s) :
    ∃ v,
      s.threads = [v] ∧
        (a = LambekBackend.TsoAction.issue t.tid ∧
            LambekBackend.stepSC p (t.observe m tr) = some (v.observe s.mem s.trace) ∨
          a = LambekBackend.TsoAction.flush t.tid ∧ t.observe m tr = v.observe s.mem s.trace)
LambekBackend.tso_solo_trace_eq {p : LambekBackend.PhysProg} {s u : LambekBackend.TsoState}
    {t : LambekBackend.TsoThread} (steps : LambekBackend.TsoSteps p s u) (solo : s.threads = [t]) :
    ∃ o,
      LambekBackend.TsoSCSteps p (t.observe s.mem s.trace) o ∧
        o.trace = u.trace ∧ ∃ v, u.threads = [v] ∧ o = v.observe u.mem u.trace
LambekBackend.sb_relaxed_reorders_in_tso :
    ∃ s,
      LambekBackend.TsoSteps (LambekBackend.TsoLitmus.sb false) (LambekBackend.TsoLitmus.initial 1)
          s ∧
        LambekBackend.TsoLitmus.zeroZero 2 s
LambekBackend.sb_mfence_forbids_zero_zero {s : LambekBackend.TsoState}
    (steps :
      LambekBackend.TsoSteps (LambekBackend.TsoLitmus.sb true) (LambekBackend.TsoLitmus.initial 1)
        s) :
    ¬LambekBackend.TsoLitmus.zeroZero 3 s
LambekBackend.mp_tso_forbids_stale_read {s : LambekBackend.TsoState}
    (steps : LambekBackend.TsoSteps LambekBackend.TsoLitmus.mp (LambekBackend.TsoLitmus.initial 42) s)
    {l r : LambekBackend.TsoThread} (eq : s.threads = [l, r]) (done : r.phys.pc.snd = 3) :
    ¬(r.phys.gprs.rdx = 1 ∧ r.phys.gprs.rax = 0)
```
<!-- LeanOverview END LambekBackend.PhysMachineTSOProof -->

</details>

<details>
<summary><code>LambekBackend.PhysMachineA64</code></summary>

<!-- LeanOverview BEGIN LambekBackend.PhysMachineA64 -->
```text
LambekBackend.a64_llsc_atomic_cas_progress (p : LambekBackend.A64Pool) (t : LambekBackend.A64Thread)
    (m : LambekBackend.A64Msg) (rt rs : LambekBackend.A64Reg) (ds : LambekBackend.RegDep)
    (desired : UInt64) (acq rel : Bool) (latest : p.latest m.addr = some m) :
    have u := t.receive m (LambekBackend.A64ValReg.reg rt) acq true ds;
    have win := LambekBackend.a64Stxr p u m.addr m.size (LambekBackend.A64ValReg.reg rs) desired rel;
    u.gprs rt = m.val ∧
      u.excl = some (m.addr, m.id) ∧
        win.thread.gprs rs = 0 ∧
          win.thread.excl = none ∧
            win.history p =
                { id := p.clock + 1, addr := m.addr, val := LambekBackend.a64Value m.size desired,
                    relView := if rel = true then u.view else u.storeView, size := m.size } ::
                  p ∧
              ∀ (q : LambekBackend.A64Pool) (n : LambekBackend.A64Msg),
                q.latest m.addr = some n →
                  n.id ≠ m.id →
                    have lose :=
                      LambekBackend.a64Stxr q u m.addr m.size (LambekBackend.A64ValReg.reg rs) desired
                        rel;
                    lose.thread.gprs rs = 1 ∧ lose.thread.excl = none ∧ lose.history q = q
LambekBackend.a64_mp_relaxed_allows_stale :
    ∃ s,
      LambekBackend.A64Steps (LambekBackend.A64Litmus.initial false false) s ∧
        ∃ l r,
          s.threads = [l, r] ∧
            r.pc = 2 ∧ r.gprs LambekBackend.A64Reg.x4 = 1 ∧ r.gprs LambekBackend.A64Reg.x5 = 0
LambekBackend.a64_mp_stlr_regdep_forbids_stale {s : LambekBackend.A64State}
    (steps : LambekBackend.A64Steps (LambekBackend.A64Litmus.initial true true) s)
    {l r : LambekBackend.A64Thread} (eq : s.threads = [l, r]) (done : r.pc = 2)
    (ptr : r.gprs LambekBackend.A64Reg.x4 = 8) : r.gprs LambekBackend.A64Reg.x5 = 42
```
<!-- LeanOverview END LambekBackend.PhysMachineA64 -->

</details>
