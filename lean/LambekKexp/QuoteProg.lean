import Lean
import LambekKexp.KexpEmit
import LambekKernel.KexpParse
import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.SimdArith
import LambekSpec.Index
import LambekSpec.Syntax
import LambekSpec.CodecBin
import LambekProof.DeadBranch

/-! Host-side reflection of the closed certificate type. Only the resulting
expression crosses the kernel boundary. All constructor parameters (including
the pool sort) are explicit and all universe arguments are closed. -/

namespace LambekKexp
open Lean LambekSpec
open LambekKernel.Kexp

-- Keep these overrides local. In particular, a String can also occur inside
-- a product nested in ModuleIface, not just as the name of an extern.
local instance : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
local instance : ToExpr UInt8 :=
  ⟨fun b => mkApp (mkConst ``UInt8.ofNat) (toExpr b.toNat), mkConst ``UInt8⟩
local instance : ToExpr UInt64 :=
  ⟨fun w => mkApp (mkConst ``UInt64.ofNat) (toExpr w.toNat), mkConst ``UInt64⟩
local instance : ToExpr String :=
  ⟨fun s => mkApp (mkConst ``String.ofList) (toExpr s.toList), mkConst ``String⟩

/-- Each leaf has at most 32 cons cells. Split by index so that neither
building the tree nor quoting its leaves traverses a long cons spine. -/
def quoteBytes (bs : List UInt8) : Lean.Expr :=
  let bytes := bs.toArray
  go bytes bytes.size 0 bytes.size
where
  go (bytes : Array UInt8) : Nat → Nat → Nat → Lean.Expr
    | 0, lo, hi => toExpr (bytes.extract lo hi).toList
    | fuel + 1, lo, hi =>
      if hi - lo ≤ 32 then toExpr (bytes.extract lo hi).toList else
      let mid := (lo + hi) / 2
      mkApp3 (mkConst ``List.append [0]) (mkConst ``UInt8)
        (go bytes fuel lo mid) (go bytes fuel mid hi)

-- Both oddness fields reduce to 1 = 1. Bounds reduce by Nat.ble on
-- literals. Keep the computed power proportional to the numerator even
-- for a tiny share with a very large exponent.
private def oddProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 1)

private def trueProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def leProof (n m : Lean.Expr) :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) n m trueProof

instance : ToExpr PosDyadicCoeff where
  toTypeExpr := mkConst ``PosDyadicCoeff
  toExpr c :=
    let exp := match c.exp with
      | .ofNat n => mkApp (mkConst ``Int.ofNat) (toExpr n)
      | .negSucc n => mkApp (mkConst ``Int.negSucc) (toExpr n)
    mkApp3 (mkConst ``PosDyadicCoeff.mk) (toExpr c.num) exp oddProof

instance : ToExpr PosDyadic where
  toTypeExpr := mkConst ``PosDyadic
  toExpr d :=
    let n := toExpr d.num
    let e := toExpr d.exp
    let k := toExpr (min d.exp (d.num.log2 + 1))
    let two := mkRawNatLit 2
    let pow := mkApp (mkConst ``Nat.pow) two
    let pos := mkApp (mkConst ``Nat.zero_lt_succ) (mkRawNatLit 1)
    let mono := mkApp5 (mkConst ``Nat.pow_le_pow_right) two pos k e (leProof k e)
    let bound := mkApp5 (mkConst ``Nat.le_trans) n (mkApp pow k) (mkApp pow e)
      (leProof n (mkApp pow k)) mono
    mkApp4 (mkConst ``PosDyadic.mk) n e oddProof bound

private abbrev TermPair := Nat × PosDyadicCoeff

private def termKey (x : Lean.Expr) :=
  mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Nat) (mkConst ``PosDyadicCoeff) x

private def termRel :=
  let bind := mkLambda .anonymous .default (toTypeExpr TermPair)
  bind (bind (mkApp2 (mkConst ``Nat.lt) (termKey (.bvar 1)) (termKey (.bvar 0))))

/-- Prove `∀ x ∈ tail, key < x.1` axiom-free via `List.Mem.rec` on the
definitional conjunction `AllLt l := List.rec True (fun y _ ih => key < y.1 ∧ ih) l`. -/
private def smallerThanTail (key : Nat) (xs : List TermPair) (tail : Lean.Expr) : Lean.Expr :=
  let α := toTypeExpr TermPair
  let bind := mkLambda .anonymous .default
  let prop := mkSort 0
  let ltKey := fun y => mkApp2 (mkConst ``Nat.lt) (toExpr key) (termKey y)
  let allLtStep := bind α (bind (toTypeExpr (List TermPair)) (bind prop
    (mkApp2 (mkConst ``And) (ltKey (.bvar 2)) (.bvar 0))))
  let allLt := fun l => mkApp5 (mkConst ``List.rec [1, 0]) α
    (bind (toTypeExpr (List TermPair)) prop) (mkConst ``True) allLtStep l
  -- Under x : TermPair (#1), mem : List.Mem x tail (#0):
  let motive := bind (toTypeExpr (List TermPair))
    (bind (mkApp3 (mkConst ``List.Mem [0]) α (.bvar 2) (.bvar 0))
      (mkForall .anonymous .default (allLt (.bvar 1)) (ltKey (.bvar 4))))
  let headCase := bind (toTypeExpr (List TermPair))
    (bind (allLt (mkApp3 (mkConst ``List.cons [0]) α (.bvar 2) (.bvar 0)))
      (mkApp3 (mkConst ``And.left) (ltKey (.bvar 3)) (allLt (.bvar 1)) (.bvar 0)))
  let tailCase := bind α
    (bind (toTypeExpr (List TermPair))
      (bind (mkApp3 (mkConst ``List.Mem [0]) α (.bvar 3) (.bvar 0))
        (bind (mkForall .anonymous .default (allLt (.bvar 1)) (ltKey (.bvar 5)))
          (bind (allLt (mkApp3 (mkConst ``List.cons [0]) α (.bvar 3) (.bvar 2)))
            (mkApp (.bvar 1)
              (mkApp3 (mkConst ``And.right) (ltKey (.bvar 4)) (allLt (.bvar 3)) (.bvar 0)))))))
  let allProof := xs.foldr (fun y (ys, proof) =>
    let ye := toExpr y
    let cons := mkApp3 (mkConst ``List.cons [0]) α ye ys
    let ltP := leProof (toExpr (key + 1)) (toExpr y.1)
    (cons, mkApp4 (mkConst ``And.intro) (ltKey ye) (allLt ys) ltP proof))
    (toExpr ([] : List TermPair), mkConst ``True.intro)
  let mem := mkApp3 (mkConst ``List.Mem [0]) α (.bvar 0) tail
  let recApp := mkApp7 (mkConst ``List.Mem.rec [0]) α (.bvar 1) motive headCase tailCase tail (.bvar 0)
  bind α (bind mem (mkApp recApp allProof.2))

private def quoteTerms (xs : List TermPair) : Lean.Expr × Lean.Expr :=
  let α := toTypeExpr TermPair
  let rec go : List TermPair → Lean.Expr × Lean.Expr
    | [] => (toExpr ([] : List TermPair), mkApp2 (mkConst ``List.Pairwise.nil [0]) α termRel)
    | x :: rest =>
      let (tail, sorted) := go rest
      let head := toExpr x
      let cons := mkApp3 (mkConst ``List.cons [0]) α head tail
      (cons, mkApp6 (mkConst ``List.Pairwise.cons [0]) α termRel head tail
        (smallerThanTail x.1 rest tail) sorted)
  go xs

instance : ToExpr ShareExpr where
  toTypeExpr := mkConst ``ShareExpr
  toExpr s :=
    let c := toExpr s.const
    let (terms, sorted) := quoteTerms s.terms
    let isSome := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``PosDyadic) c
    let left := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) isSome (mkConst ``Bool.true)
    let right := mkApp3 (mkConst ``Ne [1]) (toTypeExpr (List TermPair)) terms
      (toExpr ([] : List TermPair))
    let nonempty := match s.terms with
      | [] => mkApp3 (mkConst ``Or.inl) left right trueProof
      | x :: xs =>
        let h := mkApp3 (mkConst ``List.cons_ne_nil [0]) (toTypeExpr TermPair) (toExpr x) (toExpr xs)
        mkApp3 (mkConst ``Or.inr) left right h
    mkApp4 (mkConst ``ShareExpr.mk) c terms sorted nonempty

instance : ToExpr IntWidth where
  toTypeExpr := mkConst ``IntWidth
  toExpr
    | .u8 => mkConst ``IntWidth.u8
    | .u16 => mkConst ``IntWidth.u16
    | .u32 => mkConst ``IntWidth.u32
    | .u64 => mkConst ``IntWidth.u64

instance : ToExpr FloatWidth where
  toTypeExpr := mkConst ``FloatWidth
  toExpr
    | .f32 => mkConst ``FloatWidth.f32
    | .f64 => mkConst ``FloatWidth.f64

instance : ToExpr SimdWidth where
  toTypeExpr := mkConst ``SimdWidth
  toExpr
    | .v128 => mkConst ``SimdWidth.v128
    | .v256 => mkConst ``SimdWidth.v256
    | .v512 => mkConst ``SimdWidth.v512

instance : ToExpr SimdShape where
  toTypeExpr := mkConst ``SimdShape
  toExpr v := mkAppN (mkConst ``SimdShape.mk) #[
    toExpr v.width, toExpr v.lane]

instance : ToExpr BitsRep where
  toTypeExpr := mkConst ``BitsRep
  toExpr
    | .int w => mkAppN (mkConst ``BitsRep.int) #[toExpr w]
    | .vec sh => mkAppN (mkConst ``BitsRep.vec) #[toExpr sh]
    | .float w => mkAppN (mkConst ``BitsRep.float) #[toExpr w]

instance : ToExpr WordWidth where
  toTypeExpr := mkConst ``WordWidth
  toExpr
    | .w32 => mkConst ``WordWidth.w32
    | .w64 => mkConst ``WordWidth.w64

instance : ToExpr UnOp where
  toTypeExpr := mkConst ``UnOp
  toExpr
    | .bnot w => mkAppN (mkConst ``UnOp.bnot) #[toExpr w]
    | .trunc w => mkAppN (mkConst ``UnOp.trunc) #[toExpr w]
    | .sext w => mkAppN (mkConst ``UnOp.sext) #[toExpr w]
    | .clz w => mkAppN (mkConst ``UnOp.clz) #[toExpr w]
    | .ctz w => mkAppN (mkConst ``UnOp.ctz) #[toExpr w]
    | .bswap w => mkAppN (mkConst ``UnOp.bswap) #[toExpr w]
    | .popcnt w => mkAppN (mkConst ``UnOp.popcnt) #[toExpr w]

instance : ToExpr AluOp where
  toTypeExpr := mkConst ``AluOp
  toExpr
    | .add => mkConst ``AluOp.add
    | .sub => mkConst ``AluOp.sub
    | .mul => mkConst ``AluOp.mul
    | .umulhi => mkConst ``AluOp.umulhi
    | .smulhi => mkConst ``AluOp.smulhi
    | .and => mkConst ``AluOp.and
    | .or => mkConst ``AluOp.or
    | .xor => mkConst ``AluOp.xor
    | .shl => mkConst ``AluOp.shl
    | .shr => mkConst ``AluOp.shr
    | .sar => mkConst ``AluOp.sar
    | .rol => mkConst ``AluOp.rol
    | .ror => mkConst ``AluOp.ror
    | .eq => mkConst ``AluOp.eq
    | .lt => mkConst ``AluOp.lt
    | .le => mkConst ``AluOp.le
    | .slt => mkConst ``AluOp.slt
    | .sle => mkConst ``AluOp.sle

instance : ToExpr EffectKind where
  toTypeExpr := mkConst ``EffectKind
  toExpr
    | .io => mkConst ``EffectKind.io
    | .exit => mkConst ``EffectKind.exit
    | .mmio => mkConst ``EffectKind.mmio
    | .tau => mkConst ``EffectKind.tau
    | .sync => mkConst ``EffectKind.sync

instance : ToExpr IsaFeat where
  toTypeExpr := mkConst ``IsaFeat
  toExpr
    | .cx16 => mkConst ``IsaFeat.cx16
    | .avx2 => mkConst ``IsaFeat.avx2
    | .fma3 => mkConst ``IsaFeat.fma3
    | .avx512 => mkConst ``IsaFeat.avx512
    | .neon => mkConst ``IsaFeat.neon
    | .ssse3 => mkConst ``IsaFeat.ssse3
    | .pclmul => mkConst ``IsaFeat.pclmul
    | .vpclmul => mkConst ``IsaFeat.vpclmul
    | .vnni => mkConst ``IsaFeat.vnni
    | .popcnt => mkConst ``IsaFeat.popcnt

instance : ToExpr SyncOrder where
  toTypeExpr := mkConst ``SyncOrder
  toExpr
    | .relaxed => mkConst ``SyncOrder.relaxed
    | .acquire => mkConst ``SyncOrder.acquire
    | .release => mkConst ``SyncOrder.release
    | .acqRel => mkConst ``SyncOrder.acqRel
    | .seqCst => mkConst ``SyncOrder.seqCst

instance : ToExpr SyncScope where
  toTypeExpr := mkConst ``SyncScope
  toExpr
    | .system => mkConst ``SyncScope.system
    | .dma => mkConst ``SyncScope.dma

instance : ToExpr SyncFenceKind where
  toTypeExpr := mkConst ``SyncFenceKind
  toExpr
    | .acquire => mkConst ``SyncFenceKind.acquire
    | .release => mkConst ``SyncFenceKind.release
    | .acqRel => mkConst ``SyncFenceKind.acqRel
    | .seqCst => mkConst ``SyncFenceKind.seqCst
    | .storeStore => mkConst ``SyncFenceKind.storeStore

instance : ToExpr AtomicRmwOp where
  toTypeExpr := mkConst ``AtomicRmwOp
  toExpr
    | .xchg => mkConst ``AtomicRmwOp.xchg
    | .add => mkConst ``AtomicRmwOp.add
    | .sub => mkConst ``AtomicRmwOp.sub
    | .and => mkConst ``AtomicRmwOp.and
    | .or => mkConst ``AtomicRmwOp.or
    | .xor => mkConst ``AtomicRmwOp.xor

instance : ToExpr CallConv where
  toTypeExpr := mkConst ``CallConv
  toExpr
    | .fast => mkConst ``CallConv.fast
    | .sysv => mkConst ``CallConv.sysv
    | .bare => mkConst ``CallConv.bare

instance : ToExpr StaticReloc where
  toTypeExpr := mkConst ``StaticReloc
  toExpr
    | .fnPtr off fid => mkAppN (mkConst ``StaticReloc.fnPtr) #[toExpr off, toExpr fid]
    | .staticPtr off sid byteOff =>
      mkAppN (mkConst ``StaticReloc.staticPtr) #[toExpr off, toExpr sid, toExpr byteOff]

instance : ToExpr SimdBinOp where
  toTypeExpr := mkConst ``SimdBinOp
  toExpr
    | .add => mkConst ``SimdBinOp.add
    | .sub => mkConst ``SimdBinOp.sub
    | .and => mkConst ``SimdBinOp.and
    | .or => mkConst ``SimdBinOp.or
    | .xor => mkConst ``SimdBinOp.xor
    | .umin => mkConst ``SimdBinOp.umin
    | .umax => mkConst ``SimdBinOp.umax
    | .smin => mkConst ``SimdBinOp.smin
    | .smax => mkConst ``SimdBinOp.smax
    | .eq => mkConst ``SimdBinOp.eq
    | .lt => mkConst ``SimdBinOp.lt
    | .slt => mkConst ``SimdBinOp.slt
    | .hadd => mkConst ``SimdBinOp.hadd
    | .mul => mkConst ``SimdBinOp.mul
    | .andnot => mkConst ``SimdBinOp.andnot
    | .uaddSat => mkConst ``SimdBinOp.uaddSat
    | .usubSat => mkConst ``SimdBinOp.usubSat
    | .saddSat => mkConst ``SimdBinOp.saddSat
    | .ssubSat => mkConst ``SimdBinOp.ssubSat
    | .umulhi => mkConst ``SimdBinOp.umulhi
    | .smulhi => mkConst ``SimdBinOp.smulhi

instance : ToExpr SimdShiftOp where
  toTypeExpr := mkConst ``SimdShiftOp
  toExpr
    | .shl => mkConst ``SimdShiftOp.shl
    | .shr => mkConst ``SimdShiftOp.shr
    | .sar => mkConst ``SimdShiftOp.sar

instance : ToExpr SimdOp where
  toTypeExpr := mkConst ``SimdOp
  toExpr
    | .bin op sh => mkAppN (mkConst ``SimdOp.bin) #[toExpr op, toExpr sh]
    | .shift op sh => mkAppN (mkConst ``SimdOp.shift) #[toExpr op, toExpr sh]
    | .splat sh => mkAppN (mkConst ``SimdOp.splat) #[toExpr sh]
    | .extract sh idx => mkAppN (mkConst ``SimdOp.extract) #[toExpr sh, toExpr idx]
    | .insert sh idx => mkAppN (mkConst ``SimdOp.insert) #[toExpr sh, toExpr idx]
    | .hsum sh => mkAppN (mkConst ``SimdOp.hsum) #[toExpr sh]
    | .bitcast fromSh toSh => mkAppN (mkConst ``SimdOp.bitcast) #[toExpr fromSh, toExpr toSh]
    | .permute w => mkAppN (mkConst ``SimdOp.permute) #[toExpr w]
    | .alignr w imm => mkAppN (mkConst ``SimdOp.alignr) #[toExpr w, toExpr imm]
    | .clmul w imm => mkAppN (mkConst ``SimdOp.clmul) #[toExpr w, toExpr imm]
    | .bitmask sh => mkAppN (mkConst ``SimdOp.bitmask) #[toExpr sh]
    | .widen w lane signed hi =>
      mkAppN (mkConst ``SimdOp.widen) #[toExpr w, toExpr lane, toExpr signed, toExpr hi]
    | .narrow w lane satSigned =>
      mkAppN (mkConst ``SimdOp.narrow) #[toExpr w, toExpr lane, toExpr satSigned]
    | .dot4 w signedB => mkAppN (mkConst ``SimdOp.dot4) #[toExpr w, toExpr signedB]
    | .select w => mkAppN (mkConst ``SimdOp.select) #[toExpr w]

instance {P : Type} [ToExpr P] : ToExpr (NomMap P) where
  toTypeExpr := mkApp (mkConst ``NomMap) (toTypeExpr P)
  toExpr v := mkAppN (mkConst ``NomMap.mk) #[
    toTypeExpr P, toExpr v.cell, toExpr v.pool, toExpr v.brand, toExpr v.pack, toExpr v.handle,
    toExpr v.stack]

instance : ToExpr DeclPool where
  toTypeExpr := mkConst ``DeclPool
  toExpr
    | .static => mkConst ``DeclPool.static
    | .param idx => mkAppN (mkConst ``DeclPool.param) #[toExpr idx]

instance : ToExpr PackPool where
  toTypeExpr := mkConst ``PackPool
  toExpr
    | .static => mkConst ``PackPool.static
    | .param idx => mkAppN (mkConst ``PackPool.param) #[toExpr idx]
    | .local r => mkAppN (mkConst ``PackPool.local) #[toExpr r]

instance : ToExpr PoolRef where
  toTypeExpr := mkConst ``PoolRef
  toExpr
    | .static => mkConst ``PoolRef.static
    | .var r => mkAppN (mkConst ``PoolRef.var) #[toExpr r]

instance : ToExpr PosExpr where
  toTypeExpr := mkConst ``PosExpr
  toExpr
    | .var p => mkAppN (mkConst ``PosExpr.var) #[toExpr p]
    | .offset p k => mkAppN (mkConst ``PosExpr.offset) #[toExpr p, toExpr k]

instance : ToExpr ReadPerm where
  toTypeExpr := mkConst ``ReadPerm
  toExpr
    | .share s => mkAppN (mkConst ``ReadPerm.share) #[toExpr s]
    | .imm => mkConst ``ReadPerm.imm

instance : ToExpr MemPerm where
  toTypeExpr := mkConst ``MemPerm
  toExpr
    | .uninit => mkConst ``MemPerm.uninit
    | .read p => mkAppN (mkConst ``MemPerm.read) #[toExpr p]

instance : ToExpr PoolMode where
  toTypeExpr := mkConst ``PoolMode
  toExpr
    | .rw => mkConst ``PoolMode.rw
    | .ro sync => mkAppN (mkConst ``PoolMode.ro) #[toExpr sync]

instance {P : Type} [ToExpr P] : ToExpr (PackOwner P) where
  toTypeExpr := mkApp (mkConst ``PackOwner) (toTypeExpr P)
  toExpr
    | .own => mkAppN (mkConst ``PackOwner.own) #[toTypeExpr P]
    | .ro r => mkAppN (mkConst ``PackOwner.ro) #[toTypeExpr P, toExpr r]

instance : ToExpr NomQuant where
  toTypeExpr := mkConst ``NomQuant
  toExpr v := mkAppN (mkConst ``NomQuant.mk) #[
    toExpr v.cells, toExpr v.pools, toExpr v.packs, toExpr v.handles, toExpr v.pos]

instance : ToExpr ExistsWits where
  toTypeExpr := mkConst ``ExistsWits
  toExpr v := mkAppN (mkConst ``ExistsWits.mk) #[
    toExpr v.cells, toExpr v.pools, toExpr v.packs, toExpr v.handles, toExpr v.pos]

instance : ToExpr FuncQuant where
  toTypeExpr := mkConst ``FuncQuant
  toExpr v := mkAppN (mkConst ``FuncQuant.mk) #[
    toExpr v.forallNoms, toExpr v.forallPos, toExpr v.forallShares, toExpr v.existsQuant]

instance : ToExpr CallSubst where
  toTypeExpr := mkConst ``CallSubst
  toExpr v := mkAppN (mkConst ``CallSubst.mk) #[
    toExpr v.cells, toExpr v.pools, toExpr v.brands, toExpr v.packs, toExpr v.handles,
    toExpr v.pos, toExpr v.shares]

instance {P : Type} [ToExpr P] : ToExpr (Owner P) where
  toTypeExpr := mkApp (mkConst ``Owner) (toTypeExpr P)
  toExpr
    | .cell c => mkAppN (mkConst ``Owner.cell) #[toTypeExpr P, toExpr c]
    | .pool r dep => mkAppN (mkConst ``Owner.pool) #[toTypeExpr P, toExpr r, toExpr dep]

instance : ToExpr SlotRep where
  toTypeExpr := mkConst ``SlotRep
  toExpr
    | .word isNz => mkAppN (mkConst ``SlotRep.word) #[toExpr isNz]
    | .ptr => mkConst ``SlotRep.ptr
    | .optPtr => mkConst ``SlotRep.optPtr

instance : ToExpr DiscSpec where
  toTypeExpr := mkConst ``DiscSpec
  toExpr
    | .unit => mkConst ``DiscSpec.unit
    | .tag off w => mkAppN (mkConst ``DiscSpec.tag) #[toExpr off, toExpr w]
    | .nicheZero off => mkAppN (mkConst ``DiscSpec.nicheZero) #[toExpr off]

instance : ToExpr PackDisc where
  toTypeExpr := mkConst ``PackDisc
  toExpr
    | .unit => mkConst ``PackDisc.unit
    | .tag => mkConst ``PackDisc.tag
    | .nicheNull idx => mkAppN (mkConst ``PackDisc.nicheNull) #[toExpr idx]
    | .nicheZero idx => mkAppN (mkConst ``PackDisc.nicheZero) #[toExpr idx]

instance {P : Type} [ToExpr P] : ToExpr (ElemTy P) where
  toTypeExpr := mkApp (mkConst ``ElemTy) (toTypeExpr P)
  toExpr
    | .bits rep align1 => mkAppN (mkConst ``ElemTy.bits) #[toTypeExpr P, toExpr rep, toExpr align1]
    | .data tid pools => mkAppN (mkConst ``ElemTy.data) #[toTypeExpr P, toExpr tid, toExpr pools]
    | .pack pid pools reps =>
      mkAppN (mkConst ``ElemTy.pack) #[toTypeExpr P, toExpr pid, toExpr pools, toExpr reps]

instance : ToExpr FieldLayout where
  toTypeExpr := mkConst ``FieldLayout
  toExpr v := mkAppN (mkConst ``FieldLayout.mk) #[
    toExpr v.off, toExpr v.ty]

instance : ToExpr ArmLayout where
  toTypeExpr := mkConst ``ArmLayout
  toExpr v := mkAppN (mkConst ``ArmLayout.mk) #[
    toExpr v.fields, toExpr v.pads]

instance : ToExpr ContainerLayout where
  toTypeExpr := mkConst ``ContainerLayout
  toExpr v := mkAppN (mkConst ``ContainerLayout.mk) #[
    toExpr v.byteSize, toExpr v.align, toExpr v.disc, toExpr v.arms, toExpr v.poolArity]

instance {P : Type} [ToExpr P] : ToExpr (AtomicTy P) where
  toTypeExpr := mkApp (mkConst ``AtomicTy) (toTypeExpr P)
  toExpr
    | .scalar w => mkAppN (mkConst ``AtomicTy.scalar) #[toTypeExpr P, toExpr w]
    | .pair128 tid => mkAppN (mkConst ``AtomicTy.pair128) #[toTypeExpr P, toExpr tid]
    | .ptr pid pools => mkAppN (mkConst ``AtomicTy.ptr) #[toTypeExpr P, toExpr pid, toExpr pools]

instance {P : Type} [ToExpr P] : ToExpr (ValTy P) where
  toTypeExpr := mkApp (mkConst ``ValTy) (toTypeExpr P)
  toExpr
    | .bits rep => mkAppN (mkConst ``ValTy.bits) #[toTypeExpr P, toExpr rep]
    | .nz => mkAppN (mkConst ``ValTy.nz) #[toTypeExpr P]
    | .fnPtr sid => mkAppN (mkConst ``ValTy.fnPtr) #[toTypeExpr P, toExpr sid]
    | .closure r sid envPoolIdx extraPools =>
      mkAppN (mkConst ``ValTy.closure) #[toTypeExpr P, toExpr r, toExpr sid, toExpr envPoolIdx,
        toExpr extraPools]
    | .mmioPtr w => mkAppN (mkConst ``ValTy.mmioPtr) #[toTypeExpr P, toExpr w]
    | .ptr ty o lo hi =>
      mkAppN (mkConst ``ValTy.ptr) #[toTypeExpr P, toExpr ty, toExpr o, toExpr lo, toExpr hi]
    | .len stride lo hi =>
      mkAppN (mkConst ``ValTy.len) #[toTypeExpr P, toExpr stride, toExpr lo, toExpr hi]
    | .idx stride lo hi =>
      mkAppN (mkConst ``ValTy.idx) #[toTypeExpr P, toExpr stride, toExpr lo, toExpr hi]
    | .cut stride lo hi =>
      mkAppN (mkConst ``ValTy.cut) #[toTypeExpr P, toExpr stride, toExpr lo, toExpr hi]
    | .isOne stride lo hi =>
      mkAppN (mkConst ``ValTy.isOne) #[toTypeExpr P, toExpr stride, toExpr lo, toExpr hi]
    | .eqPos p1 p2 => mkAppN (mkConst ``ValTy.eqPos) #[toTypeExpr P, toExpr p1, toExpr p2]
    | .ltPos lo hi => mkAppN (mkConst ``ValTy.ltPos) #[toTypeExpr P, toExpr lo, toExpr hi]
    | .align c p a => mkAppN (mkConst ``ValTy.align) #[toTypeExpr P, toExpr c, toExpr p, toExpr a]
    | .packTag pid pools pv owner =>
      mkAppN (mkConst ``ValTy.packTag) #[toTypeExpr P, toExpr pid, toExpr pools, toExpr pv,
        toExpr owner]
    | .packSlot pid pools pv idx dep owner =>
      mkAppN (mkConst ``ValTy.packSlot) #[toTypeExpr P, toExpr pid, toExpr pools, toExpr pv,
        toExpr idx, toExpr dep, toExpr owner]
    | .threadId hVar => mkAppN (mkConst ``ValTy.threadId) #[toTypeExpr P, toExpr hVar]

instance {P : Type} [ToExpr P] : ToExpr (CapTy P) where
  toTypeExpr := mkApp (mkConst ``CapTy) (toTypeExpr P)
  toExpr
    | .mem ty c lo hi m =>
      mkAppN (mkConst ``CapTy.mem) #[toTypeExpr P, toExpr ty, toExpr c, toExpr lo, toExpr hi,
        toExpr m]
    | .pad c lo hi m =>
      mkAppN (mkConst ``CapTy.pad) #[toTypeExpr P, toExpr c, toExpr lo, toExpr hi, toExpr m]
    | .tagTok tid armIdx c lo hi discOff discLen m =>
      mkAppN (mkConst ``CapTy.tagTok) #[toTypeExpr P, toExpr tid, toExpr armIdx, toExpr c,
        toExpr lo, toExpr hi, toExpr discOff, toExpr discLen, toExpr m]
    | .base c lo hi => mkAppN (mkConst ``CapTy.base) #[toTypeExpr P, toExpr c, toExpr lo, toExpr hi]
    | .poolCap r p mode =>
      mkAppN (mkConst ``CapTy.poolCap) #[toTypeExpr P, toExpr r, toExpr p, toExpr mode]
    | .poolDead r => mkAppN (mkConst ``CapTy.poolDead) #[toTypeExpr P, toExpr r]
    | .reclaim r ty c lo hi m =>
      mkAppN (mkConst ``CapTy.reclaim) #[toTypeExpr P, toExpr r, toExpr ty, toExpr c, toExpr lo,
        toExpr hi, toExpr m]
    | .brand r => mkAppN (mkConst ``CapTy.brand) #[toTypeExpr P, toExpr r]
    | .packCap pid pools pv =>
      mkAppN (mkConst ``CapTy.packCap) #[toTypeExpr P, toExpr pid, toExpr pools, toExpr pv]
    | .stackTop depth s => mkAppN (mkConst ``CapTy.stackTop) #[toTypeExpr P, toExpr depth, toExpr s]
    | .stackFrame c lo hi prevDepth paddedBytes align prev next =>
      mkAppN (mkConst ``CapTy.stackFrame) #[toTypeExpr P, toExpr c, toExpr lo, toExpr hi,
        toExpr prevDepth, toExpr paddedBytes, toExpr align, toExpr prev, toExpr next]
    | .effect e => mkAppN (mkConst ``CapTy.effect) #[toTypeExpr P, toExpr e]
    | .feat f => mkAppN (mkConst ``CapTy.feat) #[toTypeExpr P, toExpr f]
    | .opaque oid tag p send =>
      mkAppN (mkConst ``CapTy.opaque) #[toTypeExpr P, toExpr oid, toExpr tag, toExpr p, toExpr send]
    | .atomic ty c lo hi p =>
      mkAppN (mkConst ``CapTy.atomic) #[toTypeExpr P, toExpr ty, toExpr c, toExpr lo, toExpr hi,
        toExpr p]
    | .threadHandle hVar f subst =>
      mkAppN (mkConst ``CapTy.threadHandle) #[toTypeExpr P, toExpr hVar, toExpr f, toExpr subst]

instance : ToExpr PackArm where
  toTypeExpr := mkConst ``PackArm
  toExpr v := mkAppN (mkConst ``PackArm.mk) #[
    toExpr v.existsQuant, toExpr v.valTypes, toExpr v.zeroValWits, toExpr v.hiddenCaps]

instance : ToExpr PackDecl where
  toTypeExpr := mkConst ``PackDecl
  toExpr v := mkAppN (mkConst ``PackDecl.mk) #[
    toExpr v.poolArity, toExpr v.disc, toExpr v.slotCount, toExpr v.arms, toExpr v.isSend,
    toExpr v.isSync]

instance : ToExpr FuncSig where
  toTypeExpr := mkConst ``FuncSig
  toExpr v := mkAppN (mkConst ``FuncSig.mk) #[
    toExpr v.quant, toExpr v.paramVals, toExpr v.paramCaps, toExpr v.retVals, toExpr v.retCaps]

instance : ToExpr StaticDecl where
  toTypeExpr := mkConst ``StaticDecl
  toExpr v := mkAppN (mkConst ``StaticDecl.mk) #[
    toExpr v.id, toExpr v.align, toExpr v.elemTy, quoteBytes v.bytes, toExpr v.relocs]

instance : ToExpr ExternDecl where
  toTypeExpr := mkConst ``ExternDecl
  toExpr v := mkAppN (mkConst ``ExternDecl.mk) #[
    toExpr v.id, toExpr v.cc, toExpr v.name, toExpr v.sig, toExpr v.stackBytes]

instance : ToExpr PureOp where
  toTypeExpr := mkConst ``PureOp
  toExpr
    | .const w val => mkAppN (mkConst ``PureOp.const) #[toExpr w, toExpr val]
    | .toWord => mkConst ``PureOp.toWord
    | .unop op => mkAppN (mkConst ``PureOp.unop) #[toExpr op]
    | .alu op => mkAppN (mkConst ``PureOp.alu) #[toExpr op]
    | .divNz isRem isSigned => mkAppN (mkConst ``PureOp.divNz) #[toExpr isRem, toExpr isSigned]
    | .ptrAddr => mkConst ``PureOp.ptrAddr
    | .ptrEq => mkConst ``PureOp.ptrEq
    | .simd op featCaps => mkAppN (mkConst ``PureOp.simd) #[toExpr op, toExpr featCaps]
    | .select w => mkAppN (mkConst ``PureOp.select) #[toExpr w]

instance : ToExpr GhostOp where
  toTypeExpr := mkConst ``GhostOp
  toExpr
    | .castPosVal dst eqReg src sym =>
      mkAppN (mkConst ``GhostOp.castPosVal) #[toExpr dst, toExpr eqReg, toExpr src, toExpr sym]
    | .castPosCap eqReg sym inCap outCap =>
      mkAppN (mkConst ``GhostOp.castPosCap) #[toExpr eqReg, toExpr sym, toExpr inCap, toExpr outCap]
    | .alignWeaken dst src a =>
      mkAppN (mkConst ``GhostOp.alignWeaken) #[toExpr dst, toExpr src, toExpr a]
    | .alignStep dst alignReg lenReg =>
      mkAppN (mkConst ``GhostOp.alignStep) #[toExpr dst, toExpr alignReg, toExpr lenReg]
    | .memSplit inCap outLo outHi lenLo lenHi =>
      mkAppN (mkConst ``GhostOp.memSplit) #[toExpr inCap, toExpr outLo, toExpr outHi, toExpr lenLo,
        toExpr lenHi]
    | .joinMem capLo capHi outCap =>
      mkAppN (mkConst ``GhostOp.joinMem) #[toExpr capLo, toExpr capHi, toExpr outCap]
    | .splitCap inCap out1 out2 s1 s2 =>
      mkAppN (mkConst ``GhostOp.splitCap) #[toExpr inCap, toExpr out1, toExpr out2, toExpr s1,
        toExpr s2]
    | .joinCap cap1 cap2 outCap =>
      mkAppN (mkConst ``GhostOp.joinCap) #[toExpr cap1, toExpr cap2, toExpr outCap]
    | .dupImm inCap out1 out2 =>
      mkAppN (mkConst ``GhostOp.dupImm) #[toExpr inCap, toExpr out1, toExpr out2]
    | .dropImm inCap => mkAppN (mkConst ``GhostOp.dropImm) #[toExpr inCap]
    | .splitFields inCap one outFields outPads =>
      mkAppN (mkConst ``GhostOp.splitFields) #[toExpr inCap, toExpr one, toExpr outFields,
        toExpr outPads]
    | .joinFields tid c m inFields inPads one outCap pools =>
      mkAppN (mkConst ``GhostOp.joinFields) #[toExpr tid, toExpr c, toExpr m, toExpr inFields,
        toExpr inPads, toExpr one, toExpr outCap, toExpr pools]
    | .splitUninitVariant tid armIdx inCap one outTag outFields outPads =>
      mkAppN (mkConst ``GhostOp.splitUninitVariant) #[toExpr tid, toExpr armIdx, toExpr inCap,
        toExpr one, toExpr outTag, toExpr outFields, toExpr outPads]
    | .dropTag inTag outTag => mkAppN (mkConst ``GhostOp.dropTag) #[toExpr inTag, toExpr outTag]
    | .joinVariant tid armIdx c m inTag inFields inPads one outCap pools =>
      mkAppN (mkConst ``GhostOp.joinVariant) #[toExpr tid, toExpr armIdx, toExpr c, toExpr m,
        toExpr inTag, toExpr inFields, toExpr inPads, toExpr one, toExpr outCap, toExpr pools]
    | .padUninit inCap outCap => mkAppN (mkConst ``GhostOp.padUninit) #[toExpr inCap, toExpr outCap]
    | .uninitPad inCap outCap m =>
      mkAppN (mkConst ``GhostOp.uninitPad) #[toExpr inCap, toExpr outCap, toExpr m]
    | .dropMem inCap outCap => mkAppN (mkConst ``GhostOp.dropMem) #[toExpr inCap, toExpr outCap]
    | .emptyMem toShare inCap outCap =>
      mkAppN (mkConst ``GhostOp.emptyMem) #[toExpr toShare, toExpr inCap, toExpr outCap]
    | .castMem targetTy dstPtr ptr alignR lenR inCap outCap =>
      mkAppN (mkConst ``GhostOp.castMem) #[toExpr targetTy, toExpr dstPtr, toExpr ptr,
        toExpr alignR, toExpr lenR, toExpr inCap, toExpr outCap]
    | .uncastMem dstPtr ptr caps =>
      mkAppN (mkConst ``GhostOp.uncastMem) #[toExpr dstPtr, toExpr ptr, toExpr caps]
    | .brandNew r outCap => mkAppN (mkConst ``GhostOp.brandNew) #[toExpr r, toExpr outCap]
    | .dropBrand cv => mkAppN (mkConst ``GhostOp.dropBrand) #[toExpr cv]
    | .poolNew r outCap mode =>
      mkAppN (mkConst ``GhostOp.poolNew) #[toExpr r, toExpr outCap, toExpr mode]
    | .staticCap outCap => mkAppN (mkConst ``GhostOp.staticCap) #[toExpr outCap]
    | .deposit dstPtr poolCap ptr memCap outReclaim =>
      mkAppN (mkConst ``GhostOp.deposit) #[toExpr dstPtr, toExpr poolCap, toExpr ptr, toExpr memCap,
        toExpr outReclaim]
    | .reclaimUninit poolCap memCap outReclaim =>
      mkAppN (mkConst ``GhostOp.reclaimUninit) #[toExpr poolCap, toExpr memCap, toExpr outReclaim]
    | .joinReclaim capLo capHi outCap =>
      mkAppN (mkConst ``GhostOp.joinReclaim) #[toExpr capLo, toExpr capHi, toExpr outCap]
    | .reclaimSplit inCap outLo outHi lenLo lenHi =>
      mkAppN (mkConst ``GhostOp.reclaimSplit) #[toExpr inCap, toExpr outLo, toExpr outHi,
        toExpr lenLo, toExpr lenHi]
    | .poolDestroy poolCap outDead =>
      mkAppN (mkConst ``GhostOp.poolDestroy) #[toExpr poolCap, toExpr outDead]
    | .redeem deadCap reclaimCap outMem =>
      mkAppN (mkConst ``GhostOp.redeem) #[toExpr deadCap, toExpr reclaimCap, toExpr outMem]
    | .promoteAtomic ptr one src tgtPool dst =>
      mkAppN (mkConst ``GhostOp.promoteAtomic) #[toExpr ptr, toExpr one, toExpr src, toExpr tgtPool,
        toExpr dst]
    | .demoteAtomic ptr one src tgtPool dst =>
      mkAppN (mkConst ``GhostOp.demoteAtomic) #[toExpr ptr, toExpr one, toExpr src, toExpr tgtPool,
        toExpr dst]

instance : ToExpr MemOp where
  toTypeExpr := mkConst ``MemOp
  toExpr
    | .load ptr one cap tgtPools featCap dsts outPack =>
      mkAppN (mkConst ``MemOp.load) #[toExpr ptr, toExpr one, toExpr cap, toExpr tgtPools,
        toExpr featCap, toExpr dsts, toExpr outPack]
    | .store ptr one cap tgtPools featCap vals =>
      mkAppN (mkConst ``MemOp.store) #[toExpr ptr, toExpr one, toExpr cap, toExpr tgtPools,
        toExpr featCap, toExpr vals]
    | .put ptr one inCap outCap tgtPools featCap vals inPackCap =>
      mkAppN (mkConst ``MemOp.put) #[toExpr ptr, toExpr one, toExpr inCap, toExpr outCap,
        toExpr tgtPools, toExpr featCap, toExpr vals, toExpr inPackCap]
    | .take ptr one inCap outCap tgtPools featCap dsts outPack =>
      mkAppN (mkConst ``MemOp.take) #[toExpr ptr, toExpr one, toExpr inCap, toExpr outCap,
        toExpr tgtPools, toExpr featCap, toExpr dsts, toExpr outPack]
    | .putTag tid armIdx ptr one inTag outTag =>
      mkAppN (mkConst ``MemOp.putTag) #[toExpr tid, toExpr armIdx, toExpr ptr, toExpr one,
        toExpr inTag, toExpr outTag]
    | .mkPack pid pools armIdx pv wits tagDst slotDsts capDst valArgs zeroWitArgs capArgs =>
      mkAppN (mkConst ``MemOp.mkPack) #[toExpr pid, toExpr pools, toExpr armIdx, toExpr pv,
        toExpr wits, toExpr tagDst, toExpr slotDsts, toExpr capDst, toExpr valArgs,
        toExpr zeroWitArgs, toExpr capArgs]
    | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts =>
      mkAppN (mkConst ``MemOp.openPack) #[toExpr pid, toExpr pools, toExpr pv, toExpr binders,
        toExpr slotSrcs, toExpr capSrc, toExpr valDsts, toExpr zeroWitDsts, toExpr capDsts]
    | .splitCut dstLoLen dstHiLen mid cutR lenR =>
      mkAppN (mkConst ``MemOp.splitCut) #[toExpr dstLoLen, toExpr dstHiLen, toExpr mid, toExpr cutR,
        toExpr lenR]
    | .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR =>
      mkAppN (mkConst ``MemOp.splitIdxPos) #[toExpr dstPre, toExpr dstOne, toExpr dstPost,
        toExpr i0, toExpr i1, toExpr idxR, toExpr lenR]
    | .lenJoin dst len1 len2 =>
      mkAppN (mkConst ``MemOp.lenJoin) #[toExpr dst, toExpr len1, toExpr len2]
    | .lenBytes dst stride lenR =>
      mkAppN (mkConst ``MemOp.lenBytes) #[toExpr dst, toExpr stride, toExpr lenR]
    | .oneLen dst oneR => mkAppN (mkConst ``MemOp.oneLen) #[toExpr dst, toExpr oneR]
    | .zeroLen dst stride anchorR useHi =>
      mkAppN (mkConst ``MemOp.zeroLen) #[toExpr dst, toExpr stride, toExpr anchorR, toExpr useHi]
    | .ptrSplit dstLo dstHi stride ptr lenLo lenHi =>
      mkAppN (mkConst ``MemOp.ptrSplit) #[toExpr dstLo, toExpr dstHi, toExpr stride, toExpr ptr,
        toExpr lenLo, toExpr lenHi]
    | .ptrJoin dst ptrLo ptrHi =>
      mkAppN (mkConst ``MemOp.ptrJoin) #[toExpr dst, toExpr ptrLo, toExpr ptrHi]
    | .ptrField dstPtr dstOne tid armIdx fieldIdx ptr one =>
      mkAppN (mkConst ``MemOp.ptrField) #[toExpr dstPtr, toExpr dstOne, toExpr tid, toExpr armIdx,
        toExpr fieldIdx, toExpr ptr, toExpr one]
    | .pushStack bytes align c lo hi sNext dstLen dstPtr dstAlign inTop outTop outFrame outMem =>
      mkAppN (mkConst ``MemOp.pushStack) #[toExpr bytes, toExpr align, toExpr c, toExpr lo,
        toExpr hi, toExpr sNext, toExpr dstLen, toExpr dstPtr, toExpr dstAlign, toExpr inTop,
        toExpr outTop, toExpr outFrame, toExpr outMem]
    | .popStack ptr inTop inFrame inMem outTop =>
      mkAppN (mkConst ``MemOp.popStack) #[toExpr ptr, toExpr inTop, toExpr inFrame, toExpr inMem,
        toExpr outTop]
    | .freeCell ptr baseCap memCap =>
      mkAppN (mkConst ``MemOp.freeCell) #[toExpr ptr, toExpr baseCap, toExpr memCap]
    | .staticPtr dstPtr dstLen lo hi staticId =>
      mkAppN (mkConst ``MemOp.staticPtr) #[toExpr dstPtr, toExpr dstLen, toExpr lo, toExpr hi,
        toExpr staticId]
    | .mkFnPtr dst fid sid => mkAppN (mkConst ``MemOp.mkFnPtr) #[toExpr dst, toExpr fid, toExpr sid]
    | .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools =>
      mkAppN (mkConst ``MemOp.mkClosure) #[toExpr dst, toExpr sid, toExpr envPoolIdx,
        toExpr cellPtr, toExpr cellOne, toExpr poolCap, toExpr extraPools]

instance : ToExpr FenceKind where
  toTypeExpr := mkConst ``FenceKind
  toExpr
    | .compiler => mkConst ``FenceKind.compiler
    | .mem kind scope => mkAppN (mkConst ``FenceKind.mem) #[toExpr kind, toExpr scope]
    | .globalExpedited => mkConst ``FenceKind.globalExpedited

instance : ToExpr EffectOp where
  toTypeExpr := mkConst ``EffectOp
  toExpr
    | .ioEmit val ioCap => mkAppN (mkConst ``EffectOp.ioEmit) #[toExpr val, toExpr ioCap]
    | .mmioLoad dst w addr mmioCap =>
      mkAppN (mkConst ``EffectOp.mmioLoad) #[toExpr dst, toExpr w, toExpr addr, toExpr mmioCap]
    | .mmioStore w addr val mmioCap =>
      mkAppN (mkConst ``EffectOp.mmioStore) #[toExpr w, toExpr addr, toExpr val, toExpr mmioCap]
    | .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack =>
      mkAppN (mkConst ``EffectOp.atomicLoad) #[toExpr ty, toExpr ord, toExpr scope, toExpr ptr,
        toExpr one, toExpr cap, toExpr syncCap, toExpr tgtPool, toExpr featCap, toExpr dsts,
        toExpr outPack]
    | .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap =>
      mkAppN (mkConst ``EffectOp.atomicStore) #[toExpr ty, toExpr ord, toExpr scope, toExpr ptr,
        toExpr one, toExpr vals, toExpr cap, toExpr syncCap, toExpr tgtPool, toExpr featCap]
    | .atomicRmw op w ord scope ptr one val dstOld cap syncCap =>
      mkAppN (mkConst ``EffectOp.atomicRmw) #[toExpr op, toExpr w, toExpr ord, toExpr scope,
        toExpr ptr, toExpr one, toExpr val, toExpr dstOld, toExpr cap, toExpr syncCap]
    | .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool featCap outPack =>
      mkAppN (mkConst ``EffectOp.atomicCas) #[toExpr ty, toExpr isWeak, toExpr succOrd,
        toExpr failOrd, toExpr scope, toExpr ptr, toExpr one, toExpr exp, toExpr des, toExpr dstOld,
        toExpr dstOk, toExpr cap, toExpr syncCap, toExpr tgtPool, toExpr featCap, toExpr outPack]
    | .fence kind syncCap upgradeSrcs upgradeDsts =>
      mkAppN (mkConst ``EffectOp.fence) #[toExpr kind, toExpr syncCap, toExpr upgradeSrcs,
        toExpr upgradeDsts]
    | .atomicWaitEq w ptr one exp cap syncCap =>
      mkAppN (mkConst ``EffectOp.atomicWaitEq) #[toExpr w, toExpr ptr, toExpr one, toExpr exp,
        toExpr cap, toExpr syncCap]
    | .cpuRelax syncCap => mkAppN (mkConst ``EffectOp.cpuRelax) #[toExpr syncCap]

instance : ToExpr Instr where
  toTypeExpr := mkConst ``Instr
  toExpr
    | .pure op args dst => mkAppN (mkConst ``Instr.pure) #[toExpr op, toExpr args, toExpr dst]
    | .ghost op => mkAppN (mkConst ``Instr.ghost) #[toExpr op]
    | .mem op => mkAppN (mkConst ``Instr.mem) #[toExpr op]
    | .effect op => mkAppN (mkConst ``Instr.effect) #[toExpr op]

instance : ToExpr MatchArmSpec where
  toTypeExpr := mkConst ``MatchArmSpec
  toExpr v := mkAppN (mkConst ``MatchArmSpec.mk) #[
    toExpr v.outTag, toExpr v.outFields, toExpr v.outPads]

instance : ToExpr MatchArmSpecs where
  toTypeExpr := mkConst ``MatchArmSpecs
  toExpr
    | .cell arms => mkAppN (mkConst ``MatchArmSpecs.cell) #[toExpr arms]
    | .pool arms => mkAppN (mkConst ``MatchArmSpecs.pool) #[toExpr arms]

instance : ToExpr OpenPackArmSpec where
  toTypeExpr := mkConst ``OpenPackArmSpec
  toExpr v := mkAppN (mkConst ``OpenPackArmSpec.mk) #[
    toExpr v.binders, toExpr v.valDsts, toExpr v.zeroWitDsts, toExpr v.capDsts]

instance : ToExpr NarrowCond where
  toTypeExpr := mkConst ``NarrowCond
  toExpr
    | .brSwitch scrut numArms => mkAppN (mkConst ``NarrowCond.brSwitch) #[toExpr scrut, toExpr numArms]
    | .brNz src dstNz => mkAppN (mkConst ``NarrowCond.brNz) #[toExpr src, toExpr dstNz]
    | .brLt val len dstIdx =>
      mkAppN (mkConst ``NarrowCond.brLt) #[toExpr val, toExpr len, toExpr dstIdx]
    | .brLe val len dstCut =>
      mkAppN (mkConst ``NarrowCond.brLe) #[toExpr val, toExpr len, toExpr dstCut]
    | .brUnconsLen len mid dstEq dstOne dstTail =>
      mkAppN (mkConst ``NarrowCond.brUnconsLen) #[toExpr len, toExpr mid, toExpr dstEq,
        toExpr dstOne, toExpr dstTail]
    | .brTakeBytes len k mid dstOne dstTail =>
      mkAppN (mkConst ``NarrowCond.brTakeBytes) #[toExpr len, toExpr k, toExpr mid, toExpr dstOne,
        toExpr dstTail]
    | .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx =>
      mkAppN (mkConst ``NarrowCond.brLtIdx) #[toExpr i, toExpr j, toExpr len, toExpr p0, toExpr p1,
        toExpr dstPre, toExpr dstOne, toExpr dstPost, toExpr dstRemIdx]
    | .brAdj ptr1 len1 ptr2 dstEq =>
      mkAppN (mkConst ``NarrowCond.brAdj) #[toExpr ptr1, toExpr len1, toExpr ptr2, toExpr dstEq]
    | .brAligned ptr a dstAlign =>
      mkAppN (mkConst ``NarrowCond.brAligned) #[toExpr ptr, toExpr a, toExpr dstAlign]
    | .brDivLen len stride dstLen =>
      mkAppN (mkConst ``NarrowCond.brDivLen) #[toExpr len, toExpr stride, toExpr dstLen]
    | .brPoolCastPod targetTy ptr len dstPtr dstLen =>
      mkAppN (mkConst ``NarrowCond.brPoolCastPod) #[toExpr targetTy, toExpr ptr, toExpr len,
        toExpr dstPtr, toExpr dstLen]
    | .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap =>
      mkAppN (mkConst ``NarrowCond.brAllocCell) #[toExpr bytes, toExpr alignReg, toExpr minAlign,
        toExpr c, toExpr lo, toExpr hi, toExpr dstLen, toExpr dstPtr, toExpr dstAlign,
        toExpr memCap, toExpr baseCap]
    | .brMatch tid ptr one cap armSpecs =>
      mkAppN (mkConst ``NarrowCond.brMatch) #[toExpr tid, toExpr ptr, toExpr one, toExpr cap,
        toExpr armSpecs]
    | .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs =>
      mkAppN (mkConst ``NarrowCond.brOpenPack) #[toExpr pid, toExpr pools, toExpr pv, toExpr tagSrc,
        toExpr slotSrcs, toExpr capSrc, toExpr armSpecs]
    | .brSpawn f argVals argCaps syncCap hVar dstId handle subst =>
      mkAppN (mkConst ``NarrowCond.brSpawn) #[toExpr f, toExpr argVals, toExpr argCaps,
        toExpr syncCap, toExpr hVar, toExpr dstId, toExpr handle, toExpr subst]
    | .brHasFeat f dstCap => mkAppN (mkConst ``NarrowCond.brHasFeat) #[toExpr f, toExpr dstCap]

instance : ToExpr CallTarget where
  toTypeExpr := mkConst ``CallTarget
  toExpr
    | .direct f => mkAppN (mkConst ``CallTarget.direct) #[toExpr f]
    | .indirect fnReg => mkAppN (mkConst ``CallTarget.indirect) #[toExpr fnReg]
    | .closure clReg => mkAppN (mkConst ``CallTarget.closure) #[toExpr clReg]
    | .extern id => mkAppN (mkConst ``CallTarget.extern) #[toExpr id]

mutual
private def quoteTree : LambekSpec.Expr → Lean.Expr
  | .step i next => mkAppN (mkConst ``LambekSpec.Expr.step) #[toExpr i, quoteTree next]
  | .call target args caps outVals outCaps subst fresh next =>
      mkAppN (mkConst ``LambekSpec.Expr.call) #[toExpr target, toExpr args, toExpr caps,
        toExpr outVals, toExpr outCaps, toExpr subst, toExpr fresh, quoteTree next]
  | .threadJoin tid handle outVals outCaps fresh next =>
      mkAppN (mkConst ``LambekSpec.Expr.threadJoin) #[toExpr tid, toExpr handle, toExpr outVals,
        toExpr outCaps, toExpr fresh, quoteTree next]
  | .jp j paramVals paramCaps ex joinBody cont =>
      mkAppN (mkConst ``LambekSpec.Expr.jp) #[toExpr j, toExpr paramVals, toExpr paramCaps,
        toExpr ex, quoteTree joinBody, quoteTree cont]
  | .loop initVals initCaps initWits paramVals paramCaps ex body =>
      mkAppN (mkConst ``LambekSpec.Expr.loop) #[toExpr initVals, toExpr initCaps, toExpr initWits,
        toExpr paramVals, toExpr paramCaps, toExpr ex, quoteTree body]
  | .branch test arms => mkAppN (mkConst ``LambekSpec.Expr.branch) #[toExpr test, quoteArms arms]
  | .jmp j argVals argCaps wits =>
      mkAppN (mkConst ``LambekSpec.Expr.jmp) #[toExpr j, toExpr argVals, toExpr argCaps,
        toExpr wits]
  | .contLoop nextVals nextCaps wits =>
      mkAppN (mkConst ``LambekSpec.Expr.contLoop) #[toExpr nextVals, toExpr nextCaps, toExpr wits]
  | .tailCall target args caps subst wits =>
      mkAppN (mkConst ``LambekSpec.Expr.tailCall) #[toExpr target, toExpr args, toExpr caps,
        toExpr subst, toExpr wits]
  | .ret vals caps wits =>
      mkAppN (mkConst ``LambekSpec.Expr.ret) #[toExpr vals, toExpr caps, toExpr wits]
  | .exit code exitCap => mkAppN (mkConst ``LambekSpec.Expr.exit) #[toExpr code, toExpr exitCap]
  | .trap tauCap => mkAppN (mkConst ``LambekSpec.Expr.trap) #[toExpr tauCap]

private def quoteArms : List LambekSpec.Expr → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [0]) (mkConst ``LambekSpec.Expr)
  | a :: rest => mkApp3 (mkConst ``List.cons [0]) (mkConst ``LambekSpec.Expr)
      (quoteTree a) (quoteArms rest)
end

instance : ToExpr LambekSpec.Expr := ⟨quoteTree, mkConst ``LambekSpec.Expr⟩

instance : ToExpr Func where
  toTypeExpr := mkConst ``Func
  toExpr v := mkAppN (mkConst ``Func.mk) #[
    toExpr v.id, toExpr v.cc, toExpr v.quant, toExpr v.paramVals, toExpr v.paramCaps,
    toExpr v.retVals, toExpr v.retCaps, toExpr v.body, toExpr v.numVals, toExpr v.numCaps,
    toExpr v.numPacks]

instance : ToExpr ModuleIface where
  toTypeExpr := mkConst ``ModuleIface
  toExpr v := mkAppN (mkConst ``ModuleIface.mk) #[
    toExpr v.exports, toExpr v.imports, toExpr v.schema, toExpr v.packs, toExpr v.sigs]

instance : ToExpr Prog where
  toTypeExpr := mkConst ``Prog
  toExpr v := mkAppN (mkConst ``Prog.mk) #[
    toExpr v.schema, toExpr v.packs, toExpr v.sigs, toExpr v.statics, toExpr v.externs,
    toExpr v.funcs, toExpr v.main, toExpr v.hasTau, toExpr v.hasRec, toExpr v.hasExtern,
    toExpr v.iface, toExpr v.wordWidth]

def quoteSites (sites : List (Nat × List Nat × Nat)) : Lean.Expr := toExpr sites

def quoteClosedDeadArmBundle (p : Prog) (sites : List (Nat × List Nat × Nat)) : Lean.Expr :=
  mkApp2 (mkConst ``LambekProof.ClosedDeadArmBundle) (toExpr p) (quoteSites sites)

/-- Fixed, program-independent roots for the spec hash. Expand the constructor
families at elaboration time, in declaration order. The extra type constants
are the parameters of polymorphic constructors and of the share proofs. -/
def quoteRootNames : List Name := by
  run_tac
    let families := [
      ``WordWidth, ``IntWidth, ``FloatWidth, ``SimdWidth, ``SimdShape, ``BitsRep,
      ``AluOp, ``UnOp, ``SimdBinOp, ``SimdShiftOp, ``SimdOp, ``IsaFeat, ``CallConv,
      ``EffectKind, ``SyncOrder, ``SyncScope, ``SyncFenceKind, ``AtomicRmwOp, ``StaticReloc,
      ``PosDyadicCoeff, ``PosDyadic, ``ShareExpr, ``NomMap, ``DeclPool, ``PackPool, ``PoolRef,
      ``PosExpr, ``ReadPerm, ``MemPerm, ``PoolMode, ``PackOwner, ``NomQuant, ``FuncQuant,
      ``ExistsWits, ``CallSubst, ``Owner, ``SlotRep, ``DiscSpec, ``PackDisc, ``ElemTy,
      ``FieldLayout, ``ArmLayout, ``ContainerLayout, ``AtomicTy, ``ValTy, ``CapTy,
      ``PackArm, ``PackDecl, ``FuncSig, ``StaticDecl, ``ExternDecl, ``PureOp, ``GhostOp,
      ``MemOp, ``FenceKind, ``EffectOp, ``Instr, ``MatchArmSpec, ``MatchArmSpecs,
      ``OpenPackArmSpec, ``NarrowCond, ``CallTarget, ``LambekSpec.Expr, ``Func, ``ModuleIface, ``Prog]
    let ctors ← families.flatMapM fun n => return (← getConstInfoInduct n).ctors
    let roots := [
      ``LambekProof.ClosedDeadArmBundle,
      ``Nat, ``Bool, ``Bool.true, ``Bool.false, ``Int.ofNat, ``Int.negSucc,
      ``UInt8, ``UInt8.ofNat, ``UInt64.ofNat, ``Char, ``Char.ofNat, ``String, ``String.ofList,
      ``List, ``List.nil, ``List.cons, ``List.append, ``Prod, ``Prod.mk, ``Prod.fst,
      ``Option, ``Option.none, ``Option.some, ``Option.isSome,
      ``Eq, ``Eq.refl, ``Ne, ``Or.inl, ``Or.inr, ``True, ``True.intro,
      ``And, ``And.intro, ``And.left, ``And.right, ``List.cons_ne_nil,
      ``Nat.lt, ``Nat.le_of_ble_eq_true, ``Nat.le_trans, ``Nat.zero_lt_succ,
      ``Nat.pow, ``Nat.pow_le_pow_right, ``List.rec, ``List.Mem, ``List.Mem.rec,
      ``List.Pairwise.nil, ``List.Pairwise.cons,
      ``PosDyadic, ``PosDyadicCoeff, ``ShareExpr, ``DeclPool, ``PackPool, ``PoolRef, ``PosExpr,
      ``SlotRep, ``FieldLayout, ``ArmLayout, ``ContainerLayout, ``ValTy, ``CapTy, ``PackArm,
      ``PackDecl, ``FuncSig, ``StaticReloc, ``StaticDecl, ``ExternDecl, ``CallConv, ``MatchArmSpec,
      ``OpenPackArmSpec, ``LambekSpec.Expr, ``Func, ``ModuleIface]
    Elab.Tactic.closeMainGoal `quoteRootNames (Lean.toExpr (roots ++ ctors))

-- Projections have no arity information in Expr. Freeze the known record
-- arities here so the pure serializer can reject unknown or invalid fields.
private def projectionArities : List (Name × Nat) := by
  run_tac
    let records := [
      ``Prod, ``Subtype, ``Sigma, ``PSigma, ``PProd, ``And, ``Iff, ``Fin, ``ULift, ``PLift,
      ``UInt8, ``UInt64, ``BitVec, ``Char, ``String, ``Array, ``ByteArray,
      ``PosDyadicCoeff, ``PosDyadic, ``ShareExpr, ``SimdShape, ``NomMap, ``NomQuant,
      ``FuncQuant, ``ExistsWits, ``CallSubst, ``FieldLayout, ``ArmLayout, ``ContainerLayout,
      ``PackArm, ``PackDecl, ``FuncSig, ``StaticDecl, ``ExternDecl, ``MatchArmSpec,
      ``OpenPackArmSpec, ``Func, ``ModuleIface, ``Prog]
    let arities ← records.mapM fun name => do
      let [ctor] := (← getConstInfoInduct name).ctors | throwError "expected a record"
      return (name, (← getConstInfoCtor ctor).numFields)
    Elab.Tactic.closeMainGoal `projectionArities (Lean.toExpr arities)

private abbrev Emit := StateT KexpBuilder (Except String)

private def intern (add : KexpBuilder → KexpBuilder × UInt32) : Emit UInt32 :=
  modifyGet fun b => (add b).swap

private def emitLevel : Level → Emit UInt32
  | .zero => pure 0
  | .succ u => do
    let i ← emitLevel u
    intern (·.addLevel (.succ i))
  | .max u v => do
    let i ← emitLevel u
    let j ← emitLevel v
    intern (·.addLevel (.max i j))
  | .imax u v => do
    let i ← emitLevel u
    let j ← emitLevel v
    intern (·.addLevel (.imax i j))
  | .param _ => throw "universe parameter in certificate target"
  | .mvar _ => throw "universe metavariable in certificate target"

private def binderTag : BinderInfo → UInt32
  | .default => BinderTag.explicit
  | .implicit => BinderTag.implicit
  | .strictImplicit => BinderTag.strictImplicit
  | .instImplicit => BinderTag.instImplicit

private def emitExpr (depth : Nat) : Lean.Expr → Emit UInt32
  | .bvar i => do
    unless i < depth && i < 2^64 do throw "loose or oversized bound variable"
    intern (·.addExpr (.bvar i.toUInt64))
  | .fvar _ => throw "free variable in certificate target"
  | .mvar _ => throw "metavariable in certificate target"
  | .sort u => do
    let i ← emitLevel u
    intern (·.addExpr (.sort i))
  | .const n us => do
    let name ← intern (·.addLeanName n)
    let levels ← us.mapM emitLevel
    intern (·.addConst name levels.toArray)
  | .app f x => do
    let fn ← emitExpr depth f
    let arg ← emitExpr depth x
    intern (·.addExpr (.app fn arg))
  | .lam _ ty body bi => do
    let t ← emitExpr depth ty
    let b ← emitExpr (depth + 1) body
    intern (·.addExpr (.lam 0 (binderTag bi) t b))
  | .forallE _ ty body bi => do
    let t ← emitExpr depth ty
    let b ← emitExpr (depth + 1) body
    intern (·.addExpr (.forallE 0 (binderTag bi) t b))
  | .letE _ ty val body nonDep => do
    let t ← emitExpr depth ty
    let v ← emitExpr depth val
    let b ← emitExpr (depth + 1) body
    intern (·.addExpr (.letE 0 t v b nonDep))
  | .lit (.natVal n) => intern (·.addLitNat n)
  | .lit (.strVal _) => throw "string literal in certificate target"
  | .lit (.byteArrayVal _) => throw "byte array literal in certificate target"
  | .mdata .. => throw "metadata in certificate target"
  | .proj n i obj => do
    let some arity := projectionArities.lookup n | throw s!"unknown projection type {n}"
    unless i < arity && i < 2^32 do throw s!"invalid projection {n}.{i}"
    let name ← intern (·.addLeanName n)
    let id ← emitExpr depth obj
    intern (·.addExpr (.proj name i.toUInt32 id))

/-- Serialize the closed target as the type of the sole `_expect` placeholder.
Binder names are irrelevant to de Bruijn binding and erased on import. -/
def leanExprToKexp (expr : Lean.Expr) (policy : UInt32 := policyStdAxioms) :
    Except String ByteArray := do
  unless policy ≤ policyConstructive do throw "invalid KEXP policy"
  let (target, builder) ← emitExpr 0 expr .init
  return encodeExpect policy builder target

def encodeClosedDeadArmBundleExpect (p : Prog) (sites : List (Nat × List Nat × Nat))
    (policy : UInt32 := policyStdAxioms) : Except String ByteArray :=
  leanExprToKexp (quoteClosedDeadArmBundle p sites) policy

end LambekKexp
