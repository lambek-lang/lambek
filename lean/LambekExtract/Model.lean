import LambekSpec.Base
import Lean.Data.Name

namespace LambekExtract
open Lean

inductive ScalarTy where
  | u8 | u16 | u32 | u64 | bool
deriving BEq, Repr, Inhabited

def ScalarTy.width : ScalarTy → LambekSpec.IntWidth
  | .u8 | .bool => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64

inductive HandleKind where
  | feat (f : LambekSpec.IsaFeat)
  | roBytes | roMap | sharedCounter | linBuf | linU16Buf | linU32Buf | linU64Buf | linU32Vec | linU64Vec | mutU64Slice | ioToken
deriving BEq, Repr, Inhabited

def handleKind? : Name → Option HandleKind
  | `LambekStd.FeatPclmul => some (.feat .pclmul)
  | `LambekStd.FeatAvx2 => some (.feat .avx2)
  | `LambekStd.FeatVpclmul => some (.feat .vpclmul)
  | `LambekStd.FeatSsse3 => some (.feat .ssse3)
  | `LambekStd.FeatVnni => some (.feat .vnni)
  | `LambekStd.FeatNeon => some (.feat .neon)
  | `LambekStd.SharedCounter => some .sharedCounter
  | `LambekStd.RoMap => some .roMap
  | `LambekStd.RoBytes => some .roBytes
  | `LambekStd.LinBuf => some .linBuf
  | `LambekStd.LinU16Buf => some .linU16Buf
  | `LambekStd.LinU32Buf => some .linU32Buf
  | `LambekStd.LinU64Buf => some .linU64Buf
  | `LambekStd.LinU32Vec => some .linU32Vec
  | `LambekStd.LinU64Vec => some .linU64Vec
  | `LambekStd.MutU64Slice => some .mutU64Slice
  | `IO.RealWorld => some .ioToken
  | _ => none

def HandleKind.isVec : HandleKind → Bool
  | .linU32Vec | .linU64Vec => true
  | _ => false

def HandleKind.owned : HandleKind → Bool
  | .feat _ | .roBytes | .ioToken => false
  | _ => true

/-- One ArenaWord (u64 on w64, u32 on w32). Odd words encode immediates (small
Nat, nullary tag, or small UInt64 on w32), even words encode dense arena vector
indices. The kind is static. -/
inductive ArenaTy where
  | nat | int | string | byteArray | u64
  /-- Raw scalar or erased elements have no outgoing arena edge. -/
  | array (elem : Option ArenaTy)
  | adt (id : Nat)
deriving BEq, Repr, Inhabited

inductive FoTy where
  | erased
  | arena (k : ArenaTy)
  | scalar (s : ScalarTy)
  | simd128 | simd256
  | handle (k : HandleKind)
  | adt (id : Nat)
deriving BEq, Repr, Inhabited

def FoTy.simdWidth? : FoTy → Option LambekSpec.SimdWidth
  | .simd128 => some .v128
  | .simd256 => some .v256
  | _ => none

/-- Keep the complete Lean constructor telescope, including every erased field. -/
structure FoCtor where
  name : Name
  fields : List FoTy
deriving Repr, Inhabited

def FoCtor.retained (c : FoCtor) := c.fields.filter (· != .erased)

/-- Map original projection indices to dense constructor and layout indices. -/
def FoCtor.fieldMap (c : FoCtor) : List (Nat × Nat) :=
  ((c.fields.zipIdx.filter (·.1 != .erased)).map Prod.snd).zipIdx

structure FoAdt where
  name : Name
  typeArgs : List String
  ctors : List FoCtor
deriving Repr, Inhabited

inductive FoLit where
  | string (s : String)
  | nat (v : Nat)
  | uint8 (v : UInt8)
  | uint16 (v : UInt16)
  | uint32 (v : UInt32)
  | uint64 (v : UInt64)
  | bool (v : Bool)
deriving BEq, Repr, Inhabited

inductive FoRhs where
  | var (v : Nat)
  | lit (l : FoLit)
  | erased
  | call (fn : Nat) (args : List Nat)
  | arenaMark (fn : Nat) (args : List Nat)
  | arenaCompact (fn : Nat) (args : List Nat)
  | withMutSlice (fn vec arg : Nat)
  | forkJoin2Mut (fn slice mid d1 d2 : Nat)
  | forkJoin2 (fn : Nat) (shared lo1 hi1 lo2 hi2 : Nat)
  | forkJoin2Work (fn r1 r2 r3 ctr lo1 hi1 lo2 hi2 : Nat)
  | alignr (imm a b : Nat)
  | intrinsic (name : Name) (args : List Nat)
  | ctor (adtId ctorIdx : Nat) (args : List Nat)
  | proj (adtId ctorIdx fieldIdx src : Nat)
  | staticBytes (bytes : List UInt8)
  | staticU32s (vals : List UInt32)
  | staticU16s (vals : List UInt16)
deriving BEq, Repr, Inhabited

mutual
  inductive FoExpr where
    | letVal (v : Nat) (ty : FoTy) (rhs : FoRhs) (body : FoExpr)
    | letJp (jp : Nat) (params : List (Nat × FoTy)) (jpBody body : FoExpr)
    | jmp (jp : Nat) (args : List Nat)
    | cases (scrut : Nat) (scrutTy : FoTy) (alts : List FoAlt) (default? : Option FoExpr)
    | ret (v : Nat)
    | unreachable
  deriving Repr, Inhabited

  inductive FoAlt where
    | alt (ctorIdx : Nat) (params : List (Nat × FoTy)) (body : FoExpr)
  deriving Repr, Inhabited
end

structure FoFunc where
  id : Nat
  origName : Name
  mangledName : String
  params : List (Nat × FoTy)
  retTy : FoTy
  body : FoExpr
  isRecursive : Bool
deriving Repr, Inhabited

structure FoProg where
  entry : Nat
  adts : Array FoAdt
  funcs : Array FoFunc
deriving Repr, Inhabited

end LambekExtract
