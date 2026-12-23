import Init

/-!
Canonical KEXP v1. All integers are little endian, all IDs zero based.
Unused words and alignment padding are zero. Byte slices count bytes, auxiliary
offsets count UInt32 words, and slice lengths count entries (including for
pairs and quadruples). All section offsets are absolute file byte offsets.
-/
namespace LambekKernel.Kexp

def magic : UInt32 := 0x5058454B
def version : UInt32 := 1
def policyStdAxioms : UInt32 := 0
def policyStrictPropext : UInt32 := 1
def policyAllowAll : UInt32 := 2
def policyNoAxioms : UInt32 := 3
def policyConstructive : UInt32 := 4
def hasParentHash : UInt32 := 1

namespace Header
def magic := 0
def version := 4
def policyFlags := 8
def flags := 12
def numNames := 16
def numLevels := 20
def numExprs := 24
def numDecls := 28
def numStrBytes := 32
def numU32Aux := 36
def sliceHash := 40
def parentHash := 48
def payloadBytes := 56
end Header

def headerSize := 64
def nameRecSize := 16
def levelRecSize := 16
def exprRecSize := 24
def declRecSize := 32
def ctorWords := 2
def inductTypeWords := 5

structure SectionOffsets where
  bytePool : Nat
  auxU32Pool : Nat
  names : Nat
  levels : Nat
  exprs : Nat
  decls : Nat
  fileSize : Nat

def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Counts follow header order. Widen before computing products and offsets. -/
def sectionOffsets (numNames numLevels numExprs numDecls numStrBytes numU32Aux : Nat) :
    SectionOffsets :=
  let aux := headerSize + align8 numStrBytes
  let names := aux + align8 (4 * numU32Aux)
  let levels := names + nameRecSize * numNames
  let exprs := levels + levelRecSize * numLevels
  let decls := exprs + exprRecSize * numExprs
  ⟨headerSize, aux, names, levels, exprs, decls, decls + declRecSize * numDecls⟩

-- Name words: tag, parent (< self), then either a byte slice or a UInt64.
-- ID 0 is the unique anonymous name. Large numbers use minimal LE bytes.
namespace NameTag
def anonymous : UInt32 := 0
def str : UInt32 := 1
def num : UInt32 := 2
def numBig : UInt32 := 3
end NameTag

-- Level words: tag, child or name, second child, reserved. ID 0 is zero.
namespace LevelTag
def zero : UInt32 := 0
def succ : UInt32 := 1
def max : UInt32 := 2
def imax : UInt32 := 3
def param : UInt32 := 4
def mvar : UInt32 := 5
end LevelTag

-- Expression words: tag followed by up to five operands. Child IDs precede
-- their parents. Binder annotations follow Lean's constructor order.
namespace ExprTag
def bvar : UInt32 := 0          -- index lo, hi
def sort : UInt32 := 1          -- level
def const : UInt32 := 2         -- name, level slice in aux
def app : UInt32 := 3           -- function, argument
def lam : UInt32 := 4           -- name, binder info, domain, body
def forallE : UInt32 := 5       -- as lam
def letE : UInt32 := 6          -- name, type, value, body, nonDep
def litNat : UInt32 := 7        -- byte slice, small lo, hi, fits u63
def litStr : UInt32 := 8        -- UTF-8 byte slice
def litByteArray : UInt32 := 9  -- raw byte slice
def mdata : UInt32 := 10        -- inner expression
def proj : UInt32 := 11         -- structure name, field index, object
def fvar : UInt32 := 12         -- name
def mvar : UInt32 := 13         -- name
end ExprTag

def smallNatLimit : Nat := 2^63

namespace BinderTag
def explicit : UInt32 := 0
def implicit : UInt32 := 1
def strictImplicit : UInt32 := 2
def instImplicit : UInt32 := 3
def reserved : UInt32 := 4
end BinderTag

-- Declaration words: kind, name, universe name slice, type, value, metaA,
-- metaB. For a definition metaA packs hint | (safety << 8), metaB is height.
-- Otherwise metaA is the untrusted-code bit where applicable. An inductive
-- replaces type/value/metaB with parameter count, type offset and type count.
-- Type entries are [name, type, ctor offset, ctor count, flags], ctors [name, type].
namespace DeclKind
def ax : UInt32 := 0
def defn : UInt32 := 1
def thm : UInt32 := 2
def opaqueDecl : UInt32 := 3
def quot : UInt32 := 4
def induct : UInt32 := 5
end DeclKind

namespace InductFlags
def isRec : UInt32 := 1
def isReflexive : UInt32 := 2
def isNested : UInt32 := 4
def isImpredicative : UInt32 := 8
def isK : UInt32 := 16
def hasProjections : UInt32 := 32
def hasEta : UInt32 := 64
def hasLargeElim : UInt32 := 128
end InductFlags

def hintOpaque : UInt32 := 0
def hintAbbrev : UInt32 := 1
def hintRegular : UInt32 := 2
def safetyUnsafe : UInt32 := 0
def safetySafe : UInt32 := 1
def safetyPartial : UInt32 := 2
def safetyShift : UInt32 := 8

def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325
def fnvPrime : UInt64 := 0x100000001b3

@[inline] def fnv1a64Step (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

/-- The slice digest covers the entire payload including both padding gaps. -/
def fnv1a64 (bytes : ByteArray) (start := 0) (stop := bytes.size) : UInt64 :=
  bytes.foldl fnv1a64Step fnvOffsetBasis start stop

end LambekKernel.Kexp
