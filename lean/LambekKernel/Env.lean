import LambekKernel.KexpSpec
import LambekStd.LinBuf
import LambekStd.LinArray
import LambekStd.LinVec
import LambekStd.BitOps

/-! A delta image borrows the KEXP expression table and its frozen headers.
Only parallel workers require a self-contained LENV image in one pool. -/

theorem LambekStd.pred64_lt {n : UInt64} (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact p)]
  exact Nat.sub_lt p Nat.zero_lt_one

namespace LambekKernel
open LambekStd

def LOCAL_BIT : UInt32 := 0x80000000
def ID_MASK : UInt32 := 0x7fffffff
def NONE_ID : UInt32 := 0xffffffff

abbrev ExprHeader := UInt64

def packExprHeader (hash : UInt32) (hasFVar hasExprMVar hasUnivMVar hasUnivParam : Bool)
    (looseBVarRange : UInt32) : ExprHeader :=
  let r := if looseBVarRange > 0xfffff then 0xfffff else looseBVarRange
  hash.toUInt64 ||| (if hasFVar then (1 : UInt64) <<< 40 else 0) |||
    (if hasExprMVar then (1 : UInt64) <<< 41 else 0) ||| (if hasUnivMVar then (1 : UInt64) <<< 42 else 0) |||
    (if hasUnivParam then (1 : UInt64) <<< 43 else 0) ||| (r.toUInt64 <<< 44)

def hdrHash (h : ExprHeader) : UInt32 := h.toUInt32
def hdrDepth (h : ExprHeader) : UInt8 := (h >>> 32).toUInt8
def hdrHasFVar (h : ExprHeader) : Bool := h &&& ((1 : UInt64) <<< 40) != 0
def hdrHasExprMVar (h : ExprHeader) : Bool := h &&& ((1 : UInt64) <<< 41) != 0
def hdrHasUnivMVar (h : ExprHeader) : Bool := h &&& ((1 : UInt64) <<< 42) != 0
def hdrHasMVar (h : ExprHeader) : Bool := h &&& ((3 : UInt64) <<< 41) != 0
def hdrHasUnivParam (h : ExprHeader) : Bool := h &&& ((1 : UInt64) <<< 43) != 0
def hdrLooseBVarRange (h : ExprHeader) : UInt32 := (h >>> 44).toUInt32
def hdrHasLooseBVars (h : ExprHeader) : Bool := h >>> 44 != 0

namespace ConstKind
def ax : UInt32 := 0
def defn : UInt32 := 1
def thm : UInt32 := 2
def opaqueDecl : UInt32 := 3
def quot : UInt32 := 4
def induct : UInt32 := 5
def ctor : UInt32 := 6
def recursor : UInt32 := 7
end ConstKind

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

namespace WellKnown
def Eq : UInt32 := 0
def Eq_refl : UInt32 := 1
def Quot : UInt32 := 2
def Quot_mk : UInt32 := 3
def Quot_lift : UInt32 := 4
def Quot_ind : UInt32 := 5
def Nat : UInt32 := 6
def Nat_zero : UInt32 := 7
def Nat_succ : UInt32 := 8
def Nat_add : UInt32 := 9
def Nat_sub : UInt32 := 10
def Nat_mul : UInt32 := 11
def Nat_pow : UInt32 := 12
def Nat_gcd : UInt32 := 13
def Nat_mod : UInt32 := 14
def Nat_div : UInt32 := 15
def Nat_beq : UInt32 := 16
def Nat_ble : UInt32 := 17
def Nat_land : UInt32 := 18
def Nat_lor : UInt32 := 19
def Nat_xor : UInt32 := 20
def Nat_shiftLeft : UInt32 := 21
def Nat_shiftRight : UInt32 := 22
def Bool : UInt32 := 23
def Bool_false : UInt32 := 24
def Bool_true : UInt32 := 25
def String : UInt32 := 26
def String_ofByteArray : UInt32 := 27
def ByteArray : UInt32 := 28
def ByteArray_mk : UInt32 := 29
def ByteArray_size : UInt32 := 30
def ByteArray_getAsNat : UInt32 := 31
def Array : UInt32 := 32
def Array_mk : UInt32 := 33
def List : UInt32 := 34
def List_nil : UInt32 := 35
def List_cons : UInt32 := 36
def UInt8 : UInt32 := 37
def UInt8_ofNat : UInt32 := 38
def eagerReduce : UInt32 := 39
def propext : UInt32 := 40
def Classical_choice : UInt32 := 41
def Quot_sound : UInt32 := 42
def count : UInt64 := 43
end WellKnown

structure NameRec where
  tag : UInt32
  parent : UInt32
  a : UInt32
  b : UInt32

structure LevelRec where
  tag : UInt32
  a : UInt32
  b : UInt32

structure ExprRec where
  tag : UInt32
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

structure DeclRec where
  kind : UInt32
  nameId : UInt32
  lparamsOff : UInt32
  lparamsLen : UInt32
  typeExprId : UInt32
  valExprId : UInt32
  metaA : UInt32
  metaB : UInt32

structure ConstRec where
  kind : UInt32
  declIdx : UInt32
  nameId : UInt32
  lparamsOff : UInt32
  lparamsLen : UInt32
  typeExprId : UInt32
  valExprId : UInt32
  metaA : UInt32
  metaB : UInt32
  extraOff : UInt32
  extraLen : UInt32
  inductFlags : UInt32

/-- Common LENV v1 fields through byte 159. The writer appends the base
expression count at 160, four padding bytes, the two base offsets at 168
and 176, and 72 reserved zero bytes. Offsets are absolute within each pool. -/
structure EnvHeader where
  policyFlags : UInt32
  flags : UInt32
  sliceHash : UInt64
  parentHash : UInt64
  numNames : UInt32
  numLevels : UInt32
  numExprs : UInt32
  numDecls : UInt32
  numConsts : UInt32
  constMapMask : UInt32
  numInductAux : UInt32
  numAuxU32 : UInt32
  numStrBytes : UInt32
  bytePoolOff : UInt64
  auxU32Off : UInt64
  namesOff : UInt64
  levelsOff : UInt64
  exprsOff : UInt64
  exprHdrsOff : UInt64
  declsOff : UInt64
  constsOff : UInt64
  constMapOff : UInt64
  inductAuxOff : UInt64
  wellKnownOff : UInt64

/-- The 64-byte KEXP header has no LENV section offsets. Compute them
once for the source side of the phase-one builder. -/
structure KexpView extends EnvHeader where
  ro : RoBytes
  baseHdrs : RoBytes

structure EnvView where
  ro : RoBytes
  baseExprs : RoBytes
  baseHdrs : RoBytes

abbrev SealedEnv := EnvView

def envMagic : UInt32 := 0x564e454c
def envVersion : UInt32 := 1

def alignEnv (x : UInt64) := (x + 7) &&& 0xfffffffffffffff8

@[inline] def NameRec.read (r : RoBytes) (p : UInt64) : NameRec :=
  ⟨r.readU32LE p, r.readU32LE (p+4), r.readU32LE (p+8), r.readU32LE (p+12)⟩

@[inline] def LevelRec.read (r : RoBytes) (p : UInt64) : LevelRec :=
  ⟨r.readU32LE p, r.readU32LE (p+4), r.readU32LE (p+8)⟩

@[inline] def ExprRec.read (r : RoBytes) (p : UInt64) : ExprRec :=
  ⟨r.readU32LE p, r.readU32LE (p+4), r.readU32LE (p+8),
   r.readU32LE (p+12), r.readU32LE (p+16), r.readU32LE (p+20)⟩

def KexpView.readName (v : KexpView) (id : UInt32) : NameRec :=
  NameRec.read v.ro (v.namesOff + 16 * id.toUInt64)

def KexpView.readLevel (v : KexpView) (id : UInt32) : LevelRec :=
  LevelRec.read v.ro (v.levelsOff + 16 * id.toUInt64)

def KexpView.readExpr (v : KexpView) (id : UInt32) : ExprRec :=
  ExprRec.read v.ro (v.exprsOff + 24 * id.toUInt64)

def KexpView.readAuxU32 (v : KexpView) (i : UInt32) : UInt32 :=
  v.ro.readU32LE (v.auxU32Off + 4 * i.toUInt64)

namespace EnvView

/-- Only use on the trusted output of sealToLinBuf. -/
def ofRoBytes (r : RoBytes) : EnvView := ⟨r, r, r⟩

def ofDelta (delta baseExprs baseHdrs : RoBytes) : EnvView :=
  ⟨delta, baseExprs, baseHdrs⟩

def policyFlags (v : EnvView) : UInt32 := v.ro.readU32LE 8
def flags (v : EnvView) : UInt32 := v.ro.readU32LE 12
def sliceHash (v : EnvView) : UInt64 := v.ro.readU64LE 16
def parentHash (v : EnvView) : UInt64 := v.ro.readU64LE 24
def numNames (v : EnvView) : UInt32 := v.ro.readU32LE 32
def numLevels (v : EnvView) : UInt32 := v.ro.readU32LE 36
def numExprs (v : EnvView) : UInt32 := v.ro.readU32LE 40
def numDecls (v : EnvView) : UInt32 := v.ro.readU32LE 44
def numConsts (v : EnvView) : UInt32 := v.ro.readU32LE 48
def constMapMask (v : EnvView) : UInt32 := v.ro.readU32LE 52
def numInductAux (v : EnvView) : UInt32 := v.ro.readU32LE 56
def numAuxU32 (v : EnvView) : UInt32 := v.ro.readU32LE 60
def numStrBytes (v : EnvView) : UInt32 := v.ro.readU32LE 64
def bytePoolOff (v : EnvView) : UInt64 := v.ro.readU64LE 72
def auxU32Off (v : EnvView) : UInt64 := v.ro.readU64LE 80
def namesOff (v : EnvView) : UInt64 := v.ro.readU64LE 88
def levelsOff (v : EnvView) : UInt64 := v.ro.readU64LE 96
def exprsOff (v : EnvView) : UInt64 := v.ro.readU64LE 104
def exprHdrsOff (v : EnvView) : UInt64 := v.ro.readU64LE 112
def declsOff (v : EnvView) : UInt64 := v.ro.readU64LE 120
def constsOff (v : EnvView) : UInt64 := v.ro.readU64LE 128
def constMapOff (v : EnvView) : UInt64 := v.ro.readU64LE 136
def inductAuxOff (v : EnvView) : UInt64 := v.ro.readU64LE 144
def wellKnownOff (v : EnvView) : UInt64 := v.ro.readU64LE 152
def baseNumExprs (v : EnvView) : UInt32 := v.ro.readU32LE 160
def baseExprsOff (v : EnvView) : UInt64 := v.ro.readU64LE 168
def baseHdrsOff (v : EnvView) : UInt64 := v.ro.readU64LE 176

def readName (v : EnvView) (id : UInt32) : NameRec :=
  NameRec.read v.ro (v.namesOff + 16 * id.toUInt64)

def readLevel (v : EnvView) (id : UInt32) : LevelRec :=
  LevelRec.read v.ro (v.levelsOff + 16 * id.toUInt64)

def readExpr (v : EnvView) (id : UInt32) : ExprRec :=
  let base := v.baseNumExprs
  if id < base then ExprRec.read v.baseExprs (v.baseExprsOff + 24 * id.toUInt64)
  else ExprRec.read v.ro (v.exprsOff + 24 * (id - base).toUInt64)

@[inline] def readExprHdr (v : EnvView) (id : UInt32) : ExprHeader :=
  let base := v.baseNumExprs
  if id < base then v.baseHdrs.readU64LE (v.baseHdrsOff + 8 * id.toUInt64)
  else v.ro.readU64LE (v.exprHdrsOff + 8 * (id - base).toUInt64)

def readDecl (v : EnvView) (i : UInt32) : DeclRec :=
  let p := v.declsOff + 32 * i.toUInt64
  ⟨v.ro.readU32LE p, v.ro.readU32LE (p+4), v.ro.readU32LE (p+8), v.ro.readU32LE (p+12),
   v.ro.readU32LE (p+16), v.ro.readU32LE (p+20), v.ro.readU32LE (p+24), v.ro.readU32LE (p+28)⟩

def readConst (v : EnvView) (i : UInt32) : ConstRec :=
  let p := v.constsOff + 48 * i.toUInt64
  ⟨v.ro.readU32LE p, v.ro.readU32LE (p+4), v.ro.readU32LE (p+8), v.ro.readU32LE (p+12),
   v.ro.readU32LE (p+16), v.ro.readU32LE (p+20), v.ro.readU32LE (p+24), v.ro.readU32LE (p+28),
   v.ro.readU32LE (p+32), v.ro.readU32LE (p+36), v.ro.readU32LE (p+40), v.ro.readU32LE (p+44)⟩

def readAuxU32 (v : EnvView) (i : UInt32) : UInt32 :=
  v.ro.readU32LE (v.auxU32Off + 4 * i.toUInt64)

def readInductAux (v : EnvView) (i : UInt32) : UInt32 :=
  v.ro.readU32LE (v.inductAuxOff + 4 * i.toUInt64)

def readWellKnown (v : EnvView) (i : UInt32) : UInt32 :=
  if i.toUInt64 < WellKnown.count then v.ro.readU32LE (v.wellKnownOff + 4 * i.toUInt64)
  else NONE_ID

def sameBytes (r : RoBytes) (i j n : UInt64) : Bool :=
  if n = 0 then true else
    r.getByte i == r.getByte j && sameBytes r (i+1) (j+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def nameEqLoop (v : EnvView) (i j : UInt32) (fuel : UInt64) : Bool :=
  if i == j then true else if fuel = 0 then false else
  let a := v.readName i
  let b := v.readName j
  if a.tag != b.tag || a.b != b.b then false else
  let eq := if a.tag == Kexp.NameTag.num then a.a == b.a else
    sameBytes v.ro (v.bytePoolOff + a.a.toUInt64) (v.bytePoolOff + b.a.toUInt64) a.b.toUInt64
  eq && nameEqLoop v a.parent b.parent (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def nameEq (v : EnvView) (i j : UInt32) : Bool :=
  i < v.numNames && j < v.numNames && v.nameEqLoop i j i.toUInt64

/-- Compare a dotted ASCII range against components from right to left.
A dot in a single component cannot impersonate a namespace separator. -/
def matchNameLoop (v : EnvView) (id : UInt32) (s : RoBytes) (stop fuel : UInt64) : Bool :=
  if id == 0 then stop == 0 else if fuel = 0 then false else
  let a := v.readName id
  if a.tag != Kexp.NameTag.str || a.b.toUInt64 > stop then false else
  let start := stop - a.b.toUInt64
  if !matchComponent v.ro (v.bytePoolOff + a.a.toUInt64) s start a.b.toUInt64 then false
  else if a.parent == 0 then start == 0
  else start != 0 && s.getByte (start-1) == 46 && matchNameLoop v a.parent s (start-1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)
where
  matchComponent (r : RoBytes) (i : UInt64) (s : RoBytes) (j n : UInt64) : Bool :=
    if n = 0 then true else
    let x := s.getByte j
    x < 128 && x != 46 && r.getByte i == x && matchComponent r (i+1) s (j+1) (n-1)
  termination_by n.toNat
  decreasing_by exact pred64_lt (by assumption)

def matchStrName (v : EnvView) (id : UInt32) (s : RoBytes) : Bool :=
  id < v.numNames && v.matchNameLoop id s s.len id.toUInt64

def mapStart (id mask : UInt32) := (id * 0x9e3779b1) &&& mask

def probe (v : EnvView) (id slot : UInt32) (fuel : UInt64) : Option ConstRec :=
  if fuel = 0 then none else
  let i := v.ro.readU32LE (v.constMapOff + 4 * slot.toUInt64)
  if i == NONE_ID then none else
  let c := v.readConst i
  if c.nameId == id then some c else v.probe id ((slot+1) &&& v.constMapMask) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def findConst (v : EnvView) (nameId : UInt32) : Option ConstRec :=
  v.probe nameId (mapStart nameId v.constMapMask) (v.constMapMask.toUInt64+1)

def findConstVisible (v : EnvView) (nameId maxDeclIdx : UInt32) : Option ConstRec :=
  match v.findConst nameId with
  | none => none
  | some c => if c.declIdx < maxDeclIdx then some c else none

end EnvView

/-- The extra tables are suffixes. IDs and slices in either part refer to the
concatenation. ConstRec.extraOff counts words in inductAux. -/
structure Phase1Env where
  src : KexpView
  exprHdrs : LinU64Vec
  consts : LinU32Vec
  wellKnown : LinU32Buf
  names : LinU32Vec
  levels : LinU32Vec
  exprs : LinU32Vec
  aux : LinU32Vec
  inductAux : LinU32Vec
  bytes : LinBuf

namespace Phase1Env

/-- Borrow the source and its headers. The builder owns only the suffix
of the expression DAG and its corresponding headers. -/
def ofParsed (src baseHdrs : RoBytes) (consts : LinU32Vec) (wellKnown : LinU32Buf) :
    Option Phase1Env :=
  let r := src
  let nn := r.readU32LE 16
  let nl := r.readU32LE 20
  let ne := r.readU32LE 24
  let nb := r.readU32LE 32
  let na := r.readU32LE 36
  let a := 64 + alignEnv nb.toUInt64
  let n := a + alignEnv (4 * na.toUInt64)
  let l := n + 16 * nn.toUInt64
  let x := l + 16 * nl.toUInt64
  let src : KexpView := ⟨⟨r.readU32LE 8, r.readU32LE 12, r.readU64LE 40, r.readU64LE 48,
    nn, nl, ne, r.readU32LE 28, 0, 0, 0, na, nb, 64, a, n, l, x, 0,
    x + 24 * ne.toUInt64, 0, 0, 0, 0⟩, r, baseHdrs⟩
  match LinU64Vec.allocTag 106 16 with
  | none => consts.freeThen (wellKnown.freeThen none)
  | some exprHdrs =>
    match LinU32Vec.allocTag 100 16 with
    | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen none))
    | some names =>
      match LinU32Vec.allocTag 101 16 with
      | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen none)))
      | some levels =>
        match LinU32Vec.allocTag 102 16 with
        | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (
            levels.freeThen none))))
        | some exprs =>
          match LinU32Vec.allocTag 103 16 with
          | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (
              levels.freeThen (exprs.freeThen none)))))
          | some aux =>
            match LinU32Vec.allocTag 104 16 with
            | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (
                levels.freeThen (exprs.freeThen (aux.freeThen none))))))
            | some inductAux =>
              match LinBuf.allocTag 105 16 with
              | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (
                  levels.freeThen (exprs.freeThen (aux.freeThen (inductAux.freeThen none)))))))
              | some bytes =>
                some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

/-- Wave 2 supplies checked records, including the original declaration
index for each synthesized constant. The order of appends has no bearing
on visibility. Every failure consumes the entire builder. -/
def addConst (e : Phase1Env) (c : ConstRec) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if c.nameId == 0 || c.nameId.toUInt64 >= src.numNames.toUInt64 + names.len / 4 ||
      c.declIdx >= src.numDecls || c.kind > ConstKind.recursor || consts.len / 12 >= 0x80000000 then
      consts.freeThen none
    else consts.reserve 12
  match more with
  | none => exprHdrs.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (exprs.freeThen (
      aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
  | some consts =>
    let consts := (((consts.push c.kind).push c.declIdx).push c.nameId).push c.lparamsOff
    let consts := (((consts.push c.lparamsLen).push c.typeExprId).push c.valExprId).push c.metaA
    let consts := (((consts.push c.metaB).push c.extraOff).push c.extraLen).push c.inductFlags
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

/-- Append a fresh interned name. The caller supplies absolute IDs and
pool-relative slices, as on the wire. The next ID is the original count
plus the suffix length divided by its stride in words. -/
def addExtraName (e : Phase1Env) (a : NameRec) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if src.numNames.toUInt64 + names.len / 4 >= LOCAL_BIT.toUInt64 then
      names.freeThen none
    else names.reserve 4
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (levels.freeThen (exprs.freeThen (
      aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
  | some names =>
    let names := (((names.push a.tag).push a.parent).push a.a).push a.b
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def addExtraLevel (e : Phase1Env) (a : LevelRec) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if src.numLevels.toUInt64 + levels.len / 4 >= LOCAL_BIT.toUInt64 then
      levels.freeThen none
    else levels.reserve 4
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (exprs.freeThen (
      aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
  | some levels =>
    let levels := (((levels.push a.tag).push a.a).push a.b).push 0
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def addExtraExpr (e : Phase1Env) (a : ExprRec) (h : ExprHeader) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if src.numExprs.toUInt64 + exprHdrs.len >= LOCAL_BIT.toUInt64 then
      exprs.freeThen none
    else exprs.reserve 6
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (
      aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
  | some exprs =>
    let exprs := (((((exprs.push a.tag).push a.a).push a.b).push a.c).push a.d).push a.e
    match exprHdrs.reserve 1 with
    | none => consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (exprs.freeThen (
        aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
    | some hdrs => some ⟨src, hdrs.push h, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def addAuxU32 (e : Phase1Env) (x : UInt32) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if src.numAuxU32.toUInt64 + aux.len >= NONE_ID.toUInt64 then
      aux.freeThen none
    else aux.reserve 1
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (
      exprs.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
  | some aux =>
    let aux := aux.push x
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def addInductAux (e : Phase1Env) (x : UInt32) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if inductAux.len >= NONE_ID.toUInt64 then
      inductAux.freeThen none
    else inductAux.reserve 1
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (
      exprs.freeThen (aux.freeThen (bytes.freeThen none)))))))
  | some inductAux =>
    let inductAux := inductAux.push x
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def addByte (e : Phase1Env) (x : UInt8) : Option Phase1Env :=
  let ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let more := if src.numStrBytes.toUInt64 + bytes.len >= NONE_ID.toUInt64 then
      bytes.freeThen none
    else bytes.reserve 1
  match more with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (
      exprs.freeThen (aux.freeThen (inductAux.freeThen none)))))))
  | some bytes =>
    let bytes := bytes.push x
    some ⟨src, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩

def layout (v : KexpView) (full : Bool) (nn nl extra nc na nb ni mask : UInt32) : EnvHeader :=
  let ne := v.numExprs + extra
  let stored := if full then ne.toUInt64 else extra.toUInt64
  let a := 256 + alignEnv nb.toUInt64
  let n := a + alignEnv (4 * na.toUInt64)
  let l := n + 16 * nn.toUInt64
  let x := l + 16 * nl.toUInt64
  let h := x + 24 * stored
  let d := h + 8 * stored
  let c := d + 32 * v.numDecls.toUInt64
  let m := c + 48 * nc.toUInt64
  let i := m + alignEnv (4 * (mask.toUInt64 + 1))
  let w := i + alignEnv (4 * ni.toUInt64)
  ⟨v.policyFlags, v.flags, v.sliceHash, v.parentHash, nn, nl, ne, v.numDecls, nc, mask,
   ni, na, nb, 256, a, n, l, x, h, d, c, m, i, w⟩

def pad (b : LinBuf) (n : UInt64) : LinBuf :=
  if n = 0 then b else pad (b.push 0) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def writeHeader (b : LinBuf) (h : EnvHeader) (v : KexpView) (full : Bool) : LinBuf :=
  let b := (b.writeU32LE envMagic).writeU32LE envVersion
  let b := (b.writeU32LE h.policyFlags).writeU32LE h.flags
  let b := (b.writeU64LE h.sliceHash).writeU64LE h.parentHash
  let b := (b.writeU32LE h.numNames).writeU32LE h.numLevels
  let b := (b.writeU32LE h.numExprs).writeU32LE h.numDecls
  let b := (b.writeU32LE h.numConsts).writeU32LE h.constMapMask
  let b := (b.writeU32LE h.numInductAux).writeU32LE h.numAuxU32
  let b := (b.writeU32LE h.numStrBytes).writeU32LE 0
  let b := (b.writeU64LE h.bytePoolOff).writeU64LE h.auxU32Off
  let b := (b.writeU64LE h.namesOff).writeU64LE h.levelsOff
  let b := (b.writeU64LE h.exprsOff).writeU64LE h.exprHdrsOff
  let b := (b.writeU64LE h.declsOff).writeU64LE h.constsOff
  let b := (b.writeU64LE h.constMapOff).writeU64LE h.inductAuxOff
  let b := b.writeU64LE h.wellKnownOff
  let b := (b.writeU32LE (if full then h.numExprs else v.numExprs)).writeU32LE 0
  let b := b.writeU64LE (if full then h.exprsOff else v.exprsOff)
  let b := b.writeU64LE (if full then h.exprHdrsOff else 0)
  pad b 72

def writeBytes (b : LinBuf) (a : LinBuf) (i fuel : UInt64) : LinBuf × LinBuf :=
  if fuel = 0 then (b, a) else
  writeBytes (b.push (a.getByte i)) a (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def writeWords (b : LinBuf) (a : LinU32Vec) (i fuel : UInt64) : LinBuf × LinU32Vec :=
  if fuel = 0 then (b, a) else
  writeWords (b.writeU32LE (a.get i)) a (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def writeHeaders (b : LinBuf) (a : LinU64Vec) (i fuel : UInt64) : LinBuf × LinU64Vec :=
  if fuel = 0 then (b, a) else
  writeHeaders (b.writeU64LE (a.get i)) a (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def writeTable (b : LinBuf) (a : LinU32Buf) (i fuel : UInt64) : LinBuf × LinU32Buf :=
  if fuel = 0 then (b, a) else
  writeTable (b.writeU32LE (a.get i)) a (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Build at most half full. Slots store constant indices, never declIdx.
Reject duplicates, including collisions with synthesized declarations. -/
def insertSlot (cs : LinU32Vec) (m : LinU32Buf) (mask id idx slot : UInt32)
    (fuel : UInt64) : Option (LinU32Vec × LinU32Buf) :=
  if fuel = 0 then cs.freeThen (m.freeThen none) else
  let old := m.get slot.toUInt64
  if old == NONE_ID then some (cs, m.set slot.toUInt64 idx)
  else if cs.get (12 * old.toUInt64 + 2) == id then cs.freeThen (m.freeThen none)
  else insertSlot cs m mask id idx ((slot+1) &&& mask) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def buildMap (cs : LinU32Vec) (m : LinU32Buf) (mask : UInt32) (i n : UInt64) :
    Option (LinU32Vec × LinU32Buf) :=
  if n = 0 then some (cs, m) else
  let id := cs.get (12*i+2)
  match insertSlot cs m mask id i.toUInt32 (EnvView.mapStart id mask) (mask.toUInt64+1) with
  | none => none
  | some (cs, m) => buildMap cs m mask (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def freeThen {α : Type} (e : Phase1Env) (x : α) : α :=
  let ⟨_, h, cs, wk, ns, ls, es, a, ia, bs⟩ := e
  h.freeThen (cs.freeThen (wk.freeThen (ns.freeThen (ls.freeThen (es.freeThen (
    a.freeThen (ia.freeThen (bs.freeThen x))))))))

/-- Borrow each suffix during the copy. Only the transient probe table
is consumed here. The original source borrow survives the entire wave. -/
def snapshot (e : Phase1Env) (full : Bool) : Option (Phase1Env × LinBuf) :=
  let ⟨v, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩ := e
  let nc := consts.len / 12
  let size : UInt64 := if nc == 0 then 2 else (1 : UInt64) <<< (64 - BitOps.clz64 (2*nc-1))
  let mask := (size-1).toUInt32
  let h := layout v full (v.numNames + (names.len / 4).toUInt32)
    (v.numLevels + (levels.len / 4).toUInt32) exprHdrs.len.toUInt32 nc.toUInt32
    (v.numAuxU32 + aux.len.toUInt32) (v.numStrBytes + bytes.len.toUInt32) inductAux.len.toUInt32 mask
  match LinU32Buf.alloc size with
  | none => exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (
      exprs.freeThen (aux.freeThen (inductAux.freeThen (bytes.freeThen none))))))))
  | some m =>
    match buildMap consts (m.fill NONE_ID) mask 0 nc with
    | none => exprHdrs.freeThen (wellKnown.freeThen (names.freeThen (levels.freeThen (exprs.freeThen (
        aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))
    | some (consts, m) =>
      let total := h.wellKnownOff + 4 * WellKnown.count
      match LinBuf.alloc total with
      | none => m.freeThen (exprHdrs.freeThen (consts.freeThen (wellKnown.freeThen (names.freeThen (
          levels.freeThen (exprs.freeThen (aux.freeThen (inductAux.freeThen (bytes.freeThen none)))))))))
      | some b =>
        let b := (writeHeader b h v full).copyFromRo v.ro v.bytePoolOff v.numStrBytes.toUInt64
        let (b, bytes) := writeBytes b bytes 0 bytes.len
        let b := (pad b (h.auxU32Off - b.len)).copyFromRo v.ro v.auxU32Off (4 * v.numAuxU32.toUInt64)
        let (b, aux) := writeWords b aux 0 aux.len
        let b := (pad b (h.namesOff - b.len)).copyFromRo v.ro v.namesOff (16 * v.numNames.toUInt64)
        let (b, names) := writeWords b names 0 names.len
        let b := b.copyFromRo v.ro v.levelsOff (16 * v.numLevels.toUInt64)
        let (b, levels) := writeWords b levels 0 levels.len
        let b := if full then b.copyFromRo v.ro v.exprsOff (24 * v.numExprs.toUInt64) else b
        let (b, exprs) := writeWords b exprs 0 exprs.len
        let b := if full then b.copyFromRo v.baseHdrs 0 (8 * v.numExprs.toUInt64) else b
        let (b, exprHdrs) := writeHeaders b exprHdrs 0 exprHdrs.len
        let b := b.copyFromRo v.ro v.declsOff (32 * v.numDecls.toUInt64)
        let (b, consts) := writeWords b consts 0 consts.len
        let (b, m) := writeTable b m 0 size
        let b := m.freeThen b
        let (b, inductAux) := writeWords b inductAux 0 inductAux.len
        let (b, wellKnown) := writeTable (pad b (h.wellKnownOff - b.len)) wellKnown 0 WellKnown.count
        let env : Phase1Env := ⟨v, exprHdrs, consts, wellKnown, names, levels, exprs, aux, inductAux, bytes⟩
        if b.len == total then some (env, b) else env.freeThen (b.freeThen none)

/-- The caller retains the builder for subsequent waves. -/
def snapshotDelta (e : Phase1Env) : Option (Phase1Env × LinBuf) :=
  e.snapshot false

/-- Only the parallel path materializes both base tables. The returned
buffer owns the entire image for the duration of fork and join. -/
def sealToLinBuf (e : Phase1Env) : Option LinBuf :=
  match e.snapshot true with
  | none => none
  | some (env, b) => env.freeThen (some b)

end Phase1Env

end LambekKernel
