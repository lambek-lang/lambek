import LambekKernel.Env
import LambekKernel.KexpParse
import LambekKernel.Sha256

/-! Lean 4.36 compacted regions → KEXP v1. Pointers are never machine
addresses here. Relocation maps each module's three local address spaces
into disjoint offsets of the immutable input. All work stacks are explicit. -/
namespace LambekKernel.OleanParse
open LambekStd Kexp

structure Region where
  start : UInt64
  size : UInt64
  base : UInt64

structure Module where
  pub : Region
  srv : Region
  prv : Region

/-- A logical byte offset spans the three disjoint siblings. Region
validation keeps every scalar and byte run inside one mapping. For stdin
the entire original wire image is the first span. -/
structure Input where
  pub : RoBytes
  srv : RoBytes
  prv : RoBytes
  serverStart : UInt64
  privateStart : UInt64
  len : UInt64
  frame : UInt32

def mapped (a b c : RoBytes) (frame : UInt32) : Input :=
  ⟨a,b,c,a.len,a.len+b.len,a.len+b.len+c.len,frame⟩

def single (a : RoBytes) : Input := ⟨a,a,a,a.len,a.len,a.len,NONE_ID⟩

namespace Input

def getByte (r : Input) (i : UInt64) : UInt8 :=
  if i < r.serverStart then r.pub.getByte i else
  if i < r.privateStart then r.srv.getByte (i-r.serverStart) else
  r.prv.getByte (i-r.privateStart)

def readU16LE (r : Input) (i : UInt64) : UInt16 :=
  if i < r.serverStart then r.pub.readU16LE i else
  if i < r.privateStart then r.srv.readU16LE (i-r.serverStart) else
  r.prv.readU16LE (i-r.privateStart)

def readU32LE (r : Input) (i : UInt64) : UInt32 :=
  if i < r.serverStart then r.pub.readU32LE i else
  if i < r.privateStart then r.srv.readU32LE (i-r.serverStart) else
  r.prv.readU32LE (i-r.privateStart)

def readU64LE (r : Input) (i : UInt64) : UInt64 :=
  if i < r.serverStart then r.pub.readU64LE i else
  if i < r.privateStart then r.srv.readU64LE (i-r.serverStart) else
  r.prv.readU64LE (i-r.privateStart)

def copy (r : Input) (b : LinBuf) (i n : UInt64) : LinBuf :=
  if i < r.serverStart then b.copyFromRo r.pub i n else
  if i < r.privateStart then b.copyFromRo r.srv (i-r.serverStart) n else
  b.copyFromRo r.prv (i-r.privateStart) n

def hash (r : Input) (i n : UInt64) : UInt64 :=
  if i < r.serverStart then KexpParse.hashBytes r.pub i n else
  if i < r.privateStart then KexpParse.hashBytes r.srv (i-r.serverStart) n else
  KexpParse.hashBytes r.prv (i-r.privateStart) n

def low (r : Input) (i n : UInt64) : UInt64 :=
  if i < r.serverStart then KexpParse.lowBytes r.pub i n 0 else
  if i < r.privateStart then KexpParse.lowBytes r.srv (i-r.serverStart) n 0 else
  KexpParse.lowBytes r.prv (i-r.privateStart) n 0
end Input

def region (r : Input) (i n : UInt64) : Option Region :=
  if n == 0 then some ⟨i,0,0⟩ else
  if n < 104 || n % 8 != 0 || n > r.len-i ||
      r.readU64LE i != 0x3400056e61656c6f || r.readU64LE (i+8) != 0x63722d302e38332e ||
      r.readU64LE (i+16) != 0x32 || r.readU64LE (i+88) != n-104 then none else
  let base := r.readU64LE (i+80)
  if base % 8 != 0 || base+n < base then none else some ⟨i,n,base⟩

def overlaps (a b : Region) : Bool :=
  a.size != 0 && b.size != 0 && a.base < b.base+b.size && b.base < a.base+a.size

-- Offset 0 signals failure, 1 is the boxed representation of scalar zero.
def relocate (m : Module) (p : UInt64) : UInt64 :=
  if p == 1 then 1 else if p % 8 != 0 then 0 else
  let a := p-m.pub.base
  let b := p-m.srv.base
  let c := p-m.prv.base
  if a >= 104 && a < m.pub.size then m.pub.start+a else
  if b >= 104 && b < m.srv.size then m.srv.start+b else
  if c >= 104 && c < m.prv.size then m.prv.start+c else 0

def remaining (m : Module) (p : UInt64) : UInt64 :=
  if p < 104 then 0 else if p < m.srv.start then m.srv.start-p
  else if p < m.prv.start then m.prv.start-p else m.prv.start+m.prv.size-p

@[inline] def field (r : Input) (m : Module) (p i : UInt64) : UInt64 :=
  relocate m (r.readU64LE (p+8+8*i))

@[inline] def tag (r : Input) (p : UInt64) := (r.getByte (p+7)).toUInt32

def shape (r : Input) (m : Module) (p : UInt64) (t n size : UInt32) : Bool :=
  remaining m p >= size.toUInt64 && r.readU32LE p == 0 &&
    r.readU32LE (p+4) == (size ||| (n <<< 16) ||| (t <<< 24))

def cons (r : Input) (m : Module) (p : UInt64) := shape r m p 1 2 24

def arrayOK (r : Input) (m : Module) (p : UInt64) : Bool :=
  let n := remaining m p
  n >= 24 && r.readU64LE p == 0xf600000100000000 &&
    r.readU64LE (p+8) == r.readU64LE (p+16) && r.readU64LE (p+8) <= (n-24)/8

def stringSize (r : Input) (m : Module) (p : UInt64) : UInt64 :=
  let avail := remaining m p
  if avail < 33 || r.readU64LE p != 0xf900000100000000 then 0 else
  let n := r.readU64LE (p+8)
  if n == 0 || n > avail-32 || n != r.readU64LE (p+16) ||
      r.readU64LE (p+24) >= n || r.getByte (p+31+n) != 0 then 0 else n

def byteArraySize (r : Input) (m : Module) (p : UInt64) : Option UInt64 :=
  let avail := remaining m p
  if avail < 24 || r.readU64LE p != 0xf801000100000000 then none else
  let n := r.readU64LE (p+8)
  if n > avail-24 || n != r.readU64LE (p+16) then none else some n

def trim (r : Input) (p n : UInt64) : UInt64 :=
  if n = 0 then 0 else if r.getByte (p+n-1) != 0 then n else trim r p (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

structure Magnitude where
  small : UInt64
  off : UInt64
  len : UInt64

def magnitude (r : Input) (m : Module) (x : UInt64) : Option Magnitude :=
  if x % 2 == 1 then
    let k := x >>> 1
    some ⟨k,0,(71 - BitOps.clz64 k)/8⟩
  else
    let p := relocate m x
    match byteArraySize r m p with
    | none => none
    | some n =>
      let len := trim r (p+24) n
      some ⟨if len == 0 || len > 8 then 0 else r.low (p+24) len, p+24, len⟩

-- Store the validated regions in module ordinal order. Only indexed declarations
-- can refer to these rows.
structure Directory where
  table : LinU64Buf
  components : LinBuf

def Directory.freeThen {α : Type} (d : Directory) (x : α) : α :=
  d.table.freeThen (d.components.freeThen x)

def storeModule (d : Directory) (i : UInt64) (m : Module) : Directory :=
  let ⟨rows,bytes⟩ := d
  let j := 9*i
  let rows := ((rows.set j m.pub.start).set (j+1) m.pub.size).set (j+2) m.pub.base
  let rows := ((rows.set (j+3) m.srv.start).set (j+4) m.srv.size).set (j+5) m.srv.base
  ⟨((rows.set (j+6) m.prv.start).set (j+7) m.prv.size).set (j+8) m.prv.base,bytes⟩

@[noinline] def readRow (rows : LinU64Buf) (i : UInt32) : LinU64Buf × Module :=
  let j := 9*i.toUInt64
  let m : Module := ⟨⟨rows.get j,rows.get (j+1),rows.get (j+2)⟩,
          ⟨rows.get (j+3),rows.get (j+4),rows.get (j+5)⟩,
          ⟨rows.get (j+6),rows.get (j+7),rows.get (j+8)⟩⟩
  (rows,m)

def moduleAt (d : Directory) (i : UInt32) : Directory × Module :=
  let (rows,m) := readRow d.table i
  (⟨rows,d.components⟩,m)

def constants (r : Input) (m : Module) (start : UInt64) : UInt64 :=
  let p := relocate m (r.readU64LE (start+96))
  if !shape r m p 0 7 72 || r.getByte (p+64) > 1 then 0 else
  let names := field r m p 1
  let cs := field r m p 2
  if !arrayOK r m (field r m p 0) || !arrayOK r m names || !arrayOK r m cs ||
      r.readU64LE (names+8) != r.readU64LE (cs+8) then 0 else cs

structure Info where
  kind : UInt32
  val : UInt64
  cv : UInt64
  flag : UInt32
  inductFlags : UInt32

def info (r : Input) (m : Module) (p : UInt64) : Option Info :=
  if p < 104 then none else
  let k := tag r p
  if k > 7 || !shape r m p k 1 16 then none else
  let v := field r m p 0
  let n : UInt32 := if k == 1 then 4 else if k == 2 || k == 3 then 3
    else if k == 5 then 6 else if k == 6 then 5 else if k == 7 then 7 else 1
  if !shape r m v 0 n (8*n + (if k == 2 then 8 else 16)) then none else
  let cv := field r m v 0
  if !shape r m cv 0 3 32 then none else
  let sOff := v+8+8*n.toUInt64
  let flag := if k == 2 then 0 else
    (r.getByte (sOff+(if k == 5 || k == 7 then 1 else 0))).toUInt32
  if flag > (if k == 1 then 2 else if k == 4 then 3 else 1) then none else
  if k != 5 then some ⟨k,v,cv,flag,0⟩ else
  let bRec := r.getByte sOff
  let bImp := r.getByte (sOff+2)
  let bK := r.getByte (sOff+3)
  let bProj := r.getByte (sOff+4)
  let bEta := r.getByte (sOff+5)
  let bLarge := r.getByte (sOff+6)
  if bRec > 1 || bImp > 1 || bK > 1 || bProj > 1 || bEta > 1 || bLarge > 1 then none else
  let fl := (bImp.toUInt32 <<< 3) ||| (bK.toUInt32 <<< 4) |||
    (bProj.toUInt32 <<< 5) ||| (bEta.toUInt32 <<< 6) ||| (bLarge.toUInt32 <<< 7)
  some ⟨k,v,cv,flag,fl⟩

-- A DFS may resume a module after visiting its dependencies. Keep the
-- absolute offset as the key throughout indexing and DFS. Each 256-byte
-- block has a directory word, initially zero. On first use append a mask
-- and one ID per possible object header, in increasing address order.
-- Rank is injective even for overlapping objects in malformed input.
-- Word zero is reserved for absent entries.
def headerMask (r : Input) (base n : UInt64) (bits : UInt32) : UInt32 :=
  if n = 0 then bits else
  let h := r.readU64LE (base + 8*(n-1))
  -- Every memoized shape has rc = 0 and a byte size in [24,56].
  -- This filter only allocates space. Readers still check the full shape.
  let size := (h >>> 32).toUInt16
  let bit : UInt32 := if h.toUInt32 == 0 && size >= 24 && size <= 56 then 1 else 0
  headerMask r base (n-1) ((bits <<< 1) ||| bit)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def zeroWords (v : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if n = 0 then v else zeroWords (v.push 0) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

@[inline] def memoRank (base : UInt64) (bits : UInt32) (p : UInt64) : UInt64 :=
  let bit : UInt32 := 1 <<< ((p.toUInt32 / 8) &&& 31)
  if bits &&& bit == 0 then 0 else base + 1 + (BitOps.popcnt32 (bits &&& (bit-1))).toUInt64

def memoSlot (v : LinU32Vec) (p : UInt64) : LinU32Vec × UInt64 :=
  let base := (v.get (1 + p / 256)).toUInt64
  (v,memoRank base (v.get base) p)

-- An existing block needs only a rank lookup. The allocation path owns
-- the vector through reserve and publishes the new block exactly once.
@[noinline] def memoLookup (v : LinU32Vec) (base p : UInt64) : Option (LinU32Vec × UInt64) :=
  let slot := memoRank base (v.get base) p
  if slot == 0 then v.freeThen none else some (v,slot)

@[noinline] def memoAllocate (r : Input) (v : LinU32Vec) (i p : UInt64) :
    Option (LinU32Vec × UInt64) :=
  let start := p - p%256
  let n := (r.len-start)/8
  let bits := headerMask r start (if n < 32 then n else 32) 0
  let count := (BitOps.popcnt32 bits).toUInt64
  match v.reserve (1+count) with
  | none => none
  | some v =>
    let base := v.len
    let v := v.set i base.toUInt32
    memoLookup (zeroWords (v.push bits) count) base p

def memoOpen (r : Input) (v : LinU32Vec) (p : UInt64) : Option (LinU32Vec × UInt64) :=
  if p < 104 || p >= r.len then v.freeThen none else
  let i := 1 + p/256
  let base := (v.get i).toUInt64
  if base == 0 then memoAllocate r v i p else memoLookup v base p

def memoWrite (v : LinU32Vec) (p : UInt64) (value : UInt32) : LinU32Vec :=
  let (v,slot) := memoSlot v p
  v.set slot value

-- The high two bits distinguish names, levels and expressions.
-- All ones means in progress.
def nameSort : UInt32 := 0
def levelSort : UInt32 := 0x40000000
def exprSort : UInt32 := 0x80000000

structure Special where
  eqId : UInt32
  quotId : UInt32
  natId : UInt32
  stringId : UInt32
  byteArrayId : UInt32
  sorryId : UInt32

def remember (w : Special) (key : UInt64) (id : UInt32) : Special :=
  if key == 0x7145 then {w with eqId := id} else
  if key == 0x746f7551 then {w with quotId := id} else
  if key == 0x74614e then {w with natId := id} else
  if key == 0x676e69727453 then {w with stringId := id} else
  if key == 0x78417972726f73 then {w with sorryId := id} else w

-- Name records contain tag, parent, two component words, hash-chain link,
-- module index, ConstantInfo offset and DFS colour. Components live in a
-- separate byte pool so no input address escapes its module.
structure Index where
  rows : Directory
  memo : LinU32Vec
  slots : LinU32Buf
  names : LinU32Vec
  wk : Special
  byteCount : UInt64

@[noinline] def joinIndex (rows : Directory) (m : LinU32Vec) (b : LinU32Buf) (n : LinU32Vec) (w : Special) (c : UInt64) : Index :=
  ⟨rows,m,b,n,w,c⟩

def Index.freeThen {α : Type} (s : Index) (x : α) : α :=
  s.rows.freeThen (s.memo.freeThen (s.slots.freeThen (s.names.freeThen x)))

def four (v : LinU32Vec) (a b c d : UInt32) :=
  (((v.push a).push b).push c).push d

def equalComponent (r : Input) (b : LinBuf) (x y n : UInt64) : LinBuf × Bool :=
  if n = 0 then (b,true) else
  if b.getByte x != r.getByte y then (b,false) else equalComponent r b (x+1) (y+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def probe (r : Input) (bytes : LinBuf) (ns : LinU32Vec) (t parent a b id : UInt32) (fuel : UInt64) :
    LinBuf × LinU32Vec × UInt32 :=
  if id == 0 then (bytes,ns,0) else if fuel = 0 then (bytes,ns,NONE_ID) else
  let i := 8*id.toUInt64
  let x := ns.get (i+2)
  let (bytes,ok) := if ns.get i != t || ns.get (i+1) != parent || ns.get (i+3) != b then (bytes,false)
    else if t == NameTag.num then (bytes,a == x)
    else equalComponent r bytes x.toUInt64 a.toUInt64 b.toUInt64
  if ok then (bytes,ns,id)
  else probe r bytes ns t parent a b (ns.get (i+4)) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def intern (r : Input) (s : Index) (p : UInt64) (t parent a b : UInt32) : Option Index :=
  let ⟨⟨rows,bytes⟩,memo,slots,ns,w,c⟩ := s
  let h := if t == NameTag.num then a.toUInt64 ||| (b.toUInt64 <<< 32)
           else r.hash a.toUInt64 b.toUInt64
  let slot := KexpParse.mix parent.toUInt64 h % slots.len
  let head := slots.get slot
  let next := ns.len/8
  let (bytes,ns,old) := probe r bytes ns t parent a b head next
  if old != 0 then some (joinIndex ⟨rows,bytes⟩ (memoWrite memo p (old+1)) slots ns w c) else
  let n := if t == NameTag.num then 0 else b.toUInt64
  let off := bytes.len
  let space := if off+n > 0xffffffff || next >= 0x3ffffffe then bytes.freeThen none else bytes.reserve n
  match space with
  | none => rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen none)))
  | some bytes =>
    match ns.reserve 8 with
    | none => rows.freeThen (memo.freeThen (slots.freeThen (bytes.freeThen none)))
    | some ns =>
      let id := next.toUInt32
      let x := if t == NameTag.num then a else off.toUInt32
      let bytes := if n == 0 then bytes else r.copy bytes a.toUInt64 n
      let ns := four (four ns t parent x b) head 0 0 0
      let w := if t == 1 && parent == 0 && b <= 7 && b != 0 && r.getByte (a.toUInt64+n-1) != 0
        then remember w (r.low a.toUInt64 n) id
        else if t == 1 && parent == 0 && b == 9 &&
            r.readU64LE a.toUInt64 == 0x6172724165747942 && r.getByte (a.toUInt64+8) == 0x79
        then {w with byteArrayId := id} else w
      some (joinIndex ⟨rows,bytes⟩ (memoWrite memo p (id+1)) (slots.set slot id) ns w (c+n))

def memoId (memo : LinU32Vec) (p : UInt64) (sort : UInt32) : LinU32Vec × UInt32 :=
  let (memo,slot) := memoSlot memo p
  let v := memo.get slot
  let id := if p == 1 && sort != exprSort then 0
    else if p < 104 || v == 0 || v &&& 0xc0000000 != sort then NONE_ID else (v-1) &&& 0x3fffffff
  (memo,id)

def nameNode (r : Input) (m : Module) (idx : Index) (p : UInt64) : Option Index :=
  let ⟨rows,memo,slots,ns,w,c⟩ := idx
  let (memo,parent) := memoId memo (field r m p 0) nameSort
  let s := joinIndex rows memo slots ns w c
  if parent == NONE_ID then s.freeThen none else
  if tag r p == 1 then
    let q := field r m p 1
    let n := stringSize r m q
    if n == 0 then s.freeThen none else intern r s p 1 parent (q+32).toUInt32 (n-1).toUInt32
  else
    match magnitude r m (r.readU64LE (p+16)) with
    | none => s.freeThen none
    | some k =>
      if k.len > 8 then intern r s p 3 parent k.off.toUInt32 k.len.toUInt32
      else intern r s p 2 parent k.small.toUInt32 (k.small >>> 32).toUInt32

def nameUp (r : Input) (m : Module) (idx : Index) (stk : LinU32Vec) (stop fuel : UInt64) :
    Option (Index × LinU32Vec) :=
  if stk.len == stop then some (idx,stk) else
  if fuel = 0 then idx.freeThen (stk.freeThen none) else
  let i := stk.len-1
  match nameNode r m idx (stk.get i).toUInt64 with
  | none => stk.freeThen none
  | some idx => nameUp r m idx (stk.truncate i) stop (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def nameDown (r : Input) (m : Module) (idx : Index) (stk : LinU32Vec) (p stop fuel : UInt64) :
    Option (Index × LinU32Vec) :=
  if p == 1 then nameUp r m idx stk stop (stk.len-stop) else
  if fuel = 0 then idx.freeThen (stk.freeThen none) else
  let ⟨rows,memo,slots,ns,w,c⟩ := idx
  match memoOpen r memo p with
  | none => rows.freeThen (slots.freeThen (ns.freeThen (stk.freeThen none)))
  | some (memo,slot) =>
    let v := memo.get slot
    if v != 0 then
      let idx := joinIndex rows memo slots ns w c
      if v >= levelSort then idx.freeThen (stk.freeThen none)
      else nameUp r m idx stk stop (stk.len-stop)
    else
      let t := tag r p
      if (t != 1 && t != 2) || !shape r m p t 2 32 then
        rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen (stk.freeThen none))))
      else
        match stk.reserve 1 with
        | none => rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen none)))
        | some stk =>
          let idx := joinIndex rows (memo.set slot NONE_ID) slots ns w c
          nameDown r m idx (stk.push p.toUInt32) (field r m p 0) stop (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def nameId (r : Input) (m : Module) (idx : Index) (stk : LinU32Vec) (p : UInt64) :
    Option (Index × LinU32Vec × UInt32) :=
  match nameDown r m idx stk p stk.len (r.len/8) with
  | none => none
  | some (idx,stk) =>
    let ⟨rows,memo,slots,ns,w,c⟩ := idx
    let (memo,id) := memoId memo p nameSort
    some (joinIndex rows memo slots ns w c,stk,id)

-- Independent modules may generate the same equational theorem. Compare
-- ConstantVal and the mutual name list modulo relocation. Proof bodies can
-- differ. This is intentionally a sufficient, structural equality test.
structure Dag where
  idx : Index
  stk : LinU32Vec
  levels : LinU32Vec
  exprs : LinU32Vec
  aux : LinU32Vec
  bytes : LinBuf

def Dag.freeThen {α : Type} (s : Dag) (x : α) : α :=
  let ⟨idx,k,l,e,a,b⟩ := s
  idx.freeThen (k.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen x)))))

@[noinline] def joinDag (idx : Index) (k l e a : LinU32Vec) (b : LinBuf) : Dag :=
  ⟨idx,k,l,e,a,b⟩

def getName (r : Input) (m : Module) (s : Dag) (p : UInt64) : Option (Dag × UInt32) :=
  let ⟨idx,k,l,e,a,b⟩ := s
  match nameId r m idx k p with
  | none => l.freeThen (e.freeThen (a.freeThen (b.freeThen none)))
  | some (idx,k,id) => some (joinDag idx k l e a b,id)

def putMemo (idx : Index) (p : UInt64) (v : UInt32) : Index :=
  let ⟨rows,memo,slots,ns,w,c⟩ := idx
  joinIndex rows (memoWrite memo p v) slots ns w c

def pushExpr (s : Dag) (p : UInt64) (x : ExprRec) : Option Dag :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let id := e.len/6
  match e.reserve 6 with
  | none => idx.freeThen (k.freeThen (l.freeThen (a.freeThen (b.freeThen none))))
  | some e =>
    -- The high bit is cleared when DFS first visits this expression.
    let e := ((four e (x.tag ||| LOCAL_BIT) x.a x.b x.c).push x.d).push x.e
    some (joinDag (putMemo idx p (exprSort+id.toUInt32+1)) k l e a b)

def pushLevel (s : Dag) (p : UInt64) (t x y : UInt32) : Option Dag :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let id := l.len/4
  match l.reserve 4 with
  | none => idx.freeThen (k.freeThen (e.freeThen (a.freeThen (b.freeThen none))))
  | some l =>
    some (joinDag (putMemo idx p (levelSort+id.toUInt32+1)) k (four l t x y 0) e a b)

def putSmall (b : LinBuf) (v n : UInt64) : LinBuf :=
  if n = 0 then b else putSmall (b.push v.toUInt8) (v >>> 8) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def literal (r : Input) (s : Dag) (p : UInt64) (litTag : UInt32) (v : Magnitude) : Option Dag :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let off := b.len
  match b.reserve v.len with
  | none => idx.freeThen (k.freeThen (l.freeThen (e.freeThen (a.freeThen none))))
  | some b =>
    let b := if v.off == 0 then putSmall b v.small v.len else r.copy b v.off v.len
    let small := litTag == 7 && v.len <= 8 && v.small < 0x8000000000000000
    let x := if small then v.small else 0
    pushExpr (joinDag idx k l e a b) p
      ⟨litTag,off.toUInt32,v.len.toUInt32,x.toUInt32,(x >>> 32).toUInt32,
       if small then 1 else 0⟩

def emitLit (r : Input) (m : Module) (s : Dag) (p q : UInt64) : Option Dag :=
  if shape r m q 0 1 16 then
    match magnitude r m (r.readU64LE (q+8)) with
    | none => s.freeThen none
    | some v => literal r s p 7 v
  else if shape r m q 1 1 16 then
    let a := field r m q 0
    let n := stringSize r m a
    if n == 0 then s.freeThen none else literal r s p 8 ⟨0,a+32,n-1⟩
  else if shape r m q 2 1 16 then
    let a := field r m q 0
    match byteArraySize r m a with
    | none => s.freeThen none
    | some n => literal r s p 9 ⟨0,a+24,n⟩
  else s.freeThen none

-- Lists are traversed in wire order. Level IDs are available by the
-- time a const frame closes. Parameter names are interned here directly.
def putList (r : Input) (m : Module) (s : Dag) (names : Bool) (q fuel : UInt64) :
    Option Dag :=
  if q == 1 then some s else
  if fuel = 0 then s.freeThen none else
  if !cons r m q then s.freeThen none else
  let p := field r m q 0
  let res := if names then getName r m s p else
    let ⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩ := s
    let (memo,id) := memoId memo p levelSort
    some (joinDag (joinIndex rows memo slots ns w c) k l e a b,id)
  match res with
  | none => none
  | some (s,id) =>
    if id == NONE_ID then s.freeThen none else
    let ⟨idx,k,l,e,a,b⟩ := s
    match a.reserve 1 with
    | none => idx.freeThen (k.freeThen (l.freeThen (e.freeThen (b.freeThen none))))
    | some a =>
      putList r m (joinDag idx k l e (a.push id) b) names (field r m q 1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def listIds (r : Input) (m : Module) (s : Dag) (names : Bool) (q : UInt64) :
    Option (Dag × UInt32 × UInt32) :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let off := a.len
  match putList r m (joinDag idx k l e a b) names q (r.len/8) with
  | none => none
  | some s =>
    let ⟨idx,k,l,e,a,b⟩ := s
    let n := a.len-off
    some (joinDag idx k l e a b,off.toUInt32,n.toUInt32)

def child (s : Dag) (p : UInt64) (lev : Bool) : Dag × UInt32 :=
  let ⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩ := s
  let (memo,id) := memoId memo p (if lev then levelSort else exprSort)
  (joinDag (joinIndex rows memo slots ns w c) k l e a b,id)

def closeNode (r : Input) (m : Module) (s : Dag) (p : UInt64) (lev : Bool) : Option Dag :=
  let t := tag r p
  let x := field r m p 0
  if lev then
    if t == 4 then
      match getName r m s x with
      | none => none
      | some (s,id) => pushLevel s p t id 0
    else
      let (s,a) := child s x true
      if t == 1 then pushLevel s p t a 0 else
      let (s,b) := child s (field r m p 1) true
      pushLevel s p t a b
  else if t == 0 then
    match magnitude r m (r.readU64LE (p+8)) with
    | none => s.freeThen none
    | some v => if v.len > 8 then s.freeThen none else
      pushExpr s p ⟨0,v.small.toUInt32,(v.small >>> 32).toUInt32,0,0,0⟩
  else if t == 3 then
    let (s,u) := child s x true
    pushExpr s p ⟨1,u,0,0,0,0⟩
  else if t == 5 then
    let (s,f) := child s x false
    let (s,a) := child s (field r m p 1) false
    pushExpr s p ⟨3,f,a,0,0,0⟩
  else if t == 9 then emitLit r m s p x
  else if t == 10 then
    let (s,a) := child s (field r m p 1) false
    pushExpr s p ⟨10,a,0,0,0,0⟩
  else
    match getName r m s x with
    | none => none
    | some (s,id) =>
      if t == 4 then
        match listIds r m s false (field r m p 1) with
        | none => none
        | some (s,off,n) => pushExpr s p ⟨2,id,off,n,0,0⟩
      else
        let (s,y) := child s (field r m p 2) false
        if t == 11 then
          let i := r.readU64LE (p+16)
          if i % 2 == 0 || i >>> 33 != 0 then s.freeThen none else
          pushExpr s p ⟨11,id,(i >>> 1).toUInt32,y,0,0⟩
        else
          let (s,a) := child s (field r m p 1) false
          if t == 8 then
            let (s,z) := child s (field r m p 3) false
            pushExpr s p ⟨6,id,a,y,z,(r.getByte (p+48)).toUInt32⟩
          else
            let bi := (r.getByte (p+40)).toUInt32
            if bi > 3 then s.freeThen none else pushExpr s p ⟨t-2,id,bi,a,y,0⟩

-- The two low offset bits encode enter/leave and expression/level.
def scheduleLevels (r : Input) (m : Module) (stk : LinU32Vec) (p fuel : UInt64) :
    Option LinU32Vec :=
  if p == 1 then some stk else
  if fuel = 0 then stk.freeThen none else
  if !cons r m p then stk.freeThen none else
  let q := field r m p 0
  if q == 1 then scheduleLevels r m stk (field r m p 1) (fuel-1) else
  match stk.reserve 1 with
  | none => none
  | some stk => scheduleLevels r m (stk.push (q.toUInt32+2)) (field r m p 1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def levelTask (stk : LinU32Vec) (p : UInt64) : LinU32Vec :=
  if p == 1 then stk else stk.push (p.toUInt32+2)

def exprArity (t : UInt32) : UInt32 :=
  if t == 0 || t == 3 || t == 9 then 1 else
  if t == 4 || t == 5 || t == 10 then 2 else if t == 8 then 4 else 3

def schedule (r : Input) (m : Module) (stk : LinU32Vec) (p : UInt64) (lev : Bool) :
    Option LinU32Vec :=
  let t := tag r p
  if lev then
    let n := if t == 2 || t == 3 then 2 else 1
    if t < 1 || t > 4 || !shape r m p t n (16+8*n) then stk.freeThen none else
    let stk := stk.push (p.toUInt32+3)
    let stk := if n == 2 then levelTask stk (field r m p 1) else stk
    some (if t == 4 then stk else levelTask stk (field r m p 0))
  else
    let n := exprArity t
    let size := 16+8*n + (if t-6 <= 2 then 8 else 0)
    if t == 1 || t == 2 || t > 11 || !shape r m p t n size then stk.freeThen none else
    let stk := stk.push (p.toUInt32+1)
    if t == 3 then some (levelTask stk (field r m p 0)) else
    if t == 4 then scheduleLevels r m stk (field r m p 1) (r.len/8) else
    let stk := if t == 8 then stk.push (field r m p 3).toUInt32 else stk
    let stk := if (t-6 <= 2) || t == 11 then stk.push (field r m p 2).toUInt32 else stk
    let stk := if (t-5 <= 3) || t == 10 then stk.push (field r m p 1).toUInt32 else stk
    some (if t == 5 then stk.push (field r m p 0).toUInt32 else stk)

-- Enter tasks only need the memo and work stack. Keep the rest of the
-- DAG out of the loop until a leave task needs to emit a record. Charge
-- one unit of fuel per task, including the leave returned to walk.
def openNodes (r : Input) (m : Module) (memo k : LinU32Vec) (stop fuel : UInt64) :
    Option (LinU32Vec × LinU32Vec × UInt64) :=
  if fuel = 0 then memo.freeThen (k.freeThen none) else
  if k.len == stop then some (memo,k,fuel) else
  let i := k.len-1
  let task := k.get i
  if task &&& 1 != 0 then some (memo,k,fuel-1) else
  let p := (task &&& 0xfffffff8).toUInt64
  let lev := task &&& 2 != 0
  let k := k.truncate i
  match memoOpen r memo p with
  | none => k.freeThen none
  | some (memo,slot) =>
    let old := memo.get slot
    if old != 0 then
      if old &&& 0xc0000000 != (if lev then levelSort else exprSort) then
        memo.freeThen (k.freeThen none)
      else openNodes r m memo k stop (fuel-1)
    else
      match k.reserve 4 with
      | none => memo.freeThen none
      | some k =>
        match schedule r m k p lev with
        | none => memo.freeThen none
        | some k => openNodes r m (memo.set slot NONE_ID) k stop (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def walk (r : Input) (m : Module) (s : Dag) (stop fuel : UInt64) : Option Dag :=
  let ⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩ := s
  match openNodes r m memo k stop fuel with
  | none => rows.freeThen (slots.freeThen (ns.freeThen (l.freeThen
      (e.freeThen (a.freeThen (b.freeThen none))))))
  | some (memo,k,left) =>
    let idx := joinIndex rows memo slots ns w c
    if k.len == stop then some (joinDag idx k l e a b) else
    let i := k.len-1
    let task := k.get i
    let p := (task &&& 0xfffffff8).toUInt64
    let s := joinDag idx (k.truncate i) l e a b
    if p == 0 then s.freeThen none else
    if _h : left < fuel then
      match closeNode r m s p (task &&& 2 != 0) with
      | none => none
      | some s => walk r m s stop left
    else s.freeThen none
termination_by fuel.toNat
decreasing_by exact _h

def exprId (r : Input) (m : Module) (s : Dag) (p : UInt64) : Option (Dag × UInt32) :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let stop := k.len
  match k.reserve 1 with
  | none => idx.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen none))))
  | some k =>
    match walk r m (joinDag idx (k.push p.toUInt32) l e a b) stop r.len with
    | none => none
    | some s => some (child s p false)

-- Only the generating declarations are published. Constructor and recursor
-- names redirect to their inductive block. The DFS colour lives on names.
def lookup (r : Input) (s : Dag) (id : UInt32) (mark : Bool) :
    Option (Dag × Module × Info) :=
  let ⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩ := s
  let i := 8*id.toUInt64
  if id == 0 || i+8 > ns.len || ns.get (i+6) == 0 ||
      (r.frame != NONE_ID && ns.get (i+5) != r.frame) then
    rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen (k.freeThen (l.freeThen
      (e.freeThen (a.freeThen (b.freeThen none))))))))
  else
    let frame := ns.get (i+5)
    let p := ns.get (i+6)
    let ns := if mark then ns.set (i+7) (ns.get (i+7) ||| 1) else ns
    let (rows,m) := moduleAt rows frame
    let s := joinDag (joinIndex rows memo slots ns w c) k l e a b
    match info r m p.toUInt64 with
    | none => s.freeThen none
    | some ci => some (s,m,ci)

def auxAt (s : Dag) (i : UInt64) : Dag × UInt32 :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let x := a.get i
  (joinDag idx k l e a b,x)

def allocateEntries (s : Dag) (n : UInt64) : Option (Dag × UInt64) :=
  let ⟨idx,k,l,e,a,b⟩ := s
  let pos := a.len
  match a.reserve n with
  | none => idx.freeThen (k.freeThen (l.freeThen (e.freeThen (b.freeThen none))))
  | some a => some (joinDag idx k l e (zeroWords a n) b,pos)

def signatures (r : Input) (s : Dag) (parent : UInt32) (src dst n : UInt64) :
    Option Dag :=
  if n = 0 then some s else
  let (s,id) := auxAt s src
  match lookup r s id false with
  | none => none
  | some (s,m,ci) =>
    if ci.kind != 6 then s.freeThen none else
    match getName r m s (field r m ci.val 1) with
    | none => none
    | some (s,owner) =>
      if owner != parent then s.freeThen none else
      match exprId r m s (field r m ci.cv 2) with
      | none => none
      | some (s,ty) =>
        let ⟨idx,k,l,e,a,b⟩ := s
        let a := (a.set dst id).set (dst+1) ty
        signatures r (joinDag idx k l e a b) parent (src+1) (dst+2) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def inductTypes (r : Input) (s : Dag) (src dst n : UInt64) : Option Dag :=
  if n = 0 then some s else
  let (s,id) := auxAt s src
  match lookup r s id false with
  | none => none
  | some (s,m,ci) =>
    if ci.kind != 5 then s.freeThen none else
    match exprId r m s (field r m ci.cv 2) with
    | none => none
    | some (s,ty) =>
      match listIds r m s true (field r m ci.val 4) with
      | none => none
      | some (s,names,count) =>
        match allocateEntries s (2*count.toUInt64) with
        | none => none
        | some (s,pos) =>
          match signatures r s id names.toUInt64 pos count.toUInt64 with
          | none => none
          | some s =>
            let ⟨idx,k,l,e,a,b⟩ := s
            let a := ((((a.set dst id).set (dst+1) ty).set (dst+2) pos.toUInt32).set (dst+3) count).set (dst+4) ci.inductFlags
            inductTypes r (joinDag idx k l e a b) (src+1) (dst+5) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def makeInduct (r : Input) (m : Module) (s : Dag) (ci : Info) (id off len : UInt32) :
    Option (Dag × DeclRec) :=
  let params := r.readU64LE (ci.val+16)
  if params % 2 == 0 || params >>> 33 != 0 then s.freeThen none else
  match listIds r m s true (field r m ci.val 3) with
  | none => none
  | some (s,names,count) =>
    match allocateEntries s (5*count.toUInt64) with
    | none => none
    | some (s,pos) =>
      match inductTypes r s names.toUInt64 pos count.toUInt64 with
      | none => none
      | some s => some (s,⟨5,id,off,len,(params >>> 1).toUInt32,pos.toUInt32,ci.flag,count⟩)

def makeDecl (r : Input) (m : Module) (s : Dag) (ci : Info) (id : UInt32) :
    Option (Dag × DeclRec) :=
  match listIds r m s true (field r m ci.cv 1) with
  | none => none
  | some (s,off,len) =>
    if ci.kind == 5 then makeInduct r m s ci id off len else
    match exprId r m s (field r m ci.cv 2) with
    | none => none
    | some (s,ty) =>
      if ci.kind == 0 || ci.kind == 4 then some (s,⟨ci.kind,id,off,len,ty,0,ci.flag,0⟩) else
      match exprId r m s (field r m ci.val 1) with
      | none => none
      | some (s,v) =>
        if ci.kind != 1 then some (s,⟨ci.kind,id,off,len,ty,v,ci.flag,0⟩) else
        let h := r.readU64LE (ci.val+24)
        let q := relocate m h
        let safety := ci.flag <<< 8
        if h == 1 || h == 3 then some (s,⟨1,id,off,len,ty,v,safety+(h >>> 1).toUInt32,0⟩)
        else if shape r m q 2 0 16 then some (s,⟨1,id,off,len,ty,v,safety+2,r.readU32LE (q+8)⟩)
        else s.freeThen none

def declWords (k : LinU32Vec) (d : DeclRec) : LinU32Vec :=
  let k := four k d.kind d.nameId d.lparamsOff d.lparamsLen
  four k d.typeExprId d.valExprId d.metaA d.metaB

def ctorTasks (k a : LinU32Vec) (pos n : UInt64) : LinU32Vec × LinU32Vec :=
  if n = 0 then (k,a) else
  ctorTasks (k.push (exprSort+a.get (pos+1))) a (pos+2) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def typeTasks (k a : LinU32Vec) (pos n : UInt64) : Option (LinU32Vec × LinU32Vec) :=
  if n = 0 then some (k,a) else
  let count := (a.get (pos+3)).toUInt64
  match k.reserve (1+count) with
  | none => a.freeThen none
  | some k =>
    let k := k.push (exprSort+a.get (pos+1))
    let (k,a) := ctorTasks k a (a.get (pos+2)).toUInt64 count
    typeTasks k a (pos+5) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def suspendDecl (s : Dag) (d : DeclRec) : Option Dag :=
  let ⟨idx,k,l,e,a,b⟩ := s
  match k.reserve 11 with
  | none => idx.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen none))))
  | some k =>
    let k := (declWords k d).push NONE_ID
    if d.kind == 5 then
      match typeTasks k a d.valExprId.toUInt64 d.metaB.toUInt64 with
      | none => idx.freeThen (l.freeThen (e.freeThen (b.freeThen none)))
      | some (k,a) => some (joinDag idx k l e a b)
    else
      let k := k.push (exprSort+d.typeExprId)
      let k := if d.kind == 0 then k else if d.kind == 4 then k.push idx.wk.eqId
               else k.push (exprSort+d.valExprId)
      some (joinDag idx k l e a b)

-- Remember the owner of constructors, mutual members and quotient
-- operations for the final declaration DFS after all files have closed.
def saveOwner (s : Dag) (id owner : UInt32) : Dag :=
  let ⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩ := s
  let ns := ns.set (8*id.toUInt64+7) ((owner <<< 2) ||| 1)
  joinDag (joinIndex rows memo slots ns w c) k l e a b

def redirect (s : Dag) (id : UInt32) : Option Dag :=
  let ⟨idx,k,l,e,a,b⟩ := s
  match k.reserve 1 with
  | none => idx.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen none))))
  | some k => some (joinDag idx (k.push id) l e a b)

def visit (r : Input) (s : Dag) (id : UInt32) : Option Dag :=
  match lookup r s id true with
  | none => none
  | some (s,m,ci) =>
    if ci.kind == 4 && ci.flag != 0 then
      let ⟨idx,k,l,e,a,b⟩ := s
      let target := idx.wk.quotId
      redirect (saveOwner (joinDag idx k l e a b) id target) target
    else
    let owner := if ci.kind == 5 || ci.kind == 7 then
        let all := field r m ci.val (if ci.kind == 5 then 3 else 1)
        if cons r m all then field r m all 0 else 0
      else if ci.kind == 6 then field r m ci.val 1 else 1
    let res := if ci.kind >= 5 then getName r m s owner else some (s,id)
    match res with
    | none => none
    | some (s,target) =>
      if target != id then redirect (saveOwner s id target) target else
      if ci.kind >= 6 then s.freeThen none else
      match makeDecl r m s ci id with
      | none => none
      | some (s,d) => suspendDecl s d

-- An expression is scheduled exactly once, even across declarations.
-- A pending reference to a mutual type is internal to the current block.
-- Other cycles cannot pass checkKexp's strict visibility bound.
-- Drain consecutive expression tasks with only the stack and expression
-- table live in the loop. Stop at a declaration or its continuation.
def dependencies (wk : Special) (k e : LinU32Vec) (fuel : UInt64) :
    Option (LinU32Vec × LinU32Vec × UInt64) :=
  if fuel = 0 then k.freeThen (e.freeThen none) else
  if k.len == 0 then some (k,e,fuel) else
  let i := k.len-1
  let v := k.get i
  if v < exprSort || v == NONE_ID then some (k,e,fuel) else
  let k := k.truncate i
  let id := v-exprSort
  let p := 6*id.toUInt64
  let t := e.get p
  if t < LOCAL_BIT then dependencies wk k e (fuel-1) else
  let t := t-LOCAL_BIT
  let e := e.set p t
  match k.reserve 3 with
  | none => e.freeThen none
  | some k =>
    let x := e.get (p+1)
    let y := e.get (p+2)
    let z := e.get (p+3)
    let w := e.get (p+4)
    let k := if t == 2 then k.push x
      else if t == 3 then (k.push (exprSort+x)).push (exprSort+y)
      else if t == 4 || t == 5 then (k.push (exprSort+z)).push (exprSort+w)
      else if t == 6 then ((k.push (exprSort+y)).push (exprSort+z)).push (exprSort+w)
      else if t == 7 then k.push wk.natId
      else if t == 8 then k.push wk.stringId
      else if t == 9 then k.push wk.byteArrayId
      else if t == 10 then k.push (exprSort+x)
      else if t == 11 then (k.push x).push (exprSort+z)
      else k
    dependencies wk k e (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def dfs (r : Input) (s : Dag) (ds : LinU32Vec) (fuel : UInt64) : Option (Dag × LinU32Vec) :=
  if fuel = 0 then s.freeThen (ds.freeThen none) else
  let ⟨idx,k,l,e,a,b⟩ := s
  if k.len == 0 then some (joinDag idx k l e a b,ds) else
  let i := k.len-1
  let v := k.get i
  if v == NONE_ID then
    let d : DeclRec := ⟨k.get (i-8),k.get (i-7),k.get (i-6),k.get (i-5),
                        k.get (i-4),k.get (i-3),k.get (i-2),k.get (i-1)⟩
    let s := joinDag idx (k.truncate (i-8)) l e a b
    match ds.reserve 8 with
    | none => s.freeThen none
    | some ds => dfs r s (declWords ds d) (fuel-1)
  else if v >= exprSort then
    match dependencies idx.wk k e fuel with
    | none => idx.freeThen (l.freeThen (a.freeThen (b.freeThen (ds.freeThen none))))
    | some (k,e,left) =>
      let s := joinDag idx k l e a b
      if _h : left < fuel then dfs r s ds left else s.freeThen (ds.freeThen none)
  else
    let ⟨rows,memo,slots,ns,w,c⟩ := idx
    -- For mapped input, defer imported names to their own module.
    let p := 8*v.toUInt64
    let flags := ns.get (p+7)
    let later := r.frame != NONE_ID && ns.get (p+5) > r.frame && ns.get (p+6) != 0
    let ns := if later then ns.set (p+7) (flags ||| 2) else ns
    let seen := flags &&& 1 != 0 || later
    let s := joinDag (joinIndex rows memo slots ns w c) (k.truncate i) l e a b
    let res := if seen then some s else visit r s v
    match res with
    | none => ds.freeThen none
    | some s => dfs r s ds (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals first | exact _h | exact pred64_lt (by assumption)

-- Relocate component slices into the final byte pool while copying.
def componentBytes (r : RoBytes) (ns : LinU32Vec) (out : LinBuf) (i n : UInt64) :
    LinU32Vec × LinBuf :=
  if n = 0 then (ns,out) else
  if ns.get i == NameTag.num then componentBytes r ns out (i+8) (n-1) else
  let src := (ns.get (i+2)).toUInt64
  let len := (ns.get (i+3)).toUInt64
  let ns := ns.set (i+2) (out.len-64).toUInt32
  componentBytes r ns (out.copyFromRo r src len) (i+8) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def writeNames (out : LinBuf) (ns : LinU32Vec) (i n : UInt64) : LinBuf :=
  if n = 0 then ns.freeThen out else
  let out := (out.writeU32LE (ns.get i)).writeU32LE (ns.get (i+1))
  let out := (out.writeU32LE (ns.get (i+2))).writeU32LE (ns.get (i+3))
  writeNames out ns (i+8) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def appendWords (out : LinBuf) (v : LinU32Vec) : LinBuf :=
  let (out,v) := Phase1Env.writeWords out v 0 v.len
  v.freeThen out

def encode (s : Dag) (ds : LinU32Vec) (policy : UInt32) : Option LinBuf :=
  let ⟨⟨⟨rows,bytes⟩,memo,slots,ns,_,c⟩,k,l,e,a,b⟩ := s
  let r := bytes.toRoBytes
  let ns := rows.freeThen (memo.freeThen (slots.freeThen (k.freeThen ns)))
  let nn := ns.len/8
  let nb := c+b.len
  let na := a.len
  let payload := alignEnv nb + alignEnv (4*na) + 16*nn + 4*(l.len+e.len+ds.len)
  let buf := if nb > 0xffffffff || na > 0xffffffff then none else LinBuf.alloc (64+payload)
  match buf with
  | none => ns.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen (ds.freeThen none)))))
  | some out =>
    let out := (out.writeU32LE magic).writeU32LE version
    let out := (out.writeU32LE policy).writeU32LE 0
    let out := (out.writeU32LE nn.toUInt32).writeU32LE (l.len/4).toUInt32
    let out := (out.writeU32LE (e.len/6).toUInt32).writeU32LE (ds.len/8).toUInt32
    let out := (out.writeU32LE nb.toUInt32).writeU32LE na.toUInt32
    let out := ((out.writeU64LE 0).writeU64LE 0).writeU64LE payload
    let out := out.copyFromRo b.toRoBytes 0 (nb-c)
    let (ns,out) := componentBytes r ns out 8 (nn-1)
    let out := appendWords (Phase1Env.pad out (alignEnv nb-nb)) a
    let out := writeNames (Phase1Env.pad out (alignEnv (4*na)-4*na)) ns 0 nn
    let out := appendWords (appendWords (appendWords out l) e) ds
    if out.len != 64+payload then out.freeThen none else some out

def startDag (idx : Index) (k : LinU32Vec) : Option (Dag × LinU32Vec) :=
  match LinU32Vec.allocTag 703 1024 with
  | none => idx.freeThen (k.freeThen none)
  | some l =>
    match LinU32Vec.allocTag 704 65536 with
    | none => idx.freeThen (k.freeThen (l.freeThen none))
    | some e =>
      match LinU32Vec.allocTag 705 4096 with
      | none => idx.freeThen (k.freeThen (l.freeThen (e.freeThen none)))
      | some a =>
        match LinBuf.allocTag 706 4096 with
        | none => idx.freeThen (k.freeThen (l.freeThen (e.freeThen (a.freeThen none))))
        | some b =>
          let s := joinDag idx k (four l 0 0 0 0) e a b
          match LinU32Vec.allocTag 707 4096 with
          | none => s.freeThen none
          | some ds => some (s,ds)

def startIndex (count directory buckets : UInt64) : Option (Index × LinU32Vec) :=
  match LinU64Buf.allocTag 709 (9*count) with
  | none => none
  | some rows =>
    match LinU32Vec.allocTag 700 directory with
    | none => rows.freeThen none
    | some memo =>
      match LinU32Buf.allocTag 701 buckets with
      | none => rows.freeThen (memo.freeThen none)
      | some slots =>
        match LinU32Vec.allocTag 702 4096 with
        | none => rows.freeThen (memo.freeThen (slots.freeThen none))
        | some ns =>
          match LinBuf.allocTag 710 4096 with
          | none => rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen none)))
          | some bytes =>
            let rows : Directory := ⟨rows,bytes⟩
            let ns := four (four ns 0 0 0 0) 0 0 0 0
            let idx := joinIndex rows (zeroWords memo directory) (slots.fill 0) ns ⟨0,0,0,0,0,0⟩ 0
            match LinU32Vec.allocTag 708 1024 with
            | none => idx.freeThen none
            | some k => some (idx,k)

/- Streaming translation. No field of Stream contains a borrowed view.
The forward scan records the last defining module of every name. A reverse
scan decodes requested declarations and duplicate equational theorems
whose last proof can postdate their callers. A final compact DFS from
the original roots selects exactly the reachable declarations. -/
structure Stream where
  dag : Dag
  decls : LinU32Vec
  requests : LinU32Vec

def Stream.freeThen {α : Type} (s : Stream) (x : α) : α :=
  s.dag.freeThen (s.decls.freeThen (s.requests.freeThen x))

def beginStream (count : UInt64) : Option Stream :=
  match startIndex count 1 (1024+256*count) with
  | none => none
  | some (idx,k) =>
    match startDag idx k with
    | none => none
    | some (s,ds) =>
      match LinU32Vec.allocTag 711 count with
      | none => s.freeThen (ds.freeThen none)
      | some ends => some ⟨s,ds,ends⟩

def mappedModule (r : Input) : Option Module := do
  if r.len > 0xffffffff || r.pub.len == 0 then return ← none
  let a ← region r 0 r.pub.len
  let b ← region r r.serverStart r.srv.len
  let c ← region r r.privateStart r.prv.len
  if overlaps a b || overlaps a c || overlaps b c then return ← none
  return ⟨a,b,c⟩

-- A duplicate equational theorem must have the same ConstantVal and
-- mutual list modulo relocation and DAG sharing. Compute a memoized
-- bottom-up Merkle SHA-256 over the DAG in O(|V|+|E|) time so shared
-- subterms never blow up exponentially and each stored signature is 32 B.
structure SigTab where
  slots : LinU32Buf
  cap : UInt64
  count : UInt64
  digests : LinU32Vec

def SigTab.freeThen {α : Type} (t : SigTab) (x : α) : α :=
  t.slots.freeThen (t.digests.freeThen x)

@[noinline] def joinSigTab (slots : LinU32Buf) (cap count : UInt64) (digests : LinU32Vec) : SigTab :=
  ⟨slots, cap, count, digests⟩

def sigHash (p : UInt32) (cap : UInt64) : UInt64 :=
  ((p >>> 3).toUInt64 * 0x9e3779b97f4a7c15) &&& (cap - 1)

def sigProbe (slots : LinU32Buf) (cap idx : UInt64) (p : UInt32) (fuel : UInt64) :
    LinU32Buf × UInt64 × Bool :=
  if fuel = 0 then (slots, 0, false) else
  let s := 2 * (idx &&& (cap - 1))
  let k := slots.get s
  if k == 0 then (slots, s, false)
  else if k == p then (slots, s, true)
  else sigProbe slots cap (idx + 1) p (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def sigRehash (src dst : LinU32Buf) (newCap i n : UInt64) : LinU32Buf × LinU32Buf :=
  if n = 0 then (src, dst) else
  let k := src.get i
  let dst := if k == 0 then dst else
    let v := src.get (i + 1)
    let (dst, s, _) := sigProbe dst newCap (sigHash k newCap) k newCap
    (dst.set s k).set (s + 1) v
  sigRehash src dst newCap (i + 2) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def sigGrow (t : SigTab) : Option SigTab :=
  let ⟨slots, cap, count, digests⟩ := t
  let newCap := cap * 2
  if newCap == 0 || newCap > 0x20000000 then slots.freeThen (digests.freeThen none) else
  match LinU32Buf.allocTag 715 (2 * newCap) with
  | none => slots.freeThen (digests.freeThen none)
  | some dst =>
    let (slots, dst) := sigRehash slots (dst.fill 0) newCap 0 cap
    slots.freeThen (some (joinSigTab dst newCap count digests))

def sigPut (t : SigTab) (p v : UInt32) : Option SigTab :=
  let needGrow := t.count * 2 + 2 >= t.cap
  let res := if needGrow then sigGrow t else some t
  match res with
  | none => none
  | some ⟨slots, cap, count, digests⟩ =>
    let (slots, s, found) := sigProbe slots cap (sigHash p cap) p cap
    let slots := (slots.set s p).set (s + 1) v
    let count := if found then count else count + 1
    some (joinSigTab slots cap count digests)

def sigPushDigest (t : SigTab) (p : UInt32) (d : Sha256.Digest) : Option SigTab :=
  let ⟨slots, cap, count, digests⟩ := t
  let idx := (digests.len / 8).toUInt32
  match digests.reserve 8 with
  | none => slots.freeThen none
  | some digests =>
    let digests := four (four digests d.h0 d.h1 d.h2 d.h3) d.h4 d.h5 d.h6 d.h7
    sigPut (joinSigTab slots cap count digests) p idx

def sigCopyDigest (digests : LinU32Vec) (b : LinBuf) (idx : UInt32) : LinU32Vec × LinBuf :=
  let off := 8 * idx.toUInt64
  let b := (((b.writeU32LE (digests.get off)).writeU32LE (digests.get (off + 1))).writeU32LE
    (digests.get (off + 2))).writeU32LE (digests.get (off + 3))
  let b := (((b.writeU32LE (digests.get (off + 4))).writeU32LE (digests.get (off + 5))).writeU32LE
    (digests.get (off + 6))).writeU32LE (digests.get (off + 7))
  (digests, b)

def sigPushChildren (r : Input) (m : Module) (k : LinU32Vec) (p i n : UInt64) : Option LinU32Vec :=
  if n = 0 then some k else
  let v := r.readU64LE (p + 8 + 8 * i)
  if v % 2 == 1 then sigPushChildren r m k p (i + 1) (n - 1) else
  let q := relocate m v
  if q < 104 then k.freeThen none else
  sigPushChildren r m (k.push q.toUInt32) p (i + 1) (n - 1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def sigEncodeChildren (r : Input) (m : Module) (slots : LinU32Buf) (cap : UInt64)
    (digests : LinU32Vec) (b : LinBuf) (p i n : UInt64) :
    Option (LinU32Buf × LinU32Vec × LinBuf) :=
  if n = 0 then some (slots, digests, b) else
  let v := r.readU64LE (p + 8 + 8 * i)
  if v % 2 == 1 then
    sigEncodeChildren r m slots cap digests ((b.push 1).writeU64LE v) p (i + 1) (n - 1)
  else
    let q := relocate m v
    let (slots, s, found) := sigProbe slots cap (sigHash q.toUInt32 cap) q.toUInt32 cap
    let idx := slots.get (s + 1)
    if !found || idx == NONE_ID then slots.freeThen (digests.freeThen (b.freeThen none)) else
    let (digests, b) := sigCopyDigest digests (b.push 0) idx
    sigEncodeChildren r m slots cap digests b p (i + 1) (n - 1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def sigDfs (r : Input) (m : Module) (t : SigTab) (k : LinU32Vec) (b : LinBuf) (fuel : UInt64) :
    Option (SigTab × LinBuf) :=
  if k.len == 0 then k.freeThen (some (t, b)) else
  if fuel = 0 then k.freeThen (t.freeThen (b.freeThen none)) else
  let top := k.len - 1
  let task := k.get top
  let k := k.truncate top
  let leave := task &&& 1 != 0
  let p := (task &&& 0xfffffffe).toUInt64
  if leave then
    let n := (r.getByte (p + 6)).toUInt64
    let size := (r.readU16LE (p + 4)).toUInt64
    let start := 8 + 8 * n
    let need := 8 + (size - start) + 33 * n
    match b.clear.reserve need with
    | none => k.freeThen (t.freeThen none)
    | some b =>
      let b := r.copy (b.writeU64LE (r.readU64LE p)) (p + start) (size - start)
      let ⟨slots, cap, count, digests⟩ := t
      match sigEncodeChildren r m slots cap digests b p 0 n with
      | none => k.freeThen none
      | some (slots, digests, b) =>
        let (b, d) := Sha256.hashLinBuf b
        match sigPushDigest (joinSigTab slots cap count digests) p.toUInt32 d with
        | none => k.freeThen (b.freeThen none)
        | some t => sigDfs r m t k b (fuel - 1)
  else
    let ⟨slots, cap, count, digests⟩ := t
    let (slots, s, found) := sigProbe slots cap (sigHash p.toUInt32 cap) p.toUInt32 cap
    let old := slots.get (s + 1)
    let t := joinSigTab slots cap count digests
    if found then
      if old == NONE_ID then k.freeThen (t.freeThen (b.freeThen none))
      else sigDfs r m t k b (fuel - 1)
    else
      let hdr := r.readU64LE p
      let tg := tag r p
      if tg == 248 then
        match byteArraySize r m p with
        | none => k.freeThen (t.freeThen (b.freeThen none))
        | some n =>
          match b.clear.reserve (16 + n) with
          | none => k.freeThen (t.freeThen none)
          | some b =>
            let b := r.copy ((b.writeU64LE hdr).writeU64LE n) (p + 24) n
            let (b, d) := Sha256.hashLinBuf b
            match sigPushDigest t p.toUInt32 d with
            | none => k.freeThen (b.freeThen none)
            | some t => sigDfs r m t k b (fuel - 1)
      else if tg == 249 then
        let str := stringSize r m p
        if str == 0 then k.freeThen (t.freeThen (b.freeThen none)) else
        match b.clear.reserve (16 + str) with
        | none => k.freeThen (t.freeThen none)
        | some b =>
          let b := r.copy ((b.writeU64LE hdr).writeU64LE str) (p + 32) str
          let (b, d) := Sha256.hashLinBuf b
          match sigPushDigest t p.toUInt32 d with
          | none => k.freeThen (b.freeThen none)
          | some t => sigDfs r m t k b (fuel - 1)
      else
        let n := (r.getByte (p + 6)).toUInt64
        let size := (r.readU16LE (p + 4)).toUInt64
        let start := 8 + 8 * n
        if tg >= 246 || size < start || size > remaining m p then
          k.freeThen (t.freeThen (b.freeThen none))
        else
          match sigPut t p.toUInt32 NONE_ID with
          | none => k.freeThen (b.freeThen none)
          | some t =>
            match k.reserve (n + 1) with
            | none => t.freeThen (b.freeThen none)
            | some k =>
              match sigPushChildren r m (k.push (p.toUInt32 ||| 1)) p 0 n with
              | none => t.freeThen (b.freeThen none)
              | some k => sigDfs r m t k b (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[noinline] def signatureDigest (r : Input) (m : Module) (ci : Info) : Option Sha256.Digest :=
  let names := field r m ci.val 2
  if ci.kind != 2 || names == 0 then none else
  match LinU32Buf.allocTag 712 1024 with
  | none => none
  | some slots =>
    match LinU32Vec.allocTag 713 2048 with
    | none => slots.freeThen none
    | some digests =>
      let t := joinSigTab (slots.fill 0) 512 0 digests
      match LinU32Vec.allocTag 716 128 with
      | none => t.freeThen none
      | some k =>
        match LinBuf.allocTag 717 512 with
        | none => t.freeThen (k.freeThen none)
        | some b =>
          let k := if names == 1 then k else k.push names.toUInt32
          let k := k.push ci.cv.toUInt32
          match sigDfs r m t k b r.len with
          | none => none
          | some (⟨slots, cap, _, digests⟩, b) =>
            let (slots, s1, f1) := sigProbe slots cap (sigHash ci.cv.toUInt32 cap) ci.cv.toUInt32 cap
            let idx1 := slots.get (s1 + 1)
            if !f1 || idx1 == NONE_ID then slots.freeThen (digests.freeThen (b.freeThen none)) else
            match b.clear.reserve 65 with
            | none => slots.freeThen (digests.freeThen none)
            | some b =>
              let (digests, b) := sigCopyDigest digests b idx1
              if names == 1 then
                let (b, d) := Sha256.hashLinBuf (b.push 1)
                slots.freeThen (digests.freeThen (b.freeThen (some d)))
              else
                let (slots, s2, f2) := sigProbe slots cap (sigHash names.toUInt32 cap) names.toUInt32 cap
                let idx2 := slots.get (s2 + 1)
                if !f2 || idx2 == NONE_ID then slots.freeThen (digests.freeThen (b.freeThen none)) else
                let (digests, b) := sigCopyDigest digests (b.push 0) idx2
                let (b, d) := Sha256.hashLinBuf b
                slots.freeThen (digests.freeThen (b.freeThen (some d)))

def writeDigest (b : LinBuf) (d : Sha256.Digest) : LinBuf :=
  (((((((b.writeU32LE d.h0).writeU32LE d.h1).writeU32LE d.h2).writeU32LE d.h3).writeU32LE d.h4).writeU32LE d.h5).writeU32LE d.h6).writeU32LE d.h7

def readDigest (b : LinBuf) (off : UInt64) : LinBuf × Sha256.Digest :=
  let d : Sha256.Digest :=
    ⟨b.readU32LE off, b.readU32LE (off + 4), b.readU32LE (off + 8), b.readU32LE (off + 12),
     b.readU32LE (off + 16), b.readU32LE (off + 20), b.readU32LE (off + 24), b.readU32LE (off + 28)⟩
  (b, d)

-- The low bits are visited, requested, theorem, duplicate. Only duplicate
-- theorems use the remaining bits, as a one-based signature offset.
def checkDuplicate (r : Input) (m : Module) (ci : Info) (d : Directory) (flags : UInt32) :
    Option (Directory × UInt32) :=
  if flags &&& 8 == 0 then some (d,flags) else
  match signatureDigest r m ci with
  | none => d.freeThen none
  | some digest =>
    let key := (flags >>> 4).toUInt64
    let ⟨rows,b⟩ := d
    if key == 0 then
      let off := b.len+1
      if off >= 0x10000000 then rows.freeThen (b.freeThen none) else
      match b.reserve 32 with
      | none => rows.freeThen none
      | some b =>
        some (⟨rows, writeDigest b digest⟩, flags ||| (off.toUInt32 <<< 4))
    else
      let (b, stored) := readDigest b (key - 1)
      if stored.beq digest then some (⟨rows, b⟩, flags) else rows.freeThen (b.freeThen none)

def streamConstants (r : Input) (m : Module) (idx : Index) (k : LinU32Vec)
    (decode root : Bool) (pos n : UInt64) : Option (Index × LinU32Vec) :=
  if n = 0 then some (idx,k) else
  let p := relocate m (r.readU64LE pos)
  match info r m p with
  | none => idx.freeThen (k.freeThen none)
  | some ci =>
    match nameId r m idx k (field r m ci.cv 0) with
    | none => none
    | some (idx,k,id) =>
      if id == 0 || id == NONE_ID then idx.freeThen (k.freeThen none) else
      let ⟨rows,memo,slots,ns,w,c⟩ := idx
      let i := 8*id.toUInt64
      let prior := ns.get (i+5)
      let old := ns.get (i+6)
      let flags := ns.get (i+7)
      let safe := if ci.kind == 1 then ci.flag == 1 else ci.flag == 0
      let wanted := root && safe && ci.kind < 6 && id != w.sorryId
      let dup := ci.kind == 2 && flags &&& 4 != 0 && prior != r.frame
      let invalid := if decode then old == 0 || (if prior == r.frame then old.toUInt64 != p
        else !dup || flags &&& 8 == 0) else old != 0 && !dup
      if invalid then rows.freeThen (memo.freeThen (slots.freeThen (ns.freeThen (k.freeThen none))))
      else if !decode then
        let bits := flags ||| (if wanted then 2 else 0) ||| (if ci.kind == 2 then 4 else 0) |||
          (if dup then 8 else 0)
        let ns := ((ns.set (i+5) r.frame).set (i+6) p.toUInt32).set (i+7) bits
        let idx := joinIndex rows memo slots ns w c
        if !wanted then streamConstants r m idx k decode root (pos+8) (n-1) else
        match k.reserve 1 with
        | none => idx.freeThen none
        | some k => streamConstants r m idx (k.push id) decode root (pos+8) (n-1)
      else
        match checkDuplicate r m ci rows flags with
        | none => memo.freeThen (slots.freeThen (ns.freeThen (k.freeThen none)))
        | some (rows,flags) =>
          let idx := joinIndex rows memo slots (ns.set (i+7) flags) w c
          if prior != r.frame || flags &&& 10 == 0 then
            streamConstants r m idx k decode root (pos+8) (n-1)
          else
            match k.reserve 1 with
            | none => idx.freeThen none
            | some k => streamConstants r m idx (k.push id) decode root (pos+8) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def streamModule (r : Input) (st : Stream) (decode root : Bool) : Option Stream :=
  match mappedModule r with
  | none => st.freeThen none
  | some m =>
    let cs := constants r m (if m.prv.size == 0 then 0 else m.prv.start)
    if cs == 0 || (m.prv.size != 0 && constants r m 0 == 0) ||
        (m.srv.size != 0 && constants r m m.srv.start == 0) then st.freeThen none else
    let ⟨⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩,ds,roots⟩ := st
    let count := (r.len+255)/256+1
    match memo.clear.reserve count with
    | none => rows.freeThen (slots.freeThen (ns.freeThen (k.freeThen (l.freeThen
        (e.freeThen (a.freeThen (b.freeThen (ds.freeThen (roots.freeThen none)))))))))
    | some memo =>
      let rows := storeModule rows r.frame.toUInt64 m
      let idx := joinIndex rows (zeroWords memo count) slots ns w c
      let (work,saved) := if decode then (k,roots) else (roots,k)
      match streamConstants r m idx work decode root (cs+24) (r.readU64LE (cs+8)) with
      | none => l.freeThen (e.freeThen (a.freeThen (b.freeThen (ds.freeThen (saved.freeThen none)))))
      | some (idx,work) =>
        if !decode then some ⟨joinDag idx saved l e a b,ds,work⟩ else
        match dfs r (joinDag idx work l e a b) ds r.len with
        | none => saved.freeThen none
        | some (s,ds) => some ⟨s,ds,saved⟩

-- The second DFS has no file access. Replace module-local offsets by
-- one-based indices into the compact declaration records. Owner redirects
-- are needed even for references to a single constructor of a mutual block.
def compactNames (ns : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if n = 0 then ns else
  let i := 8*(n-1)
  let bits := ns.get (i+7)
  let owner := if bits &&& 1 != 0 then bits >>> 2 else 0
  compactNames ((ns.set (i+6) 0).set (i+7) owner) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def compactOffsets (ns ds : LinU32Vec) (n : UInt64) : LinU32Vec × LinU32Vec :=
  if n = 0 then (ns,ds) else
  let p := 8*(n-1)
  let i := 8*(ds.get (p+1)).toUInt64
  compactOffsets ((ns.set (i+6) n.toUInt32).set (i+7) 0) ds (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def reopenExprs (e : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if n = 0 then e else
  let p := 6*(n-1)
  reopenExprs (e.set p (e.get p ||| LOCAL_BIT)) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def sortedDecls (s : Dag) (ds out : LinU32Vec) (fuel : UInt64) : Option (Dag × LinU32Vec) :=
  if fuel = 0 then s.freeThen (ds.freeThen (out.freeThen none)) else
  let ⟨idx,k,l,e,a,b⟩ := s
  if k.len == 0 then ds.freeThen (some (joinDag idx k l e a b,out)) else
  let i := k.len-1
  let v := k.get i
  if v == NONE_ID then
    let d : DeclRec := ⟨k.get (i-8),k.get (i-7),k.get (i-6),k.get (i-5),
                        k.get (i-4),k.get (i-3),k.get (i-2),k.get (i-1)⟩
    sortedDecls (joinDag idx (k.truncate (i-8)) l e a b) ds (declWords out d) (fuel-1)
  else if v >= exprSort then
    match dependencies idx.wk k e fuel with
    | none => idx.freeThen (l.freeThen (a.freeThen (b.freeThen (ds.freeThen (out.freeThen none)))))
    | some (k,e,left) =>
      let s := joinDag idx k l e a b
      if _h : left < fuel then sortedDecls s ds out left else s.freeThen (ds.freeThen (out.freeThen none))
  else
    let ⟨rows,memo,slots,ns,w,c⟩ := idx
    let j := 8*v.toUInt64
    let owner := ns.get (j+7)
    let off := ns.get (j+6)
    let ns := ns.set (j+6) NONE_ID
    let s := joinDag (joinIndex rows memo slots ns w c) (k.truncate i) l e a b
    let res := if off == NONE_ID then some s else if owner != 0 then redirect s owner else
      if off == 0 then s.freeThen none else
      let p := 8*(off.toUInt64-1)
      suspendDecl s ⟨ds.get p,v,ds.get (p+2),ds.get (p+3),ds.get (p+4),ds.get (p+5),
                     ds.get (p+6),ds.get (p+7)⟩
    match res with
    | none => ds.freeThen (out.freeThen none)
    | some s => sortedDecls s ds out (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals first | exact _h | exact pred64_lt (by assumption)

def clearMarks (e : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if n = 0 then e else
  let p := 6*(n-1)
  clearMarks (e.set p (e.get p &&& 0x7fffffff)) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def finishStream (st : Stream) (policy : UInt32) : Option LinBuf :=
  let ⟨⟨⟨rows,memo,slots,ns,w,c⟩,k,l,e,a,b⟩,ds,roots⟩ := st
  let (ns,ds) := compactOffsets (compactNames ns (ns.len/8)) ds (ds.len/8)
  let idx := joinIndex rows memo slots ns w c
  let s := joinDag idx (k.freeThen roots) l (reopenExprs e (e.len/6)) a b
  match LinU32Vec.allocTag 714 (ds.len+1) with
  | none => s.freeThen (ds.freeThen none)
  | some out =>
    match sortedDecls s ds out 0xffffffff with
    | none => none
    | some (s,out) =>
      let ⟨idx,k,l,e,a,b⟩ := s
      encode (joinDag idx k l (clearMarks e (e.len/6)) a b) out policy

end LambekKernel.OleanParse
