import LambekStd.LinVec
import LambekStd.BitOps

/-! First-order runtime for the 32-bit word arena (`--word-width w32`).
Mirrors `ArenaRuntime.lean` with 32-bit `LinU32Vec` words, 31-bit odd tagged
immediates, 32-bit `BigNat` limbs, 4-byte string/bytearray packing, and
exact 64-bit `UInt64` helpers for `w32` targets where `UInt64` is lowered as
an unboxed `(lo, hi : u32)` register pair and tagged-boxed in arena slots. -/
namespace LambekExtract.ArenaRuntime32
open LambekStd
abbrev V := LinU32Vec
abbrev W := UInt32
abbrev R := V × W

structure U64Val where
  lo : W
  hi : W
deriving Inhabited

structure U64Out where
  v : V
  lo : W
  hi : W

private instance : Inhabited V := ⟨⟨#[],0,0⟩⟩
private instance : Inhabited U64Out := ⟨⟨default,0,0⟩⟩

@[always_inline] private def vlen (v : V) : W := v.len.toUInt32
@[always_inline] private def vspare (v : V) : W := v.spare.toUInt32
@[always_inline] private def vget (v : V) (i : W) : W := v.get i.toUInt64
@[always_inline] private def vset (v : V) (i x : W) : V := v.set i.toUInt64 x
@[always_inline] private def vtrunc (v : V) (n : W) : V := v.truncate n.toUInt64
@[always_inline] private def vres (v : V) (n : W) : Option V := v.reserve n.toUInt64

-- Pure functions have no trap port. As for an unreachable LCNF branch,
-- exhausting the address space has no normal continuation.
partial def exhausted (n : W) : V := exhausted (n + 1)

-- Quadruple below 4 MiB (1M 32-bit words). Beyond that, linbuf_grow
-- doubles up to 16 MiB and adds a quarter thereafter.
def room (v : V) (n : W) : V :=
  let sp := vspare v
  if n <= sp then v else
  let len := vlen v
  let cap := len + sp
  let extra := if cap < 1048576 then cap * 4 - len else 0
  match vres v (if n < extra then extra else n) with
  | none => exhausted n
  | some w => w

partial def zeros (v : V) (n : W) : V :=
  if n == 0 then v else zeros (v.push 0) (n-1)

def blank (v : V) (n : W) : V := zeros (room v n) n

-- Two disjoint linear vectors. Reading threads the source unchanged.
private partial def copyRawLoop (src dst : V) (i n : W) : V × V :=
  if n == 0 then (src,dst) else
    let x := vget src i
    copyRawLoop src (dst.push x) (i+1) (n-1)

def copyRawWords (src dst : V) (i n : W) : V × V :=
  copyRawLoop src (room dst n) i n

-- Repeated edges in the result can make the copy larger than the suffix.
def appendVec (arena tmp : V) : V :=
  let n := vlen tmp
  let (tmp,arena) := copyRawWords tmp arena 0 n
  tmp.freeThen arena

-- A list tail slot is always at least two words into the temporary vector.
def linkTail (dst : V) (slot val : W) : V :=
  if slot == 0 then dst else vset dst slot val

def small (x : W) : Bool := x &&& 1 == 1
def tag (x : W) : W := x+x+1
def flag (b : Bool) : W := if b then 1 else 0
def lo (a b : W) := if a < b then a else b
def hi (a b : W) := if a < b then b else a

@[always_inline] def headWord (v : V) (x : W) := vget v (x >>> 1)
@[always_inline] def field (v : V) (x i : W) := vget v ((x >>> 1)+1+i)
@[always_inline] def count (v : V) (x : W) :=
  if small x then flag (x != 1) else headWord v x
@[always_inline] def limb (v : V) (x i : W) :=
  if small x then (if i == 0 then x >>> 1 else 0)
  else if i < headWord v x then field v x i else 0

def fromWord (v : V) (x : W) : R :=
  if x < 0x80000000 then (v,tag x)
  else
    let p := vlen v
    (((room v 2).push 1).push x,p+p)

def low (v : V) (x : W) : R :=
  let a := limb v x 0
  (v,a)

partial def finishNat (v : V) (p n : W) : R :=
  if n == 0 then (vtrunc v p,1)
  else
    let top := vget v (p+n)
    if top == 0 then finishNat v p (n-1)
    else if n == 1 && top < 0x80000000 then (vtrunc v p,tag top)
    else (vtrunc (vset v p n) (p+n+1),p+p)

partial def cmpLoop (v : V) (x y n : W) : R :=
  if n == 0 then (v,1)
  else
    let a := limb v x (n-1)
    let b := limb v y (n-1)
    if a == b then cmpLoop v x y (n-1) else (v,if a < b then 0 else 2)

def cmp (v : V) (x y : W) : R :=
  if x == y then (v,1)
  else if small x && small y then (v,if x < y then 0 else 2)
  else
    let n := count v x
    let m := count v y
    if n == m then cmpLoop v x y n else (v,if n < m then 0 else 2)

-- Operation codes 0..4 denote +, truncated subtraction, and, or, xor.
partial def zipLoop (v : V) (op x y i n c : W) : V :=
  if i == n then v.push c
  else
    let a := limb v x i
    let b := limb v y i
    let s := a+b
    let d := a-b
    let z := if op == 0 then s+c else if op == 1 then d-c else
      if op == 2 then a &&& b else if op == 3 then a ||| b else a ^^^ b
    let k := if op == 0 then flag (s < a || s+c < s)
             else if op == 1 then flag (a < b || d < c) else 0
    zipLoop (v.push z) op x y (i+1) n k

def combine (v : V) (op x y : W) : R :=
  let p := vlen v
  let n := hi (count v x) (count v y)
  finishNat (zipLoop ((room v (n+2)).push 0) op x y 0 n 0) p (n+1)

def add (v : V) (x y : W) : R :=
  if small x && small y then fromWord v ((x >>> 1)+(y >>> 1)) else combine v 0 x y

def sub (v : V) (x y : W) : R :=
  if small x && small y then (v,if x < y then 1 else x-y+1)
  else
    let (v,c) := cmp v x y
    if c == 2 then combine v 1 x y else (v,1)

partial def mulRow (v : V) (p a y j m c : W) : V :=
  if j == m then vset v (p+j) c
  else
    let b := limb v y j
    let z := a*b
    let s := z+vget v (p+j)
    let k := BitOps.umulhi32 a b + flag (s < z) + flag (s+c < s)
    mulRow (vset v (p+j) (s+c)) p a y (j+1) m k

partial def mulRows (v : V) (p x y i n m : W) : V :=
  if i == n then v
  else
    let a := limb v x i
    mulRows (mulRow v (p+i) a y 0 m 0) p x y (i+1) n m

def mul (v : V) (x y : W) : R :=
  if x == 1 || y == 1 then (v,1)
  else if small x && small y && BitOps.umulhi32 (x >>> 1) (y >>> 1) == 0 then
    fromWord v ((x >>> 1)*(y >>> 1))
  else
    let n := count v x
    let m := count v y
    let p := vlen v
    finishNat (mulRows (blank v (n+m+1)) (p+1) x y 0 n m) p (n+m)

@[always_inline] def bits (v : V) (x : W) : W :=
  let n := count v x
  if n == 0 then 0 else n*32 - BitOps.clz32 (limb v x (n-1))

def log (v : V) (x : W) : R :=
  let b := bits v x
  (v,if b == 0 then 1 else tag (b-1))

def testBit (v : V) (x y : W) : R :=
  let b := y >>> 1
  let d := limb v x (b >>> 5)
  (v,if small y then (d >>> (b &&& 31)) &&& 1 else 0)

-- Unsigned wraparound on the index supplies zero limbs below index zero.
@[always_inline] def shifted (v : V) (x i k : W) : W :=
  let j := i-(k >>> 5)
  let r := k &&& 31
  let z := limb v x j
  if r == 0 then z else (z <<< r) ||| (limb v x (j-1) >>> (32-r))

partial def shiftLoop (v : V) (x i k n : W) : V :=
  if n == 0 then v
  else
    let a := shifted v x i k
    shiftLoop (v.push a) x (i+1) k (n-1)

def shift (v : V) (x y left : W) : R :=
  let k := y >>> 1
  let b := bits v x
  if b == 0 || y == 1 then (v,x)
  else if left == 0 then
    if !small y || k >= b then (v,1)
    else if small x then (v,tag ((x >>> 1) >>> k))
    else
      let p := vlen v
      let n := (b-k+31) >>> 5
      finishNat (shiftLoop ((room v (n+1)).push 0) x ((k+31) >>> 5) ((0-k) &&& 31) n) p n
  else if !small y then (v.freeThen (exhausted y),1)
  else if b+k <= 31 then (v,tag ((x >>> 1) <<< k))
  else
    let p := vlen v
    let n := (b+k+31) >>> 5
    finishNat (shiftLoop ((room v (n+1)).push 0) x 0 k n) p n

partial def power (v : V) (x n acc : W) : R :=
  if n == 0 then (v,acc)
  else
    let (v,a) := if small n then mul v acc x else (v,acc)
    if n == 1 then (v,a) else
      let (v,z) := mul v x x
      power v z (n >>> 1) a

def pow (v : V) (x y : W) : R :=
  if y == 1 || x == 3 then (v,3)
  else if x == 1 then (v,1)
  else if x == 5 then shift v 3 y 1
  else if !small y then (v.freeThen (exhausted y),1)
  else power v x (y >>> 1) 3

partial def geShift (v : V) (r y k n : W) : R :=
  if n == 0 then (v,1)
  else
    let a := vget v (r+n)
    let b := shifted v y (n-1) k
    if a == b then geShift v r y k (n-1) else (v,flag (a > b))

partial def subShift (v : V) (r y k i n c : W) : V :=
  if i == n then v
  else
    let a := vget v (r+1+i)
    let b := shifted v y i k
    subShift (vset v (r+1+i) (a-b-c)) r y k (i+1) n (flag (a < b || a-b < c))

partial def divideLoop (v : V) (q r y b n : W) : V :=
  if b == 0 then v
  else
    let k := b-1
    let (v,ge) := geShift v r y k n
    if ge == 0 then divideLoop v q r y k n
    else
      let i : W := q + (1 : W) + (k >>> (5 : W))
      let d := vget v i ||| ((1 : W) <<< (k &&& 31))
      divideLoop (subShift (vset v i d) r y k (k >>> 5) n 0) q r y k n

def divide (v : V) (x y rem : W) : R :=
  if y == 1 then (v,if rem == 0 then 1 else x)
  else if small x && small y then
    (v,tag (if rem == 0 then (x >>> 1)/(y >>> 1) else (x >>> 1)%(y >>> 1)))
  else
    let a := bits v x
    let b := bits v y
    if a < b then (v,if rem == 0 then 1 else x)
    else
      let p := vlen v
      let n := count v x
      let m := (a-b+32) >>> 5
      let q := if rem == 0 then p else p+n+1
      let r := if rem == 0 then p+m+1 else p
      let v := room v (n+m+2)
      let v := if rem == 0 then shiftLoop (zeros v (m+2)) x 0 0 n
               else zeros (shiftLoop (v.push 0) x 0 0 n) (m+1)
      let v := divideLoop v q r y (a-b+1) n
      finishNat v p (if rem == 0 then m else n)

partial def gcd (v : V) (x y : W) : R :=
  if y == 1 then (v,x) else
    let (v,r) := divide v x y 1
    gcd v y r


-- Keep the checked vector splits in shared routines. Inlining the split
-- for every constructor field creates a fresh join and both arms per word.
def write1 (v : V) (a : W) : V := (room v 1).push a
def write2 (v : V) (a b : W) : V := ((room v 2).push a).push b
def write3 (v : V) (a b c : W) : V := (((room v 3).push a).push b).push c
def write4 (v : V) (a b c d : W) : V := ((((room v 4).push a).push b).push c).push d

def readWord (v : V) (i : W) : R :=
  let w := vget v i
  (v,w)

def readTag (v : V) (x : W) : R :=
  if small x then (v,x >>> 1) else readWord v (x >>> 1)

def box (v : V) (k x : W) : R :=
  let p := vlen v
  (((room v 2).push k).push x,p+p)

def cons (v : V) (x xs : W) : R :=
  let p := vlen v
  ((((room v 3).push 1).push x).push xs,p+p)

def absNat (v : V) (x : W) : R :=
  let n := field v x 0
  if headWord v x == 0 then (v,n) else add v n 3

def intOf (v : V) (neg n : W) : R :=
  if neg == 0 || n == 1 then box v 0 n
  else
    let (v,pred) := sub v n 3
    box v 1 pred

def intNeg (v : V) (x : W) : R :=
  let sign := headWord v x
  let (v,n) := absNat v x
  intOf v (1-sign) n

def intCmp (v : V) (x y : W) : R :=
  let sx := headWord v x
  let sy := headWord v y
  let a := field v x 0
  let b := field v y 0
  if sx != sy then (v,2*sy)
  else if sx == 0 then cmp v a b else cmp v b a

-- 0 add, 1 sub, 2 mul, 3 tdiv, 4 tmod, 5 ediv, 6 emod.
def signed (v : V) (x y op : W) : R :=
  let sx := headWord v x
  let sy := headWord v y ^^^ flag (op == 1)
  let (v,a) := absNat v x
  let (v,b) := absNat v y
  if op <= 1 then
    if sx == sy then
      let (v,n) := add v a b
      intOf v sx n
    else
      let (v,c) := cmp v a b
      if c == 0 then
        let (v,n) := sub v b a
        intOf v sy n
      else
        let (v,n) := sub v a b
        intOf v sx n
  else if op == 2 then
    let (v,n) := mul v a b
    intOf v (sx ^^^ sy) n
  else if b == 1 then
    if small op then box v 0 1 else (v,x)
  else if small op then
    -- floor(-a / b) = -(((a-1) / b)+1) for a,b > 0.
    if op == 5 && sx == 1 then
      let (v,p) := sub v a 3
      let (v,q) := divide v p b 0
      let (v,n) := add v q 3
      intOf v (1-sy) n
    else
      let (v,n) := divide v a b 0
      intOf v (sx ^^^ sy) n
  else
    let (v,r) := divide v a b 1
    if op == 6 && sx == 1 && r != 1 then
      let (v,n) := sub v b r
      box v 0 n
    else intOf v sx r


/- Relaxed radix nodes. Each nonempty subtree has [size, shift, root].
An internal root points to up to 16 child words, preceded by their count.
Leaf roots point to 16 words (16 elements for Array, 64 bytes for ByteArray). -/
@[always_inline] def size (v : V) (x : W) := if x == 1 then 0 else headWord v x
@[always_inline] def depth (v : V) (x : W) := field v x 0
@[always_inline] def root (v : V) (x : W) := field v x 1
def capacity (byte : W) : W := if byte == 0 then 16 else 64
def leafWords (_byte : W) : W := 16

def header (v : V) (n s r : W) : R :=
  let p := vlen v
  ((((room v 3).push n).push s).push r,p+p)

@[always_inline] def getByte (v : V) (p i : W) :=
  (vget v (p+(i >>> 2)) >>> ((i &&& 3)*8)) &&& 255

def setByte (v : V) (p i b : W) : V :=
  let j := p+(i >>> 2)
  let s := (i &&& 3)*8
  let z := (vget v j &&& ~~~((255 : W) <<< s)) ||| ((b &&& 255) <<< s)
  vset v j z

@[always_inline] def readLeaf (v : V) (p i byte : W) :=
  if byte == 0 then vget v (p+i) else getByte v p i

def writeLeaf (v : V) (p i byte val : W) :=
  if byte == 0 then vset v (p+i) val else setByte v p i val

partial def findChild (v : V) (p i : W) : V × W × W :=
  let n := headWord v (vget v p)
  if i < n then (v,p,i) else findChild v (p+1) (i-n)

partial def getAt (v : V) (a i byte : W) : R :=
  if i >= size v a then (v,0)
  else
    let r := root v a
    if depth v a == 0 then
      let val := readLeaf v r i byte
      (v,val)
    else
      let (v,p,j) := findChild v r i
      let child := vget v p
      getAt v child j byte

partial def copyWords (v : V) (p n : W) : V :=
  if n == 0 then v else
    let x := vget v p
    copyWords (v.push x) (p+1) (n-1)

-- For push, return 0 when this subtree is full. The caller then grows
-- the path by one child. Never update a slot visible to the old root.
partial def update (v : V) (a i byte val : W) : R :=
  let n := size v a
  let s := depth v a
  let r := root v a
  let m := hi n (i+1)
  if s == 0 then
    if i == capacity byte then (v,0) else
      let p := vlen v
      let k := leafWords byte
      let v := copyWords (room v k) r k
      header (writeLeaf v p i byte val) m 0 p
  else
    let len := vget v (r-1)
    let (v,q,j) := findChild v r (lo i (n-1))
    let old := vget v q
    let (v,c) := update v old (j+(m-n)) byte val
    if c == 0 then (v,0)
    else
      let p := vlen v
      let v := copyWords (room v (len+1)) (r-1) (len+1)
      header (vset v (p+1+(q-r)) c) m s (p+1)

partial def copyElems (v : V) (p off dst atIdx n byte : W) : V :=
  if n == 0 then v else
    let x := readLeaf v p off byte
    copyElems (writeLeaf v dst atIdx byte x) p (off+1) dst (atIdx+1) (n-1) byte

def pairNode (v : V) (a b : W) : R :=
  let p := vlen v
  let n := size v a + size v b
  let s := depth v a + 4
  header ((((room v 3).push 2).push a).push b) n s (p+1)

partial def gather (v : V) (a k b i n total : W) : R :=
  if n == 0 then (v,total) else
    let child := vget v (if i < k then a+i else b+(i-k))
    let t := total + size v child
    gather (v.push child) a k b (i+1) (n-1) t

def node (v : V) (s a k b i n : W) : R :=
  let p := vlen v
  let (v,t) := gather ((room v (n+1)).push n) a k b i n 0
  header v t s (p+1)

def mergeNodes (v : V) (s a k b l : W) : R :=
  let n := k+l
  if n <= 16 then node v s a k b 0 n
  else
    let split := if k == 16 then k else n >>> 1
    let (v,x) := node v s a k b 0 split
    let (v,y) := node v s a k b split (n-split)
    pairNode v x y

partial def append (v : V) (a b byte : W) : R :=
  if a == 1 then (v,b) else if b == 1 then (v,a) else
    let sa := depth v a
    let sb := depth v b
    let ra := root v a
    let rb := root v b
    if sa == sb then
      if sa == 0 then
        let n := size v a
        let m := size v b
        if n+m > capacity byte then pairNode v a b else
          let p := vlen v
          let k := leafWords byte
          let v := copyWords (room v k) ra k
          header (copyElems v rb 0 p n m byte) (n+m) 0 p
      else
        let k := vget v (ra-1)
        let l := vget v (rb-1)
        if k+l > 16 then pairNode v a b else mergeNodes v sa ra k rb l
    else if sa > sb then
      let k := vget v (ra-1)-1
      let child := vget v (ra+k)
      let (v,z) := append v child b byte
      if depth v z == sa then
        let rz := root v z
        let l := vget v (rz-1)
        mergeNodes v sa ra k rz l
      else
        let p := vlen v
        mergeNodes ((room v 1).push z) sa ra k p 1
    else
      let l := vget v (rb-1)-1
      let child := vget v rb
      let (v,z) := append v a child byte
      if depth v z == sb then
        let rz := root v z
        let k := vget v (rz-1)
        mergeNodes v sb rz k (rb+1) l
      else
        let p := vlen v
        mergeNodes ((room v 1).push z) sb p 1 (rb+1) l

def push (v : V) (a val byte : W) : R :=
  let n := size v a
  let (v,z) := if n == 0 then (v,0) else update v a n byte val
  if z != 0 then (v,z)
  else
    let p := vlen v
    let (v,b) := header (writeLeaf (blank v (leafWords byte)) p 0 byte val) 1 0 p
    append v a b byte

partial def cut (v : V) (a i stop byte : W) : R :=
  if i == 0 && stop == size v a then (v,a) else
    let s := depth v a
    let r := root v a
    let n := stop-i
    if s == 0 then
      let p := vlen v
      header (copyElems (blank v (leafWords byte)) r i p 0 n byte) n 0 p
    else
      let (v,p,x) := findChild v r i
      let (v,q,y) := findChild v r (stop-1)
      let l := vget v p
      let h := vget v q
      let last := if p == q then y+1 else size v l
      let (v,first) := cut v l x last byte
      if p == q then
        let dst := vlen v+1
        header (((room v 2).push 1).push first) n s dst
      else
        let (v,endChild) := cut v h 0 (y+1) byte
        let dst := vlen v+1
        let v := ((room v (q-p+2)).push (q-p+1)).push first
        header ((copyWords v (p+1) (q-p-1)).push endChild) n s dst

partial def collapse (v : V) (a : W) : R :=
  let r := root v a
  if depth v a != 0 && vget v (r-1) == 1 then
    let child := vget v r
    collapse v child
  else (v,a)

def slice (v : V) (a i stop byte : W) : R :=
  let endPos := lo stop (size v a)
  if i >= endPos then (v,1) else
    let (v,x) := cut v a i endPos byte
    collapse v x

def copySlice (v : V) (src off dst start len : W) : R :=
  let n := size v dst
  let (v,a) := slice v dst 0 start 1
  let (v,b) := slice v src off (off+len) 1
  let k := size v b
  let (v,c) := slice v dst (start+k) n 1
  let (v,x) := append v a b 1
  append v x c 1

partial def replicate (v : V) (n val byte : W) : R :=
  if n == 0 then (v,1)
  else if n == 1 then push v 1 val byte
  else
    let (v,a) := replicate v (n >>> 1) val byte
    if small n then
      let (v,b) := append v a a byte
      push v b val byte
    else append v a a byte

def publish (v : V) (acc byte p n : W) : R :=
  let (v,leaf) := header v n 0 p
  append v acc leaf byte

partial def listLeaf (v : V) (xs acc byte p i : W) : R :=
  if xs == 1 then publish v acc byte p i
  else if i == capacity byte then
    let (v,a) := publish v acc byte p i
    let q := vlen v
    listLeaf (blank v (leafWords byte)) xs a byte q 0
  else
    let x := field v xs 0
    let next := field v xs 1
    listLeaf (writeLeaf v p i byte x) next acc byte p (i+1)

def ofList (v : V) (xs acc byte : W) : R :=
  if xs == 1 then (v,acc) else
    let p := vlen v
    listLeaf (blank v (leafWords byte)) xs acc byte p 0

partial def convertLeaf (v : V) (a i n src dst rev p j k : W) : V :=
  if j == k then v else
    let (v,x) := getAt v a (if rev == 1 then n-1-i else i) src
    convertLeaf (writeLeaf v p j dst x) a (i+1) n src dst rev p (j+1) k

partial def walk (v : V) (a i n acc src dst rev : W) : R :=
  if i == n then (v,acc)
  else if dst == 2 then
    let (v,x) := getAt v a (if rev == 1 then n-1-i else i) src
    let (v,b) := cons v x acc
    walk v a (i+1) n b src dst rev
  else
    let p := vlen v
    let k := lo (n-i) (capacity dst)
    let v := convertLeaf (blank v (leafWords dst)) a i n src dst rev p 0 k
    let (v,b) := publish v acc dst p k
    walk v a (i+k) n b src dst rev

def convert (v : V) (a src dst rev : W) : R :=
  let n := size v a
  walk v a 0 n 1 src dst rev

def swap (v : V) (a i j byte : W) : R :=
  if hi i j >= size v a then (v,a) else
    let (v,x) := getAt v a i byte
    let (v,y) := getAt v a j byte
    let (v,b) := update v a i byte y
    update v b j byte x

def arrayGet (v : V) (a i byte fallback opt : W) : R :=
  if i >= size v a then (v,fallback) else
    if opt == 0 then getAt v a i byte else
      let (v,x) := getAt v a i byte
      box v 1 x

def arraySet (v : V) (a i val byte : W) : R :=
  if i >= size v a then (v,a) else update v a i byte val

def pop (v : V) (a byte : W) : R :=
  let n := size v a
  slice v a 0 (n-1) byte

/- Strings are byte counts followed by little-endian UTF-8 32-bit words. -/
def strAlloc (v : V) (n : W) : V :=
  let k := (n+3) >>> 2
  zeros ((room v (k+1)).push n) k

def strAppend (v : V) (a b : W) : R :=
  if a == 1 then (v,b) else if b == 1 then (v,a) else
    let p := vlen v
    let n := size v a
    let m := size v b
    let v := strAlloc v (n+m)
    let v := copyElems v ((a >>> 1)+1) 0 (p+1) 0 n 1
    (copyElems v ((b >>> 1)+1) 0 (p+1) n m 1,p+p)

partial def memcmp (v : V) (a b i j len : W) : R :=
  if len == 0 then (v,1)
  else if getByte v a i != getByte v b j then (v,0)
  else memcmp v a b (i+1) (j+1) (len-1)

def strEq (v : V) (a b : W) : R :=
  let n := size v a
  if n != size v b then (v,0) else memcmp v ((a >>> 1)+1) ((b >>> 1)+1) 0 0 n

partial def strLen (v : V) (p n k : W) : R :=
  if n == 0 then (v,tag k)
  else
    let c := getByte v p (n-1)
    strLen v p (n-1) (k + flag (c &&& 192 != 128))

def length (v : V) (a : W) : R :=
  let n := size v a
  strLen v ((a >>> 1)+1) n 0

def utfLen (c : W) : W :=
  if c < 128 then 1 else if c < 2048 then 2 else if c < 65536 then 3 else 4

def utfWrite (v : V) (p i c : W) : V :=
  if c < 128 then setByte v p i c else
    let n := utfLen c
    let v := setByte v p (i+n-1) ((128 : W) ||| (c &&& 63))
    if n == 2 then setByte v p i ((192 : W) ||| (c >>> 6)) else
      let v := setByte v p (i+n-2) ((128 : W) ||| ((c >>> 6) &&& 63))
      if n == 3 then setByte v p i ((224 : W) ||| (c >>> 12)) else
        let v := setByte v p (i+1) ((128 : W) ||| ((c >>> 12) &&& 63))
        setByte v p i ((240 : W) ||| (c >>> 18))

def strPush (v : V) (a c : W) : R :=
  let p := vlen v
  let n := size v a
  let v := strAlloc v (n+utfLen c)
  let v := copyElems v ((a >>> 1)+1) 0 (p+1) 0 n 1
  (utfWrite v (p+1) n c,p+p)

partial def listSize (v : V) (xs acc : W) : R :=
  if xs == 1 then (v,acc) else
    let c := field v xs 0
    let tl := field v xs 1
    listSize v tl (acc+utfLen c)

partial def listWrite (v : V) (p xs i : W) : V :=
  if xs == 1 then v else
    let c := field v xs 0
    let tl := field v xs 1
    listWrite (utfWrite v p i c) p tl (i+utfLen c)

def strOfList (v : V) (xs : W) : R :=
  if xs == 1 then (v,1) else
    let (v,n) := listSize v xs 0
    let p := vlen v
    (listWrite (strAlloc v n) (p+1) xs 0,p+p)

partial def decode (v : V) (p i acc c k : W) : R :=
  if i == 0 then (v,acc)
  else
    let b := getByte v p (i-1)
    if b &&& 192 == 128 then decode v p (i-1) acc (c ||| ((b &&& 63) <<< k)) (k+6)
    else
      let mask : W := if b < 128 then 127 else if b < 224 then 31 else if b < 240 then 15 else 7
      let (v,xs) := cons v (c ||| ((b &&& mask) <<< k)) acc
      decode v p (i-1) xs 0 0

def strList (v : V) (a : W) : R :=
  let n := size v a
  decode v ((a >>> 1)+1) n 1 0 0

partial def utfLoop (v : V) (p i n acc : W) : R :=
  if i == n then (v,acc) else
    let q := vlen v
    let k := lo (n-i) 64
    let v := copyElems (blank v 16) p i q 0 k 1
    let (v,next) := publish v acc 1 q k
    utfLoop v p (i+k) n next

def utf (v : V) (a : W) : R :=
  let n := size v a
  utfLoop v ((a >>> 1)+1) 0 n 1

partial def byteLoop (v : V) (a p i n : W) : V :=
  if i == n then v else
    let (v,b) := getAt v a i 1
    byteLoop (setByte v p i b) a p (i+1) n

def strOfBytes (v : V) (a : W) : R :=
  if a == 1 then (v,1) else
    let n := size v a
    let p := vlen v
    (byteLoop (strAlloc v n) a (p+1) 0 n,p+p)

partial def digits (v : V) (x acc : W) : R :=
  let (v,d) := divide v x 21 1
  let (v,q) := divide v x 21 0
  let val := (d >>> 1)+48
  if q == 1 then cons v val acc else
    let (v,xs) := cons v val acc
    digits v q xs

def decimal (v : V) (x neg : W) : R :=
  let (v,xs) := digits v x 1
  if neg == 0 then strOfList v xs
  else
    let (v,ys) := cons v 45 xs
    strOfList v ys


/- Exact 64-bit UInt64 support for w32 targets. Unboxed (lo, hi) pairs live
in registers; arena slots store < 2^31 as odd tagged immediates and >= 2^31
as 2-word [lo, hi] boxes at even index 2*p. -/

def u64Pack (v : V) (lo hi : W) : R :=
  if hi == 0 && lo < 0x80000000 then (v,tag lo)
  else
    let p := vlen v
    (((room v 2).push lo).push hi,p+p)

def u64Unpack (v : V) (x : W) : U64Out :=
  if small x then ⟨v,x >>> 1,0⟩
  else
    let p := x >>> 1
    let a := vget v p
    let b := vget v (p+1)
    ⟨v,a,b⟩

def u64FromNat (v : V) (x : W) : U64Out :=
  let a := limb v x 0
  let b := limb v x 1
  ⟨v,a,b⟩

def u64ToNat (v : V) (lo hi : W) : R :=
  if hi == 0 then fromWord v lo
  else
    let p := vlen v
    ((((room v 3).push 2).push lo).push hi,p+p)

def u64Shl (a0 a1 b0 : W) : U64Val :=
  let s := b0 &&& 63
  if s == 0 then ⟨a0,a1⟩
  else if s < 32 then ⟨a0 <<< s,(a1 <<< s) ||| (a0 >>> (32-s))⟩
  else ⟨0,a0 <<< (s-32)⟩

def u64Shr (a0 a1 b0 : W) : U64Val :=
  let s := b0 &&& 63
  if s == 0 then ⟨a0,a1⟩
  else if s < 32 then ⟨(a0 >>> s) ||| (a1 <<< (32-s)),a1 >>> s⟩
  else ⟨a1 >>> (s-32),0⟩

private partial def u64DivLoop (k a0 a1 b0 b1 q0 q1 r0 r1 rem : W) : U64Val :=
  if k == 0 then if rem == 0 then ⟨q0,q1⟩ else ⟨r0,r1⟩
  else
    let bit := a1 >>> 31
    let a1' := (a1 <<< 1) ||| (a0 >>> 31)
    let a0' := a0 <<< 1
    let rCarry := r1 >>> 31
    let r1' := (r1 <<< 1) ||| (r0 >>> 31)
    let r0' := (r0 <<< 1) ||| bit
    let q1' := (q1 <<< 1) ||| (q0 >>> 31)
    let q0' := q0 <<< 1
    if rCarry != 0 || r1' > b1 || (r1' == b1 && r0' >= b0) then
      let borrow := flag (r0' < b0)
      u64DivLoop (k-1) a0' a1' b0 b1 (q0' ||| 1) q1' (r0'-b0) (r1'-b1-borrow) rem
    else
      u64DivLoop (k-1) a0' a1' b0 b1 q0' q1' r0' r1' rem

def u64DivMod (a0 a1 b0 b1 rem : W) : U64Val :=
  if (b0 ||| b1) == 0 then
    if rem == 0 then ⟨0,0⟩ else ⟨a0,a1⟩
  else if (a1 ||| b1) == 0 then
    if rem == 0 then ⟨a0 / b0,0⟩ else ⟨a0 % b0,0⟩
  else u64DivLoop 64 a0 a1 b0 b1 0 0 0 0 rem

def u64Umulhi (a0 a1 b0 b1 : W) : U64Val :=
  let p00h := BitOps.umulhi32 a0 b0
  let p01l := a0 * b1
  let p01h := BitOps.umulhi32 a0 b1
  let p10l := a1 * b0
  let p10h := BitOps.umulhi32 a1 b0
  let p11l := a1 * b1
  let p11h := BitOps.umulhi32 a1 b1
  let m1 := p00h + p01l
  let c1 := flag (m1 < p00h)
  let m2 := m1 + p10l
  let c2 := flag (m2 < m1)
  let mc := c1 + c2
  let s1 := p11l + p01h
  let k1 := flag (s1 < p11l)
  let s2 := s1 + p10h
  let k2 := flag (s2 < s1)
  let h0 := s2 + mc
  let k3 := flag (h0 < s2)
  ⟨h0, p11h + k1 + k2 + k3⟩

def u64Smulhi (a0 a1 b0 b1 : W) : U64Val :=
  let u := u64Umulhi a0 a1 b0 b1
  let (h0,h1) := if (a1 >>> 31) != 0 then
    let borrow := flag (u.lo < b0)
    (u.lo - b0, u.hi - b1 - borrow)
  else (u.lo, u.hi)
  if (b1 >>> 31) != 0 then
    let borrow := flag (h0 < a0)
    ⟨h0 - a0, h1 - a1 - borrow⟩
  else ⟨h0, h1⟩


/-- A single specialization root shares the helper call graph. Extraction
links only the reachable callees and discards this enumeration. -/
def exports (v : V) (x y z a b : W) : R :=
  if x == 0 then fromWord v x else
  if x == 1 then low v x else
  if x == 2 then cmp v x y else
  if x == 3 then combine v x y z else
  if x == 4 then add v x y else
  if x == 5 then sub v x y else
  if x == 6 then mul v x y else
  if x == 7 then log v x else
  if x == 8 then testBit v x y else
  if x == 9 then shift v x y z else
  if x == 10 then pow v x y else
  if x == 11 then divide v x y z else
  if x == 12 then gcd v x y else
  if x == 13 then box v x y else
  if x == 14 then absNat v x else
  if x == 15 then intNeg v x else
  if x == 16 then intCmp v x y else
  if x == 17 then signed v x y z else
  if x == 18 then append v x y z else
  if x == 19 then push v x y z else
  if x == 20 then slice v x y z a else
  if x == 21 then copySlice v x y z a b else
  if x == 22 then replicate v x y z else
  if x == 23 then ofList v x y z else
  if x == 24 then convert v x y z a else
  if x == 25 then swap v x y z a else
  if x == 26 then arrayGet v x y z a b else
  if x == 27 then arraySet v x y z a else
  if x == 28 then pop v x y else
  if x == 29 then strAppend v x y else
  if x == 30 then memcmp v x y z a b else
  if x == 31 then strEq v x y else
  if x == 32 then length v x else
  if x == 33 then strPush v x y else
  if x == 34 then strOfList v x else
  if x == 35 then strList v x else
  if x == 36 then utf v x else
  if x == 37 then strOfBytes v x else
  if x == 38 then readWord v x else
  if x == 39 then readTag v x else
  if x == 40 then (write1 v x,0) else
  if x == 41 then (write2 v x y,0) else
  if x == 42 then (write3 v x y z,0) else
  if x == 43 then (write4 v x y z a,0) else
  if x == 44 then (linkTail v y z,0) else
  if x == 45 then
    match LinU32Vec.alloc y.toUInt64 with
    | none => (v,0)
    | some tmp => (appendVec v tmp,0)
  else if x == 46 then u64Pack v y z else
  if x == 47 then
    let o := u64Unpack v y
    (o.v, o.lo + o.hi)
  else if x == 48 then
    let o := u64FromNat v y
    (o.v, o.lo + o.hi)
  else if x == 49 then u64ToNat v y z else
  if x == 50 then
    let o := u64Shl y z a
    (v, o.lo + o.hi)
  else if x == 51 then
    let o := u64Shr y z a
    (v, o.lo + o.hi)
  else if x == 52 then
    let o := u64DivMod y z a b x
    (v, o.lo + o.hi)
  else if x == 53 then
    let o := u64Umulhi y z a b
    (v, o.lo + o.hi)
  else if x == 54 then
    let o := u64Smulhi y z a b
    (v, o.lo + o.hi)
  else decimal v x y

end LambekExtract.ArenaRuntime32
