import LambekStd.LinBufStep
import LambekZip.StepTable

namespace LambekZip
open LambekStd

structure BitReader where
  buf : UInt64
  count : UInt64
  pos : UInt64

/-- Reused across blocks and streams. Totals have a full initialized prefix
even before the first block. The two alphabets share one canonical buffer. -/
structure InflateScratch where
  lens : LinU16Buf
  codes : LinU16Buf
  totals : LinBuf
  steps : LinU64Buf
  most : UInt64
  -- Stored blocks leave the cache live. Dynamic headers reuse the buffers,
  -- so only a successful fixed build can establish this invariant.
  fixedReady : Bool
  fixedSound : fixedReady = true → most = 12 ∧
    StepTablesSound fixedLitLenLengths fixedDistLengths 12 codes totals steps

def InflateScratch.alloc (_ : Unit) : Option InflateScratch :=
  match LinU16Buf.alloc 320 with
  | none => none
  | some a =>
    match LinU16Buf.alloc 768 with
    | none => a.freeThen none
    | some c =>
      match LinBuf.alloc 5120 with
      | none => a.freeThen (c.freeThen none)
      | some l =>
        match LinU64Buf.alloc 5120 with
        | none => a.freeThen (c.freeThen (l.freeThen none))
        | some d => some ⟨a,c,initTotals5120 l,d,12,false,by simp⟩

@[inline] def InflateScratch.freeThen {α : Type} (sc : InflateScratch) (x : α) : α :=
  let ⟨a,c,l,d,_,_,_⟩ := sc
  a.freeThen (c.freeThen (l.freeThen (d.freeThen x)))

@[simp] theorem InflateScratch.freeThen_eq (sc : InflateScratch) (x : α) :
    sc.freeThen x = x := rfl

namespace BitReader

def tailBytes (src : RoBytes) (s : BitReader) (n : UInt64) : BitReader :=
  if n = 0 then s else if 15 ≤ s.count then s else
    tailBytes src ⟨s.buf ||| ((src.getByte s.pos).toUInt64 <<< s.count),
      s.count+8, s.pos+1⟩ (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Refill below 15 bits. Count only complete bytes, leaving any high
fragment to be read again on the next refill. -/
@[inline] def refill (s : BitReader) (src : RoBytes) : BitReader :=
  if 15 ≤ s.count then s else
  let left := src.len - s.pos
  if left < 8 then tailBytes src s left else
    let n := (64-s.count) >>> 3
    let count := s.count + 8*n
    let word := s.buf ||| (src.readU64LE s.pos <<< s.count)
    ⟨if count = 64 then word else word &&& ((1 <<< count)-1), count, s.pos+n⟩

@[inline] def pop (s : BitReader) (width : UInt64) : BitReader :=
  ⟨s.buf >>> width, s.count-width, s.pos⟩

@[inline] def used (s : BitReader) : UInt64 := s.pos - (s.count >>> 3)

@[inline] def field (s : BitReader) (src : RoBytes) (width base : UInt64) :
    Option (UInt64 × BitReader) :=
  let t := s.refill src
  if width ≤ t.count then some (base + (t.buf &&& ((1 <<< width)-1)), t.pop width)
  else none

def symbol (s : BitReader) (src : RoBytes) (tbl : LinU16Buf) (base : UInt64) :
    Option (LinU16Buf × UInt64 × BitReader) :=
  let t := s.refill src
  let (tbl,x) := codeFindInto tbl base t.buf t.count
  if foundWidth x = 0 then tbl.freeThen none
  else some (tbl,foundSym x,t.pop (foundWidth x))

end BitReader

def orderBytes : ByteArray := ByteArray.mk #[
  16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def readWidths (src : RoBytes) (s : BitReader) (a : LinU16Buf) (i n : UInt64) :
    Option (LinU16Buf × BitReader) :=
  if n = 0 then some (a,s) else
    match s.field src 3 0 with
    | none => a.freeThen none
    | some (v,t) =>
      let idx := ((RoBytes.ofByteArray orderBytes).getByte i).toUInt64
      readWidths src t (a.set idx v.toUInt16) (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def runWidth (src : RoBytes) (s : BitReader) (sym i : UInt64) (prev : UInt16) :
    Option (UInt16 × UInt64 × BitReader) :=
  if sym ≤ 15 then some (sym.toUInt16,1,s) else
  if sym = 16 then
    if i = 0 then none else
    match s.field src 2 3 with
    | none => none
    | some r => some (prev,r)
  else if sym = 17 then
    match s.field src 3 3 with
    | none => none
    | some r => some (0,r)
  else if sym = 18 then
    match s.field src 7 11 with
    | none => none
    | some r => some (0,r)
  else none

def unpackWidths (src : RoBytes) (s : BitReader) (tbl : LinU16Buf)
    (a : LinU16Buf) (i n : UInt64) (prev : UInt16) :
    Option (LinU16Buf × LinU16Buf × BitReader) :=
  if n = 0 then some (a,tbl,s) else
  match s.symbol src tbl 0 with
  | none => a.freeThen none
  | some (tbl,sym,t) =>
    match runWidth src t sym i prev with
    | none => tbl.freeThen (a.freeThen none)
    | some (value,k,u) =>
      if k = 0 then tbl.freeThen (a.freeThen none)
      else if k ≤ n then
        unpackWidths src u tbl (fillLengths a i k value) (i+k) (n-k) value
      else tbl.freeThen (a.freeThen none)
termination_by n.toNat
decreasing_by
  have hk : k ≠ 0 := by assumption
  have hn : k ≤ n := by assumption
  rw [UInt64.toNat_sub_of_le _ _ hn]
  exact Nat.sub_lt_self (Nat.pos_of_ne_zero fun e => hk (UInt64.toNat_inj.mp e)) hn

abbrev ScratchTables := InflateScratch × BitReader

def makeTables (sc : InflateScratch) (nl nd : UInt64) (s : BitReader) : Option ScratchTables :=
  let ⟨a,c,l,d,m,_,_⟩ := sc
  if c.len < 768 || l.len < 5120 || d.len < 5120 || 288 < nl || 32 < nd || 12 < m then
    a.freeThen (c.freeThen (l.freeThen (d.freeThen none)))
  else
    let (a,c,l,d,ok) := buildStepTables a c l d nl nd m
    if ok then some (⟨a,c,l,d,m,false,by simp⟩,s)
    else a.freeThen (c.freeThen (l.freeThen (d.freeThen none)))

def dynamic (src : RoBytes) (s : BitReader) (sc : InflateScratch) : Option ScratchTables :=
  match s.field src 5 257 with
  | none => sc.freeThen none
  | some (nl,t) =>
    if nl > 286 then sc.freeThen none else
    match t.field src 5 1 with
    | none => sc.freeThen none
    | some (nd,u) =>
      match u.field src 4 4 with
      | none => sc.freeThen none
      | some (nc,v) =>
        let ⟨a,c,l,d,_,_,_⟩ := sc
        if a.len < 320 || c.len < 768 then a.freeThen (c.freeThen (l.freeThen (d.freeThen none))) else
        match readWidths src v (fillLengths a 0 19 0) 0 nc with
        | none => c.freeThen (l.freeThen (d.freeThen none))
        | some (a,w) =>
          let (a,c,ok) := buildCode a c 0 0 19 true
          if !ok then a.freeThen (c.freeThen (l.freeThen (d.freeThen none))) else
          match unpackWidths src w c a 0 (nl+nd) 0 with
          | none => l.freeThen (d.freeThen none)
          | some (lens,c,x) =>
            let m := dynamicMost (src.len-x.used) (lens.get 256).toUInt64
            makeTables ⟨lens,c,l,d,m,false,by simp⟩ nl nd x

def fixed (s : BitReader) (sc : InflateScratch) : Option ScratchTables :=
  if sc.fixedReady then some (sc,s) else
  let ⟨a,c,l,d,_,_,_⟩ := sc
  if short : a.len < 320 || c.len < 768 || l.len < 5120 || d.len < 5120 then
    a.freeThen (c.freeThen (l.freeThen (d.freeThen none)))
  else
    match built : buildFixedStepTables a c l d with
    | (a',c',l',d',_) =>
      have valid : StepTablesSound fixedLitLenLengths fixedDistLengths 12 c' l' d' := by
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at short
        obtain ⟨⟨⟨ha,hc⟩,ht⟩,hs⟩ := short
        exact (buildFixedStepTables_sound (Nat.le_trans ha (Nat.mod_le ..))
          (Nat.le_trans hc (Nat.mod_le ..)) (Nat.le_trans ht (Nat.mod_le ..))
          (Nat.le_trans hs (Nat.mod_le ..)) built).2
      some (⟨a',c',l',d',12,true,fun _ => ⟨rfl,valid⟩⟩,s)

abbrev BlockResult := Option (LinBuf × BitReader)

def stored (src : RoBytes) (s : BitReader) (out : LinBuf) (cap : UInt64) :
    BlockResult :=
  let off := s.used
  if src.len - off < 4 then out.freeThen none else
  let len := src.readU16LE off
  let inv := src.readU16LE (off+2)
  let n := len.toUInt64
  if len ^^^ inv ≠ 65535 || n > src.len - (off+4) || n > cap - out.len then out.freeThen none
  else
    match out.reserve n with
    | none => none
    | some b => some (b.copyFromRo src (off+4) n, ⟨0,0,off+4+n⟩)

def literal (out : LinBuf) (sym cap : UInt64) : Option LinBuf :=
  if cap ≤ out.len then out.freeThen none
  else if out.len < out.cap then some (out.push sym.toUInt8)
  else
    match out.reserve 1 with
    | none => none
    | some b => some (b.push sym.toUInt8)

def copyMatch (out : LinBuf) (d n window cap start : UInt64) : Option LinBuf :=
  if d = 0 || window < d || out.len-start < d || cap - out.len < n then out.freeThen none
  else
    match out.reserve n with
    | none => none
    | some b => some (b.extendWithin d n)

/-- Decode exactly one canonical token, including all fields of a match.
The boolean distinguishes EOB from a continuing step. -/
def stepAny (src : RoBytes) (s : BitReader) (c : LinU16Buf) (out : LinBuf)
    (window cap start : UInt64) : Option (LinU16Buf × LinBuf × BitReader × Bool) :=
  match s.symbol src c 0 with
  | none => out.freeThen none
  | some (c,sym,t) =>
    if sym = 256 then some (c,out,t,true) else
    if sym < 256 then
      match literal out sym cap with
      | none => c.freeThen none
      | some b => some (c,b,t,false)
    else if 285 < sym then c.freeThen (out.freeThen none) else
    let p := Alphabet.lit.payload sym
    match t.field src p.toUInt8.toUInt64 (payloadBase p).toUInt64 with
    | none => c.freeThen (out.freeThen none)
    | some (n,u) =>
      match u.symbol src c DIST_OFF with
      | none => out.freeThen none
      | some (c,ds,v) =>
        if 30 ≤ ds then c.freeThen (out.freeThen none) else
        let q := Alphabet.dist.payload ds
        match v.field src q.toUInt8.toUInt64 (payloadBase q).toUInt64 with
        | none => c.freeThen (out.freeThen none)
        | some (d,w) =>
          match copyMatch out d n window cap start with
          | none => c.freeThen none
          | some b => some (c,b,w,false)

def resumeReader (src : RoBytes) (bitPos : UInt64) : BitReader :=
  let p := bitPos >>> 3
  let k := bitPos &&& 7
  if k = 0 then ⟨0,0,p⟩ else (BitReader.tailBytes src ⟨0,0,p⟩ 1).pop k

/-- Reserve room for three whole steps or a whole step followed by a
maximal split match with copy slack. -/
@[inline] def growOutput (out : LinBuf) (cap : UInt64) : Option LinBuf :=
  if out.spare < 336 then
    let grow := if out.cap < 65536 then 65536 else out.cap
    let room := cap - out.len
    let need := if room < 336 then 336 else if room < grow then room else grow
    match out.reserve need with
    | none => none
    | some b => if b.spare < 336 then b.freeThen none else some b
  else some out

/-- Probe at the reported end to rule out a wrapped ByteArray length. -/
def fitsInput (src : RoBytes) : Bool := decide ((src.slice src.len 1).len = 0)

/- A reader denotes its exact unconsumed suffix. Full-byte lookahead is
accounted for separately from the visible low bits of the register. -/
structure ReaderOK (src : RoBytes) (s : BitReader) (bs : List Bool) : Prop where
  size : src.data.size < 2^64
  pos : s.pos.toNat ≤ src.data.size
  count : s.count.toNat ≤ 64
  available : s.count.toNat ≤ bs.length
  front : bitsToNat (bs.take s.count.toNat) = s.buf.toNat
  bound : bs.length ≤ src.data.size*8
  suffix : bs = (bytesToBits src.toList).drop (src.data.size*8 - bs.length)
  tail : bs.drop s.count.toNat = bytesToBits (src.toList.drop s.pos.toNat)

theorem takeSum {α : Type} {l : List α} {i j : Nat} :
    l.take (i+j) = l.take i ++ (l.drop i).take j := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      rw [Nat.succ_add,List.take_succ_cons,List.take_succ_cons,List.drop_succ_cons,ih,List.cons_append]

theorem dropFront {α : Type} {l : List α} {i j : Nat} :
    (l.take j).drop i = (l.drop i).take (j-i) := by
  induction i generalizing j l with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases l with
      | nil => simp
      | cons x xs =>
        rw [List.take_succ_cons,List.drop_succ_cons,List.drop_succ_cons,Nat.succ_sub_succ,ih]

theorem extractRange (b : ByteArray) (i n : Nat) (h : i+n ≤ b.size) :
    (b.extract i (i+n)).toList = (b.toList.drop i).take n := by
  have aux (a : Array UInt8) (k p : Nat) (le : p+k ≤ b.data.size) :
      (Array.extract.loop b.data k p a).toList = a.toList ++ (b.data.toList.drop p).take k := by
    induction k generalizing p a with
    | zero => simp [Array.extract_loop_zero]
    | succ k ih =>
      have lt : p < b.data.size := by omega
      rw [Array.extract_loop_succ lt,ih _ _ (by omega),List.drop_eq_getElem_cons
        (show p < b.data.toList.length by rw [Array.length_toList];exact lt),
        List.take_succ_cons,Array.toList_push,List.append_assoc,Array.getElem_toList]
      rfl
  rw [toList_eq,toList_eq,ByteArray.data_extract,Array.extract]
  rw [ByteArray.size_data,Nat.min_eq_left h,Nat.sub_eq,Nat.add_sub_cancel_left,aux _ _ _ h]
  rfl

theorem copyRange (dst : LinBuf) (src : RoBytes) (i n : UInt64)
    (hs : i.toNat + n.toNat ≤ src.data.size)
    (hc : dst.data.size + n.toNat ≤ dst.cap.toNat) :
    (dst.copyFromRo src i n).toList = dst.toList ++ (src.toList.drop i.toNat).take n.toNat := by
  simp only [LinBuf.copyFromRo,hs,hc,and_self,ite_true,LinBuf.toList,toList_append,
    extractRange _ _ _ hs,RoBytes.toList]

theorem bits_append (a b : List UInt8) :
    bytesToBits (a++b) = bytesToBits a ++ bytesToBits b := List.flatMap_append

theorem bits_len (xs : List UInt8) : (bytesToBits xs).length = xs.length*8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl,bits_append,List.length_append,ih]
    simp [bytesToBits,Nat.succ_mul,Nat.add_comm]

theorem bits_take (n : Nat) (xs : List UInt8) :
    (bytesToBits xs).take (n*8) = bytesToBits (xs.take n) := by
  by_cases h : n ≤ xs.length
  · have eq := bits_append (xs.take n) (xs.drop n)
    rw [List.take_append_drop] at eq
    rw [eq,List.take_append_of_le_length (by rw [bits_len,List.length_take,Nat.min_eq_left h];exact Nat.le_refl _)]
    rw [List.take_of_length_le (by rw [bits_len,List.length_take,Nat.min_eq_left h];exact Nat.le_refl _)]
  · rw [List.take_of_length_le (Nat.le_of_not_ge h),List.take_of_length_le
      (by rw [bits_len];omega)]

theorem bits_drop (n : Nat) (xs : List UInt8) :
    (bytesToBits xs).drop (n*8) = bytesToBits (xs.drop n) := by
  have eq := bits_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at eq
  apply List.append_cancel_left (as := (bytesToBits xs).take (n*8))
  rw [List.take_append_drop,bits_take]
  exact eq

theorem bits_join (a b : List Bool) :
    bitsToNat (a++b) = bitsToNat a + 2^a.length * bitsToNat b := by
  induction a with
  | nil => simp [bitsToNat]
  | cons x xs ih =>
    rw [List.cons_append,bitsToNat,ih,List.length_cons,Nat.pow_succ',bitsToNat,
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem bits_digits (n x : Nat) :
    bitsToNat ((List.range n).map x.testBit) = x % 2^n := by
  induction n generalizing x with
  | zero => simp [bitsToNat,Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,bitsToNat]
    have eq : ((List.range n).map (x.testBit ∘ Nat.succ)) =
        ((List.range n).map (x/2).testBit) := by
      apply List.map_congr_left
      intro i _
      exact Nat.testBit_succ ..
    rw [eq,ih,Nat.pow_succ',← modDiv, Nat.testBit_zero]
    have hh : (decide (x%2 = 1)).toNat = x%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide
    rw [hh,← Nat.mod_mul_right_mod x 2 (2^n),Nat.mod_add_div]

theorem one_byte (x : UInt8) : bitsToNat (bytesToBits [x]) = x.toNat := by
  simp only [bytesToBits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    bits_digits,Nat.mod_eq_of_lt x.toNat_lt]

theorem two_bytes (x y : UInt8) :
    bitsToNat (bytesToBits [x,y]) = (leU16 x y).toNat := by
  rw [show [x,y] = [x]++[y] from rfl,bits_append,bits_join,one_byte,one_byte,bits_len,
    leU16_toNat]
  rfl

theorem four_bytes (a b c d : UInt8) :
    bitsToNat (bytesToBits [a,b,c,d]) = (leU32 a b c d).toNat := by
  rw [show [a,b,c,d] = [a,b]++[c,d] from rfl,bits_append,bits_join,two_bytes,two_bytes,
    bits_len,leU32,join32_toNat]
  rfl

theorem eight_bytes (a b c d e f g h : UInt8) :
    bitsToNat (bytesToBits [a,b,c,d,e,f,g,h]) = (leU64 a b c d e f g h).toNat := by
  rw [show [a,b,c,d,e,f,g,h] = [a,b,c,d]++[e,f,g,h] from rfl,bits_append,bits_join,
    four_bytes,four_bytes,bits_len,leU64,join64_toNat]
  rfl

theorem byte_drop_at {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (k : UInt64) (n : Nat) (he : k.toNat = n) (h : p.toNat+n < src.data.size) :
    src.toList.drop (p.toNat+n) =
      src.getByte (p+k) :: src.toList.drop (p.toNat+n+1) := by
  subst n
  have e : (p+k).toNat = p.toNat + k.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  rw [← e,byte_drop src _ (by omega)]

theorem bytes2_at {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (h : p.toNat+2 ≤ src.data.size) :
    src.toList.drop p.toNat = src.getByte p :: src.getByte (p+1) :: src.toList.drop (p.toNat+2) := by
  rw [byte_drop src p (by omega),byte_drop_at (p := p) hs 1 1 rfl (by exact h)]

theorem bytes4_at {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (h : p.toNat+4 ≤ src.data.size) :
    src.toList.drop p.toNat = src.getByte p :: src.getByte (p+1) :: src.getByte (p+2) ::
      src.getByte (p+3) :: src.toList.drop (p.toNat+4) := by
  rw [bytes2_at hs (by omega),byte_drop_at (p := p) hs 2 2 rfl (show p.toNat+2 < _ by omega)]
  change _ :: _ :: _ :: src.toList.drop (p.toNat+3) = _
  rw [byte_drop_at (p := p) hs 3 3 rfl h]

theorem load8 {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (h : p.toNat+8 ≤ src.data.size) :
    bitsToNat ((bytesToBits (src.toList.drop p.toNat)).take 64) = (src.readU64LE p).toNat := by
  rw [show 64 = 8*8 from rfl,bits_take,bytes4_at hs (by omega),
    byte_drop_at (p := p) hs 4 4 rfl (show p.toNat+4 < _ by omega)]
  rw [byte_drop_at (p := p) hs 5 5 rfl (by omega),byte_drop_at (p := p) hs 6 6 rfl (by omega),byte_drop_at (p := p) hs 7 7 rfl h,
    RoBytes.readU64LE_eq_of_le _ _ hs h]
  exact eight_bytes ..

theorem bits_bound (bs : List Bool) : bitsToNat bs < 2^bs.length := by
  have h := bitsToNat_take bs.length bs
  rw [List.take_length] at h
  exact (Nat.mod_eq_iff_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))).mp h.symm

theorem ReaderOK.length {src s bs} (h : ReaderOK src s bs) :
    bs.length = s.count.toNat + (src.data.size - s.pos.toNat)*8 := by
  have hh := congrArg List.length h.tail
  simp only [bits_len,List.length_drop,RoBytes.toList,toList_size] at hh
  have := h.available
  omega

theorem or_merge (x y k : Nat) (hx : x < 2^k) :
    x ||| (2^k * y) = x + 2^k*y := by
  rw [← Nat.mod_add_div (x ||| (2^k*y)) (2^k), Nat.or_mod_two_pow,Nat.or_div_two_pow,
    Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.pow_pos
      (by decide)),Nat.or_zero,Nat.zero_or]

theorem merge_value (x word c : UInt64) (n : Nat) (hc : c.toNat < 64)
    (hn : c.toNat+n ≤ 64) (hx : x.toNat < 2^c.toNat) :
    (x ||| (word <<< c)).toNat % 2^(c.toNat+n) = x.toNat + 2^c.toNat*(word.toNat % 2^n) := by
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt hc,Nat.shiftLeft_eq,
    Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))),
    Nat.pow_add,Nat.mul_comm word.toNat,Nat.mul_mod_mul_left,or_merge _ _ _ hx]

theorem ReaderOK.extend {src s bs} (h : ReaderOK src s bs)
    {t : BitReader} {n : Nat} (hn : s.pos.toNat+n ≤ src.data.size)
    (hc : s.count.toNat < 64) (ht : t.count.toNat = s.count.toNat + n*8)
    (ht' : t.count.toNat ≤ 64) (hp : t.pos.toNat = s.pos.toNat+n)
    (word : UInt64)
    (hv : bitsToNat ((bytesToBits (src.toList.drop s.pos.toNat)).take (n*8)) =
      word.toNat % 2^(n*8))
    (hw : t.buf.toNat = (s.buf ||| (word <<< s.count)).toNat % 2^t.count.toNat) :
    ReaderOK src t bs := by
  have ha := h.available
  have hs := h.length
  have he : (bs.take s.count.toNat).length = s.count.toNat := by
    rw [List.length_take,Nat.min_eq_left ha]
  have hx := bits_bound (bs.take s.count.toNat)
  rw [he,h.front] at hx
  refine ⟨h.size,by omega,ht',by omega,?_,h.bound,h.suffix,?_⟩
  · rw [hw,ht,takeSum,bits_join,he,h.front,h.tail,hv,merge_value _ _ _ _ hc (by omega) hx]
  · rw [ht,← List.drop_drop,h.tail,bits_drop,List.drop_drop,hp]

theorem ReaderOK.tailBytes {src s bs} (h : ReaderOK src s bs) {n : UInt64}
    (hn : s.pos.toNat+n.toNat ≤ src.data.size) :
    ReaderOK src (BitReader.tailBytes src s n) bs := by
  rw [BitReader.tailBytes]
  split
  · exact h
  rename_i nz
  split
  · exact h
  rename_i lt
  have hc : s.count.toNat < 15 := UInt64.not_le.mp lt
  have sz := h.size
  have en := pred64_nat nz
  have hp : (s.pos+1).toNat = s.pos.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  have he : (s.count+8).toNat = s.count.toNat+8 := by
    rw [UInt64.toNat_add,show (8:UInt64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply ReaderOK.tailBytes _ (by dsimp;omega)
  apply h.extend (n := 1) (by omega) (by omega) he (by dsimp;omega) hp (src.getByte s.pos).toUInt64
  · rw [bits_take,byte_drop _ _ (by omega),UInt8.toNat_toUInt64,Nat.mod_eq_of_lt
        (src.getByte s.pos).toNat_lt]
    exact one_byte _
  · dsimp only
    rw [he,Nat.mod_eq_of_lt]
    have hx := bits_bound (bs.take s.count.toNat)
    rw [h.front,List.length_take,Nat.min_eq_left h.available] at hx
    rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt (by omega : s.count.toNat < 64),
      Nat.shiftLeft_eq,UInt8.toNat_toUInt64,Nat.mul_comm]
    have hb := (src.getByte s.pos).toNat_lt
    have hm : 2^s.count.toNat * (src.getByte s.pos).toNat < 2^(s.count.toNat+8) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide))
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))),
        or_merge _ _ _ hx,Nat.pow_add,Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem masked (w c : UInt64) (hc : c.toNat < 64) :
    (w &&& ((1 <<< c)-1)).toNat = w.toNat % 2^c.toNat := by
  have he : (1 <<< c : UInt64).toNat = 2^c.toNat := by
    rw [UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt hc,Nat.shiftLeft_eq,UInt64.toNat_one,
      Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hc)]
  have hp : (1 : UInt64) ≤ 1 <<< c := by
    rw [UInt64.le_iff_toNat_le,he]; exact Nat.pow_pos (by decide)
  rw [UInt64.toNat_and,UInt64.toNat_sub_of_le _ _ hp,he,UInt64.toNat_one,
    lowMask]

theorem ReaderOK.refill {src s bs} (h : ReaderOK src s bs) :
    ReaderOK src (s.refill src) bs := by
  have sp := h.pos
  have sz := h.size
  have hp : s.pos ≤ src.len := by
    rw [UInt64.le_iff_toNat_le,roLen sz]; exact sp
  have left := UInt64.toNat_sub_of_le _ _ hp
  rw [roLen sz] at left
  unfold BitReader.refill
  split
  · exact h
  rename_i lt
  have hc : s.count.toNat < 15 := UInt64.not_le.mp lt
  dsimp only
  split
  · exact h.tailBytes (by omega)
  rename_i hw
  have hw' : 8 ≤ (src.len-s.pos).toNat := UInt64.not_lt.mp hw
  let n := (64-s.count) >>> 3
  have en : n.toNat = (64-s.count.toNat)/8 := by
    rw [show n = (64-s.count) >>> 3 from rfl,UInt64.toNat_shiftRight,
      UInt64.toNat_sub_of_le _ _ (by exact (show s.count.toNat ≤ 64 by omega)),Nat.shiftRight_eq_div_pow]
    rfl
  have ep : (s.pos+n).toNat = s.pos.toNat+n.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have ec : (s.count+8*n).toNat = s.count.toNat+n.toNat*8 := by
    rw [UInt64.toNat_add,UInt64.toNat_mul,show (8:UInt64).toNat = 8 by rfl,
      Nat.mod_eq_of_lt (by omega : 8*n.toNat < 2^64),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  apply h.extend (n := n.toNat) (by omega) (by omega) ec (ec ▸ (by omega :
      s.count.toNat + n.toNat * 8 ≤ 64)) ep (src.readU64LE s.pos)
  · rw [← load8 h.size (by omega),← bitsToNat_take,List.take_take,Nat.min_eq_left (by omega)]
  · dsimp only
    split
    · rename_i eq
      rw [eq,show (64:UInt64).toNat = 64 by rfl,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    · rename_i ne
      apply masked
      change s.count+8*n ≠ 64 at ne
      have hh : (s.count+8*n).toNat ≠ 64 := fun e => ne (UInt64.toNat_inj.mp e)
      change (s.count+8*n).toNat < 64
      omega

theorem ReaderOK.low {src s bs} (h : ReaderOK src s bs) {n : Nat}
    (hn : n ≤ s.count.toNat) : bitsToNat (bs.take n) = s.buf.toNat % 2^n := by
  rw [← h.front,← bitsToNat_take,List.take_take,Nat.min_eq_left hn]

theorem bits_div (bs : List Bool) (n : Nat) (hn : n ≤ bs.length) :
    bitsToNat bs / 2^n = bitsToNat (bs.drop n) := by
  have eq := bits_join (bs.take n) (bs.drop n)
  have he : (bs.take n).length = n := by rw [List.length_take,Nat.min_eq_left hn]
  have lt := bits_bound (bs.take n)
  rw [he] at lt
  rw [List.take_append_drop,he] at eq
  rw [eq,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt lt,Nat.zero_add]

theorem ReaderOK.pop {src s bs} (h : ReaderOK src s bs) {n : UInt64}
    (hn : n ≤ s.count) (hn' : n.toNat < 64) :
    ReaderOK src (s.pop n) (bs.drop n.toNat) := by
  have sub := UInt64.toNat_sub_of_le _ _ hn
  have le := UInt64.le_iff_toNat_le.mp hn
  have ha := h.available
  have hc := h.count
  have hb := h.bound
  refine ⟨h.size,h.pos,by dsimp [BitReader.pop];omega,?_,?_,?_,?_,?_⟩
  · simp only [BitReader.pop,List.length_drop]; omega
  · simp only [BitReader.pop,sub,UInt64.toNat_shiftRight,Nat.mod_eq_of_lt hn',
      Nat.shiftRight_eq_div_pow,← h.front]
    rw [bits_div _ _ (by rw [List.length_take];omega),dropFront]
  · rw [List.length_drop]; omega
  · rw [List.length_drop]
    conv => lhs; rw [h.suffix,List.drop_drop]
    congr 1; omega
  · simp only [BitReader.pop,sub,List.drop_drop,Nat.add_sub_of_le le,h.tail]

theorem take_ok (bs : List Bool) (n : Nat) (hn : n ≤ bs.length) :
    takeBits n bs = some (bitsToNat (bs.take n),bs.drop n) := by
  simp [takeBits,guard,List.length_take,Nat.min_eq_left hn]

theorem ReaderOK.field {src s bs t n base v} (h : ReaderOK src s bs)
    (e : s.field src n base = some (v,t)) (hn : n.toNat ≤ 15) (hb : base.toNat ≤ 32768) :
    ReaderOK src t (bs.drop n.toNat) ∧ n.toNat ≤ bs.length ∧
    v.toNat = base.toNat + bitsToNat (bs.take n.toNat) ∧
    v.toNat < base.toNat + 2^n.toNat := by
  simp only [BitReader.field] at e
  split at e
  · rename_i le
    cases e
    have r := h.refill
    have hl := UInt64.le_iff_toNat_le.mp le
    have ha := Nat.le_trans hl r.available
    have k := bits_bound (bs.take n.toNat)
    rw [List.length_take,Nat.min_eq_left ha] at k
    have sz := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    rw [UInt64.toNat_add,masked _ _ (by omega),← r.low hl,Nat.mod_eq_of_lt (by omega)]
    exact ⟨r.pop le (by omega),ha,rfl,by omega⟩
  · contradiction

theorem field_extra {src s bs t n base v} (h : ReaderOK src s bs)
    (e : s.field src n base = some (v,t)) (hn : n.toNat ≤ 15) (hb : base.toNat ≤ 32768) :
    LambekZip.readExtra base.toNat n.toNat bs = some (v.toNat,bs.drop n.toNat) ∧
    ReaderOK src t (bs.drop n.toNat) ∧ v.toNat < base.toNat + 2^n.toNat := by
  obtain ⟨r,ha,eq,lt⟩ := h.field e hn hb
  refine ⟨?_,r,lt⟩
  change (takeBits n.toNat bs).bind (fun p => some (base.toNat+p.1,p.2)) = _
  rw [take_ok _ _ ha,Option.bind_some,eq]

theorem field_zero {src s bs t n v} (h : ReaderOK src s bs)
    (e : s.field src n 0 = some (v,t)) (hn : n.toNat ≤ 15) :
    takeBits n.toNat bs = some (v.toNat,bs.drop n.toNat) ∧
    ReaderOK src t (bs.drop n.toNat) ∧ v.toNat < 2^n.toNat := by
  obtain ⟨r,ha,eq,lt⟩ := h.field e hn (by decide)
  rw [UInt64.toNat_zero,Nat.zero_add] at eq lt
  exact ⟨by rw [take_ok _ _ ha,eq],r,lt⟩

theorem symbol_ok {src s bs t tbl tbl' xs v} {base : UInt64} (h : ReaderOK src s bs)
    (rep : CodeValid tbl base.toNat xs) (e : s.symbol src tbl base = some (tbl',v,t)) :
    tbl' = tbl ∧ ∃ rest, readSymbol (HuffEnc.canonical xs) bs = some (v.toNat,rest) ∧
      ReaderOK src t rest ∧ rest.length < bs.length := by
  have r := h.refill
  let u := s.refill src
  have search := StepProof.search_ok rep u.buf u.count 1 (by decide)
  change (codeFindInto tbl base u.buf u.count).1 = tbl ∧
    StepProof.Search xs u.buf.toNat u.count.toNat 1 (codeFindInto tbl base u.buf u.count).2 at search
  simp only [BitReader.symbol] at e
  unfold u at search
  generalize codeFindInto tbl base (s.refill src).buf (s.refill src).count = pair at e search
  obtain ⟨z,x⟩ := pair
  dsimp only at search e
  obtain ⟨rfl,miss|⟨c,hit,eq⟩⟩ := search
  · rw [miss.1,ite_eq_left (by rfl)] at e; cases e
  split at e
  · cases e
  cases e
  obtain ⟨p,m,b,_⟩ := StepProof.interval rep hit.mem
  have val : x.toNat = c.sym*256 + c.len := by
    simp only [eq,packFound,UInt64.toNat_add,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat',
      UInt64.reduceToNat,Nat.shiftLeft_eq,Nat.reduceMod,Nat.reducePow]
    omega
  have width : (foundWidth x).toNat = c.len := by
    rw [foundWidth,UInt64.toNat_mod,val];change _ % 256 = _;omega
  have sym : (foundSym x).toNat = c.sym := by
    rw [foundSym,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,val];change _ / 256 = _;omega
  have le := hit.avail
  have ha := Nat.le_trans le r.available
  have dec := decodeSymbolSpec_hit (bits := bs) (built_prefixFree rep.built) hit.mem ha
    ((r.low le).trans hit.low)
  have pop := r.pop (n := foundWidth x) (by rw [UInt64.le_iff_toNat_le,width];exact le) (by omega)
  rw [width] at pop
  refine ⟨rfl,_,?_,pop,by rw [List.length_drop];omega⟩
  simp only [readSymbol,dec,Option.bind_eq_bind,Option.bind,pure,sym]

theorem fitsInput_sound {src : RoBytes} (h : fitsInput src = true) : src.data.size < 2^64 := by
  unfold fitsInput at h
  have he := congrArg UInt64.toNat (of_decide_eq_true h)
  simp only [RoBytes.len,RoBytes.slice,ByteArray.size_extract,UInt64.toNat_ofNat',
    UInt64.toNat_one,UInt64.toNat_zero] at he
  omega

theorem toBytes_list (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  rw [toList_eq]
  exact Array.toList_inj.mp List.toList_data_toByteArray

theorem ReaderOK.aligned {src s bs} (h : ReaderOK src s bs) :
    let pos := src.data.size*8-bs.length
    s.used.toNat ≤ src.data.size ∧
    alignToByte pos / 8 = s.used.toNat ∧
    bs.drop (alignToByte pos-pos) = bytesToBits (src.toList.drop s.used.toNat) := by
  have ht := h.bound
  have hp := h.pos
  have hl := h.length
  have hu : s.used.toNat = s.pos.toNat - s.count.toNat/8 := by
    have eq : (s.count >>> 3).toNat = s.count.toNat/8 := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow];rfl
    rw [BitReader.used,UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,eq];omega),eq]
  dsimp only [alignToByte]
  refine ⟨by omega,by omega,?_⟩
  -- Byte alignment requires the buffered prefix to be a suffix of the source.
  rw [h.suffix]
  have he := congrArg List.length h.suffix
  rw [← he,List.drop_drop,← bits_drop]
  congr 1; omega

theorem read_stored {xs : List UInt8} {n : Nat} (h : n ≤ xs.length)
    (rev : List UInt8) :
    LambekZip.readStoredBytes n rev (bytesToBits xs) =
      some (rev.reverse ++ xs.take n,bytesToBits (xs.drop n)) := by
  induction n generalizing xs rev with
  | zero => simp only [List.take_zero,List.append_nil,List.drop_zero]; rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have he : takeBits 8 (bytesToBits (x::xs)) = some (x.toNat,bytesToBits xs) := by
        rw [take_ok _ _ (by rw [bits_len,List.length_cons];omega),show 8 = 1*8 from rfl,
          bits_take,bits_drop,List.take_succ_cons,List.take_zero,one_byte]; rfl
      change (takeBits 8 (bytesToBits (x::xs))).bind (fun p =>
        LambekZip.readStoredBytes n (UInt8.ofNat p.1 :: rev) p.2) = _
      rw [he,Option.bind_some]
      dsimp only
      rw [UInt8.ofNat_toNat,ih (Nat.le_of_succ_le_succ h)]
      simp

theorem read16_spec {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (h : p.toNat+2 ≤ src.data.size) :
    takeBits 16 (bytesToBits (src.toList.drop p.toNat)) =
      some ((src.readU16LE p).toNat,bytesToBits (src.toList.drop (p.toNat+2))) := by
  rw [take_ok _ _ (by rw [bits_len,List.length_drop,RoBytes.toList,toList_size];omega),
    show 16 = 2*8 from rfl,bits_take,bits_drop,List.drop_drop,bytes2_at hs h,
    RoBytes.readU16LE_eq_of_le _ _ hs h]
  exact congrArg (fun x => some (x,bytesToBits (src.toList.drop (p.toNat+2)))) (two_bytes ..)

theorem byteReader {src : RoBytes} (hs : src.data.size < 2^64)
    {p : UInt64} (hp : p.toNat ≤ src.data.size) :
    ReaderOK src ⟨0,0,p⟩ (bytesToBits (src.toList.drop p.toNat)) := by
  refine ⟨hs,hp,by exact Nat.zero_le _,Nat.zero_le _,rfl,?_,?_,rfl⟩
  · rw [bits_len,List.length_drop,RoBytes.toList,toList_size];omega
  · rw [bits_len,List.length_drop,← bits_drop]
    have he : src.toList.length = src.data.size := toList_size _
    congr 1; omega

-- A gzip member starts with empty history while earlier members stay in
-- the same allocation. Only the suffix is visible to the DEFLATE spec.
def chunk (pre : List UInt8) (b : LinBuf) := b.toList.drop pre.length

structure History (pre : List UInt8) (b : LinBuf) : Prop where
  wf : b.Wf
  split : b.toList = pre ++ chunk pre b

theorem history_of_eq {pre : List UInt8} {b : LinBuf} {xs : List UInt8} (wf : b.Wf)
    (h : b.toList = pre ++ xs) : chunk pre b = xs ∧ History pre b := by
  have e : chunk pre b = xs := by rw [chunk,h,List.drop_left]
  exact ⟨e,wf,by rw [e,h]⟩

theorem History.append {pre a b xs} (h : History pre a) (wf : LinBuf.Wf b)
    (eq : b.toList = a.toList ++ xs) :
    chunk pre b = chunk pre a ++ xs ∧ History pre b :=
  history_of_eq wf (by rw [eq,h.split,List.append_assoc])

theorem extend_append (pre xs : List UInt8) (d n : Nat) (hd : d ≤ xs.length) :
    LambekStd.lz77ExtendList (pre ++ xs) d n = pre ++ LambekStd.lz77ExtendList xs d n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [LambekStd.lz77ExtendList,LambekStd.lz77ExtendList,List.length_append,
      List.getElem?_append_right (by omega),show pre.length+xs.length-d-pre.length = xs.length-d by omega,
      List.append_assoc,ih _ (by rw [List.length_append];omega)]

theorem stored_ok {pre} {src s bs out cap b t} (h : ReaderOK src s bs) (wf : History pre out)
    (e : stored src s out cap = some (b,t)) :
    ∃ rest, LambekZip.storedBlock (src.data.size*8-bs.length) (chunk pre out) bs = some (chunk pre b,rest) ∧
      ReaderOK src t rest ∧ rest.length ≤ bs.length ∧ History pre b := by
  obtain ⟨hp,ha,hd⟩ := h.aligned
  have hs := h.size
  have sub : (src.len-s.used).toNat = src.data.size-s.used.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,roLen hs];exact hp),roLen hs]
  simp only [stored] at e
  split at e
  · contradiction
  rename_i h4
  have hl : 4 ≤ (src.len-s.used).toNat := UInt64.not_lt.mp h4
  split at e
  · contradiction
  rename_i hk
  split at e
  · contradiction
  rename_i dst hr
  cases e
  let p := s.used
  let n := (src.readU16LE p).toUInt64
  have he2 : (p+2).toNat = p.toNat+2 := by
    rw [UInt64.toNat_add,show (2:UInt64).toNat = 2 from rfl,Nat.mod_eq_of_lt (by unfold p;omega)]
  have he4 : (p+4).toNat = p.toNat+4 := by
    rw [UInt64.toNat_add,show (4:UInt64).toNat = 4 from rfl,Nat.mod_eq_of_lt (by unfold p;omega)]
  have he : p.toNat+4 ≤ src.data.size := by unfold p;omega
  have hxor : src.readU16LE p ^^^ src.readU16LE (p+2) = 65535 :=
    Decidable.not_not.mp fun ne => hk (by simp [p] at ne; simp [ne])
  have le : n ≤ src.len-(p+4) := UInt64.not_lt.mp fun lt => hk (by
    simp only [Bool.or_eq_true,decide_eq_true_eq]; exact .inl (.inr lt))
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _
    (by rw [UInt64.le_iff_toNat_le,he4,roLen hs];exact he),he4,roLen hs] at le
  have he' : (p+4+n).toNat = p.toNat+4+n.toNat := by
    rw [UInt64.toNat_add,he4,Nat.mod_eq_of_lt (by omega)]
  have hc : dst.data.size+n.toNat ≤ dst.cap.toNat := by
    rw [LinBuf.reserve_data hr];exact (LinBuf.reserve_spec hr).2
  have copy := copyRange dst src (p+4) n (by omega) hc
  rw [LinBuf.reserve_toList hr,he4] at copy
  obtain ⟨app,wh⟩ := wf.append (LinBuf.copyFromRo_wf (LinBuf.reserve_wf hr) ..) copy
  refine ⟨bytesToBits (src.toList.drop (p+4+n).toNat),?_,byteReader (p := p+4+n) hs (by omega),?_,wh⟩
  · have t1 := read16_spec (p := p) hs (by omega)
    have t2 := read16_spec (p := p+2) hs (by omega)
    rw [he2] at t2
    have chk := congrArg UInt16.toNat hxor
    rw [UInt16.toNat_xor] at chk
    have nk : n.toNat = (src.readU16LE p).toNat := UInt16.toNat_toUInt64 _
    have rr := read_stored (xs := src.toList.drop (p.toNat+4)) (n := n.toNat)
      (by rw [List.length_drop,RoBytes.toList,toList_size];omega) []
    rw [nk] at rr
    change _ = some (chunk pre (dst.copyFromRo src (p+4) n),_)
    rw [app,he',nk]
    unfold LambekZip.storedBlock
    change takeBits 16 (bytesToBits (src.toList.drop s.used.toNat)) = _ at t1
    simp only [hd,t1,Option.bind_eq_bind,Option.bind,t2,guard,chk,
      rr,List.reverse_nil,List.nil_append,List.drop_drop]
    rfl
  · have hh := congrArg List.length hd
    rw [List.length_drop,bits_len,List.length_drop,RoBytes.toList,toList_size] at hh
    rw [bits_len,List.length_drop,RoBytes.toList,toList_size,he']
    unfold p; omega

theorem literal_ok {out b : LinBuf} {sym cap : UInt64} (wf : out.Wf)
    (h : literal out sym cap = some b) :
    b.toList = out.toList ++ [UInt8.ofNat sym.toNat] ∧ b.Wf := by
  have he : sym.toUInt8 = UInt8.ofNat sym.toNat := by
    apply UInt8.toNat_inj.mp; rw [UInt64.toNat_toUInt8,UInt8.toNat_ofNat']
  unfold literal at h
  split at h
  · contradiction
  split at h
  · rename_i le
    cases h
    rw [LinBuf.push_toList _ _ (by rw [← LinBuf.len_toNat wf]; exact le),he]
    exact ⟨rfl,LinBuf.push_wf wf _⟩
  split at h
  · contradiction
  rename_i a ha
  cases h
  have lt : a.data.size < a.cap.toNat := by rw [LinBuf.reserve_data ha];exact (LinBuf.reserve_spec ha).2
  rw [LinBuf.push_toList _ _ lt,LinBuf.reserve_toList ha,he]
  exact ⟨rfl,LinBuf.push_wf (LinBuf.reserve_wf ha) _⟩

theorem copy_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {out b : LinBuf} {d n window cap : UInt64} (wf : History pre out)
    (h : copyMatch out d n window cap start = some b) :
    d.toNat ≤ window.toNat ∧
    LambekZip.lz77ExtendList (chunk pre out) d.toNat n.toNat = some (chunk pre b) ∧ History pre b := by
  unfold copyMatch at h
  split at h
  · contradiction
  rename_i checks
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at checks
  obtain ⟨⟨⟨nz,le⟩,bound⟩,_⟩ := checks
  have hd : 0 < d.toNat := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp eq)
  have sz := congrArg List.length wf.split
  rw [List.length_append,LinBuf.toList,toList_size] at sz
  have hl := UInt64.le_iff_toNat_le.mp bound
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,LinBuf.len_toNat wf.wf,base];omega),
    LinBuf.len_toNat wf.wf,base] at hl
  have dist : d.toNat ≤ (chunk pre out).length := by omega
  split at h
  · contradiction
  rename_i a ha
  cases h
  have eq := LinBuf.extendWithin_toList a d n hd (by rw [LinBuf.reserve_data ha];omega)
    (by rw [LinBuf.reserve_data ha];exact (LinBuf.reserve_spec ha).2)
  rw [LinBuf.reserve_toList ha,wf.split,extend_append _ _ _ _ dist] at eq
  obtain ⟨app,wh⟩ := history_of_eq (LinBuf.extendWithin_wf (LinBuf.reserve_wf ha) ..) eq
  refine ⟨le,?_,wh⟩
  rw [app]
  exact LambekStd.lz77ExtendList_eq_some _ lz77ExtendList_zero lz77ExtendList_succ _ ⟨hd,dist⟩

theorem compressed_step (l d : CanonicalTable) (w k : Nat) (out : List UInt8)
    (bs : List Bool) :
    LambekZip.compressedBlock l d w (k+1) out bs = (do
      let (sym,bs) ← LambekZip.readSymbol l bs
      if sym = 256 then return (out,bs)
      if sym < 256 then LambekZip.compressedBlock l d w k (out ++ [UInt8.ofNat sym]) bs
      else
        let (out,rest) ← LambekZip.readMatch d sym w bs out
        LambekZip.compressedBlock l d w k out rest) := by rfl

-- Low bits of a loaded window agree with every prefix up to n bits.
structure WindowOK (bits : UInt64) (bs : List Bool) (n : Nat) : Prop where
  avail : n ≤ bs.length
  low : ∀ i, i ≤ n → bitsToNat (bs.take i) = bits.toNat % 2^i

theorem WindowOK.shift {bits bs n} (h : WindowOK bits bs n) (k : UInt64)
    (hk : k.toNat ≤ n) (lt : k.toNat < 64) :
    WindowOK (bits >>> k) (bs.drop k.toNat) (n-k.toNat) := by
  have := h.avail
  refine ⟨by rw [List.length_drop];omega,fun i hi => ?_⟩
  have e := h.low (k.toNat+i) (by omega)
  rw [Nat.pow_add] at e
  rw [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt lt,Nat.shiftRight_eq_div_pow,
    ← modDiv,← e,bits_div _ _ (by rw [List.length_take];omega),
    dropFront,Nat.add_sub_cancel_left]

def suffixBits (src : RoBytes) (i : UInt64) := (bytesToBits src.toList).drop i.toNat

theorem bitParts (i : UInt64) :
    (i >>> 3).toNat = i.toNat / 8 ∧ (i &&& 7).toNat = i.toNat % 8 := by
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_and]
  exact ⟨rfl,lowMask _ 3⟩

theorem suffixParts (src : RoBytes) (i : UInt64) :
    suffixBits src i = (bytesToBits (src.toList.drop (i >>> 3).toNat)).drop (i &&& 7).toNat := by
  rw [suffixBits,← bits_drop,List.drop_drop,(bitParts i).1,(bitParts i).2]
  congr 1;omega

theorem resume_ok {src : RoBytes} {i : UInt64} (hs : src.data.size < 2^64)
    (hi : i.toNat ≤ src.data.size*8) :
    ReaderOK src (resumeReader src i) (suffixBits src i) := by
  have ⟨ep,ek⟩ := bitParts i
  have hr := byteReader (p := i >>> 3) hs (by omega)
  rw [suffixParts]
  simp only [resumeReader]
  split
  · rename_i eq;rw [eq,UInt64.toNat_zero,List.drop_zero];exact hr
  rename_i nz
  have ne : (i &&& 7).toNat ≠ 0 := fun eq => nz (UInt64.toNat_inj.mp eq)
  have t := hr.tailBytes (n := 1) (by dsimp only; rw [UInt64.toNat_one];omega)
  apply t.pop _ (by omega)
  rw [BitReader.tailBytes,ite_eq_right (by decide : (1:UInt64) ≠ 0),
    ite_eq_right (by decide : ¬(15:UInt64) ≤ 0),BitReader.tailBytes,
    ite_eq_left (by decide : (1:UInt64)-1 = 0)]
  change (i &&& 7).toNat ≤ 8
  omega

theorem grow_spec {out b : LinBuf} {cap : UInt64} (h : growOutput out cap = some b) :
    b.data = out.data ∧ 336 ≤ b.spare ∧ (out.Wf → b.Wf) := by
  simp only [growOutput] at h
  split at h
  · split at h
    · contradiction
    rename_i a ha
    split at h
    · cases h
    cases h
    exact ⟨LinBuf.reserve_data ha,UInt64.not_lt.mp (by assumption),fun _ => LinBuf.reserve_wf ha⟩
  · cases h
    exact ⟨rfl,UInt64.not_lt.mp (by assumption),id⟩

theorem spare_room {a : LinBuf} (wa : a.Wf) (ok : 336 ≤ a.spare) :
    a.data.size + 336 ≤ a.cap.toNat := by
  have le : 336 ≤ a.spare.toNat := ok
  rw [LinBuf.spare_toNat wa] at le
  omega

theorem grow_ok {out b : LinBuf} {cap : UInt64} (wf : out.Wf)
    (h : growOutput out cap = some b) :
    b.Wf ∧ b.toList = out.toList ∧ b.data.size+336 ≤ b.cap.toNat := by
  obtain ⟨eq,room,w⟩ := grow_spec h
  exact ⟨w wf,by rw [LinBuf.toList,eq];rfl,spare_room (w wf) room⟩

@[inline] def fastBitPos (inPos bitsleft : UInt64) : UInt64 :=
  inPos * 8 - bitsleft

@[inline] def refillFast (src : RoBytes) (inPos bitbuf bitsleft : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  (inPos + ((7 : UInt64) - (bitsleft >>> 3)), bitbuf ||| (src.readU64LE inPos <<< bitsleft),
    bitsleft ||| 56)

theorem order_valid : ∀ i : Fin 19,
    codeLenOrder[i.val]? = some (((RoBytes.ofByteArray orderBytes).getByte (.ofNat i.val)).toNat) :=
  by decide +kernel

theorem update_widths {a xs} (h : Widths a 0 xs) (sz : xs.length ≤ a.data.size)
    (i : UInt64) (v : UInt16) :
    Widths (a.set i v) 0 (xs.set i.toNat v.toNat) := by
  refine ⟨by rw [List.length_set];exact h.1,fun j hj => ?_⟩
  rw [List.length_set] at hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases eq : i.toNat = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left hj,Nat.zero_add,UInt64.ofNat_toNat,
      LinU16Buf.get_set_same _ _ _ (by omega)]
    rfl
  · have ne : i ≠ UInt64.ofNat (0+j) := by
      intro hi
      have hh := congrArg UInt64.toNat hi
      have := h.1
      rw [UInt64.toNat_ofNat_of_lt' (by change 0+j < 2^64;omega)] at hh
      omega
    rw [ite_eq_right eq,LinU16Buf.get_set_ne _ _ _ _ ne]
    exact h.2 j hj

theorem readWidths_ok {src s bs t a b i n xs}
    (h : ReaderOK src s bs) (hv : Widths a 0 xs) (sz : xs.length ≤ a.data.size)
    (e : readWidths src s a i n = some (b,t)) (hn : i.toNat + n.toNat ≤ 19) :
    ∃ ys rest, LambekZip.readCodeLengths ((codeLenOrder.drop i.toNat).take n.toNat) xs bs =
        some (ys,rest) ∧ Widths b 0 ys ∧ ys.length = xs.length ∧ b.data.size = a.data.size ∧
        ReaderOK src t rest ∧ rest.length ≤ bs.length := by
  rw [readWidths] at e
  split at e
  · rename_i hz
    subst n
    cases e
    exact ⟨xs,bs,rfl,hv,rfl,rfl,h,Nat.le_refl _⟩
  rename_i nz
  have en := pred64_nat nz
  have ei : (i+1).toNat = i.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  split at e
  · contradiction
  rename_i value u field
  obtain ⟨he,r,lt⟩ := field_zero h field (by decide)
  have he' : value.toUInt16.toNat = value.toNat := by
    change value.toNat < 8 at lt
    rw [UInt64.toNat_toUInt16,Nat.mod_eq_of_lt (by omega)]
  let j := ((RoBytes.ofByteArray orderBytes).getByte i).toUInt64
  have hj : codeLenOrder[i.toNat]? = some j.toNat := by
    have hh := order_valid ⟨i.toNat,by omega⟩
    simp only [UInt64.ofNat_toNat] at hh
    unfold j; rw [UInt8.toNat_toUInt64];exact hh
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨ys,rest,dec,v,sz',szb,r',le⟩ := readWidths_ok r (update_widths hv sz j value.toUInt16)
    (by simpa only [List.length_set,LinU16Buf.set,Array.size_setIfInBounds] using sz) e (by omega)
  rw [ei,he'] at dec
  refine ⟨ys,rest,?_,v,by simpa only [List.length_set] using sz',by simpa [LinU16Buf.set] using szb,r',by rw [List.length_drop] at le;omega⟩
  rw [List.drop_eq_getElem_cons hi,eq,← en,List.take_succ_cons]
  change (takeBits 3 bs).bind (fun p => LambekZip.readCodeLengths _ (xs.set j.toNat p.1) p.2) = _
  change takeBits 3 bs = _ at he
  rw [he,Option.bind_some]; exact dec
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem runWidth_ok {src s bs t sym v n} {i : UInt64} {prev : UInt16} {rev : List Nat}
    (h : ReaderOK src s bs) (last : rev.head? = if i = 0 then none else some prev.toNat)
    (e : runWidth src s sym i prev = some (v,n,t)) :
    ∃ rest, LambekZip.readRun sym.toNat rev.head? bs = some (v.toNat,n.toNat,rest) ∧
      ReaderOK src t rest ∧ rest.length ≤ bs.length := by
  unfold runWidth at e
  unfold LambekZip.readRun
  split at e
  · rename_i small
    cases e
    have le : sym.toNat ≤ 15 := small
    refine ⟨bs,?_,h,Nat.le_refl _⟩
    rw [ite_eq_left le,UInt64.toNat_toUInt16,Nat.mod_eq_of_lt (by omega)]
    rfl
  rename_i big
  have gt : ¬ sym.toNat ≤ 15 := big
  rw [ite_eq_right gt]
  split at e
  · rename_i eq
    split at e
    · contradiction
    rename_i ne
    split at e
    · contradiction
    rename_i p hp
    cases p; cases e
    obtain ⟨ex,r,_⟩ := field_extra h hp (by decide) (by decide)
    refine ⟨_,?_,r,by rw [List.length_drop];omega⟩
    change LambekZip.readExtra 3 2 bs = _ at ex
    rw [eq,last,ite_eq_right ne]
    simp only [show (16:UInt64).toNat = 16 by rfl,Option.bind_eq_bind,Option.bind,pure,ex]
  split at e
  · rename_i eq
    split at e
    · contradiction
    rename_i p hp
    cases p; cases e
    obtain ⟨ex,r,_⟩ := field_extra h hp (by decide) (by decide)
    refine ⟨_,?_,r,by rw [List.length_drop];omega⟩
    change LambekZip.readExtra 3 3 bs = _ at ex
    rw [eq]
    simp only [show (17:UInt64).toNat = 17 by rfl,Option.bind_eq_bind,Option.bind,pure,ex]
    rfl
  split at e
  · rename_i eq
    split at e
    · contradiction
    rename_i p hp
    cases p; cases e
    obtain ⟨ex,r,_⟩ := field_extra h hp (by decide) (by decide)
    refine ⟨_,?_,r,by rw [List.length_drop];omega⟩
    change LambekZip.readExtra 11 7 bs = _ at ex
    rw [eq]
    simp only [show (18:UInt64).toNat = 18 by rfl,Option.bind_eq_bind,Option.bind,pure,ex]
    rfl
  · contradiction

theorem expand_step (cs : CanonicalTable) (total fuel : Nat)
    (rev : List Nat) (bs : List Bool) :
    LambekZip.expandLengths cs total (fuel+1) rev bs = (do
      if rev.length = total then return (rev.reverse,bs)
      let (sym,mid) ← LambekZip.readSymbol cs bs
      let (v,n,rest) ← LambekZip.readRun sym rev.head? mid
      guard (rev.length+n ≤ total)
      LambekZip.expandLengths cs total fuel (List.replicate n v ++ rev) rest) := by rfl

theorem unpack_ok {tbl' src s bs t tbl cs a b i n v total fuel} {rev : List Nat}
    (h : ReaderOK src s bs) (rep : CodeValid tbl (0:UInt64).toNat cs)
    (e : unpackWidths src s tbl a i n v = some (b,tbl',t)) (hv : Widths a 0 rev.reverse)
    (sz : total ≤ a.data.size) (small : total < 2^64) (len : i.toNat = rev.length)
    (hn : i.toNat+n.toNat = total) (hf : n.toNat ≤ fuel)
    (last : rev.head? = if i = 0 then none else some v.toNat) :
    ∃ ys rest, LambekZip.expandLengths (HuffEnc.canonical cs) total (fuel+1) rev bs = some (ys,rest) ∧
      Widths b 0 ys ∧ ys.length = total ∧ ReaderOK src t rest ∧ rest.length ≤ bs.length := by
  rw [unpackWidths] at e
  rw [expand_step]
  split at e
  · rename_i hz
    cases e
    rw [hz,UInt64.toNat_zero] at hn
    rw [ite_eq_left (by omega)]
    exact ⟨_,_,rfl,hv,by rw [List.length_reverse];omega,h,Nat.le_refl _⟩
  rename_i nz
  have pos := pred64_nat nz
  rw [ite_eq_right (by omega)]
  split at e
  · contradiction
  rename_i codes sym u he
  obtain ⟨rfl,mid,hd,r,lt⟩ := symbol_ok h rep he
  split at e
  · contradiction
  rename_i value k w hw
  obtain ⟨more,run,r',le⟩ := runWidth_ok r last hw
  split at e
  · contradiction
  rename_i knz
  split at e
  case isFalse => contradiction
  rename_i kle
  have hk := UInt64.le_iff_toNat_le.mp kle
  have hp := pred64_nat knz
  have hi : (i+k).toNat = i.toNat+k.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have he' := UInt64.toNat_sub_of_le _ _ kle
  cases fuel with
  | zero => exfalso;omega
  | succ fuel =>
    let next := List.replicate k.toNat value.toNat ++ rev
    have hl : (i+k).toNat = next.length := by
      simp only [next,List.length_append,List.length_replicate];omega
    have hh : next.head? = if i+k = 0 then none else some value.toNat := by
      have ne : i+k ≠ 0 := fun eq => by rw [eq,UInt64.toNat_zero] at hi;omega
      rw [ite_eq_right ne]
      unfold next
      rw [← hp,List.replicate_succ];rfl
    obtain ⟨v',s'⟩ := widths_fill_range hv i k value (by rw [List.length_reverse,len]) (by omega) (by omega)
    have hv' : Widths (fillLengths a i k value) 0 next.reverse := by
      simpa only [next,List.reverse_append,List.reverse_replicate] using v'
    obtain ⟨ys,rest,dec,widths,len',rt,lrest⟩ :=
      unpack_ok (fuel := fuel) r' rep e hv' (by rw [s'];exact sz) small hl (by omega) (by omega) hh
    refine ⟨ys,rest,?_,widths,len',rt,by omega⟩
    simp only [hd,run,Option.bind_eq_bind,Option.bind,guard,
      ite_eq_left (by omega : rev.length+k.toNat ≤ total),pure]
    exact dec
termination_by n.toNat
decreasing_by omega


def Built (sc : InflateScratch) (ls ds : List Nat) :=
  sc.most.toNat ≤ 12 ∧ StepTablesSound ls ds sc.most.toNat sc.codes sc.totals sc.steps

theorem makeTables_ok {a c l d m nl nd s sc t xs}
    (h : makeTables ⟨a,c,l,d,m,false,by simp⟩ nl nd s = some (sc,t))
    (hv : Widths a 0 xs) (hl : nl.toNat + nd.toNat = xs.length) :
    t = s ∧ (xs.take nl.toNat).getD 256 0 ≠ 0 ∧
    Built sc (xs.take nl.toNat) (xs.drop nl.toNat) := by
  simp only [makeTables] at h
  split at h
  · cases h
  rename_i g
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at g
  obtain ⟨⟨⟨⟨⟨hc,ht⟩,hs⟩,hn⟩,hd⟩,hm⟩ := g
  have sz : 768 ≤ c.data.size := Nat.le_trans hc (Nat.mod_le ..)
  have ts : 5120 ≤ l.data.size := Nat.le_trans ht (Nat.mod_le ..)
  have ss : 5120 ≤ d.data.size := Nat.le_trans hs (Nat.mod_le ..)
  have nl' : nl.toNat ≤ 288 := hn
  have nd' : nd.toNat ≤ 32 := hd
  have size := hv.1
  have vl : Widths a 0 (xs.take nl.toNat) := by
    refine ⟨by rw [List.length_take];omega,fun j hj => ?_⟩
    rw [List.length_take] at hj
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega)]
    exact hv.2 j (by omega)
  have vd : Widths a nl.toNat (xs.drop nl.toNat) := by
    refine ⟨by rw [List.length_drop];omega,fun j hj => ?_⟩
    rw [List.length_drop] at hj
    rw [List.getD_eq_getElem?_getD,List.getElem?_drop]
    simpa only [Nat.zero_add,List.getD_eq_getElem?_getD] using hv.2 (nl.toNat+j) (by omega)
  cases eq : buildStepTables a c l d nl nd m with
  | mk z pair =>
    obtain ⟨codes,totals,steps,ok⟩ := pair
    rw [eq] at h
    dsimp only at h
    split at h
    case isFalse => cases h
    rename_i good
    cases h
    obtain ⟨_,gate,valid⟩ := buildStepTables_sound sz ts ss hm vl vd
      (by rw [List.length_take];omega) (by rw [List.length_drop];omega)
      (by rw [List.length_take];omega) (by rw [List.length_drop];omega) eq
    exact ⟨rfl,by simpa using (gate.mp good).1.2.2,hm,valid good⟩

theorem fixed_ok {s sc sc' t} (e : fixed s sc = some (sc',t)) :
    t = s ∧ Built sc' fixedLitLenLengths fixedDistLengths := by
  suffices t = s ∧ sc'.fixedReady = true by
    obtain ⟨same,ready⟩ := this
    obtain ⟨width,valid⟩ := sc'.fixedSound ready
    exact ⟨same,by unfold Built;rw [width];exact ⟨Nat.le_refl 12,valid⟩⟩
  unfold fixed at e
  split at e
  · cases e;exact ⟨rfl,by assumption⟩
  cases sc
  dsimp only at e
  split at e
  · cases e
  cases e
  exact ⟨rfl,rfl⟩

theorem dynamic_ok {src s bs t sc sc'}
    (h : ReaderOK src s bs) (e : dynamic src s sc = some (sc',t)) :
    ∃ l d rest, dynamicTables bs = some (HuffEnc.canonical l,HuffEnc.canonical d,rest) ∧
      Built sc' l d ∧ ReaderOK src t rest ∧ rest.length ≤ bs.length := by
  obtain ⟨a,c,l,d,m,ready,cache⟩ := sc
  simp only [dynamic] at e
  split at e
  · contradiction
  rename_i nl u he
  obtain ⟨hl,ru,_⟩ := field_extra h he (by decide) (by decide)
  split at e
  · contradiction
  rename_i hhi
  have ll : nl.toNat ≤ 286 := UInt64.not_lt.mp hhi
  split at e
  · contradiction
  rename_i nd v hd
  obtain ⟨dd,rv,dmax⟩ := field_extra ru hd (by decide) (by decide)
  change nd.toNat < 33 at dmax
  split at e
  · contradiction
  rename_i nc w hc
  obtain ⟨cc,rw',cmax⟩ := field_extra rv hc (by decide) (by decide)
  change nc.toNat < 20 at cmax
  split at e
  · contradiction
  rename_i enough
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at enough
  have sz : 320 ≤ a.data.size := Nat.le_trans enough.1 (Nat.mod_le ..)
  have szc : 768 ≤ c.data.size := Nat.le_trans enough.2 (Nat.mod_le ..)
  obtain ⟨va,sa⟩ := widths_fill_range (widths_empty a) 0 19 0 rfl
    (Nat.le_trans (by decide : (0:UInt64).toNat+(19:UInt64).toNat ≤ 320) sz) (by decide)
  rw [List.nil_append] at va
  split at e
  · cases e
  rename_i cl x read
  obtain ⟨ws,mid,readEq,vc,csz,scz,rx,lm⟩ := readWidths_ok rw' va
    (by rw [List.length_replicate,sa];exact Nat.le_trans (by decide : (19:UInt64).toNat ≤ 320) sz)
    read (by rw [UInt64.toNat_zero];omega)
  generalize build : buildCode cl c 0 0 19 true = res at e
  obtain ⟨lens,tbl,ok⟩ := res
  dsimp only at e
  split at e
  · cases e
  rename_i yes
  have good : ok = true := by simpa using yes
  have n19 : (19 : UInt64).toNat = ws.length := by
    rw [csz,List.length_replicate]
  obtain ⟨rfl,_,gate,valid⟩ := buildCode_sound szc ⟨.inl rfl,by rw [← n19];decide⟩ vc n19 build
  have rep := valid good
  have canon := rep.built
  have total : (nl+nd).toNat = nl.toNat+nd.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  split at e
  · contradiction
  rename_i lengths lit y runs
  obtain ⟨ys,rest,expand,vy,ly,ry,lr⟩ :=
    unpack_ok (total := nl.toNat+nd.toNat) (rev := []) (fuel := nl.toNat+nd.toNat)
      rx rep runs (widths_empty _) (by rw [scz,sa];omega) (by omega) rfl
      (by rw [UInt64.toNat_zero];omega) (by omega) rfl
  obtain ⟨rfl,endOk,built⟩ := makeTables_ok e vy ly.symm
  have lc := built.2.lit.built
  have dc := built.2.dist.built
  refine ⟨_,_,rest,?_,built,ry,?_⟩
  · change LambekZip.readExtra 257 5 bs = _ at hl
    change LambekZip.readExtra 1 5 _ = _ at dd
    change LambekZip.readExtra 4 4 _ = _ at cc
    change LambekZip.readCodeLengths (codeLenOrder.take nc.toNat) (List.replicate 19 0) _ = _ at readEq
    have full : kraftSum ws = 2^maxCodeBits := (gate.mp good).2.1 rfl
    simp only [dynamicTables,hl,dd,cc,readEq,guard,ll,full,canon,expand,List.splitAt_eq,
      ite_eq_left endOk,lc,dc,ite_true,Option.bind_eq_bind,Option.bind,pure]
  · simp only [List.length_drop] at lm;omega

-- Termination of the extracted loop uses only the table bounds. They hold
-- for any successful build, even without a specification for the header.
theorem block_tables {kind : UInt64} {src s sc sc' t}
    (e : (if kind = 1 then fixed s sc else dynamic src s sc) = some (sc',t)) :
    ∃ ls ds, Built sc' ls ds := by
  split at e
  · exact ⟨_,_,(fixed_ok e).2⟩
  obtain ⟨a,c,l,d,m,ready,cache⟩ := sc
  simp only [dynamic] at e
  split at e
  · cases e
  rename_i nl u _
  split at e
  · cases e
  split at e
  · cases e
  rename_i nd v _
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  rename_i lens codes x _
  have g : nl.toNat ≤ 288 ∧ nd.toNat ≤ 32 := by
    simp only [makeTables] at e
    split at e
    · cases e
    rename_i ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at ok
    exact ⟨ok.1.1.2,ok.1.2⟩
  let xs := (List.range (nl.toNat+nd.toNat)).map fun i => (lens.get (.ofNat i)).toNat
  have len : nl.toNat+nd.toNat = xs.length := by simp [xs]
  have hw : Widths lens 0 xs := by
    refine ⟨by omega,fun j hj => ?_⟩
    rw [← len] at hj
    simp [xs,List.getD_eq_getElem?_getD,List.getElem?_range hj]
  exact ⟨_,_,(makeTables_ok e hw len).2.2⟩

theorem bitsToNat_testBit (bs : List Bool) (j : Nat) :
    (bitsToNat bs).testBit j = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    cases j with
    | zero =>
      cases b <;> simp [bitsToNat, Nat.testBit_zero]
    | succ j =>
      rw [bitsToNat, Nat.testBit_succ]
      cases b
      · simp [ih]
      · simp only [Bool.toNat_true]
        rw [show (1 : Nat) + 2 * bitsToNat bs = 2 * bitsToNat bs + 1 by omega,
          Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]
        exact ih j

theorem bitsleft_or_56 {c : UInt64} (hc : c.toNat ≤ 63) :
    (c ||| 56).toNat = 56 + c.toNat % 8 ∧
    56 ≤ (c ||| 56).toNat ∧ (c ||| 56).toNat ≤ 63 := by
  have all64 : ∀ x : Fin 64, (x.val ||| 56) = 56 + x.val % 8 := by decide
  have eq : (c.toNat ||| 56) = 56 + c.toNat % 8 := all64 ⟨c.toNat, by omega⟩
  rw [UInt64.toNat_or, show (56 : UInt64).toNat = 56 from rfl, eq]
  exact ⟨rfl, by omega, by omega⟩

theorem readU64LE_testBit {src : RoBytes} {p : UInt64}
    (hs : src.data.size * 8 < 2^64) (hp : p.toNat + 8 ≤ src.data.size)
    {j : Nat} (hj : j < 64) :
    (src.readU64LE p).toNat.testBit j = (suffixBits src (p * 8)).getD j false := by
  have small : src.data.size < 2^64 := by omega
  have h8 := load8 small hp
  rw [← h8, bitsToNat_testBit]
  have ep : (p * 8).toNat = p.toNat * 8 := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [suffixBits, ep, bits_drop]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj]

structure FastReaderOK (src : RoBytes) (inPos bitbuf bitsleft : UInt64) : Prop where
  size : src.data.size * 8 < 2^64
  inBound : inPos.toNat ≤ src.data.size
  cntLe : bitsleft.toNat ≤ 63
  geCnt : bitsleft.toNat ≤ inPos.toNat * 8
  low : ∀ j, j < bitsleft.toNat →
    bitbuf.toNat.testBit j = (suffixBits src (fastBitPos inPos bitsleft)).getD j false
  high : ∀ j, bitsleft.toNat ≤ j → j < 64 →
    bitbuf.toNat.testBit j = false ∨
    bitbuf.toNat.testBit j = (suffixBits src (fastBitPos inPos bitsleft)).getD j false

theorem FastReaderOK.pos_nat {src inPos bitbuf bitsleft}
    (h : FastReaderOK src inPos bitbuf bitsleft) :
    (fastBitPos inPos bitsleft).toNat = inPos.toNat * 8 - bitsleft.toNat := by
  have hi : (inPos * 8).toNat = inPos.toNat * 8 := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by have := h.size; have := h.inBound; omega)]
  have hle : bitsleft ≤ inPos * 8 := UInt64.le_iff_toNat_le.mpr (hi ▸ h.geCnt)
  rw [fastBitPos, UInt64.toNat_sub_of_le _ _ hle, hi]

theorem FastReaderOK.pos_le {src inPos bitbuf bitsleft}
    (h : FastReaderOK src inPos bitbuf bitsleft) :
    (fastBitPos inPos bitsleft).toNat ≤ src.data.size * 8 := by
  rw [h.pos_nat]; have := h.inBound; omega

theorem FastReaderOK.consume {src inPos bitbuf bitsleft}
    (h : FastReaderOK src inPos bitbuf bitsleft) {k : UInt64}
    (hk : k.toNat ≤ bitsleft.toNat) :
    fastBitPos inPos (bitsleft - k) = fastBitPos inPos bitsleft + k ∧
    FastReaderOK src inPos (bitbuf >>> k) (bitsleft - k) := by
  have hle : k ≤ bitsleft := UInt64.le_iff_toNat_le.mpr hk
  have hsub : (bitsleft - k).toNat = bitsleft.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ hle
  have hpos := h.pos_nat
  have hsz := h.size
  have hib := h.inBound
  have hcl := h.cntLe
  have hgc := h.geCnt
  have hfp : fastBitPos inPos (bitsleft - k) = fastBitPos inPos bitsleft + k := by
    apply UInt64.toNat_inj.mp
    have hi : (inPos * 8).toNat = inPos.toNat * 8 := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hle' : bitsleft - k ≤ inPos * 8 := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [fastBitPos, UInt64.toNat_sub_of_le _ _ hle', UInt64.toNat_add, hi, hsub, hpos,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsuf (j : Nat) :
      (suffixBits src (fastBitPos inPos (bitsleft - k))).getD j false =
        (suffixBits src (fastBitPos inPos bitsleft)).getD (j + k.toNat) false := by
    have hadd : (fastBitPos inPos bitsleft + k).toNat = (fastBitPos inPos bitsleft).toNat + k.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [hfp, suffixBits, suffixBits, hadd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  have hsh (j : Nat) :
      (bitbuf >>> k).toNat.testBit j = bitbuf.toNat.testBit (j + k.toNat) := by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : k.toNat < 64),
      Nat.testBit_shiftRight, Nat.add_comm]
  refine ⟨hfp, ⟨hsz, hib, by omega, by omega, fun j hj => ?_, fun j hj1 hj2 => ?_⟩⟩
  · rw [hsh, hsuf]; exact h.low (j + k.toNat) (by omega)
  · rw [hsh, hsuf]
    by_cases hlt : j + k.toNat < 64
    · exact h.high (j + k.toNat) (by omega) hlt
    · left
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bitbuf.toNat_lt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

theorem FastReaderOK.refill {src inPos bitbuf bitsleft}
    (h : FastReaderOK src inPos bitbuf bitsleft) (hp : inPos.toNat + 8 ≤ src.data.size) :
    let r := refillFast src inPos bitbuf bitsleft
    fastBitPos r.1 r.2.2 = fastBitPos inPos bitsleft ∧
    FastReaderOK src r.1 r.2.1 r.2.2 ∧
    56 ≤ r.2.2.toNat ∧
    WindowOK r.2.1 (suffixBits src (fastBitPos inPos bitsleft)) 64 := by
  have hsz := h.size
  have hcl := h.cntLe
  have hgc := h.geCnt
  have hpos := h.pos_nat
  have hor := bitsleft_or_56 hcl
  have hshr : (bitsleft >>> 3).toNat = bitsleft.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hstep : ((7 : UInt64) - (bitsleft >>> 3)).toNat = 7 - bitsleft.toNat / 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hshr]; change _ ≤ 7; omega)),
      hshr]; rfl
  have hip : (inPos + ((7 : UInt64) - (bitsleft >>> 3))).toNat =
      inPos.toNat + (7 - bitsleft.toNat / 8) := by
    rw [UInt64.toNat_add, hstep, Nat.mod_eq_of_lt (by omega)]
  have hfp : fastBitPos (inPos + ((7 : UInt64) - (bitsleft >>> 3))) (bitsleft ||| (56 : UInt64)) =
      fastBitPos inPos bitsleft := by
    apply UInt64.toNat_inj.mp
    have hi : ((inPos + ((7 : UInt64) - (bitsleft >>> 3))) * 8).toNat =
        (inPos.toNat + (7 - bitsleft.toNat / 8)) * 8 := by
      rw [UInt64.toNat_mul, hip, show (8 : UInt64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hle : (bitsleft ||| (56 : UInt64)) ≤ (inPos + ((7 : UInt64) - (bitsleft >>> 3))) * 8 :=
      UInt64.le_iff_toNat_le.mpr (by rw [hi, hor.1]; omega)
    rw [fastBitPos, UInt64.toNat_sub_of_le _ _ hle, hi, hor.1, hpos]
    omega
  have hbit (j : Nat) (hj : j < 64) :
      (bitbuf ||| (src.readU64LE inPos <<< bitsleft)).toNat.testBit j =
        (suffixBits src (fastBitPos inPos bitsleft)).getD j false := by
    rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft,
      Nat.mod_eq_of_lt (by omega : bitsleft.toNat < 64),
      Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases hlt : j < bitsleft.toNat
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
      exact h.low j hlt
    · have hge : bitsleft.toNat ≤ j := Nat.le_of_not_gt hlt
      rw [decide_eq_true hge, Bool.true_and,
        readU64LE_testBit hsz hp (by omega : j - bitsleft.toNat < 64)]
      have heq : (suffixBits src (inPos * 8)).getD (j - bitsleft.toNat) false =
          (suffixBits src (fastBitPos inPos bitsleft)).getD j false := by
        have hi : (inPos * 8).toNat = inPos.toNat * 8 := by
          rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [suffixBits, suffixBits, hi, hpos]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega
      rw [heq]
      rcases h.high j hge hj with hz | hm
      · rw [hz, Bool.false_or]
      · rw [hm, Bool.or_self]
  dsimp only [refillFast]
  refine ⟨hfp, ⟨hsz, by rw [hip]; omega, hor.2.2, by rw [hip, hor.1]; omega,
    fun j hj => ?_, fun j _ hj2 => ?_⟩, hor.2.1, ?_⟩
  · rw [hfp]; exact hbit j (by have := hor.2.2; omega)
  · right; rw [hfp]; exact hbit j hj2

  · refine ⟨?_,fun i hi => ?_⟩
    · rw [suffixBits,List.length_drop,bits_len,RoBytes.toList,toList_size,hpos];omega
    rw [bitsToNat_take]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,bitsToNat_testBit]
    by_cases hj : j < i
    · rw [hbit j (by omega)]
    · simp [hj]

theorem FastReaderOK.suffix_drop {src inPos bitbuf bitsleft}
    (h : FastReaderOK src inPos bitbuf bitsleft) {k : UInt64} (hk : k.toNat ≤ bitsleft.toNat) :
    (suffixBits src (fastBitPos inPos bitsleft)).drop k.toNat =
      suffixBits src (fastBitPos inPos (bitsleft - k)) := by
  have hfp := (h.consume hk).1
  have hpos := h.pos_nat
  have hsz := h.size
  have hib := h.inBound
  have hgc := h.geCnt
  rw [hfp, suffixBits, suffixBits, List.drop_drop, UInt64.toNat_add,
    Nat.mod_eq_of_lt (by omega)]

theorem FastReaderOK.init {src : RoBytes} {bitPos : UInt64}
    (hsz : src.data.size * 8 < 2^64) (hp : (bitPos >>> 3).toNat + 15 ≤ src.data.size) :
    let p := bitPos >>> 3
    let r := bitPos &&& 7
    let ip0 := p + 7
    let bb0 := src.readU64LE p >>> r
    let bl0 := (56 : UInt64) - r
    fastBitPos ip0 bl0 = bitPos ∧ FastReaderOK src ip0 bb0 bl0 := by
  have ⟨ep, er⟩ := bitParts bitPos
  have hbit : bitPos.toNat < src.data.size * 8 := by omega
  have hrlt : (bitPos &&& 7).toNat < 8 := by omega
  have h56n : (56 : UInt64).toNat = 56 := rfl
  have h7n : (7 : UInt64).toNat = 7 := rfl
  have hbl0 : ((56 : UInt64) - (bitPos &&& 7)).toNat = 56 - (bitPos &&& 7).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h56n]; omega)), h56n]
  have hip0 : ((bitPos >>> 3) + 7).toNat = (bitPos >>> 3).toNat + 7 := by
    rw [UInt64.toNat_add, h7n, Nat.mod_eq_of_lt (by omega)]
  have hfp0 : fastBitPos ((bitPos >>> 3) + (7 : UInt64)) ((56 : UInt64) - (bitPos &&& (7 : UInt64))) = bitPos := by
    apply UInt64.toNat_inj.mp
    have hi : (((bitPos >>> 3) + (7 : UInt64)) * 8).toNat = ((bitPos >>> 3).toNat + 7) * 8 := by
      rw [UInt64.toNat_mul, hip0, show (8 : UInt64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hle : ((56 : UInt64) - (bitPos &&& (7 : UInt64))) ≤ ((bitPos >>> 3) + (7 : UInt64)) * 8 :=
      UInt64.le_iff_toNat_le.mpr (by rw [hi, hbl0]; omega)
    rw [fastBitPos, UInt64.toNat_sub_of_le _ _ hle, hi, hbl0]
    omega
  have hok0 : FastReaderOK src ((bitPos >>> 3) + (7 : UInt64))
      (src.readU64LE (bitPos >>> 3) >>> (bitPos &&& (7 : UInt64))) ((56 : UInt64) - (bitPos &&& (7 : UInt64))) := by
    refine ⟨hsz, by rw [hip0]; omega, by rw [hbl0]; omega, by rw [hip0, hbl0]; omega, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [hfp0, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight,
        Nat.add_comm, readU64LE_testBit hsz (by omega) (by rw [hbl0] at hj; omega)]
      have hi : ((bitPos >>> 3) * 8).toNat = (bitPos >>> 3).toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [suffixBits, suffixBits, hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2; omega
    · rw [hfp0, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight,
        Nat.add_comm]
      by_cases hlt : j + (bitPos &&& 7).toNat < 64
      · right
        rw [readU64LE_testBit hsz (by omega) hlt]
        have hi : ((bitPos >>> 3) * 8).toNat = (bitPos >>> 3).toNat * 8 := by
          rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [suffixBits, suffixBits, hi]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega
      · left
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (src.readU64LE (bitPos >>> 3)).toNat_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  exact ⟨hfp0,hok0⟩

@[noinline] def copyOverlap (out : LinBuf) (dist run : UInt64) : LinBuf :=
  out.extendWithin dist run

@[noinline] def copyOverlapAvx2 (_avx2 : FeatAvx2) (_ssse3 : FeatSsse3)
    (out : LinBuf) (dist run : UInt64) : LinBuf :=
  out.extendWithin dist run

theorem copyOverlapAvx2_eq (tok : FeatAvx2) (ssse3 : FeatSsse3) (out : LinBuf) (d r : UInt64) :
    copyOverlapAvx2 tok ssse3 out d r = copyOverlap out d r := rfl

-- Keep the last (possibly partial) pair out of the recurrence. The loop
-- has its own function boundary, so expose both interval endpoints to
-- guard rotation. The second read may depend on the first write.
private def copyFarLoop (out : LinBuf) (dist rem : UInt64) : LinBuf × UInt64 :=
  if 64 < rem && 32 ≤ dist && dist ≤ out.len && rem ≤ out.spare then
    copyFarLoop ((out.copyHist32 dist 32).copyHist32 dist 32) dist (rem-64)
  else (out,rem)
termination_by rem.toNat
decreasing_by
  rename_i h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact subBlock_lt (by decide) (UInt64.le_of_lt h.1.1.1)

-- The live feature witness selects a single wide transfer per window.
private def copyFarLoopAvx2 (tok : FeatAvx2) (out : LinBuf) (dist rem : UInt64) : LinBuf × UInt64 :=
  if 64 < rem && 32 ≤ dist && dist ≤ out.len && rem ≤ out.spare then
    copyFarLoopAvx2 tok ((out.copyHist32 dist 32).copyHist32 dist 32) dist (rem-64)
  else (out,rem)
termination_by rem.toNat
decreasing_by
  rename_i h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact subBlock_lt (by decide) (UInt64.le_of_lt h.1.1.1)

@[inline] private def copyFarTail (out : LinBuf) (dist rem : UInt64) : LinBuf :=
  if 64 < rem then out else
  if rem ≤ 32 then out.copyHist32 dist rem
  else (out.copyHist32 dist 32).copyHist32 dist (rem-32)

@[always_inline] private def copyFarWith (chunks : LinBuf → UInt64 → UInt64 → LinBuf × UInt64)
    (out : LinBuf) (dist run : UInt64) : LinBuf :=
  if 258 < run then out else
  let r := if 64 < run then chunks out dist run else (out,run)
  copyFarTail r.1 dist r.2

@[always_inline] def copyFar (out : LinBuf) (dist run : UInt64) : LinBuf :=
  copyFarWith copyFarLoop out dist run

@[always_inline] def copyFarAvx2 (tok : FeatAvx2) (out : LinBuf) (dist run : UInt64) : LinBuf :=
  copyFarWith (copyFarLoopAvx2 tok) out dist run

private theorem copyFarLoopAvx2_eq (tok : FeatAvx2) (out : LinBuf) (dist rem : UInt64) :
    copyFarLoopAvx2 tok out dist rem = copyFarLoop out dist rem := by
  fun_induction copyFarLoopAvx2 <;> rw [copyFarLoop] <;> split <;> first | assumption | rfl | contradiction

theorem copyFarAvx2_eq (tok : FeatAvx2) (out : LinBuf) (dist run : UInt64) :
    copyFarAvx2 tok out dist run = copyFar out dist run := by
  simp only [copyFarAvx2,copyFar,copyFarWith,copyFarLoopAvx2_eq]

def Copied (a b : LinBuf) (d n : UInt64) :=
  b.Wf ∧ lz77ExtendList a.toList d.toNat n.toNat = some b.toList

theorem Copied.join {a b c d m n k} (h : Copied a b d m) (g : Copied b c d n)
    (len : UInt64.toNat k = m.toNat+n.toNat) : Copied a c d k := by
  refine ⟨g.1,?_⟩
  rw [len,lz77ExtendList_add,h.2,Option.bind_some,g.2]

theorem copy32_ok {a : LinBuf} {d n : UInt64} (wf : a.Wf) (hd : 32 ≤ d) (ha : d ≤ a.len)
    (hn : n ≤ 32) (room : 32 ≤ a.spare) : Copied a (a.copyHist32 d n) d n := by
  refine ⟨LinBuf.copyHist32_wf wf ..,?_⟩
  rw [LinBuf.copyHist32_eq_lz77 wf hn hd ha room]
  apply LambekStd.lz77ExtendList_eq_some _ lz77ExtendList_zero lz77ExtendList_succ
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 32) hd,by
    rw [LinBuf.toList,toList_size,← LinBuf.len_toNat wf]; exact ha⟩

theorem full32 {a : LinBuf} {d : UInt64} (wf : a.Wf) (hd : 32 ≤ d) (ha : d ≤ a.len)
    (room : 32 ≤ a.spare.toNat) :
    let b := a.copyHist32 d 32
    Copied a b d 32 ∧ d ≤ b.len ∧ b.spare.toNat = a.spare.toNat-32 := by
  have h := copy32_ok wf hd ha (UInt64.le_refl 32) room
  have size := LinBuf.copyHist32_len wf (UInt64.le_refl 32) hd ha room
  have cap : (a.copyHist32 d 32).cap = a.cap := by unfold LinBuf.copyHist32;split <;> rfl
  refine ⟨h,?_,?_⟩
  · rw [UInt64.le_iff_toNat_le,LinBuf.len_toNat h.1,size,← LinBuf.len_toNat wf]
    exact Nat.le_trans ha (Nat.le_add_right ..)
  · rw [LinBuf.spare_toNat h.1,LinBuf.spare_toNat wf,cap,size,Nat.sub_sub];rfl

theorem copy16_ok {a : LinBuf} {d n : UInt64} (wf : a.Wf) (hd : 16 ≤ d) (ha : d ≤ a.len)
    (hn : n ≤ 16) (room : 16 ≤ a.spare) : Copied a (a.copyHist16 d n) d n := by
  refine ⟨LinBuf.copyHist16_wf wf ..,?_⟩
  rw [LinBuf.copyHist16_eq_lz77 wf hn hd ha room]
  apply LambekStd.lz77ExtendList_eq_some _ lz77ExtendList_zero lz77ExtendList_succ
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 16) hd,by
    rw [LinBuf.toList,toList_size,← LinBuf.len_toNat wf]; exact ha⟩

theorem full16 {a : LinBuf} {d : UInt64} (wf : a.Wf) (hd : 16 ≤ d) (ha : d ≤ a.len)
    (room : 16 ≤ a.spare.toNat) :
    let b := a.copyHist16 d 16
    Copied a b d 16 ∧ d ≤ b.len ∧ b.spare.toNat = a.spare.toNat-16 := by
  have h := copy16_ok wf hd ha (UInt64.le_refl 16) room
  have size := LinBuf.copyHist16_len wf (UInt64.le_refl 16) hd ha room
  have cap : (a.copyHist16 d 16).cap = a.cap := by unfold LinBuf.copyHist16;split <;> rfl
  refine ⟨h,?_,?_⟩
  · rw [UInt64.le_iff_toNat_le,LinBuf.len_toNat h.1,size,← LinBuf.len_toNat wf]
    exact Nat.le_trans ha (Nat.le_add_right ..)
  · rw [LinBuf.spare_toNat h.1,LinBuf.spare_toNat wf,cap,size,Nat.sub_sub];rfl

private theorem copyFarLoop_ok {a : LinBuf} {d n : UInt64} (wf : a.Wf) (hd : 32 ≤ d) (ha : d ≤ a.len)
    (room : n.toNat+32 ≤ a.spare.toNat) :
    Copied a (copyFarTail (copyFarLoop a d n).1 d (copyFarLoop a d n).2) d n := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have space : n ≤ a.spare := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [copyFarLoop]
  simp only [hd,ha,space,decide_true,Bool.and_true,decide_eq_true_eq]
  split
  · rename_i long
    have gt : 64 < n.toNat := long
    obtain ⟨h,ha',sz⟩ := full32 wf hd ha (by omega)
    obtain ⟨g,ha'',sz'⟩ := full32 h.1 hd ha' (by omega)
    have sub := UInt64.toNat_sub_of_le n 64 (UInt64.le_of_lt long)
    exact (h.join (k := 64) g rfl).join
      (copyFarLoop_ok (n := n-64) g.1 hd ha'' (by omega)) (by omega)
  · rename_i short
    have le : n.toNat ≤ 64 := UInt64.not_lt.mp short
    simp only [copyFarTail,short,ite_false]
    split
    · exact copy32_ok wf hd ha (by assumption) (show 32 ≤ a.spare.toNat by omega)
    rename_i big
    have gt : 32 < n.toNat := UInt64.not_le.mp big
    obtain ⟨h,ha',sz⟩ := full32 wf hd ha (by omega)
    have sub := UInt64.toNat_sub_of_le n 32 (UInt64.le_of_lt (UInt64.not_le.mp big))
    exact h.join (copy32_ok (n := n-32) h.1 hd ha' (by rw [UInt64.le_iff_toNat_le,sub,h32];omega)
      (show 32 ≤ _ by rw [UInt64.le_iff_toNat_le,sz];omega)) (by omega)
termination_by n.toNat
decreasing_by omega

theorem copyFar_ok {a : LinBuf} {d n : UInt64} (wf : a.Wf) (hd : 32 ≤ d) (ha : d ≤ a.len)
    (maxRun : n.toNat ≤ 258) (room : n.toNat+32 ≤ a.spare.toNat) : Copied a (copyFar a d n) d n := by
  have ok := copyFarLoop_ok wf hd ha room
  rw [copyFar,copyFarWith,ite_eq_right (UInt64.not_lt.mpr maxRun)]
  dsimp only
  split
  · exact ok
  · rename_i small
    rw [copyFarLoop] at ok
    simp only [small,decide_false,Bool.false_and,Bool.false_eq_true,ite_false] at ok
    exact ok

@[always_inline] def splitCopy (near far : LinBuf → UInt64 → UInt64 → LinBuf)
    (out : LinBuf) (dist run : UInt64) : LinBuf :=
  if 32 ≤ dist then far out dist run
  else if 16 ≤ dist then
    if run ≤ 16 then out.copyHist16 dist run
    else if run ≤ 32 then (out.copyHist16 dist 16).copyHist16 dist (run-16)
    else near out dist run
  else near out dist run

theorem splitCopy_ok {a : LinBuf} {d n : UInt64} (wf : a.Wf) (hd : 1 ≤ d.toNat)
    (ha : d ≤ a.len) (maxRun : n.toNat ≤ 258) (room : n.toNat+32 ≤ a.spare.toNat) :
    Copied a (splitCopy copyOverlap copyFar a d n) d n := by
  unfold splitCopy
  split
  · exact copyFar_ok wf (by assumption) ha maxRun room
  have near : Copied a (copyOverlap a d n) d n := by
    have bound : d.toNat ≤ a.data.size := by rw [← LinBuf.len_toNat wf];exact ha
    have space := wf.1
    rw [LinBuf.spare_toNat wf] at room
    refine ⟨LinBuf.extendWithin_wf wf ..,?_⟩
    rw [copyOverlap,LinBuf.extendWithin_toList _ _ _ hd bound (by omega)]
    exact LambekStd.lz77ExtendList_eq_some _ lz77ExtendList_zero lz77ExtendList_succ _
      ⟨hd,by rw [LinBuf.toList,toList_size];exact bound⟩
  split
  · rename_i mid
    split
    · exact copy16_ok wf mid ha (by assumption) (show 16 ≤ a.spare.toNat by omega)
    rename_i large
    split
    · rename_i small
      obtain ⟨h,ha',sz⟩ := full16 wf mid ha (by omega)
      have gt : 16 < n.toNat := UInt64.not_le.mp large
      have sub := UInt64.toNat_sub_of_le n 16 (UInt64.le_of_lt (UInt64.not_le.mp large))
      have le : n.toNat ≤ 32 := small
      have h16 : (16 : UInt64).toNat = 16 := rfl
      exact h.join (copy16_ok (n := n-16) h.1 mid ha' (by rw [UInt64.le_iff_toNat_le,sub,h16];omega)
        (show 16 ≤ _ by rw [UInt64.le_iff_toNat_le,sz];omega)) (by omega)
    · exact near
  · exact near

/-- Continuation law for any number of tokens. A bit budget also bounds
the number of remaining tokens, even for one-bit codes. -/
def Advance (ls ds : List Nat) (w : Nat) (a b : List UInt8) (bs rest : List Bool) :=
  ∀ k, bs.length < k → ∃ j, rest.length < j ∧
    compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) w k a bs =
    compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) w j b rest

theorem Advance.refl (ls ds w a bs) : Advance ls ds w a a bs bs :=
  fun k hk => ⟨k,hk,rfl⟩

theorem Advance.trans {ls ds w a b c bs mid rest}
    (h : Advance ls ds w a b bs mid) (g : Advance ls ds w b c mid rest) :
    Advance ls ds w a c bs rest := by
  intro k hk
  obtain ⟨j,hj,e⟩ := h k hk
  obtain ⟨i,hi,f⟩ := g j hj
  exact ⟨i,hi,e.trans f⟩

theorem advanceLit {ls ds w a bs rest sym} (lt : sym < 256)
    (read : readSymbol (HuffEnc.canonical ls) bs = some (sym,rest))
    (short : rest.length < bs.length) :
    Advance ls ds w a (a ++ [UInt8.ofNat sym]) bs rest := by
  rintro (_|k) hk
  · omega
  refine ⟨k,by omega,?_⟩
  simp only [compressed_step,read,Option.bind_eq_bind,Option.bind,pure,
    ite_eq_right (Nat.ne_of_lt lt),ite_eq_left lt]

theorem advanceMatch {ls ds w a b bs mid rest sym} (gt : 256 < sym)
    (read : readSymbol (HuffEnc.canonical ls) bs = some (sym,mid))
    (mt : readMatch (HuffEnc.canonical ds) sym w mid a = some (b,rest))
    (short : rest.length < bs.length) : Advance ls ds w a b bs rest := by
  rintro (_|k) hk
  · omega
  refine ⟨k,by omega,?_⟩
  simp only [compressed_step,read,Option.bind_eq_bind,Option.bind,pure,mt,
    ite_eq_right (Nat.ne_of_gt gt),ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt gt))]

theorem WindowOK.read {bb bs n} (h : WindowOK bb bs n) {k} (le : k ≤ n) : Window bb bs k :=
  ⟨Nat.le_trans le h.avail, by rw [← bitsToNat_take];exact h.low _ le⟩

theorem advanceFields {ls ds bs a b m k n d}
    (hl : FieldRead ls lenBase bs 0 m n)
    (hd : FieldRead ds distBase (bs.drop m) 0 k d)
    (bound : d ≤ 32768) (copy : lz77ExtendList a d n = some b)
    (fit : m+k ≤ bs.length) :
    Advance ls ds 32768 a b bs (bs.drop (m+k)) := by
  obtain ⟨sym,i,v,u,p,he,read,e,f⟩ := hl
  obtain ⟨dsym,j,v',u',_,_,rd,e',f'⟩ := hd
  simp only [List.drop_zero,Nat.zero_add] at read f rd f'
  have gt : 256 < sym := by
    by_cases h : sym < 257
    · rw [lenBase,ite_eq_left h] at e;contradiction
    · omega
  apply advanceMatch gt read _ (by rw [List.length_drop];omega)
  rw [List.drop_drop,List.drop_drop] at f'
  simp only [readMatch,e,f,rd,e',f',guard,bound,copy,ite_true,Option.bind_eq_bind,
    Option.bind,pure,List.drop_drop]

@[inline] def mainIndex (bb mask : UInt64) := (bb &&& mask) &&& 4095
@[inline] def backIndex (bb mask : UInt64) := BACK_OFF + (bb &&& (mask >>> 2))

def MainOK (ls ds : List Nat) (mask : UInt64) (t : LinBuf) (s : LinU64Buf) :=
  ∀ w, MainEntry ls ds w (t.getByte (mainIndex w mask)) (s.get (mainIndex w mask))

def BackOK (ds : List Nat) (mask : UInt64) (t : LinBuf) (s : LinU64Buf) :=
  ∀ w, BackEntry ds w (t.getByte (backIndex w mask)) (s.get (backIndex w mask))

theorem lookup_ok {sc ls ds} (h : Built sc ls ds) :
    MainOK ls ds (fieldMask sc.most) sc.totals sc.steps ∧ BackOK ds (fieldMask sc.most) sc.totals sc.steps := by
  constructor
  · intro w
    have le := h.1
    have low := Nat.pow_le_pow_right (n := 2) (by decide) le
    have eq : mainIndex w (fieldMask sc.most) = .ofNat (0+w.toNat % 2^sc.most.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [mainIndex,UInt64.toNat_and,fieldMask,masked _ _ (by omega),
        show (4095:UInt64).toNat = 2^12-1 from rfl,lowMask,UInt64.toNat_ofNat',Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) low),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [eq]; exact h.2.main w
  · intro w
    have le := h.1
    have mask : (fieldMask sc.most >>> 2).toNat = 2^(sc.most.toNat-2)-1 := by
      rw [UInt64.toNat_shiftRight,(StepProof.mask_nat (e := sc.most) (by omega)).1]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight,lowMaskBit,lowMaskBit]
      simp only [UInt64.reduceToNat,Nat.reduceMod,decide_eq_decide]
      omega
    have eq : backIndex w (fieldMask sc.most) = .ofNat (4096+w.toNat % 2^(sc.most.toNat-2)) := by
      apply UInt64.toNat_inj.mp
      rw [backIndex,UInt64.toNat_add,UInt64.toNat_and,mask,lowMask,UInt64.toNat_ofNat'];rfl
    rw [eq];exact h.2.back w

theorem literalSteps {ls ds bs n st a}
    (read : Literals ls bs n st) (pos : 0 < n) (fit : n ≤ bs.length) :
    Advance ls ds 32768 a (a ++ LinBuf.litBytes (stepLow st) (stepCount st).toNat) bs (bs.drop n) := by
  let v := stepLow st
  have lo : v.toUInt8 = UInt8.ofNat v.toNat := by
    apply UInt8.toNat_inj.mp;rw [UInt16.toNat_toUInt8,UInt8.toNat_ofNat']
  rcases read with ⟨count,lt,one⟩|⟨count,i,p,m,one,two⟩
  · rw [count,show LinBuf.litBytes (stepLow st) (1:UInt64).toNat = [v.toUInt8] from rfl,lo]
    exact advanceLit lt one (by rw [List.length_drop];omega)
  · have low : v.toUInt8 = UInt8.ofNat (v.toNat%256) := by
      apply UInt8.toNat_inj.mp;rw [UInt16.toNat_toUInt8,UInt8.toNat_ofNat',Nat.mod_mod]
    have high : (v >>> 8).toUInt8 = UInt8.ofNat (v.toNat/256) := by
      apply UInt8.toNat_inj.mp
      rw [UInt16.toNat_toUInt8,UInt16.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt8.toNat_ofNat']
      rfl
    rw [count,show LinBuf.litBytes (stepLow st) (2:UInt64).toNat =
      [v.toUInt8,(v >>> 8).toUInt8] from rfl,low,high]
    have first := advanceLit (ds := ds) (a := a) (w := 32768)
      (Nat.mod_lt _ (by decide : 0 < 256)) one (by rw [List.length_drop];omega)
    rw [show [UInt8.ofNat (v.toNat%256),UInt8.ofNat (v.toNat/256)] =
      [UInt8.ofNat (v.toNat%256)] ++ [UInt8.ofNat (v.toNat/256)] from rfl,← List.append_assoc]
    exact first.trans (advanceLit (by have := v.toNat_lt;omega) two
      (by rw [List.length_drop,List.length_drop];omega))

@[inline] def writeWhole (out : LinBuf) (st bb : UInt64) :=
  out.writeStep (stepLow st) (stepCount st) (stepRun st) (stepNumber st bb)

theorem writeWhole_ok {ls ds bb tot st bs} {a : LinBuf}
    (entry : MainEntry ls ds bb tot st) (fast : tot.toNat < 128)
    (win : Window bb bs tot.toNat) (wf : a.Wf) (sp : 34 ≤ a.spare.toNat)
    (le : stepNumber st bb ≤ a.len) :
    let b := writeWhole a st bb
    b.Wf ∧ a.spare.toNat ≤ b.spare.toNat+34 ∧
      Advance ls ds 32768 a.toList b.toList bs (bs.drop tot.toNat) := by
  obtain ⟨pos,_,hc,hr,base⟩ := entry.fast_bounds fast
  have hd : 32 ≤ (stepNumber st bb).toNat ∧ (stepNumber st bb).toNat ≤ 32768 := by
    rcases entry with rfl|⟨gt,_⟩|⟨_,_,_,_,_,⟨_,h,_⟩|⟨_,_,used,h,_⟩⟩
    · contradiction
    · omega
    · rcases h with h|h <;> rw [h] <;> decide
    · -- The distance base and the extra bits are unsigned 16-bit fields.
      have hb : (stepBase st).toNat ≤ 65535 := by
        rw [stepBase,UInt64.toNat_and];exact Nat.and_le_right ..
      have low : (st >>> 48).toNat < 65536 := by
        rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
        change st.toNat / 281474976710656 < 65536
        have := st.toNat_lt;omega
      have ex : ((bb >>> st) &&& (st >>> 48)).toNat < 65536 := by
        rw [UInt64.toNat_and];exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) low
      refine ⟨?_,h.2.2.2.1⟩
      rw [stepNumber,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)];omega
  have h34 : (32:UInt64).toNat = 32 := rfl
  have room : stepCount st + 32 ≤ a.spare := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,h34,Nat.mod_eq_of_lt (by omega)];omega
  have avail : (stepNumber st bb).toNat ≤ a.data.size := by
    rw [← LinBuf.len_toNat wf];exact le
  have fit : stepNumber st bb ≤ a.len + stepCount st := by
    have := wf.2
    have r := sp
    rw [LinBuf.spare_toNat wf] at r
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,LinBuf.len_toNat wf,Nat.mod_eq_of_lt (by omega)];omega
  have good := LinBuf.writeStep_wf wf (stepLow st) (stepCount st) (stepRun st) (stepNumber st bb)
  dsimp only [writeWhole]
  refine ⟨good,?_,?_⟩
  · have cap : (writeWhole a st bb).cap = a.cap := by
      unfold writeWhole LinBuf.writeStep;split <;> rfl
    unfold writeWhole at cap
    rw [LinBuf.spare_toNat good,LinBuf.spare_toNat wf,cap,
      LinBuf.writeStep_len wf _ hc hr hd.1 fit room];omega
  by_cases zero : stepRun st = 0
  · rw [zero,LinBuf.writeStep_zero_run wf _ hc hd.1 fit room]
    rcases entry with rfl|⟨gt,_⟩|⟨_,_,_,_,_,⟨_,_,lit⟩|⟨_,p,_⟩⟩
    · contradiction
    · omega
    · exact literalSteps (lit bs win) pos win.1
    · rw [zero,UInt64.toNat_zero] at p;omega
  obtain ⟨sym,mid,gt,read,mt⟩ := entry.fused fast zero win 32768 a.toList
  have count : stepCount st = 0 := by
    rcases entry with rfl|⟨gt,_⟩|⟨_,_,_,_,_,⟨h,_⟩|⟨h,_⟩⟩
    · contradiction
    · omega
    · contradiction
    · exact h
  have eq := LinBuf.writeStep_eq_lz77 wf (stepLow st) hc hr hd.1 fit room
  rw [count,show LinBuf.litBytes (stepLow st) (0:UInt64).toNat = [] from rfl,List.append_nil] at eq
  have copy := LambekStd.lz77ExtendList_eq_some _ lz77ExtendList_zero lz77ExtendList_succ
    (xs := a.toList) (d := (stepNumber st bb).toNat) (n := (stepRun st).toNat)
    ⟨by omega,by rw [LinBuf.toList,toList_size];exact avail⟩
  apply advanceMatch gt read _ (by have := win.1;rw [List.length_drop];omega)
  rw [count,eq,mt]
  simp only [guard,hd.2,ite_true,copy,Option.bind_eq_bind,Option.bind,pure]

abbrev Batch := LinBuf × LinU64Buf × LinBuf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- Consume at most 52 bits, leaving a 12-bit prefetch in this window.
A split match can follow the first whole step. Otherwise chain up to
two whole steps. Status 1 continues, 0 leaves the current symbol to
stepAny, and 2 rejects a bad distance. On rejection the bit position is
ignored, so keep the prefetched total live in the count slot. -/
@[always_inline] def fastBatch (near far : LinBuf → UInt64 → UInt64 → LinBuf)
    (bb bl idx total mask : UInt64) (t : LinBuf) (s : LinU64Buf) (out : LinBuf) : Batch :=
  let finishSplit (a : LinBuf) (x c ix v bd id vd : UInt64) : Batch :=
    let run := stepNumber (s.get ix) x
    let c1 := c - (v + vd - 256)
    let next := bd >>> vd
    let i := mainIndex next mask
    let u := (t.getByte i).toUInt64
    let dist := stepNumber (s.get id) bd
    if dist = 0 || a.len < dist then (t,s,a,0,c1,0,0,2) else
    let b := splitCopy near far a dist run
    (t,s,b,next,c1,i,u,1)
  if total < 128 then
    let bb1 := bb >>> total
    let bl1 := bl - total
    let i1 := mainIndex bb1 mask
    let v1 := (t.getByte i1).toUInt64
    let st := s.get (idx &&& 4095)
    if out.len < stepNumber st bb then (t,s,out,0,v1,0,0,2) else
    let b := writeWhole out st bb
    if v1 < 128 then
      let bb2 := bb1 >>> v1
      let bl2 := bl1 - v1
      let i2 := mainIndex bb2 mask
      let v2 := (t.getByte i2).toUInt64
      let st2 := s.get i1
      if b.len < stepNumber st2 bb1 then (t,s,b,0,v2,0,0,2) else
      (t,s,writeWhole b st2 bb1,bb2,bl2,i2,v2,1)
    else if v1 = 128 then (t,s,b,bb1,bl1,i1,v1,1) else
      let bd1 := bb1 >>> (v1-128)
      let id1 := backIndex bd1 mask
      let vd1 := (t.getByte id1).toUInt64
      -- Both widths include a 128 tag, so the tagged limit is 256 + 52.
      if vd1 ≠ 128 && total + v1 + vd1 ≤ 308 then
        finishSplit b bb1 bl1 i1 v1 bd1 id1 vd1
      else (t,s,b,bb1,bl1,i1,v1,1)
  else if total = 128 then (t,s,out,bb,bl,0,0,0) else
    let bd := bb >>> (total-128)
    let id := backIndex bd mask
    let vd := (t.getByte id).toUInt64
    if vd = 128 then (t,s,out,bb,bl,0,0,0) else
    finishSplit out bb bl (idx &&& 4095) total bd id vd

theorem WindowOK.narrow {bb bs n} (h : WindowOK bb bs n) {k} (le : k ≤ n) : WindowOK bb bs k :=
  ⟨Nat.le_trans le h.avail,fun _ hi => h.low _ (Nat.le_trans hi le)⟩

def BatchOK (ls ds : List Nat) (bs : List Bool) (bb bl mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (r : Batch) :=
  let (t',s',b,next,c,i,v,act) := r
  act = 2 ∨ (t' = t ∧ s' = s ∧
    ((act = 0 ∧ b = a ∧ c = bl) ∨
     (act = 1 ∧ i = mainIndex next mask ∧ v = (t.getByte i).toUInt64 ∧
       ∃ k : UInt64, 0 < k.toNat ∧ k.toNat ≤ 52 ∧ c = bl-k ∧ next = bb >>> k ∧
       WindowOK next (bs.drop k.toNat) 12 ∧
       (a.Wf → b.Wf ∧ Advance ls ds 32768 a.toList b.toList bs (bs.drop k.toNat)))))

theorem sub_twice (x y z : UInt64) : x - y - z = x - (y+z) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub,UInt64.toNat_sub,UInt64.toNat_sub,UInt64.toNat_add]
  have := x.toNat_lt;have := y.toNat_lt;have := z.toNat_lt;omega

theorem shifts_add (x a b : UInt64) (hab : a.toNat + b.toNat < 64) :
    x >>> a >>> b = x >>> (a+b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,UInt64.toNat_shiftRight,UInt64.toNat_shiftRight,
    UInt64.toNat_add,Nat.mod_eq_of_lt (by omega : a.toNat+b.toNat < 2^64),
    Nat.mod_eq_of_lt hab,Nat.mod_eq_of_lt (by omega : a.toNat < 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 64),Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_add]

-- The distance total carries a 128 tag. UInt64 shifts ignore it, and
-- the two untagged widths fit in the same 64-bit window.
theorem split_shift (bb : UInt64) (v u : UInt8) (hv : 128 < v.toNat) (hu : 128 < u.toNat)
    (fit : v.toNat-128 + (u.toNat-128) < 64) :
    bb >>> (v.toUInt64-128) >>> u.toUInt64 = bb >>> (v.toUInt64+u.toUInt64-256) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight,UInt64.toNat_sub,UInt64.toNat_add,
    UInt8.toNat_toUInt64,UInt64.reduceToNat,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← Nat.pow_add]
  congr 2
  omega

private theorem byteSum (v u z : UInt8) :
    (v.toUInt64+u.toUInt64+z.toUInt64).toNat = v.toNat + u.toNat + z.toNat := by
  have := v.toNat_lt
  have := u.toNat_lt
  have := z.toNat_lt
  simp only [UInt64.toNat_add,UInt8.toNat_toUInt64]
  omega

-- A prefix of whole steps carries both the remaining window and the
-- output budget. The latter is needed only for a well-formed buffer.
private structure BatchPrefix (ls ds : List Nat) (bs : List Bool) (bb bl : UInt64)
    (a : LinBuf) (k x c : UInt64) (b : LinBuf) (room : Nat) : Prop where
  bound : k.toNat ≤ 52
  bits : x = bb >>> k
  count : c = bl-k
  window : WindowOK x (bs.drop k.toNat) (64-k.toNat)
  output : a.Wf → b.Wf ∧ room ≤ b.spare.toNat ∧
    Advance ls ds 32768 a.toList b.toList bs (bs.drop k.toNat)

private theorem BatchPrefix.done {ls ds bs bb bl a k x c b room}
    (h : BatchPrefix ls ds bs bb bl a k x c b room) (pos : 0 < k.toNat)
    (mask : UInt64) (t : LinBuf) (s : LinU64Buf) :
    BatchOK ls ds bs bb bl mask t s a
      (t,s,b,x,c,mainIndex x mask,(t.getByte (mainIndex x mask)).toUInt64,1) := by
  have bound := h.bound
  exact .inr ⟨rfl,rfl,.inr ⟨rfl,rfl,rfl,k,pos,bound,h.count,h.bits,
    h.window.narrow (by omega),fun wf => ⟨(h.output wf).1,(h.output wf).2.2⟩⟩⟩

private theorem BatchPrefix.whole {ls ds bs bb bl a k x c b room v st}
    (h : BatchPrefix ls ds bs bb bl a k x c b room)
    (entry : MainEntry ls ds x v st) (fast : v.toNat < 128)
    (fit : k.toNat + v.toNat ≤ 52) (space : 34 ≤ room)
    (le : stepNumber st x ≤ b.len) :
    BatchPrefix ls ds bs bb bl a (k+v.toUInt64) (x >>> v.toUInt64) (c-v.toUInt64)
      (writeWhole b st x) (room-34) := by
  have ev := UInt8.toNat_toUInt64 v
  have sum : (k+v.toUInt64).toNat = k.toNat + v.toNat := by
    rw [UInt64.toNat_add,ev,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by rw [h.bits,shifts_add _ _ _ (by omega)],by rw [h.count,sub_twice],?_,?_⟩
  · have w := h.window.shift v.toUInt64 (by omega) (by omega)
    rw [List.drop_drop,Nat.sub_sub,ev,← sum] at w
    exact w
  intro wf
  obtain ⟨good,sp,f⟩ := h.output wf
  obtain ⟨good',sp',g⟩ := writeWhole_ok entry fast (h.window.read (by omega)) good (by omega) le
  rw [List.drop_drop,← sum] at g
  exact ⟨good',by omega,f.trans g⟩

private theorem BatchPrefix.splitMatch {ls ds bs bb bl a k x c b room v st u sd}
    (h : BatchPrefix ls ds bs bb bl a k x c b room)
    (entry : MainEntry ls ds x v st) (slow : 128 ≤ v.toNat) (ne : v.toUInt64 ≠ 128)
    (back : BackEntry ds (x >>> (v.toUInt64-128)) u sd) (nd : u.toUInt64 ≠ 128)
    (budget : k.toNat = 0 ∨ k.toNat + v.toNat + u.toNat ≤ 308) (space : 290 ≤ room)
    (mask : UInt64) (t : LinBuf) (s : LinU64Buf) :
    let bd := x >>> (v.toUInt64-128)
    let next := bd >>> u.toUInt64
    let i := mainIndex next mask
    let d := stepNumber sd bd
    BatchOK ls ds bs bb bl mask t s a
      (if d = 0 || b.len < d then (t,s,b,0,c-(v.toUInt64+u.toUInt64-256),0,0,2) else
       (t,s,splitCopy copyOverlap copyFar b d (stepNumber st x),next,
         c-(v.toUInt64+u.toUInt64-256),i,(t.getByte i).toUInt64,1)) := by
  dsimp only
  split
  · exact .inl rfl
  rename_i valid
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at valid
  rcases entry with zero|⟨gt,le,_,run,read⟩|⟨_,small,_⟩
  · exact False.elim (ne (congrArg UInt8.toUInt64 zero))
  case inr.inr => omega
  rcases back with zero|⟨gt',le',_,_,lo,hi,readD⟩
  · exact False.elim (nd (congrArg UInt8.toUInt64 zero))
  -- Slot zero always fits (17 length bits and 23 distance bits at most).
  have fit : k.toNat + v.toNat + u.toNat ≤ 308 := by omega
  let j := v.toUInt64-128
  let bd := x >>> j
  let skip := v.toUInt64+u.toUInt64-256
  have ej : j.toNat = v.toNat-128 := by
    unfold j
    rw [UInt64.toNat_sub_of_le _ _ slow,UInt8.toNat_toUInt64];rfl
  have ek : skip.toNat = v.toNat-128+(u.toNat-128) := by
    simp only [skip,UInt64.toNat_sub,UInt64.toNat_add,UInt8.toNat_toUInt64,UInt64.reduceToNat]
    omega
  have sum : (k+skip).toNat = k.toNat + skip.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have shift : bd >>> u.toUInt64 = bb >>> (k+skip) := by
    rw [show bd >>> u.toUInt64 = x >>> skip from split_shift x v u gt gt' (by omega),
      h.bits,shifts_add _ _ _ (by omega)]
  refine .inr ⟨rfl,rfl,.inr ⟨rfl,rfl,rfl,k+skip,by omega,by omega,
    by rw [h.count,sub_twice],shift,?_,?_⟩⟩
  · have w := h.window.shift skip (by omega) (by omega)
    rw [List.drop_drop,← sum] at w
    rw [← split_shift x v u gt gt' (by omega)] at w
    exact w.narrow (by omega)
  intro wf
  obtain ⟨good,sp,f⟩ := h.output wf
  obtain ⟨good',copy⟩ := splitCopy_ok good lo valid.2 run (n := stepNumber st x) (by omega)
  have w := h.window.shift j (by omega) (by omega)
  rw [ej] at w
  rw [sum,ek,← List.drop_drop]
  exact ⟨good',f.trans (advanceFields (read _ (h.window.read (by omega))) (readD _ (w.read (by omega)))
    hi copy (by have := h.window.avail;omega))⟩

set_option maxHeartbeats 800000 in
theorem batch_ok {ls ds bs bb bl mask t s} {a : LinBuf}
    (main : MainOK ls ds mask t s) (back : BackOK ds mask t s)
    (win : WindowOK bb bs 64) (space : 336 ≤ a.spare.toNat) :
    BatchOK ls ds bs bb bl mask t s a
      (fastBatch copyOverlap copyFar bb bl (mainIndex bb mask) (t.getByte (mainIndex bb mask)).toUInt64
        mask t s a) := by
  let v := t.getByte (mainIndex bb mask)
  have he : mainIndex bb mask &&& 4095 = mainIndex bb mask := by
    simp [mainIndex,UInt64.and_assoc]
  have start : BatchPrefix ls ds bs bb bl a 0 bb bl a 336 := by
    refine ⟨by decide,UInt64.shiftRight_zero.symm,by simp,?_,?_⟩
    · simpa using win
    · intro wf
      exact ⟨wf,space,by simpa using Advance.refl ls ds 32768 a.toList bs⟩
  have entry := main bb
  unfold fastBatch
  dsimp only
  rw [he]
  split
  · rename_i fast
    have hv : v.toNat < 128 := fast
    obtain ⟨p,m,_⟩ := entry.fast_bounds hv
    change 0 < v.toNat at p
    change v.toNat ≤ 25 at m
    split
    · exact .inl rfl
    rename_i d
    have first := start.whole entry hv (by change 0 + v.toNat ≤ 52;omega) (by decide)
      (UInt64.not_lt.mp d)
    rw [UInt64.zero_add] at first
    let x := bb >>> v.toUInt64
    let u := t.getByte (mainIndex x mask)
    have entry2 := main x
    split
    · rename_i fast2
      have hu : u.toNat < 128 := fast2
      obtain ⟨_,m2,_⟩ := entry2.fast_bounds hu
      change u.toNat ≤ 25 at m2
      split
      · exact .inl rfl
      rename_i d2
      have second := first.whole entry2 hu (by change v.toNat + u.toNat ≤ 52;omega)
        (by decide) (UInt64.not_lt.mp d2)
      have sum : (v.toUInt64+u.toUInt64).toNat = v.toNat + u.toNat := by
        rw [UInt64.toNat_add,UInt8.toNat_toUInt64,UInt8.toNat_toUInt64,Nat.mod_eq_of_lt (by omega)]
      exact second.done (by rw [sum];omega) mask t s
    rename_i slow
    split
    · exact first.done p mask t s
    rename_i ne
    split
    · rename_i chain
      simp only [Bool.and_eq_true,decide_eq_true_eq] at chain
      let r := t.getByte (backIndex (x >>> (u.toUInt64-128)) mask)
      have fit : (v.toUInt64+u.toUInt64+r.toUInt64).toNat ≤ 308 := chain.2
      rw [byteSum] at fit
      exact first.splitMatch entry2 (UInt64.not_lt.mp slow) ne (back _) chain.1
        (.inr fit) (by decide) mask t s
    · exact first.done p mask t s
  rename_i slow
  split
  · exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  rename_i ne
  split
  · exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  rename_i nd
  exact start.splitMatch entry (UInt64.not_lt.mp slow) ne (back _) nd
    (.inl rfl) (by decide) mask t s

-- bl counts the bits before the next byte load. The prefetched index
-- can use more bits than bl. Keep twelve valid low bits across the edge.
structure Ready (src : RoBytes) (ip bb bl idx total mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) : Prop where
  reader : FastReaderOK src ip bb bl
  low : WindowOK bb (suffixBits src (fastBitPos ip bl)) 12
  index : idx = mainIndex bb mask
  value : total = (t.getByte idx).toUInt64
  tables : ∃ ls ds, MainOK ls ds mask t s ∧ BackOK ds mask t s

theorem sameIndex {bb bb' bs} (w : WindowOK bb bs 12) (v : WindowOK bb' bs 64) (mask : UInt64) :
    mainIndex bb mask = mainIndex bb' mask := by
  have eq := (w.low 12 (by decide)).symm.trans (v.low 12 (by decide))
  apply UInt64.toNat_inj.mp
  have swap (a b c : Nat) : (a &&& b) &&& c = (a &&& c) &&& b := by
    rw [Nat.and_assoc,Nat.and_comm b c,Nat.and_assoc]
  simp only [mainIndex,UInt64.toNat_and,swap _ mask.toNat (2^12-1),
    show (4095:UInt64).toNat = 2^12-1 from rfl,lowMask,eq]

-- Specialize all whole steps to the allocated table size. Nonstandard
-- scratch buffers are still handled by stepAny.
@[inline] def mustPause (src : RoBytes) (ip mask : UInt64) (t : LinBuf)
    (s : LinU64Buf) (out : LinBuf) :=
  src.len < 8 || src.len - 8 < ip || out.spare < 336 ||
    t.len < 5120 || s.len != 5120 || 4095 < mask

def IterOK (ls ds : List Nat) (src : RoBytes) (i : UInt64) (a : LinBuf)
    (t : LinBuf) (s : LinU64Buf) (mask ip : UInt64) (r : Batch) :=
  let (t',s',b,bb,bl,ix,v,act) := r
  let j := fastBitPos ip bl
  act = 2 ∨ (t' = t ∧ s' = s ∧
    ((act = 0 ∧ b = a ∧ j = i) ∨
     (act = 1 ∧ Ready src ip bb bl ix v mask t' s' ∧ i.toNat < j.toNat ∧
       (a.Wf → b.Wf ∧ Advance ls ds 32768 a.toList b.toList (suffixBits src i) (suffixBits src j)))))

theorem iteration_ok {src ip bb bl ix v mask t s a ls ds}
    (h : Ready src ip bb bl ix v mask t s) (main : MainOK ls ds mask t s)
    (back : BackOK ds mask t s) (g : ¬ mustPause src ip mask t s a = true) :
    let f := refillFast src ip bb bl
    IterOK ls ds src (fastBitPos ip bl) a t s mask f.1
      (fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v mask t s a) := by
  simp only [mustPause,Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt] at g
  have sz := h.reader.size
  have len := roLen (b := src) (by omega)
  have room : ip.toNat+8 ≤ src.data.size := by
    have le := UInt64.le_iff_toNat_le.mp g.1.1.1.1.2
    have eight : 8 ≤ src.len.toNat := g.1.1.1.1.1
    rw [UInt64.toNat_sub_of_le _ _ g.1.1.1.1.1,show (8:UInt64).toNat = 8 by rfl] at le
    omega
  obtain ⟨eq,r,high,win⟩ := h.reader.refill room
  have index := h.index.trans (sameIndex h.low win mask)
  dsimp only
  rw [h.value,index]
  have ok := batch_ok (bl := (refillFast src ip bb bl).2.2) main back win (a := a) g.1.1.1.2
  generalize fastBatch .. = result at ok ⊢
  obtain ⟨t',s',b,x,c,i,u,act⟩ := result
  simp only [BatchOK,IterOK] at ok ⊢
  rcases ok with fail|⟨rfl,rfl,⟨stop,rfl,rfl⟩|⟨go,idx,val,k,p,m,rfl,rfl,w,step⟩⟩
  · exact .inl fail
  · exact .inr ⟨rfl,rfl,.inl ⟨stop,rfl,eq⟩⟩
  · have le := Nat.le_trans m (Nat.le_trans (by decide : 52 ≤ 56) high)
    obtain ⟨pos,rd⟩ := r.consume le
    have suf := r.suffix_drop le
    rw [eq] at suf pos
    rw [suf] at w step
    refine .inr ⟨rfl,rfl,.inr ⟨go,⟨rd,w,idx,val,_,_,main,back⟩,?_,step⟩⟩
    rw [← eq,rd.pos_nat,r.pos_nat,UInt64.toNat_sub_of_le _ _ le]
    have := r.geCnt
    omega

theorem iteration_progress {src ip bb bl ix v mask t s a t' s' b x c i u act}
    (h : Ready src ip bb bl ix v mask t s) (g : ¬ mustPause src ip mask t s a = true)
    (e : fastBatch copyOverlap copyFar (refillFast src ip bb bl).2.1 (refillFast src ip bb bl).2.2
      ix v mask t s a = (t',s',b,x,c,i,u,act)) (go : act = 1) :
    Ready src (refillFast src ip bb bl).1 x c i u mask t' s' ∧
    (fastBitPos ip bl).toNat < (fastBitPos (refillFast src ip bb bl).1 c).toNat := by
  obtain ⟨ls,ds,main,back⟩ := h.tables
  have ok := iteration_ok h main back g
  dsimp only at ok
  rw [e] at ok
  rcases ok with fail|⟨_,_,⟨stop,_⟩|⟨_,ready,lt,_⟩⟩
  · rw [go] at fail;contradiction
  · rw [go] at stop;contradiction
  · exact ⟨ready,lt⟩

abbrev FastResult := LinBuf × LinU64Buf × LinBuf × UInt64 × UInt64

@[noinline] def fastStepLoop (src : RoBytes) (ip bb bl ix v mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v mask t s) :
    FastResult :=
  if g : mustPause src ip mask t s a then (t,s,a,fastBitPos ip bl,0) else
  let f := refillFast src ip bb bl
  match e : fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v mask t s a with
  | (t',s',b,x,c,i,u,act) =>
    if go : act = 1 then
      have prog := iteration_progress h g e go
      fastStepLoop src f.1 x c i u mask t' s' b prog.1
    else (t',s',b,fastBitPos f.1 c,act)
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

theorem near_eq (tok : FeatAvx2) (ssse3 : FeatSsse3) : copyOverlapAvx2 tok ssse3 = copyOverlap := rfl

theorem far_eq (tok : FeatAvx2) : copyFarAvx2 tok = copyFar := by
  funext a d n
  exact copyFarAvx2_eq ..

@[noinline] def fastStepLoopAvx2 (tok : FeatAvx2) (ssse3 : FeatSsse3) (src : RoBytes) (ip bb bl ix v mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v mask t s) :
    FastResult :=
  if g : mustPause src ip mask t s a then (t,s,a,fastBitPos ip bl,0) else
  let f := refillFast src ip bb bl
  match e : fastBatch (copyOverlapAvx2 tok ssse3) (copyFarAvx2 tok) f.2.1 f.2.2 ix v mask t s a with
  | (t',s',b,x,c,i,u,act) =>
    if go : act = 1 then
      have prog := iteration_progress h g (by rw [near_eq,far_eq] at e; exact e) go
      fastStepLoopAvx2 tok ssse3 src f.1 x c i u mask t' s' b prog.1
    else (t',s',b,fastBitPos f.1 c,act)
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

theorem fastStepLoopAvx2_eq (tok : FeatAvx2) (ssse3 : FeatSsse3) (src : RoBytes) (ip bb bl ix v mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v mask t s) :
    fastStepLoopAvx2 tok ssse3 src ip bb bl ix v mask t s a h =
    fastStepLoop src ip bb bl ix v mask t s a h := by
  rw [fastStepLoopAvx2,fastStepLoop]
  split
  · rfl
  rename_i g
  simp only [near_eq,far_eq]
  split
  · rename_i go
    let f := refillFast src ip bb bl
    let r := fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v mask t s a
    have prog := iteration_progress h g (t' := r.1) (s' := r.2.1) (b := r.2.2.1)
      (x := r.2.2.2.1) (c := r.2.2.2.2.1) (i := r.2.2.2.2.2.1) (u := r.2.2.2.2.2.2.1) rfl go
    exact fastStepLoopAvx2_eq tok ssse3 src _ _ _ _ _ _ _ _ _ prog.1
  · rfl
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

-- Most large blocks use a 12-bit index. Keep the constant visible across
-- the recursive boundary so the table address needs no mask register.
@[noinline] def fastStepLoop_12 (src : RoBytes) (ip bb bl ix v : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v 4095 t s) :
    FastResult :=
  if g : mustPause src ip 4095 t s a then (t,s,a,fastBitPos ip bl,0) else
  let f := refillFast src ip bb bl
  match e : fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v 4095 t s a with
  | (t',s',b,x,c,i,u,act) =>
    if go : act = 1 then
      have prog := iteration_progress h g e go
      fastStepLoop_12 src f.1 x c i u t' s' b prog.1
    else (t',s',b,fastBitPos f.1 c,act)
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

theorem fastStepLoop_12_eq (src : RoBytes) (ip bb bl ix v : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v 4095 t s) :
    fastStepLoop_12 src ip bb bl ix v t s a h =
    fastStepLoop src ip bb bl ix v 4095 t s a h := by
  rw [fastStepLoop_12,fastStepLoop]
  split
  · rfl
  rename_i g
  dsimp only
  split
  · rename_i go
    let f := refillFast src ip bb bl
    let r := fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v 4095 t s a
    have prog := iteration_progress h g (t' := r.1) (s' := r.2.1) (b := r.2.2.1)
      (x := r.2.2.2.1) (c := r.2.2.2.2.1) (i := r.2.2.2.2.2.1) (u := r.2.2.2.2.2.2.1) rfl go
    exact fastStepLoop_12_eq src _ _ _ _ _ _ _ _ prog.1
  · rfl
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

@[noinline] def fastStepLoopAvx2_12 (tok : FeatAvx2) (ssse3 : FeatSsse3) (src : RoBytes) (ip bb bl ix v : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v 4095 t s) :
    FastResult :=
  if g : mustPause src ip 4095 t s a then (t,s,a,fastBitPos ip bl,0) else
  let f := refillFast src ip bb bl
  match e : fastBatch (copyOverlapAvx2 tok ssse3) (copyFarAvx2 tok) f.2.1 f.2.2 ix v 4095 t s a with
  | (t',s',b,x,c,i,u,act) =>
    if go : act = 1 then
      have prog := iteration_progress h g (by rw [near_eq,far_eq] at e; exact e) go
      fastStepLoopAvx2_12 tok ssse3 src f.1 x c i u t' s' b prog.1
    else (t',s',b,fastBitPos f.1 c,act)
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

theorem fastStepLoopAvx2_12_eq (tok : FeatAvx2) (ssse3 : FeatSsse3) (src : RoBytes) (ip bb bl ix v : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v 4095 t s) :
    fastStepLoopAvx2_12 tok ssse3 src ip bb bl ix v t s a h =
    fastStepLoop src ip bb bl ix v 4095 t s a h := by
  rw [fastStepLoopAvx2_12,fastStepLoop]
  split
  · rfl
  rename_i g
  simp only [near_eq,far_eq]
  split
  · rename_i go
    let f := refillFast src ip bb bl
    let r := fastBatch copyOverlap copyFar f.2.1 f.2.2 ix v 4095 t s a
    have prog := iteration_progress h g (t' := r.1) (s' := r.2.1) (b := r.2.2.1)
      (x := r.2.2.2.1) (c := r.2.2.2.2.1) (i := r.2.2.2.2.2.1) (u := r.2.2.2.2.2.2.1) rfl go
    exact fastStepLoopAvx2_12_eq tok ssse3 src _ _ _ _ _ _ _ _ prog.1
  · rfl
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

def Paused (ls ds : List Nat) (src : RoBytes) (i j : UInt64) (a b : LinBuf) :=
  i.toNat ≤ j.toNat ∧ j.toNat ≤ src.data.size*8 ∧ b.Wf ∧
  Advance ls ds 32768 a.toList b.toList (suffixBits src i) (suffixBits src j)

theorem fastStepLoop_sound {src ip bb bl ix v mask t s a t' s' b j ls ds}
    {h : Ready src ip bb bl ix v mask t s}
    (main : MainOK ls ds mask t s) (back : BackOK ds mask t s)
    (e : fastStepLoop src ip bb bl ix v mask t s a h = (t',s',b,j,0)) :
    t' = t ∧ s' = s ∧ (a.Wf → Paused ls ds src (fastBitPos ip bl) j a b) := by
  rw [fastStepLoop] at e
  split at e
  · cases e
    exact ⟨rfl,rfl,fun wf => ⟨Nat.le_refl _,h.reader.pos_le,wf,Advance.refl _ _ _ _ _⟩⟩
  rename_i g
  have ok := iteration_ok h main back g
  generalize run : fastBatch copyOverlap copyFar (refillFast src ip bb bl).2.1 (refillFast src ip bb bl).2.2
    ix v mask t s a = res
  obtain ⟨nt,ns,mid,x,c,i,u,act⟩ := res
  simp only [run] at e ok
  split at e
  · rename_i go
    have prog := iteration_progress h g run go
    rcases ok with fail|⟨rfl,rfl,⟨stop,_⟩|⟨_,ready,lt,step⟩⟩
    · rw [go] at fail;contradiction
    · rw [go] at stop;contradiction
    obtain ⟨ht,hs,more⟩ := fastStepLoop_sound main back e
    refine ⟨ht,hs,fun wf => ?_⟩
    obtain ⟨good,f⟩ := step wf
    obtain ⟨le,bound,wb,next⟩ := more good
    exact ⟨Nat.le_trans (Nat.le_of_lt lt) le,bound,wb,f.trans next⟩
  · cases e
    rcases ok with fail|⟨rfl,rfl,⟨_,rfl,pos⟩|⟨bad,_⟩⟩
    · contradiction
    · rw [pos]
      exact ⟨rfl,rfl,fun wf => ⟨Nat.le_refl _,h.reader.pos_le,wf,Advance.refl _ _ _ _ _⟩⟩
    · contradiction
termination_by src.data.size*8 - (fastBitPos ip bl).toNat
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le prog.2 prog.1.reader.pos_le) prog.2

theorem loaded_ok {src : RoBytes} {i : UInt64} (hs : src.data.size < 2^64)
    (hp : (i >>> 3).toNat + 8 ≤ src.data.size) :
    WindowOK (src.readU64LE (i >>> 3) >>> (i &&& 7)) (suffixBits src i) 57 := by
  have ⟨_,ek⟩ := bitParts i
  have hw : WindowOK (src.readU64LE (i >>> 3))
      (bytesToBits (src.toList.drop (i >>> 3).toNat)) 64 := by
    refine ⟨by rw [bits_len,List.length_drop,RoBytes.toList,toList_size];omega,fun j hj => ?_⟩
    rw [← load8 hs hp,← bitsToNat_take,List.take_take,Nat.min_eq_left hj]
  rw [suffixParts]
  have h := hw.shift (i &&& 7) (by omega) (by omega)
  have le : 57 ≤ 64-(i &&& 7).toNat := by omega
  exact ⟨Nat.le_trans le h.avail,fun _ hj => h.low _ (Nat.le_trans hj le)⟩

def LayoutOK (mask : UInt64) (t : LinBuf) (s : LinU64Buf) :=
  ∃ ls ds, MainOK ls ds mask t s ∧ BackOK ds mask t s

theorem initialReady {src : RoBytes} {i : UInt64} {mask t s} (layout : LayoutOK mask t s)
    (size : src.data.size*8 < 2^64) (hp : (i >>> 3).toNat+15 ≤ src.data.size) :
    let bb := src.readU64LE (i >>> 3) >>> (i &&& 7)
    let ix := mainIndex bb mask
    Ready src ((i >>> 3)+7) bb (56-(i &&& 7)) ix (t.getByte ix).toUInt64 mask t s := by
  obtain ⟨eq,h⟩ := FastReaderOK.init size hp
  refine ⟨h,?_,rfl,rfl,layout⟩
  rw [eq]
  exact (loaded_ok (by omega) (by omega)).narrow (by decide)

@[inline] def dispatchFast (src : RoBytes) (ip bb bl ix v mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v mask t s) :=
  let baseline := fun (_ : Unit) =>
    if eq : mask = 4095 then fastStepLoop_12 src ip bb bl ix v t s a (eq ▸ h)
    else fastStepLoop src ip bb bl ix v mask t s a h
  match Simd.probeAvx2 with
  | some tok =>
    match Simd.probeSsse3 with
    | some ssse3 =>
      if eq : mask = 4095 then fastStepLoopAvx2_12 tok ssse3 src ip bb bl ix v t s a (eq ▸ h)
      else fastStepLoopAvx2 tok ssse3 src ip bb bl ix v mask t s a h
    | none => baseline ()
  | none => baseline ()

theorem dispatchFast_eq (src : RoBytes) (ip bb bl ix v mask : UInt64)
    (t : LinBuf) (s : LinU64Buf) (a : LinBuf) (h : Ready src ip bb bl ix v mask t s) :
    dispatchFast src ip bb bl ix v mask t s a h =
    fastStepLoop src ip bb bl ix v mask t s a h := by
  unfold dispatchFast
  cases Simd.probeAvx2 <;> cases Simd.probeSsse3 <;> dsimp only <;> split
    <;> first | rfl | exact fastStepLoopAvx2_eq .. | (subst mask; exact fastStepLoop_12_eq ..)
              | (subst mask; exact fastStepLoopAvx2_12_eq ..)

def runFast (src : RoBytes) (i mask : UInt64) (t : LinBuf) (s : LinU64Buf)
    (out : LinBuf) (window cap start : UInt64)
    (size : src.data.size*8 < 2^64) (layout : LayoutOK mask t s) : FastResult :=
  let p := i >>> 3
  if g : window = 32768 && start = 0 && 129 ≤ out.len && 15 ≤ src.len &&
      p ≤ src.len-15 && 336 ≤ out.cap && 258 ≤ cap && out.cap-336 ≤ cap-258 &&
      5120 ≤ t.len && 5120 ≤ s.len && mask ≤ 4095 then
    have hp : (i >>> 3).toNat+15 ≤ src.data.size := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at g
      have left := g.1.1.1.1.1.1
      have n : 15 ≤ src.len.toNat := left.1.2
      have le := UInt64.le_iff_toNat_le.mp left.2
      rw [UInt64.toNat_sub_of_le _ _ left.1.2,show (15:UInt64).toNat = 15 from rfl] at le
      rw [← roLen (by omega)]
      unfold p at le;omega
    let r := i &&& 7
    let bb := src.readU64LE p >>> r
    let ix := mainIndex bb mask
    dispatchFast src (p+7) bb (56-r) ix (t.getByte ix).toUInt64 mask t s out
      (initialReady layout size hp)
  else (t,s,out,i,0)

theorem runFast_ok {src i mask t s out window cap start size layout t' s' b j ls ds}
    (main : MainOK ls ds mask t s) (back : BackOK ds mask t s)
    (e : runFast src i mask t s out window cap start size layout = (t',s',b,j,0)) :
    t' = t ∧ s' = s ∧
    ((j = i ∧ b = out) ∨ (window = 32768 ∧ start = 0 ∧ (out.Wf → Paused ls ds src i j out b))) := by
  simp only [runFast] at e
  split at e
  · rename_i g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    rw [dispatchFast_eq] at e
    obtain ⟨rfl,rfl,ok⟩ := fastStepLoop_sound main back e
    have left := g.1.1.1.1.1.1
    have n : 15 ≤ src.len.toNat := left.1.2
    have le := UInt64.le_iff_toNat_le.mp left.2
    rw [UInt64.toNat_sub_of_le _ _ left.1.2,show (15:UInt64).toNat = 15 from rfl] at le
    have len := roLen (b := src) (by omega)
    have pos := (FastReaderOK.init (bitPos := i) size (by omega)).1
    rw [pos] at ok
    exact ⟨rfl,rfl,.inr ⟨left.1.1.1.1,left.1.1.1.2,ok⟩⟩
  · cases e;exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩

theorem layout_preserved {src i mask t s out window cap start size layout t' s' b j}
    (e : runFast src i mask t s out window cap start size layout = (t',s',b,j,0)) :
    LayoutOK mask t' s' := by
  obtain ⟨ls,ds,main,back⟩ := (show LayoutOK mask t s from layout)
  obtain ⟨rfl,rfl,_⟩ := runFast_ok main back e
  exact ⟨_,_,main,back⟩

abbrev CompressedResult := Option (LinU16Buf × LinBuf × LinU64Buf × LinBuf × BitReader)

-- The fast loop may pause immediately. Only grow and retry on strict
-- progress. All other pauses consume one canonical token, including EOB.
def compressedFrom (src : RoBytes) (i mask : UInt64) (codes : LinU16Buf)
    (t : LinBuf) (s : LinU64Buf) (out : LinBuf) (window cap start : UInt64)
    (size : src.data.size*8 < 2^64) (layout : LayoutOK mask t s) : CompressedResult :=
  match run : runFast src i mask t s out window cap start size layout with
  | (t',s',b,j,act) =>
    if pause : act = 0 then
      have valid := layout_preserved (pause ▸ run)
      if _more : b.spare < 336 && i < j then
        match growOutput b cap with
        | none => codes.freeThen (t'.freeThen (s'.freeThen none))
        | some dst => compressedFrom src j mask codes t' s' dst window cap start size valid
      else
        match stepAny src (resumeReader src j) codes b window cap start with
        | none => t'.freeThen (s'.freeThen none)
        | some (c,dst,r,done) =>
          if done then some (c,t',s',dst,r) else
          let k := fastBitPos r.pos r.count
          if _lt : i < k then compressedFrom src k mask c t' s' dst window cap start size valid
          else c.freeThen (t'.freeThen (s'.freeThen (dst.freeThen none)))
    else codes.freeThen (t'.freeThen (s'.freeThen (b.freeThen none)))
termination_by 2^64 - i.toNat
decreasing_by
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at _more
    exact Nat.sub_lt_sub_left i.toNat_lt _more.2
  · exact Nat.sub_lt_sub_left i.toNat_lt _lt

-- Byte-based traversal for inputs whose bit positions cannot fit in a word.
def compressedTail (src : RoBytes) (r : BitReader) (codes : LinU16Buf) (out : LinBuf)
    (window cap start fuel : UInt64) : Option (LinU16Buf × LinBuf × BitReader) :=
  if fuel = 0 then codes.freeThen (out.freeThen none) else
  match stepAny src r codes out window cap start with
  | none => none
  | some (c,b,t,done) =>
    if done then some (c,b,t) else compressedTail src t c b window cap start (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

-- Both decoders thread the linear tables through unchanged. This fact
-- does not require the input to be a well-formed stream.
private theorem symbol_codes {r : BitReader} {src c base c' sym t}
    (e : r.symbol src c base = some (c',sym,t)) : c' = c := by
  simp only [BitReader.symbol] at e
  generalize eq : codeFindInto .. = p at e
  obtain ⟨a,x⟩ := p
  split at e
  · cases e
  cases e
  simpa only [eq] using codeFindInto_fst c base (r.refill src).buf (r.refill src).count

private theorem step_codes {src r c out window cap start c' b t done}
    (e : stepAny src r c out window cap start = some (c',b,t,done)) : c' = c := by
  simp only [stepAny] at e
  split at e
  · cases e
  rename_i a sym u lit
  obtain rfl := symbol_codes lit
  split at e
  · cases e;rfl
  split at e
  · split at e <;> cases e;rfl
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  rename_i a d v dist
  obtain rfl := symbol_codes dist
  split at e
  · cases e
  split at e
  · cases e
  split at e <;> cases e;rfl

private theorem tail_codes {src r c out window cap start fuel c' b t}
    (e : compressedTail src r c out window cap start fuel = some (c',b,t)) : c' = c := by
  rw [compressedTail] at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i next dst u done step
  obtain rfl := step_codes step
  split at e
  · cases e;rfl
  exact tail_codes e
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private theorem compressed_tables {src i mask c t s out window cap start size layout c' t' s' b r}
    (e : compressedFrom src i mask c t s out window cap start size layout = some (c',t',s',b,r)) :
    c' = c ∧ t' = t ∧ s' = s := by
  rw [compressedFrom] at e
  generalize run : runFast src i mask t s out window cap start size layout = result
  obtain ⟨tt,ss,dst,j,act⟩ := result
  simp only [run] at e
  split at e
  case isFalse => cases e
  subst act
  obtain ⟨ls,ds,main,back⟩ := (show LayoutOK mask t s from layout)
  obtain ⟨rfl,rfl,_⟩ := runFast_ok main back run
  split at e
  · rename_i more
    simp only [Bool.and_eq_true,decide_eq_true_eq] at more
    split at e
    · cases e
    have strict := Nat.sub_lt_sub_left i.toNat_lt (UInt64.lt_iff_toNat_lt.mp more.2)
    exact compressed_tables e
  split at e
  · cases e
  rename_i next output u done step
  obtain rfl := step_codes step
  split at e
  · cases e;exact ⟨rfl,rfl,rfl⟩
  split at e
  · rename_i lt
    have strict := Nat.sub_lt_sub_left i.toNat_lt (UInt64.lt_iff_toNat_lt.mp lt)
    exact compressed_tables e
  · cases e
termination_by 2^64-i.toNat
decreasing_by all_goals assumption

abbrev ScratchBlock := Option (InflateScratch × LinBuf × BitReader)

theorem built_layout {a c t s m ready cache} (valid : ∃ ls ds, Built ⟨a,c,t,s,m,ready,cache⟩ ls ds) :
    LayoutOK (fieldMask m) t s := by
  obtain ⟨ls,ds,ok⟩ := valid
  have proof := lookup_ok ok
  dsimp only at proof
  exact ⟨ls,ds,proof⟩

def runCompressed (src : RoBytes) (r : BitReader) (a c : LinU16Buf)
    (t : LinBuf) (s : LinU64Buf) (m : UInt64) (out : LinBuf) (window cap start : UInt64)
    (ready : Bool) (cache : ready = true → m = 12 ∧
      StepTablesSound fixedLitLenLengths fixedDistLengths 12 c t s)
    (valid : ∃ ls ds, Built ⟨a,c,t,s,m,ready,cache⟩ ls ds) : ScratchBlock :=
  if small : src.len < 2305843009213693952 && fitsInput src then
    have size : src.data.size * 8 < 2^64 := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at small
      have le : src.len.toNat < 2305843009213693952 := small.1
      rw [roLen (fitsInput_sound small.2)] at le
      omega
    match run : compressedFrom src (fastBitPos r.pos r.count) (fieldMask m) c t s out window cap start size (built_layout valid) with
    | none => a.freeThen none
    | some (c',t',s',b,u) =>
      some (⟨a,c',t',s',m,ready,by
        obtain ⟨rfl,rfl,rfl⟩ := compressed_tables run
        exact cache⟩,b,u)
  else
    match run : compressedTail src r c out window cap start ((src.len-r.pos)*8 + r.count + 1) with
    | none => a.freeThen (t.freeThen (s.freeThen none))
    | some (c',b,u) => some (⟨a,c',t,s,m,ready,by rw [tail_codes run];exact cache⟩,b,u)

def block (src : RoBytes) (s : BitReader) (out : LinBuf)
    (kind window cap start : UInt64) (sc : InflateScratch) : ScratchBlock :=
  if kind = 0 then
    match stored src s out cap with
    | none => sc.freeThen none
    | some (b,t) => some (sc,b,t)
  else if kind = 3 then sc.freeThen (out.freeThen none) else
  match built : (if kind = 1 then fixed s sc else dynamic src s sc) with
  | none => out.freeThen none
  | some (⟨a,c,l,d,m,ready,cache⟩,t) =>
    runCompressed src t a c l d m out window cap start ready cache (block_tables built)

abbrev RawResult := Option (InflateScratch × LinBuf × UInt64)
abbrev InflateResult := Option (InflateScratch × LinBuf)

def blocks (src : RoBytes) (s : BitReader) (out : LinBuf)
    (window cap fuel start : UInt64) (sc : InflateScratch) : RawResult :=
  if fuel = 0 then sc.freeThen (out.freeThen none) else
  match s.field src 1 0 with
  | none => sc.freeThen (out.freeThen none)
  | some (last,t) =>
    match t.field src 2 0 with
    | none => sc.freeThen (out.freeThen none)
    | some (kind,u) =>
      match block src u out kind window cap start sc with
      | none => none
      | some (sc,b,v) =>
        if last = 1 then some (sc,b,v.used)
        else blocks src v b window cap (fuel-1) start sc
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def inflateAppend (src : RoBytes) (windowMax maxOut : UInt64)
    (sc : InflateScratch) (out : LinBuf) : RawResult :=
  if !fitsInput src then sc.freeThen (out.freeThen none) else
  blocks src ⟨0,0,0⟩ out windowMax maxOut (src.len*8+1) out.len sc

/-- Clear the output, decode one raw stream and return the consumed byte
count alongside both reusable resources. Trailing input is permitted. -/
def inflateRawWithUsedInto (src : RoBytes) (windowMax maxOut : UInt64)
    (sc : InflateScratch) (out : LinBuf) : RawResult :=
  inflateAppend src windowMax maxOut sc out.clear

/-- Decode with a 32 KiB history window, reusing the supplied capacity. -/
def inflateRawInto (src : RoBytes) (maxOut : UInt64) (sc : InflateScratch) (out : LinBuf) :
    InflateResult :=
  match inflateRawWithUsedInto src 32768 maxOut sc out with
  | none => none
  | some (sc,b,_) => some (sc,b)

/-- Estimate four output bytes per input byte, saturating before
multiplication. The allocation must be nonempty even for a zero limit. -/
def initCap (src : RoBytes) (maxOut : UInt64) : UInt64 :=
  let want := if 262144 ≤ src.len then 1048576 else
    if 32768 < src.len*4 then src.len*4 else 32768
  if maxOut = 0 then 1 else if maxOut < want then maxOut else want

def startInflate (src : RoBytes) (maxOut : UInt64) : InflateResult :=
  match InflateScratch.alloc () with
  | none => none
  | some sc =>
    match LinBuf.alloc (initCap src maxOut) with
    | none => sc.freeThen none
    | some out => some (sc,out)

def inflateRawWithUsed (src : RoBytes) (windowMax maxOut : UInt64) :
    Option (LinBuf × UInt64) :=
  match startInflate src maxOut with
  | none => none
  | some (sc,out) =>
    match inflateRawWithUsedInto src windowMax maxOut sc out with
    | none => none
    | some (sc,b,u) => sc.freeThen (some (b,u))

def finishInflate (r : InflateResult) : Option LinBuf :=
  match r with
  | none => none
  | some (sc,out) => sc.freeThen (some out)

def inflateRaw (src : RoBytes) (maxOut : UInt64) : Option LinBuf :=
  match startInflate src maxOut with
  | none => none
  | some (sc,out) => finishInflate (inflateRawInto src maxOut sc out)

theorem payload_read {src r bs u v p spec sym lo hi limit}
    (h : ReaderOK src r bs) (hp : StepProof.Payload spec sym p lo hi limit)
    (hu : hi ≤ 32768) (hm : limit ≤ 15)
    (e : r.field src p.toUInt8.toUInt64 (payloadBase p).toUInt64 = some (v,u)) :
    readExtra (payloadBase p).toNat p.toUInt8.toNat bs =
      some (v.toNat,bs.drop p.toUInt8.toNat) ∧ ReaderOK src u (bs.drop p.toUInt8.toNat) := by
  have ex := field_extra h e (by rw [UInt8.toNat_toUInt64];exact Nat.le_trans hp.width hm)
    (by rw [UInt16.toNat_toUInt64];have := hp.upper;have := Nat.two_pow_pos p.toUInt8.toNat;omega)
  exact ⟨ex.1,ex.2.1⟩

set_option maxHeartbeats 600000 in
theorem stepAny_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src r bs c out window cap c' b t done ls ds}
    (h : ReaderOK src r bs) (wf : History pre out)
    (lit : CodeValid c 0 ls) (dist : CodeValid c 610 ds)
    (e : stepAny src r c out window cap start = some (c',b,t,done)) :
    c' = c ∧ History pre b ∧ ∃ rest, ReaderOK src t rest ∧ rest.length < bs.length ∧
    (if done then ∀ k, bs.length < k →
      compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) window.toNat k
        (chunk pre out) bs = some (chunk pre b,rest)
     else Advance ls ds window.toNat (chunk pre out) (chunk pre b) bs rest) := by
  simp only [stepAny] at e
  split at e
  · cases e
  rename_i codes sym u he
  obtain ⟨rfl,mid,read,ru,short⟩ := symbol_ok h lit he
  split at e
  · rename_i eq
    cases e
    refine ⟨rfl,wf,mid,ru,short,?_⟩
    rw [eq] at read
    change readSymbol _ _ = some (256,mid) at read
    rintro (_|k) hk
    · omega
    rw [compressed_step,read];rfl
  rename_i ne
  split at e
  · rename_i lt
    split at e
    · cases e
    rename_i dst push
    cases e
    obtain ⟨app,good⟩ := literal_ok wf.wf push
    obtain ⟨eq,hist⟩ := wf.append good app
    refine ⟨rfl,hist,mid,ru,short,?_⟩
    rw [eq]
    exact advanceLit lt read short
  rename_i ge
  split at e
  · cases e
  rename_i hi
  have gt : 256 < sym.toNat := UInt64.lt_of_le_of_ne (UInt64.not_lt.mp ge) (Ne.symm ne)
  have pl := StepProof.len_payload (sym := sym) gt (UInt64.not_lt.mp hi)
  split at e
  · cases e
  rename_i n v len
  obtain ⟨ex,rv⟩ := payload_read ru pl (by decide) (by decide) len
  split at e
  · cases e
  rename_i c2 dsym w hd
  obtain ⟨rfl,more,rd,rw',lt⟩ := symbol_ok rv dist hd
  split at e
  · cases e
  rename_i small
  have pd := StepProof.dist_payload (sym := dsym) (UInt64.not_le.mp small)
  split at e
  · cases e
  rename_i d x dis
  obtain ⟨de,rx⟩ := payload_read rw' pd (by decide) (by decide) dis
  split at e
  · cases e
  rename_i dst copy
  cases e
  obtain ⟨bound,ok,hist⟩ := copy_ok base wf copy
  have less : (more.drop (Alphabet.dist.payload dsym).toUInt8.toNat).length < bs.length := by
    rw [List.length_drop] at lt ⊢;omega
  refine ⟨rfl,hist,_,rx,less,advanceMatch gt read ?_ less⟩
  simp only [readMatch,pl.valid,ex,rd,pd.valid,de,guard,bound,ok,ite_true,
    Option.bind_eq_bind,Option.bind,pure]

theorem compressedTail_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src r bs c out window cap fuel c' b t ls ds k}
    (h : ReaderOK src r bs) (wf : History pre out)
    (lit : CodeValid c 0 ls) (dist : CodeValid c 610 ds)
    (e : compressedTail src r c out window cap start fuel = some (c',b,t))
    (hk : bs.length < k) :
    ∃ rest, compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) window.toNat k
      (chunk pre out) bs = some (chunk pre b,rest) ∧ ReaderOK src t rest ∧
      rest.length ≤ bs.length ∧ History pre b := by
  rw [compressedTail] at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i next dst u done step
  obtain ⟨rfl,hist,mid,ru,short,ok⟩ := stepAny_ok base h wf lit dist step
  split at e
  · rename_i yes
    cases e
    rw [ite_eq_left yes] at ok
    exact ⟨mid,ok k hk,ru,by omega,hist⟩
  rename_i no
  rw [ite_eq_right no] at ok
  obtain ⟨j,hj,eq⟩ := ok k hk
  obtain ⟨rest,decode,rt,le,hb⟩ := compressedTail_ok base ru hist lit dist e hj
  exact ⟨rest,eq.trans decode,rt,by omega,hb⟩
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

theorem ReaderOK.position {src s bs} (h : ReaderOK src s bs) (sz : src.data.size*8 < 2^64) :
    (fastBitPos s.pos s.count).toNat = src.data.size*8 - bs.length ∧
    suffixBits src (fastBitPos s.pos s.count) = bs := by
  have hp := h.pos
  have bound := h.bound
  have len := h.length
  have ep : (s.pos*8).toNat = s.pos.toNat*8 := by
    rw [UInt64.toNat_mul,show (8:UInt64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)]
  have ei : (s.pos*8-s.count).toNat = src.data.size*8 - bs.length := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,ep];omega),ep]
    omega
  exact ⟨ei,by rw [suffixBits,fastBitPos,ei];exact h.suffix.symm⟩

theorem suffix_length (src : RoBytes) (i : UInt64) :
    (suffixBits src i).length = src.data.size*8-i.toNat := by
  rw [suffixBits,List.length_drop,bits_len,RoBytes.toList,toList_size]

theorem pause_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src : RoBytes} {i : UInt64} {mask t s out window cap size layout t' s' b j ls ds}
    (hi : i.toNat ≤ src.data.size*8) (wf : History pre out)
    (main : MainOK ls ds mask t s) (back : BackOK ds mask t s)
    (e : runFast src i mask t s out window cap start size layout = (t',s',b,j,0)) :
    t' = t ∧ s' = s ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ src.data.size*8 ∧ History pre b ∧
    Advance ls ds window.toNat (chunk pre out) (chunk pre b) (suffixBits src i) (suffixBits src j) := by
  obtain ⟨rfl,rfl,same|⟨rfl,rfl,fast⟩⟩ := runFast_ok main back e
  · obtain ⟨rfl,rfl⟩ := same
    exact ⟨rfl,rfl,Nat.le_refl _,hi,wf,Advance.refl _ _ _ _ _⟩
  have empty : pre = [] := List.eq_nil_of_length_eq_zero base.symm
  subst pre
  obtain ⟨le,bound,good,adv⟩ := fast wf.wf
  exact ⟨rfl,rfl,le,bound,⟨good,rfl⟩,adv⟩

set_option maxHeartbeats 800000 in
theorem compressedFrom_sound {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src : RoBytes} {i : UInt64} {mask c t s out window cap size layout c' t' s' b r ls ds k}
    (hi : i.toNat ≤ src.data.size*8) (wf : History pre out)
    (lit : CodeValid c 0 ls) (dist : CodeValid c 610 ds)
    (main : MainOK ls ds mask t s) (back : BackOK ds mask t s)
    (e : compressedFrom src i mask c t s out window cap start size layout = some (c',t',s',b,r))
    (hk : (suffixBits src i).length < k) :
    ∃ rest, compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) window.toNat k
      (chunk pre out) (suffixBits src i) = some (chunk pre b,rest) ∧ ReaderOK src r rest ∧
      rest.length ≤ (suffixBits src i).length ∧ History pre b := by
  rw [compressedFrom] at e
  generalize run : runFast src i mask t s out window cap start size layout = result
  obtain ⟨tt,ss,dst,j,act⟩ := result
  simp only [run] at e
  split at e
  case isFalse => cases e
  rename_i pause
  subst act
  obtain ⟨rfl,rfl,le,bound,hist,adv⟩ := pause_ok base hi wf main back run
  have len : (suffixBits src j).length ≤ (suffixBits src i).length := by
    rw [suffix_length,suffix_length];omega
  obtain ⟨n,hn,eq⟩ := adv k hk
  split at e
  · rename_i more
    simp only [Bool.and_eq_true,decide_eq_true_eq] at more
    split at e
    · cases e
    rename_i grown grow
    obtain ⟨good,app,_⟩ := grow_ok hist.wf grow
    have hist' : History pre grown := ⟨good,by rw [chunk,app];exact hist.split⟩
    have strict := Nat.sub_lt_sub_left i.toNat_lt (UInt64.lt_iff_toNat_lt.mp more.2)
    obtain ⟨rest,decode,rd,short,ok⟩ := compressedFrom_sound base bound hist' lit dist main back e hn
    rw [show chunk pre grown = chunk pre dst by rw [chunk,app];rfl] at decode
    exact ⟨rest,eq.trans decode,rd,by omega,ok⟩
  split at e
  · cases e
  rename_i next output u done step
  have reader := resume_ok (src := src) (i := j) (by omega) bound
  obtain ⟨rfl,good,mid,ru,short,ok⟩ := stepAny_ok base reader hist lit dist step
  split at e
  · rename_i yes
    cases e
    rw [ite_eq_left yes] at ok
    exact ⟨mid,eq.trans (ok n hn),ru,by omega,good⟩
  rename_i no
  rw [ite_eq_right no] at ok
  obtain ⟨m,hm,eq'⟩ := ok n hn
  split at e
  case isFalse => cases e
  rename_i lt
  have strict := Nat.sub_lt_sub_left i.toNat_lt (UInt64.lt_iff_toNat_lt.mp lt)
  obtain ⟨pos,suf⟩ := ru.position size
  obtain ⟨rest,decode,rd,small,hb⟩ := compressedFrom_sound base
    (i := fastBitPos u.pos u.count) (by omega) good lit dist main back e (k := m) (by rw [suf];exact hm)
  rw [suf] at decode small
  exact ⟨rest,eq.trans (eq'.trans decode),rd,by omega,hb⟩
termination_by 2^64-i.toNat
decreasing_by all_goals assumption

theorem runCompressed_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src r bs a c t s m out window cap ready cache valid sc' b u ls ds}
    (h : ReaderOK src r bs) (wf : History pre out) (built : Built ⟨a,c,t,s,m,ready,cache⟩ ls ds)
    (e : runCompressed src r a c t s m out window cap start ready cache valid = some (sc',b,u)) :
    ∃ rest, compressedBlock (HuffEnc.canonical ls) (HuffEnc.canonical ds) window.toNat (bs.length+1)
      (chunk pre out) bs = some (chunk pre b,rest) ∧ ReaderOK src u rest ∧
      rest.length ≤ bs.length ∧ History pre b := by
  simp only [runCompressed] at e
  split at e
  · rename_i small
    simp only [Bool.and_eq_true,decide_eq_true_eq] at small
    have le : src.len.toNat < 2305843009213693952 := small.1
    rw [roLen h.size] at le
    have sz : src.data.size*8 < 2^64 := by omega
    obtain ⟨pos,suf⟩ := h.position sz
    have tables := lookup_ok built
    dsimp only at tables
    obtain ⟨main,back⟩ := tables
    split at e
    · cases e
    rename_i c' t' s' dst endReader run
    cases e
    have ok := compressedFrom_sound base (i := fastBitPos r.pos r.count)
      (by omega) wf built.2.lit built.2.dist main back run (k := bs.length+1) (by rw [suf];omega)
    rw [suf] at ok
    exact ok
  · split at e
    · cases e
    rename_i c' dst endReader run
    cases e
    exact compressedTail_ok base h wf built.2.lit built.2.dist run (Nat.lt_succ_self _)

theorem block_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src s bs out kind window cap b t sc sc'} (h : ReaderOK src s bs)
    (wf : History pre out) (hk : UInt64.toNat kind < 4)
    (e : block src s out kind window cap start sc = some (sc',b,t)) :
    ∃ rest, LambekZip.decodeBlock kind.toNat (src.data.size*8) window.toNat (chunk pre out) bs =
      some (chunk pre b,rest) ∧ ReaderOK src t rest ∧ rest.length ≤ bs.length ∧ History pre b := by
  unfold block at e
  unfold LambekZip.decodeBlock
  split at e
  · rename_i eq
    rw [eq]
    split at e
    · cases e
    rename_i a t' he
    cases e
    exact stored_ok h wf he
  rename_i nz
  split at e
  · contradiction
  rename_i n3
  split at e
  · contradiction
  rename_i a c l d m ready cache u tables
  split at tables
  · rename_i eq
    obtain ⟨rfl,built⟩ := fixed_ok tables
    obtain ⟨rest,decode,r,le,wf'⟩ := runCompressed_ok base h wf built e
    refine ⟨rest,?_,r,le,wf'⟩
    rw [eq]
    simp only [UInt64.toNat_one,built.2.lit.built,built.2.dist.built,Option.bind_eq_bind,Option.bind]
    exact decode
  · rename_i n1
    have eq : kind.toNat = 2 := by
      have n0 : kind.toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
      have ne1 : kind.toNat ≠ 1 := fun h => n1 (UInt64.toNat_inj.mp h)
      have ne3 : kind.toNat ≠ 3 := fun h => n3 (UInt64.toNat_inj.mp h)
      omega
    obtain ⟨ls,ds,mid,dyn,built,rm,lm⟩ := dynamic_ok h tables
    obtain ⟨rest,decode,r,le,wf'⟩ := runCompressed_ok base rm wf built e
    refine ⟨rest,?_,r,by omega,wf'⟩
    simp only [eq,dyn,Option.bind_eq_bind,Option.bind]
    exact decode

theorem blocks_ok {pre : List UInt8} {start : UInt64} (base : start.toNat = pre.length)
    {src s bs out window cap fuel b used k sc sc'}
    (h : ReaderOK src s bs) (wf : History pre out)
    (e : blocks src s out window cap fuel start sc = some (sc',b,used)) (hk : fuel.toNat ≤ k) :
    inflateBlocks (src.data.size*8) window.toNat k (chunk pre out) bs =
      some (chunk pre b,used.toNat) ∧ History pre b := by
  induction k generalizing s bs out fuel sc with
  | zero =>
    have hz : fuel = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero hk)
    rw [blocks,ite_eq_left hz] at e
    contradiction
  | succ k ih =>
    rw [blocks] at e
    split at e
    · contradiction
    rename_i nf
    split at e
    · contradiction
    rename_i last t he
    obtain ⟨hl,rt,_⟩ := field_zero h he (by decide)
    split at e
    · contradiction
    rename_i kind u ke
    obtain ⟨kindEq,ru,lt⟩ := field_zero rt ke (by decide)
    split at e
    · contradiction
    rename_i next a v be
    obtain ⟨rest,decode,rv,_,wa⟩ := block_ok base ru wf lt be
    change takeBits 1 bs = _ at hl
    change takeBits 2 (bs.drop (1 : UInt64).toNat) = _ at kindEq
    simp only [inflateBlocks,hl,kindEq,decode,Option.bind_eq_bind,Option.bind]
    split at e
    · rename_i final
      cases e
      rw [final,UInt64.toNat_one,ite_eq_left rfl,rv.aligned.2.1]
      exact ⟨rfl,wa⟩
    rename_i more
    rw [ite_eq_right (show last.toNat ≠ 1 from fun eq => more (UInt64.toNat_inj.mp eq))]
    exact ih rv wa e (by have := pred64_nat nf; omega)

-- Keep the output invariant for the checksums and for concatenating gzip members.
theorem inflateAppend_spec {src windowMax maxOut sc initialOut sc' out used}
    (wf : LinBuf.Wf initialOut)
    (h : inflateAppend src windowMax maxOut sc initialOut = some (sc',out,used)) :
    inflateRawList src.toList windowMax.toNat = some (chunk initialOut.toList out,used.toNat) ∧
      History initialOut.toList out := by
  unfold inflateAppend at h
  split at h
  · contradiction
  rename_i fit
  have hs := fitsInput_sound (src := src) (by simpa using fit)
  have initial : ReaderOK src ⟨0,0,0⟩ (bytesToBits src.toList) := by
    refine ⟨hs,Nat.zero_le _,by decide,Nat.zero_le _,rfl,?_,?_,rfl⟩
    · simp [bits_len,RoBytes.toList]
    · simp [bits_len,RoBytes.toList]
  have fuel : (src.len*8+1).toNat ≤ src.data.size*8+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_mul,roLen hs,UInt64.toNat_one]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add_right (Nat.mod_le ..) 1)
  have base : initialOut.len.toNat = initialOut.toList.length := by
    rw [LinBuf.len_toNat wf,LinBuf.toList,toList_size]
  have ⟨eq,ok⟩ := history_of_eq (pre := initialOut.toList) (xs := []) wf (List.append_nil _).symm
  have result := blocks_ok base initial ok h fuel
  rw [eq] at result
  unfold inflateRawList
  rw [show src.toList.length = src.data.size from toList_size _]
  exact result

theorem inflateRawWithUsedInto_spec {src windowMax maxOut sc initialOut sc' out used}
    (h : inflateRawWithUsedInto src windowMax maxOut sc initialOut = some (sc',out,used)) :
    inflateRawList src.toList windowMax.toNat = some (out.toList,used.toNat) ∧ out.Wf := by
  obtain ⟨raw,hist⟩ := inflateAppend_spec (LinBuf.clear_wf initialOut) h
  rw [LinBuf.clear_toList] at raw
  exact ⟨raw,hist.wf⟩

theorem inflateRawWithUsedInto_sound {src windowMax maxOut sc initialOut sc' out used}
    (h : inflateRawWithUsedInto src windowMax maxOut sc initialOut = some (sc',out,used)) :
    inflateRawList src.toList windowMax.toNat = some (out.toList,used.toNat) :=
  (inflateRawWithUsedInto_spec h).1

theorem inflateRawWithUsed_spec {src windowMax maxOut out used}
    (h : inflateRawWithUsed src windowMax maxOut = some (out,used)) :
    inflateRawList src.toList windowMax.toNat = some (out.toList,used.toNat) ∧ out.Wf := by
  unfold inflateRawWithUsed at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i sc b u he
  rw [InflateScratch.freeThen_eq] at h
  cases h
  exact inflateRawWithUsedInto_spec he

theorem inflateRawWithUsed_sound {src windowMax maxOut out used}
    (h : inflateRawWithUsed src windowMax maxOut = some (out,used)) :
    inflateRawList src.toList windowMax.toNat = some (out.toList,used.toNat) :=
  (inflateRawWithUsed_spec h).1

theorem inflateRawInto_sound {src maxOut sc initialOut sc' out}
    (h : inflateRawInto src maxOut sc initialOut = some (sc',out)) :
    inflateRawSpec src.toByteArray = some out.data := by
  unfold inflateRawInto at h
  split at h
  · contradiction
  rename_i next b used he
  cases h
  have eq := inflateRawWithUsedInto_sound he
  change inflateRawList src.toByteArray.toList 32768 = _ at eq
  simp only [inflateRawSpec,eq,Option.bind_eq_bind,Option.bind,pure,LinBuf.toList,toBytes_list]

theorem finishInflate_ok {r out} (h : finishInflate r = some out) : ∃ sc, r = some (sc,out) := by
  unfold finishInflate at h
  split at h
  · cases h
  rw [InflateScratch.freeThen_eq] at h
  cases h
  exact ⟨_,rfl⟩

theorem inflateRaw_sound {src maxOut out} (h : inflateRaw src maxOut = some out) :
    inflateRawSpec src.toByteArray = some out.data := by
  unfold inflateRaw at h
  split at h
  · cases h
  obtain ⟨_,e⟩ := finishInflate_ok h
  exact inflateRawInto_sound e

end LambekZip
