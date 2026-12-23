import LambekKernel.Env
import LambekKernel.KexpParse

/-! Pure 0-RC streaming parser from lean4export NDJSON (formats 3.1.0 and 3.2.0)
directly into canonical KEXP v1. Zero-copy RoBytes input, strict RFC 8259 JSON,
strict UTF-8 and surrogate-pair validation, lowercase hex ByteArray decoding,
and full cross-validation of inductive ctors/recs and quotient records. -/
namespace LambekKernel.NdjsonParse
open LambekStd Kexp

inductive ParseRes where
  | ok (buf : LinBuf)
  | err (code : UInt64)

private def errReject : UInt64 := 1
private def errDecline : UInt64 := 2
private def errOom : UInt64 := 3

private theorem sub_lt_of_lt {a b : UInt64} (h : a < b) : (b - (a + 1)).toNat < (b - a).toNat := by
  have h1 : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h2 : a.toNat + 1 ≤ b.toNat := h1
  have ha1 : (a + 1).toNat = a.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt h2 b.toNat_lt
  have hle1 : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h1)
  have hle2 : a + 1 ≤ b := UInt64.le_iff_toNat_le.mpr (ha1 ▸ h2)
  rw [UInt64.toNat_sub_of_le b (a + 1) hle2, UInt64.toNat_sub_of_le b a hle1, ha1]
  omega

private theorem step_lt {pos next stop : UInt64} (h1 : pos < next) (h2 : next ≤ stop) :
    (stop - next).toNat < (stop - pos).toNat := by
  have p1 : pos.toNat < next.toNat := UInt64.lt_iff_toNat_lt.mp h1
  have p2 : next.toNat ≤ stop.toNat := UInt64.le_iff_toNat_le.mp h2
  have hle1 : pos ≤ stop := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_lt p1) p2)
  rw [UInt64.toNat_sub_of_le stop next h2, UInt64.toNat_sub_of_le stop pos hle1]
  omega

private def isLineWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 13
private def isAnyWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 10

private def skipWs (r : RoBytes) (pos : UInt64) : UInt64 :=
  if _h : pos < r.len then
    if isLineWs (r.getByte pos) then skipWs r (pos + 1) else pos
  else pos
termination_by (r.len - pos).toNat
decreasing_by exact sub_lt_of_lt _h

private def skipAnyWs (r : RoBytes) (pos : UInt64) : UInt64 :=
  if _h : pos < r.len then
    if isAnyWs (r.getByte pos) then skipAnyWs r (pos + 1) else pos
  else pos
termination_by (r.len - pos).toNat
decreasing_by exact sub_lt_of_lt _h

@[noinline] private def expectByte (r : RoBytes) (pos : UInt64) (ch : UInt8) : Option UInt64 :=
  let p := skipWs r pos
  if p < r.len && r.getByte p == ch then some (p + 1) else none

private def hexValAny (b : UInt8) : UInt32 :=
  if b >= 48 && b <= 57 then (b - 48).toUInt32
  else if b >= 97 && b <= 102 then (b - 87).toUInt32
  else if b >= 65 && b <= 70 then (b - 55).toUInt32
  else NONE_ID

private def hexValLower (b : UInt8) : UInt32 :=
  if b >= 48 && b <= 57 then (b - 48).toUInt32
  else if b >= 97 && b <= 102 then (b - 87).toUInt32
  else NONE_ID

private def parseHex4 (r : RoBytes) (pos : UInt64) : Option UInt32 :=
  if pos + 4 > r.len then none else
  let a := hexValAny (r.getByte pos)
  let b := hexValAny (r.getByte (pos + 1))
  let c := hexValAny (r.getByte (pos + 2))
  let d := hexValAny (r.getByte (pos + 3))
  if a == NONE_ID || b == NONE_ID || c == NONE_ID || d == NONE_ID then none
  else some ((a <<< 12) ||| (b <<< 8) ||| (c <<< 4) ||| d)

private def pushUtf8 (dst : LinBuf) (cp : UInt32) : Option LinBuf :=
  if cp < 0x80 then
    match dst.reserve 1 with
    | none => none
    | some dst => some (dst.push cp.toUInt8)
  else if cp < 0x800 then
    match dst.reserve 2 with
    | none => none
    | some dst =>
      some ((dst.push ((0xc0 : UInt8) ||| (cp >>> 6).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3f).toUInt8))
  else if cp < 0x10000 then
    match dst.reserve 3 with
    | none => none
    | some dst =>
      some (((dst.push ((0xe0 : UInt8) ||| (cp >>> 12).toUInt8)).push
        ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3f).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3f).toUInt8))
  else
    match dst.reserve 4 with
    | none => none
    | some dst =>
      some ((((dst.push ((0xf0 : UInt8) ||| (cp >>> 18).toUInt8)).push
        ((0x80 : UInt8) ||| ((cp >>> 12) &&& 0x3f).toUInt8)).push
        ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3f).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3f).toUInt8))

private inductive BufRes where
  | ok (pos : UInt64) (buf : LinBuf)
  | err (code : UInt64)

private def parseStringLoop (r : RoBytes) (pos : UInt64) (dst : LinBuf) (fuel : UInt64) : BufRes :=
  if fuel = 0 then dst.freeThen (.err errReject) else
  if pos >= r.len then dst.freeThen (.err errReject) else
  let b := r.getByte pos
  if b == 34 then .ok (pos + 1) dst
  else if b < 32 then dst.freeThen (.err errReject)
  else if b == 92 then
    if pos + 1 >= r.len then dst.freeThen (.err errReject) else
    let esc := r.getByte (pos + 1)
    if esc == 117 then -- \uXXXX
      match parseHex4 r (pos + 2) with
      | none => dst.freeThen (.err errReject)
      | some cp =>
        if cp >= 0xd800 && cp <= 0xdbff then
          if pos + 12 > r.len || r.getByte (pos + 6) != 92 || r.getByte (pos + 7) != 117 then
            dst.freeThen (.err errReject)
          else
            match parseHex4 r (pos + 8) with
            | none => dst.freeThen (.err errReject)
            | some lo =>
              if lo < 0xdc00 || lo > 0xdfff then dst.freeThen (.err errReject) else
              let scalar : UInt32 := (0x10000 : UInt32) + ((cp - 0xd800) <<< 10) + (lo - 0xdc00)
              match pushUtf8 dst scalar with
              | none => .err errOom
              | some dst => parseStringLoop r (pos + 12) dst (fuel - 1)
        else if cp >= 0xdc00 && cp <= 0xdfff then dst.freeThen (.err errReject)
        else
          match pushUtf8 dst cp with
          | none => .err errOom
          | some dst => parseStringLoop r (pos + 6) dst (fuel - 1)
    else
      let out : UInt32 :=
        if esc == 34 then 34 else if esc == 92 then 92 else if esc == 47 then 47
        else if esc == 98 then 8 else if esc == 102 then 12 else if esc == 110 then 10
        else if esc == 114 then 13 else if esc == 116 then 9 else NONE_ID
      if out == NONE_ID then dst.freeThen (.err errReject) else
      match dst.reserve 1 with
      | none => .err errOom
      | some dst => parseStringLoop r (pos + 2) (dst.push out.toUInt8) (fuel - 1)
  else
    match dst.reserve 1 with
    | none => .err errOom
    | some dst => parseStringLoop r (pos + 1) (dst.push b) (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[noinline] private def parseStringToBuf (r : RoBytes) (pos : UInt64) (dst : LinBuf) : BufRes :=
  let p := skipWs r pos
  if p >= r.len || r.getByte p != 34 then dst.freeThen (.err errReject)
  else parseStringLoop r (p + 1) dst (r.len - p)

private def scanDigits (r : RoBytes) (pos : UInt64) : UInt64 :=
  if _h : pos < r.len then
    let b := r.getByte pos
    if b >= 48 && b <= 57 then scanDigits r (pos + 1) else pos
  else pos
termination_by (r.len - pos).toNat
decreasing_by exact sub_lt_of_lt _h

private def parseUInt64Digits (r : RoBytes) (pos stop acc : UInt64) : Option UInt64 :=
  if _h : pos < stop then
    let d := (r.getByte pos - 48).toUInt64
    if acc > (0xffffffffffffffff - d) / 10 then none
    else parseUInt64Digits r (pos + 1) stop (acc * 10 + d)
  else some acc
termination_by (stop - pos).toNat
decreasing_by exact sub_lt_of_lt _h

/-- Parse a strict RFC 8259 unsigned integer into UInt64. -/
@[noinline] private def parseUInt64 (r : RoBytes) (pos : UInt64) : Option (UInt64 × UInt64) :=
  let p := skipWs r pos
  if p >= r.len then none else
  let b := r.getByte p
  if b == 48 then
    if p + 1 < r.len && r.getByte (p + 1) >= 48 && r.getByte (p + 1) <= 57 then none
    else some (p + 1, 0)
  else if b >= 49 && b <= 57 then
    let q := scanDigits r (p + 1)
    match parseUInt64Digits r p q 0 with
    | none => none
    | some v => some (q, v)
  else none

@[noinline] private def parseUInt32 (r : RoBytes) (pos : UInt64) : Option (UInt64 × UInt32) :=
  match parseUInt64 r pos with
  | none => none
  | some (q, v) => if v > 0xffffffff then none else some (q, v.toUInt32)

/-- Parse a strict RFC 8259 non-negative integer range (arbitrary precision). -/
private def parseNatRange (r : RoBytes) (pos : UInt64) : Option (UInt64 × UInt64 × UInt64) :=
  let p := skipWs r pos
  if p >= r.len then none else
  let b := r.getByte p
  if b == 48 then
    if p + 1 < r.len && r.getByte (p + 1) >= 48 && r.getByte (p + 1) <= 57 then none
    else some (p + 1, p, 1)
  else if b >= 49 && b <= 57 then
    let q := scanDigits r (p + 1)
    some (q, p, q - p)
  else none

@[noinline] private def parseBool (r : RoBytes) (pos : UInt64) : Option (UInt64 × Bool) :=
  let p := skipWs r pos
  if p + 4 <= r.len && r.readU32LE p == 0x65757274 then some (p + 4, true)
  else if p + 5 <= r.len && r.readU32LE p == 0x736c6166 && r.getByte (p + 4) == 101 then
    some (p + 5, false)
  else none

private def skipString (r : RoBytes) (pos : UInt64) (fuel : UInt64) : Option UInt64 :=
  if fuel = 0 then none else
  if pos >= r.len then none else
  let b := r.getByte pos
  if b == 34 then some (pos + 1)
  else if b < 32 then none
  else if b == 92 then
    if pos + 1 >= r.len then none else
    let esc := r.getByte (pos + 1)
    if esc == 117 then
      match parseHex4 r (pos + 2) with
      | none => none
      | some cp =>
        if cp >= 0xd800 && cp <= 0xdbff then
          if pos + 12 > r.len || r.getByte (pos + 6) != 92 || r.getByte (pos + 7) != 117 then none
          else match parseHex4 r (pos + 8) with
            | none => none
            | some lo =>
              if lo < 0xdc00 || lo > 0xdfff then none else skipString r (pos + 12) (fuel - 1)
        else if cp >= 0xdc00 && cp <= 0xdfff then none
        else skipString r (pos + 6) (fuel - 1)
    else if esc == 34 || esc == 92 || esc == 47 || esc == 98 ||
        esc == 102 || esc == 110 || esc == 114 || esc == 116 then
      skipString r (pos + 2) (fuel - 1)
    else none
  else skipString r (pos + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def skipNumber (r : RoBytes) (pos : UInt64) : Option UInt64 :=
  let p := if pos < r.len && r.getByte pos == 45 then pos + 1 else pos
  if p >= r.len then none else
  let b := r.getByte p
  let q :=
    if b == 48 then
      if p + 1 < r.len && r.getByte (p + 1) >= 48 && r.getByte (p + 1) <= 57 then 0
      else p + 1
    else if b >= 49 && b <= 57 then scanDigits r (p + 1)
    else 0
  if q == 0 then none else
  let q := if q < r.len && r.getByte q == 46 then
      let f := scanDigits r (q + 1)
      if f == q + 1 then 0 else f
    else q
  if q == 0 then none else
  if q < r.len && (r.getByte q == 101 || r.getByte q == 69) then
    let e := q + 1
    let e := if e < r.len && (r.getByte e == 43 || r.getByte e == 45) then e + 1 else e
    let f := scanDigits r e
    if f == e then none else some f
  else some q

mutual
private def skipArray (r : RoBytes) (pos fuel : UInt64) : Option UInt64 :=
  if fuel = 0 then none else
  let p := skipWs r pos
  if p >= r.len then none else
  if r.getByte p == 93 then some (p + 1) else
  skipArrayRest r p (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def skipArrayRest (r : RoBytes) (pos fuel : UInt64) : Option UInt64 :=
  if fuel = 0 then none else
  match skipValue r pos (fuel - 1) with
  | none => none
  | some p =>
    let p := skipWs r p
    if p >= r.len then none else
    let c := r.getByte p
    if c == 93 then some (p + 1)
    else if c == 44 then skipArrayRest r (p + 1) (fuel - 1)
    else none
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def skipObjectRest (r : RoBytes) (pos fuel : UInt64) : Option UInt64 :=
  if fuel = 0 then none else
  let p := skipWs r pos
  if p >= r.len || r.getByte p != 34 then none else
  match skipString r (p + 1) (r.len - p) with
  | none => none
  | some p =>
    match expectByte r p 58 with
    | none => none
    | some p =>
      match skipValue r p (fuel - 1) with
      | none => none
      | some p =>
        let p := skipWs r p
        if p >= r.len then none else
        let c := r.getByte p
        if c == 125 then some (p + 1)
        else if c == 44 then skipObjectRest r (p + 1) (fuel - 1)
        else none
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def skipValue (r : RoBytes) (pos fuel : UInt64) : Option UInt64 :=
  if fuel = 0 then none else
  let p := skipWs r pos
  if p >= r.len then none else
  let b := r.getByte p
  if b == 34 then skipString r (p + 1) (r.len - p)
  else if b == 123 then
    let q := skipWs r (p + 1)
    if q < r.len && r.getByte q == 125 then some (q + 1) else skipObjectRest r q (fuel - 1)
  else if b == 91 then skipArray r (p + 1) (fuel - 1)
  else if b == 116 then -- true
    if p + 4 <= r.len && r.readU32LE p == 0x65757274 then some (p + 4) else none
  else if b == 102 then -- false
    if p + 5 <= r.len && r.readU32LE p == 0x736c6166 && r.getByte (p + 4) == 101 then some (p + 5) else none
  else if b == 110 then -- null
    if p + 4 <= r.len && r.readU32LE p == 0x6c6c756e then some (p + 4) else none
  else skipNumber r p
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)
end

/-! Linear state tables for KEXP construction and ID mapping. -/

structure Tables where
  bytes : LinBuf
  aux : LinU32Vec
  names : LinU32Vec
  levels : LinU32Vec
  exprs : LinU32Vec
  decls : LinU32Vec

structure Maps where
  nameMap : LinU32Vec
  levelMap : LinU32Vec
  exprMap : LinU32Vec
  scratch : LinBuf
  tmp : LinU32Vec

structure State where
  tab : Tables
  maps : Maps
  quotMask : UInt32
  quotNameId : UInt32
  formatVer : UInt32

@[noinline] private def joinTables (bs : LinBuf) (a ns ls es ds : LinU32Vec) : Tables :=
  ⟨bs, a, ns, ls, es, ds⟩

@[noinline] private def joinMaps (nm lm em : LinU32Vec) (sc : LinBuf) (t : LinU32Vec) : Maps :=
  ⟨nm, lm, em, sc, t⟩

@[noinline] private def joinState (tab : Tables) (maps : Maps) (qm qid fv : UInt32) : State :=
  ⟨tab, maps, qm, qid, fv⟩

@[noinline] private def Tables.freeThen {α : Type} (t : Tables) (x : α) : α :=
  let ⟨bs, a, ns, ls, es, ds⟩ := t
  bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen x)))))

@[noinline] private def Maps.freeThen {α : Type} (m : Maps) (x : α) : α :=
  let ⟨nm, lm, em, sc, t⟩ := m
  nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen x))))

@[noinline] private def State.freeThen {α : Type} (s : State) (x : α) : α :=
  let ⟨tab, maps, _, _, _⟩ := s
  tab.freeThen (maps.freeThen x)

private def getFormatVer (s : State) : State × UInt32 :=
  let ⟨tab, maps, qm, qid, fv⟩ := s
  (joinState tab maps qm qid fv, fv)

private def setFormatVer (s : State) (fv : UInt32) : State :=
  let ⟨tab, maps, qm, qid, _⟩ := s
  joinState tab maps qm qid fv

private def getQuotInfo (s : State) : State × UInt32 × UInt32 :=
  let ⟨tab, maps, qm, qid, fv⟩ := s
  (joinState tab maps qm qid fv, qm, qid)

private def setQuotInfo (s : State) (qm qid : UInt32) : State :=
  let ⟨tab, maps, _, _, fv⟩ := s
  joinState tab maps qm qid fv

private inductive StepRes where
  | ok (pos : UInt64) (st : State)
  | err (code : UInt64)

@[noinline] private def rejectStep (s : State) : StepRes :=
  s.freeThen (.err errReject)

private inductive WordRes where
  | ok (pos : UInt64) (st : State) (w : UInt32)
  | err (code : UInt64)

private inductive PairRes where
  | ok (pos : UInt64) (st : State) (a b : UInt32)
  | err (code : UInt64)

private def fillNone (v : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if n = 0 then v else fillNone (v.push NONE_ID) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def mapSet (m : LinU32Vec) (extId : UInt64) (val : UInt32) (maxId : UInt64) :
    Option (LinU32Vec × UInt64) :=
  if extId > maxId || extId > 0x3fffffff then m.freeThen none else
  if extId < m.len then
    if m.get extId != NONE_ID then m.freeThen none
    else some (m.set extId val, 0)
  else
    let extra := extId + 1 - m.len
    match m.reserve extra with
    | none => none
    | some m =>
      let m := fillNone m (extra - 1)
      some (m.push val, 0)

private def mapGet (m : LinU32Vec) (extId : UInt64) : LinU32Vec × UInt32 :=
  let v := if extId < m.len then m.get extId else NONE_ID
  (m, v)

private def lookupName (s : State) (extId : UInt64) : State × UInt32 :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let (nm, id) := mapGet nm extId
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, id)

private def lookupLevel (s : State) (extId : UInt64) : State × UInt32 :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let (lm, id) := mapGet lm extId
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, id)

private def lookupExpr (s : State) (extId : UInt64) : State × UInt32 :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let (em, id) := mapGet em extId
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, id)

@[noinline] private def parseNameId (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseUInt64 r pos with
  | none => s.freeThen (.err errReject)
  | some (p, ext) =>
    let (s, id) := lookupName s ext
    if id == NONE_ID then s.freeThen (.err errReject) else .ok p s id

@[noinline] private def okWord (p : UInt64) (s : State) (w : UInt32) : WordRes :=
  .ok p s w

@[noinline] private def parseNonAnonNameId (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseNameId r pos s with
  | .err c => .err c
  | .ok p s id => if id == 0 then s.freeThen (.err errReject) else okWord p s id

@[noinline] private def parseLevelId (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseUInt64 r pos with
  | none => s.freeThen (.err errReject)
  | some (p, ext) =>
    let (s, id) := lookupLevel s ext
    if id == NONE_ID then s.freeThen (.err errReject) else .ok p s id

@[noinline] private def parseExprId (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseUInt64 r pos with
  | none => s.freeThen (.err errReject)
  | some (p, ext) =>
    let (s, id) := lookupExpr s ext
    if id == NONE_ID then s.freeThen (.err errReject) else .ok p s id

@[noinline] private def parseScratchStr (r : RoBytes) (pos : UInt64) (s : State) : StepRes :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  match parseStringToBuf r pos sc.clear with
  | .err c => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (t.freeThen (.err c)))))
  | .ok p sc => .ok p (joinState tab (joinMaps nm lm em sc t) qm qid fv)

private def bufLow (sc : LinBuf) (i n acc : UInt64) : LinBuf × UInt64 :=
  if n = 0 then (sc, acc) else bufLow sc i (n - 1) ((acc <<< 8) ||| (sc.getByte (i + n - 1)).toUInt64)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def scratchEq (sc : LinBuf) (a b len : UInt64) : LinBuf × Bool :=
  if sc.len != len then (sc, false) else
  let (sc, loOk) :=
    if len >= 8 then (sc, sc.readU64LE 0 == a)
    else
      let (sc, w) := bufLow sc 0 len 0
      (sc, w == a)
  if !loOk then (sc, false) else
  if len <= 8 then (sc, true) else
  let (sc, w) := bufLow sc 8 (len - 8) 0
  (sc, w == b)

@[noinline] private def checkScratch (s : State) (a b len : UInt64) : State × Bool :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let (sc, ok) := scratchEq sc a b len
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, ok)

private def pushAux (s : State) (w : UInt32) : Option State :=
  let ⟨⟨bs, a, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  match a.reserve 1 with
  | none => bs.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (maps.freeThen none)))))
  | some a => some (joinState (joinTables bs (a.push w) ns ls es ds) maps qm qid fv)

private def pushTmp (s : State) (w : UInt32) : Option State :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  match t.reserve 1 with
  | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen none))))
  | some t => some (joinState tab (joinMaps nm lm em sc (t.push w)) qm qid fv)

private def tmpLen (s : State) : State × UInt32 :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let len := t.len.toUInt32
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, len)

private def tmpGet (s : State) (i : UInt32) : State × UInt32 :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let v := t.get i.toUInt64
  (joinState tab (joinMaps nm lm em sc t) qm qid fv, v)

private def tmpSet (s : State) (i v : UInt32) : State :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  joinState tab (joinMaps nm lm em sc (t.set i.toUInt64 v)) qm qid fv

private def auxLen (s : State) : State × UInt32 :=
  let ⟨⟨bs, a, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  let len := a.len.toUInt32
  (joinState (joinTables bs a ns ls es ds) maps qm qid fv, len)

private def auxGet (s : State) (i : UInt32) : State × UInt32 :=
  let ⟨⟨bs, a, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  let v := a.get i.toUInt64
  (joinState (joinTables bs a ns ls es ds) maps qm qid fv, v)

private def parseIdArrayLoop (r : RoBytes) (pos : UInt64) (s : State)
    (kind : UInt32) (toTmp : Bool) (count : UInt32) (fuel : UInt64) : WordRes :=
  -- kind: 0 = non-anon name, 1 = level, 2 = expr
  if fuel = 0 then s.freeThen (.err errReject) else
  let item := if kind == 0 then parseNonAnonNameId r pos s
    else if kind == 1 then parseLevelId r pos s
    else parseExprId r pos s
  match item with
  | .err c => .err c
  | .ok p s id =>
    let pushed := if toTmp then pushTmp s id else pushAux s id
    match pushed with
    | none => .err errOom
    | some s =>
      let p := skipWs r p
      if p >= r.len then s.freeThen (.err errReject) else
      let c := r.getByte p
      if c == 93 then .ok (p + 1) s (count + 1)
      else if c == 44 then parseIdArrayLoop r (p + 1) s kind toTmp (count + 1) (fuel - 1)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] private def parseIdArray (r : RoBytes) (pos : UInt64) (s : State)
    (kind : UInt32) (toTmp : Bool) : PairRes :=
  match expectByte r pos 91 with
  | none => s.freeThen (.err errReject)
  | some p =>
    let (s, off) := if toTmp then tmpLen s else auxLen s
    let p := skipWs r p
    if p >= r.len then s.freeThen (.err errReject) else
    if r.getByte p == 93 then .ok (p + 1) s off 0 else
    match parseIdArrayLoop r p s kind toTmp 0 (r.len - p) with
    | .err c => .err c
    | .ok p s len => .ok p s off len

/-! Arbitrary-precision decimal to minimal little-endian bytes. -/

private def mulAdd10 (limbs : LinU32Vec) (i : UInt64) (carry : UInt64) (fuel : UInt64) :
    Option LinU32Vec :=
  if fuel = 0 then
    if carry == 0 then some limbs else
    match limbs.reserve 1 with
    | none => none
    | some limbs => some (limbs.push carry.toUInt32)
  else
    let cur := (limbs.get i).toUInt64 * 10 + carry
    mulAdd10 (limbs.set i cur.toUInt32) (i + 1) (cur >>> 32) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def decimalToLimbs (sc : LinBuf) (limbs : LinU32Vec) (i n : UInt64) :
    Option (LinBuf × LinU32Vec) :=
  if n = 0 then some (sc, limbs) else
  let b := sc.getByte i
  if b < 48 || b > 57 then sc.freeThen (limbs.freeThen none) else
  let d := (b - 48).toUInt64
  match mulAdd10 limbs 0 d limbs.len with
  | none => sc.freeThen none
  | some limbs => decimalToLimbs sc limbs (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def emitLimbsFull (bs : LinBuf) (limbs : LinU32Vec) (i n : UInt64) : LinBuf × LinU32Vec :=
  if n = 0 then (bs, limbs) else
  emitLimbsFull (bs.writeU32LE (limbs.get i)) limbs (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def emitTailBytes (bs : LinBuf) (w : UInt32) (n : UInt64) : LinBuf :=
  if n = 0 then bs else emitTailBytes (bs.push w.toUInt8) (w >>> 8) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def putSmallLE (bs : LinBuf) (v n : UInt64) : LinBuf :=
  if n = 0 then bs else putSmallLE (bs.push v.toUInt8) (v >>> 8) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Convert decimal digits in `scratch` into minimal LE bytes in `tab.bytes`.
Returns (off, byteLen, lo32, hi32, fitsU63_or_u64Flag):
  smallFlag = 2 if fits u63, 1 if fits u64 only, 0 if > u64. -/
private inductive DecRes where
  | ok (st : State) (off len lo hi small : UInt32)
  | err (code : UInt64)

@[noinline] private def decimalScratchToBytes (s : State) (keepBytesIfSmall : Bool) : DecRes :=
  let ⟨⟨bs, a, ns, ls, es, ds⟩, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let n := sc.len
  if n == 0 || (n > 1 && sc.getByte 0 == 48) then
    bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
      (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen (.err errReject)))))))))))
  else
    match decimalToLimbs sc t.clear 0 n with
    | none => bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
        (nm.freeThen (lm.freeThen (em.freeThen (.err errReject)))))))))
    | some (sc, t) =>
      if t.len == 0 then
        let off := bs.len.toUInt32
        .ok (joinState (joinTables bs a ns ls es ds) (joinMaps nm lm em sc t) qm qid fv) off 0 0 0 2
      else
        let top := t.get (t.len - 1)
        let topBytes : UInt64 :=
          if top == 0 then 0 else if top < 0x100 then 1 else if top < 0x10000 then 2
          else if top < 0x1000000 then 3 else 4
        let byteLen := 4 * (t.len - 1) + topBytes
        let lo := if t.len >= 1 then t.get 0 else 0
        let hi := if t.len >= 2 then t.get 1 else 0
        let small : UInt32 :=
          if byteLen <= 8 && hi < 0x80000000 then 2
          else if byteLen <= 8 then 1
          else 0
        if !keepBytesIfSmall && small >= 1 then
          let off := bs.len.toUInt32
          .ok (joinState (joinTables bs a ns ls es ds) (joinMaps nm lm em sc t) qm qid fv)
            off 0 lo hi small
        else if byteLen > 134217728 || bs.len + byteLen > 0xffffffff then
          bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
            (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen (.err errReject)))))))))))
        else
          let off := bs.len.toUInt32
          match bs.reserve byteLen with
          | none => a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
              (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen (.err errOom))))))))))
          | some bs =>
            let (bs, t) := emitLimbsFull bs t 0 (t.len - 1)
            let bs := emitTailBytes bs top topBytes
            .ok (joinState (joinTables bs a ns ls es ds) (joinMaps nm lm em sc t) qm qid fv)
              off byteLen.toUInt32 lo hi small

private def decodeHexLoop (sc bs : LinBuf) (i n : UInt64) : Option (LinBuf × LinBuf) :=
  if n = 0 then some (sc, bs) else
  let hi := hexValLower (sc.getByte i)
  let lo := hexValLower (sc.getByte (i + 1))
  if hi == NONE_ID || lo == NONE_ID then sc.freeThen (bs.freeThen none) else
  decodeHexLoop sc (bs.push ((hi <<< 4) ||| lo).toUInt8) (i + 2) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] private def hexScratchToBytes (s : State) : Option (State × UInt32 × UInt32) :=
  let ⟨⟨bs, a, ns, ls, es, ds⟩, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  if sc.len % 2 != 0 then
    bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
      (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none))))))))))
  else
    let byteLen := sc.len / 2
    if bs.len + byteLen > 0xffffffff then
      bs.freeThen (a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
        (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none))))))))))
    else
      let off := bs.len.toUInt32
      match bs.reserve byteLen with
      | none => a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
          (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none)))))))))
      | some bs =>
        match decodeHexLoop sc bs 0 byteLen with
        | none => a.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
            (nm.freeThen (lm.freeThen (em.freeThen (t.freeThen none))))))))
        | some (sc, bs) =>
          some (joinState (joinTables bs a ns ls es ds) (joinMaps nm lm em sc t) qm qid fv,
            off, byteLen.toUInt32)

/-! KEXP record emission helpers. -/

private def four (v : LinU32Vec) (a b c d : UInt32) : LinU32Vec :=
  (((v.push a).push b).push c).push d

@[noinline] private def emitName (s : State) (extId : UInt64) (tag parent a b : UInt32) (maxId : UInt64) :
    Option State :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let id := ns.len / 4
  if id >= LOCAL_BIT.toUInt64 then
    bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
      (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none))))))))))
  else
    match ns.reserve 4 with
    | none => bs.freeThen (aux.freeThen (ls.freeThen (es.freeThen (ds.freeThen
        (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none)))))))))
    | some ns =>
      match mapSet nm extId id.toUInt32 maxId with
      | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
          (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none)))))))))
      | some (nm, _) =>
        some (joinState (joinTables bs aux (four ns tag parent a b) ls es ds)
          (joinMaps nm lm em sc t) qm qid fv)

@[noinline] private def emitLevel (s : State) (extId : UInt64) (tag a b : UInt32) (maxId : UInt64) : Option State :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let id := ls.len / 4
  if id >= LOCAL_BIT.toUInt64 then
    bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
      (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none))))))))))
  else
    match ls.reserve 4 with
    | none => bs.freeThen (aux.freeThen (ns.freeThen (es.freeThen (ds.freeThen
        (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (t.freeThen none)))))))))
    | some ls =>
      match mapSet lm extId id.toUInt32 maxId with
      | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
          (nm.freeThen (em.freeThen (sc.freeThen (t.freeThen none)))))))))
      | some (lm, _) =>
        some (joinState (joinTables bs aux ns (four ls tag a b 0) es ds)
          (joinMaps nm lm em sc t) qm qid fv)

@[noinline] private def emitExpr (s : State) (extId : UInt64) (t a b c d e : UInt32) (maxId : UInt64) : Option State :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, ⟨nm, lm, em, sc, tmp⟩, qm, qid, fv⟩ := s
  let id := es.len / 6
  if id >= LOCAL_BIT.toUInt64 then
    bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
      (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (tmp.freeThen none))))))))))
  else
    match es.reserve 6 with
    | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (ds.freeThen
        (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (tmp.freeThen none)))))))))
    | some es =>
      match mapSet em extId id.toUInt32 maxId with
      | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
          (nm.freeThen (lm.freeThen (sc.freeThen (tmp.freeThen none)))))))))
      | some (em, _) =>
        let es := ((four es t a b c).push d).push e
        some (joinState (joinTables bs aux ns ls es ds)
          (joinMaps nm lm em sc tmp) qm qid fv)

@[noinline] private def emitDecl (s : State) (k name lpOff lpLen ty val mA mB : UInt32) : Option State :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  match ds.reserve 8 with
  | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (maps.freeThen none)))))
  | some ds =>
    let ds := four (four ds k name lpOff lpLen) ty val mA mB
    some (joinState (joinTables bs aux ns ls es ds) maps qm qid fv)

@[noinline] private def nameMatchesStr (s : State) (id parent : UInt32) (word len : UInt64) : State × Bool :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  let p := 4 * id.toUInt64
  let hdrOk := id != 0 && p + 4 <= ns.len &&
    ns.get p == NameTag.str && ns.get (p + 1) == parent && (ns.get (p + 3)).toUInt64 == len
  let (bs, ok) :=
    if !hdrOk then (bs, false)
    else
      let (bs, w) := bufLow bs (ns.get (p + 2)).toUInt64 len 0
      (bs, w == word)
  (joinState (joinTables bs aux ns ls es ds) maps qm qid fv, ok)

private def nameParent (s : State) (id : UInt32) : State × UInt32 :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  let p := 4 * id.toUInt64
  let par := if id == 0 || p + 4 > ns.len then NONE_ID else ns.get (p + 1)
  (joinState (joinTables bs aux ns ls es ds) maps qm qid fv, par)

/-! Record parsers. Every object parser accepts keys in any order and rejects
duplicate or unknown keys via a seen-key bitmask. -/

private def parseMetaFormat (r : RoBytes) (pos : UInt64) (s : State) (seen : UInt32) (fuel : UInt64) :
    StepRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isVer) := checkScratch s 0x6e6f6973726576 0 7 -- "version"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let next : StepRes × UInt32 :=
        if isVer then
          if seen &&& 1 != 0 then (s.freeThen (.err errReject), seen) else
          match parseScratchStr r p s with
          | .err c => (.err c, seen)
          | .ok p s =>
            let (s, is32) := checkScratch s 0x302e322e33 0 5 -- "3.2.0"
            let (s, is31) := checkScratch s 0x302e312e33 0 5 -- "3.1.0"
            if is32 then (.ok p (setFormatVer s 2), seen ||| 1)
            else if is31 then (.ok p (setFormatVer s 1), seen ||| 1)
            else (s.freeThen (.err errDecline), seen)
        else
          match skipValue r p (r.len - p) with
          | none => (s.freeThen (.err errReject), seen)
          | some p => (.ok p s, seen)
      match next.1 with
      | .err c => .err c
      | .ok p s =>
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          if next.2 &&& 1 == 0 then s.freeThen (.err errReject) else .ok (p + 1) s
        else if c == 44 then parseMetaFormat r (p + 1) s next.2 (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseMetaObj (r : RoBytes) (pos : UInt64) (s : State) (seen : UInt32) (fuel : UInt64) :
    StepRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isFmt) := checkScratch s 0x74616d726f66 0 6 -- "format"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let next : StepRes × UInt32 :=
        if isFmt then
          if seen &&& 1 != 0 then (s.freeThen (.err errReject), seen) else
          match expectByte r p 123 with
          | none => (s.freeThen (.err errReject), seen)
          | some p => (parseMetaFormat r p s 0 (r.len - p), seen ||| 1)
        else
          match skipValue r p (r.len - p) with
          | none => (s.freeThen (.err errReject), seen)
          | some p => (.ok p s, seen)
      match next.1 with
      | .err c => .err c
      | .ok p s =>
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          if next.2 &&& 1 == 0 then s.freeThen (.err errReject) else .ok (p + 1) s
        else if c == 44 then parseMetaObj r (p + 1) s next.2 (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseBinderInfo (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isDef) := checkScratch s 0x746c7561666564 0 7 -- "default"
    if isDef then .ok p s BinderTag.explicit else
    let (s, isImp) := checkScratch s 0x746963696c706d69 0 8 -- "implicit"
    if isImp then .ok p s BinderTag.implicit else
    let (s, isStr) := checkScratch s 0x6d49746369727473 0x746963696c70 14 -- "strictImplicit"
    if isStr then .ok p s BinderTag.strictImplicit else
    let (s, isInst) := checkScratch s 0x6c706d4974736e69 0x74696369 12 -- "instImplicit"
    if isInst then .ok p s BinderTag.instImplicit else
    s.freeThen (.err errReject)

private def parseNameStrObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen pre off len : UInt32) (fuel : UInt64) :
    StepRes × UInt32 × UInt32 × UInt32 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0)
  | .ok p s =>
    let (s, isPre) := checkScratch s 0x657270 0 3 -- "pre"
    let (s, isStr) := checkScratch s 0x727473 0 3 -- "str"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0)
    | some p =>
      if isPre && seen &&& 1 == 0 then
        match parseNameId r p s with
        | .err c => (.err c, 0, 0, 0)
        | .ok p s id =>
          let seen := seen ||| 1
          let p := skipWs r p
          if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
          let c := r.getByte p
          if c == 125 then
            if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0)
            else (.ok (p + 1) s, id, off, len)
          else if c == 44 then parseNameStrObj r (p + 1) s seen id off len (fuel - 1)
          else (s.freeThen (.err errReject), 0, 0, 0)
      else if isStr && seen &&& 2 == 0 then
        let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
        let start := bs.len
        match parseStringToBuf r p bs with
        | .err c =>
          (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (maps.freeThen (.err c)))))),
           0, 0, 0)
        | .ok p bs =>
          let n := bs.len - start
          if start + n > 0xffffffff then
            (bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
              (maps.freeThen (.err errReject))))))), 0, 0, 0)
          else
            let s := joinState (joinTables bs aux ns ls es ds) maps qm qid fv
            let seen := seen ||| 2
            let p := skipWs r p
            if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
            let c := r.getByte p
            if c == 125 then
              if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0)
              else (.ok (p + 1) s, pre, start.toUInt32, n.toUInt32)
            else if c == 44 then
              parseNameStrObj r (p + 1) s seen pre start.toUInt32 n.toUInt32 (fuel - 1)
            else (s.freeThen (.err errReject), 0, 0, 0)
      else (s.freeThen (.err errReject), 0, 0, 0)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def parseNameNumObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen pre : UInt32) (nStart nLen : UInt64) (fuel : UInt64) :
    StepRes × UInt32 × UInt64 × UInt64 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0)
  | .ok p s =>
    let (s, isPre) := checkScratch s 0x657270 0 3 -- "pre"
    let (s, isI) := checkScratch s 0x69 0 1 -- "i"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0)
    | some p =>
      if isPre && seen &&& 1 == 0 then
        match parseNameId r p s with
        | .err c => (.err c, 0, 0, 0)
        | .ok p s id =>
          let seen := seen ||| 1
          let p := skipWs r p
          if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
          let c := r.getByte p
          if c == 125 then
            if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0) else (.ok (p + 1) s, id, nStart, nLen)
          else if c == 44 then parseNameNumObj r (p + 1) s seen id nStart nLen (fuel - 1)
          else (s.freeThen (.err errReject), 0, 0, 0)
      else if isI && seen &&& 2 == 0 then
        match parseNatRange r p with
        | none => (s.freeThen (.err errReject), 0, 0, 0)
        | some (p, st, ln) =>
          let seen := seen ||| 2
          let p := skipWs r p
          if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
          let c := r.getByte p
          if c == 125 then
            if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0) else (.ok (p + 1) s, pre, st, ln)
          else if c == 44 then parseNameNumObj r (p + 1) s seen pre st ln (fuel - 1)
          else (s.freeThen (.err errReject), 0, 0, 0)
      else (s.freeThen (.err errReject), 0, 0, 0)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def parseConstObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen name off len : UInt32) (fuel : UInt64) : StepRes × UInt32 × UInt32 × UInt32 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0)
  | .ok p s =>
    let (s, isName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, isUs) := checkScratch s 0x7375 0 2 -- "us"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0)
    | some p =>
      if isName && seen &&& 1 == 0 then
        match parseNonAnonNameId r p s with
        | .err c => (.err c, 0, 0, 0)
        | .ok p s id =>
          let seen := seen ||| 1
          let p := skipWs r p
          if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
          let c := r.getByte p
          if c == 125 then
            if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0) else (.ok (p + 1) s, id, off, len)
          else if c == 44 then parseConstObj r (p + 1) s seen id off len (fuel - 1)
          else (s.freeThen (.err errReject), 0, 0, 0)
      else if isUs && seen &&& 2 == 0 then
        match parseIdArray r p s 1 false with
        | .err c => (.err c, 0, 0, 0)
        | .ok p s o l =>
          let seen := seen ||| 2
          let p := skipWs r p
          if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
          let c := r.getByte p
          if c == 125 then
            if seen != 3 then (s.freeThen (.err errReject), 0, 0, 0) else (.ok (p + 1) s, name, o, l)
          else if c == 44 then parseConstObj r (p + 1) s seen name o l (fuel - 1)
          else (s.freeThen (.err errReject), 0, 0, 0)
      else (s.freeThen (.err errReject), 0, 0, 0)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def parseAppObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen fn arg : UInt32) (fuel : UInt64) : PairRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isFn) := checkScratch s 0x6e66 0 2 -- "fn"
    let (s, isArg) := checkScratch s 0x677261 0 3 -- "arg"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      if isFn && seen &&& 1 == 0 then
        match parseExprId r p s with
        | .err c => .err c
        | .ok p s id =>
          let seen := seen ||| 1
          let p := skipWs r p
          if p >= r.len then s.freeThen (.err errReject) else
          let c := r.getByte p
          if c == 125 then if seen != 3 then s.freeThen (.err errReject) else .ok (p + 1) s id arg
          else if c == 44 then parseAppObj r (p + 1) s seen id arg (fuel - 1)
          else s.freeThen (.err errReject)
      else if isArg && seen &&& 2 == 0 then
        match parseExprId r p s with
        | .err c => .err c
        | .ok p s id =>
          let seen := seen ||| 2
          let p := skipWs r p
          if p >= r.len then s.freeThen (.err errReject) else
          let c := r.getByte p
          if c == 125 then if seen != 3 then s.freeThen (.err errReject) else .ok (p + 1) s fn id
          else if c == 44 then parseAppObj r (p + 1) s seen fn id (fuel - 1)
          else s.freeThen (.err errReject)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def parseBinderObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen name bi ty body : UInt32) (fuel : UInt64) :
    StepRes × UInt32 × UInt32 × UInt32 × UInt32 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0, 0)
  | .ok p s =>
    let (s, isName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, isBi) := checkScratch s 0x6e497265646e6962 0x6f66 10 -- "binderInfo"
    let (s, isTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, isBody) := checkScratch s 0x79646f62 0 4 -- "body"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0, 0)
    | some p =>
      let bit : UInt32 := if isName then 1 else if isBi then 2 else if isTy then 4 else if isBody then 8 else 0
      if bit == 0 || seen &&& bit != 0 then (s.freeThen (.err errReject), 0, 0, 0, 0) else
      let res :=
        if isName then parseNameId r p s
        else if isBi then parseBinderInfo r p s
        else parseExprId r p s
      match res with
      | .err c => (.err c, 0, 0, 0, 0)
      | .ok p s v =>
        let name := if isName then v else name
        let bi := if isBi then v else bi
        let ty := if isTy then v else ty
        let body := if isBody then v else body
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0, 0) else
        let c := r.getByte p
        if c == 125 then
          if seen != 15 then (s.freeThen (.err errReject), 0, 0, 0, 0)
          else (.ok (p + 1) s, name, bi, ty, body)
        else if c == 44 then parseBinderObj r (p + 1) s seen name bi ty body (fuel - 1)
        else (s.freeThen (.err errReject), 0, 0, 0, 0)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseLetObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen name ty val body nd : UInt32) (fuel : UInt64) :
    StepRes × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0, 0, 0)
  | .ok p s =>
    let (s, isName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, isTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, isVal) := checkScratch s 0x65756c6176 0 5 -- "value"
    let (s, isBody) := checkScratch s 0x79646f62 0 4 -- "body"
    let (s, isNd) := checkScratch s 0x7065646e6f6e 0 6 -- "nondep"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0, 0, 0)
    | some p =>
      let bit : UInt32 :=
        if isName then 1 else if isTy then 2 else if isVal then 4 else if isBody then 8
        else if isNd then 16 else 0
      if bit == 0 || seen &&& bit != 0 then (s.freeThen (.err errReject), 0, 0, 0, 0, 0) else
      let res : WordRes :=
        if isName then parseNameId r p s
        else if isNd then
          match parseBool r p with
          | none => s.freeThen (.err errReject)
          | some (p, b) => .ok p s (if b then 1 else 0)
        else parseExprId r p s
      match res with
      | .err c => (.err c, 0, 0, 0, 0, 0)
      | .ok p s v =>
        let name := if isName then v else name
        let ty := if isTy then v else ty
        let val := if isVal then v else val
        let body := if isBody then v else body
        let nd := if isNd then v else nd
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0, 0, 0) else
        let c := r.getByte p
        if c == 125 then
          if seen != 31 then (s.freeThen (.err errReject), 0, 0, 0, 0, 0)
          else (.ok (p + 1) s, name, ty, val, body, nd)
        else if c == 44 then parseLetObj r (p + 1) s seen name ty val body nd (fuel - 1)
        else (s.freeThen (.err errReject), 0, 0, 0, 0, 0)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseProjObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen name idx obj : UInt32) (fuel : UInt64) : StepRes × UInt32 × UInt32 × UInt32 :=
  if fuel = 0 then (s.freeThen (.err errReject), 0, 0, 0) else
  match parseScratchStr r pos s with
  | .err c => (.err c, 0, 0, 0)
  | .ok p s =>
    let (s, isTn) := checkScratch s 0x656d614e65707974 0 8 -- "typeName"
    let (s, isIdx) := checkScratch s 0x786469 0 3 -- "idx"
    let (s, isSt) := checkScratch s 0x746375727473 0 6 -- "struct"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), 0, 0, 0)
    | some p =>
      let bit : UInt32 := if isTn then 1 else if isIdx then 2 else if isSt then 4 else 0
      if bit == 0 || seen &&& bit != 0 then (s.freeThen (.err errReject), 0, 0, 0) else
      let res : WordRes :=
        if isTn then parseNonAnonNameId r p s
        else if isIdx then
          match parseUInt32 r p with
          | none => s.freeThen (.err errReject)
          | some (p, v) => .ok p s v
        else parseExprId r p s
      match res with
      | .err c => (.err c, 0, 0, 0)
      | .ok p s v =>
        let name := if isTn then v else name
        let idx := if isIdx then v else idx
        let obj := if isSt then v else obj
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then (s.freeThen (.err errReject), 0, 0, 0) else
        let c := r.getByte p
        if c == 125 then
          if seen != 7 then (s.freeThen (.err errReject), 0, 0, 0) else (.ok (p + 1) s, name, idx, obj)
        else if c == 44 then parseProjObj r (p + 1) s seen name idx obj (fuel - 1)
        else (s.freeThen (.err errReject), 0, 0, 0)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseHints (r : RoBytes) (pos : UInt64) (s : State) : PairRes :=
  let p := skipWs r pos
  if p >= r.len then s.freeThen (.err errReject) else
  if r.getByte p == 34 then
    match parseScratchStr r p s with
    | .err c => .err c
    | .ok p s =>
      let (s, isOp) := checkScratch s 0x65757161706f 0 6 -- "opaque"
      if isOp then .ok p s hintOpaque 0 else
      let (s, isAb) := checkScratch s 0x766572626261 0 6 -- "abbrev"
      if isAb then .ok p s hintAbbrev 0 else
      s.freeThen (.err errReject)
  else if r.getByte p == 123 then
    match parseScratchStr r (p + 1) s with
    | .err c => .err c
    | .ok p s =>
      let (s, isReg) := checkScratch s 0x72616c75676572 0 7 -- "regular"
      if !isReg then s.freeThen (.err errReject) else
      match expectByte r p 58 with
      | none => s.freeThen (.err errReject)
      | some p =>
        match parseUInt32 r p with
        | none => s.freeThen (.err errReject)
        | some (p, h) =>
          match expectByte r p 125 with
          | none => s.freeThen (.err errReject)
          | some p => .ok p s hintRegular h
  else s.freeThen (.err errReject)

private def parseSafety (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isSafe) := checkScratch s 0x65666173 0 4 -- "safe"
    if isSafe then .ok p s safetySafe else
    let (s, isUnsafe) := checkScratch s 0x656661736e75 0 6 -- "unsafe"
    if isUnsafe then .ok p s safetyUnsafe else
    let (s, isPart) := checkScratch s 0x6c616974726170 0 7 -- "partial"
    if isPart then .ok p s safetyPartial else
    s.freeThen (.err errReject)

@[noinline] private def simpleDeclBit (kind : UInt32)
    (isName isLp isTy isVal isHints isSafety isUns isAll : Bool) : UInt32 :=
  if isName then 1
  else if isLp then 2
  else if isTy then 4
  else if kind == DeclKind.ax then
    if isUns then 64 else 0
  else if kind == DeclKind.defn then
    if isVal then 8
    else if isHints then 16
    else if isSafety then 32
    else if isAll then 128
    else 0
  else if kind == DeclKind.thm then
    if isVal then 8
    else if isAll then 128
    else 0
  else
    if isVal then 8
    else if isUns then 64
    else if isAll then 128
    else 0

private def parseSimpleDeclObj (r : RoBytes) (pos : UInt64) (s : State) (kind : UInt32)
    (seen name lpOff lpLen ty val hint safety height isUnsafe : UInt32) (fuel : UInt64) : StepRes :=
  -- kind: DeclKind.ax (0), defn (1), thm (2), opaqueDecl (3)
  if fuel = 0 then rejectStep s else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, isLp) := checkScratch s 0x7261506c6576656c 0x736d61 11 -- "levelParams"
    let (s, isTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, isVal) := checkScratch s 0x65756c6176 0 5 -- "value"
    let (s, isHints) := checkScratch s 0x73746e6968 0 5 -- "hints"
    let (s, isSafety) := checkScratch s 0x797465666173 0 6 -- "safety"
    let (s, isUns) := checkScratch s 0x656661736e557369 0 8 -- "isUnsafe"
    let (s, isAll) := checkScratch s 0x6c6c61 0 3 -- "all"
    match expectByte r p 58 with
    | none => rejectStep s
    | some p =>
      let bit := simpleDeclBit kind isName isLp isTy isVal isHints isSafety isUns isAll
      if bit == 0 || seen &&& bit != 0 then rejectStep s else
      let next : StepRes × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
        if isName then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s v => (.ok p s, v, lpOff, lpLen, ty, val, hint, safety, height, isUnsafe)
        else if isLp then
          match parseIdArray r p s 0 false with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s o l => (.ok p s, name, o, l, ty, val, hint, safety, height, isUnsafe)
        else if isTy then
          match parseExprId r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s v => (.ok p s, name, lpOff, lpLen, v, val, hint, safety, height, isUnsafe)
        else if isVal then
          match parseExprId r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s v => (.ok p s, name, lpOff, lpLen, ty, v, hint, safety, height, isUnsafe)
        else if isHints then
          match parseHints r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s h ht => (.ok p s, name, lpOff, lpLen, ty, val, h, safety, ht, isUnsafe)
        else if isSafety then
          match parseSafety r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s sf => (.ok p s, name, lpOff, lpLen, ty, val, hint, sf, height, isUnsafe)
        else if isUns then
          match parseBool r p with
          | none => (rejectStep s, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | some (p, b) => (.ok p s, name, lpOff, lpLen, ty, val, hint, safety, height, if b then 1 else 0)
        else
          -- "all": validate array of non-anon name IDs (discard into tmp)
          let ⟨tab, ⟨nm, lm, em, sc, tmp⟩, qm, qid, fv⟩ := s
          match parseIdArray r p (joinState tab (joinMaps nm lm em sc tmp.clear) qm qid fv) 0 true with
          | .err c => (.err c, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          | .ok p s _ _ => (.ok p s, name, lpOff, lpLen, ty, val, hint, safety, height, isUnsafe)
      let (res, name, lpOff, lpLen, ty, val, hint, safety, height, isUnsafe) := next
      match res with
      | .err c => .err c
      | .ok p s =>
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then rejectStep s else
        let c := r.getByte p
        if c == 125 then
          let req : UInt32 :=
            if kind == DeclKind.ax then 1 ||| 2 ||| 4 ||| 64
            else if kind == DeclKind.defn then 1 ||| 2 ||| 4 ||| 8 ||| 16 ||| 32
            else if kind == DeclKind.thm then 1 ||| 2 ||| 4 ||| 8
            else 1 ||| 2 ||| 4 ||| 8 ||| 64
          if seen &&& req != req then rejectStep s else
          let metaA := if kind == DeclKind.defn then hint ||| (safety <<< safetyShift)
            else if kind == DeclKind.ax || kind == DeclKind.opaqueDecl then isUnsafe else 0
          let metaB := if kind == DeclKind.defn then height else 0
          match emitDecl s kind name lpOff lpLen ty val metaA metaB with
          | none => .err errOom
          | some s => .ok (p + 1) s
        else if c == 44 then
          parseSimpleDeclObj r (p + 1) s kind seen name lpOff lpLen ty val hint safety height isUnsafe (fuel - 1)
        else rejectStep s
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseQuotObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen qKind name lpOff lpLen ty : UInt32) (fuel : UInt64) : StepRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, isKind) := checkScratch s 0x646e696b 0 4 -- "kind"
    let (s, isName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, isLp) := checkScratch s 0x7261506c6576656c 0x736d61 11 -- "levelParams"
    let (s, isTy) := checkScratch s 0x65707974 0 4 -- "type"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let bit : UInt32 := if isKind then 1 else if isName then 2 else if isLp then 4 else if isTy then 8 else 0
      if bit == 0 || seen &&& bit != 0 then s.freeThen (.err errReject) else
      let res : StepRes × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
        if isKind then
          match parseScratchStr r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0)
          | .ok p s =>
            let (s, isT) := checkScratch s 0x65707974 0 4 -- "type"
            let (s, isC) := checkScratch s 0x726f7463 0 4 -- "ctor"
            let (s, isL) := checkScratch s 0x7466696c 0 4 -- "lift"
            let (s, isI) := checkScratch s 0x646e69 0 3 -- "ind"
            let k : UInt32 := if isT then 1 else if isC then 2 else if isL then 4 else if isI then 8 else 0
            if k == 0 then (s.freeThen (.err errReject), 0, 0, 0, 0, 0)
            else (.ok p s, k, name, lpOff, lpLen, ty)
        else if isName then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0)
          | .ok p s v => (.ok p s, qKind, v, lpOff, lpLen, ty)
        else if isLp then
          match parseIdArray r p s 0 false with
          | .err c => (.err c, 0, 0, 0, 0, 0)
          | .ok p s o l => (.ok p s, qKind, name, o, l, ty)
        else
          match parseExprId r p s with
          | .err c => (.err c, 0, 0, 0, 0, 0)
          | .ok p s v => (.ok p s, qKind, name, lpOff, lpLen, v)
      let (res, qKind, name, lpOff, lpLen, ty) := res
      match res with
      | .err c => .err c
      | .ok p s =>
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          let (s, qm, qidOld) := getQuotInfo s
          if seen != 15 || qm &&& qKind != 0 then s.freeThen (.err errReject) else
          if qm == 0 && qKind != 1 then s.freeThen (.err errReject) else
          let expLp : UInt32 := if qKind == 4 then 2 else 1
          if lpLen != expLp then s.freeThen (.err errReject) else
          let (s, qid, nameOk) :=
            if qKind == 1 then
              let (s, ok) := nameMatchesStr s name 0 0x746f7551 4 -- "Quot"
              (s, name, ok)
            else
              let (s, ok) :=
                if qidOld == NONE_ID then (s, false)
                else if qKind == 2 then nameMatchesStr s name qidOld 0x6b6d 2 -- "mk"
                else if qKind == 4 then nameMatchesStr s name qidOld 0x7466696c 4 -- "lift"
                else nameMatchesStr s name qidOld 0x646e69 3 -- "ind"
              (s, qidOld, ok)
          if !nameOk || qid == NONE_ID then s.freeThen (.err errReject) else
          let first := qm == 0
          let s := setQuotInfo s (qm ||| qKind) qid
          if !first then .ok (p + 1) s else
          match emitDecl s DeclKind.quot qid lpOff 1 ty 0 0 0 with
          | none => .err errOom
          | some s => .ok (p + 1) s
        else if c == 44 then parseQuotObj r (p + 1) s seen qKind name lpOff lpLen ty (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

/-! Inductive block parsing and strict types/ctors/recs cross-validation.
Each parsed record is stored as a fixed-size header inside `maps.tmp`, chained
via its `prev` link so arbitrarily many mutual types/ctors/recs need zero extra buffers. -/

namespace IndTypeRec
def prev : UInt32 := 0
def name : UInt32 := 1
def ty : UInt32 := 2
def lpOff : UInt32 := 3
def lpLen : UInt32 := 4
def numParams : UInt32 := 5
def numIndices : UInt32 := 6
def numNested : UInt32 := 7
def allOff : UInt32 := 8
def allLen : UInt32 := 9
def ctorsOff : UInt32 := 10
def ctorsLen : UInt32 := 11
def isUnsafe : UInt32 := 12
def flags : UInt32 := 13
def size : UInt32 := 14
end IndTypeRec

namespace IndCtorRec
def prev : UInt32 := 0
def name : UInt32 := 1
def ty : UInt32 := 2
def induct : UInt32 := 3
def cidx : UInt32 := 4
def numParams : UInt32 := 5
def lpLen : UInt32 := 6
def isUnsafe : UInt32 := 7
def used : UInt32 := 8
def size : UInt32 := 9
end IndCtorRec

namespace IndRecRec
def prev : UInt32 := 0
def name : UInt32 := 1
def lpLen : UInt32 := 2
def numParams : UInt32 := 3
def numIndices : UInt32 := 4
def numMotives : UInt32 := 5
def numMinors : UInt32 := 6
def nrules : UInt32 := 7
def isK : UInt32 := 8
def isUnsafe : UInt32 := 9
def allOff : UInt32 := 10
def allLen : UInt32 := 11
def size : UInt32 := 12
end IndRecRec

private structure TypeAcc where
  seen : UInt32 := 0
  name : UInt32 := 0
  ty : UInt32 := 0
  lpOff : UInt32 := 0
  lpLen : UInt32 := 0
  numParams : UInt32 := 0
  numIndices : UInt32 := 0
  numNested : UInt32 := 0
  allOff : UInt32 := 0
  allLen : UInt32 := 0
  ctorsOff : UInt32 := 0
  ctorsLen : UInt32 := 0
  isUnsafe : UInt32 := 0
  flags : UInt32 := 0

private def parseIndTypeObj (r : RoBytes) (pos : UInt64) (s : State) (acc : TypeAcc)
    (prev : UInt32) (fuel : UInt64) : WordRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, kName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, kLp) := checkScratch s 0x7261506c6576656c 0x736d61 11 -- "levelParams"
    let (s, kTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, kNp) := checkScratch s 0x6d617261506d756e 0x73 9 -- "numParams"
    let (s, kNi) := checkScratch s 0x6369646e496d756e 0x7365 10 -- "numIndices"
    let (s, kAll) := checkScratch s 0x6c6c61 0 3 -- "all"
    let (s, kCtors) := checkScratch s 0x73726f7463 0 5 -- "ctors"
    let (s, kNn) := checkScratch s 0x657473654e6d756e 0x64 9 -- "numNested"
    let (s, kRec) := checkScratch s 0x6365527369 0 5 -- "isRec"
    let (s, kUns) := checkScratch s 0x656661736e557369 0 8 -- "isUnsafe"
    let (s, kImp) := checkScratch s 0x646572706d497369 0x65766974616369 15 -- "isImpredicative"
    let (s, kK) := checkScratch s 0x4b7369 0 3 -- "isK"
    let (s, kProj) := checkScratch s 0x656a6f7250736168 0x736e6f697463 14 -- "hasProjections"
    let (s, kEta) := checkScratch s 0x617445736168 0 6 -- "hasEta"
    let (s, kLarge) := checkScratch s 0x656772614c736168 0x6d696c45 12 -- "hasLargeElim"
    let (s, kRefl) := checkScratch s 0x78656c6665527369 0x657669 11 -- "isReflexive"
    let (s, fv) := getFormatVer s
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let bit : UInt32 :=
        if kName then 1 else if kLp then 2 else if kTy then 4 else if kNp then 8
        else if kNi then 16 else if kAll then 32 else if kCtors then 64 else if kNn then 128
        else if kRec then 256 else if kUns then 512 else if kImp then 1024 else if kK then 2048
        else if kProj then 4096 else if kEta then 8192 else if kLarge then 16384
        else if kRefl && fv == 1 then 32768 else 0
      if bit == 0 || acc.seen &&& bit != 0 then s.freeThen (.err errReject) else
      let next : StepRes × TypeAcc :=
        if kName then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with name := v})
        else if kLp then
          match parseIdArray r p s 0 false with
          | .err c => (.err c, acc) | .ok p s o l => (.ok p s, {acc with lpOff := o, lpLen := l})
        else if kTy then
          match parseExprId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with ty := v})
        else if kNp then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numParams := v})
        else if kNi then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numIndices := v})
        else if kNn then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numNested := v})
        else if kAll then
          match parseIdArray r p s 0 true with
          | .err c => (.err c, acc) | .ok p s o l => (.ok p s, {acc with allOff := o, allLen := l})
        else if kCtors then
          match parseIdArray r p s 0 true with
          | .err c => (.err c, acc) | .ok p s o l => (.ok p s, {acc with ctorsOff := o, ctorsLen := l})
        else
          match parseBool r p with
          | none => (s.freeThen (.err errReject), acc)
          | some (p, b) =>
            let acc :=
              if kUns then {acc with isUnsafe := if b then 1 else 0}
              else if kImp && b then {acc with flags := acc.flags ||| InductFlags.isImpredicative}
              else if kK && b then {acc with flags := acc.flags ||| InductFlags.isK}
              else if kProj && b then {acc with flags := acc.flags ||| InductFlags.hasProjections}
              else if kEta && b then {acc with flags := acc.flags ||| InductFlags.hasEta}
              else if kLarge && b then {acc with flags := acc.flags ||| InductFlags.hasLargeElim}
              else acc
            (.ok p s, acc)
      match next.1 with
      | .err c => .err c
      | .ok p s =>
        let acc := {next.2 with seen := acc.seen ||| bit}
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          let baseReq : UInt32 := 1 ||| 2 ||| 4 ||| 8 ||| 16 ||| 32 ||| 64 ||| 128 ||| 256 ||| 512
          let flReq : UInt32 := 1024 ||| 2048 ||| 4096 ||| 8192 ||| 16384
          if acc.seen &&& baseReq != baseReq then s.freeThen (.err errReject) else
          if acc.seen &&& flReq != flReq then
            let (s, fv) := getFormatVer s
            s.freeThen (.err (if fv == 1 then errDecline else errReject))
          else
            let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
            let off := t.len.toUInt32
            match t.reserve IndTypeRec.size.toUInt64 with
            | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (.err errOom)))))
            | some t =>
              let t := four (four (four t prev acc.name acc.ty acc.lpOff)
                acc.lpLen acc.numParams acc.numIndices acc.numNested)
                acc.allOff acc.allLen acc.ctorsOff acc.ctorsLen
              let t := (t.push acc.isUnsafe).push acc.flags
              .ok (p + 1) (joinState tab (joinMaps nm lm em sc t) qm qid fv) off
        else if c == 44 then parseIndTypeObj r (p + 1) s acc prev (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseIndTypesLoop (r : RoBytes) (pos : UInt64) (s : State)
    (prev count : UInt32) (fuel : UInt64) : PairRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match expectByte r pos 123 with
  | none => s.freeThen (.err errReject)
  | some p =>
    match parseIndTypeObj r p s {} prev (r.len - p) with
    | .err c => .err c
    | .ok p s node =>
      let p := skipWs r p
      if p >= r.len then s.freeThen (.err errReject) else
      let c := r.getByte p
      if c == 93 then .ok (p + 1) s node (count + 1)
      else if c == 44 then parseIndTypesLoop r (p + 1) s node (count + 1) (fuel - 1)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private structure CtorAcc where
  seen : UInt32 := 0
  name : UInt32 := 0
  ty : UInt32 := 0
  induct : UInt32 := 0
  cidx : UInt32 := 0
  numParams : UInt32 := 0
  lpLen : UInt32 := 0
  isUnsafe : UInt32 := 0

private def parseIndCtorObj (r : RoBytes) (pos : UInt64) (s : State) (acc : CtorAcc)
    (prev : UInt32) (fuel : UInt64) : WordRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, kName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, kLp) := checkScratch s 0x7261506c6576656c 0x736d61 11 -- "levelParams"
    let (s, kTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, kInd) := checkScratch s 0x746375646e69 0 6 -- "induct"
    let (s, kCidx) := checkScratch s 0x78646963 0 4 -- "cidx"
    let (s, kNp) := checkScratch s 0x6d617261506d756e 0x73 9 -- "numParams"
    let (s, kNf) := checkScratch s 0x646c6569466d756e 0x73 9 -- "numFields"
    let (s, kUns) := checkScratch s 0x656661736e557369 0 8 -- "isUnsafe"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let bit : UInt32 :=
        if kName then 1 else if kLp then 2 else if kTy then 4 else if kInd then 8
        else if kCidx then 16 else if kNp then 32 else if kNf then 64 else if kUns then 128 else 0
      if bit == 0 || acc.seen &&& bit != 0 then s.freeThen (.err errReject) else
      let next : StepRes × CtorAcc :=
        if kName then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with name := v})
        else if kLp then
          match parseIdArray r p s 0 true with
          | .err c => (.err c, acc) | .ok p s _ l => (.ok p s, {acc with lpLen := l})
        else if kTy then
          match parseExprId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with ty := v})
        else if kInd then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with induct := v})
        else if kCidx then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with cidx := v})
        else if kNp then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numParams := v})
        else if kNf then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, _) => (.ok p s, acc)
        else
          match parseBool r p with
          | none => (s.freeThen (.err errReject), acc)
          | some (p, b) => (.ok p s, {acc with isUnsafe := if b then 1 else 0})
      match next.1 with
      | .err c => .err c
      | .ok p s =>
        let acc := {next.2 with seen := acc.seen ||| bit}
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          if acc.seen != (255 : UInt32) then s.freeThen (.err errReject) else
          let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
          let off := t.len.toUInt32
          match t.reserve IndCtorRec.size.toUInt64 with
          | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (.err errOom)))))
          | some t =>
            let t := (four (four t prev acc.name acc.ty acc.induct)
              acc.cidx acc.numParams acc.lpLen acc.isUnsafe).push 0
            .ok (p + 1) (joinState tab (joinMaps nm lm em sc t) qm qid fv) off
        else if c == 44 then parseIndCtorObj r (p + 1) s acc prev (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseIndCtorsLoop (r : RoBytes) (pos : UInt64) (s : State)
    (prev count : UInt32) (fuel : UInt64) : PairRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match expectByte r pos 123 with
  | none => s.freeThen (.err errReject)
  | some p =>
    match parseIndCtorObj r p s {} prev (r.len - p) with
    | .err c => .err c
    | .ok p s node =>
      let p := skipWs r p
      if p >= r.len then s.freeThen (.err errReject) else
      let c := r.getByte p
      if c == 93 then .ok (p + 1) s node (count + 1)
      else if c == 44 then parseIndCtorsLoop r (p + 1) s node (count + 1) (fuel - 1)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseRuleObj (r : RoBytes) (pos : UInt64) (s : State) (seen : UInt32) (fuel : UInt64) :
    StepRes :=
  if fuel = 0 then rejectStep s else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, kCtor) := checkScratch s 0x726f7463 0 4 -- "ctor"
    let (s, kNf) := checkScratch s 0x73646c6569666e 0 7 -- "nfields"
    let (s, kRhs) := checkScratch s 0x736872 0 3 -- "rhs"
    match expectByte r p 58 with
    | none => rejectStep s
    | some p =>
      let bit : UInt32 := if kCtor then 1 else if kNf then 2 else if kRhs then 4 else 0
      if bit == 0 || seen &&& bit != 0 then rejectStep s else
      let res : StepRes :=
        if kCtor then
          match parseNonAnonNameId r p s with
          | .err c => .err c | .ok p s _ => .ok p s
        else if kNf then
          match parseUInt32 r p with
          | none => rejectStep s | some (p, _) => .ok p s
        else
          match parseExprId r p s with
          | .err c => .err c | .ok p s _ => .ok p s
      match res with
      | .err c => .err c
      | .ok p s =>
        let seen := seen ||| bit
        let p := skipWs r p
        if p >= r.len then rejectStep s else
        let c := r.getByte p
        if c == 125 then
          if seen != 7 then rejectStep s else .ok (p + 1) s
        else if c == 44 then parseRuleObj r (p + 1) s seen (fuel - 1)
        else rejectStep s
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseRulesLoop (r : RoBytes) (pos : UInt64) (s : State) (count : UInt32)
    (fuel : UInt64) : WordRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match expectByte r pos 123 with
  | none => s.freeThen (.err errReject)
  | some p =>
    match parseRuleObj r p s 0 (r.len - p) with
    | .err c => .err c
    | .ok p s =>
      let p := skipWs r p
      if p >= r.len then s.freeThen (.err errReject) else
      let c := r.getByte p
      if c == 93 then .ok (p + 1) s (count + 1)
      else if c == 44 then parseRulesLoop r (p + 1) s (count + 1) (fuel - 1)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseRulesArray (r : RoBytes) (pos : UInt64) (s : State) : WordRes :=
  match expectByte r pos 91 with
  | none => s.freeThen (.err errReject)
  | some p =>
    let p := skipWs r p
    if p >= r.len then s.freeThen (.err errReject) else
    if r.getByte p == 93 then .ok (p + 1) s 0 else
    parseRulesLoop r p s 0 (r.len - p)

private structure RecAcc where
  seen : UInt32 := 0
  name : UInt32 := 0
  lpLen : UInt32 := 0
  numParams : UInt32 := 0
  numIndices : UInt32 := 0
  numMotives : UInt32 := 0
  numMinors : UInt32 := 0
  nrules : UInt32 := 0
  isK : UInt32 := 0
  isUnsafe : UInt32 := 0
  allOff : UInt32 := 0
  allLen : UInt32 := 0

private def parseIndRecObj (r : RoBytes) (pos : UInt64) (s : State) (acc : RecAcc)
    (prev : UInt32) (fuel : UInt64) : WordRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, kName) := checkScratch s 0x656d616e 0 4 -- "name"
    let (s, kLp) := checkScratch s 0x7261506c6576656c 0x736d61 11 -- "levelParams"
    let (s, kTy) := checkScratch s 0x65707974 0 4 -- "type"
    let (s, kAll) := checkScratch s 0x6c6c61 0 3 -- "all"
    let (s, kNp) := checkScratch s 0x6d617261506d756e 0x73 9 -- "numParams"
    let (s, kNi) := checkScratch s 0x6369646e496d756e 0x7365 10 -- "numIndices"
    let (s, kNm) := checkScratch s 0x7669746f4d6d756e 0x7365 10 -- "numMotives"
    let (s, kNn) := checkScratch s 0x726f6e694d6d756e 0x73 9 -- "numMinors"
    let (s, kRules) := checkScratch s 0x73656c7572 0 5 -- "rules"
    let (s, kK) := checkScratch s 0x6b 0 1 -- "k"
    let (s, kUns) := checkScratch s 0x656661736e557369 0 8 -- "isUnsafe"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let bit : UInt32 :=
        if kName then 1 else if kLp then 2 else if kTy then 4 else if kAll then 8
        else if kNp then 16 else if kNi then 32 else if kNm then 64 else if kNn then 128
        else if kRules then 256 else if kK then 512 else if kUns then 1024 else 0
      if bit == 0 || acc.seen &&& bit != 0 then s.freeThen (.err errReject) else
      let next : StepRes × RecAcc :=
        if kName then
          match parseNonAnonNameId r p s with
          | .err c => (.err c, acc) | .ok p s v => (.ok p s, {acc with name := v})
        else if kLp then
          match parseIdArray r p s 0 true with
          | .err c => (.err c, acc) | .ok p s _ l => (.ok p s, {acc with lpLen := l})
        else if kTy then
          match parseExprId r p s with
          | .err c => (.err c, acc) | .ok p s _ => (.ok p s, acc)
        else if kAll then
          match parseIdArray r p s 0 true with
          | .err c => (.err c, acc) | .ok p s o l => (.ok p s, {acc with allOff := o, allLen := l})
        else if kNp then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numParams := v})
        else if kNi then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numIndices := v})
        else if kNm then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numMotives := v})
        else if kNn then
          match parseUInt32 r p with
          | none => (s.freeThen (.err errReject), acc) | some (p, v) => (.ok p s, {acc with numMinors := v})
        else if kRules then
          match parseRulesArray r p s with
          | .err c => (.err c, acc) | .ok p s n => (.ok p s, {acc with nrules := n})
        else
          match parseBool r p with
          | none => (s.freeThen (.err errReject), acc)
          | some (p, b) =>
            let v : UInt32 := if b then 1 else 0
            (.ok p s, if kK then {acc with isK := v} else {acc with isUnsafe := v})
      match next.1 with
      | .err c => .err c
      | .ok p s =>
        let acc := {next.2 with seen := acc.seen ||| bit}
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let c := r.getByte p
        if c == 125 then
          if acc.seen != (2047 : UInt32) then s.freeThen (.err errReject) else
          let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
          let off := t.len.toUInt32
          match t.reserve IndRecRec.size.toUInt64 with
          | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen (.err errOom)))))
          | some t =>
            let t := four (four (four t prev acc.name acc.lpLen acc.numParams)
              acc.numIndices acc.numMotives acc.numMinors acc.nrules)
              acc.isK acc.isUnsafe acc.allOff acc.allLen
            .ok (p + 1) (joinState tab (joinMaps nm lm em sc t) qm qid fv) off
        else if c == 44 then parseIndRecObj r (p + 1) s acc prev (fuel - 1)
        else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def parseIndRecsLoop (r : RoBytes) (pos : UInt64) (s : State)
    (prev count : UInt32) (fuel : UInt64) : PairRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match expectByte r pos 123 with
  | none => s.freeThen (.err errReject)
  | some p =>
    match parseIndRecObj r p s {} prev (r.len - p) with
    | .err c => .err c
    | .ok p s node =>
      let p := skipWs r p
      if p >= r.len then s.freeThen (.err errReject) else
      let c := r.getByte p
      if c == 93 then .ok (p + 1) s node (count + 1)
      else if c == 44 then parseIndRecsLoop r (p + 1) s node (count + 1) (fuel - 1)
      else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def pushChainRev (s : State) (head dst n : UInt32) (fuel : UInt64) : State :=
  if fuel = 0 then s else
  if head == NONE_ID then s else
  let (s, prev) := tmpGet s head
  pushChainRev (tmpSet s (dst + n - 1) head) prev dst (n - 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def reserveTmp (s : State) (n : UInt32) : Option (State × UInt32) :=
  let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
  let off := t.len.toUInt32
  match t.reserve n.toUInt64 with
  | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen none))))
  | some t =>
    let t := fillNone t n.toUInt64
    some (joinState tab (joinMaps nm lm em sc t) qm qid fv, off)

private def sameAuxSlice (s : State) (a b : UInt32) (fuel : UInt64) : State × Bool :=
  if fuel = 0 then (s, true) else
  let (s, x) := auxGet s a
  let (s, y) := auxGet s b
  if x != y then (s, false) else sameAuxSlice s (a + 1) (b + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def checkAllNames (s : State) (typesArr allOff i : UInt32) (fuel : UInt64) : State × Bool :=
  if fuel = 0 then (s, true) else
  let (s, tNode) := tmpGet s (typesArr + i)
  let (s, tName) := tmpGet s (tNode + IndTypeRec.name)
  let (s, aName) := tmpGet s (allOff + i)
  if tName != aName then (s, false) else checkAllNames s typesArr allOff (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def findAndMarkCtor (s : State) (ctorsArr cCount name indName cidx numParams lpLen isUnsafe i : UInt32)
    (fuel : UInt64) : State × UInt32 :=
  if fuel = 0 then (s, NONE_ID) else
  if i >= cCount then (s, NONE_ID) else
  let (s, cNode) := tmpGet s (ctorsArr + i)
  let (s, cn) := tmpGet s (cNode + IndCtorRec.name)
  if cn != name then findAndMarkCtor s ctorsArr cCount name indName cidx numParams lpLen isUnsafe (i + 1) (fuel - 1)
  else
    let (s, used) := tmpGet s (cNode + IndCtorRec.used)
    let (s, ind) := tmpGet s (cNode + IndCtorRec.induct)
    let (s, ci) := tmpGet s (cNode + IndCtorRec.cidx)
    let (s, np) := tmpGet s (cNode + IndCtorRec.numParams)
    let (s, ll) := tmpGet s (cNode + IndCtorRec.lpLen)
    let (s, un) := tmpGet s (cNode + IndCtorRec.isUnsafe)
    if used != 0 || ind != indName || ci != cidx || np != numParams || ll != lpLen || un != isUnsafe then
      (s, NONE_ID)
    else
      let (s, ty) := tmpGet s (cNode + IndCtorRec.ty)
      (tmpSet s (cNode + IndCtorRec.used) 1, ty)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def emitTypeCtors (s : State) (ctorsArr cCount ctorsOff indName numParams lpLen isUnsafe j : UInt32)
    (fuel : UInt64) : Option State :=
  if fuel = 0 then some s else
  let (s, cname) := tmpGet s (ctorsOff + j)
  let (s, cty) := findAndMarkCtor s ctorsArr cCount cname indName j numParams lpLen isUnsafe 0 cCount.toUInt64
  if cty == NONE_ID then s.freeThen none else
  match pushAux s cname with
  | none => none
  | some s =>
    match pushAux s cty with
    | none => none
    | some s => emitTypeCtors s ctorsArr cCount ctorsOff indName numParams lpLen isUnsafe (j + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def findRecOwner (s : State) (typesArr tCount recName i : UInt32) (fuel : UInt64) : State × UInt32 :=
  if fuel = 0 then (s, NONE_ID) else
  if i >= tCount then (s, NONE_ID) else
  let (s, tNode) := tmpGet s (typesArr + i)
  let (s, tName) := tmpGet s (tNode + IndTypeRec.name)
  let (s, ok) := nameMatchesStr s recName tName 0x636572 3 -- "rec"
  if ok then (s, tNode) else findRecOwner s typesArr tCount recName (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def checkRecsLoop (s : State) (typesArr tCount recsArr rCount totalCtors
    t0Name lpLen numParams numNested isUnsafe : UInt32) (hasLarge : Bool) (i : UInt32)
    (fuel : UInt64) : State × Bool :=
  if fuel = 0 then (s, true) else
  let (s, rNode) := tmpGet s (recsArr + i)
  let (s, rName) := tmpGet s (rNode + IndRecRec.name)
  let (s, rLp) := tmpGet s (rNode + IndRecRec.lpLen)
  let (s, rNp) := tmpGet s (rNode + IndRecRec.numParams)
  let (s, rNi) := tmpGet s (rNode + IndRecRec.numIndices)
  let (s, rNm) := tmpGet s (rNode + IndRecRec.numMotives)
  let (s, rNn) := tmpGet s (rNode + IndRecRec.numMinors)
  let (s, rNr) := tmpGet s (rNode + IndRecRec.nrules)
  let (s, rK) := tmpGet s (rNode + IndRecRec.isK)
  let (s, rUns) := tmpGet s (rNode + IndRecRec.isUnsafe)
  let (s, rAllOff) := tmpGet s (rNode + IndRecRec.allOff)
  let (s, rAllLen) := tmpGet s (rNode + IndRecRec.allLen)
  let expLp := lpLen + (if hasLarge then 1 else 0)
  let minorsOk := if numNested == 0 then rNn == totalCtors else rNn >= totalCtors
  let (s, allOk) := if rAllLen == tCount then checkAllNames s typesArr rAllOff 0 tCount.toUInt64 else (s, false)
  if rLp != expLp || rNp != numParams || rNm != rCount || !minorsOk || rUns != isUnsafe || !allOk ||
      (!hasLarge && rNr != 0) then (s, false) else
  let (s, owner) := findRecOwner s typesArr tCount rName 0 tCount.toUInt64
  if owner != NONE_ID then
    let (s, oNi) := tmpGet s (owner + IndTypeRec.numIndices)
    let (s, oCl) := tmpGet s (owner + IndTypeRec.ctorsLen)
    let (s, oFl) := tmpGet s (owner + IndTypeRec.flags)
    let expK : UInt32 := if oFl &&& InductFlags.isK != 0 then 1 else 0
    if rNi != oNi || rK != expK || (hasLarge && rNr != oCl) then (s, false)
    else checkRecsLoop s typesArr tCount recsArr rCount totalCtors
      t0Name lpLen numParams numNested isUnsafe hasLarge (i + 1) (fuel - 1)
  else
    let (s, par) := nameParent s rName
    if numNested == 0 || par != t0Name || rK != 0 then (s, false)
    else checkRecsLoop s typesArr tCount recsArr rCount totalCtors
      t0Name lpLen numParams numNested isUnsafe hasLarge (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def validateAndEmitIndTypes (s : State) (typesArr tCount ctorsArr cCount
    lpOff lpLen numParams numNested isUnsafe : UInt32) (ctorAuxArr i sumCtors : UInt32)
    (fuel : UInt64) : Option (State × UInt32) :=
  if fuel = 0 then some (s, sumCtors) else
  let (s, tNode) := tmpGet s (typesArr + i)
  let (s, tName) := tmpGet s (tNode + IndTypeRec.name)
  let (s, tLpOff) := tmpGet s (tNode + IndTypeRec.lpOff)
  let (s, tLpLen) := tmpGet s (tNode + IndTypeRec.lpLen)
  let (s, tNp) := tmpGet s (tNode + IndTypeRec.numParams)
  let (s, tNn) := tmpGet s (tNode + IndTypeRec.numNested)
  let (s, tAllOff) := tmpGet s (tNode + IndTypeRec.allOff)
  let (s, tAllLen) := tmpGet s (tNode + IndTypeRec.allLen)
  let (s, tCtorsOff) := tmpGet s (tNode + IndTypeRec.ctorsOff)
  let (s, tCtorsLen) := tmpGet s (tNode + IndTypeRec.ctorsLen)
  let (s, tUns) := tmpGet s (tNode + IndTypeRec.isUnsafe)
  let (s, sameLp) := if tLpLen == lpLen then sameAuxSlice s lpOff tLpOff lpLen.toUInt64 else (s, false)
  let (s, sameAll) := if tAllLen == tCount then checkAllNames s typesArr tAllOff 0 tCount.toUInt64 else (s, false)
  if !sameLp || !sameAll || tNp != numParams || tNn != numNested || tUns != isUnsafe then
    s.freeThen none
  else
    let (s, ctorPos) := auxLen s
    let s := tmpSet s (ctorAuxArr + i) ctorPos
    match emitTypeCtors s ctorsArr cCount tCtorsOff tName numParams lpLen isUnsafe 0 tCtorsLen.toUInt64 with
    | none => none
    | some s =>
      validateAndEmitIndTypes s typesArr tCount ctorsArr cCount
        lpOff lpLen numParams numNested isUnsafe ctorAuxArr (i + 1) (sumCtors + tCtorsLen) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def pushIndTypeTable (s : State) (typesArr ctorAuxArr i : UInt32) (fuel : UInt64) :
    Option State :=
  if fuel = 0 then some s else
  let (s, tNode) := tmpGet s (typesArr + i)
  let (s, tName) := tmpGet s (tNode + IndTypeRec.name)
  let (s, tTy) := tmpGet s (tNode + IndTypeRec.ty)
  let (s, tCl) := tmpGet s (tNode + IndTypeRec.ctorsLen)
  let (s, tFl) := tmpGet s (tNode + IndTypeRec.flags)
  let (s, cPos) := tmpGet s (ctorAuxArr + i)
  let ⟨⟨bs, a, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
  match a.reserve 5 with
  | none => bs.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (maps.freeThen none)))))
  | some a =>
    let a := (four a tName tTy cPos tCl).push tFl
    pushIndTypeTable (joinState (joinTables bs a ns ls es ds) maps qm qid fv)
      typesArr ctorAuxArr (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def finishInductive (s : State) (tHead tCount cHead cCount rHead rCount : UInt32) :
    Option State :=
  if tCount == 0 then s.freeThen none else
  match reserveTmp s (2 * tCount + cCount + rCount) with
  | none => none
  | some (s, base) =>
    let typesArr := base
    let ctorAuxArr := base + tCount
    let ctorsArr := base + 2 * tCount
    let recsArr := ctorsArr + cCount
    let s := pushChainRev s tHead typesArr tCount tCount.toUInt64
    let s := pushChainRev s cHead ctorsArr cCount cCount.toUInt64
    let s := pushChainRev s rHead recsArr rCount rCount.toUInt64
    let (s, t0) := tmpGet s typesArr
    let (s, t0Name) := tmpGet s (t0 + IndTypeRec.name)
    let (s, lpOff) := tmpGet s (t0 + IndTypeRec.lpOff)
    let (s, lpLen) := tmpGet s (t0 + IndTypeRec.lpLen)
    let (s, numParams) := tmpGet s (t0 + IndTypeRec.numParams)
    let (s, numNested) := tmpGet s (t0 + IndTypeRec.numNested)
    let (s, isUnsafe) := tmpGet s (t0 + IndTypeRec.isUnsafe)
    let (s, t0Flags) := tmpGet s (t0 + IndTypeRec.flags)
    if rCount != tCount + numNested then s.freeThen none else
    match validateAndEmitIndTypes s typesArr tCount ctorsArr cCount
        lpOff lpLen numParams numNested isUnsafe ctorAuxArr 0 0 tCount.toUInt64 with
    | none => none
    | some (s, sumCtors) =>
      if sumCtors != cCount then s.freeThen none else
      let hasLarge := t0Flags &&& InductFlags.hasLargeElim != 0
      let (s, recsOk) := checkRecsLoop s typesArr tCount recsArr rCount sumCtors
        t0Name lpLen numParams numNested isUnsafe hasLarge 0 rCount.toUInt64
      if !recsOk then s.freeThen none else
      let (s, typesAuxOff) := auxLen s
      match pushIndTypeTable s typesArr ctorAuxArr 0 tCount.toUInt64 with
      | none => none
      | some s => emitDecl s DeclKind.induct t0Name lpOff lpLen numParams typesAuxOff isUnsafe tCount

private def parseInductiveObj (r : RoBytes) (pos : UInt64) (s : State)
    (seen tHead tCount cHead cCount rHead rCount : UInt32) (fuel : UInt64) : StepRes :=
  if fuel = 0 then s.freeThen (.err errReject) else
  match parseScratchStr r pos s with
  | .err c => .err c
  | .ok p s =>
    let (s, kTypes) := checkScratch s 0x7365707974 0 5 -- "types"
    let (s, kCtors) := checkScratch s 0x73726f7463 0 5 -- "ctors"
    let (s, kRecs) := checkScratch s 0x73636572 0 4 -- "recs"
    match expectByte r p 58 with
    | none => s.freeThen (.err errReject)
    | some p =>
      let bit : UInt32 := if kTypes then 1 else if kCtors then 2 else if kRecs then 4 else 0
      if bit == 0 || seen &&& bit != 0 then s.freeThen (.err errReject) else
      match expectByte r p 91 with
      | none => s.freeThen (.err errReject)
      | some p =>
        let p := skipWs r p
        if p >= r.len then s.freeThen (.err errReject) else
        let arrRes : PairRes :=
          if r.getByte p == 93 then .ok (p + 1) s NONE_ID 0
          else if kTypes then parseIndTypesLoop r p s NONE_ID 0 (r.len - p)
          else if kCtors then parseIndCtorsLoop r p s NONE_ID 0 (r.len - p)
          else parseIndRecsLoop r p s NONE_ID 0 (r.len - p)
        match arrRes with
        | .err c => .err c
        | .ok p s hd cnt =>
          let tHead := if kTypes then hd else tHead
          let tCount := if kTypes then cnt else tCount
          let cHead := if kCtors then hd else cHead
          let cCount := if kCtors then cnt else cCount
          let rHead := if kRecs then hd else rHead
          let rCount := if kRecs then cnt else rCount
          let seen := seen ||| bit
          let p := skipWs r p
          if p >= r.len then s.freeThen (.err errReject) else
          let c := r.getByte p
          if c == 125 then
            if seen != 7 then s.freeThen (.err errReject) else
            match finishInductive s tHead tCount cHead cCount rHead rCount with
            | none => .err errReject
            | some s => .ok (p + 1) s
          else if c == 44 then
            parseInductiveObj r (p + 1) s seen tHead tCount cHead cCount rHead rCount (fuel - 1)
          else s.freeThen (.err errReject)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

/-! Top-level line dispatch. Keys on an `in`, `il`, or `ie` line may appear in either order. -/

private structure LineAcc where
  -- lineKind: 0=unset, 1=in, 2=il, 3=ie
  idKind : UInt32 := 0
  extId : UInt64 := 0
  -- payloadKind: 0=unset, 1=strName, 2=numName, 3=lvlSucc, 4=lvlMax, 5=lvlImax, 6=lvlParam,
  --   7=bvar, 8=sort, 9=const, 10=app, 11=lam, 12=forallE, 13=letE, 14=proj, 15=natVal, 16=strVal, 17=baVal
  payKind : UInt32 := 0
  a : UInt32 := 0
  b : UInt32 := 0
  c : UInt32 := 0
  d : UInt32 := 0
  e : UInt32 := 0
  u0 : UInt64 := 0
  u1 : UInt64 := 0
  flag : Bool := false

@[noinline] private def finishLineNode (r : RoBytes) (s : State) (acc : LineAcc) : Option State :=
  let maxId := r.len
  if acc.idKind == 1 then
    if acc.extId == 0 then s.freeThen none else
    if acc.payKind == 1 then
      emitName s acc.extId NameTag.str acc.a acc.b acc.c maxId
    else if acc.payKind == 2 then
      let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
      match sc.clear.reserve acc.u1 with
      | none => tab.freeThen (nm.freeThen (lm.freeThen (em.freeThen (t.freeThen none))))
      | some sc =>
        let sc := sc.copyFromRo r acc.u0 acc.u1
        let s := joinState tab (joinMaps nm lm em sc t) qm qid fv
        match decimalScratchToBytes s false with
        | .err _ => none
        | .ok s off len lo hi small =>
          if small >= 1 then emitName s acc.extId NameTag.num acc.a lo hi maxId
          else emitName s acc.extId NameTag.numBig acc.a off len maxId
    else s.freeThen none
  else if acc.idKind == 2 then
    if acc.extId == 0 then s.freeThen none else
    if acc.payKind == 3 then emitLevel s acc.extId LevelTag.succ acc.a 0 maxId
    else if acc.payKind == 4 then emitLevel s acc.extId LevelTag.max acc.a acc.b maxId
    else if acc.payKind == 5 then emitLevel s acc.extId LevelTag.imax acc.a acc.b maxId
    else if acc.payKind == 6 then emitLevel s acc.extId LevelTag.param acc.a 0 maxId
    else s.freeThen none
  else if acc.idKind == 3 then
    if acc.payKind == 7 then
      emitExpr s acc.extId ExprTag.bvar acc.u0.toUInt32 (acc.u0 >>> 32).toUInt32 0 0 0 maxId
    else if acc.payKind == 8 then emitExpr s acc.extId ExprTag.sort acc.a 0 0 0 0 maxId
    else if acc.payKind == 9 then emitExpr s acc.extId ExprTag.const acc.a acc.b acc.c 0 0 maxId
    else if acc.payKind == 10 then emitExpr s acc.extId ExprTag.app acc.a acc.b 0 0 0 maxId
    else if acc.payKind == 11 then emitExpr s acc.extId ExprTag.lam acc.a acc.b acc.c acc.d 0 maxId
    else if acc.payKind == 12 then emitExpr s acc.extId ExprTag.forallE acc.a acc.b acc.c acc.d 0 maxId
    else if acc.payKind == 13 then emitExpr s acc.extId ExprTag.letE acc.a acc.b acc.c acc.d acc.e maxId
    else if acc.payKind == 14 then emitExpr s acc.extId ExprTag.proj acc.a acc.b acc.c 0 0 maxId
    else if acc.payKind == 15 then emitExpr s acc.extId ExprTag.litNat acc.a acc.b acc.c acc.d acc.e maxId
    else if acc.payKind == 16 then emitExpr s acc.extId ExprTag.litStr acc.a acc.b 0 0 0 maxId
    else if acc.payKind == 17 then emitExpr s acc.extId ExprTag.litByteArray acc.a acc.b 0 0 0 maxId
    else s.freeThen none
  else s.freeThen none

private def parseLevelPair (r : RoBytes) (pos : UInt64) (s : State) : PairRes :=
  match expectByte r pos 91 with
  | none => s.freeThen (.err errReject)
  | some p =>
    match parseLevelId r p s with
    | .err c => .err c
    | .ok p s a =>
      match expectByte r p 44 with
      | none => s.freeThen (.err errReject)
      | some p =>
        match parseLevelId r p s with
        | .err c => .err c
        | .ok p s b =>
          match expectByte r p 93 with
          | none => s.freeThen (.err errReject)
          | some p => .ok p s a b

@[noinline] private def parseNodeField (r : RoBytes) (pos : UInt64) (s : State) (acc : LineAcc) :
    StepRes × LineAcc :=
  match parseScratchStr r pos s with
  | .err c => (.err c, acc)
  | .ok p s =>
    let (s, kIn) := checkScratch s 0x6e69 0 2 -- "in"
    let (s, kIl) := checkScratch s 0x6c69 0 2 -- "il"
    let (s, kIe) := checkScratch s 0x6569 0 2 -- "ie"
    let (s, kStr) := checkScratch s 0x727473 0 3 -- "str"
    let (s, kNum) := checkScratch s 0x6d756e 0 3 -- "num"
    let (s, kSucc) := checkScratch s 0x63637573 0 4 -- "succ"
    let (s, kMax) := checkScratch s 0x78616d 0 3 -- "max"
    let (s, kImax) := checkScratch s 0x78616d69 0 4 -- "imax"
    let (s, kParam) := checkScratch s 0x6d61726170 0 5 -- "param"
    let (s, kBvar) := checkScratch s 0x72617662 0 4 -- "bvar"
    let (s, kSort) := checkScratch s 0x74726f73 0 4 -- "sort"
    let (s, kConst) := checkScratch s 0x74736e6f63 0 5 -- "const"
    let (s, kApp) := checkScratch s 0x707061 0 3 -- "app"
    let (s, kLam) := checkScratch s 0x6d616c 0 3 -- "lam"
    let (s, kForall) := checkScratch s 0x456c6c61726f66 0 7 -- "forallE"
    let (s, kLet) := checkScratch s 0x4574656c 0 4 -- "letE"
    let (s, kProj) := checkScratch s 0x6a6f7270 0 4 -- "proj"
    let (s, kNatVal) := checkScratch s 0x6c615674616e 0 6 -- "natVal"
    let (s, kStrVal) := checkScratch s 0x6c6156727473 0 6 -- "strVal"
    let (s, kBaVal) := checkScratch s 0x6172724165747962 0x6c615679 12 -- "byteArrayVal"
    match expectByte r p 58 with
    | none => (s.freeThen (.err errReject), acc)
    | some p =>
      if kIn || kIl || kIe then
        if acc.idKind != 0 then (s.freeThen (.err errReject), acc) else
        match parseUInt64 r p with
        | none => (s.freeThen (.err errReject), acc)
        | some (p, ext) =>
          let ik : UInt32 := if kIn then 1 else if kIl then 2 else 3
          (.ok p s, {acc with idKind := ik, extId := ext})
      else if acc.payKind != 0 then (s.freeThen (.err errReject), acc)
      else if kStr then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, pre, off, len) := parseNameStrObj r p s 0 0 0 0 (r.len - p)
          (res, {acc with payKind := 1, a := pre, b := off, c := len})
      else if kNum then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, pre, st, ln) := parseNameNumObj r p s 0 0 0 0 (r.len - p)
          (res, {acc with payKind := 2, a := pre, u0 := st, u1 := ln})
      else if kSucc then
        match parseLevelId r p s with
        | .err c => (.err c, acc) | .ok p s a => (.ok p s, {acc with payKind := 3, a := a})
      else if kMax || kImax then
        match parseLevelPair r p s with
        | .err c => (.err c, acc)
        | .ok p s a b => (.ok p s, {acc with payKind := if kMax then 4 else 5, a := a, b := b})
      else if kParam then
        match parseNonAnonNameId r p s with
        | .err c => (.err c, acc) | .ok p s a => (.ok p s, {acc with payKind := 6, a := a})
      else if kBvar then
        match parseUInt64 r p with
        | none => (s.freeThen (.err errReject), acc)
        | some (p, v) => (.ok p s, {acc with payKind := 7, u0 := v})
      else if kSort then
        match parseLevelId r p s with
        | .err c => (.err c, acc) | .ok p s a => (.ok p s, {acc with payKind := 8, a := a})
      else if kConst then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, name, off, len) := parseConstObj r p s 0 0 0 0 (r.len - p)
          (res, {acc with payKind := 9, a := name, b := off, c := len})
      else if kApp then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          match parseAppObj r p s 0 0 0 (r.len - p) with
          | .err c => (.err c, acc) | .ok p s fn arg => (.ok p s, {acc with payKind := 10, a := fn, b := arg})
      else if kLam || kForall then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, name, bi, ty, body) := parseBinderObj r p s 0 0 0 0 0 (r.len - p)
          (res, {acc with payKind := if kLam then 11 else 12, a := name, b := bi, c := ty, d := body})
      else if kLet then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, name, ty, val, body, nd) := parseLetObj r p s 0 0 0 0 0 0 (r.len - p)
          (res, {acc with payKind := 13, a := name, b := ty, c := val, d := body, e := nd})
      else if kProj then
        match expectByte r p 123 with
        | none => (s.freeThen (.err errReject), acc)
        | some p =>
          let (res, name, idx, obj) := parseProjObj r p s 0 0 0 0 (r.len - p)
          (res, {acc with payKind := 14, a := name, b := idx, c := obj})
      else if kNatVal then
        match parseScratchStr r p s with
        | .err c => (.err c, acc)
        | .ok p s =>
          match decimalScratchToBytes s true with
          | .err c => (.err c, acc)
          | .ok s off len lo hi small =>
            let fits63 : UInt32 := if small == 2 then 1 else 0
            let lo := if fits63 == 1 then lo else 0
            let hi := if fits63 == 1 then hi else 0
            (.ok p s, {acc with payKind := 15, a := off, b := len, c := lo, d := hi, e := fits63})
      else if kStrVal then
        let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, qm, qid, fv⟩ := s
        let start := bs.len
        match parseStringToBuf r p bs with
        | .err c =>
          (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (maps.freeThen (.err c)))))), acc)
        | .ok p bs =>
          let n := bs.len - start
          if start + n > 0xffffffff then
            (bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen
              (maps.freeThen (.err errReject))))))), acc)
          else
            let s := joinState (joinTables bs aux ns ls es ds) maps qm qid fv
            (.ok p s, {acc with payKind := 16, a := start.toUInt32, b := n.toUInt32})
      else if kBaVal then
        match parseScratchStr r p s with
        | .err c => (.err c, acc)
        | .ok p s =>
          match hexScratchToBytes s with
          | none => (.err errReject, acc)
          | some (s, off, len) => (.ok p s, {acc with payKind := 17, a := off, b := len})
      else (s.freeThen (.err errReject), acc)

@[noinline] private def parseLineObj (r : RoBytes) (pos : UInt64) (s : State) : StepRes :=
  match expectByte r pos 123 with
  | none => s.freeThen (.err errReject)
  | some p =>
    -- Peek first key to dispatch single-key records (meta, axiom, def, thm, opaque, quot, inductive)
    -- vs two-key node records (in/il/ie + payload in either order).
    let p0 := skipWs r p
    match parseScratchStr r p0 s with
    | .err c => .err c
    | .ok pAfterKey s =>
      let (s, kMeta) := checkScratch s 0x6174656d 0 4 -- "meta"
      let (s, kAx) := checkScratch s 0x6d6f697861 0 5 -- "axiom"
      let (s, kDef) := checkScratch s 0x666564 0 3 -- "def"
      let (s, kThm) := checkScratch s 0x6d6874 0 3 -- "thm"
      let (s, kOp) := checkScratch s 0x65757161706f 0 6 -- "opaque"
      let (s, kQuot) := checkScratch s 0x746f7571 0 4 -- "quot"
      let (s, kInd) := checkScratch s 0x7669746375646e69 0x65 9 -- "inductive"
      let (s, fv) := getFormatVer s
      if kMeta || kAx || kDef || kThm || kOp || kQuot || kInd then
        match expectByte r pAfterKey 58 with
        | none => s.freeThen (.err errReject)
        | some pVal =>
          match expectByte r pVal 123 with
          | none => s.freeThen (.err errReject)
          | some pBody =>
            let bodyRes : StepRes :=
              if kMeta then
                if fv != 0 then s.freeThen (.err errReject)
                else parseMetaObj r pBody s 0 (r.len - pBody)
              else if fv == 0 then s.freeThen (.err errReject)
              else if kAx then parseSimpleDeclObj r pBody s DeclKind.ax 0 0 0 0 0 0 0 0 0 0 (r.len - pBody)
              else if kDef then parseSimpleDeclObj r pBody s DeclKind.defn 0 0 0 0 0 0 0 0 0 0 (r.len - pBody)
              else if kThm then parseSimpleDeclObj r pBody s DeclKind.thm 0 0 0 0 0 0 0 0 0 0 (r.len - pBody)
              else if kOp then parseSimpleDeclObj r pBody s DeclKind.opaqueDecl 0 0 0 0 0 0 0 0 0 0 (r.len - pBody)
              else if kQuot then parseQuotObj r pBody s 0 0 0 0 0 0 (r.len - pBody)
              else
                let ⟨tab, ⟨nm, lm, em, sc, t⟩, qm, qid, fv⟩ := s
                parseInductiveObj r pBody (joinState tab (joinMaps nm lm em sc t.clear) qm qid fv)
                  0 NONE_ID 0 NONE_ID 0 NONE_ID 0 (r.len - pBody)
            match bodyRes with
            | .err c => .err c
            | .ok pEnd s =>
              match expectByte r pEnd 125 with
              | none => s.freeThen (.err errReject)
              | some pEnd => .ok pEnd s
      else
        if fv == 0 then s.freeThen (.err errReject) else
        -- Re-parse first field from p0 cleanly, then expect comma, second field, and '}'.
        let (res1, acc) := parseNodeField r p0 s {}
        match res1 with
        | .err c => .err c
        | .ok p1 s =>
          match expectByte r p1 44 with
          | none => s.freeThen (.err errReject)
          | some p2 =>
            let (res2, acc) := parseNodeField r p2 s acc
            match res2 with
            | .err c => .err c
            | .ok p3 s =>
              match expectByte r p3 125 with
              | none => s.freeThen (.err errReject)
              | some pEnd =>
                match finishLineNode r s acc with
                | none => .err errReject
                | some s => .ok pEnd s

private inductive LoopRes where
  | ok (st : State)
  | err (code : UInt64)

private def parseLinesLoop (r : RoBytes) (pos : UInt64) (s : State) (fuel : UInt64) : LoopRes :=
  let p := skipAnyWs r pos
  if p >= r.len then
    let (s, fv) := getFormatVer s
    let (s, qm, _) := getQuotInfo s
    if fv == 0 || (qm != 0 && qm != 15) then
      s.freeThen (.err errReject)
    else .ok s
  else if fuel = 0 then s.freeThen (.err errReject)
  else
    match parseLineObj r p s with
    | .err c => .err c
    | .ok pEnd s =>
      let pEnd := skipWs r pEnd
      if pEnd < r.len && r.getByte pEnd != 10 then s.freeThen (.err errReject)
      else parseLinesLoop r pEnd s (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def initState : Option State :=
  match LinBuf.allocTag 740 1024 with
  | none => none
  | some bs =>
    match LinU32Vec.allocTag 741 512 with
    | none => bs.freeThen none
    | some aux =>
      match LinU32Vec.allocTag 742 256 with
      | none => bs.freeThen (aux.freeThen none)
      | some ns =>
        match LinU32Vec.allocTag 743 128 with
        | none => bs.freeThen (aux.freeThen (ns.freeThen none))
        | some ls =>
          match LinU32Vec.allocTag 744 512 with
          | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen none)))
          | some es =>
            match LinU32Vec.allocTag 745 256 with
            | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen none))))
            | some ds =>
              match LinU32Vec.allocTag 746 128 with
              | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen none)))))
              | some nm =>
                match LinU32Vec.allocTag 747 64 with
                | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (nm.freeThen none))))))
                | some lm =>
                  match LinU32Vec.allocTag 748 256 with
                  | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (nm.freeThen (lm.freeThen none)))))))
                  | some em =>
                    match LinBuf.allocTag 749 256 with
                    | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (nm.freeThen (lm.freeThen (em.freeThen none))))))))
                    | some sc =>
                      match LinU32Vec.allocTag 750 256 with
                      | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (nm.freeThen (lm.freeThen (em.freeThen (sc.freeThen none)))))))))
                      | some tmp =>
                        let ns := four ns 0 0 0 0
                        let ls := four ls 0 0 0 0
                        let nm := nm.push 0
                        let lm := lm.push 0
                        some (joinState (joinTables bs aux ns ls es ds) (joinMaps nm lm em sc tmp) 0 NONE_ID 0)

private def appendWords (out : LinBuf) (v : LinU32Vec) : LinBuf :=
  let (out, v) := Phase1Env.writeWords out v 0 v.len
  v.freeThen out

private def encodeKexp (s : State) (policy : UInt32) : ParseRes :=
  let ⟨⟨bs, aux, ns, ls, es, ds⟩, maps, _, _, _⟩ := s
  let bs := maps.freeThen bs
  let nb := bs.len
  let na := aux.len
  let nn := ns.len / 4
  let nl := ls.len / 4
  let ne := es.len / 6
  let nd := ds.len / 8
  let payload := alignEnv nb + alignEnv (4 * na) + 4 * (ns.len + ls.len + es.len + ds.len)
  let buf := if nb > 0xffffffff || na > 0xffffffff || nn > 0x80000000 || nl > 0x80000000 ||
      ne > 0x80000000 || nd > 0xffffffff then none else LinBuf.alloc (64 + payload)
  match buf with
  | none => bs.freeThen (aux.freeThen (ns.freeThen (ls.freeThen (es.freeThen (ds.freeThen (.err errOom))))))
  | some out =>
    let out := (out.writeU32LE magic).writeU32LE version
    let out := (out.writeU32LE policy).writeU32LE 0
    let out := (out.writeU32LE nn.toUInt32).writeU32LE nl.toUInt32
    let out := (out.writeU32LE ne.toUInt32).writeU32LE nd.toUInt32
    let out := (out.writeU32LE nb.toUInt32).writeU32LE na.toUInt32
    let out := ((out.writeU64LE 0).writeU64LE 0).writeU64LE payload
    let out := out.copyFromRo bs.toRoBytes 0 nb
    let out := appendWords (Phase1Env.pad out (alignEnv nb - nb)) aux
    let out := appendWords (Phase1Env.pad out (alignEnv (4 * na) - 4 * na)) ns
    let out := appendWords (appendWords (appendWords out ls) es) ds
    if out.len != 64 + payload then out.freeThen (.err errOom) else .ok out

def parseNdjson (r : RoBytes) (policy : UInt32) : ParseRes :=
  if !KexpParse.utf8 r 0 r.len 0 0 0 then .err errReject else
  match initState with
  | none => .err errOom
  | some s =>
    match parseLinesLoop r 0 s (r.len + 1) with
    | .err c => .err c
    | .ok s => encodeKexp s policy

end LambekKernel.NdjsonParse
