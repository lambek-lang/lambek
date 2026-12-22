import LambekZip.Inflate

namespace LambekZip
open LambekStd

def suffixAt (src : RoBytes) (off : UInt64) : RoBytes :=
  src.slice off (src.len-off)

/-- Decode into the cleared output and validate the Adler-32 trailer.
Failure releases both supplied resources. -/
def inflateZlibInto (src : RoBytes) (maxOut : UInt64) (sc : InflateScratch) (out : LinBuf) :
    InflateResult :=
  if !fitsInput src || src.len < 6 then sc.freeThen (out.freeThen none) else
  let cmf := (src.getByte 0).toUInt64
  let flg := (src.getByte 1).toUInt64
  let cinfo := cmf / 16
  if cmf % 16 ≠ 8 || cinfo > 7 || (cmf*256 + flg) % 31 ≠ 0 || flg &&& 32 ≠ 0 then
    sc.freeThen (out.freeThen none)
  else
    let body := suffixAt src 2
    match inflateRawWithUsedInto body (1 <<< (cinfo+8)) maxOut sc out with
    | none => none
    | some (sc,out,used) =>
      if body.len - 4 < used then sc.freeThen (out.freeThen none) else
      let (out,sum) := adler32Keep out
      if BitOps.bswap32 (body.readU32LE used) = sum then some (sc,out)
      else sc.freeThen (out.freeThen none)

def inflateZlib (src : RoBytes) (maxOut : UInt64) : Option LinBuf :=
  match startInflate src maxOut with
  | none => none
  | some (sc,out) => finishInflate (inflateZlibInto src maxOut sc out)

def skipString (src : RoBytes) (pos n : UInt64) : Option UInt64 :=
  if n = 0 then none else
  if src.getByte pos = 0 then some (pos+1) else skipString src (pos+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def gzipStart (src : RoBytes) (off : UInt64) : Option UInt64 :=
  if src.len-off < 10 then none else
  let flg := src.getByte (off+3)
  if src.readU16LE off ≠ 0x8B1F || src.getByte (off+2) ≠ 8 || flg &&& 224 ≠ 0 then none
  else
    let pos := off+10
    let skip := if flg &&& 4 = 0 then 0 else (src.readU16LE pos).toUInt64 + 2
    if src.len-pos < skip then none else
    let pos := pos+skip
    match (if flg &&& 8 = 0 then some pos else skipString src pos (src.len-pos)) with
    | none => none
    | some nameEnd =>
      match (if flg &&& 16 = 0 then some nameEnd else skipString src nameEnd (src.len-nameEnd)) with
      | none => none
      | some stop =>
        if flg &&& 2 = 0 then some stop else
        if src.len-stop < 2 then none else
        if (crc32RangeRo src off (stop-off)).toUInt16 = src.readU16LE stop then some (stop+2)
        else none

/-- Each member owns a fresh history beginning at the current output length.
The prefix stays in place, even for streams of many small members. -/
def memberAt (src : RoBytes) (off cap : UInt64) (sc : InflateScratch) (acc : LinBuf) :
    RawResult :=
  match gzipStart src off with
  | none => sc.freeThen (acc.freeThen none)
  | some pos =>
    let body := suffixAt src pos
    if body.len < 8 then sc.freeThen (acc.freeThen none) else
    let start := acc.len
    match inflateAppend body 32768 cap sc acc with
    | none => none
    | some (sc,out,used) =>
      if body.len-8 < used then sc.freeThen (out.freeThen none) else
      let n := out.len-start
      if body.readU32LE (used+4) ≠ n.toUInt32 then sc.freeThen (out.freeThen none) else
      let (out,c) := crcKeep out start n 0xFFFFFFFF
      if body.readU32LE used = c ^^^ 0xFFFFFFFF then some (sc,out,pos+used+8)
      else sc.freeThen (out.freeThen none)

def moreMembers (src : RoBytes) (off cap fuel : UInt64) (sc : InflateScratch) (acc : LinBuf) :
    InflateResult :=
  if fuel = 0 then sc.freeThen (acc.freeThen none) else
  match memberAt src off cap sc acc with
  | none => none
  | some (sc,b,pos) =>
    if pos = src.len then some (sc,b)
    else moreMembers src pos cap (fuel-1) sc b
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Clear once and append all members in place, checking each CRC and
size independently. Failure releases both supplied resources. -/
def inflateGzipInto (src : RoBytes) (maxOut : UInt64) (sc : InflateScratch) (out : LinBuf) :
    InflateResult :=
  if !fitsInput src then sc.freeThen (out.freeThen none) else
  moreMembers src 0 maxOut src.len sc out.clear

def inflateGzip (src : RoBytes) (maxOut : UInt64) : Option LinBuf :=
  match startInflate src maxOut with
  | none => none
  | some (sc,out) => finishInflate (inflateGzipInto src maxOut sc out)

theorem remaining {src : RoBytes} {off : UInt64} (hs : src.data.size < 2^64)
    (ho : off.toNat ≤ src.data.size) : (src.len-off).toNat = src.data.size-off.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,roLen hs];exact ho),roLen hs]

theorem room {src : RoBytes} {off n : UInt64} (hs : src.data.size < 2^64)
    (ho : off.toNat ≤ src.data.size) (h : ¬src.len-off < n) :
    off.toNat + n.toNat ≤ src.data.size := by
  have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
  rw [remaining hs ho] at le
  omega

theorem suffix_ok {src : RoBytes} {off : UInt64} (hs : src.data.size < 2^64)
    (ho : off.toNat ≤ src.data.size) :
    (suffixAt src off).toList = src.toList.drop off.toNat ∧
    (suffixAt src off).data.size = src.data.size-off.toNat := by
  have eq : (suffixAt src off).toList = src.toList.drop off.toNat := by
    rw [suffixAt,RoBytes.slice,RoBytes.toList,extractRange _ _ _ (by rw [remaining hs ho];omega),
        remaining hs ho,List.take_of_length_le
      (by simp)]
    rfl
  refine ⟨eq,?_⟩
  simpa only [RoBytes.toList,toList_size,List.length_drop] using congrArg List.length eq

theorem word_eq (a b c d : UInt8) : wordLE a b c d = leU32 a b c d := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [wordLE,UInt32.toNat_ofNat',leU32,join32_toNat,leU16_toNat,leU16_toNat]
  omega

theorem trailer {src : RoBytes} {p : UInt64} (hs : src.data.size < 2^64)
    (h : p.toNat+4 ≤ src.data.size) :
    ∃ a b c d, src.toList.drop p.toNat =
      a :: b :: c :: d :: src.toList.drop (p.toNat+4) ∧
      wordLE a b c d = src.readU32LE p ∧ wordLE d c b a = BitOps.bswap32 (src.readU32LE p) := by
  refine ⟨_,_,_,_,bytes4_at hs h,?_,?_⟩
  · rw [word_eq,RoBytes.readU32LE_eq_of_le _ _ hs h]
  · rw [word_eq,RoBytes.readU32LE_eq_of_le _ _ hs h]
    simp [leU32,BitOps.bswap32,BitOps.bswap16]

theorem zlib_fields (a b : UInt8)
    (h : ¬(a.toUInt64 % 16 ≠ 8 || a.toUInt64 / 16 > 7 ||
      (a.toUInt64*256 + b.toUInt64) % 31 ≠ 0 || b.toUInt64 &&& 32 ≠ 0) = true) :
    (a.toNat % 16 = 8 ∧ a.toNat / 16 ≤ 7) ∧ (a.toNat*256 + b.toNat) % 31 = 0 ∧
    b.toNat &&& 32 = 0 ∧ ((1 : UInt64) <<< (a.toUInt64 / 16 + 8)).toNat =
      2^(a.toNat / 16 + 8) := by
  have := a.toNat_lt; have := b.toNat_lt
  simp at h
  obtain ⟨⟨⟨hm,hc⟩,hf⟩,hd⟩ := h
  have cm : a.toNat / 16 ≤ 7 := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,UInt8.toNat_toUInt64] at hc
    exact hc
  refine ⟨⟨?_,cm⟩,?_,?_,?_⟩
  · rw [← UInt64.toNat_inj,UInt64.toNat_mod,UInt8.toNat_toUInt64] at hm
    exact hm
  · rw [← UInt64.toNat_inj,UInt64.toNat_mod,UInt64.toNat_add,UInt64.toNat_mul,
      UInt8.toNat_toUInt64,UInt8.toNat_toUInt64,show (256:UInt64).toNat = 256 by rfl,
      Nat.mod_eq_of_lt (by omega : a.toNat*256 < 2^64),Nat.mod_eq_of_lt (by omega :
        a.toNat*256 + b.toNat < 2^64)] at hf
    exact hf
  · rw [← UInt64.toNat_inj,UInt64.toNat_and,UInt8.toNat_toUInt64] at hd
    exact hd
  · rw [UInt64.toNat_shiftLeft,UInt64.toNat_add,UInt64.toNat_div,UInt8.toNat_toUInt64,
      show (16:UInt64).toNat = 16 by rfl,show (8:UInt64).toNat = 8 by rfl,
      Nat.mod_eq_of_lt (by omega : a.toNat / 16 + 8 < 2^64),
      Nat.mod_eq_of_lt (by omega : a.toNat / 16 + 8 < 64),Nat.shiftLeft_eq,
      UInt64.toNat_one,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))]

theorem inflateZlibInto_sound {src maxOut sc initialOut sc' out}
    (h : inflateZlibInto src maxOut sc initialOut = some (sc',out)) :
    zlibSpec src.toByteArray = some out.data := by
  unfold inflateZlibInto at h
  split at h
  · cases h
  rename_i valid
  simp at valid
  have hs := fitsInput_sound valid.1
  have six : 6 ≤ src.data.size := (roLen hs) ▸ (show 6 ≤ src.len.toNat from valid.2)
  dsimp only at h
  split at h
  · cases h
  rename_i check
  obtain ⟨method,flag,dict,win⟩ := zlib_fields _ _ check
  let body := suffixAt src 2
  obtain ⟨suffix,sz⟩ := suffix_ok (off := 2) hs (show 2 ≤ _ by omega)
  change body.data.size = src.data.size-2 at sz
  have small : body.data.size < 2^64 := by rw [sz]; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) hs
  split at h
  · cases h
  rename_i nextSc b used he
  obtain ⟨raw,wf⟩ := inflateRawWithUsedInto_spec he
  rw [win] at raw
  split at h
  · cases h
  rename_i enough
  have bound : used.toNat+4 ≤ body.data.size := by
    have le := room (src := body) (off := 4) small (show 4 ≤ body.data.size by rw [sz]; exact Nat.le_sub_of_add_le six) enough
    rw [Nat.add_comm]; exact le
  rw [adler32Keep_eq,adler32Buf_eq_spec b wf] at h
  dsimp only at h
  split at h
  · rename_i sum
    cases h
    obtain ⟨a,b,c,d,bytes,_,swap⟩ := trailer small bound
    have head : src.toByteArray.toList = src.getByte 0 :: src.getByte 1 :: body.toList := by
      rw [show body.toList = _ from suffix]
      exact bytes2_at (p := 0) hs (show 2 ≤ _ by omega)
    change inflateRawList body.toList _ = _ at raw
    simp only [zlibSpec,head,guard,method,true_and,flag,dict,raw,bytes,swap.trans sum,ite_true,
      Option.bind_eq_bind,Option.bind,pure]
    rw [LinBuf.toList,toBytes_list]
  · cases h

theorem inflateZlib_sound {src maxOut out} (h : inflateZlib src maxOut = some out) :
    zlibSpec src.toByteArray = some out.data := by
  unfold inflateZlib at h
  split at h
  · cases h
  obtain ⟨_,e⟩ := finishInflate_ok h
  exact inflateZlibInto_sound e

theorem flag_bit (f mask : UInt8) (i : Nat) (hm : mask.toNat = 2^i) :
    f.toNat.testBit i = !decide (f &&& mask = 0) := by
  by_cases h : f &&& mask = 0
  · have eq := congrArg (fun x : UInt8 => x.toNat.testBit i) h
    simp only [h,decide_true,Bool.not_true]
    simpa [UInt8.toNat_and,hm] using eq
  · simp only [h,decide_false,Bool.not_false]
    cases bit : f.toNat.testBit i
    case true => rfl
    exfalso
    apply h
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · subst j; simp [UInt8.toNat_and,bit]
    · simp [UInt8.toNat_and,hm,hj]

attribute [local instance] natEqBool

theorem skipString_ok {src pos n stop}
    (hs : src.data.size < 2^64) (hn : pos.toNat + n.toNat ≤ src.data.size)
    (h : skipString src pos n = some stop) :
    skipZString (src.toList.drop pos.toNat) = some (src.toList.drop stop.toNat) ∧
    pos.toNat ≤ stop.toNat ∧ stop.toNat ≤ src.data.size := by
  rw [skipString] at h
  split at h
  · cases h
  rename_i nz
  have en := pred64_nat nz
  have ep : (pos+1).toNat = pos.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  rw [byte_drop src pos (by omega),skipZString,List.dropWhile_cons]
  split at h
  · rename_i eq
    cases h
    simp [eq,ep]
    omega
  rename_i ne
  have nz' : (src.getByte pos).toNat ≠ 0 := fun eq => ne (UInt8.toNat_inj.mp eq)
  obtain ⟨eq,le,sz⟩ := skipString_ok hs (by omega) h
  rw [ep] at eq
  simp only [nz',bne_iff_ne,ne_eq,not_false_eq_true,ite_true]
  exact ⟨eq,by omega,sz⟩
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem optionalString_ok {src : RoBytes} {pos stop : UInt64}
    (hs : src.data.size < 2^64) (hp : pos.toNat ≤ src.data.size)
    (f mask : UInt8) (i : Nat) (hm : mask.toNat = 2^i)
    (h : (if f &&& mask = 0 then some pos else skipString src pos (src.len-pos)) = some stop) :
    (if f.toNat.testBit i then skipZString (src.toList.drop pos.toNat)
      else some (src.toList.drop pos.toNat)) = some (src.toList.drop stop.toNat) ∧
    pos.toNat ≤ stop.toNat ∧ stop.toNat ≤ src.data.size := by
  rw [flag_bit f mask i hm]
  split at h
  · rename_i eq
    cases h
    simp [eq,hp]
  rename_i ne
  simp only [ne,decide_false,Bool.not_false,ite_true]
  exact skipString_ok hs (by rw [remaining hs hp];omega) h

theorem extra_ok {src : RoBytes} {pos : UInt64}
    (hs : src.data.size < 2^64) (hp : pos.toNat ≤ src.data.size) (f : UInt8) :
    let skip := if f &&& 4 = 0 then 0 else (src.readU16LE pos).toUInt64 + 2
    ¬src.len-pos < skip →
    (if f.toNat.testBit 2 then skipExtra (src.toList.drop pos.toNat)
      else some (src.toList.drop pos.toNat)) = some (src.toList.drop (pos+skip).toNat) ∧
    pos.toNat ≤ (pos+skip).toNat ∧ (pos+skip).toNat ≤ src.data.size := by
  rw [flag_bit f 4 2 rfl]
  dsimp only
  split
  · rename_i eq
    simp [eq,hp]
  rename_i ne
  intro h
  have bound := room hs hp h
  have sz := (src.readU16LE pos).toNat_lt
  have count : ((src.readU16LE pos).toUInt64+2).toNat = (src.readU16LE pos).toNat+2 := by
    rw [UInt64.toNat_add,UInt16.toNat_toUInt64,show (2:UInt64).toNat = 2 by rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [count] at bound
  rw [UInt64.toNat_add,count,Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,by omega,bound⟩
  have two : pos.toNat+2 ≤ src.data.size := by omega
  rw [bytes2_at hs two,RoBytes.readU16LE_eq_of_le _ _ hs two,leU16_toNat] at *
  have fit : (src.getByte pos).toNat + 256*(src.getByte (pos+1)).toNat ≤
      (src.toList.drop (pos.toNat+2)).length := by
    rw [List.length_drop,RoBytes.toList,toList_size]
    omega
  simp only [ne,decide_false,Bool.not_false,ite_true,skipExtra,guard,fit,
    Option.bind_eq_bind,Option.bind,pure,List.drop_drop]
  congr 2
  omega

theorem header_prefix {src : RoBytes} {off : UInt64}
    (hs : src.data.size < 2^64) (ten : off.toNat + 10 ≤ src.data.size)
    (h : ¬(src.readU16LE off ≠ 0x8B1F || src.getByte (off+2) ≠ 8 ||
      src.getByte (off+3) &&& 224 ≠ 0) = true) :
    (src.getByte (off+3)).toNat &&& 224 = 0 ∧
    ∃ a b c d e f, src.toList.drop off.toNat =
      31 :: 139 :: 8 :: src.getByte (off+3) :: a :: b :: c :: d :: e :: f ::
        src.toList.drop (off+10).toNat := by
  simp at h
  obtain ⟨⟨magic,cm⟩,flags⟩ := h
  rw [← UInt8.toNat_inj,UInt8.toNat_and] at flags
  rw [RoBytes.readU16LE_eq_of_le _ _ hs (by omega)] at magic
  have id1 : src.getByte off = 31 := by
    rw [← lo16_leU16 (src.getByte off) (src.getByte (off+1)),magic]; rfl
  have id2 : src.getByte (off+1) = 139 := by
    rw [← hi16_leU16 (src.getByte off) (src.getByte (off+1)),magic]; rfl
  rw [bytes4_at hs (by omega),id1,id2,cm,
    byte_drop_at (p := off) hs 4 4 rfl (by omega),
    byte_drop_at (p := off) hs 5 5 rfl (by omega),
    byte_drop_at (p := off) hs 6 6 rfl (by omega),
    byte_drop_at (p := off) hs 7 7 rfl (by omega),
    byte_drop_at (p := off) hs 8 8 rfl (by omega),
    byte_drop_at (p := off) hs 9 9 rfl ten,UInt64.toNat_add,
    show (10:UInt64).toNat = 10 by rfl,Nat.mod_eq_of_lt (by omega)]
  exact ⟨flags,_,_,_,_,_,_,rfl⟩

-- The specification elaborates the optional fields into branches with a shared continuation.
theorem bind_field {α β : Type} (p : Prop) [Decidable p] (x y : Option α)
    (k : α → Option β) :
    (if p then x.bind k else y.bind k) = (if p then x else y).bind k := by
  split <;> rfl

theorem header_fields {bs rest extra name comment : List UInt8} {flg : UInt8}
    (flags : flg.toNat &&& 224 = 0)
    (prefixEq : ∃ a b c d e f, bs = 31 :: 139 :: 8 :: flg :: a :: b :: c :: d :: e :: f :: rest)
    (he : (if flg.toNat.testBit 2 then skipExtra rest else some rest) = some extra)
    (hn : (if flg.toNat.testBit 3 then skipZString extra else some extra) = some name)
    (hc : (if flg.toNat.testBit 4 then skipZString name else some name) = some comment) :
    gzipHeader bs = (do
      if flg.toNat.testBit 1 then
        let a :: b :: payload := comment | none
        let header := bs.take (bs.length - comment.length)
        guard ((crc32Spec header).toNat % 65536 = a.toNat + 256 * b.toNat)
        return payload
      return comment) := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := prefixEq
  simp only [gzipHeader,guard,flags,true_and,ite_true,Option.bind_eq_bind,pure]
  rw [Option.bind_some]
  rw [bind_field,he,Option.bind_some,bind_field,hn,Option.bind_some,bind_field,hc,Option.bind_some]
  rfl

theorem gzipStart_ok {src off pos}
    (hs : src.data.size < 2^64) (ho : off.toNat ≤ src.data.size)
    (h : gzipStart src off = some pos) :
    gzipHeader (src.toList.drop off.toNat) = some (src.toList.drop pos.toNat) ∧
    pos.toNat ≤ src.data.size := by
  unfold gzipStart at h
  split at h
  · cases h
  rename_i size
  have ten : off.toNat+10 ≤ src.data.size := room hs ho size
  have start : (off+10).toNat = off.toNat+10 := by
    rw [UInt64.toNat_add,show (10:UInt64).toNat = 10 by rfl,Nat.mod_eq_of_lt (by omega)]
  dsimp only at h
  split at h
  · cases h
  rename_i valid
  obtain ⟨flags,head⟩ := header_prefix hs ten valid
  let f := src.getByte (off+3)
  generalize es : (if src.getByte (off+3) &&& 4 = 0 then 0 else
    (src.readU16LE (off+10)).toUInt64 + 2) = skip at h
  split at h
  · cases h
  rename_i space
  rw [← es] at space
  obtain ⟨extra,le1,h1⟩ := extra_ok (pos := off+10) hs (by omega) f space
  subst skip
  split at h
  · cases h
  rename_i nameEnd hn
  obtain ⟨name,le2,h2⟩ := optionalString_ok hs h1 f 8 3 rfl hn
  split at h
  · cases h
  rename_i stop hc
  obtain ⟨comment,le3,h3⟩ := optionalString_ok hs h2 f 16 4 rfl hc
  rw [header_fields flags head extra name comment,flag_bit _ 2 1 rfl]
  split at h
  · rename_i noCrc
    cases h
    simp [noCrc,h3]
  rename_i hasCrc
  split at h
  · cases h
  rename_i left
  have two : stop.toNat+2 ≤ src.data.size := room hs h3 left
  split at h
  · rename_i crc
    cases h
    have le : off.toNat ≤ stop.toNat := by omega
    have count := UInt64.toNat_sub_of_le stop off (UInt64.le_iff_toNat_le.mpr le)
    rw [← UInt16.toNat_inj,UInt32.toNat_toUInt16,crc32RangeRo_eq_spec _ _ _ hs (by omega),
      count,RoBytes.readU16LE_eq_of_le _ _ hs two,leU16_toNat] at crc
    have len : (src.toList.drop off.toNat).length - (src.toList.drop stop.toNat).length =
        stop.toNat-off.toNat := by
      simp only [List.length_drop,RoBytes.toList,toList_size]
      omega
    rw [UInt64.toNat_add,show (2:UInt64).toNat = 2 by rfl,Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_,two⟩
    simp only [hasCrc,decide_false,Bool.not_false,ite_true,len]
    rw [bytes2_at hs two]
    simp only [guard,crc,ite_true,Option.bind_eq_bind,Option.bind,pure]
  · cases h

theorem member_crc {acc b : LinBuf} (wf : acc.Wf) (hist : History acc.toList b) :
    (b.len-acc.len).toNat = (chunk acc.toList b).length ∧
    crcLoop b.toRoBytes acc.len (b.len-acc.len) 0xFFFFFFFF ^^^ 0xFFFFFFFF =
      crc32Spec (chunk acc.toList b) := by
  have size := congrArg List.length hist.split
  rw [LinBuf.toList,toList_size,List.length_append] at size
  have start : acc.len.toNat = acc.toList.length := by
    rw [LinBuf.len_toNat wf,LinBuf.toList,toList_size]
  have sub : (b.len-acc.len).toNat = (chunk acc.toList b).length := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,start,LinBuf.len_toNat hist.wf];omega),
      LinBuf.len_toNat hist.wf,start];omega
  refine ⟨sub,?_⟩
  have eq := crc32RangeRo_eq_spec b.toRoBytes acc.len (b.len-acc.len)
    (Nat.lt_of_le_of_lt hist.wf.1 hist.wf.2)
    (by change acc.len.toNat + _ ≤ b.data.size;rw [start,sub,← size];exact Nat.le_refl _)
  rw [start,sub] at eq
  change _ = crc32Spec ((chunk acc.toList b).take (chunk acc.toList b).length) at eq
  rw [List.take_length] at eq
  exact eq

theorem memberAt_ok {src off cap out next sc sc' acc} (wf : LinBuf.Wf acc)
    (hs : src.data.size < 2^64) (ho : off.toNat ≤ src.data.size)
    (h : memberAt src off cap sc acc = some (sc',out,next)) :
    gzipMember (src.toList.drop off.toNat) = some (chunk acc.toList out,src.toList.drop next.toNat) ∧
    next.toNat ≤ src.data.size ∧ History acc.toList out := by
  unfold memberAt at h
  split at h
  · cases h
  rename_i pos start
  obtain ⟨header,hp⟩ := gzipStart_ok hs ho start
  obtain ⟨suffix,sz⟩ := suffix_ok hs hp
  let body := suffixAt src pos
  change body.data.size = _ at sz
  have small : body.data.size < 2^64 := by rw [sz];exact Nat.lt_of_le_of_lt (Nat.sub_le ..) hs
  dsimp only at h
  split at h
  · cases h
  rename_i enough
  have eight : (8:UInt64).toNat ≤ body.data.size := by
    rw [← roLen small]; exact UInt64.not_lt.mp enough
  split at h
  · cases h
  rename_i nextSc b used he
  obtain ⟨raw,hist⟩ := inflateAppend_spec wf he
  obtain ⟨length,checksum⟩ := member_crc wf hist
  change inflateRawList body.toList 32768 = some (chunk acc.toList b,used.toNat) at raw
  split at h
  · cases h
  rename_i space
  have bound : used.toNat+8 ≤ body.data.size := by
    rw [Nat.add_comm]; exact room small eight space
  split at h
  · cases h
  rename_i size
  have isize : body.readU32LE (used+4) = UInt32.ofNat (chunk acc.toList b).length := by
    rw [Decidable.not_not.mp size]
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32,length,UInt32.toNat_ofNat']
  simp only [crcKeep_eq,checksum] at h
  split at h
  case isFalse => cases h
  rename_i sum
  cases h
  have ep : (used+4).toNat = used.toNat+4 := by
    rw [UInt64.toNat_add,show (4:UInt64).toNat = 4 by rfl,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨a,b,c,d,first,crc,_⟩ := trailer (p := used) small (by omega)
  obtain ⟨e,f,g,j,second,len,_⟩ := trailer (p := used+4) small (by omega)
  rw [ep] at second
  have endPos : (pos+used+8).toNat = pos.toNat + (used.toNat+8) := by
    rw [UInt64.toNat_add,UInt64.toNat_add,show (8:UInt64).toNat = 8 by rfl,
      Nat.mod_eq_of_lt (by omega : pos.toNat + used.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  refine ⟨?_,by omega,hist⟩
  have tail : body.toList.drop (used.toNat+4+4) = src.toList.drop (pos+used+8).toNat := by
    rw [show body.toList = _ from suffix,List.drop_drop,endPos]
  rw [tail] at second
  rw [← suffix] at header
  change gzipHeader _ = some body.toList at header
  simp only [gzipMember,header,raw,first,second,guard,crc.trans sum,len.trans isize,
    ite_true,Option.bind_eq_bind,Option.bind,pure]

theorem moreMembers_ok {src off cap fuel sc acc sc' out} (wf : LinBuf.Wf acc)
    (hs : src.data.size < 2^64) (ho : off.toNat ≤ src.data.size)
    (h : moreMembers src off cap fuel sc acc = some (sc',out)) :
    gzipMembers fuel.toNat (src.toList.drop off.toNat) acc.toList = some out.toList := by
  rw [moreMembers] at h
  split at h
  · cases h
  rename_i nf
  split at h
  · cases h
  rename_i nextSc b pos member
  obtain ⟨decode,hp,hist⟩ := memberAt_ok wf hs ho member
  rw [← pred64_nat nf,gzipMembers,decode]
  simp only [Option.bind_eq_bind,Option.bind,← hist.split]
  split at h
  · rename_i done
    cases h
    rw [done,roLen hs,List.drop_eq_nil_of_le (by simp [RoBytes.toList])]
    rfl
  rename_i more
  have nonempty : (src.toList.drop pos.toNat).isEmpty ≠ true := by
    rw [ne_eq,List.isEmpty_iff,List.drop_eq_nil_iff,RoBytes.toList,toList_size]
    exact fun le => more (UInt64.toNat_inj.mp ((Nat.le_antisymm hp le).trans (roLen hs).symm))
  rw [ite_eq_right nonempty]
  exact moreMembers_ok hist.wf hs hp h
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

theorem inflateGzipInto_sound {src maxOut sc initialOut sc' out}
    (h : inflateGzipInto src maxOut sc initialOut = some (sc',out)) :
    gzipSpec src.toByteArray = some out.data := by
  unfold inflateGzipInto at h
  split at h
  · cases h
  rename_i valid
  have hs := fitsInput_sound (src := src) (by simpa using valid)
  have result := moreMembers_ok (LinBuf.clear_wf _) hs (Nat.zero_le _) h
  rw [roLen hs,UInt64.toNat_zero,List.drop_zero,LinBuf.clear_toList] at result
  change gzipMembers src.toByteArray.size src.toByteArray.toList [] = _ at result
  simp only [gzipSpec,result,Option.bind_eq_bind,Option.bind,pure,LinBuf.toList,toBytes_list]

theorem inflateGzip_sound {src maxOut out} (h : inflateGzip src maxOut = some out) :
    gzipSpec src.toByteArray = some out.data := by
  unfold inflateGzip at h
  split at h
  · cases h
  obtain ⟨_,e⟩ := finishInflate_ok h
  exact inflateGzipInto_sound e

end LambekZip
