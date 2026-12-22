import LambekZip.Deflate
import LambekZip.Checksum

/-! Single-stream zlib and single-member gzip. Headers, blocks and trailers
share the same output buffer. -/
namespace LambekZip
open LambekStd Deflate
namespace Framing

def zlibHeader (out : LinBuf) := (start out).writeU16LE 0x9c78

def gzipStart (out : LinBuf) : Option BitWriter :=
  match (start out).writeU32LE 0x00088b1f with
  | none => none
  | some w =>
    match w.writeU32LE 0 with
    | none => none
    | some w => w.writeU16LE 0xff00

def zlibEnd (w : BitWriter) (src : RoBytes) (sc : DeflateScratch) : Into :=
  match w.writeU32BE (adler32Ro src) with
  | none => sc.freeThen none
  | some v => finish v sc

def gzipEnd (w : BitWriter) (src : RoBytes) (sc : DeflateScratch) : Into :=
  match w.writeU32LE (crc32Ro src) with
  | none => sc.freeThen none
  | some w =>
    match w.writeU32LE src.len.toUInt32 with
    | none => sc.freeThen none
    | some v => finish v sc

def zh : List UInt8 := [0x78,0x9c]
def gh : List UInt8 := [0x1f,0x8b,8,0,0,0,0,0,0,0xff]

theorem zlibHeader_ok {out w} (h : zlibHeader out = some w) :
    w.Wf ∧ w.bitCount = 0 ∧ w.out.toList = zh := by
  have a := BitWriter.writeU16LE_spec h
  exact ⟨a.wf,a.count,by rw [a.toList,start_empty]; rfl⟩

theorem gzipStart_ok {out w} (h : gzipStart out = some w) :
    w.Wf ∧ w.bitCount = 0 ∧ w.out.toList = gh := by
  unfold gzipStart at h
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  rename_i b hb
  have c := BitWriter.writeU16LE_spec h
  refine ⟨c.wf,c.count,?_⟩
  rw [c.toList,BitWriter.writeU32LE_toList hb,BitWriter.writeU32LE_toList ha,start_empty]
  rfl

theorem zlibEnd_ok {src : RoBytes} {w sc r out}
    (hs : src.data.size < 2^64) (h : zlibEnd w src sc = some (r,out)) :
    out.data.toList = w.out.toList ++ (putLeU32 (adler32Spec src.toList)).reverse := by
  unfold zlibEnd at h
  split at h <;> try contradiction
  rename_i v hv
  rw [finish_eq h,← adler32Ro_eq_spec src hs]
  exact BitWriter.writeU32BE_toList hv

theorem size_eq (src : RoBytes) (hs : src.data.size < 2^64) :
    src.len.toUInt32 = UInt32.ofNat src.toList.length := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32,roLen hs,UInt32.toNat_ofNat',RoBytes.toList,toList_size]

theorem gzipEnd_ok {src : RoBytes} {w sc r out}
    (hs : src.data.size < 2^64) (h : gzipEnd w src sc = some (r,out)) :
    out.data.toList = w.out.toList ++
      (putLeU32 (crc32Spec src.toList) ++ putLeU32 (UInt32.ofNat src.toList.length)) := by
  unfold gzipEnd at h
  split at h <;> try contradiction
  rename_i u hu
  split at h <;> try contradiction
  rename_i v hv
  have e := BitWriter.writeU32LE_toList hv
  rw [BitWriter.writeU32LE_toList hu,crc32Ro_eq_spec src hs,size_eq src hs,List.append_assoc] at e
  rw [finish_eq h]
  exact e

def checkAdler (out tail : List UInt8) : Option ByteArray := do
  let a :: b :: c :: d :: _ := tail | none
  guard (wordLE d c b a = adler32Spec out)
  return out.toByteArray

theorem word (v : UInt32) :
    wordLE (lo16 (lo32 v)) (hi16 (lo32 v)) (lo16 (hi32 v)) (hi16 (hi32 v)) = v :=
  BitWriter.wordLE_putLeU32 v

theorem adler_ok (out : List UInt8) :
    checkAdler out (putLeU32 (adler32Spec out)).reverse = some out.toByteArray := by
  have ok := word (adler32Spec out)
  simp only [putLeU32,putLeU16,List.cons_append,List.nil_append,List.reverse_cons,
    List.reverse_nil,checkAdler,guard] at ok ⊢
  rw [ite_eq_left ok]; rfl

theorem zlib_read {b : ByteArray} {payload out : List UInt8} {n : Nat}
    (e : b.toList = zh ++ payload) (rd : inflateRawList payload 32768 = some (out,n)) :
    zlibSpec b = checkAdler out (payload.drop n) := by
  rw [zlibSpec,e]
  have cm : (0x78:UInt8).toNat = 120 := rfl
  have fl : (0x9c:UInt8).toNat = 156 := rfl
  simp only [zh,List.cons_append,List.nil_append,cm,fl,guard,
    ite_eq_left (by decide : 156 &&& 32 = 0),
    show (2:Nat)^(120/16+8) = 32768 by decide,Option.bind_eq_bind,Option.bind,pure,rd]
  rfl

def checkGzip (out tail : List UInt8) : Option (List UInt8 × List UInt8) := do
  let a :: b :: c :: d :: e :: f :: g :: h :: rest := tail | none
  guard (wordLE a b c d = crc32Spec out)
  guard (wordLE e f g h = UInt32.ofNat out.length)
  return (out,rest)

theorem trailer_ok (out : List UInt8) :
    checkGzip out (putLeU32 (crc32Spec out) ++ putLeU32 (UInt32.ofNat out.length)) =
      some (out,[]) := by
  have crc := word (crc32Spec out)
  have size := word (UInt32.ofNat out.length)
  simp only [putLeU32,putLeU16,List.cons_append,List.nil_append,checkGzip,guard] at crc size ⊢
  rw [ite_eq_left crc,ite_eq_left size]; rfl

theorem member_ok {s : RoBytes} {raw : List UInt8} (rd : Raw s raw) :
    gzipMember (gh ++ (raw ++
      (putLeU32 (crc32Spec s.toList) ++ putLeU32 (UInt32.ofNat s.toList.length)))) =
      some (s.toList,[]) := by
  have hdr (xs : List UInt8) : gzipHeader (gh ++ xs) = some xs := rfl
  rw [gzipMember,hdr]
  have gate (xs : List UInt8) :
      (do
        let (out,k) ← inflateRawList (raw ++ xs) 32768
        checkGzip out ((raw ++ xs).drop k)) = checkGzip s.toList xs := by
    rw [rd xs]
    simp only [Option.bind_eq_bind,Option.bind,List.drop_left]
  exact (gate _).trans (trailer_ok s.toList)

theorem gzip_read {s : RoBytes} {raw : List UInt8} {b : ByteArray} (rd : Raw s raw)
    (e : b.toList = gh ++ (raw ++
      (putLeU32 (crc32Spec s.toList) ++ putLeU32 (UInt32.ofNat s.toList.length)))) :
    gzipSpec b = some s.data := by
  have pos : 0 < b.size := by
    rw [← toList_size,e,List.length_append]
    exact Nat.lt_of_lt_of_le (by decide : 0 < gh.length) (Nat.le_add_right _ _)
  rw [gzipSpec,e,← Nat.succ_pred_eq_of_pos pos,gzipMembers,member_ok rd]
  simp only [Option.bind_eq_bind,Option.bind,List.isEmpty_nil,ite_true,pure,
    List.nil_append,RoBytes.toList,from_list]

end Framing
open Framing

def deflateZlibInto (src : RoBytes) (level : UInt64) (sc : DeflateScratch) (out : LinBuf) :
    Option (DeflateScratch × LinBuf) :=
  match zlibHeader out with
  | none => sc.freeThen none
  | some w =>
    match deflateRawToWriter w src level sc with
    | none => none
    | some (w,sc) => zlibEnd w src sc

def deflateZlib (src : RoBytes) (level : UInt64) : Option LinBuf :=
  match allocate src with
  | none => none
  | some (sc,out) => release (deflateZlibInto src level sc out)

theorem deflateZlibInto_roundtrip {src : RoBytes} {level sc out sc' res}
    (hs : src.data.size < 2^64) (h : deflateZlibInto src level sc out = some (sc',res)) :
    zlibSpec res.data = some src.data := by
  unfold deflateZlibInto at h
  split at h <;> try contradiction
  rename_i w hw
  obtain ⟨wf,cz,head⟩ := zlibHeader_ok hw
  split at h <;> try contradiction
  rename_i v r hv
  obtain ⟨_,_,raw,e,_,rd⟩ := deflateRawToWriter_roundtrip wf hs cz hv
  have app := zlibEnd_ok hs h
  rw [e,head,List.append_assoc] at app
  have dec := rd (putLeU32 (adler32Spec src.toList)).reverse
  rw [zlib_read app dec,List.drop_left,adler_ok,RoBytes.toList,from_list]

theorem deflateZlib_roundtrip {src : RoBytes} {level res}
    (hs : src.data.size < 2^64) (h : deflateZlib src level = some res) :
    zlibSpec res.data = some src.data := by
  unfold deflateZlib at h
  split at h <;> try contradiction
  obtain ⟨_,eq⟩ := release_eq h
  exact deflateZlibInto_roundtrip hs eq

def deflateGzipInto (src : RoBytes) (level : UInt64) (sc : DeflateScratch) (out : LinBuf) :
    Option (DeflateScratch × LinBuf) :=
  match gzipStart out with
  | none => sc.freeThen none
  | some w =>
    match deflateRawToWriter w src level sc with
    | none => none
    | some (w,sc) => gzipEnd w src sc

def deflateGzip (src : RoBytes) (level : UInt64) : Option LinBuf :=
  match allocate src with
  | none => none
  | some (sc,out) => release (deflateGzipInto src level sc out)

theorem deflateGzipInto_roundtrip {src : RoBytes} {level sc out sc' res}
    (hs : src.data.size < 2^64) (h : deflateGzipInto src level sc out = some (sc',res)) :
    gzipSpec res.data = some src.data := by
  unfold deflateGzipInto at h
  split at h <;> try contradiction
  rename_i w hw
  obtain ⟨wf,cz,head⟩ := gzipStart_ok hw
  split at h <;> try contradiction
  rename_i v r hv
  obtain ⟨_,_,raw,e,_,rd⟩ := deflateRawToWriter_roundtrip wf hs cz hv
  have app := gzipEnd_ok hs h
  rw [e,head,List.append_assoc] at app
  exact gzip_read (raw := raw) rd app

theorem deflateGzip_roundtrip {src : RoBytes} {level res}
    (hs : src.data.size < 2^64) (h : deflateGzip src level = some res) :
    gzipSpec res.data = some src.data := by
  unfold deflateGzip at h
  split at h <;> try contradiction
  obtain ⟨_,eq⟩ := release_eq h
  exact deflateGzipInto_roundtrip hs eq

end LambekZip
