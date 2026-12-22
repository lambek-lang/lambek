import LambekZip.BitWriter
import LambekZip.HuffmanEnc
import LambekStd.BitOps

/-! Blockwise RFC 1951 encoding. The hash chains and the cost model are
heuristics. The emission pass checks the proposed parse against the input,
so neither the search strategy nor scratch contents enter the contract. -/
namespace LambekZip
open LambekStd
namespace Deflate
open HuffEnc

-- A transparent spelling of the recurrence in BitOps.ctz64.
def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 == 0 then trailing n (x / 2) + 1 else 0

theorem trailing_ok (n x : Nat) : trailing n x ≤ n ∧ 2^trailing n x ∣ x := by
  induction n generalizing x with
  | zero => simp [trailing]
  | succ n ih =>
    rw [trailing]
    split
    · rename_i h
      obtain ⟨le,dv⟩ := ih (x/2)
      refine ⟨Nat.succ_le_succ le,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm]
      have e := Nat.mod_add_div x 2
      rw [Nat.eq_of_beq_eq_true h,Nat.zero_add] at e
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left 2 dv) (by rw [e]; exact Nat.dvd_refl _)
    · simp

def common (x y : UInt64) := BitOps.ctz64 (x ^^^ y) >>> 3

theorem low_eq (x y : UInt64) :
    (common x y).toNat ≤ 8 ∧
    ∀ j < (common x y).toNat, x.toNat / 2^(8*j) % 256 = y.toNat / 2^(8*j) % 256 := by
  have ct (z : UInt64) : BitOps.ctz64 z = UInt64.ofNat (trailing 64 z.toNat) := rfl
  obtain ⟨le,dv⟩ := trailing_ok 64 (x ^^^ y).toNat
  have en : (common x y).toNat = trailing 64 (x ^^^ y).toNat / 8 := by
    rw [common,ct,UInt64.toNat_shiftRight,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    rfl
  rw [en]
  refine ⟨by omega,fun j hj => ?_⟩
  have z := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (show 8*j+8 ≤ trailing 64 (x ^^^ y).toNat by omega)) dv)
  rw [UInt64.toNat_xor,Nat.xor_mod_two_pow] at z
  have e := congrArg (· ^^^ y.toNat % 2^(8*j+8)) z
  rw [cancelXor,Nat.zero_xor,Nat.pow_add] at e
  exact (mod_div_digit x.toNat (2^(8*j)) 256).symm.trans
    ((congrArg (· / 2^(8*j)) e).trans (mod_div_digit ..))

def byte (s : RoBytes) (i : Nat) := s.toList.getD i 0

theorem get_byte (s : RoBytes) (p : UInt64) (hp : p.toNat < s.data.size) :
    s.getByte p = byte s p.toNat := by
  rw [RoBytes.getByte_eq_of_lt _ _ hp,byte,RoBytes.toList,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hp),getElem_toList]
  rfl

theorem add_nat {i j : UInt64} (h : i.toNat+j.toNat < 2^64) :
    (i+j).toNat = i.toNat+j.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

theorem get_add {s : RoBytes} {p k : UInt64} (hs : s.data.size < 2^64)
    (hp : p.toNat+k.toNat < s.data.size) :
    s.getByte (p+k) = byte s (p.toNat+k.toNat) := by
  have e := add_nat (Nat.lt_trans hp hs)
  rw [get_byte _ _ (by omega),e]

theorem digit (w : UInt64) (j : Nat) (hj : j < 8) :
    ((putLeU64 w).getD j 0).toNat = w.toNat / 2^(8*j) % 256 := by
  rw [← checksumBytes64]
  have atShift (k : UInt64) : (w >>> k).toUInt8.toNat =
      w.toNat / 2^(k.toNat % 64) % 256 := by
    rw [UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  match j with
  | 0 => exact (UInt64.toNat_toUInt8 w).trans (by rw [Nat.mul_zero,Nat.pow_zero,Nat.div_one])
  | 1 => exact atShift 8
  | 2 => exact atShift 16
  | 3 => exact atShift 24
  | 4 => exact atShift 32
  | 5 => exact atShift 40
  | 6 => exact atShift 48
  | 7 => exact atShift 56
  | _+8 => omega

theorem wide_byte {s : RoBytes} {p : UInt64} (hs : s.data.size < 2^64)
    (hp : p.toNat+8 ≤ s.data.size) (j : Nat) (hj : j < 8) :
    (byte s (p.toNat+j)).toNat = (s.readU64LE p).toNat / 2^(8*j) % 256 := by
  rw [← digit _ j hj,RoBytes.readU64LE_eq_of_le _ _ hs hp,putLeU64_leU64]
  have e (k : UInt64) (hk : k.toNat < 8) :
      s.getByte (p+k) = byte s (p.toNat+k.toNat) := get_add hs (by omega)
  rw [get_byte _ _ (by omega),e 1 (by decide),e 2 (by decide),e 3 (by decide),
    e 4 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide)]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _+8 => omega

def mismatch (x y : Simd128) : UInt64 :=
  (x.eqU8 y).bitmaskU8 ^^^ 0xffff

theorem mismatch_bound (x y : Simd128) (h : mismatch x y ≠ 0) :
    (BitOps.ctz64 (mismatch x y)).toNat ≤ 16 := by
  let m := mismatch x y
  have bound (v : Simd128) : v.bitmaskU8.toNat < 2^16 := by
    let f := fun i => if v.lane .u8 i < 128 then 0 else 1
    change (UInt64.ofNat (Simd.pack 2 16 f)).toNat < _
    rw [UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Simd.pack_lt (by decide) _ _)
  have size : m.toNat < 2^16 := by
    rw [show m = _ from mismatch.eq_def x y,UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow (bound _) (by decide)
  have pos : 0 < m.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat.inj e)
  obtain ⟨_,dv⟩ := trailing_ok 64 m.toNat
  have lt : trailing 64 m.toNat < 16 := by
    exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt size
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) (Nat.le_of_dvd pos dv))
  have ct (u : UInt64) : BitOps.ctz64 u = UInt64.ofNat (trailing 64 u.toNat) := rfl
  rw [ct,UInt64.toNat_ofNat']
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_of_lt lt)

theorem mismatch_low (x y : Simd128) (j : Nat) (hj : j < 16)
    (lt : j < (BitOps.ctz64 (mismatch x y)).toNat) :
    x.lane .u8 j = y.lane .u8 j := by
  let m := mismatch x y
  obtain ⟨_,dv⟩ := trailing_ok 64 m.toNat
  have ct (u : UInt64) : BitOps.ctz64 u = UInt64.ofNat (trailing 64 u.toNat) := rfl
  rw [ct,UInt64.toNat_ofNat'] at lt
  have below := Nat.lt_of_lt_of_le lt (Nat.mod_le ..)
  have z := congrArg (fun u : Nat => u.testBit j) (Nat.mod_eq_zero_of_dvd dv)
  change (m.toNat % 2^(trailing 64 m.toNat)).testBit j = Nat.testBit 0 j at z
  have mask : ∀ i : Fin 16, (0xffff : UInt64).toNat.testBit i.val = true := by decide
  rw [Nat.testBit_mod_two_pow,decide_eq_true below,Bool.true_and,Nat.zero_testBit,
    show m = _ from mismatch.eq_def x y,UInt64.toNat_xor,Nat.testBit_xor,
    Simd128.bitmaskU8_bit _ _ hj,mask ⟨j,hj⟩] at z
  have eq : (x.eqU8 y).lane .u8 j = if x.lane .u8 j = y.lane .u8 j then 255 else 0 := by
    refine (Simd128.lane_tab .u8 (fun i =>
      if (UInt64.ofNat (x.lane .u8 i)).toNat = (UInt64.ofNat (y.lane .u8 i)).toNat
      then 255 else 0) _ hj).trans ?_
    have cast (v : Simd128) := UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans (simdByteLt v j) (by decide : 2^8 < UInt64.size))
    rw [cast,cast]
    split <;> rfl
  apply Decidable.byContradiction
  intro ne
  rw [eq,ite_eq_right ne] at z
  exact Bool.noConfusion (show true = false from z)

theorem vector_byte {s : RoBytes} {p : UInt64} (hs : s.data.size < 2^64)
    (hp : p.toNat+16 ≤ s.data.size) (j : Nat) (hj : j < 16) :
    (byte s (p.toNat+j)).toNat = (s.readSimd128 p).lane .u8 j := by
  rw [RoBytes.readSimd128_eq _ _ hp]
  change _ = ((s.readU64LE p).toNat + 2^64*(s.readU64LE (p+8)).toNat) / (2^8)^j % 256
  rw [← Nat.pow_mul]
  by_cases low : j < 8
  · have e : 2^64 = 2^(8*j) * 2^(64-8*j) := by
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [wide_byte hs (by omega) j low,e,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by apply Nat.two_pow_pos),
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
        (show 2^8 ∣ 2^(64-8*j) from Nat.pow_dvd_pow _ (by omega)) _),Nat.add_zero,Nat.mod_mod]
  · have e : (p+8).toNat = p.toNat+8 := add_nat (by simp; omega)
    have shift : 8*j = 64 + 8*(j-8) := by omega
    rw [show p.toNat+j = (p+8).toNat+(j-8) by omega,wide_byte hs (by omega) _ (by omega),
      shift,Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (s.readU64LE p).toNat_lt,Nat.zero_add]

def matchLoop (s : RoBytes) (a b k n : UInt64) : UInt64 :=
  if 16 ≤ n then
    let mask := mismatch (s.readSimd128 (a+k)) (s.readSimd128 (b+k))
    if mask = 0 then matchLoop s a b (k+16) (n-16) else k + BitOps.ctz64 mask
  else if 8 ≤ n then
    let x := s.readU64LE (a+k)
    let y := s.readU64LE (b+k)
    if x ^^^ y = 0 then matchLoop s a b (k+8) (n-8) else k + common x y
  else if n = 0 then k
  else if s.getByte (a+k) = s.getByte (b+k) then matchLoop s a b (k+1) (n-1)
  else k
termination_by n.toNat
decreasing_by
  · have h : 16 ≤ n := by assumption
    rw [UInt64.toNat_sub_of_le _ _ h]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < (16:UInt64).toNat) h) (by decide)
  · rw [UInt64.toNat_sub_of_le _ _ (by assumption)]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < (8:UInt64).toNat)
      (by exact (by assumption : 8 ≤ n))) (by decide)
  · exact pred64_lt (by assumption)

def matchLen64 (s : RoBytes) (a b n : UInt64) := matchLoop s a b 0 n

def Same (s : RoBytes) (a b : UInt64) (n : Nat) :=
  ∀ j < n, byte s (a.toNat+j) = byte s (b.toNat+j)

theorem same_add {s a b k n} (h : Same s a b k)
    (e : ∀ i < n, byte s (a.toNat+k+i) = byte s (b.toNat+k+i)) :
    Same s a b (k+n) := by
  intro j hj
  by_cases lt : j < k
  · exact h j lt
  simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt lt)] using e (j-k) (by omega)

theorem wide_same {s : RoBytes} {a b k : UInt64} (hs : s.data.size < 2^64)
    (ha : a.toNat+k.toNat+8 ≤ s.data.size) (hb : b.toNat+k.toNat+8 ≤ s.data.size)
    (h : Same s a b k.toNat) :
    let c := common (s.readU64LE (a+k)) (s.readU64LE (b+k))
    c.toNat ≤ 8 ∧ Same s a b (k.toNat+c.toNat) := by
  obtain ⟨le,eq⟩ := low_eq (s.readU64LE (a+k)) (s.readU64LE (b+k))
  refine ⟨le,same_add h fun i hi => ?_⟩
  have ea : (a+k).toNat = a.toNat+k.toNat := add_nat (by omega)
  have eb : (b+k).toNat = b.toNat+k.toNat := add_nat (by omega)
  rw [← ea,← eb,← UInt8.toNat_inj,wide_byte hs (by omega) _ (by omega),
    wide_byte hs (by omega) _ (by omega)]
  exact eq i hi

theorem match_ok {s : RoBytes} {a b k n : UInt64} (hs : s.data.size < 2^64)
    (ha : a.toNat+k.toNat+n.toNat ≤ s.data.size)
    (hb : b.toNat+k.toNat+n.toNat ≤ s.data.size) (h : Same s a b k.toNat) :
    Same s a b (matchLoop s a b k n).toNat := by
  rw [matchLoop]
  split
  · rename_i hn
    have le : 16 ≤ n.toNat := hn
    have ea : (a+k).toNat = a.toNat+k.toNat := add_nat (by omega)
    have eb : (b+k).toNat = b.toNat+k.toNat := add_nat (by omega)
    let m := mismatch (s.readSimd128 (a+k)) (s.readSimd128 (b+k))
    have same (r : Nat) (hr : r ≤ 16) (ct : r ≤ (BitOps.ctz64 m).toNat) :
        Same s a b (k.toNat+r) := by
      apply same_add h
      intro i hi
      rw [← ea,← eb,← UInt8.toNat_inj,vector_byte hs (by omega) _ (by omega),
        vector_byte hs (by omega) _ (by omega)]
      exact mismatch_low _ _ i (by omega) (Nat.lt_of_lt_of_le hi ct)
    change Same s a b (if m = 0 then matchLoop s a b (k+16) (n-16) else k+BitOps.ctz64 m).toNat
    split
    · rename_i hz
      have sub : (n-16).toNat = n.toNat-16 := UInt64.toNat_sub_of_le _ _ hn
      have add : (k+16).toNat = k.toNat+16 := add_nat (by simp; omega)
      apply match_ok hs (by omega) (by omega)
      rw [add]
      exact same 16 (by decide) (by rw [hz,BitOps.ctz64_zero]; decide)
    · rename_i nz
      have bound : (BitOps.ctz64 m).toNat ≤ 16 := mismatch_bound _ _ nz
      rw [add_nat (by omega)]
      exact same _ bound (Nat.le_refl _)
  · split
    · rename_i hn
      have le : 8 ≤ n.toNat := hn
      obtain ⟨bound,ok⟩ := wide_same hs (by omega) (by omega) h
      dsimp only
      split
      · rename_i hz
        have c : common (s.readU64LE (a+k)) (s.readU64LE (b+k)) = 8 := by
          rw [common,hz,BitOps.ctz64_zero]; rfl
        rw [c] at ok
        have sub : (n-8).toNat = n.toNat-8 := UInt64.toNat_sub_of_le _ _ hn
        have add : (k+8).toNat = k.toNat+8 := add_nat (by simp; omega)
        apply match_ok hs (by omega) (by omega)
        rw [add]; exact ok
      · rw [add_nat (by omega)]; exact ok
    · split
      · exact h
      · rename_i nz
        have sub := pred64_nat nz
        split
        · rename_i eq
          have add : (k+1).toNat = k.toNat+1 := add_nat (by simp; omega)
          apply match_ok hs (by omega) (by omega)
          rw [add]
          apply same_add h
          intro i hi
          have : i = 0 := by omega
          rw [this,Nat.add_zero,Nat.add_zero,← get_add hs (by omega),← get_add hs (by omega)]
          exact eq
        · exact h
termination_by n.toNat
decreasing_by
  · have h : 16 ≤ n := by assumption
    rw [UInt64.toNat_sub_of_le _ _ h]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < (16:UInt64).toNat) h) (by decide)
  · omega
  · exact pred64_lt (by assumption)

theorem match_bound (s : RoBytes) (a b k n : UInt64) :
    (matchLoop s a b k n).toNat ≤ k.toNat+n.toNat := by
  have add (i : UInt64) : (k+i).toNat ≤ k.toNat+i.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_le _ _
  rw [matchLoop]
  split
  · rename_i hn
    dsimp only
    split
    · have sub : (n-16).toNat = n.toNat-16 := UInt64.toNat_sub_of_le _ _ hn
      have le : 16 ≤ n.toNat := hn
      apply Nat.le_trans (match_bound s a b (k+16) (n-16))
      have step : (k+16).toNat ≤ k.toNat+16 := add 16
      omega
    · rename_i nz
      exact Nat.le_trans (add _) (Nat.add_le_add_left
        (Nat.le_trans (mismatch_bound _ _ nz) (show 16 ≤ n.toNat from hn)) _)
  · split
    · rename_i hn
      dsimp only
      split
      · have sub : (n-8).toNat = n.toNat-8 := UInt64.toNat_sub_of_le _ _ hn
        have le : 8 ≤ n.toNat := hn
        apply Nat.le_trans (match_bound s a b (k+8) (n-8))
        have step : (k+8).toNat ≤ k.toNat+8 := add 8
        omega
      · exact Nat.le_trans (add _) (Nat.add_le_add_left
          (Nat.le_trans (low_eq _ _).1 (show 8 ≤ n.toNat from hn)) _)
    · split
      · exact Nat.le_add_right _ _
      rename_i nz
      split
      · have sub := pred64_nat nz
        apply Nat.le_trans (match_bound s a b (k+1) (n-1))
        have step : (k+1).toNat ≤ k.toNat+1 := add 1
        omega
      · exact Nat.le_add_right _ _
termination_by n.toNat
decreasing_by
  · have h : 16 ≤ n := by assumption
    rw [UInt64.toNat_sub_of_le _ _ h]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < (16:UInt64).toNat) h) (by decide)
  · omega
  · exact pred64_lt (by assumption)

theorem matchLen64_same {s : RoBytes} {a b n : UInt64} (hs : s.data.size < 2^64)
    (ha : a.toNat+n.toNat ≤ s.data.size) (hb : b.toNat+n.toNat ≤ s.data.size) :
    Same s a b (matchLen64 s a b n).toNat :=
  match_ok hs ha hb (fun _ hj => False.elim (Nat.not_lt_zero _ hj))

theorem matchLen64_eq {s : RoBytes} {a b n : UInt64} (hs : s.data.size < 2^64)
    (ha : a.toNat+n.toNat ≤ s.data.size) (hb : b.toNat+n.toNat ≤ s.data.size) :
    ∀ j < (matchLen64 s a b n).toNat,
      s.getByte (a+UInt64.ofNat j) = s.getByte (b+UInt64.ofNat j) := by
  intro j hj
  have le : (matchLen64 s a b n).toNat ≤ n.toNat := by
    simpa only [matchLen64,UInt64.toNat_zero,Nat.zero_add] using match_bound s a b 0 n
  have e : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by change j < 2^64; omega)
  rw [get_add hs (by omega),get_add hs (by omega),e]
  exact matchLen64_same hs ha hb j hj

theorem extend (xs : List UInt8) (p d n : Nat) (hd : 0 < d) (hp : d ≤ p)
    (hn : p+n ≤ xs.length)
    (eq : ∀ j < n, xs.getD (p-d+j) 0 = xs.getD (p+j) 0) :
    LambekZip.lz77ExtendList (xs.take p) d n = some (xs.take (p+n)) := by
  induction n generalizing p with
  | zero => exact lz77ExtendList_zero ⟨hd,by rw [List.length_take]; omega⟩
  | succ n ih =>
    have len : (xs.take p).length = p := by rw [List.length_take]; omega
    have e := eq 0 (by omega)
    simp only [Nat.add_zero,List.getD_eq_getElem?_getD] at e
    rw [lz77ExtendList_succ ⟨hd,by omega⟩,len,List.getElem?_take,ite_eq_left (by omega),e,
      List.getElem?_eq_getElem (by omega),Option.getD_some,
      ← List.take_succ_eq_append_getElem (by omega),← Nat.add_assoc,Nat.add_right_comm]
    apply ih _ (by omega) (by omega)
    intro j hj
    rw [show p+1-d+j = p-d+(j+1) by omega,show p+1+j = p+(j+1) by omega]
    exact eq _ (by omega)

/- Entries contain the symbol, extra width and base in bits 0..8,
9..12 and 13..28. One large-distance entry covers 128 values. -/
@[inline] def symbol (v : UInt32) := (v % 512).toUInt64
@[inline] def width (v : UInt32) := (v / 512 % 16).toUInt64
@[inline] def base (v : UInt32) := (v / 8192).toUInt64

def firstValue (lo i : Nat) := (if i < 256 then i else (i-256)*128) + lo
def span (i : Nat) := if i < 258 then 1 else 128

def scan (ref : Nat → Option (Nat × Nat)) (lo hi i : Nat) : List UInt8 → Bool
  | [] => true
  | a::b::c::d::bs =>
    let v := a.toNat + 256*b.toNat + 65536*(c.toNat + 256*d.toNat)
    let s := v % 512
    let w := v / 512 % 16
    let b := v / 8192
    let n := firstValue lo i
    s < hi && (hi ≠ 286 || 257 ≤ s) && ref s = some (b,w) &&
      b ≤ n && n+span i ≤ b+2^w && scan ref lo hi (i+1) bs
  | _ => false

def Valid (ref : Nat → Option (Nat × Nat)) (hi x : Nat) (v : UInt32) : Prop :=
  (symbol v).toNat < hi ∧ (hi = 286 → 257 ≤ (symbol v).toNat) ∧
  ref (symbol v).toNat = some ((base v).toNat,(width v).toNat) ∧
  (base v).toNat ≤ x ∧ x - (base v).toNat < 2^(width v).toNat

theorem scan_ok {ref lo hi i bs} (h : scan ref lo hi i bs = true)
    (j x : Nat) (sz : j*4+4 ≤ bs.length)
    (range : firstValue lo (i+j) ≤ x ∧ x < firstValue lo (i+j)+span (i+j)) :
    Valid ref hi x (firstLE (bs.drop (j*4))) := by
  induction j generalizing i bs with
  | succ j ih =>
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp at sz
    | a::b::c::d::bs =>
      rw [scan,Bool.and_eq_true] at h
      rw [Nat.succ_mul]
      apply ih h.2
      · simp only [List.length_cons] at sz; omega
      · rw [show i+1+j = i+j.succ by omega]; exact range
  | zero =>
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp at sz
    | a::b::c::d::bs =>
      rw [scan,Bool.and_eq_true] at h
      rw [Nat.add_zero] at range
      have ok := h.1
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨lt,low⟩,e⟩,l⟩,r⟩ := ok
      change Valid _ _ _ (leU32 a b c d)
      simp only [Valid,symbol,base,width,UInt32.toNat_toUInt64,UInt32.toNat_mod,
        UInt32.toNat_div,leU32,join32_toNat,leU16_toNat]
      refine ⟨lt,fun hh => low.resolve_left (by simp [hh]),e,Nat.le_trans l range.1,?_⟩
      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans l range.1) (Nat.lt_of_lt_of_le range.2 r)

@[inline] def lookup (b : ByteArray) (i : UInt64) :=
  (RoBytes.ofByteArray b).readU32LE (i*4)

theorem lookup_ok {ref lo hi} {b : ByteArray} {count : Nat}
    (h : scan ref lo hi 0 b.data.toList = true) (size : b.size = count*4)
    (bound : count ≤ 512) {i : UInt64} (small : i.toNat < count) (x : Nat)
    (range : firstValue lo i.toNat ≤ x ∧ x < firstValue lo i.toNat+span i.toNat) :
    Valid ref hi x (lookup b i) := by
  have off : (i*4).toNat = i.toNat*4 := by
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (by change i.toNat*4 < 2^64; omega)]; rfl
  have sz : (RoBytes.ofByteArray b).data.size = count*4 := size
  rw [lookup,read_first _ _ (by omega) (by omega),off]
  exact scan_ok h _ _ (by rw [Array.length_toList,ByteArray.size_data,size]; omega)
    (by simpa using range)

def lenCodeBytes : ByteArray := ByteArray.mk #[
  1,97,0,0,2,129,0,0,3,161,0,0,4,193,0,0,5,225,0,0,6,1,1,0,7,33,1,0,8,65,1,0,
  9,99,1,0,9,99,1,0,10,163,1,0,10,163,1,0,11,227,1,0,11,227,1,0,12,35,2,0,12,35,2,0,
  13,101,2,0,13,101,2,0,13,101,2,0,13,101,2,0,14,229,2,0,14,229,2,0,14,229,2,0,14,229,2,0,
  15,101,3,0,15,101,3,0,15,101,3,0,15,101,3,0,16,229,3,0,16,229,3,0,16,229,3,0,16,229,3,0,
  17,103,4,0,17,103,4,0,17,103,4,0,17,103,4,0,17,103,4,0,17,103,4,0,17,103,4,0,17,103,4,0,
  18,103,5,0,18,103,5,0,18,103,5,0,18,103,5,0,18,103,5,0,18,103,5,0,18,103,5,0,18,103,5,0,
  19,103,6,0,19,103,6,0,19,103,6,0,19,103,6,0,19,103,6,0,19,103,6,0,19,103,6,0,19,103,6,0,
  20,103,7,0,20,103,7,0,20,103,7,0,20,103,7,0,20,103,7,0,20,103,7,0,20,103,7,0,20,103,7,0,
  21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,
  21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,21,105,8,0,
  22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,
  22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,22,105,10,0,
  23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,
  23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,23,105,12,0,
  24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,
  24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,24,105,14,0,
  25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,
  25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,
  25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,
  25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,25,107,16,0,
  26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,
  26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,
  26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,
  26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,26,107,20,0,
  27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,
  27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,
  27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,
  27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,27,107,24,0,
  28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,
  28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,
  28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,
  28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,28,107,28,0,29,65,32,0]

theorem lenCode_checked : scan lenBase 3 286 0 lenCodeBytes.data.toList = true := by
  decide +kernel

def distCodeBytes : ByteArray := ByteArray.mk #[
  0,32,0,0,1,64,0,0,2,96,0,0,3,128,0,0,4,162,0,0,4,162,0,0,5,226,0,0,5,226,0,0,
  6,36,1,0,6,36,1,0,6,36,1,0,6,36,1,0,7,164,1,0,7,164,1,0,7,164,1,0,7,164,1,0,
  8,38,2,0,8,38,2,0,8,38,2,0,8,38,2,0,8,38,2,0,8,38,2,0,8,38,2,0,8,38,2,0,
  9,38,3,0,9,38,3,0,9,38,3,0,9,38,3,0,9,38,3,0,9,38,3,0,9,38,3,0,9,38,3,0,
  10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,
  10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,10,40,4,0,
  11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,
  11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,11,40,6,0,
  12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,
  12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,
  12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,
  12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,12,42,8,0,
  13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,
  13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,
  13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,
  13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,13,42,12,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,14,44,16,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,15,44,24,0,
  0,32,0,0,14,44,16,0,16,46,32,0,17,46,48,0,18,48,64,0,18,48,64,0,19,48,96,0,19,48,96,0,
  20,50,128,0,20,50,128,0,20,50,128,0,20,50,128,0,21,50,192,0,21,50,192,0,21,50,192,0,21,50,192,0,
  22,52,0,1,22,52,0,1,22,52,0,1,22,52,0,1,22,52,0,1,22,52,0,1,22,52,0,1,22,52,0,1,
  23,52,128,1,23,52,128,1,23,52,128,1,23,52,128,1,23,52,128,1,23,52,128,1,23,52,128,1,23,52,128,1,
  24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,
  24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,24,54,0,2,
  25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,
  25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,25,54,0,3,
  26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,
  26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,
  26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,
  26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,26,56,0,4,
  27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,
  27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,
  27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,
  27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,27,56,0,6,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,28,58,0,8,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,
  29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12,29,58,0,12]

theorem distCode_checked : scan distBase 1 30 0 distCodeBytes.data.toList = true := by
  decide +kernel

-- Mask before addressing the static arrays so the compiler can discharge
-- the wide-load bounds checks even for untrusted token words.
@[inline] def lenCode (n : UInt64) := lookup lenCodeBytes ((n-3)%256)
@[inline] def distCode (d : UInt64) :=
  let i := d-1
  lookup distCodeBytes ((if i < 256 then i else 256+i/128)%512)

theorem lenCode_ok {n : UInt64} (lo : 3 ≤ n.toNat) (hi : n.toNat ≤ 258) :
    Valid lenBase 286 n.toNat (lenCode n) := by
  have e : (n-3).toNat = n.toNat-3 := UInt64.toNat_sub_of_le _ _ lo
  apply lookup_ok (count := 256) lenCode_checked (by decide +kernel) (by decide)
  · rw [UInt64.toNat_mod,e]; exact Nat.mod_lt _ (by decide)
  · rw [UInt64.toNat_mod,e,Nat.mod_eq_of_lt (by change n.toNat-3 < 256; omega)]
    unfold firstValue span
    split <;> split <;> constructor <;> omega

theorem distCode_ok {d : UInt64} (lo : 1 ≤ d.toNat) (hi : d.toNat ≤ 32768) :
    Valid distBase 30 d.toNat (distCode d) := by
  have e : (d-1).toNat = d.toNat-1 := UInt64.toNat_sub_of_le _ _ lo
  apply lookup_ok (count := 512) distCode_checked (by decide +kernel) (by decide)
  · rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
  · rw [UInt64.toNat_mod]
    split
    · rename_i h
      have le : (d-1).toNat < 256 := h
      rw [Nat.mod_eq_of_lt (by change (d-1).toNat < 512; omega),firstValue,span,
        ite_eq_left le,ite_eq_left (show (d-1).toNat < 258 by omega)]
      constructor <;> omega
    · rename_i h
      have ge : 256 ≤ (d-1).toNat := UInt64.not_lt.mp h
      have a : ((d-1)/128).toNat = (d.toNat-1)/128 := by rw [UInt64.toNat_div,e]; rfl
      have b : (256+(d-1)/128).toNat = 256+(d.toNat-1)/128 := by
        rw [add_nat (by rw [a]; change 256 + _ < 2^64; omega),a]; rfl
      rw [b,Nat.mod_eq_of_lt (by change _ < 512; omega),firstValue,span]
      split <;> split <;> constructor <;> omega

end Deflate
open Deflate HuffEnc

structure DeflateScratch where
  head : LinU32Buf
  prev : LinU32Buf
  toks : LinU32Buf
  litFreqs : LinU32Buf
  distFreqs : LinU32Buf
  work : Work

namespace DeflateScratch
def alloc (_ : Unit) : Option DeflateScratch :=
  match LinU32Buf.allocTag 0 32768 with
  | none => none
  | some a =>
    match LinU32Buf.allocTag 1 32768 with
    | none => a.freeThen none
    | some b =>
      match LinU32Buf.allocTag 2 32768 with
      | none => b.freeThen (a.freeThen none)
      | some t =>
        match LinU32Buf.alloc 286 with
        | none => t.freeThen (b.freeThen (a.freeThen none))
        | some l =>
          match LinU32Buf.alloc 30 with
          | none => l.freeThen (t.freeThen (b.freeThen (a.freeThen none)))
          | some d =>
            match workAlloc () with
            | none => d.freeThen (l.freeThen (t.freeThen (b.freeThen (a.freeThen none))))
            | some w =>
              some ⟨a,b,t,l,d,w⟩

def freeThen {α : Type} (sc : DeflateScratch) (x : α) : α :=
  let ⟨a,b,t,l,d,w⟩ := sc
  a.freeThen (b.freeThen (t.freeThen (l.freeThen (d.freeThen (w.freeThen x)))))

end DeflateScratch
namespace Deflate

structure Tuning where
  chain : UInt64
  nice : UInt64
  skip : Bool

def tuning (level : UInt64) : Tuning :=
  if level = 1 then ⟨4,32,true⟩ else if level = 2 then ⟨6,32,true⟩ else
  if level = 3 then ⟨8,64,true⟩ else if level = 4 then ⟨12,64,true⟩ else
  if level = 5 then ⟨16,96,true⟩ else if level = 7 then ⟨32,128,false⟩ else
  if level = 8 then ⟨64,192,false⟩ else if level = 9 then ⟨128,258,false⟩ else
  ⟨24,128,true⟩

@[inline] def hashAt (s : RoBytes) (i : UInt64) :=
  ((s.readU32LE i * 2654435761) >>> 17).toUInt64

def insert (s : RoBytes) (head prev : LinU32Buf) (i n : UInt64) :
    LinU32Buf × LinU32Buf :=
  if n = 0 then (head,prev) else
  let h := hashAt s i
  let old := head.get h
  insert s (head.set h (i+1).toUInt32) (prev.set (i &&& 32767) old) (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Subtract modulo 2^32 first, keeping the 32 KiB window across rollover.
def search (s : RoBytes) (prev : LinU32Buf) (p lim nice fuel : UInt64)
    (node : UInt32) (best dist : UInt64) : LinU32Buf × UInt64 × UInt64 :=
  if fuel = 0 then (prev,best,dist) else
  let d := (p.toUInt32 + 1 - node).toUInt64
  if node = 0 || d = 0 || d > 32768 || d > p then (prev,best,dist) else
  let a := p-d
  let n := if s.getByte (a+best) = s.getByte (p+best) && s.readU32LE a = s.readU32LE p
           then matchLen64 s a p lim else 0
  if n ≥ nice || n = lim then (prev,n,d) else
  let next := prev.get (a &&& 32767)
  if n > best then search s prev p lim nice (fuel-1) next n d
  else search s prev p lim nice (fuel-1) next best dist
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

structure Parse where
  head : LinU32Buf
  prev : LinU32Buf
  toks : LinU32Buf
  lf : LinU32Buf
  df : LinU32Buf
  stop : UInt64
  pos : UInt64
  fixed : UInt64
  extra : UInt64

@[inline] def fixedWidth (sym : UInt64) :=
  ((RoBytes.ofByteArray fixedLitLenEncBytes).getByte (sym*4)).toUInt64

-- The checked tables already satisfy these alphabet bounds (scan_ok).
-- Expose them at the load site, where the packed field alone has nine bits.
@[inline] def freqIndex (word : UInt32) (last : UInt64) :=
  let i := symbol word
  if i < last then i else last

def parse (s : RoBytes) (cfg : Tuning) (hi : UInt64) (head prev toks lf df : LinU32Buf)
    (fuel p cost extra : UInt64) : Parse :=
  if fuel = 0 then ⟨head,prev,toks,lf,df,fuel,p,cost,extra⟩ else
  if hi ≤ p then ⟨head,prev,toks,lf,df,fuel,p,cost,extra⟩ else
  -- The block starts with 32768 slots and consumes one per token.
  let slot := (fuel-1) &&& 32767
  let lim := if hi-p < 258 then hi-p else 258
  let (prev,n,d) := if lim < 4 then (prev,0,0) else
    search s prev p lim cfg.nice cfg.chain (head.get (hashAt s p)) 0 0
  if n < 3 then
    let x := s.getByte p
    let i := x.toUInt64
    let f := lf.get i
    let (head,prev) := insert s head prev p 1
    parse s cfg hi head prev (toks.set slot x.toUInt32) (lf.set i (f+1)) df
      (fuel-1) (p+1) (cost+fixedWidth i) extra
  else
    let l := lenCode n
    let b := distCode d
    let i := freqIndex l 285
    let j := freqIndex b 29
    let f := lf.get i
    let g := df.get j
    let t := (0x80000000 : UInt32) ||| ((d-1).toUInt32 <<< 9) ||| (n-3).toUInt32
    let (head,prev) := if cfg.skip && 32 ≤ n then
        let (head,prev) := insert s head prev p 1
        -- Preserve short periods when skipping the interior of a long match.
        insert s head prev (p+n-8) 8
      else insert s head prev p n
    parse s cfg hi head prev (toks.set slot t) (lf.set i (f+1)) (df.set j (g+1))
      (fuel-1) (p+n) (cost+fixedWidth i+5) (extra+width l+width b)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- 0 = stored, 1 = fixed, 2 = dynamic. The initial fixed cost covers
-- BFINAL/BTYPE and EOB. Stored padding depends on the incoming bit count.
def choose (wk : Work) (lf df : LinU32Buf) (offset size stop cost extra : UInt64) :
    Work × LinU32Buf × LinU32Buf × UInt64 :=
  let stored := 3+((5-offset) &&& 7)+32+size*8
  let fixed := cost+extra
  let mode : UInt64 := if stored ≤ fixed then 0 else 1
  if stop > 32640 && size < 256 then (wk,lf,df,mode) else
  let (wk,lf,df,bits) := priceDynamic wk lf df extra
  (wk,lf,df,if bits < fixed && bits < stored then 2 else mode)

structure Block where
  scratch : DeflateScratch
  pos : UInt64
  stop : UInt64
  mode : UInt64

def planBlock (s : RoBytes) (cfg : Tuning) (a b t l d : LinU32Buf) (wk : Work)
    (start offset : UInt64) : Block :=
  let hi := if s.len-start > 65535 then start+65535 else s.len
  -- fill and set preserve all five lengths throughout the parse.
  if 32768 ≤ a.len && 32768 ≤ b.len && 32768 ≤ t.len && 286 ≤ l.len && 30 ≤ d.len then
    let ⟨a,b,t,l,d,stop,p,c,e⟩ := parse s cfg hi a b t ((l.fill 0).set 256 1)
      (d.fill 0) 32768 start 10 0
    let (wk,l,d,m) := choose wk l d offset (p-start) stop c e
    ⟨⟨a,b,t,l,d,wk⟩,p,stop,m⟩
  else ⟨⟨a,b,t,l,d,wk⟩,hi,32768,0⟩

def plan (s : RoBytes) (cfg : Tuning) (sc : DeflateScratch) (start offset : UInt64) : Block :=
  let ⟨a,b,t,l,d,wk⟩ := sc
  planBlock s cfg a b t l d wk start offset

/- Scalar words separate the read-only table borrows from the writer
transfer. Zero denotes an absent dynamic code. -/
def Entry (ct : CanonicalTable) (s : UInt64) (v : UInt32) : Prop :=
  v ≠ 0 → prefixFree ct = true ∧ ∃ l x, Code.mk s.toNat l x ∈ ct ∧
    x < 2^l ∧ v = packEntry l x

theorem fixed_entry {ls b n}
    (built : buildCanonicalTable ls = some (canonical ls))
    (ok : scanFixed (cursors ls) ls (ByteArray.data b).toList = true)
    (len : ls.length = n) (size : b.size = n*4) (small : n ≤ 288)
    {s : UInt64} (hs : s.toNat < n) :
    Entry (canonical ls) s (lookup b s) := by
  obtain ⟨l,v,_,lt,mem,word⟩ := fixed_lookup ok len size small hs
  exact fun _ => ⟨built_prefixFree built,l,v,mem,lt,word⟩

@[inline] def code (dyn : Bool) (fixedTable : ByteArray) (l : UInt16) (word : UInt32)
    (s : UInt64) : UInt32 :=
  if dyn then if l = 0 then 0 else word else lookup fixedTable s

def Table (dyn : Bool) (b : Book) (n : UInt64) (fixedTable : ByteArray) (ct : CanonicalTable) :=
  ∀ s : UInt64, s.toNat < n.toNat →
    Entry ct s (code dyn fixedTable (b.lens.get s) (b.codes.get s) s)

theorem dynamic_entry {b n} (g : Good b n false) (fixedTable : ByteArray) :
    Table true b n fixedTable (canonical (toNatList b.lens n)) := by
  intro s hs
  simp only [code,ite_true]
  split
  · exact fun h => False.elim (h rfl)
  rename_i nz
  obtain ⟨v,lt,mem,word⟩ := g.1.lookup s hs (fun e => nz (UInt16.toNat_inj.mp e))
  exact fun _ => ⟨built_prefixFree g.1.table,_,v,mem,lt,word⟩

theorem fixed_lit (b : Book) : Table false b 286 fixedLitLenEncBytes fixedLitLenTable := by
  intro s hs
  simp only [code,Bool.false_eq_true,ite_false]
  exact fixed_entry (s := s) (n := 288) fixedLitLen_built litScan (by decide +kernel)
    (by decide +kernel) (by decide) (Nat.lt_trans hs (by decide))

theorem fixed_dist (b : Book) : Table false b 30 fixedDistEncBytes fixedDistTable := by
  intro s hs
  simp only [code,Bool.false_eq_true,ite_false]
  exact fixed_entry (s := s) (n := 32) fixedDist_built distScan (by decide +kernel)
    (by decide +kernel) (by decide) (Nat.lt_trans hs (by decide))

def put (w : BitWriter) (v : UInt32) : Option BitWriter :=
  if v = 0 then w.freeThen none else writeEntry w v

theorem put_ok {w v : BitWriter} {ct sym word} (hw : w.Wf) (ok : Entry ct sym word)
    (h : put w word = some v) :
    v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ 0 < bs.length ∧
      ∀ rest, readSymbol ct (bs ++ rest) = some (sym.toNat,rest) := by
  unfold put at h
  split at h <;> try contradiction
  rename_i nz
  obtain ⟨pf,l,x,mem,lt,eq⟩ := ok nz
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp pf _ mem)).1
  obtain ⟨wf,e⟩ := entry_ok hw eq lt bounds.2.1 h
  exact ⟨wf,_,e,by rw [natToBits_length]; exact bounds.1,
    hit (a := ⟨sym.toNat,l,x⟩) pf mem lt⟩

def putField (w : BitWriter) (x : UInt64) (v : UInt32) :=
  if width v = 0 then some w else w.writeBits (x-base v) (width v)

theorem putField_ok {w v : BitWriter} {ref limit x word} (hw : w.Wf)
    (ok : Valid ref limit (UInt64.toNat x) word) (h : putField w x word = some v) :
    v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ ∀ rest,
      readExtra (base word).toNat (width word).toNat (bs ++ rest) = some (x.toNat,rest) := by
  have le : (width word).toNat ≤ 32 := by
    rw [width,UInt32.toNat_toUInt64,UInt32.toNat_mod]
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by decide)
  have lo := ok.2.2.2.1
  suffices v.Wf ∧ v.bits = w.bits ++ natToBits (width word).toNat (x.toNat-(base word).toNat) from
    ⟨this.1,_,this.2,read_count lo ok.2.2.2.2⟩
  unfold putField at h
  split at h
  · rename_i e
    cases h
    rw [e]
    exact ⟨hw,(List.append_nil _).symm⟩
  · exact ⟨BitWriter.writeBits_wf hw le h,by
      rw [BitWriter.writeBits_bits hw le h,UInt64.toNat_sub_of_le _ _ lo]⟩

def putPair (w : BitWriter) (l d : UInt64) (lc dc : UInt32) : Option BitWriter :=
  match put w lc with
  | none => none
  | some w =>
    match putField w l (lenCode l) with
    | none => none
    | some w =>
      match put w dc with
      | none => none
      | some w => putField w d (distCode d)

theorem read_pair {dist sym window bits out lb lw mid l dsym more db dw tail d result}
    (hl : lenBase sym = some (lb,lw)) (he : readExtra lb lw bits = some (l,mid))
    (hs : readSymbol dist mid = some (dsym,more)) (hd : distBase dsym = some (db,dw))
    (hf : readExtra db dw more = some (d,tail)) (hw : d ≤ window)
    (hx : LambekZip.lz77ExtendList out d l = some result) :
    readMatch dist sym window bits out = some (result,tail) := by
  simp only [readMatch,hl,he,hs,hd,hf,hx,Option.bind_eq_bind,Option.bind,guard,ite_eq_left hw,pure]

def Step (lit dist : CanonicalTable) (before after : List UInt8) (bs : List Bool) : Prop :=
  0 < bs.length ∧ ∀ rest k, compressedBlock lit dist 32768 (k+1) before (bs ++ rest) =
    compressedBlock lit dist 32768 k after rest

theorem pair_step {lit dist before after bs mid sym}
    (lo : 257 ≤ sym) (hs : ∀ rest, readSymbol lit (bs ++ rest) = some (sym,mid ++ rest))
    (hm : ∀ rest, readMatch dist sym 32768 (mid ++ rest) before = some (after,rest))
    (pos : 0 < bs.length) : Step lit dist before after bs := by
  refine ⟨pos,fun rest k => ?_⟩
  simp only [compressedBlock,hs,hm,Option.bind_eq_bind,Option.bind,
    ite_eq_right (show sym ≠ 256 by omega),ite_eq_right (show ¬sym < 256 by omega)]

theorem putPair_ok {w v : BitWriter} {l d : UInt64} {lc dc lit dist before after}
    (hw : w.Wf) (lo : 3 ≤ l.toNat) (hi : l.toNat ≤ 258) (dl : 1 ≤ d.toNat)
    (dh : d.toNat ≤ 32768) (el : Entry lit (symbol (lenCode l)) lc)
    (ed : Entry dist (symbol (distCode d)) dc)
    (hx : LambekZip.lz77ExtendList before d.toNat l.toNat = some after)
    (h : putPair w l d lc dc = some v) :
    v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ Step lit dist before after bs := by
  have vl := lenCode_ok lo hi
  have vd := distCode_ok dl dh
  unfold putPair at h
  split at h <;> try contradiction
  rename_i u hu
  obtain ⟨wu,a,ea,pa,ra⟩ := put_ok hw el hu
  split at h <;> try contradiction
  rename_i y hy
  obtain ⟨wy,b,eb,rb⟩ := putField_ok wu vl hy
  split at h <;> try contradiction
  rename_i z hz
  obtain ⟨wz,c,ec,_,rc⟩ := put_ok wy ed hz
  obtain ⟨wv,e,ee,re⟩ := putField_ok wz vd h
  refine ⟨wv,a ++ (b ++ (c ++ e)),by rw [ee,ec,eb,ea]; simp only [List.append_assoc],?_⟩
  apply pair_step (mid := b ++ (c ++ e)) (vl.2.1 rfl)
  · intro rest
    rw [List.append_assoc,ra]
  · intro rest
    rw [List.append_assoc,List.append_assoc]
    exact read_pair vl.2.2.1 (rb _) (rc _) vd.2.2.1 (re _) dh hx
  · rw [List.length_append]; omega

def history (s : RoBytes) (i : UInt64) := s.toList.take i.toNat

def validCopy (s : RoBytes) (p l d : UInt64) : Bool :=
  3 ≤ l && l ≤ 258 && 1 ≤ d && d ≤ 32768 && d ≤ p && p ≤ s.len && l ≤ s.len-p &&
    l ≤ matchLen64 s (p-d) p l

theorem src_len {s : RoBytes} (hs : s.data.size < 2^64) : s.len.toNat = s.data.size :=
  UInt64.toNat_ofNat_of_lt' hs

theorem copy_ok {s : RoBytes} {p l d : UInt64} (hs : s.data.size < 2^64)
    (h : validCopy s p l d = true) :
    3 ≤ l.toNat ∧ l.toNat ≤ 258 ∧ 1 ≤ d.toNat ∧ d.toNat ≤ 32768 ∧
    LambekZip.lz77ExtendList (history s p) d.toNat l.toNat = some (history s (p+l)) := by
  simp only [validCopy,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨lo,hi⟩,dl⟩,dh⟩,dp⟩,ps⟩,lp⟩,e⟩ := h
  have b : l.toNat ≤ (s.len-p).toNat := lp
  rw [UInt64.toNat_sub_of_le _ _ ps,src_len hs] at b
  have le : p.toNat ≤ s.data.size := (src_len hs) ▸ (show p.toNat ≤ s.len.toNat from ps)
  have bound : p.toNat+l.toNat ≤ s.data.size := by omega
  have sub := UInt64.toNat_sub_of_le p d dp
  have same := matchLen64_same (a := p-d) hs (by omega) bound
  refine ⟨lo,hi,dl,dh,?_⟩
  rw [history,history,add_nat (Nat.lt_of_le_of_lt bound hs)]
  apply extend _ p.toNat d.toNat l.toNat dl dp (by rw [RoBytes.toList,toList_size]; exact bound)
  intro j hj
  rw [← sub]
  exact same j (Nat.lt_of_lt_of_le hj e)

structure Item where
  len : UInt64
  dist : UInt64
  literal : UInt64

@[inline] def Item.litSym (t : Item) :=
  if t.dist = 0 then t.literal else symbol (lenCode t.len)

@[inline] def Item.distSym (t : Item) :=
  if t.dist = 0 then 0 else symbol (distCode t.dist)

@[inline] def unpack (t : UInt32) : Item :=
  if t < 0x80000000 then ⟨1,0,t.toUInt64⟩ else
  let l := (t &&& 511).toUInt64+3
  let d := ((t >>> 9) &&& 32767).toUInt64+1
  ⟨l,d,0⟩

def emitItem (w : BitWriter) (s : RoBytes) (p : UInt64) (t : Item) (lc dc : UInt32) :
    Option BitWriter :=
  if t.dist = 0 then
    if p < s.len && t.len = 1 && t.litSym = (s.getByte p).toUInt64 then put w lc
    else w.freeThen none
  else if validCopy s p t.len t.dist then putPair w t.len t.dist lc dc
  else w.freeThen none

theorem literal_step {lit dist before bs} {x : UInt8} (pos : 0 < List.length bs)
    (hs : ∀ rest, readSymbol lit (bs ++ rest) = some (x.toNat,rest)) :
    Step lit dist before (before ++ [x]) bs := by
  have small : x.toNat < 256 := x.toNat_lt
  refine ⟨pos,fun rest k => ?_⟩
  simp only [compressedBlock,hs,Option.bind_eq_bind,Option.bind,
    ite_eq_right (Nat.ne_of_lt small),ite_eq_left small,UInt8.ofNat_toNat]

theorem history_next {s : RoBytes} {p : UInt64} (hs : s.data.size < 2^64) (hp : p < s.len) :
    history s (p+1) = history s p ++ [s.getByte p] := by
  have lt : p.toNat < s.len.toNat := hp
  rw [src_len hs] at lt
  have e : (p+1).toNat = p.toNat+1 := add_nat (by simp; omega)
  rw [history,history,e,List.take_succ_eq_append_getElem (by rw [RoBytes.toList,toList_size]; exact lt),
    get_byte _ _ lt,byte,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by
      rw [RoBytes.toList,toList_size]; exact lt)]
  rfl

theorem item_ok {s : RoBytes} {p : UInt64} {t : Item} {w v : BitWriter} {lit dist lc dc}
    (hs : s.data.size < 2^64) (hw : w.Wf)
    (hl : t.litSym.toNat < 286 → Entry lit t.litSym lc)
    (hd : t.distSym.toNat < 30 → Entry dist t.distSym dc)
    (h : emitItem w s p t lc dc = some v) :
    v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ Step lit dist (history s p) (history s (p+t.len)) bs := by
  unfold emitItem at h
  split at h
  · split at h
    · rename_i ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨hp,len⟩,sym⟩ := ok
      rw [sym,UInt8.toNat_toUInt64] at hl
      obtain ⟨wf,bs,e,pos,rd⟩ := put_ok hw (hl (Nat.lt_trans (s.getByte p).toNat_lt (by decide))) h
      rw [len,history_next hs hp]
      simp only [UInt8.toNat_toUInt64] at rd
      exact ⟨wf,bs,e,literal_step pos rd⟩
    · contradiction
  · rename_i nz
    split at h
    · rename_i check
      obtain ⟨lo,hi,dl,dh,hx⟩ := copy_ok hs check
      simp only [Item.litSym,Item.distSym,ite_eq_right nz] at hl hd
      exact putPair_ok hw lo hi dl dh (hl (lenCode_ok lo hi).1) (hd (distCode_ok dl dh).1) hx h
    · contradiction

abbrev PayloadOut := Option (BitWriter × LinU32Buf × Book × Book)

def payload (w : BitWriter) (s : RoBytes) (dyn : Bool) (ts : LinU32Buf)
    (ll : LinU16Buf) (lt : LinU32Buf) (dl : LinU16Buf) (dt : LinU32Buf)
    (p hi j stop : UInt64) : PayloadOut :=
  if j = stop then
    if p = hi then
      match put w (code dyn fixedLitLenEncBytes (ll.get 256) (lt.get 256) 256) with
      | none => ts.freeThen (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none))))
      | some v => some (v,ts,⟨ll,lt⟩,⟨dl,dt⟩)
    else w.freeThen (ts.freeThen (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none)))))
  else if j = 0 then
    w.freeThen (ts.freeThen (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none)))))
  else
    let t := unpack (ts.get (j-1))
    let l := t.litSym
    let d := t.distSym
    let lc := code dyn fixedLitLenEncBytes (ll.get l) (lt.get l) l
    let dc := code dyn fixedDistEncBytes (dl.get d) (dt.get d) d
    match emitItem w s p t lc dc with
    | none => ts.freeThen (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none))))
    | some v => payload v s dyn ts ll lt dl dt (p+t.len) hi (j-1) stop
termination_by j.toNat
decreasing_by exact pred64_lt (by assumption)

def Encoded (w v : BitWriter) (lit dist : CanonicalTable) (before after : List UInt8) :=
  v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ ∀ rest k, bs.length ≤ k →
    compressedBlock lit dist 32768 k before (bs ++ rest) = some (after,rest)

theorem encoded_step {w u v : BitWriter} {lit dist before mid after bs}
    (e : u.bits = w.bits ++ bs) (st : Step lit dist before mid bs)
    (tail : Encoded u v lit dist mid after) : Encoded w v lit dist before after := by
  obtain ⟨wf,cs,eq,rd⟩ := tail
  refine ⟨wf,bs++cs,by rw [eq,e,List.append_assoc],fun rest k hk => ?_⟩
  rw [List.length_append] at hk
  have := st.1
  cases k with
  | zero => omega
  | succ k => rw [List.append_assoc,st.2,rd _ _ (by omega)]

theorem encoded_end {w v : BitWriter} {lit dist before word}
    (hw : w.Wf) (ok : Entry lit 256 word) (h : put w word = some v) :
    Encoded w v lit dist before before := by
  obtain ⟨wf,bs,eq,pos,rd⟩ := put_ok hw ok h
  refine ⟨wf,bs,eq,fun rest k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    rw [compressedBlock,rd]
    rfl

theorem payload_ok {s : RoBytes} {w v : BitWriter} {dyn ts ll lt dl dt p hi j stop r a b lit dist}
    (hs : s.data.size < 2^64) (hw : w.Wf)
    (hl : Table dyn ⟨ll,lt⟩ 286 fixedLitLenEncBytes lit)
    (hd : Table dyn ⟨dl,dt⟩ 30 fixedDistEncBytes dist)
    (h : payload w s dyn ts ll lt dl dt p hi j stop = some (v,r,a,b)) :
    Encoded w v lit dist (history s p) (history s hi) := by
  rw [payload] at h
  split at h
  · split at h
    · rename_i e
      subst p
      split at h <;> try contradiction
      rename_i y hy
      cases h
      exact encoded_end hw (hl 256 (by decide)) hy
    · contradiction
  · split at h
    · contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i u hu
    obtain ⟨wf,bs,e,step⟩ := item_ok hs hw (t := unpack (ts.get (j-1)))
      (hl _) (hd _) hu
    exact encoded_step e step (payload_ok hs wf hl hd h)
termination_by j.toNat
decreasing_by exact pred64_lt (by assumption)

def Body (w v : BitWriter) (kind : Nat) (before after : List UInt8) :=
  v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ ∀ (rest : List Bool) (total offset pos : Nat),
    w.bits.length = offset*8+pos → total = pos+(bs++rest).length →
    decodeBlock kind total 32768 before (bs ++ rest) = some (after,rest)

theorem fixed_body {w v before after}
    (h : Encoded w v fixedLitLenTable fixedDistTable before after) : Body w v 1 before after := by
  obtain ⟨wf,bs,e,rd⟩ := h
  refine ⟨wf,bs,e,fun rest total _ _ _ _ => ?_⟩
  have r := rd rest ((bs++rest).length+1) (by rw [List.length_append]; omega)
  simp only [decodeBlock,fixedLitLen_built,fixedDist_built,Option.bind_eq_bind,Option.bind,r]

theorem dynamic_body {w u v a d before after} (h : Written w u a d 286 30)
    (enc : Encoded u v (canonical (toNatList a 286)) (canonical (toNatList d 30)) before after) :
    Body w v 2 before after := by
  obtain ⟨headerBits,eq,parseHeader⟩ := h
  obtain ⟨wf,bs,e,rd⟩ := enc
  refine ⟨wf,headerBits++bs,by rw [e,eq,List.append_assoc],fun rest total _ _ _ _ => ?_⟩
  have r := rd rest ((bs++rest).length+1) (by rw [List.length_append]; omega)
  rw [List.append_assoc]
  simp only [decodeBlock,parseHeader,Option.bind_eq_bind,Option.bind,r]

def stored (w : BitWriter) (s : RoBytes) (p n : UInt64) : Option BitWriter :=
  match w.alignByte with
  | none => none
  | some w =>
    match w.writeU16LE n.toUInt16 with
    | none => none
    | some w =>
      match w.writeU16LE (n.toUInt16 ^^^ 65535) with
      | none => none
      | some w => w.writeRoSlice s p n

theorem stored_ok {s : RoBytes} {p hi : UInt64} {w v : BitWriter} (hw : w.Wf)
    (hp : p ≤ hi) (small : hi-p ≤ 65535) (h : stored w s p (hi-p) = some v) :
    Body w v 0 (history s p) (history s hi) := by
  unfold stored at h
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i c hc
  obtain ⟨app,bound⟩ := BitWriter.writeRoSlice_spec h
  let n := hi-p
  let raw := (s.toList.drop p.toNat).take n.toNat
  have len : raw.length = n.toUInt16.toNat := by
    have lt : n.toNat < 2^16 := Nat.lt_of_le_of_lt (show n.toNat ≤ 65535 from small) (by decide)
    rw [List.length_take,List.length_drop,RoBytes.toList,toList_size,
      Nat.min_eq_left (Nat.le_sub_of_add_le' bound),UInt64.toNat_toUInt16,Nat.mod_eq_of_lt lt]
  have add : history s hi = history s p ++ raw := by
    have he : hi.toNat = p.toNat+n.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hp,Nat.add_sub_of_le (show p.toNat ≤ hi.toNat from hp)]
    unfold history raw
    rw [he,← List.take_append_drop p.toNat (s.toList.take (p.toNat+n.toNat)),
      List.take_take,Nat.min_eq_left (Nat.le_add_right ..),List.take_drop]
  refine ⟨app.wf,List.replicate (alignToByte w.bits.length - w.bits.length) false ++
    (natToBits 16 n.toUInt16.toNat ++ (natToBits 16 (n.toUInt16 ^^^ 65535).toNat ++
      bytesToBits raw)),?_,?_⟩
  · rw [app.bits,BitWriter.writeU16LE_bits hc,BitWriter.writeU16LE_bits hb,
      BitWriter.alignByte_bits hw ha,List.append_assoc,List.append_assoc,List.append_assoc]
  · intro rest total offset pos ew et
    have ep : alignToByte w.bits.length - w.bits.length = alignToByte pos - pos := by
      rw [ew,alignToByte,alignToByte]; omega
    rw [decodeBlock,show total - _ = pos from Nat.sub_eq_of_eq_add et,ep,add]
    simp only [List.append_assoc]
    exact BitWriter.storedBlock_append pos (history s p) raw rest _ len

abbrev BlockOut := Option (BitWriter × DeflateScratch)

def compressed (w : BitWriter) (s : RoBytes) (dyn : Bool) (sc : DeflateScratch)
    (p hi stop : UInt64) : BlockOut :=
  let ⟨a,b,t,l,d,⟨tree,k,r,f,c,⟨ll,lt⟩,⟨dl,dt⟩⟩⟩ := sc
  -- The cursor counts down from 32768. Codebook indices come from
  -- untrusted token words and still need their checks in payload.
  let result := if 32768 ≤ t.len then payload w s dyn t ll lt dl dt p hi 32768 stop
    else w.freeThen (t.freeThen (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none)))))
  match result with
  | none => a.freeThen (b.freeThen (l.freeThen (d.freeThen (tree.freeThen
      (k.buf.freeThen (r.freeThen (f.freeThen (c.freeThen none))))))))
  | some (v,t,lit,dist) => some (v,⟨a,b,t,l,d,⟨tree,k,r,f,c,lit,dist⟩⟩)

theorem compressed_ok {s : RoBytes} {dyn w v sc q p hi stop lit dist}
    (hs : s.data.size < 2^64) (hw : BitWriter.Wf w)
    (hl : Table dyn (DeflateScratch.work sc).lit 286 fixedLitLenEncBytes lit)
    (hd : Table dyn sc.work.dist 30 fixedDistEncBytes dist)
    (h : compressed w s dyn sc p hi stop = some (v,q)) :
    Encoded w v lit dist (history s p) (history s hi) := by
  obtain ⟨a,b,t,l,d,⟨tree,k,r,f,c,⟨ll,lt⟩,⟨dl,dt⟩⟩⟩ := sc
  unfold compressed at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i y ts ls ds hy
  cases h
  split at hy <;> try contradiction
  exact payload_ok hs hw hl hd hy

def body (w : BitWriter) (s : RoBytes) (sc : DeflateScratch)
    (p hi stop mode : UInt64) : BlockOut :=
  if mode = 0 then
    match stored w s p (hi-p) with
    | none => sc.freeThen none
    | some v => some (v,sc)
  else if mode = 1 then compressed w s false sc p hi stop
  else
    let ⟨a,b,t,l,d,wk⟩ := sc
    match writeDynamicHeaderInto w wk 286 30 true with
    | none => a.freeThen (b.freeThen (t.freeThen (l.freeThen (d.freeThen none))))
    | some (v,wk) => compressed v s true ⟨a,b,t,l,d,wk⟩ p hi stop

theorem body_ok {s : RoBytes} {w v sc q p hi stop mode}
    (hs : s.data.size < 2^64) (hw : BitWriter.Wf w) (hp : p ≤ hi) (small : hi-p ≤ 65535)
    (hm : mode ≤ 2) (h : body w s sc p hi stop mode = some (v,q)) :
    Body w v mode.toNat (history s p) (history s hi) := by
  unfold body at h
  split at h
  · rename_i e
    subst mode
    split at h <;> try contradiction
    rename_i y hy
    cases h
    exact stored_ok hw hp small hy
  rename_i nz
  split at h
  · rename_i e
    subst mode
    exact fixed_body (compressed_ok hs hw (fixed_lit _) (fixed_dist _) h)
  rename_i ne
  have zero : mode.toNat ≠ 0 := fun e => nz (UInt64.toNat_inj.mp e)
  have one : mode.toNat ≠ 1 := fun e => ne (UInt64.toNat_inj.mp e)
  have le : mode.toNat ≤ 2 := hm
  have two : mode.toNat = 2 := by omega
  rw [two]
  obtain ⟨a,b,t,l,d,wk⟩ := sc
  dsimp only at h
  split at h <;> try contradiction
  rename_i u wk' hu
  obtain ⟨wf,_,_,gl,gd,wr⟩ := writeDynamicHeaderInto_sound hw hu
  exact dynamic_body wr (compressed_ok (sc := ⟨a,b,t,l,d,wk'⟩) hs wf (dynamic_entry gl _) (dynamic_entry gd _) h)

def writeBlock (w : BitWriter) (s : RoBytes) (sc : DeflateScratch)
    (p hi stop mode last : UInt64) : BlockOut :=
  if p ≤ hi && hi-p ≤ 65535 && mode ≤ 2 then
    match w.writeBits last 1 with
    | none => sc.freeThen none
    | some w =>
      match w.writeBits mode 2 with
      | none => sc.freeThen none
      | some w => body w s sc p hi stop mode
  else w.freeThen (sc.freeThen none)

def One (w v : BitWriter) (last : Nat) (before after : List UInt8) :=
  v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧ 0 < bs.length ∧
    ∀ (rest : List Bool) (total offset pos k : Nat), w.bits.length = offset*8+pos →
      total = pos+(bs++rest).length →
      inflateBlocks total 32768 (k+1) before (bs++rest) =
        if last = 1 then some (after,alignToByte (pos+bs.length)/8)
        else inflateBlocks total 32768 k after rest

theorem inflate_step {total k before bs last a mode b after rest}
    (f : takeBits 1 bs = some (last,a)) (m : takeBits 2 a = some (mode,b))
    (h : decodeBlock mode total 32768 before b = some (after,rest)) :
    inflateBlocks total 32768 (k+1) before bs =
      if last = 1 then some (after,alignToByte (total-rest.length)/8)
      else inflateBlocks total 32768 k after rest := by
  simp only [inflateBlocks,f,m,h,Option.bind_eq_bind,Option.bind,pure]

theorem one_of_body {w u z v : BitWriter} {last mode : UInt64} {before after}
    (hw : w.Wf) (hf : last.toNat < 2) (hm : mode.toNat ≤ 2)
    (hu : w.writeBits last 1 = some u) (hz : u.writeBits mode 2 = some z)
    (h : Body z v mode.toNat before after) : One w v last.toNat before after := by
  have wu := BitWriter.writeBits_wf hw (by decide : (1:UInt64).toNat ≤ 32) hu
  have eu := BitWriter.writeBits_bits hw (by decide : (1:UInt64).toNat ≤ 32) hu
  have ez := BitWriter.writeBits_bits wu (by decide : (2:UInt64).toNat ≤ 32) hz
  obtain ⟨wv,bs,e,rd⟩ := h
  have zbits : z.bits = w.bits ++ (natToBits 1 last.toNat ++ natToBits 2 mode.toNat) := by
    rw [ez,eu,List.append_assoc]; rfl
  refine ⟨wv,natToBits 1 last.toNat ++ (natToBits 2 mode.toNat ++ bs),
    by rw [e,zbits]; simp only [List.append_assoc],by simp; omega,?_⟩
  intro rest total offset pos k ew et
  simp only [List.length_append,natToBits_length] at et ⊢
  rw [List.append_assoc,List.append_assoc]
  have dec := rd rest total offset (pos+3)
    (by rw [zbits,List.length_append,List.length_append,natToBits_length,natToBits_length]; omega)
    (by rw [List.length_append]; omega)
  have step := inflate_step (k := k) (takeBits_append_natToBits (n := 1) _ hf)
    (takeBits_append_natToBits (n := 2) _ (show mode.toNat < 2^2 by omega)) dec
  rw [show total-rest.length = pos+(1+(2+bs.length)) by omega] at step
  exact step

theorem writeBlock_ok {s : RoBytes} {w v sc q p hi stop mode} {last : UInt64}
    (hs : s.data.size < 2^64) (hw : BitWriter.Wf w) (hf : last.toNat < 2)
    (h : writeBlock w s sc p hi stop mode last = some (v,q)) :
    One w v last.toNat (history s p) (history s hi) := by
  unfold writeBlock at h
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  split at h <;> try contradiction
  rename_i u hu
  split at h <;> try contradiction
  rename_i z hz
  have wu := BitWriter.writeBits_wf hw (by decide : (1:UInt64).toNat ≤ 32) hu
  have wz := BitWriter.writeBits_wf wu (by decide : (2:UInt64).toNat ≤ 32) hz
  exact one_of_body hw hf ok.2 hu hz (body_ok hs wz ok.1.1 ok.1.2 ok.2 h)

def blocks (w : BitWriter) (s : RoBytes) (cfg : Tuning) (sc : DeflateScratch)
    (p fuel : UInt64) : BlockOut :=
  let ⟨sc,hi,stop,mode⟩ := plan s cfg sc p w.bitCount
  if hi = s.len then writeBlock w s sc p hi stop mode 1
  else if fuel = 0 then w.freeThen (sc.freeThen none)
  else
    match writeBlock w s sc p hi stop mode 0 with
    | none => none
    | some (w,sc) => blocks w s cfg sc hi (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def Sequence (w v : BitWriter) (before after : List UInt8) :=
  v.Wf ∧ ∃ bs, v.bits = w.bits ++ bs ∧
    ∀ (rest : List Bool) (total offset pos k : Nat), w.bits.length = offset*8+pos →
      total = pos+(bs++rest).length → bs.length ≤ k →
      inflateBlocks total 32768 k before (bs++rest) = some (after,alignToByte (pos+bs.length)/8)

theorem final_block {w v before after} (h : One w v 1 before after) :
    Sequence w v before after := by
  obtain ⟨wf,bs,eq,pos,rd⟩ := h
  refine ⟨wf,bs,eq,fun rest total off i k ew et hk => ?_⟩
  cases k with
  | zero => omega
  | succ k => rw [rd rest total off i k ew et,ite_eq_left rfl]

theorem more_blocks {w u v before mid after}
    (h : One w u 0 before mid) (tail : Sequence u v mid after) :
    Sequence w v before after := by
  obtain ⟨_,bs,eq,pos,rd⟩ := h
  obtain ⟨wf,cs,e,read⟩ := tail
  refine ⟨wf,bs++cs,by rw [e,eq,List.append_assoc],fun rest total off i k ew et hk => ?_⟩
  rw [List.length_append] at hk
  rw [List.append_assoc] at et ⊢
  cases k with
  | zero => omega
  | succ k =>
    rw [rd _ total off i k ew et,ite_eq_right (by decide : (0:Nat) ≠ 1),
      List.length_append,← Nat.add_assoc]
    rw [List.length_append] at et
    exact read rest total off (i+bs.length) k (by rw [eq,List.length_append]; omega)
      (by omega) (by omega)

theorem blocks_ok {s : RoBytes} {w v cfg sc q p fuel} (hs : s.data.size < 2^64)
    (hw : BitWriter.Wf w) (h : blocks w s cfg sc p fuel = some (v,q)) :
    Sequence w v (history s p) s.toList := by
  rw [blocks] at h
  generalize he : plan s cfg sc p w.bitCount = b at h
  obtain ⟨r,hi,stop,mode⟩ := b
  dsimp only at h
  split at h
  · rename_i e
    subst hi
    have eq : history s s.len = s.toList := by
      rw [history,src_len hs,RoBytes.toList,← toList_size s.data,List.take_length]
    rw [← eq]
    exact final_block (writeBlock_ok hs hw (by decide) h)
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i u t hu
  have one := writeBlock_ok hs hw (by decide) hu
  exact more_blocks one (blocks_ok hs one.1 h)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

theorem bits_cons (x : UInt8) (xs : List UInt8) :
    bytesToBits (x::xs) = natToBits 8 x.toNat ++ bytesToBits xs := by
  rw [natToBits_byte,← bytesToBits_append]; rfl

theorem bytes_split {xs ys : List UInt8} {bs : List Bool}
    (h : bytesToBits ys = bytesToBits xs ++ bs) :
    ∃ zs, ys = xs ++ zs ∧ bytesToBits zs = bs := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,rfl,h⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have e := congrArg List.length h
      rw [bytesToBits_length,List.length_append,bytesToBits_length,List.length_nil,
        List.length_cons] at e
      exact False.elim (by omega)
    | cons y ys =>
      rw [bits_cons,bits_cons,List.append_assoc] at h
      have eq := congrArg (takeBits 8) h
      rw [takeBits_append_natToBits (n := 8) _ y.toNat_lt,
        takeBits_append_natToBits (n := 8) _ x.toNat_lt] at eq
      obtain ⟨ey,et⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain ⟨zs,ez,bz⟩ := ih et
      rw [UInt8.toNat_inj.mp ey,ez]
      exact ⟨zs,rfl,bz⟩

def Raw (s : RoBytes) (raw : List UInt8) :=
  ∀ tail, inflateRawList (raw ++ tail) 32768 = some (s.toList,raw.length)

theorem align_sequence {s : RoBytes} {w u v : BitWriter} (ha : w.bitCount = 0)
    (seq : Sequence w u [] s.toList) (hv : u.alignByte = some v) :
    v.Wf ∧ v.bitCount = 0 ∧ ∃ raw, v.out.toList = w.out.toList ++ raw ∧ Raw s raw := by
  obtain ⟨wu,bs,e,rd⟩ := seq
  obtain ⟨wv,cz,_,bits⟩ := BitWriter.alignByte_spec wu hv
  have ew : w.bits.length = w.out.toList.length*8+0 := by
    rw [BitWriter.bits_of_aligned ha,bytesToBits_length,Nat.add_zero]
  let pad := List.replicate (alignToByte u.bits.length-u.bits.length) false
  have ep : bs.length + pad.length = alignToByte bs.length := by
    dsimp only [pad]
    rw [List.length_replicate,e,List.length_append,ew,alignToByte,alignToByte]; omega
  have output : bytesToBits v.out.toList = w.bits ++ (bs ++ pad) := by
    rw [← BitWriter.bits_of_aligned cz,← List.append_assoc,← e]
    exact bits
  rw [BitWriter.bits_of_aligned ha] at output
  obtain ⟨raw,app,br⟩ := bytes_split output
  have sz : raw.length*8 = bs.length + pad.length := by
    rw [← bytesToBits_length,br,List.length_append]
  refine ⟨wv,cz,raw,app,fun tail => ?_⟩
  rw [inflateRawList,bytesToBits_append,br,List.append_assoc]
  have len := bytesToBits_length tail
  rw [List.length_append]
  exact (rd (pad ++ bytesToBits tail) ((raw.length+tail.length)*8) _ _
    ((raw.length+tail.length)*8+1) ew (by rw [List.length_append,List.length_append] <;> omega)
    (by omega)).trans
      (by rw [Nat.zero_add,← ep,← sz,Nat.mul_div_cancel _ (by decide)])

def reset (sc : DeflateScratch) : DeflateScratch :=
  let ⟨a,b,t,l,d,wk⟩ := sc
  ⟨a.fill 0,b,t,l,d,wk⟩

def start (out : LinBuf) : BitWriter := ⟨out.clear,0,0⟩

theorem start_wf (out : LinBuf) : (start out).Wf := BitWriter.empty_wf (LinBuf.clear_wf _)
theorem start_empty (out : LinBuf) : (start out).out.toList = [] := LinBuf.clear_toList _

theorem from_list (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray,toList_eq]

def capacity (s : RoBytes) : UInt64 := s.len + s.len / 1024 + 64

end Deflate

def deflateRawToWriter (w : BitWriter) (src : RoBytes) (level : UInt64)
    (sc : DeflateScratch) : Option (BitWriter × DeflateScratch) :=
  if level > 9 then w.freeThen (sc.freeThen none) else
  match blocks w src (tuning level) (reset sc) 0 src.len with
  | none => none
  | some (w,sc) =>
    match w.alignByte with
    | none => sc.freeThen none
    | some v => some (v,sc)

theorem deflateRawToWriter_roundtrip {w w' : BitWriter} {src : RoBytes} {level sc sc'}
    (hw : w.Wf) (hs : src.data.size < 2^64) (ha : w.bitCount = 0)
    (h : deflateRawToWriter w src level sc = some (w',sc')) :
    w'.Wf ∧ w'.bitCount = 0 ∧ ∃ raw, w'.out.toList = w.out.toList ++ raw ∧
      w'.bits = w.bits ++ bytesToBits raw ∧
      ∀ tail, inflateRawList (raw ++ tail) 32768 = some (src.toList,raw.length) := by
  unfold deflateRawToWriter at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i u r hu
  split at h <;> try contradiction
  rename_i v hv
  cases h
  have seq := blocks_ok hs hw hu
  rw [show history src 0 = [] from rfl] at seq
  obtain ⟨wf,cz,raw,e,rd⟩ := align_sequence ha seq hv
  refine ⟨wf,cz,raw,e,?_,rd⟩
  rw [BitWriter.bits_of_aligned cz,BitWriter.bits_of_aligned ha,e,bytesToBits_append]

namespace Deflate

abbrev Into := Option (DeflateScratch × LinBuf)

def finish (w : BitWriter) (sc : DeflateScratch) : Into :=
  match w with
  | ⟨out,_,c⟩ =>
    if c = 0 then some (sc,out) else sc.freeThen (out.freeThen none)

theorem finish_eq {w sc r out} (h : finish w sc = some (r,out)) : out = w.out := by
  cases w
  simp only [finish] at h
  split at h
  · cases h; rfl
  · contradiction

def allocate (src : RoBytes) : Into :=
  match DeflateScratch.alloc () with
  | none => none
  | some sc =>
    match LinBuf.alloc (capacity src) with
    | none => sc.freeThen none
    | some out => some (sc,out)

def release (res : Into) : Option LinBuf :=
  match res with
  | none => none
  | some (sc,out) => sc.freeThen (some out)

theorem release_eq {res out} (h : release res = some out) :
    ∃ sc, res = some (sc,out) := by
  match res with
  | none => contradiction
  | some (sc,b) =>
    have hb : b = out := Option.some.inj h
    exact ⟨sc,by rw [hb]⟩

end Deflate

def deflateRawInto (src : RoBytes) (level : UInt64) (sc : DeflateScratch) (out : LinBuf) :
    Option (DeflateScratch × LinBuf) :=
  match deflateRawToWriter (start out) src level sc with
  | none => none
  | some (v,sc) => finish v sc

def deflateRaw (src : RoBytes) (level : UInt64) : Option LinBuf :=
  match allocate src with
  | none => none
  | some (sc,out) => release (deflateRawInto src level sc out)

theorem deflateRawInto_roundtrip {src : RoBytes} {level sc out sc' res}
    (hs : src.data.size < 2^64) (h : deflateRawInto src level sc out = some (sc',res)) :
    inflateRawSpec res.data = some src.data := by
  unfold deflateRawInto at h
  split at h <;> try contradiction
  rename_i v r hv
  obtain ⟨_,_,raw,e,_,rd⟩ := deflateRawToWriter_roundtrip (start_wf out) hs rfl hv
  rw [start_empty,List.nil_append] at e
  have dec := rd []
  rw [List.append_nil,← e] at dec
  unfold LinBuf.toList at dec
  rw [finish_eq h,inflateRawSpec,dec]
  simp only [Option.bind_eq_bind,Option.bind,pure,RoBytes.toList,from_list]

theorem deflateRaw_roundtrip {src : RoBytes} {level res}
    (hs : src.data.size < 2^64) (h : deflateRaw src level = some res) :
    inflateRawSpec res.data = some src.data := by
  unfold deflateRaw at h
  split at h <;> try contradiction
  obtain ⟨_,eq⟩ := release_eq h
  exact deflateRawInto_roundtrip hs eq

end LambekZip
