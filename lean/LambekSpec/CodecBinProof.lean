import LambekSpec.CodecBin

/-!
The local bijection is between values with arbitrary suffixes and successful
parses. Its reverse direction rules out alternative encodings without running
the printer in the decoder. Only the forward direction needs a budget, for
the structural recursion through expression trees.
-/

namespace LambekSpec.CodecBin

variable {α β : Type} {k : Nat}

private theorem digitNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt h

private theorem digitsEq (k n m : Nat) (h : n ≤ k) (g : n ≤ m) (ts : Bytes) :
    putDigits k n ts = putDigits m n ts := by
  induction k generalizing n m with
  | zero =>
    have := Nat.eq_zero_of_le_zero h
    subst n
    cases m <;> rfl
  | succ k ih =>
    cases m with
    | zero =>
      have := Nat.eq_zero_of_le_zero g
      subst n
      rfl
    | succ m =>
      rw [putDigits, putDigits]
      split
      · rfl
      · rename_i large
        have pos := Nat.lt_of_lt_of_le (by decide : 0 < 128) (Nat.le_of_not_lt large)
        have lt := Nat.div_lt_self pos (by decide : 1 < 128)
        rw [ih _ m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt h))
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt g))]

private theorem putSmall {n : Nat} (h : n < 128) (ts : Bytes) :
    putVarNat n ts = UInt8.ofNat n :: ts := by
  unfold putVarNat
  rw [ite_eq_left h]

private theorem putLarge {n : Nat} (h : 128 ≤ n) (ts : Bytes) :
    putVarNat n ts = UInt8.ofNat (n % 128 + 128) :: putVarNat (n / 128) ts := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 128) h
  have lt := Nat.div_lt_self pos (by decide : 1 < 128)
  unfold putVarNat
  rw [ite_eq_right (Nat.not_lt_of_ge h)]
  apply congrArg (List.cons _)
  rw [digitsEq n (n/128) (n/128+1) (Nat.le_of_lt lt) (Nat.le_succ _) ts, putDigits]

private theorem readDigits (fuel n : Nat) (hn : n ≤ fuel) (ts : Bytes) :
    getVarNat (putVarNat n ts) = some (n, ts) ∧ ts.length ≤ (putVarNat n ts).length := by
  induction fuel generalizing n with
  | zero =>
    have := Nat.eq_zero_of_le_zero hn
    subst n
    exact ⟨rfl, Nat.le_succ _⟩
  | succ fuel ih =>
    cases (inferInstance : Decidable (n < 128)) with
    | isTrue small =>
      rw [putSmall small, getVarNat, digitNat (Nat.lt_trans small (by decide)), ite_eq_left small]
      exact ⟨rfl, Nat.le_succ _⟩
    | isFalse large =>
      have le := Nat.le_of_not_lt large
      have pos := Nat.div_pos le (by decide : 0 < 128)
      have lt := Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 128) le)
        (by decide : 1 < 128)
      obtain ⟨read, len⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hn))
      have fits := Nat.add_lt_add_right (Nat.mod_lt n (by decide : 0 < 128)) 128
      rw [putLarge le, getVarNat, digitNat fits, ite_eq_right (Nat.not_lt_of_ge
        (Nat.le_add_left 128 _)), read]
      refine ⟨?_, Nat.le_trans len (Nat.le_succ _)⟩
      change (if n / 128 == 0 then none else
        some (n % 128 + 128 - 128 + 128 * (n / 128), ts)) = _
      rw [ite_eq_right (fun (eq : (n / 128 == 0) = true) => Nat.ne_of_gt pos (Nat.beq_eq.mp eq)),
        Nat.add_sub_cancel, Nat.mod_add_div]

theorem getVarNat_putVarNat (n : Nat) (ts : Bytes) :
    getVarNat (putVarNat n ts) = some (n, ts) :=
  (readDigits n n (Nat.le_refl _) ts).1

theorem putVarNat_getVarNat {bs ts : Bytes} {n : Nat}
    (h : getVarNat bs = some (n, ts)) : putVarNat n ts = bs := by
  induction bs generalizing n with
  | nil => contradiction
  | cons b bs ih =>
    rw [getVarNat] at h
    split at h
    · rename_i small
      cases h
      rw [putSmall small, UInt8.ofNat_toNat]
    · rename_i large
      cases he : getVarNat bs with
      | none => rw [he] at h; contradiction
      | some x =>
        obtain ⟨hi, rest⟩ := x
        rw [he] at h
        change (if hi == 0 then none else some (b.toNat - 128 + 128 * hi, rest)) = _ at h
        split at h
        · contradiction
        · rename_i nz
          cases h
          have pos := Nat.pos_of_ne_zero (fun e => nz (Nat.beq_eq.mpr e))
          have lo := Nat.le_of_not_lt large
          have lt := Nat.sub_lt_right_of_lt_add lo (show b.toNat < 128 + 128 from b.toNat_lt)
          have ge : 128 ≤ 128 * hi := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 128).symm)
            (Nat.mul_le_mul_left 128 pos)
          rw [putLarge (Nat.le_trans ge (Nat.le_add_left _ _)), Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt lt, Nat.sub_add_cancel lo, UInt8.ofNat_toNat,
            Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt lt, Nat.zero_add, ih he]

/-! Prefix laws. The suffix bound lets us compose readers with the same
budget, since reading the first field leaves a shorter input for the next. -/

private def Writes (k : Nat) (get : Reader α) (x : α) (bs ts : Bytes) : Prop :=
  bs.length ≤ k → get bs = some (x, ts) ∧ ts.length ≤ bs.length

private def Exact (put : α → Bytes → Bytes) (get : Reader α) : Prop :=
  ∀ {bs x ts}, get bs = some (x, ts) → put x ts = bs

-- Instances compose only the field proofs. The executable wires carry
-- no dictionaries or proof data.
private class Law (k : Nat) (a : Wire α) : Prop where
  write : ∀ x ts, Writes k a.get x (a.put x ts) ts
  exact : Exact a.put a.get

private instance natOK : Law k nat :=
  ⟨fun n ts _ => readDigits n n (Nat.le_refl _) ts, fun h => putVarNat_getVarNat h⟩

private instance unitOK : Law k unit := by
  constructor
  · exact fun _ _ _ => ⟨rfl, Nat.le_refl _⟩
  · intro bs x ts h
    cases h
    rfl

private instance byteOK : Law k byte := by
  constructor
  · exact fun _ _ _ => ⟨rfl, Nat.le_succ _⟩
  · intro bs x ts h
    cases bs with
    | nil => contradiction
    | cons => cases h; rfl

private instance pairOK {a : Wire α} {b : Wire β} [ha : Law k a] [hb : Law k b] :
    Law k (pair a b) := by
  constructor
  · rintro ⟨x, y⟩ ts bound
    obtain ⟨hx, lx⟩ := ha.write x (b.put y ts) bound
    obtain ⟨hy, ly⟩ := hb.write y ts (Nat.le_trans lx bound)
    refine ⟨?_, Nat.le_trans ly lx⟩
    dsimp only [pair]
    rw [hx]
    exact congrArg (fun r => r.bind fun z => some ((x, z.1), z.2)) hy
  · intro bs v ts h
    dsimp only [pair] at h
    cases hx : a.get bs with
    | none => rw [hx] at h; contradiction
    | some x =>
      obtain ⟨x, mid⟩ := x
      rw [hx] at h
      cases hy : b.get mid with
      | none => simp only [Option.bind_eq_bind, Option.bind_some, hy] at h; contradiction
      | some y =>
        obtain ⟨y, rest⟩ := y
        change ((b.get mid).bind fun z => some ((x, z.1), z.2)) = _ at h
        rw [hy] at h
        cases h
        dsimp only [pair]
        rw [hb.exact hy, ha.exact hx]

private theorem putCons (a : Wire α) (x : α) (xs : List α) (ts : Bytes) :
    putItems a (x :: xs) ts = a.put x (putItems a xs ts) := rfl

private theorem writeItems {a : Wire α} (ha : Law k a) (xs acc : List α) (ts : Bytes)
    (bound : (putItems a xs ts).length ≤ k) :
    getItems a.get xs.length (putItems a xs ts) acc = some (acc.reverse ++ xs, ts) ∧
    ts.length ≤ (putItems a xs ts).length := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; exact ⟨rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨hx, lx⟩ := ha.write x (putItems a xs ts) bound
    obtain ⟨hs, ls⟩ := ih (x :: acc) (Nat.le_trans lx bound)
    refine ⟨?_, Nat.le_trans ls lx⟩
    rw [List.length_cons, getItems, putCons, hx]
    rw [List.reverse_cons, List.append_assoc] at hs
    exact hs

private theorem exactItems {a : Wire α} (ha : Law k a) (n : Nat) (bs : Bytes)
    (acc xs : List α) (ts : Bytes) (h : getItems a.get n bs acc = some (xs, ts)) :
    ∃ ys, xs = acc.reverse ++ ys ∧ ys.length = n ∧ putItems a ys ts = bs := by
  induction n generalizing bs acc with
  | zero =>
    cases h
    exact ⟨[], (List.append_nil _).symm, rfl, rfl⟩
  | succ n ih =>
    rw [getItems] at h
    cases hx : a.get bs with
    | none => rw [hx] at h; contradiction
    | some x =>
      obtain ⟨x, mid⟩ := x
      rw [hx] at h
      obtain ⟨ys, eq, len, put⟩ := ih mid (x :: acc) h
      rw [List.reverse_cons, List.append_assoc] at eq
      exact ⟨x :: ys, eq, congrArg Nat.succ len, by rw [putCons, put, ha.exact hx]⟩

private instance listOK {a : Wire α} [ha : Law k a] : Law k (list a) := by
  constructor
  · intro xs ts bound
    obtain ⟨hn, ln⟩ := readDigits xs.length xs.length (Nat.le_refl _) (putItems a xs ts)
    obtain ⟨hs, ls⟩ := writeItems ha xs [] ts (Nat.le_trans ln bound)
    refine ⟨?_, Nat.le_trans ls ln⟩
    dsimp only [list]
    rw [hn]
    exact hs
  · intro bs xs ts h
    dsimp only [list] at h
    cases hn : getVarNat bs with
    | none => rw [hn] at h; contradiction
    | some n =>
      obtain ⟨n, mid⟩ := n
      rw [hn] at h
      obtain ⟨ys, eq, len, put⟩ := exactItems ha n mid [] xs ts h
      change xs = ys at eq
      subst xs
      dsimp only [list]
      rw [len, put, putVarNat_getVarNat hn]

private theorem refineOK {a : Wire α} {pack : β → α} {make : α → Option β} (ha : Law k a)
    (left : ∀ v, make (pack v) = some v)
    (right : ∀ x v, make x = some v → pack v = x) :
    Law k (refineWire a pack make) := by
  constructor
  · intro v ts bound
    obtain ⟨hx, lx⟩ := ha.write (pack v) ts bound
    refine ⟨?_, lx⟩
    dsimp only [refineWire]
    rw [hx]
    exact congrArg (fun r => r.bind fun x => some (x, ts)) (left v)
  · intro bs v ts h
    dsimp only [refineWire] at h
    cases hx : a.get bs with
    | none => rw [hx] at h; contradiction
    | some x =>
      obtain ⟨x, rest⟩ := x
      rw [hx] at h
      change ((make x).bind fun y => some (y, rest)) = _ at h
      cases hy : make x with
      | none => rw [hy] at h; contradiction
      | some y =>
        rw [hy] at h
        cases h
        dsimp only [refineWire]
        rw [right x _ hy, ha.exact hx]

private theorem recordOK {a : Wire α} {pack : β → α} {make : α → β} (ha : Law k a)
    (left : ∀ v, make (pack v) = v) (right : ∀ x, pack (make x) = x) :
    Law k (record a pack make) := by
  exact refineOK (make := fun x => some (make x)) ha
    (fun v => congrArg some (left v)) (by intro x v h; cases h; exact right x)

private instance uint64OK : Law k uint64 := by
  apply refineOK inferInstance
  · intro v
    rw [ite_eq_left v.toNat_lt, UInt64.ofNat_toNat]
  · intro x v h
    split at h
    · rename_i fits
      cases h
      exact uint64_toNat_ofNat_lt fits
    · contradiction

private instance dyadicOK : Law k dyadic := by
  apply refineOK inferInstance
  · intro d
    dsimp only
    rw [dite_eq_left d.odd]
    cases lePow d.num d.exp with
    | isTrue => rfl
    | isFalse h => exact False.elim (h d.le)
  · rintro ⟨n, e⟩ d h
    dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · contradiction
    · contradiction

/-! A sum's forward law splits on constructors. The reverse law splits on
the numeric tag, including all unused tags in a single rejecting case.
For each tag the selector determines both the payload wire and constructor.
Definitional equality checks these against the writer. Instance search then
supplies the law for that exact payload. -/

private def Tagged (put : α → Bytes → Bytes) (n : Nat) (get : Reader α) : Prop :=
  ∀ bs x ts, get bs = some (x, ts) → put x ts = UInt8.ofNat n :: bs

private theorem sumOK {put : α → Bytes → Bytes} {cases : Nat → Reader α}
    (write : ∀ v ts, Writes k (dispatch cases) v (put v ts) ts)
    (read : ∀ n, Tagged put n (cases n)) :
    Law k ⟨put, dispatch cases⟩ := by
  refine ⟨write, ?_⟩
  intro bs x ts h
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have eq := read b.toNat bs x ts h
    rw [UInt8.ofNat_toNat] at eq
    exact eq

private theorem emit {a : Wire α} {cases : Nat → Reader β} {m : Nat}
    (tag : UInt8) {bs ts : Bytes} {v : β} (x : α)
    (budget : k ≤ m+1) {f : α → β} (select : cases tag.toNat = readAs a f)
    (ctor : f x = v) (eq : tag :: a.put x ts = bs) (ha : Law m a) :
    Writes k (dispatch cases) v bs ts := by
  subst bs
  intro bound
  obtain ⟨hx, lx⟩ := ha.write x ts (Nat.le_of_succ_le_succ (Nat.le_trans bound budget))
  refine ⟨?_, Nat.le_trans lx (Nat.le_succ _)⟩
  rw [dispatch, select, readAs, hx, ← ctor]
  rfl

private theorem accept {a : Wire α} {put : β → Bytes → Bytes} {n : Nat}
    (ha : Law k a) (f : α → β)
    (eq : ∀ x ts, put (f x) ts = UInt8.ofNat n :: a.put x ts) :
    Tagged put n (readAs a f) := by
  intro bs v ts h
  rw [readAs] at h
  cases hx : a.get bs with
  | none => rw [hx] at h; contradiction
  | some x =>
    obtain ⟨x, rest⟩ := x
    rw [hx] at h
    cases h
    rw [eq, ha.exact hx]

private theorem reject {put : α → Bytes → Bytes} {n : Nat} :
    Tagged put n (fun _ => none) := by
  intro bs x ts h
  contradiction

/-! The scalar lemmas follow CodecProof's private text-reader proof.
We need the byte-level statement here, independently of hex and tokenization. -/

section

private theorem consume {α β : Type} {p : Except String α} {x : α}
    {f : α → Except String β} {r : Except String β}
    (h : p = .ok x) (next : f x = r) : (p >>= f) = r := by
  cases h
  exact next

/-! UTF-8. Recover each scalar in radix 64, then use the exact byte
sequence as the witness checked by the decoder. -/

private theorem payload (n m k : Nat) (pos : 0 < m) (fits : m + k*m ≤ 256) :
    (UInt8.ofNat (n % m + k*m)).toNat % m = n % m := by
  rw [digitNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt n pos) _) fits),
    Nat.add_mul_mod_self_right, Nat.mod_mod]

private theorem continuation (n : Nat) :
    (UInt8.ofNat (n % 64 + 128)).toNat % 64 = n % 64 :=
  payload n 64 2 (by decide) (by decide)

private theorem join64 (n : Nat) : n / 64 * 64 + n % 64 = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem join4096 (n : Nat) :
    n / 4096 * 4096 + n / 64 % 64 * 64 + n % 64 = n := by
  have h := join64 (n / 64)
  rw [Nat.div_div_eq_div_mul] at h
  rw [← Nat.mul_assoc (n / 4096) 64 64, ← Nat.add_mul, h, join64]

private theorem join262144 (n : Nat) :
    n / 262144 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + n % 64 = n := by
  have h := join64 (n / 4096)
  rw [Nat.div_div_eq_div_mul] at h
  rw [← Nat.mul_assoc (n / 262144) 64 4096, ← Nat.add_mul, h, join4096]

private theorem readScalar {c : Char} {n : Nat} {xs : Bytes}
    (value : n = c.val.toNat) (encoding : String.utf8EncodeChar c = xs) :
    scalar n xs = .ok c := by
  change n = c.toNat at value
  unfold scalar
  dsimp only
  rw [value, Char.ofNat_toNat, ite_eq_left encoding]

private theorem readChar (c : Char) (bs : Bytes) (acc : List Char) :
    utf8 (String.utf8EncodeChar c ++ bs) acc = utf8 bs (c :: acc) := by
  have enc := String.utf8EncodeChar.eq_1 c
  split at enc
  · rename_i h
    have hc : Char.ofUInt8 (UInt8.ofNat c.val.toNat) = c := by
      have eq : (Char.ofUInt8 (UInt8.ofNat c.val.toNat)).toNat = c.toNat :=
        digitNat (Nat.lt_of_le_of_lt h (by decide))
      rw [← Char.ofNat_toNat (Char.ofUInt8 _), eq, Char.ofNat_toNat]
    rw [enc, List.cons_append, List.nil_append, utf8.eq_def]
    dsimp only
    rw [ite_eq_left (show (UInt8.ofNat c.val.toNat).toNat < 128 by
      rw [digitNat (Nat.lt_of_le_of_lt h (by decide))]; exact Nat.lt_succ_of_le h), hc]
  · split at enc
    · rename_i _ h
      have small : c.val.toNat / 64 < 32 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_succ_of_le h)
      have hi := Nat.add_lt_add_right (Nat.mod_lt (c.val.toNat / 64) (by decide : 0 < 32)) 192
      rw [enc, List.cons_append, List.cons_append, List.nil_append, utf8.eq_def]
      dsimp only
      rw [digitNat (Nat.lt_trans hi (by decide)),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 192) (Nat.le_add_left _ _)))]
      rw [ite_eq_left hi]
      refine consume (readScalar ?_ enc) rfl
      rw [continuation, show (192 : Nat) = 6 * 32 from rfl, Nat.add_mul_mod_self_right,
        Nat.mod_mod, Nat.mod_eq_of_lt small, join64]
    · split at enc
      · rename_i _ _ h
        have small : c.val.toNat / 4096 < 16 :=
          (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_succ_of_le h)
        have hi := Nat.add_lt_add_right (Nat.mod_lt (c.val.toNat / 4096) (by decide : 0 < 16)) 224
        rw [enc, List.cons_append, List.cons_append, List.cons_append, List.nil_append, utf8.eq_def]
        dsimp only
        rw [digitNat (Nat.lt_trans hi (by decide)),
          ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 224) (Nat.le_add_left _ _)))]
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_left 224 _))]
        rw [ite_eq_left hi]
        refine consume (readScalar ?_ enc) rfl
        rw [continuation, continuation, show (224 : Nat) = 14 * 16 from rfl,
          Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mod_eq_of_lt small, join4096]
      · have small : c.val.toNat / 262144 < 8 := by
          apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
          cases c.valid with
          | inl h => exact Nat.lt_trans h (by decide)
          | inr h => exact Nat.lt_trans h.2 (by decide)
        have hi := Nat.add_lt_add_right (Nat.mod_lt (c.val.toNat / 262144) (by decide : 0 < 8)) 240
        rw [enc, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append, utf8.eq_def]
        dsimp only
        rw [digitNat (Nat.lt_trans hi (by decide)),
          ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 240) (Nat.le_add_left _ _)))]
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 224 ≤ 240) (Nat.le_add_left _ _)))]
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_left 240 _))]
        refine consume (readScalar ?_ enc) rfl
        rw [continuation, continuation, continuation, show (240 : Nat) = 30 * 8 from rfl,
          Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mod_eq_of_lt small, join262144]

private theorem readChars (cs acc : List Char) :
    utf8 (cs.flatMap String.utf8EncodeChar) acc = .ok (String.ofList (acc.reverse ++ cs)) := by
  induction cs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, readChar, ih, List.reverse_cons, List.append_assoc]
    rfl

private theorem utf8Raw (s : String) : utf8 (raw s) [] = .ok s := by
  obtain ⟨bytes, ⟨cs, rfl⟩⟩ := s
  unfold raw
  dsimp only [List.utf8Encode]
  rw [List.toList_data_toByteArray]
  exact readChars cs []

private instance stringOK : Law k string := by
  apply refineOK inferInstance
  · intro s
    unfold nameFromBytes
    rw [utf8Raw]
    dsimp only
    rw [ite_eq_left rfl]
  · intro xs v h
    unfold nameFromBytes at h
    split at h
    · contradiction
    · split at h
      · cases h; assumption
      · contradiction
end

private instance boolOK : Law k bool := by
  apply sumOK
  · intro v ts
    cases v with
    | false => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | true => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance intOK : Law k int := by
  apply sumOK
  · intro v ts
    cases v with
    | ofNat x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | negSucc x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance optionOK {P : Type} {pool : Wire P} [Law k pool] : Law k (option pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | none => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | some x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance coeffOK : Law k coeff := by
  apply refineOK inferInstance
  · intro d
    dsimp only
    rw [dite_eq_left d.odd]
  · rintro ⟨n, e⟩ d h
    dsimp only at h
    split at h
    · cases h; rfl
    · contradiction

private instance shareOK : Law k share := by
  apply refineOK inferInstance
  · intro s
    dsimp only
    rw [dite_eq_left s.sorted, dite_eq_left s.nonempty]
  · rintro ⟨c, xs⟩ s h
    dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · contradiction
    · contradiction

/-! Scalar, SIMD, pool and nominal indices. -/

private instance intWidthOK : Law k intWidth := by
  apply sumOK
  · intro v ts
    cases v with
    | u8 => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | u16 => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | u32 => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | u64 => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 4
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance floatWidthOK : Law k floatWidth := by
  apply sumOK
  · intro v ts
    cases v with
    | f32 => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | f64 => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance simdWidthOK : Law k simdWidth := by
  apply sumOK
  · intro v ts
    cases v with
    | v128 => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | v256 => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | v512 => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance simdShapeOK : Law k simdShape := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance bitsRepOK : Law k bitsRep := by
  apply sumOK
  · intro v ts
    cases v with
    | int x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | vec x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | float x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance unOpOK : Law k unOp := by
  apply sumOK
  · intro v ts
    cases v with
    | bnot x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | trunc x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | sext x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | clz x0 => apply emit 3 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | ctz x0 => apply emit 4 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | bswap x0 => apply emit 5 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | popcnt x0 => apply emit 6 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 7
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance aluOpOK : Law k aluOp := by
  apply sumOK
  · intro v ts
    cases v with
    | add => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sub => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | mul => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | umulhi => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | smulhi => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | and => apply emit 5 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | or => apply emit 6 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | xor => apply emit 7 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | shl => apply emit 8 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | shr => apply emit 9 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sar => apply emit 10 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | rol => apply emit 11 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ror => apply emit 12 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | eq => apply emit 13 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | lt => apply emit 14 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | le => apply emit 15 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | slt => apply emit 16 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sle => apply emit 17 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 18
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance effectKindOK : Law k effectKind := by
  apply sumOK
  · intro v ts
    cases v with
    | io => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | «exit» => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | mmio => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | tau => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sync => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 5
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance isaFeatOK : Law k isaFeat := by
  apply sumOK
  · intro v ts
    cases v with
    | cx16 => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | avx2 => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | fma3 => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | avx512 => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | neon => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ssse3 => apply emit 5 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | pclmul => apply emit 6 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | vpclmul => apply emit 7 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | vnni => apply emit 8 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | popcnt => apply emit 9 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 10
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance syncOrderOK : Law k syncOrder := by
  apply sumOK
  · intro v ts
    cases v with
    | relaxed => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | acquire => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | release => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | acqRel => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | seqCst => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 5
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance syncScopeOK : Law k syncScope := by
  apply sumOK
  · intro v ts
    cases v with
    | system => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | dma => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance syncFenceKindOK : Law k syncFenceKind := by
  apply sumOK
  · intro v ts
    cases v with
    | acquire => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | release => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | acqRel => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | seqCst => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | storeStore => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 5
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance atomicRmwOpOK : Law k atomicRmwOp := by
  apply sumOK
  · intro v ts
    cases v with
    | xchg => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | add => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sub => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | and => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | or => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | xor => apply emit 5 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 6
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance callConvOK : Law k callConv := by
  apply sumOK
  · intro v ts
    cases v with
    | fast => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sysv => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | bare => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance staticRelocOK : Law k staticReloc := by
  apply sumOK
  · intro v ts
    cases v with
    | fnPtr x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | staticPtr x0 x1 x2 => apply emit 1 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance simdBinOpOK : Law k simdBinOp := by
  apply sumOK
  · intro v ts
    cases v with
    | add => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sub => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | and => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | or => apply emit 3 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | xor => apply emit 4 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | umin => apply emit 5 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | umax => apply emit 6 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | smin => apply emit 7 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | smax => apply emit 8 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | eq => apply emit 9 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | lt => apply emit 10 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | slt => apply emit 11 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | hadd => apply emit 12 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | mul => apply emit 13 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | andnot => apply emit 14 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | uaddSat => apply emit 15 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | usubSat => apply emit 16 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | saddSat => apply emit 17 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ssubSat => apply emit 18 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | umulhi => apply emit 19 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | smulhi => apply emit 20 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 21
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance simdShiftOpOK : Law k simdShiftOp := by
  apply sumOK
  · intro v ts
    cases v with
    | shl => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | shr => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | sar => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance simdOpOK : Law k simdOp := by
  apply sumOK
  · intro v ts
    cases v with
    | bin x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | shift x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | splat x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | extract x0 x1 => apply emit 3 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | insert x0 x1 => apply emit 4 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | hsum x0 => apply emit 5 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | bitcast x0 x1 => apply emit 6 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | permute x0 => apply emit 7 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | alignr x0 x1 => apply emit 8 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | clmul x0 x1 => apply emit 9 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | bitmask x0 => apply emit 10 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | widen x0 x1 x2 x3 => apply emit 11 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | narrow x0 x1 x2 => apply emit 12 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dot4 x0 x1 => apply emit 13 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | select x0 => apply emit 14 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 15
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance declPoolOK : Law k declPool := by
  apply sumOK
  · intro v ts
    cases v with
    | static => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | param x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance packPoolOK : Law k packPool := by
  apply sumOK
  · intro v ts
    cases v with
    | static => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | param x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | «local» x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance poolRefOK : Law k poolRef := by
  apply sumOK
  · intro v ts
    cases v with
    | static => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | var x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance posExprOK : Law k posExpr := by
  apply sumOK
  · intro v ts
    cases v with
    | var x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | offset x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance readPermOK : Law k readPerm := by
  apply sumOK
  · intro v ts
    cases v with
    | share x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | imm => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance memPermOK : Law k memPerm := by
  apply sumOK
  · intro v ts
    cases v with
    | uninit => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | read x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance poolModeOK : Law k poolMode := by
  apply sumOK
  · intro v ts
    cases v with
    | rw => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ro x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance packOwnerOK {P : Type} {pool : Wire P} [Law k pool] : Law k (packOwner pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | own => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ro x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance nomMapOK {P : Type} {pool : Wire P} [Law k pool] : Law k (nomMap pool) := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance nomQuantOK : Law k nomQuant := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance existsWitsOK : Law k existsWits := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance funcQuantOK : Law k funcQuant := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance callSubstOK : Law k callSubst := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

/-! Value and capability types, layouts and declarations. -/

private instance ownerOK {P : Type} {pool : Wire P} [Law k pool] : Law k (owner pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | cell x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | pool x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance slotRepOK : Law k slotRep := by
  apply sumOK
  · intro v ts
    cases v with
    | word x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptr => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | optPtr => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance discSpecOK : Law k discSpec := by
  apply sumOK
  · intro v ts
    cases v with
    | unit => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | tag x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | nicheZero x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance packDiscOK : Law k packDisc := by
  apply sumOK
  · intro v ts
    cases v with
    | unit => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | tag => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | nicheNull x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | nicheZero x0 => apply emit 3 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 4
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance elemTyOK {P : Type} {pool : Wire P} [Law k pool] : Law k (elemTy pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | bits x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | data x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | pack x0 x1 x2 => apply emit 2 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance fieldLayoutOK : Law k fieldLayout := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance armLayoutOK : Law k armLayout := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance containerLayoutOK : Law k containerLayout := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance atomicTyOK {P : Type} {pool : Wire P} [Law k pool] : Law k (atomicTy pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | scalar x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | pair128 x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptr x0 x1 => apply emit 2 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance valTyOK {P : Type} {pool : Wire P} [Law k pool] : Law k (valTy pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | bits x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | nz => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | fnPtr x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | closure x0 x1 x2 x3 => apply emit 3 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mmioPtr x0 => apply emit 4 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptr x0 x1 x2 x3 => apply emit 5 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | len x0 x1 x2 => apply emit 6 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | idx x0 x1 x2 => apply emit 7 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | cut x0 x1 x2 => apply emit 8 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | isOne x0 x1 x2 => apply emit 9 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | eqPos x0 x1 => apply emit 10 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ltPos x0 x1 => apply emit 11 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | align x0 x1 x2 => apply emit 12 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | packTag x0 x1 x2 x3 => apply emit 13 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | packSlot x0 x1 x2 x3 x4 x5 =>
      apply emit 14 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | threadId x0 => apply emit 15 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 16
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance capTyOK {P : Type} {pool : Wire P} [Law k pool] : Law k (capTy pool) := by
  apply sumOK
  · intro v ts
    cases v with
    | mem x0 x1 x2 x3 x4 =>
      apply emit 0 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | pad x0 x1 x2 x3 => apply emit 1 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | tagTok x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 2 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | base x0 x1 x2 => apply emit 3 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | poolCap x0 x1 x2 => apply emit 4 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | poolDead x0 => apply emit 5 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | reclaim x0 x1 x2 x3 x4 x5 =>
      apply emit 6 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brand x0 => apply emit 7 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | packCap x0 x1 x2 => apply emit 8 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | stackTop x0 x1 => apply emit 9 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | stackFrame x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 10 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | effect x0 => apply emit 11 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | feat x0 => apply emit 12 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | «opaque» x0 x1 x2 x3 =>
      apply emit 13 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomic x0 x1 x2 x3 x4 =>
      apply emit 14 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | threadHandle x0 x1 x2 => apply emit 15 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 16
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance packArmOK : Law k packArm := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance packDeclOK : Law k packDecl := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance funcSigOK : Law k funcSig := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance staticDeclOK : Law k staticDecl := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance externDeclOK : Law k externDecl := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

/-! Operations and narrowing. -/

private instance pureOpOK : Law k pureOp := by
  apply sumOK
  · intro v ts
    cases v with
    | const x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | toWord => apply emit 1 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | unop x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | alu x0 => apply emit 3 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | divNz x0 x1 => apply emit 4 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptrAddr => apply emit 5 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptrEq => apply emit 6 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | simd x0 x1 => apply emit 7 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | select x0 => apply emit 8 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 9
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance ghostOpOK : Law k ghostOp := by
  apply sumOK
  · intro v ts
    cases v with
    | castPosVal x0 x1 x2 x3 =>
      apply emit 0 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | castPosCap x0 x1 x2 x3 =>
      apply emit 1 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | alignWeaken x0 x1 x2 => apply emit 2 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | alignStep x0 x1 x2 => apply emit 3 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | memSplit x0 x1 x2 x3 x4 =>
      apply emit 4 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | joinMem x0 x1 x2 => apply emit 5 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | splitCap x0 x1 x2 x3 x4 =>
      apply emit 6 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | joinCap x0 x1 x2 => apply emit 7 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dupImm x0 x1 x2 => apply emit 8 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dropImm x0 => apply emit 9 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | splitFields x0 x1 x2 x3 =>
      apply emit 10 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | joinFields x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 11 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | splitUninitVariant x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 12 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dropTag x0 x1 => apply emit 13 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | joinVariant x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      apply emit 14 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9) (Nat.le_succ k) <;> first | rfl | infer_instance
    | padUninit x0 x1 => apply emit 15 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | uninitPad x0 x1 x2 => apply emit 16 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dropMem x0 x1 => apply emit 17 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | emptyMem x0 x1 x2 => apply emit 18 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | castMem x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 19 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | uncastMem x0 x1 x2 => apply emit 20 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brandNew x0 x1 => apply emit 21 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | dropBrand x0 => apply emit 22 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | poolNew x0 x1 x2 => apply emit 23 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | staticCap x0 => apply emit 24 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | deposit x0 x1 x2 x3 x4 =>
      apply emit 25 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | reclaimUninit x0 x1 x2 => apply emit 26 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | joinReclaim x0 x1 x2 => apply emit 27 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | reclaimSplit x0 x1 x2 x3 x4 =>
      apply emit 28 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | poolDestroy x0 x1 => apply emit 29 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | redeem x0 x1 x2 => apply emit 30 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | promoteAtomic x0 x1 x2 x3 x4 =>
      apply emit 31 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | demoteAtomic x0 x1 x2 x3 x4 =>
      apply emit 32 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 33
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance memOpOK : Law k memOp := by
  apply sumOK
  · intro v ts
    cases v with
    | load x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 0 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | store x0 x1 x2 x3 x4 x5 =>
      apply emit 1 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | put x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 2 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | take x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 3 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | putTag x0 x1 x2 x3 x4 x5 =>
      apply emit 4 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mkPack x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      apply emit 5 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10) (Nat.le_succ k) <;> first | rfl | infer_instance
    | openPack x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      apply emit 6 (x0, x1, x2, x3, x4, x5, x6, x7, x8) (Nat.le_succ k) <;> first | rfl | infer_instance
    | splitCut x0 x1 x2 x3 x4 =>
      apply emit 7 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | splitIdxPos x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 8 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | lenJoin x0 x1 x2 => apply emit 9 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | lenBytes x0 x1 x2 => apply emit 10 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | oneLen x0 x1 => apply emit 11 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | zeroLen x0 x1 x2 x3 => apply emit 12 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptrSplit x0 x1 x2 x3 x4 x5 =>
      apply emit 13 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptrJoin x0 x1 x2 => apply emit 14 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ptrField x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 15 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | pushStack x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      apply emit 16 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12) (Nat.le_succ k) <;> first | rfl | infer_instance
    | popStack x0 x1 x2 x3 x4 =>
      apply emit 17 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | freeCell x0 x1 x2 => apply emit 18 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | staticPtr x0 x1 x2 x3 x4 =>
      apply emit 19 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mkFnPtr x0 x1 x2 => apply emit 20 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mkClosure x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 21 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 22
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance fenceKindOK : Law k fenceKind := by
  apply sumOK
  · intro v ts
    cases v with
    | compiler => apply emit 0 () (Nat.le_succ k) <;> first | rfl | infer_instance
    | mem x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | globalExpedited => apply emit 2 () (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 3
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance effectOpOK : Law k effectOp := by
  apply sumOK
  · intro v ts
    cases v with
    | ioEmit x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mmioLoad x0 x1 x2 x3 => apply emit 1 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | mmioStore x0 x1 x2 x3 =>
      apply emit 2 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomicLoad x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      apply emit 3 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomicStore x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      apply emit 4 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomicRmw x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      apply emit 5 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomicCas x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =>
      apply emit 6 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15) (Nat.le_succ k) <;> first | rfl | infer_instance
    | fence x0 x1 x2 x3 => apply emit 7 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | atomicWaitEq x0 x1 x2 x3 x4 x5 =>
      apply emit 8 (x0, x1, x2, x3, x4, x5) (Nat.le_succ k) <;> first | rfl | infer_instance
    | cpuRelax x0 => apply emit 9 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 10
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance instrOK : Law k instr := by
  apply sumOK
  · intro v ts
    cases v with
    | pure x0 x1 x2 => apply emit 0 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | ghost x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | mem x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | effect x0 => apply emit 3 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 4
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance matchArmSpecOK : Law k matchArmSpec := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance matchArmSpecsOK : Law k matchArmSpecs := by
  apply sumOK
  · intro v ts
    cases v with
    | cell x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | pool x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 2
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance openPackArmSpecOK : Law k openPackArmSpec := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance narrowCondOK : Law k narrowCond := by
  apply sumOK
  · intro v ts
    cases v with
    | brSwitch x0 x1 => apply emit 0 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brNz x0 x1 => apply emit 1 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brLt x0 x1 x2 => apply emit 2 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brLe x0 x1 x2 => apply emit 3 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brUnconsLen x0 x1 x2 x3 x4 =>
      apply emit 4 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brTakeBytes x0 x1 x2 x3 x4 =>
      apply emit 5 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brLtIdx x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      apply emit 6 (x0, x1, x2, x3, x4, x5, x6, x7, x8) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brAdj x0 x1 x2 x3 => apply emit 7 (x0, x1, x2, x3) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brAligned x0 x1 x2 => apply emit 8 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brDivLen x0 x1 x2 => apply emit 9 (x0, x1, x2) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brPoolCastPod x0 x1 x2 x3 x4 =>
      apply emit 10 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brAllocCell x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      apply emit 11 (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brMatch x0 x1 x2 x3 x4 =>
      apply emit 12 (x0, x1, x2, x3, x4) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brOpenPack x0 x1 x2 x3 x4 x5 x6 =>
      apply emit 13 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brSpawn x0 x1 x2 x3 x4 x5 x6 x7 =>
      apply emit 14 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_succ k) <;> first | rfl | infer_instance
    | brHasFeat x0 x1 => apply emit 15 (x0, x1) (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 16
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance callTargetOK : Law k callTarget := by
  apply sumOK
  · intro v ts
    cases v with
    | direct x0 => apply emit 0 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | indirect x0 => apply emit 1 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | closure x0 => apply emit 2 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
    | «extern» x0 => apply emit 3 x0 (Nat.le_succ k) <;> first | rfl | infer_instance
  · intro n
    iterate 4
      cases n
      · refine accept (k := k) inferInstance _ ?_; intros; rfl
      rename_i n
    exact reject

private instance funcOK {tree : Wire Expr} [Law k tree] : Law k (func tree) := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance moduleIfaceOK : Law k moduleIface := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

private instance versionOK : Law k version := by
  apply refineOK inferInstance
  · intro w; cases w <;> rfl
  · intro b w h
    split at h
    · cases h; exact Eq.symm (by assumption)
    · split at h
      · cases h; exact Eq.symm (by assumption)
      · contradiction

private instance progOK {tree : Wire Expr} [Law k tree] : Law k (prog tree) := by
  exact recordOK inferInstance (fun _ => rfl) (fun _ => rfl)

/-! Each node contributes at least one byte, so a zero budget cannot
cover even a leaf. In the successor case the tag pays for the recursive
calls, including every arm of a branch. -/

private theorem forestEq (k : Nat) (xs : List Expr) (ts : Bytes) :
    putForest xs ts = putItems (tree k) xs ts := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [putForest, putCons, ih]; rfl

private theorem treeOK (k : Nat) : Law k (tree k) := by
  induction k with
  | zero =>
    constructor
    · intro v ts bound
      change (putTree v ts).length ≤ 0 at bound
      cases v <;> rw [putTree, List.length_cons] at bound <;>
        exact False.elim (Nat.not_succ_le_zero _ bound)
    · intro bs x ts h
      contradiction
  | succ k ih =>
    change Law (k+1) ⟨putTree, dispatch (treeCases (tree k))⟩
    apply sumOK
    · intro v ts
      unfold treeCases
      cases v with
      | step x0 x1 =>
        apply emit 0 (x0, x1) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | call x0 x1 x2 x3 x4 x5 x6 x7 =>
        apply emit 1 (x0, x1, x2, x3, x4, x5, x6, x7) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | threadJoin x0 x1 x2 x3 x4 x5 =>
        apply emit 2 (x0, x1, x2, x3, x4, x5) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | jp x0 x1 x2 x3 x4 x5 =>
        apply emit 3 (x0, x1, x2, x3, x4, x5) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | loop x0 x1 x2 x3 x4 x5 x6 =>
        apply emit 4 (x0, x1, x2, x3, x4, x5, x6) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | branch x0 x1 =>
        rw [putTree, forestEq k]
        apply emit 5 (x0, x1) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | jmp x0 x1 x2 x3 =>
        apply emit 6 (x0, x1, x2, x3) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | contLoop x0 x1 x2 =>
        apply emit 7 (x0, x1, x2) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | tailCall x0 x1 x2 x3 x4 =>
        apply emit 8 (x0, x1, x2, x3, x4) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | ret x0 x1 x2 =>
        apply emit 9 (x0, x1, x2) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | exit x0 x1 =>
        apply emit 10 (x0, x1) (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
      | trap x0 =>
        apply emit 11 x0 (Nat.le_refl (k+1)) <;> first | rfl | infer_instance
    · intro n
      unfold treeCases
      iterate 5
        cases n
        · refine accept (k := k) inferInstance _ ?_; intros; rfl
        rename_i n
      cases n
      · refine accept (k := k) inferInstance _ ?_
        rintro ⟨cond, arms⟩ ts
        change putTree (.branch cond arms) ts = _
        rw [putTree, forestEq k]
        rfl
      rename_i n
      iterate 6
        cases n
        · refine accept (k := k) inferInstance _ ?_; intros; rfl
        rename_i n
      exact reject

/-! At the program boundary the encoder ignores the reader budget.
The decoder computes it once, after stripping the fixed header. -/

private theorem programOK (k : Nat) : Law k (prog (tree k)) := by
  have := treeOK k
  infer_instance

private theorem programEq (k : Nat) (p : Prog) :
    (prog (tree k)).put p [] = (prog (tree 0)).put p [] := by
  dsimp only [prog, record, pair, list, putItems, func, tree]

theorem decodeProgList_encodeProgList (p : Prog) :
    decodeProgList (encodeProgList p) = .ok p := by
  let body := (prog (tree 0)).put p []
  have h : (prog (tree body.length)).get body = some (p, []) := by
    have read := (programOK body.length).write p []
    rw [programEq] at read
    exact (read (Nat.le_refl _)).1
  unfold decodeProgList encodeProgList
  rw [ite_eq_left (show (magic ++ body).take 4 = magic from rfl)]
  change (match (prog (tree body.length)).get body with
    | some (p, []) => Except.ok p
    | some (_, _ :: _) => .error "trailing LIRB bytes"
    | none => .error "invalid or truncated LIRB program") = _
  rw [h]

theorem encodeProgList_decodeProgList {bs : Bytes} {p : Prog}
    (h : decodeProgList bs = .ok p) : encodeProgList p = bs := by
  unfold decodeProgList at h
  split at h
  · rename_i head
    dsimp only at h
    split at h
    · rename_i q read
      have hp := Except.ok.inj h
      subst q
      have eq := (programOK (bs.drop 4).length).exact read
      unfold encodeProgList
      rw [programEq] at eq
      rw [eq, ← head, List.take_append_drop]
    · contradiction
    · contradiction
  · contradiction

theorem encodeProgList_injective {p q : Prog}
    (h : encodeProgList p = encodeProgList q) : p = q := by
  have eq := congrArg decodeProgList h
  rw [decodeProgList_encodeProgList, decodeProgList_encodeProgList] at eq
  exact Except.ok.inj eq

theorem decodeProg_encodeProg (p : Prog) : decodeProg (encodeProg p) = .ok p := by
  unfold decodeProg encodeProg
  dsimp only
  exact decodeProgList_encodeProgList p

theorem encodeProg_decodeProg {bs : ByteArray} {p : Prog}
    (h : decodeProg bs = .ok p) : encodeProg p = bs := by
  unfold encodeProg
  rw [encodeProgList_decodeProgList h, Array.toArray_toList]

end LambekSpec.CodecBin
