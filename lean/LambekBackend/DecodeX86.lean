import LambekBackend.EncodeX86

/-! Prefix decoding of the pre-link instruction stream. A relocation consumes
one fixup at its field position. Erased instructions are the empty stream. -/
namespace LambekBackend
open LambekSpec X86

inductive HwOp where
  | scalar (a : Atom)
  | rel (op : RelOp) (target : RelocTarget)
  | vector (v : VecOp)

structure DecodedChunk where
  ops : List HwOp
  fixups : List Fixup

def X86.CanonInstr.ops : CanonInstr → List HwOp
  | .scalar (.plain xs) => xs.map HwOp.scalar
  | .scalar (.rel op t pre post) =>
    pre.map HwOp.scalar ++ .rel op t :: post.map HwOp.scalar
  | .vector v => [.vector v]

def HwOp.xmms : HwOp → List X86Xmm
  | .vector (.mov _ d s) => [d,s]
  | .vector (.load _ r ..) | .vector (.store _ r ..) => [r]
  | _ => []

namespace Decode

private def signed (half : Int) (bs : Bytes) : Int :=
  ((decodeBytesNat bs : Int) + half) % (half + half) - half

private theorem residue (d : Int) (k : Nat) (dvd : 256^k ∣ (2^64 : Nat)) :
    (decodeBytesNat (dispBytes k d) : Int) = d % ↑(256^k : Nat) := by
  rw [dispBytes, decodeBytesNat_encodeBytesNat]
  cases d with
  | ofNat n =>
    change (↑(((0+n) % 2^64) % 256^k : Nat) : Int) = _
    rw [Nat.zero_add, Nat.mod_mod_of_dvd _ dvd, Int.natCast_emod]
    rfl
  | negSucc n =>
    let m : Nat := 2^64
    change (↑(((0 + m - ((n+1) % m)) % m) % 256^k : Nat) : Int) = _
    have hd : (↑(256^k : Nat) : Int) ∣ ↑m := by
      obtain ⟨q,h⟩ := dvd
      exact ⟨↑q, by rw [← Int.natCast_mul]; exact congrArg Nat.cast h⟩
    rw [Nat.zero_add, Nat.mod_mod_of_dvd _ dvd, Int.natCast_emod,
      Int.ofNat_sub (Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))),
      Int.natCast_emod, Int.sub_emod, Int.emod_eq_zero_of_dvd hd,
      Int.emod_emod_of_dvd _ hd, ← Int.emod_eq_zero_of_dvd (Int.dvd_zero (↑(256^k : Nat))),
      ← Int.sub_emod, Int.zero_sub, Int.negSucc_eq, Int.natCast_add, Int.natCast_one]

private theorem signed_disp (d h : Int) (k : Nat) (dvd : 256^k ∣ (2^64 : Nat))
    (e : h+h = ↑(256^k : Nat)) (bounds : -h ≤ d ∧ d < h) :
    signed h (dispBytes k d) = d := by
  rw [signed, residue _ _ dvd, ← e, Int.emod_add_emod,
    Int.emod_eq_of_lt (Int.add_nonneg_iff_neg_le.mpr bounds.1)
      (Int.add_lt_add_right bounds.2 h), Int.add_sub_cancel]

private def readDisp (m : Nat) (bs : Bytes) : Int :=
  if m == 0 then 0 else if m == 1 then signed 128 (bs.take 1)
  else signed 2147483648 (bs.take 4)

private theorem take_append_exact {α : Type} (l r : List α) : (l ++ r).take l.length = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

private theorem take_disp (k : Nat) (d : Int) (xs : Bytes) :
    (dispBytes k d ++ xs).take k = dispBytes k d := by
  have len : (dispBytes k d).length = k := encodeBytesNat_length k _
  have h := take_append_exact (dispBytes k d) xs
  rw [len] at h
  exact h

private theorem divides_word (k : Nat) (hk : k ≤ 8) : 256^k ∣ (2^64 : Nat) := by
  rw [show (64 : Nat) = 8*8 by decide, Nat.pow_mul]
  exact Nat.pow_dvd_pow 256 hk

-- Separate prefix extraction from signed arithmetic. Rewriting the whole
-- goal at once lets conversion try to evaluate a symbolic word residue.
private theorem shortDisp (d : Int) (h : -128 ≤ d ∧ d < 128) (xs : Bytes) :
    readDisp 1 (dispBytes 1 d ++ xs) = d := by
  have read (bs : Bytes) : readDisp 1 bs = signed 128 (bs.take 1) := rfl
  refine (read _).trans ((congrArg (signed 128) (take_disp 1 d xs)).trans ?_)
  exact signed_disp d 128 1 (divides_word 1 (by decide)) (by decide) h

private theorem longDisp (d : Int) (h : fits32 d = true) (xs : Bytes) :
    readDisp 2 (dispBytes 4 d ++ xs) = d := by
  have read (bs : Bytes) : readDisp 2 bs = signed 2147483648 (bs.take 4) := by
    dsimp only [readDisp]
    simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
  refine (read _).trans ((congrArg (signed 2147483648) (take_disp 4 d xs)).trans ?_)
  have e : (256^4 : Nat) = 2147483648 + 2147483648 := by decide
  have half : (2147483648 : Int) + 2147483648 = ↑(256^4 : Nat) := by
    rw [e]
    exact (Int.natCast_add 2147483648 2147483648).symm
  exact signed_disp d 2147483648 4 (divides_word 4 (by decide)) half (of_decide_eq_true h)

private def mode (b : Reg) (d : Int) (ev : Bool) : Nat :=
  if decide (d = 0) && b.encoding % 8 != 5 then 0
  else if !ev && decide (-128 ≤ d ∧ d < 128) then 1 else 2

private def disp (m : Nat) (d : Int) : Bytes :=
  if m == 0 then [] else dispBytes (if m == 1 then 1 else 4) d

private theorem mode_ok (b : Reg) (d : Int) (ev : Bool) (fit : fits32 d = true)
    (xs : Bytes) :
    let m := mode b d ev
    m < 4 ∧ (m == 3) = false ∧ (m == 0 && b.encoding % 8 == 5) = false ∧
    readDisp m (disp m d ++ xs) = d := by
  unfold mode
  split
  · rename_i h
    obtain ⟨hz,hn⟩ := (Bool.and_eq_true ..).mp h
    have ne : (b.encoding % 8 == 5) = false := Bool.not_eq_true' _ |>.mp hn
    exact ⟨by decide,rfl,ne,(of_decide_eq_true hz).symm⟩
  · split
    · rename_i h
      exact ⟨by decide,rfl,rfl,shortDisp d (of_decide_eq_true ((Bool.and_eq_true ..).mp h).2) xs⟩
    · exact ⟨by decide,rfl,rfl,longDisp d fit xs⟩

private def unpack (v : UInt8) : Nat × Nat × Nat :=
  (v.toNat / 8 / 8, v.toNat / 8 % 8, v.toNat % 8)

private theorem pack_lt {a b k : Nat} (ha : a < k) (hb : b < 8) : 8*a+b < 8*k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (8*a)) (Nat.mul_le_mul_left 8 ha)

private theorem split8 (a b : Nat) (h : b < 8) :
    (8*a+b)/8 = a ∧ (8*a+b)%8 = b := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

private theorem unpack_mr (m r b : Nat) (h : m < 4) :
    unpack (mr m r b) = (m, r%8, b%8) := by
  have hr := Nat.mod_lt r (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  unfold unpack mr
  rw [show 64*m + 8*(r%8) = 8*(8*m+r%8) by rw [Nat.mul_add, ← Nat.mul_assoc]]
  have v : (8*(8*m+r%8)+b%8).toUInt8.toNat = 8*(8*m+r%8)+b%8 :=
    Nat.mod_eq_of_lt (pack_lt (pack_lt h hr) hb)
  rw [v,(split8 _ _ hb).1,(split8 _ _ hb).2,(split8 _ _ hr).1,(split8 _ _ hr).2]

private inductive RM where
  | reg (n : Nat)
  | mem (b : Reg) (d : Int) (idx : Index)
  | rip

private def scale : Nat → Scale
  | 0 => .one | 1 => .two | 2 => .four | _ => .eight

private def index (x : Reg) (s : Scale) : Index :=
  if x = .rsp then none else some (x,s)

private def readBase (m b : Nat) (i : Index) (bs : Bytes) : Option RM :=
  (X86Reg.ofEncoding b).map fun r => .mem r (readDisp m bs) i

private def readMem (m x b low : Nat) (bs : Bytes) : Option RM :=
  if low == 4 then
    match bs with
    | [] => none
    | v::vs =>
      let (sc,ix,base) := unpack v
      (X86Reg.ofEncoding (8*x+ix)).bind fun r =>
        readBase m (8*b+base) (index r (scale sc)) vs
  else if m == 0 && low == 5 then some .rip
  else readBase m (8*b+low) none bs

private structure Ext where
  r : Nat
  x : Nat
  b : Nat

private def operands (z : Ext) : Bytes → Option (Nat × RM)
  | [] => none
  | v::vs =>
    let (m,r,b) := unpack v
    let rm := if m == 3 then some (RM.reg (8*z.b+b)) else readMem m z.x z.b b vs
    rm.map (8*z.r+r, ·)

private theorem operands_reg (r b : Nat) (xs : Bytes) :
    operands ⟨r/8,0,b/8⟩ (mr 3 r b :: xs) = some (r,.reg b) := by
  rw [operands, unpack_mr _ _ _ (by decide)]
  dsimp only
  rw [Nat.div_add_mod,Nat.div_add_mod]
  rfl

private def validIdx : Index → Prop
  | none => True
  | some (r,_) => r ≠ .rsp

private theorem readSib (m : Nat) (x b : Reg) (s : Scale) (vs : Bytes) :
    readMem m (x.encoding/8) (b.encoding/8) 4 (mr s.bits x.encoding b.encoding :: vs) =
      readBase m b.encoding (index x s) vs := by
  rw [readMem, ite_eq_left (by decide)]
  dsimp only
  rw [unpack_mr _ _ _ (show s.bits < 4 by cases s <;> decide)]
  dsimp only
  rw [Nat.div_add_mod, X86Reg.ofEncoding_encoding, Option.bind_some,
    Nat.div_add_mod, show scale s.bits = s by cases s <;> rfl]

private theorem operands_mem (r : Nat) (b : Reg) (d : Int) (i : Index) (ev : Bool)
    (xs : Bytes) (fit : fits32 d = true) (ok : validIdx i) :
    operands ⟨r/8,(i.getD (.rsp,.one)).1.encoding/8,b.encoding/8⟩
      (address r b d i ev ++ xs) = some (r,.mem b d i) := by
  obtain ⟨lt,ne,base,rd⟩ := mode_ok b d ev fit xs
  let m := mode b d ev
  change m < 4 at lt
  change (m == 3) = false at ne
  change (m == 0 && b.encoding % 8 == 5) = false at base
  let p := i.getD (.rsp,Scale.one)
  have ix : index p.1 p.2 = i := by
    cases i with
    | none => rfl
    | some z => exact ite_eq_right ok
  have endp : readBase m b.encoding i (disp m d ++ xs) = some (.mem b d i) := by
    rw [readBase, X86Reg.ofEncoding_encoding,rd]
    rfl
  change operands _ ((if i.isSome || b.encoding % 8 == 4 then
    mr m r 4 :: mr p.2.bits p.1.encoding b.encoding :: disp m d
    else mr m r b.encoding :: disp m d) ++ xs) = _
  split
  · rw [List.cons_append, List.cons_append, operands, unpack_mr _ _ _ lt]
    dsimp only
    rw [ne, ite_eq_right (by decide), Nat.div_add_mod]
    change (readMem m (p.1.encoding/8) (b.encoding/8) 4 _).map _ = _
    rw [readSib, ix, endp]
    rfl
  · rename_i hs
    have nb : ¬ (b.encoding % 8 == 4) = true := fun e => hs (by rw [e,Bool.or_true])
    have ni : i = none := by
      cases i with
      | none => rfl
      | some z => exact False.elim (hs rfl)
    rw [List.cons_append, operands, unpack_mr _ _ _ lt]
    dsimp only
    rw [ne, ite_eq_right (by decide), readMem.eq_def, ite_eq_right nb, base, ite_eq_right (by decide),
      Nat.div_add_mod, Nat.div_add_mod]
    rw [ni] at endp ⊢
    rw [endp]
    rfl

/- The header determines a candidate. The stream reader below consumes only
   its exact canonical encoding, checking mandatory prefixes, REX forcing,
   displacement lengths and reserved fields together. -/
private inductive Form where
  | binary (op : Op) (w : IntWidth)
  | vec (w : SimdWidth) (store : Bool)
  | stack (pop : Bool) (n : Nat)
  | movabs (n : Nat)
  | imm (m : Nat)
  | group (indirect : Bool)
  | shift (w : IntWidth)
  | shiftImm (w : IntWidth)
  | bswap (wide : Bool) (n : Nat)
  | setcc (cc : CondCode)
  | cas128
  | fixed (a : Atom)
  | rel (op : RelOp)
  | bad

private abbrev Header := Form × Ext × Bytes

private def cc : Nat → Option CondCode
  | 0 => some .overflow | 1 => some .noOverflow | 2 => some .lt | 3 => some .ge
  | 4 => some .eq | 5 => some .ne | 6 => some .le | 7 => some .gt
  | 8 => some .sign | 9 => some .noSign | 12 => some .slt | 13 => some .sge
  | 14 => some .sle | 15 => some .sgt | _ => none

private def escaped (w : IntWidth) (z : Ext) : Bytes → Header
  | [] => (.bad,z,[])
  | v::vs =>
    let op := v.toNat
    let f : Form := match op with
      | 0x0b => .fixed .trap
      | 0xaf => .binary .imul w
      | 0xbc => .binary .bsf w | 0xbd => .binary .bsr w
      | 0xc8 | 0xc9 | 0xca | 0xcb | 0xcc | 0xcd | 0xce | 0xcf =>
        .bswap (decide (w = .u64)) (op%8)
      | 0xb6 => .binary .zx .u8 | 0xb7 => .binary .zx .u16
      | 0xbe => .binary .sx .u8 | 0xbf => .binary .sx .u16
      | 0xc0 => .binary .xadd .u8 | 0xc1 => .binary .xadd w
      | 0xb0 => .binary .cas .u8 | 0xb1 => .binary .cas w
      | 0xc7 => .cas128
      | 0x6f => .vec .v128 false | 0x7f => .vec .v128 true
      | 0xae => match vs with
        | [] => .bad
        | t::_ => match t.toNat with
          | 0xe8 => .fixed .lfence | 0xf8 => .fixed .sfence | 0xf0 => .fixed .mfence
          | _ => .bad
      | _ => match cc (op%16) with
        | none => .bad
        | some c => if op/16 == 8 then .rel (.jcc c) else .setcc c
    (f,z,vs)

private def vex (w : SimdWidth) (v op : UInt8) (bs : Bytes) : Header :=
  let z : Ext := ⟨1 - v.toNat/128, 0, 1 - v.toNat/32%2⟩
  (.vec w (op.toNat == 0x7f), z, bs)

private def dispatch (word wide : Bool) (z : Ext) : Bytes → Header
  | [] => (.bad,z,[])
  | v::vs =>
    let w := if wide then IntWidth.u64 else if word then .u16 else .u32
    let op := v.toNat
    match op with
    | 0x0f => escaped w z vs
    | 0xc4 => match vs with
      | e::_::o::bs => vex .v256 e o bs
      | _ => (.bad,z,[])
    | 0x62 => match vs with
      | e::_::_::o::bs => vex .v512 e o bs
      | _ => (.bad,z,[])
    | _ =>
      let f : Form := match op with
        | 0x8a => .binary .mov .u8 | 0x8b => .binary .mov w
        | 0x88 => .binary .store .u8 | 0x89 => .binary .store w
        | 0x8d => .binary .lea w | 0x63 => .binary .sx .u32
        | 0x02 => .binary .add .u8 | 0x03 => .binary .add w
        | 0x2a => .binary .sub .u8 | 0x2b => .binary .sub w
        | 0x22 => .binary .band .u8 | 0x23 => .binary .band w
        | 0x0a => .binary .bor .u8 | 0x0b => .binary .bor w
        | 0x32 => .binary .bxor .u8 | 0x33 => .binary .bxor w
        | 0x3a => .binary .cmp .u8 | 0x3b => .binary .cmp w
        | 0x84 => .binary .test .u8 | 0x85 => .binary .test w
        | 0x86 => .binary .swap .u8 | 0x87 => .binary .swap w
        | 0x83 => .imm 1 | 0x81 => .imm 2
        | 0xff => .group true | 0xf7 => .group false
        | 0xc0 => .shiftImm .u8 | 0xc1 => .shiftImm w
        | 0xd2 => .shift .u8 | 0xd3 => .shift w
        | 0xe8 => .rel .call | 0xe9 => .rel .jmp
        | 0x99 => .fixed .cqo | 0xc3 => .fixed .ret | 0x90 => .fixed .pause
        | 0x75 => match vs with | d::_ => .fixed (.jne d) | [] => .bad
        | 0xeb => match vs with | d::_ => .fixed (.jmpShort d) | [] => .bad
        | _ => if op/8 == 23 then .movabs (op%8)
               else if op/16 == 5 then .stack (op/8 == 11) (op%8) else .bad
      (f,z,vs)

private def isRex (n : Nat) := n/16 == 4

private def scanRex (word : Bool) (bs : Bytes) : Header :=
  match bs with
  | [] => (.bad,⟨0,0,0⟩,[])
  | v::vs =>
    let n := v.toNat
    if isRex n then dispatch word (n%16 ≥ 8) ⟨n/4%2,n/2%2,n%2⟩ vs
    else dispatch word false ⟨0,0,0⟩ bs

private def scanWord (bs : Bytes) : Header :=
  match bs with
  | [] => (.bad,⟨0,0,0⟩,[])
  | v::vs =>
    if v.toNat == 0x66 then scanRex true vs
    else if v.toNat == 0xf3 then scanRex false vs
    else scanRex false bs

private def scan (bs : Bytes) : Header :=
  match bs with
  | [] => (.bad,⟨0,0,0⟩,[])
  | v::vs => scanWord (if v.toNat == 0xf0 then vs else bs)

private def clean (v : UInt8) : Bool :=
  !(v.toNat == 0xf0 || v.toNat == 0x66 || v.toNat == 0xf3 || isRex v.toNat)

private theorem plain_scan (v : UInt8) (vs : Bytes) (h : clean v = true) :
    scan (v::vs) = dispatch false false ⟨0,0,0⟩ (v::vs) := by
  simp only [clean, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  simp only [scan, a, scanWord, b, c, scanRex, d, Bool.false_eq_true, ↓reduceIte]

private theorem high (n : Nat) (h : n < 16) : n/8 = 0 ∨ n/8 = 1 := by
  have t : n/8 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr h
  match hq : n/8 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k + 2 =>
    rw [hq] at t
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k) t)


private theorem rex_scan (wide : Bool) (r x b : Nat) (force : Bool) (v : UInt8) (vs : Bytes)
    (hr : r < 16) (hx : x < 16) (hb : b < 16) (h : clean v = true) :
    scan (rex wide r x b force ++ v::vs) = dispatch false wide ⟨r/8,x/8,b/8⟩ (v::vs) := by
  unfold rex
  rcases high r hr with a|a <;> rcases high x hx with c|c <;> rcases high b hb with d|d <;>
    rw [a,c,d] <;> cases wide <;> first | rfl | cases force <;> first | rfl | exact plain_scan v vs h

private theorem prefixed_scan (pre : UInt8) (word wide : Bool) (r x b : Nat) (force : Bool)
    (v : UInt8) (vs : Bytes) (hp : (pre = 0x66 ∧ word = true) ∨ (pre = 0xf3 ∧ word = false))
    (hr : r < 16) (hx : x < 16) (hb : b < 16) (h : clean v = true) :
    scan (pre :: (rex wide r x b force ++ v::vs)) =
      dispatch word wide ⟨r/8,x/8,b/8⟩ (v::vs) := by
  have eq (bs : Bytes) : scan (pre::bs) = scanRex word bs := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rw [eq]
  have no : isRex v.toNat = false := by
    simp only [clean, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    exact h.2
  have base : scanRex word (v::vs) = dispatch word false ⟨0,0,0⟩ (v::vs) := by
    rw [scanRex]
    dsimp only
    rw [no]
    rfl
  unfold rex
  rcases high r hr with a|a <;> rcases high x hx with c|c <;> rcases high b hb with d|d <;>
    rw [a,c,d] <;> cases wide <;> first | rfl | cases force <;> first | rfl | exact base

private theorem lock_scan (wide : Bool) (r x b : Nat) (force : Bool) (vs : Bytes)
    (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    scan (0xf0 :: (rex wide r x b force ++ 0x0f::vs)) =
      dispatch false wide ⟨r/8,x/8,b/8⟩ (0x0f::vs) := by
  refine Eq.trans ?_ (rex_scan wide r x b force 0x0f vs hr hx hb (by decide))
  unfold rex
  rcases high r hr with a|a <;> rcases high x hx with c|c <;> rcases high b hb with d|d <;>
    rw [a,c,d] <;> cases wide <;> first | rfl | cases force <;> rfl

private theorem scan_binary (op : Op) (w : IntWidth) (r x b : Nat) (reg : Bool) (bs : Bytes)
    (hr : r < 16) (hx : x < 16) (hb : b < 16) (ok : supported op w = true) :
    scan (op.head w r x b reg ++ bs) = (.binary op w, ⟨r/8,x/8,b/8⟩, bs) := by
  cases op <;> cases w <;> first | contradiction | skip
  all_goals
    delta Op.head
    simp only [wordPrefix, List.append_assoc, List.nil_append, List.cons_append,
      reduceCtorEq, ↓reduceIte]
    first
    | rw [rex_scan _ _ _ _ _ _ _ hr hx hb]
    | rw [prefixed_scan _ true _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩) hr hx hb]
    | rw [lock_scan _ _ _ _ _ _ hr hx hb]
    | rw [show ∀ xs : Bytes, scan (0xf0::0x66::xs) = scan (0x66::xs) by intro; rfl,
        prefixed_scan _ true _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩) hr hx hb]
    all_goals first | rfl | decide

private inductive Token where
  | scalar (a : Atom)
  | rel (op : RelOp)
  | vector (v : VecOp)

private def binary (op : Op) (w : IntWidth) (n : Nat) (rm : RM) : Option Token := do
  let r ← X86Reg.ofEncoding n
  match rm with
  | .reg m => return .scalar (.rr op w r (← X86Reg.ofEncoding m))
  | .mem b d i => return .scalar (.mem op w r b d i)
  | .rip => return .rel (.lea r)

private def vector (w : SimdWidth) (store : Bool) (n : Nat) (rm : RM) : Option Token := do
  let r ← X86Xmm.ofEncoding n
  match rm with
  | .reg m => return .vector (.mov w r (← X86Xmm.ofEncoding m))
  | .mem b d _ => return .vector (if store then .store w r b d else .load w r b d)
  | .rip => none

private def immediate : Nat → Option Immediate
  | 0 => some .add | 4 => some .band | 5 => some .sub | 7 => some .cmp
  | _ => none

private def shiftOp : Nat → Option Shift
  | 0 => some .rol | 1 => some .ror | 4 => some .shl | 5 => some .shr | 7 => some .sar
  | _ => none

private def group : Bool → Nat → Option Group
  | true, 2 => some .call | true, 4 => some .jmp
  | false, 2 => some .bnot | false, 3 => some .neg
  | false, 4 => some .mul | false, 5 => some .imul
  | false, 6 => some .div | false, 7 => some .idiv
  | _, _ => none

private def finish (f : Form) (bs : Bytes) (args : Nat × RM) : Option Token :=
  match f, args with
  | .binary op w, (n,rm) => binary op w n rm
  | .vec w store, (n,rm) => vector w store n rm
  | .cas128, (_, .mem b d _) => some (.scalar (.cas128 b d))
  | .imm m, (n,.reg b) => do
    return .scalar (.imm (← immediate n) (← X86Reg.ofEncoding b) (readDisp m bs.tail))
  | .shiftImm w, (n,.reg b) => do
    return .scalar (.shiftImm (← shiftOp n) w (← X86Reg.ofEncoding b) (← bs.tail.head?))
  | .shift w, (n,.reg b) => do return .scalar (.shift (← shiftOp n) w (← X86Reg.ofEncoding b))
  | .group ind, (n,.reg b) => do return .scalar (.group (← group ind n) (← X86Reg.ofEncoding b))
  | .setcc c, (_,.reg b) => do return .scalar (.setcc c (← X86Reg.ofEncoding b))
  | _, _ => none

private def candidate : Header → Option Token
  | (.bad,_,_) => none
  | (.fixed a,_,_) => some (.scalar a)
  | (.rel op,_,_) => some (.rel op)
  | (.stack pop n,z,_) => do return .scalar (.stack pop (← X86Reg.ofEncoding (8*z.b+n)))
  | (.bswap wide n,z,_) => do return .scalar (.bswap wide (← X86Reg.ofEncoding (8*z.b+n)))
  | (.movabs n,z,bs) => do
    return .scalar (.movabs (← X86Reg.ofEncoding (8*z.b+n)) (← decodeLE .u64 (bs.take 8)))
  | (f@(.binary ..),z,bs) | (f@(.vec ..),z,bs) | (f@(.imm ..),z,bs)
  | (f@(.group ..),z,bs) | (f@(.shift ..),z,bs) | (f@(.setcc ..),z,bs)
  | (f@(.shiftImm ..),z,bs) | (f@(.cas128),z,bs) => (operands z bs).bind (finish f bs)

private def parse (bs : Bytes) := candidate (scan bs)

private theorem parse_rr (op : Op) (w : IntWidth) (r b : Reg) (xs : Bytes)
    (ok : supported op w = true) :
    parse ((Atom.rr op w r b).bytes ++ xs) = some (.scalar (.rr op w r b)) := by
  rw [parse, Atom.bytes, List.append_assoc, scan_binary _ _ _ _ _ _ _
    r.encoding_lt (by decide) b.encoding_lt ok, candidate, List.cons_append, List.nil_append,
    operands_reg]
  rw [Option.bind_some, finish, binary, X86Reg.ofEncoding_encoding]
  dsimp only [bind, Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  rfl

private theorem parse_mem (op : Op) (w : IntWidth) (r b : Reg) (d : Int) (i : Index)
    (xs : Bytes) (ok : supported op w = true) (fit : fits32 d = true) (hi : validIdx i) :
    parse ((Atom.mem op w r b d i).bytes ++ xs) = some (.scalar (.mem op w r b d i)) := by
  rw [parse, Atom.bytes, List.append_assoc, scan_binary _ _ _ _ _ _ _
    r.encoding_lt (X86Reg.encoding_lt _) b.encoding_lt ok, candidate,
    operands_mem _ _ _ _ _ xs fit hi]
  simp only [finish, binary, X86Reg.ofEncoding_encoding, bind, Option.bind,
    pure]

private theorem scan_vec (w : SimdWidth) (r b : Nat) (copy store : Bool) (xs : Bytes)
    (hr : r < 16) (hb : b < 16) :
    scan (vecHead w r b copy store ++ xs) = (.vec w store, ⟨r/8,0,b/8⟩,xs) := by
  cases w with
  | v128 =>
    cases copy <;> simp only [vecHead, List.append_assoc, List.cons_append, List.nil_append,
      Bool.false_eq_true, ↓reduceIte]
    · rw [prefixed_scan _ false _ _ _ _ _ _ _ (.inr ⟨rfl,rfl⟩) hr (by decide) hb]
      all_goals first | decide | cases store <;> rfl
    · rw [prefixed_scan _ true _ _ _ _ _ _ _ (.inl ⟨rfl,rfl⟩) hr (by decide) hb]
      all_goals first | decide | cases store <;> rfl
  | v256 | v512 =>
    rw [vecHead]
    rcases high r hr with a|a <;> rcases high b hb with d|d <;> rw [a,d] <;> cases store <;> rfl

private theorem parse_vec (v : VecOp) (xs : Bytes)
    (fit : (CanonInstr.vector v).fieldsFit = true) :
    parse (v.bytes ++ xs) = some (.vector v) := by
  cases v with
  | mov w r b =>
    rw [parse, VecOp.bytes, List.append_assoc, scan_vec _ _ _ _ _ _ r.encoding_lt b.encoding_lt,
      candidate, List.cons_append, List.nil_append, operands_reg]
    rw [Option.bind_some, finish, vector, X86Xmm.ofEncoding_encoding]
    dsimp only [bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding]
    rfl
  | load w r b d | store w r b d =>
    rw [parse, VecOp.bytes, List.append_assoc, scan_vec _ _ _ _ _ _ r.encoding_lt b.encoding_lt,
      candidate]
    have eq := operands_mem r.encoding b d none (decide (w = .v512)) xs fit trivial
    change operands ⟨_,0,_⟩ _ = _ at eq
    rw [eq]
    rw [Option.bind_some, finish, vector, X86Xmm.ofEncoding_encoding]
    rfl


private theorem parse_rel (op : RelOp) (xs : Bytes) :
    parse (op.bytes ++ xs) = some (.rel op) := by
  cases op with
  | call | jmp => rfl
  | jcc c => cases c <;> rfl
  | lea r =>
    have head : scan ((RelOp.lea r).bytes ++ xs) =
        (.binary .lea .u64,⟨r.encoding/8,0,0⟩,mr 0 r.encoding 5::xs) := by
      rw [RelOp.bytes, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        rex_scan _ _ _ _ _ _ _ r.encoding_lt (by decide) (by decide)]
      all_goals first | decide | rfl
    have rip : operands ⟨r.encoding/8,0,0⟩ (mr 0 r.encoding 5::xs) =
        some (r.encoding,.rip) := by
      rw [operands, unpack_mr _ _ _ (by decide)]
      dsimp only
      rw [Nat.div_add_mod]
      rfl
    rw [parse, head, candidate, rip]
    simp only [finish, binary, X86Reg.ofEncoding_encoding, bind, Option.bind, pure]

private theorem parse_abs (r : Reg) (v : UInt64) (xs : Bytes) :
    parse ((Atom.movabs r v).bytes ++ xs) = some (.scalar (.movabs r v)) := by
  have head : scan ((Atom.movabs r v).bytes ++ xs) =
      (.movabs (r.encoding%8),⟨0,0,r.encoding/8⟩,encodeLE .u64 v ++ xs) := by
    rw [Atom.bytes, List.append_assoc, List.append_assoc]
    cases r <;> rfl
  have take := take_append_exact (encodeLE .u64 v) xs
  have len : (encodeLE .u64 v).length = 8 := encodeBytesNat_length _ _
  rw [len] at take
  rw [parse, head, candidate]
  dsimp only
  rw [Nat.div_add_mod, X86Reg.ofEncoding_encoding]
  dsimp only [bind, Option.bind]
  rw [take, decodeLE_encodeLE_u64]
  rfl

private theorem parse_imm (op : Immediate) (r : Reg) (d : Int) (xs : Bytes)
    (fit : fits32 d = true) :
    parse ((Atom.imm op r d).bytes ++ xs) = some (.scalar (.imm op r d)) := by
  have aux (m : Nat) (bs : Bytes) (rd : readDisp m bs = d) :
      candidate (.imm m,⟨op.digit/8,0,r.encoding/8⟩,mr 3 op.digit r.encoding::bs) =
        some (.scalar (.imm op r d)) := by
    rw [candidate, operands_reg]
    have digit : immediate op.digit = some op := by cases op <;> rfl
    rw [Option.bind_some, finish, digit]
    dsimp only [bind, Option.bind]
    rw [X86Reg.ofEncoding_encoding]
    dsimp only [Option.bind, List.tail_cons]
    rw [rd]
    rfl
  have zero : op.digit/8 = 0 := by cases op <;> rfl
  rw [parse, Atom.bytes]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  split
  · rename_i h
    have a := aux 1 _ (shortDisp d (of_decide_eq_true h) xs)
    rw [zero] at a
    rw [rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt]
    · exact a
    · decide
  · have a := aux 2 _ (longDisp d fit xs)
    rw [zero] at a
    rw [rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt]
    · exact a
    · decide

private theorem parse_group (g : Group) (r : Reg) (xs : Bytes) :
    parse ((Atom.group g r).bytes ++ xs) = some (.scalar (.group g r)) := by
  let ind := match g with | .call | .jmp => true | _ => false
  have head : scan ((Atom.group g r).bytes ++ xs) =
      (.group ind, ⟨g.digit/8,0,r.encoding/8⟩,mr 3 g.digit r.encoding::xs) := by
    cases g <;> rw [Atom.bytes, List.append_assoc, List.cons_append, List.cons_append,
      List.nil_append, rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt] <;>
      first | rfl | intro h; contradiction
  have digit : group ind g.digit = some g := by cases g <;> rfl
  rw [parse, head, candidate, operands_reg]
  rw [Option.bind_some, finish, digit]
  dsimp only [bind, Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  rfl

private theorem parse_shift (op : Shift) (w : IntWidth) (r : Reg) (xs : Bytes) :
    parse ((Atom.shift op w r).bytes ++ xs) = some (.scalar (.shift op w r)) := by
  have zero : op.digit/8 = 0 := by cases op <;> rfl
  have head : scan ((Atom.shift op w r).bytes ++ xs) =
      (.shift w, ⟨op.digit/8,0,r.encoding/8⟩,mr 3 op.digit r.encoding::xs) := by
    rw [zero, Atom.bytes]
    cases w <;> simp only [wordPrefix, List.append_assoc, List.cons_append, List.nil_append]
    all_goals
      first
      | rw [rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt]
      | rw [prefixed_scan _ true _ _ _ _ _ _ _ (.inl ⟨rfl,rfl⟩)
          (by decide) (by decide) r.encoding_lt]
      all_goals rfl
  have digit : shiftOp op.digit = some op := by cases op <;> rfl
  rw [parse, head, candidate, operands_reg]
  rw [Option.bind_some, finish, digit]
  dsimp only [bind, Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  rfl

private theorem parse_shiftImm (op : Shift) (w : IntWidth) (r : Reg) (k : UInt8) (xs : Bytes) :
    parse ((Atom.shiftImm op w r k).bytes ++ xs) = some (.scalar (.shiftImm op w r k)) := by
  have zero : op.digit/8 = 0 := by cases op <;> rfl
  have head : scan ((Atom.shiftImm op w r k).bytes ++ xs) =
      (.shiftImm w, ⟨op.digit/8,0,r.encoding/8⟩,mr 3 op.digit r.encoding::k::xs) := by
    rw [zero, Atom.bytes]
    cases w <;> simp only [wordPrefix, List.append_assoc, List.cons_append, List.nil_append]
    all_goals
      first
      | rw [rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt]
      | rw [prefixed_scan _ true _ _ _ _ _ _ _ (.inl ⟨rfl,rfl⟩)
          (by decide) (by decide) r.encoding_lt]
      all_goals rfl
  have digit : shiftOp op.digit = some op := by cases op <;> rfl
  rw [parse, head, candidate, operands_reg]
  rw [Option.bind_some, finish, digit]
  dsimp only [bind, Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  rfl

private theorem parse_set (c : CondCode) (r : Reg) (xs : Bytes) :
    parse ((Atom.setcc c r).bytes ++ xs) = some (.scalar (.setcc c r)) := by
  have head : scan ((Atom.setcc c r).bytes ++ xs) =
      (.setcc c, ⟨0/8,0,r.encoding/8⟩,mr 3 0 r.encoding::xs) := by
    rw [Atom.bytes, List.append_assoc, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, rex_scan _ _ _ _ _ _ _ (by decide) (by decide) r.encoding_lt]
    · cases c <;> rfl
    · decide
  rw [parse, head, candidate, operands_reg]
  simp only [finish, X86Reg.ofEncoding_encoding, bind, Option.bind, pure]

private theorem parse_pair (b : Reg) (d : Int) (xs : Bytes) (fit : fits32 d = true) :
    parse ((Atom.cas128 b d).bytes ++ xs) = some (.scalar (.cas128 b d)) := by
  have head : scan ((Atom.cas128 b d).bytes ++ xs) =
      (.cas128, ⟨0,0,b.encoding/8⟩,address 1 b d ++ xs) := by
    simp only [Atom.bytes, List.append_assoc, List.cons_append, List.nil_append]
    rw [lock_scan _ _ _ _ _ _ (by decide) (by decide) b.encoding_lt]
    rfl
  have eq := operands_mem 1 b d none false xs fit trivial
  change operands ⟨0,0,_⟩ _ = _ at eq
  rw [parse, head, candidate, eq]
  rfl


private def field : Atom → Bool
  | .mem _ _ _ _ d _ | .cas128 _ d | .imm _ _ d => fits32 d
  | _ => true

private theorem parse_atom (a : Atom) (xs : Bytes) (ok : shape a = true) (fit : field a = true) :
    parse (a.bytes ++ xs) = some (.scalar a) := by
  cases a with
  | rr op w r b => exact parse_rr op w r b xs ((Bool.and_eq_true ..).mp ok).1
  | mem op w r b d i =>
    rw [shape] at ok
    obtain ⟨hw,hi⟩ := (Bool.and_eq_true ..).mp ok
    apply parse_mem op w r b d i xs hw fit
    cases i with
    | none => trivial
    | some p => exact of_decide_eq_true (p := p.1 ≠ .rsp) hi
  | stack pop r => cases pop <;> cases r <;> rfl
  | movabs r v => exact parse_abs r v xs
  | imm op r d => exact parse_imm op r d xs fit
  | group g r => exact parse_group g r xs
  | shift op w r => exact parse_shift op w r xs
  | shiftImm op w r k => exact parse_shiftImm op w r k xs
  | bswap wide r => cases wide <;> cases r <;> rfl
  | setcc c r => exact parse_set c r xs
  | cas128 b d => exact parse_pair b d xs fit
  | _ => rfl

private def compatible : RelOp → RelocTarget → Bool
  | .lea _, .static .. | .lea _, .func _ | .lea _, .jmpTable _ => true
  | .call, .func _ | .call, .extern .. | .call, .runtime _ => true
  | .jmp, .pc _ | .jmp, .func _ | .jcc _, .pc _ => true
  | _, _ => false

private def good : HwOp → Bool
  | .scalar a => shape a && field a
  | .rel op t => compatible op t
  | .vector v => (CanonInstr.vector v).fieldsFit

private def bytes : HwOp → Bytes
  | .scalar a => a.bytes
  | .rel op _ => op.bytes ++ [0,0,0,0]
  | .vector v => v.bytes

private def refs (off : Nat) : HwOp → List Fixup
  | .rel op t => [⟨off + op.bytes.length,t,-4⟩]
  | _ => []

private def token : HwOp → Token
  | .scalar a => .scalar a
  | .rel op _ => .rel op
  | .vector v => .vector v

private theorem parse_bytes (a : HwOp) (xs : Bytes) (ok : good a = true) :
    parse (bytes a ++ xs) = some (token a) := by
  cases a with
  | scalar a =>
    obtain ⟨s,f⟩ := (Bool.and_eq_true ..).mp ok
    exact parse_atom a xs s f
  | rel op t => rw [bytes, List.append_assoc, parse_rel]; rfl
  | vector v => exact parse_vec v xs ok

private theorem nonempty (a : HwOp) (ok : good a = true) : bytes a ≠ [] := by
  intro h
  have p := parse_bytes a [] ok
  rw [h] at p
  contradiction

private def strip : Bytes → Bytes → Option Bytes
  | [], bs => some bs
  | _::_, [] => none
  | x::xs, y::ys => if x.toNat == y.toNat then strip xs ys else none

private theorem strip_append (xs ys : Bytes) : strip xs (xs ++ ys) = some ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, strip, nat_beq_self, ite_eq_left rfl, ih]

private theorem strip_sound (xs bs rest : Bytes) (h : strip xs bs = some rest) :
    bs = xs ++ rest := by
  induction xs generalizing bs with
  | nil => exact Option.some.inj h
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons y ys =>
      rw [strip] at h
      split at h
      · rename_i eq
        have e : x = y := by
          exact UInt8.ofNat_toNat.symm.trans ((congrArg UInt8.ofNat (Nat.beq_eq.mp eq)).trans UInt8.ofNat_toNat)
        rw [e, ih ys h, List.cons_append]
      · contradiction

private def link (off : Nat) : Token → List Fixup → Option (HwOp × List Fixup)
  | .scalar a, fs => some (.scalar a,fs)
  | .vector v, fs => some (.vector v,fs)
  | .rel _, [] => none
  | .rel op, f::fs =>
    if f.off == off + op.bytes.length && decide (f.addend = -4)
    then some (.rel op f.target,fs) else none

private theorem link_refs (off : Nat) (a : HwOp) (fs : List Fixup) :
    link off (token a) (refs off a ++ fs) = some (a,fs) := by
  cases a with
  | rel op t =>
    simp only [token, refs, List.cons_append, List.nil_append, link, nat_beq_self]
    rfl
  | _ => rfl

private theorem link_sound (off : Nat) (t : Token) (fs : List Fixup) (a : HwOp) (gs : List Fixup)
    (h : link off t fs = some (a,gs)) : fs = refs off a ++ gs := by
  cases t with
  | scalar _ | vector _ => cases h; rfl
  | rel op =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      cases f with
      | mk pos target addend =>
        rw [link] at h
        split at h
        · rename_i p
          obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp p
          cases h
          have hp : pos = off + op.bytes.length := Nat.beq_eq.mp p
          have hq : addend = -4 := of_decide_eq_true q
          rw [hp,hq]
          rfl
        · contradiction

private def step (off : Nat) (bs : Bytes) (fs : List Fixup) :
    Option (HwOp × Bytes × List Fixup) := do
  let t ← parse bs
  let (a,gs) ← link off t fs
  if good a then return (a, ← strip (bytes a) bs, gs) else none

private theorem step_append (off : Nat) (a : HwOp) (xs : Bytes) (fs : List Fixup)
    (ok : good a = true) :
    step off (bytes a ++ xs) (refs off a ++ fs) = some (a,xs,fs) := by
  rw [step, parse_bytes a xs ok]
  dsimp only [bind, Option.bind]
  rw [link_refs]
  dsimp only [Option.bind]
  rw [ite_eq_left ok, strip_append]
  rfl

private theorem step_sound (off : Nat) (bs xs : Bytes) (fs gs : List Fixup) (a : HwOp)
    (h : step off bs fs = some (a,xs,gs)) :
    bs = bytes a ++ xs ∧ fs = refs off a ++ gs ∧ good a = true := by
  rw [step] at h
  cases p : parse bs with
  | none => rw [p] at h; contradiction
  | some t =>
    rw [p] at h
    dsimp only [bind, Option.bind] at h
    cases l : link off t fs with
    | none => rw [l] at h; contradiction
    | some pair =>
      obtain ⟨b,hs⟩ := pair
      rw [l] at h
      dsimp only [Option.bind] at h
      split at h
      · rename_i ok
        cases e : strip (bytes b) bs with
        | none => rw [e] at h; contradiction
        | some ys =>
          rw [e] at h
          cases h
          exact ⟨strip_sound _ _ _ e,link_sound _ _ _ _ _ l,ok⟩
      · contradiction


private def text : List HwOp → Bytes
  | [] => []
  | a::as => bytes a ++ text as

private def fixups (off : Nat) : List HwOp → List Fixup
  | [] => []
  | a::as => refs off a ++ fixups (off + (bytes a).length) as

/- Fuel counts bytes. Each successful step consumes at least one, independent
   of how many logical zero-byte barriers occurred at this offset. -/
private def loop : Nat → Nat → Bytes → List Fixup → Option (List HwOp)
  | _, _, [], [] => some []
  | n+1, off, x::xs, fs => do
    let (a,ys,gs) ← step off (x::xs) fs
    let rest ← loop n (off + (bytes a).length) ys gs
    return a::rest
  | _, _, _, _ => none

private theorem loop_complete (as : List HwOp) (ok : as.all good = true)
    (n off : Nat) (len : (text as).length ≤ n) :
    loop n off (text as) (fixups off as) = some as := by
  induction as generalizing n off with
  | nil => cases n <;> rfl
  | cons a as ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have pos := nonempty a ok.1
    have st := step_append off a (text as) (fixups (off + (bytes a).length) as) ok.1
    rw [text, List.length_append] at len
    rw [text, fixups]
    cases e : bytes a with
    | nil => contradiction
    | cons x xs =>
      rw [e, List.length_cons] at len
      rw [e, List.cons_append] at st
      cases n with
      | zero => rw [Nat.succ_add] at len; contradiction
      | succ n =>
        rw [Nat.succ_add] at len
        have le := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ len)
        rw [List.cons_append, loop]
        simp only [st, bind, Option.bind, e, ih ok.2 n _ le, pure]

private theorem loop_sound (n off : Nat) (bs : Bytes) (fs : List Fixup) (as : List HwOp)
    (h : loop n off bs fs = some as) :
    bs = text as ∧ fs = fixups off as ∧ as.all good = true := by
  induction n generalizing off bs fs as with
  | zero =>
    cases bs <;> cases fs <;> first | contradiction | cases h; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases bs with
    | nil => cases fs <;> first | contradiction | cases h; exact ⟨rfl,rfl,rfl⟩
    | cons x xs =>
      cases e : step off (x::xs) fs with
      | none => simp only [loop,e,bind,Option.bind,reduceCtorEq] at h
      | some p =>
        obtain ⟨a,ys,gs⟩ := p
        obtain ⟨eb,ef,ok⟩ := step_sound _ _ _ _ _ _ e
        cases l : loop n (off + (bytes a).length) ys gs with
        | none => simp only [loop,e,bind,Option.bind,l,reduceCtorEq] at h
        | some rest =>
          simp only [loop,e,bind,Option.bind,l,pure,Option.some.injEq] at h
          subst as
          obtain ⟨hb,hf,hr⟩ := ih _ _ _ _ l
          rw [eb,ef,hb,hf,text,fixups,List.all_cons,ok,hr]
          exact ⟨rfl,rfl,rfl⟩

private theorem text_append (as bs : List HwOp) : text (as ++ bs) = text as ++ text bs := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.cons_append, text, text, ih, List.append_assoc]

private theorem fixups_append (off : Nat) (as bs : List HwOp) :
    fixups off (as ++ bs) = fixups off as ++ fixups (off + (text as).length) bs := by
  induction as generalizing off with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, fixups, fixups, ih, text, List.length_append, Nat.add_assoc,
      List.append_assoc]

private theorem fixups_rebase (base off : Nat) (as : List HwOp) :
    (fixups off as).map (Fixup.rebase base) = fixups (base + off) as := by
  induction as generalizing off with
  | nil => rfl
  | cons a as ih =>
    have eq : (refs off a).map (Fixup.rebase base) = refs (base + off) a := by
      cases a with
      | rel op t =>
        simp only [refs, List.map_cons, List.map_nil, rebase_fixup, Nat.add_assoc]
      | _ => rfl
    rw [fixups, List.map_append, eq, ih, fixups, Nat.add_assoc]

end Decode
open Decode

/-- Concatenation in the pre-link stream, with offsets relative to the new start. -/
def EncodedChunk.append (a b : EncodedChunk) : EncodedChunk :=
  ⟨a.bytes ++ b.bytes, a.fixups ++ b.fixups.map (Fixup.rebase a.bytes.length)⟩

/-- Decode the whole stream. The returned fixups have all been consumed and
    checked at the corresponding rel32 fields. -/
def decodeChunk (c : EncodedChunk) : Option DecodedChunk :=
  (loop c.bytes.length 0 c.bytes c.fixups).map fun ops => ⟨ops,c.fixups⟩

private theorem decode_image (ops : List HwOp) (ok : ops.all good = true) :
    decodeChunk ⟨text ops,fixups 0 ops⟩ = some ⟨ops,fixups 0 ops⟩ := by
  unfold decodeChunk
  rw [loop_complete ops ok _ _ (Nat.le_refl _)]
  rfl

private theorem decoded_image (c : EncodedChunk) (d : DecodedChunk)
    (h : decodeChunk c = some d) :
    c = ⟨text d.ops,fixups 0 d.ops⟩ ∧ d.fixups = fixups 0 d.ops ∧ d.ops.all good = true := by
  obtain ⟨bs,fs⟩ := c
  cases e : loop bs.length 0 bs fs with
  | none => simp only [decodeChunk, e, Option.map, reduceCtorEq] at h
  | some ops =>
    simp only [decodeChunk, e, Option.map, Option.some.injEq] at h
    subst d
    obtain ⟨rfl,rfl,ok⟩ := loop_sound _ _ _ _ _ e
    exact ⟨rfl,rfl,ok⟩

/-- Chunk boundaries are immaterial, including boundaries at erased fences.
    Rebasing acts on the second list of fixups and leaves its targets alone. -/
theorem decodeChunk_append (a b : EncodedChunk) (x y : DecodedChunk)
    (ha : decodeChunk a = some x) (hb : decodeChunk b = some y) :
    decodeChunk (a.append b) =
      some ⟨x.ops ++ y.ops,x.fixups ++ y.fixups.map (Fixup.rebase a.bytes.length)⟩ := by
  obtain ⟨rfl,fx,ox⟩ := decoded_image a x ha
  obtain ⟨rfl,fy,oy⟩ := decoded_image b y hb
  have ok : (x.ops ++ y.ops).all good = true := by rw [List.all_append, ox, oy]; rfl
  have h := decode_image _ ok
  rw [text_append, fixups_append, Nat.zero_add] at h
  simp only [EncodedChunk.append, fx, fy, fixups_rebase, Nat.add_zero]
  exact h


namespace Decode

/- Factor the local restrictions on opcode widths and SIB indices from the
   encoder's signed-field bound. The former depend only on lowering. -/
private def regular : CanonInstr → Bool
  | .scalar (.plain body) => body.all shape
  | .scalar (.rel op t pre post) => pre.all shape && compatible op t && post.all shape
  | .vector _ => true

private theorem all_if (p : Prop) [Decidable p] (x y : Code) :
    (if p then x else y).all shape = (if p then x.all shape else y.all shape) := by
  split <;> rfl

private theorem shape_if (p : Prop) [Decidable p] (x y : Atom) :
    shape (if p then x else y) = (if p then shape x else shape y) := by
  split <;> rfl

private theorem copy_ok (d s : Reg) : (copy d s).all shape = true := by
  unfold copy
  split <;> rfl

private theorem read_ok (d s : Reg) (n : Nat) : (readReg d s n).all shape = true := by
  unfold readReg
  split
  · rfl
  · exact copy_ok _ _

private theorem extend_ok (w : IntWidth) (d s : Reg) : (extend w d s).all shape = true := by
  cases w <;> first | rfl | exact copy_ok _ _

private theorem result_ok (w : IntWidth) (d : Reg) : (result w d).all shape = true := by
  cases w <;> rfl

private theorem load_ok (w : IntWidth) (d b : Reg) (off : Int) :
    shape (load w d b off) = true := by cases w <;> rfl

private theorem unary_ok (op : UnOp) (d s : Reg) : (unary op d s).all shape = true := by
  cases op with
  | popcnt w =>
    dsimp only [unary, population]
    rw [List.all_append, List.all_append, List.all_append, List.all_append, extend_ok, copy_ok]
    rfl
  | clz w | ctz w =>
    rw [unary, countZeros, List.all_append, List.all_append, List.all_append, extend_ok]
    cases w <;> rfl
  | bswap w =>
    cases w with
    | u8 => exact extend_ok .u8 d s
    | u16 =>
      dsimp only [unary]
      rw [List.all_append, extend_ok]
      rfl
    | u32 | u64 =>
      dsimp only [unary]
      rw [List.all_append, copy_ok]
      rfl
  | trunc w => exact extend_ok _ _ _
  | sext w => cases w <;> first | rfl | exact copy_ok _ _
  | bnot w =>
    rw [unary, List.all_append, List.all_append, copy_ok, extend_ok]
    rfl

private theorem shift_ok (op : Shift) (w : IntWidth) (d s : Reg) :
    (shift op w d s).all shape = true := by
  cases w <;> simp only [shift, List.all_append, all_if, copy_ok, read_ok, extend_ok,
    List.all_cons, List.all_nil, mov, push, pop, shape, supported, regOK, indexOK,
    Bool.true_and, ite_self]

private theorem mulHigh_ok (signed : Bool) (w : IntWidth) (d s : Reg) :
    (mulHigh signed w d s).all shape = true := by
  cases w <;> simp only [mulHigh, reduceCtorEq, ↓reduceIte, List.all_append, all_if,
    read_ok, copy_ok, extend_ok, result_ok, List.all_cons, List.all_nil,
    push, pop, shape, supported, regOK, indexOK, Bool.true_and, ite_self]

private theorem alu_ok (op : AluOp) (w : IntWidth) (d s : Reg) :
    (alu op w d s).all shape = true := by
  cases op with
  | shl | shr | sar | rol | ror => exact shift_ok _ w d s
  | umulhi => exact mulHigh_ok false w d s
  | smulhi => exact mulHigh_ok true w d s
  | add | sub | and | or | xor | mul =>
    rw [alu, List.all_cons, result_ok]; cases w <;> rfl
  | eq | lt | le | slt | sle => cases w <;> rfl

private theorem divide_ok (rem signed : Bool) (d n den : Reg) :
    (divide rem signed d n den).all shape = true := by
  have core : (divideCore signed).all shape = true := by cases signed <;> rfl
  simp only [divide, List.all_append, all_if, copy_ok, read_ok, core, List.all_cons,
    List.all_nil, push, pop, shape, Bool.true_and, ite_self]

private theorem fetch_ok (op : Op) (w : IntWidth) (d b : Reg) (off : Int) (s : Reg)
    (hw : supported op w = true) (hr : regOK op = true) :
    (fetchBits op w d b off s).all shape = true := by
  simp only [fetchBits, List.all_append, all_if, extend_ok, List.all_cons, List.all_nil,
    push, pop, mov, load_ok, shape_if]
  simp only [shape, hw, hr, indexOK, Bool.true_and, ite_self]
  simp only [supported, regOK, Bool.true_and, ite_self]

private theorem rmw_ok (op : AtomicRmwOp) (w : IntWidth) (d b : Reg) (off : Int) (s : Reg) :
    (rmw op w d b off s).all shape = true := by
  cases op with
  | and | or | xor => apply fetch_ok <;> cases w <;> rfl
  | xchg | add | sub =>
    simp only [rmw, List.all_append, all_if, copy_ok, result_ok, extend_ok,
      List.all_cons, List.all_nil, shape, indexOK, Bool.true_and, ite_self]
    cases w <;> rfl

private theorem cas_ok (w : IntWidth) (d ok b : Reg) (off : Int) (exp des : Reg) :
    (cas w d ok b off exp des).all shape = true := by
  have set_ok : (set .eq ok).all shape = true := rfl
  simp only [cas, List.all_append, all_if, extend_ok, read_ok, set_ok, List.all_cons,
    List.all_nil, mov, push, pop, shape, supported, regOK, indexOK, Bool.true_and, ite_self]


private theorem lower_regular (frame : Option Nat) (i : PhysInstr) (h : valid frame i = true) :
    regular (lower frame i) = true := by
  cases i <;> try rfl
  case leaSib d b x scale off =>
    have hx : decide (x ≠ .rsp) = true := ((Bool.and_eq_true ..).mp h).1
    simp only [lower, plain, regular, List.all_cons, List.all_nil, shape, indexOK, hx]
    rfl
  case jmpTable idx targets =>
    have hx : idx ≠ .rsp := (of_decide_eq_true (p := idx ≠ tmp ∧ idx ≠ .rsp) h).2
    simp only [lower, table, regular, List.all_cons, List.all_nil, shape, indexOK,
      decide_eq_true hx]
    rfl
  case alu => exact alu_ok _ _ _ _
  case lane => exact h
  case select => exact h
  case spillSimd => exact (Bool.and_eq_true_iff.mp h).2
  case unop => exact unary_ok _ _ _
  case divNz => exact divide_ok _ _ _ _ _
  case atomicRmw => exact rmw_ok _ _ _ _ _ _
  case atomicCas => exact cas_ok _ _ _ _ _ _ _
  case ioEmit s => change ((copy .rdi s).all shape && true && true) = true; rw [copy_ok]; rfl
  case fence k scope => cases k <;> cases scope <;> rfl
  case cmpImm r v => rw [lower]; split <;> rfl
  case enterFrame => rw [lower, enter]; split <;> rfl
  case leaveFrame => rw [lower, leave]; split <;> rfl
  case atomicStore w ord b off s =>
    rw [lower, scStore]
    split
    · split <;> cases w <;> rfl
    · cases w <;> rfl
  case loadMem w _ _ _ => cases w <;> rfl
  case atomicLoad w _ _ _ _ => cases w <;> rfl
  case mmioLoad w _ _ => cases w <;> rfl


private theorem code_good (xs : Code) (ok : xs.all shape = true) (fit : fieldsFit xs = true) :
    (xs.map HwOp.scalar).all good = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : fieldsFit (a::xs) = (field a && fieldsFit xs) := by cases a <;> rfl
    rw [eq, Bool.and_eq_true] at fit
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [List.map_cons, List.all_cons, good, ok.1, fit.1, ih ok.2 fit.2]
    rfl

private theorem canon_good (c : CanonInstr) (ok : regular c = true) (fit : c.fieldsFit = true) :
    c.ops.all good = true := by
  cases c with
  | vector v => rw [CanonInstr.ops, List.all_cons, List.all_nil, Bool.and_true]; exact fit
  | scalar s =>
    cases s with
    | plain xs => exact code_good xs ok fit
    | rel op t pre post =>
      rw [regular, Bool.and_eq_true, Bool.and_eq_true] at ok
      rw [CanonInstr.fieldsFit, Bool.and_eq_true] at fit
      rw [CanonInstr.ops, List.all_append, List.all_cons, good, ok.1.2,
        code_good _ ok.1.1 fit.1, code_good _ ok.2 fit.2]
      rfl

private theorem code_text (xs : Code) : text (xs.map HwOp.scalar) = emit xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, text, bytes, ih, emit]

private theorem code_fixups (off : Nat) (xs : Code) : fixups off (xs.map HwOp.scalar) = [] := by
  induction xs generalizing off with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, fixups, ih]; rfl

private theorem canon_image (c : CanonInstr) :
    c.chunk = ⟨text c.ops,fixups 0 c.ops⟩ := by
  cases c with
  | vector v => rw [CanonInstr.ops, text, text, List.append_nil]; rfl
  | scalar s =>
    cases s with
    | plain xs => rw [CanonInstr.ops, code_text, code_fixups]; rfl
    | rel op t pre post =>
      simp only [CanonInstr.ops, CanonInstr.chunk, Scalar.chunk, relative, text_append, text,
        code_text, bytes, fixups_append, code_fixups, fixups, refs, Nat.zero_add,
        List.length_append, List.append_assoc, List.nil_append, List.append_nil]

end Decode

/-- Left inverse on the canonical hardware operations, including frame-relative
    private spills and the original ordered relocation records. -/
theorem decodeChunk_encodeAt (frame : Option Nat) (i : PhysInstr) (c : EncodedChunk)
    (h : encodeAt frame i = .ok c) :
    decodeChunk c = some ⟨(lower frame i).ops,c.fixups⟩ := by
  unfold encodeAt at h
  split at h
  · rename_i valid
    dsimp only at h
    split at h
    · rename_i fit
      cases h
      rw [canon_image]
      exact decode_image _ (canon_good _ (lower_regular frame i valid) fit)
    · contradiction
  · contradiction

theorem decodeChunk_encodeInstr (fid : FuncId) (i : PhysInstr) (c : EncodedChunk)
    (h : encodeInstr fid i = .ok c) :
    decodeChunk c = some ⟨(lower none i).ops,c.fixups⟩ :=
  decodeChunk_encodeAt none i c h

theorem decode_system_fence_empty (fid : FuncId) (i : PhysInstr) (h : i.zeroByteFence = true) :
    encodeInstr fid i = .ok ⟨[],[]⟩ ∧ decodeChunk ⟨[],[]⟩ = some ⟨[],[]⟩ ∧
      (lower none i).ops = [] := by
  have enc := encode_system_fence_empty fid i h
  have dec := decodeChunk_encodeInstr fid i _ enc
  have empty : decodeChunk ⟨[],[]⟩ = some ⟨[],[]⟩ := rfl
  exact ⟨enc, empty, congrArg DecodedChunk.ops (Option.some.inj (dec.symm.trans empty))⟩

private theorem scalar_xmms (xs : Code) : (xs.map HwOp.scalar).flatMap HwOp.xmms = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl

theorem no_xmm_in_scalar_decode (fid : FuncId) (i : PhysInstr) (c : EncodedChunk)
    (d : DecodedChunk) (sc : isScalar i = true) (enc : encodeInstr fid i = .ok c)
    (dec : decodeChunk c = some d) : d.ops.flatMap HwOp.xmms = [] := by
  have eq := Option.some.inj (dec.symm.trans (decodeChunk_encodeInstr fid i c enc))
  obtain ⟨s,h⟩ := no_xmm_in_scalar_encode none i sc
  rw [eq,h]
  cases s with
  | plain xs => exact scalar_xmms xs
  | rel op t pre post =>
    simp only [CanonInstr.ops, List.flatMap_append, List.flatMap_cons, scalar_xmms,
      HwOp.xmms, List.nil_append]

end LambekBackend

