import LambekX86Proof.ScalarSubset
import X86Demo.Proofs.Instructions

/-! Register rules for the scalar encoder. All addresses use the post-fetch
RIP of `Computes`. The operand width governs both reads and writeback. -/
namespace X86.User.WpEnv
open Insn

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {g src : Gpr} {w : Size} {r : Regs}

def lowBitsOf (w : Size) (t : Table Gpr U64) (g : Gpr) : Bits w.bits :=
  Bits.zext w.bits (t.get g)

/-- Includes the byte update in ADD DL,48 and the upper-half clear on EAX writes. -/
def writeback (w : Size) (old : U64) (v : Bits w.bits) : U64 :=
  if w.bits <ᵇ 32 then Bits.splice old 0 v else Bits.zext 64 v

def regValue (t : Table Gpr U64) : {sz : Size} → Reg sz → Bits sz.bits
  | sz, .low b => lowBitsOf sz t b
  | _, .high b => Bits.slice (t.get b.gpr) 8 8

def operand (t : Table Gpr U64) : RegImm w → Bits w.bits
  | .imm v => v
  | .reg b => regValue t b

def source : RegImm w → RegMemImm w
  | .imm v => .imm v
  | .reg b => .reg b

private theorem readSource (b : RegImm w) {env : Sem.Env} :
    (source b).read env r = .ret (operand r.gpr b, r) := by
  cases b with
  | imm => rfl
  | reg b => cases b <;> rfl

theorem Computes.movScalar (w : Size) (g : Gpr) (b : RegImm w)
    (k : Q (a.set g (writeback w (a.gpr.get g) (operand a.gpr b))) x.mem) :
    s.Computes (.move (.mov w (.reg (.low g) (source b)))) a x Q := by
  rintro r _ rfl
  exact .bind (.done rfl (.bind (.done (readSource b) ⟨rfl, _, rfl, k⟩)))

theorem Sets.mov32 : Sets (.move (.mov .b32 (.reg (.low g) (.reg (.low src))))) g
    fun t => Bits.zext 64 (lowBitsOf .b32 t src) :=
  fun _ _ _ _ k => .movScalar .b32 g (.reg (.low src)) (k _)

theorem Sets.movImm32 {v} : Sets (.move (.mov .b32 (.reg (.low g) (.imm v)))) g
    fun _ => Bits.zext 64 v :=
  fun _ _ _ _ k => .movScalar .b32 g (.imm v) (k _)

/-- MOVZX, MOVSX and MOVSXD. The encoder uses MOVZX into a 32-bit destination. -/
theorem Computes.extend (sign : Sign) (dst : Size16Up) (width : Size32Down)
    (k : Q (a.set g (writeback dst.size (a.gpr.get g)
      (sign.extend dst.bits (lowBitsOf width.size a.gpr src)))) x.mem) :
    s.Computes (.move (.extend sign dst g width (.reg (.low src)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.leaBase {seg base d} (k : Q (a.set g (a.gpr.get base + d)) x.mem) :
    s.Computes (.move (.lea .b64 g ⟨seg, .regs (some base) none, d, .b64⟩)) a x Q := by
  rintro r _ rfl
  rw [← BitVec.add_zero (x := (intRegs r.user).gpr.get base)] at k
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.leaSib {seg base idx scale d}
    (k : Q (a.set g (a.gpr.get base + (a.gpr.get idx <<< scale.shift) + d)) x.mem) :
    s.Computes (.move (.lea .b64 g
      ⟨seg, .regs (some base) (some ⟨idx, scale⟩), d, .b64⟩)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.leaRip {seg d} (k : Q (a.set g (a.rip + d)) x.mem) :
    s.Computes (.move (.lea .b64 g ⟨seg, .rip, d, .b64⟩)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.nop (k : Q a x.mem) : s.Computes (.move .nop) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.unary (op : UnaryOp) (w : Size) (g : Gpr)
    (k : let v := lowBitsOf w a.gpr g
         let y := op.apply v
         Q { a.set g (writeback w (a.gpr.get g) y) with flags := op.flags v y a.flags } x.mem) :
    s.Computes (.arithmetic (.unary op w (.inPlace (.reg (.low g))) .set)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.notReg (w : Size) (g : Gpr)
    (k : Q (a.set g (writeback w (a.gpr.get g) (~~~lowBitsOf w a.gpr g))) x.mem) :
    s.Computes (.arithmetic (.not w (.inPlace (.reg (.low g))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.cmp (w : Size) (g : Gpr) (b : RegImm w)
    (k : Q { a with flags := compareFlags (lowBitsOf w a.gpr g) (operand a.gpr b) a.flags } x.mem) :
    s.Computes (.arithmetic (.cmp w (.reg (.low g) (source b)))) a x Q := by
  rintro r _ rfl
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done (readSource b) ⟨rfl, _, rfl, k⟩)))))

/-- The three independent predicates used by JE, JB and JL. All other
integer order conditions are Boolean combinations of these predicates. -/
theorem cmp_zf {n : Nat} (l b : BitVec n) (f : Flags) :
    (compareFlags l b f).zf = (l == b) := by
  change (l - b == 0#n) = (l == b)
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

theorem cmp_cf {n : Nat} (l b : BitVec n) (f : Flags) :
    (compareFlags l b f).cf = l.ult b := by
  simp only [compareFlags, subFlags, Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last]
  cases n with
  | zero => simp [BitVec.of_length_zero]
  | succ n =>
    simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, Nat.zero_lt_succ,
      decide_true, Bool.true_and]
    by_cases same : l.msb = b.msb
    · have eq : (l - b).msb = l.ult b := by
        simp only [BitVec.msb_eq_decide, BitVec.ult_eq_decide, decide_eq_decide,
          Nat.add_sub_cancel] at same ⊢
        have pow := Nat.pow_succ 2 n
        by_cases lt : l.toNat < b.toNat
        · rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
          omega
      rw [eq, same]
      cases b.msb <;> simp
    · rw [BitVec.ult_eq_msb_of_msb_neq same, Bool.eq_not_of_ne same]
      cases b.msb <;> simp

theorem cmp_slt {n : Nat} (l b : BitVec n) (f : Flags) :
    Cond.less.holds (compareFlags l b f) = l.slt b := by
  rw [BitVec.slt_eq_ult, ← cmp_cf l b f]
  simp only [Cond.holds, compareFlags, subFlags, resultFlags, Bits.msb, Bits.bit,
    ← BitVec.msb_eq_getLsbD_last]
  cases n with
  | zero => simp [BitVec.of_length_zero]
  | succ n =>
    simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor,
      Nat.zero_lt_succ, decide_true, Bool.true_and]
    cases l.msb <;> cases b.msb <;> cases (l - b).msb <;> rfl

theorem Computes.test (w : Size) (g : Gpr) (b : RegImm w)
    (k : let y := lowBitsOf w a.gpr g &&& operand a.gpr b
         ∀ f, f.zf = (y == 0#w.bits) → f.cf = false → f.sf = Bits.msb y → f.of = false →
           Q { a with flags := f } x.mem) :
    s.Computes (.arithmetic (.test w (.reg (.low g)) b)) a x Q := by
  rintro r _ rfl
  have read : b.read s.env r = .ret (operand r.gpr b, r) := by
    cases b with
    | imm => rfl
    | reg b => cases b <;> rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done read ?_)))))
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl rfl⟩⟩

/-- The arithmetic cases determine every flag. For logic only AF is free. -/
def aluFlags {n : Nat} (op : AluOp) (l b : Bits n) (f : Flags) (af : Bool) : Flags :=
  match op with
  | .add => addFlags l b (l + b) f
  | .sub => subFlags l b (l - b) f
  | .and | .or | .xor => { resultFlags (op.apply l b) f with cf := false, of := false, af }

theorem Computes.alu (op : AluOp) (w : Size) (g : Gpr) (b : RegImm w)
    (k : let l := lowBitsOf w a.gpr g
         let v := operand a.gpr b
         ∀ af, Q { a.set g (writeback w (a.gpr.get g) (op.apply l v)) with
                   flags := aluFlags op l v a.flags af } x.mem) :
    s.Computes (.arithmetic (.alu op w (.inPlace (.reg (.low g) (source b))) .set)) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done (readSource b) ?_)))
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k false⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩

theorem Sets.aluScalar (op : AluOp) (w : Size) (g : Gpr) (b : RegImm w) :
    Sets (.arithmetic (.alu op w (.inPlace (.reg (.low g) (source b))) .set)) g
      fun t => writeback w (t.get g) (op.apply (lowBitsOf w t g) (operand t b)) :=
  fun _ _ _ _ k => .alu op w g b fun _ => k _

theorem Sets.xor32 : Sets (User.alu .xor .b32 g g) g (fun _ => 0#64) := by
  have clear := Sets.aluScalar .xor .b32 g (.reg (.low g))
  simpa [AluOp.apply, writeback, operand, regValue, Bits.zext, User.alu, source] using clear

theorem Computes.setcc (c : Cond)
    (k : Q (a.set g (Bits.splice (a.gpr.get g) 0 (Bits.ofBool 8 (c.holds a.flags)))) x.mem) :
    s.Computes (.bitOps (.setcc c (.reg (.low g)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.bswap (sz : Size32Up)
    (k : Q (a.set g (Bits.zext 64 (reverseLanes 8 (lowBitsOf sz.size a.gpr g)))) x.mem) :
    s.Computes (.move (.bswap sz.embed g)) a x Q := by
  rintro r _ rfl
  cases sz <;> exact ⟨rfl, _, rfl, k⟩

theorem Computes.cmovcc (c : Cond) (sz : Size16Up)
    (k : Q (a.set g (writeback sz.size (a.gpr.get g)
        (lowBitsOf sz.size a.gpr (if c.holds a.flags then src else g)))) x.mem) :
    s.Computes (.move (.cmovcc c sz (.inPlace g) (.reg (.low src)))) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  change Q ((intRegs r.user).set _ (writeback _ _
    (lowBitsOf _ _ (if c.holds r.flags then src else g)))) _ at k
  cases h : c.holds r.flags <;> rw [h] at k
  · refine ⟨trivial, fun skip _ => ?_⟩
    cases skip <;> exact ⟨rfl, _, rfl, k⟩
  · exact ⟨rfl, _, rfl, k⟩

/-! ## Masked shifts and rotates -/

def shiftAmount (w : Size) (t : Table Gpr U64) (count : ShiftCount) : Nat :=
  let v := match count with
    | .cl => lowBitsOf .b8 t .rcx
    | .imm n => n
  Bits.field v 0 (countBits w)

private theorem Runs.changeFlags {change : FlagChange} {P}
    (k : ∀ f, P () { r with flags := f } x) :
    s.Runs (FlagEffect.set.write change) r x P := by
  cases change
  · exact k _
  · exact .bind (.done rfl (.undefine fun _ => k _))

private theorem Runs.loose {op : ShiftOp} {n amount P} (k : ∀ b, P b r x) :
    s.Runs (op.loose n amount) r x P := by
  cases op
  case sar => exact ⟨trivial, fun _ _ => k _⟩
  all_goals exact k _

theorem Sets.shift (op : ShiftOp) (w : Size) (g : Gpr) (count : ShiftCount) :
    Sets (.shift (.shift op w (.inPlace (.reg (.low g))) count .set)) g fun t =>
      writeback w (t.get g) (op.apply (lowBitsOf w t g) (shiftAmount w t count)) := by
  rintro s a x Q k r _ rfl
  have mask : count.masked w s.env r = .ret (shiftAmount w r.gpr count, r) := by
    cases count <;> rfl
  refine .bind (.done rfl (.bind (.done mask ?_)))
  refine .bind (.done (when_done rfl) (.bind (.done rfl ?_)))
  exact .when (fun _ => .bind (.loose fun _ => .changeFlags fun _ => ⟨rfl, _, rfl, k _⟩))
    fun _ => ⟨rfl, _, rfl, k _⟩

/-! ## Bit scans and bit test -/

private theorem Runs.choiceBool {d P} (k : ∀ b, P b r x) :
    s.Runs (Sem.shows d) r x P := ⟨trivial, fun _ _ => k _⟩

/-- Preserve a flag projection across both the chip-specific and free
choices of the unspecified bits. -/
theorem Runs.undefineKeeping {u n operands flags P} (get : Flags → Bool)
    (keep : ∀ d ∈ flags, ∀ (f : Flags) b, get (f.set b d) = get f)
    (k : ∀ f, get f = get r.flags → P () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands flags) r x P := by
  refine .bind (.choiceBool fun free => ?_)
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons d ds ih =>
      exact ih (r := { r with flags := r.flags.set (own.get d) d })
        (fun _ h => keep _ (.tail _ h)) fun f eq => k f (eq.trans (keep d (.head _) _ _))
  · show s.Runs (Sem.forM _ flags) r x P
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons d ds ih =>
      refine ⟨trivial, fun b _ => ?_⟩
      exact ih (r := { r with flags := r.flags.set _ d })
        (fun _ h => keep _ (.tail _ h)) fun f eq => k f (eq.trans (keep d (.head _) _ _))

private theorem Runs.scanFlags {u n} {v : Bits n} {P}
    (k : ∀ f : Flags, f.zf = (v.toNat == 0) → P () { r with flags := f } x) :
    s.Runs (setScanFlags u v) r x P := by
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  split
  · exact .undefineKeeping Flags.zf (by simp [Flags.set]) k
  · refine .bind (.choiceBool fun _ => .when (fun _ => ?_) (fun _ => k _ rfl))
    exact .bind (.done rfl (.undefineKeeping Flags.zf (by simp [Flags.set]) k))

/-- BSF/BSR are reached only on the nonzero arm of the encoder's countZeros. -/
theorem Computes.scan (start : Half) (sz : Size16Up) (g src : Gpr)
    (nonzero : (lowBitsOf sz.size a.gpr src).toNat ≠ 0)
    (k : ∀ f : Flags, f.zf = false → Q { a.set g (writeback sz.size (a.gpr.get g)
      (Bits.ofNat sz.bits (start.firstSet (lowBitsOf sz.size a.gpr src)))) with flags := f } x.mem) :
    s.Computes (.bitOps (.scan start sz g (.reg (.low src)))) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  refine .bind (.done rfl ?_)
  split
  · exact False.elim (nonzero (eq_of_beq (by assumption)))
  · exact .done rfl (.scanFlags fun _ eq =>
      ⟨rfl, _, rfl, k _ (eq.trans (beq_eq_false_iff_ne.mpr nonzero))⟩)

def bitIndex (t : Table Gpr U64) (b : RegImm w) : U64 :=
  match b with
  | .imm v => Bits.ofNat 64 (v.toNat % w.bits)
  | .reg v => Bits.sext 64 (regValue t v)

private theorem Runs.bitFlags {bit P}
    (k : ∀ f : Flags, f.cf = bit → P () { r with flags := f } x) :
    s.Runs (setBitTestFlags bit) r x P := by
  refine .bind (.done rfl (.bind ?_))
  refine .undefineKeeping Flags.cf (by simp [Flags.set]) fun _ eq => ?_
  exact .bind (.choiceBool fun _ => .when
    (fun _ => ⟨trivial, fun _ _ => k _ eq⟩) (fun _ => k _ eq))

theorem Computes.bt (sz : Size16Up) (g : Gpr) (b : RegImm sz.size)
    (k : ∀ f, f.cf = (lowBitsOf sz.size a.gpr g).bit ((bitIndex a.gpr b).toNat % sz.bits) →
      Q { a with flags := f } x.mem) :
    s.Computes (.bitOps (.bt sz (.reg (.low g)) b)) a x Q := by
  rintro r _ rfl
  have read : bitOffset b s.env r = .ret (bitIndex r.gpr b, r) := by
    cases b with
    | imm => rfl
    | reg b => cases sz <;> cases b <;> rfl
  exact .bind (.done rfl (.bind (.done read (.bind (.done rfl
    (.bitFlags fun _ eq => ⟨rfl, _, rfl, k _ eq⟩))))))

/-! ## RIP-relative data

Use the demo's aligned slot rules. Over a lower-half span DS and SS
perform exactly the same translation under Ordinary. -/
theorem Runs.locateData {la : U64} {size kind P} (o : Ordinary s.config r)
    (span : Span la size) (k : s.Runs (Sem.locate .ss la size kind) r x P) :
    s.Runs (Sem.locate .ds la size kind) r x P := by
  have ds : Sem.locate .ds la size kind s.env r = Sem.locatePages la size kind s.env r :=
    bind_done (o.linearAligned (.flat rfl span) span) rfl
  have ss : Sem.locate .ss la size kind s.env r = Sem.locatePages la size kind s.env r :=
    bind_done (o.linearAligned (.flat rfl span) span) rfl
  rwa [Runs, ds, ← ss]

section
variable {d la : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (addr : a.rip + d = la) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
include plain restarts addr aligned low

theorem Computes.loadRip {v : U64}
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.set g v) x.mem) :
    s.Computes (.move (.mov .b64 (.reg (.low g) (.mem ⟨.ds, .rip, d, .b64⟩)))) a x Q := by
  rintro r o rfl
  subst la
  refine .bind (.done rfl (.bind (.bind (.bind (.done rfl ?_)))))
  refine .locateData (la := (intRegs r.user).rip + d) (size := 8) o ⟨by omega, by decide⟩ ?_
  exact .loadSlot plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

theorem Computes.storeRip {old}
    (held : PointsTo s.space s.footprint x.mem .write la.toNat old) (size : old.length = 8)
    (k : Q a (s.space.store x.mem la.toNat (a.gpr.get g).toBytes)) :
    s.Computes (.move (.mov .b64 (.mem ⟨.ds, .rip, d, .b64⟩ (.reg (.low g))))) a x Q := by
  rintro r o rfl
  subst la
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl ?_))))))
  refine .locateData (la := (intRegs r.user).rip + d) (size := 8) o ⟨by omega, by decide⟩ ?_
  exact .storeSlot plain restarts aligned low o held size ⟨rfl, _, rfl, k⟩

end
end X86.User.WpEnv
