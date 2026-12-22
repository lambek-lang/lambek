import LambekX86Proof.ValFlatTemplatesAluCore

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {d x : X86Reg} {t : FileRegs} {f : Flags}

theorem reg_inj {x y : X86Reg} : reg x = reg y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem read_other {d x : X86Reg} (ne : x ≠ d) (t : FileRegs) (v : U64) :
    (t.set (reg d) v).get (reg x) = t.get (reg x) := by
  rw [Table.get_set',ite_eq_right (mt reg_inj.mp ne)]

def move (d x : X86Reg) : NativeLower.Code :=
  if d == x then [] else [.x (.movReg d x)]

theorem move_ok (d x : X86Reg) (w : SimdWidth) :
    NativeLower.mov (.x86Gpr d) (.x86Gpr x) w = .ok (move d x) := by
  simp [NativeLower.mov,move]
  split <;> rfl

theorem Run.mov (t : FileRegs) (d x : X86Reg) (f : Flags) :
    Run (atoms [LambekBackend.X86.mov d x]) t (t.set (reg d) (t.get (reg x))) f (· = f) :=
  Run.one (ins := movR .b64 (reg d) (reg x)) (n := (LambekBackend.X86.mov d x).bytes.length)
    (fun _ => rfl) fun k => .movScalar .b64 (reg d) (.reg (.low (reg x))) (k _ rfl)

theorem Run.move (t : FileRegs) (d x : X86Reg) (f : Flags) :
    Run (native (Alu.move d x)) t (t.set (reg d) (t.get (reg x))) f (· = f) := by
  unfold Alu.move
  split
  · rename_i h; cases eq_of_beq h
    rw [set_same]; exact Run.nil rfl
  · exact (Run.mov ..).plain rfl

theorem Effect.mov (t : FileRegs) (d x : X86Reg) :
    Effect (native [.x (.movReg d x)]) t (t.set (reg d) (t.get (reg x))) :=
  fun f => ((Run.mov t d x f).plain rfl).weaken fun _ _ => trivial

theorem Effect.move (t : FileRegs) (d x : X86Reg) :
    Effect (native (Alu.move d x)) t (t.set (reg d) (t.get (reg x))) :=
  fun f => (Run.move t d x f).weaken fun _ _ => trivial

theorem Effect.copy (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (LambekBackend.X86.copy d x)) t (t.set (reg d) (t.get (reg x))) := by
  unfold LambekBackend.X86.copy
  split
  · subst d; rw [set_same]; exact Effect.nil
  · exact fun f => (Run.mov t d x f).weaken fun _ _ => trivial

theorem Effect.literal (t : FileRegs) (d : X86Reg) (n : Nat) :
    Effect (native (NativeLower.literal (.x86Gpr d) n)) t
      (t.set (reg d) (BitVec.ofNat 64 n)) := by
  rw [NativeLower.literal]
  split
  · rename_i h; cases Nat.eq_of_beq_eq_true h
    exact Effect.extra (a := .xor32 d) rfl fun _ => Effect.sets (fun _ => rfl) .xor32 rfl
  split
  · rename_i h
    refine Effect.extra (a := .movImm32 d (UInt32.ofNat n)) rfl fun _ =>
      Effect.sets (fun _ => rfl) .movImm32 ?_
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,BitVec.toNat_ofNat]
  · exact Effect.plain (a := [.movabs d (UInt64.ofNat n)])
      (Effect.atom (a := .movabs d (UInt64.ofNat n)) rfl fun _ =>
        Effect.sets (fun _ => rfl) .movImm rfl) rfl

def clip (w : IntWidth) (v : U64) : U64 := (v.setWidth w.bitWidth).setWidth 64

theorem clip_word (w : IntWidth) (v : UInt64) :
    clip w v.toBitVec = (w.trunc64 v).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [clip,BitVec.toNat_setWidth]
  cases w <;> rfl

theorem clip64 (v : U64) : clip .u64 v = v := by
  change BitVec.setWidth 64 (BitVec.setWidth 64 v) = _
  rw [BitVec.setWidth_eq,BitVec.setWidth_eq]

theorem Effect.extend (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (LambekBackend.X86.extend w d x)) t
      (t.set (reg d) (clip w (t.get (reg x)))) := by
  cases w with
  | u64 => rw [clip64]; exact Effect.copy t d x
  | u32 => exact Effect.atom (a := .rr .mov .u32 d x) rfl fun _ =>
      Effect.sets (fun _ => rfl) .mov32 rfl
  | u8 | u16 =>
    rw [LambekBackend.X86.extend]
    apply Effect.atom rfl
    intro n f
    apply Run.one (fun _ => rfl)
    intro s m ip K k
    apply WpEnv.Computes.extend
    simp only [IntRegs.set,WpEnv.writeback,WpEnv.lowBitsOf,Insn.Sign.extend,Bits.zext,
      Size16Up.size,Size32Down.size,Size.bits,clip,IntWidth.bitWidth,IntWidth.byteWidth] at k ⊢
    simp only [Size16Up.bits, Size.bits, show (32 <ᵇ 32) = false by decide,
      Bool.false_eq_true,↓reduceIte]
    rw [BitVec.setWidth_setWidth (by decide)]
    exact k _ trivial

def post (w : IntWidth) (d : X86Reg) : NativeLower.Code :=
  if w == .u64 then [] else [.x (.unop (.trunc w) d d)]

theorem Effect.trunc (t : FileRegs) (w : IntWidth) (d x : X86Reg) :
    Effect (native [.x (.unop (.trunc w) d x)]) t
      (t.set (reg d) (clip w (t.get (reg x)))) := (Effect.extend w t d x).plain rfl

theorem Effect.post (t : FileRegs) (w : IntWidth) (d : X86Reg) :
    Effect (native (Alu.post w d)) t (t.set (reg d) (clip w (t.get (reg d)))) := by
  unfold Alu.post
  split
  · rename_i h; cases eq_of_beq h; rw [clip64,set_same]; exact Effect.nil
  · exact Effect.trunc t w d d

theorem Run.test (t : FileRegs) (b : X86Reg) (f : Flags) :
    Run (native [.x (.testReg b b)]) t t f (fun z => z.zf = (t.get (reg b) == 0#64)) := by
  apply Run.plain (a := [.rr .test .u64 b b]) _ rfl
  apply Run.one (ins := testR .b64 (reg b) (reg b))
    (n := (Atom.rr .test .u64 b b).bytes.length) (fun _ => rfl)
  intro s m ip K k
  apply WpEnv.Computes.test .b64 (reg b) (.reg (.low (reg b)))
  intro _ z hz _ _ _
  apply k z
  change z.zf = (t.get (reg b) &&& t.get (reg b) == 0#64) at hz
  rwa [BitVec.and_self] at hz

theorem Run.cmov (t : FileRegs) (d x : X86Reg) (cc : CondCode) (f : Flags) :
    Run (native [.xv (.cmov .u64 cc d x)]) t
      (t.set (reg d) (t.get (if (cond cc).holds f then reg x else reg d))) f (· = f) := by
  rw [native_single,template,Flat.extra]
  exact Run.one (ins := .move (.cmovcc (cond cc) .b64 (.inPlace (reg d)) (.reg (.low (reg x)))))
    (n := (encodeVecX86 (.cmov .u64 cc d x)).length)
    (fun _ => rfl) fun k => .cmovcc _ _ (k _ rfl)

/-- TEST reads the condition before any write, even if d aliases b. -/
theorem Effect.choose {w : IntWidth} {d b x y : X86Reg} {xs : NativeLower.Code}
    (ok : NativeLower.choose w (.x86Gpr d) (.x86Gpr b) (.x86Gpr x) (.x86Gpr y) = .ok xs)
    (t : FileRegs) :
    Effect (native xs) t (t.set (reg d)
      (clip w (if t.get (reg b) = 0#64 then t.get (reg y) else t.get (reg x)))) := by
  simp only [NativeLower.choose,move_ok] at ok
  split at ok
  · rename_i h; cases eq_of_beq h
    cases Except.ok.inj ok
    change Effect (native (([.x (.testReg b b)] ++ [.xv (.cmov .u64 .eq d y)]) ++ Alu.post w d)) _ _
    rw [native_append,native_append,show ∀ a b c, cat (cat a b) c = cat a (cat b c) by
      intro a b c; cases a <;> cases b <;> cases c <;> simp [cat]]
    intro fl
    refine (Run.test t b fl).seq fun z hz => (Run.cmov t d y .eq z).seq fun f _ => ?_
    have h := Effect.post (t.set (reg d) (t.get (if (cond .eq).holds z then reg y else reg d))) w d
    simp only [Table.get_set_self,set_twice,cond,Insn.Cond.holds,hz,beq_iff_eq,apply_ite t.get] at h ⊢
    exact h f
  · rename_i h
    have ne : x ≠ d := Ne.symm (mt beq_iff_eq.mpr h)
    cases Except.ok.inj ok
    change Effect (native ((([.x (.testReg b b)] ++ Alu.move d y) ++
      [.xv (.cmov .u64 .ne d x)]) ++ Alu.post w d)) _ _
    have assoc (a b c) : cat (cat a b) c = cat a (cat b c) := by
      cases a <;> cases b <;> cases c <;> simp [cat]
    rw [native_append,native_append,native_append,assoc,assoc]
    intro fl
    refine (Run.test t b fl).seq fun z hz => (Run.move t d y z).seq ?_
    intro z' eq; subst z'
    let u := t.set (reg d) (t.get (reg y))
    refine (Run.cmov u d x .ne z).seq fun f _ => ?_
    have r := Effect.post (u.set (reg d) (u.get (if (cond .ne).holds z then reg x else reg d))) w d
    by_cases zero : t.get (reg b) = 0#64 <;>
      simp [u,Table.get_set_self,set_twice,cond,Insn.Cond.holds,hz,zero,read_other ne] at r ⊢ <;> exact r f

end LambekX86Proof.Flat.Alu
