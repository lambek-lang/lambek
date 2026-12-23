import LambekX86Proof.RuntimeAlign

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

private theorem carry (x y : U64) (f : Flags) :
    (addFlags x y (x+y) f).cf = decide (2^64 ≤ x.toNat + y.toNat) := by
  change BitVec.msb ((x &&& y) ||| ((x ||| y) &&& ~~~(x+y))) = _
  rw [BitVec.msb_or, BitVec.msb_and, BitVec.msb_and, BitVec.msb_or, BitVec.msb_not]
  by_cases over : 2^64 ≤ x.toNat + y.toNat
  · rw [decide_eq_true over]
    simp only [BitVec.msb_eq_decide, BitVec.toNat_add, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bits.toNat] at *
    omega
  · rw [decide_eq_false over]
    simp only [BitVec.msb_eq_decide, BitVec.toNat_add, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bits.toNat] at *
    omega

def RequestOK (size align : U64) : Prop :=
  size ≠ 0#64 ∧ align.toNat.IsPowerOfTwo ∧ size.toNat + 16 + align.toNat < 2 ^ 64

variable {size align : U64}

private theorem checkLength (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 346 (allocAligned.drop 7) = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 346) (arg : a.gpr.get .rdi = size)
    (al : a.gpr.get .rsi = align) (low : (pc view imgBase 423).toNat < 2^47)
    (nz : size ≠ 0#64) (power : align.toNat.IsPowerOfTwo)
    (bad : ∀ b : IntRegs, b.rip = pc view imgBase 423 → b.gpr.get .rsp = a.gpr.get .rsp →
      ¬ RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v)
    (ok : ∀ b : IntRegs, b.rip = pc view imgBase 357 → b.gpr.get .rsp = a.gpr.get .rsp →
      b.gpr.get .rdi = size + 16#64 + align → b.gpr.get .rsi = align →
      RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v) :
    Block h.config f W goal Q a v := by
  obtain ⟨header, more⟩ := checkScript_cons.mp bytes
  obtain ⟨overH, more⟩ := checkScript_cons.mp more
  obtain ⟨pad, more⟩ := checkScript_cons.mp more
  obtain ⟨overP, more⟩ := checkScript_cons.mp more
  have targetLow (x d : Nat) (eq : x+d=423) :
      (pc view imgBase x + Bits.ofNat 64 d).toNat < 2^47 := by rw [pc_add, eq]; exact low
  have c1 := carry (a.gpr.get .rdi) 16#64 a.flags
  refine .compute (header.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .alu .add .b64 .rdi (.imm 16) fun _ =>
    .compute (overH.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf c1 (targetLow 352 71 rfl) (fun eq => bad _ (pc_add _ _ 352 71) rfl ?_
      (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) fun no => ?_
  · intro good
    have := good.2.2
    have h := of_decide_eq_true eq
    rw [arg] at h
    change 2^64 ≤ size.toNat + 16 at h
    exact Nat.not_le.mpr this (Nat.le_trans h (Nat.le_add_right _ _))
  have sum : (a.gpr.get .rdi + 16#64).toNat = size.toNat + 16 := by
    have lt := of_decide_eq_false no
    rw [arg] at lt ⊢
    rw [Bits.toNat, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge lt)
  have c2 := carry (a.gpr.get .rdi + 16#64) (a.gpr.get .rsi)
    (addFlags (a.gpr.get .rdi) 16#64 (a.gpr.get .rdi + 16#64) a.flags)
  have c2 := c2.trans (show decide (2^64 ≤ (a.gpr.get .rdi + 16#64).toNat + (a.gpr.get .rsi).toNat) = decide (2^64 ≤ size.toNat + 16 + align.toNat) by rw [sum, al])
  refine .compute (pad.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .alu .add .b64 .rdi (.reg (.low .rsi)) fun _ =>
    .compute (overP.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf c2 (targetLow 357 66 rfl) (fun eq => bad _ (pc_add _ _ 357 66) rfl
      (fun good => Nat.not_le.mpr good.2.2 (of_decide_eq_true eq))
      (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) fun no => ?_
  have val : a.gpr.get .rdi + 16#64 + a.gpr.get .rsi = size + 16#64 + align := by rw [arg, al]
  exact ok _ rfl rfl val al ⟨nz, power, Nat.lt_of_not_ge (of_decide_eq_false no)⟩
    (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)

private theorem maskTest (ready : ReadyHost e h A launch W) (code : Code view imgBase f v)
    (test : At view 341 3 (testR .b64 .rax .rsi)) (rip : a.rip = pc view imgBase 341)
    (value : a.gpr.get .rax = align + -1#64) (al : a.gpr.get .rsi = align)
    (k : ∀ flags : Flags, flags.zf = ((align + -1#64) &&& align == 0#64) →
      Block h.config f W goal Q {a with rip := pc view imgBase 344, flags} v) :
    Block h.config f W goal Q a v := by
  refine .compute (test.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .test .b64 .rax (.reg (.low .rsi)) fun f3 z _ _ _ => k f3 ?_
  change f3.zf = (a.gpr.get .rax &&& a.gpr.get .rsi == 0#64) at z
  rw [value, al] at z
  exact z

private theorem checkMask (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 337 (allocAligned.drop 4) = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 337) (arg : a.gpr.get .rdi = size)
    (al : a.gpr.get .rsi = align) (low : (pc view imgBase 423).toNat < 2^47)
    (nz : size ≠ 0#64) (nonzero : align ≠ 0#64)
    (bad : ∀ b : IntRegs, b.rip = pc view imgBase 423 → b.gpr.get .rsp = a.gpr.get .rsp →
      ¬ RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v)
    (ok : ∀ b : IntRegs, b.rip = pc view imgBase 357 → b.gpr.get .rsp = a.gpr.get .rsp →
      b.gpr.get .rdi = size + 16#64 + align → b.gpr.get .rsi = align →
      RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v) :
    Block h.config f W goal Q a v := by
  simp only [allocAligned, List.drop_succ_cons, List.drop_zero] at bytes
  obtain ⟨lea, more⟩ := checkScript_cons.mp bytes
  obtain ⟨testMask, more⟩ := checkScript_cons.mp more
  obtain ⟨mask, more⟩ := checkScript_cons.mp more
  have targetLow (x d : Nat) (eq : x+d=423) :
      (pc view imgBase x + Bits.ofNat 64 d).toNat < 2^47 := by rw [pc_add, eq]; exact low
  refine .compute (lea.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .leaBase (maskTest ready code testMask rfl (congrArg (· + -1#64) al) al fun f3 z => ?_)
  refine .compute (mask.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf (congrArg Bool.not z) (targetLow 346 77 rfl) (fun ne => bad _ (pc_add _ _ 346 77)
      rfl (fun good => (beq_eq_false_iff_ne.mp ((Bool.not_eq_true' _).mp ne))
        ((validAlign align).mpr good.2.1).2)
      (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) fun pow => ?_
  have power := (validAlign align).mp ⟨nonzero, beq_iff_eq.mp ((Bool.not_eq_false' _).mp pow)⟩
  exact checkLength (a := {a.set .rax (a.gpr.get .rsi + -1#64) with
    rip := pc view imgBase 346, flags := f3}) ready more code rfl arg al low nz power
      (fun b r s no keep => bad b r s no (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) keep))
      (fun b r s d l yes keep => ok b r s d l yes (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) keep))

theorem validateRequest (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 327 allocAligned = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 327) (arg : a.gpr.get .rdi = size)
    (al : a.gpr.get .rsi = align) (low : (pc view imgBase 423).toNat < 2^47)
    (bad : ∀ b : IntRegs, b.rip = pc view imgBase 423 → b.gpr.get .rsp = a.gpr.get .rsp →
      ¬ RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v)
    (ok : ∀ b : IntRegs, b.rip = pc view imgBase 357 → b.gpr.get .rsp = a.gpr.get .rsp →
      b.gpr.get .rdi = size + 16#64 + align → b.gpr.get .rsi = align →
      RequestOK size align → PreservesCallee a b → Block h.config f W goal Q b v) :
    Block h.config f W goal Q a v := by
  obtain ⟨testN, more⟩ := checkScript_cons.mp bytes
  obtain ⟨empty, more⟩ := checkScript_cons.mp more
  obtain ⟨testA, more⟩ := checkScript_cons.mp more
  obtain ⟨zero, more⟩ := checkScript_cons.mp more
  have targetLow (x d : Nat) (eq : x+d=423) :
      (pc view imgBase x + Bits.ofNat 64 d).toNat < 2^47 := by rw [pc_add, eq]; exact low
  refine .compute (testN.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .test .b64 .rdi (.reg (.low .rdi)) fun f1 z _ _ _ => ?_
  change f1.zf = (a.gpr.get .rdi &&& a.gpr.get .rdi == 0#64) at z
  rw [BitVec.and_self, arg] at z
  refine .compute (empty.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf z (targetLow 332 91 rfl) (fun eq => bad _ (pc_add _ _ 332 91) rfl
      (fun good => good.1 (beq_iff_eq.mp eq)) (.refl _)) fun nz => ?_
  refine .compute (testA.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .test .b64 .rsi (.reg (.low .rsi)) fun f2 z _ _ _ => ?_
  change f2.zf = (a.gpr.get .rsi &&& a.gpr.get .rsi == 0#64) at z
  rw [BitVec.and_self, al] at z
  refine .compute (zero.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf z (targetLow 337 86 rfl) (fun eq => bad _ (pc_add _ _ 337 86) rfl
      (fun good => ((validAlign align).mpr good.2.1).1 (beq_iff_eq.mp eq))
      (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) fun nonzero => ?_
  exact checkMask ready more code rfl arg al low (beq_eq_false_iff_ne.mp nz)
    (beq_eq_false_iff_ne.mp nonzero) bad ok

end LambekX86Proof.RuntimeWP
