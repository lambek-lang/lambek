import LambekX86Proof.ValFlatAnchoredPairs
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Lift the balanced templates to Linux stack accesses. The register
effects and arithmetic facts are the ones proved by Flat.Alu. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom push pop copy extend mov tmp)

def Writes (xs : Option Template) (t : FileRegs) (d : X86Reg) (value : U64) :=
  ∃ u : FileRegs, Saves headroom xs t u ∧ u.get (reg d) = value ∧
    Framed t u [reg d,.r10,.r11]

variable {xs : Option Template} {t u : FileRegs} {d x y : X86Reg} {value : U64}

theorem Writes.exact (run : Saves headroom xs t (t.set (reg d) value)) : Writes xs t d value := by
  refine ⟨_,run,Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  rw [Table.get_set',ite_eq_right h.1]

theorem Writes.ofEffect (run : Effect xs t (t.set (reg d) value)) : Writes xs t d value :=
  Writes.exact (effect run)

theorem Writes.pre {a b : NativeLower.Code}
    (first : Effect (native a) t u) (last : Writes (native b) u d value)
    (keep : Framed t u [reg d,.r10,.r11]) (hd : d ≠ .rsp) :
    Writes (native (a ++ b)) t d value := by
  obtain ⟨z,run,get,frame⟩ := last
  rw [native_append]
  exact ⟨z,Saves.pre first run (keep .rsp (by
    simp [Ne.symm (show reg d ≠ Gpr.rsp from mt (reg_inj (y := .rsp)).mp hd)])),
    get,fun g n => (frame g n).trans (keep g n)⟩

theorem Saves.aluShift (op : ShiftImmOp) (w : IntWidth) (t : FileRegs) (d s : X86Reg)
    (hd : d ≠ .rsp) (hs : s ≠ .rsp) (free : s ≠ .r11) :
    Writes (native [.x (.alu (shiftOp op) w d s)]) t d
      (bin (shiftOp op) w (t.get (reg d)) (t.get (reg s))) := by
  have eq : LambekBackend.X86.lower none (.alu (shiftOp op) w d s) =
      LambekBackend.X86.plain (LambekBackend.X86.shift op w d s) := by cases op <;> rfl
  by_cases ne : d = .rcx
  · subst d
    refine ⟨_,effect ((Effect.shiftToCx op w s free t).plain eq),Table.get_set_self ..,?_⟩
    intro g h
    simp only [show reg .rcx = Gpr.rcx by rfl,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at h
    simp [Table.get_set',h.1,h.2.2]
  exact Writes.exact (((Saves.shiftOther op w d s ne hd hs t).plain eq).weaken (by decide))

theorem aluReg (op : AluOp) (w : IntWidth) (t : FileRegs) (d s : X86Reg)
    (hd : d ≠ .rsp) (hs : s ≠ .rsp) (free : s ≠ .r11) :
    Writes (native [.x (.alu op w d s)]) t d
      (bin op w (t.get (reg d)) (t.get (reg s))) := by
  cases op with
  | add => exact Writes.ofEffect ((Effect.basic .add w t d s).plain rfl)
  | sub => exact Writes.ofEffect ((Effect.basic .sub w t d s).plain rfl)
  | and => exact Writes.ofEffect ((Effect.basic .and w t d s).plain rfl)
  | or => exact Writes.ofEffect ((Effect.basic .or w t d s).plain rfl)
  | xor => exact Writes.ofEffect ((Effect.basic .xor w t d s).plain rfl)
  | mul => exact Writes.ofEffect ((Effect.mul w t d s).plain rfl)
  | eq => exact Writes.ofEffect ((Effect.compare .eq (by decide) w t d s).plain rfl)
  | lt => exact Writes.ofEffect ((Effect.compare .lt (by decide) w t d s).plain rfl)
  | le => exact Writes.ofEffect ((Effect.compare .le (by decide) w t d s).plain rfl)
  | slt => exact Writes.ofEffect ((Effect.compare .slt (by decide) w t d s).plain rfl)
  | sle => exact Writes.ofEffect ((Effect.compare .sle (by decide) w t d s).plain rfl)
  | shl => exact Saves.aluShift .shl w t d s hd hs free
  | shr => exact Saves.aluShift .shr w t d s hd hs free
  | sar => exact Saves.aluShift .sar w t d s hd hs free
  | rol => exact Saves.aluShift .rol w t d s hd hs free
  | ror => exact Saves.aluShift .ror w t d s hd hs free
  | umulhi => exact Writes.exact (((Saves.high false w d s hd hs t).weaken (by decide)).plain rfl)
  | smulhi => exact Writes.exact (((Saves.high true w d s hd hs t).weaken (by decide)).plain rfl)

theorem Writes.xalu (op : AluOp) (w : IntWidth) (t : FileRegs) (hd : Usable d) (hx : Usable x)
    (hy : y ≠ .rsp) (fy : y ≠ .r11) :
    Writes (native (NativeLower.xalu op w d x y)) t d
      (bin op w (t.get (reg x)) (t.get (reg y))) := by
  unfold NativeLower.xalu
  split
  · rename_i h; cases eq_of_beq h
    exact aluReg op w t d y hd.1 hy fy
  split
  · rename_i h
    obtain ⟨e,good⟩ := Bool.and_eq_true_iff.mp h
    cases eq_of_beq e
    rw [commutative good]
    exact aluReg op w t d x hd.1 hx.1 hx.2.2
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    cases eq_of_beq a; cases eq_of_beq b
    rw [bin,evalAdd]
    exact Writes.ofEffect (Effect.sib1 t d x y)
  split
  · rename_i ne
    have a := aluReg op w (t.set (reg d) (t.get (reg x))) d y hd.1 hy fy
    rw [Table.get_set_self, read_other (Ne.symm (bne_iff_ne.mp ne))] at a
    refine Writes.pre (Effect.mov t d x) a ?_ hd.1
    intro g h; simp at h; rw [Table.get_set',ite_eq_right h.1]
  rename_i h
  have eq : d = y := by simpa using h
  subst y
  obtain ⟨u,run,get,frame⟩ := aluReg op w (t.set (reg .r10) (t.get (reg x))) .r10 d
    (by decide) hd.1 hd.2.2
  rw [Table.get_set_self,read_other hd.2.1] at get
  have a := (Saves.pre (Effect.mov t .r10 x) run (read_other (by decide : X86Reg.rsp ≠ .r10) _ _)).post
    (Effect.mov u d .r10)
  rw [get] at a
  change Writes (native (([.x (.movReg .r10 x)] ++ [.x (.alu op w .r10 d)]) ++
    [.x (.movReg d .r10)])) _ _ _
  rw [native_append,native_append]
  refine ⟨_,a,Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  rw [Table.get_set',ite_eq_right h.1,frame g (by simp [show reg .r10 = Gpr.r10 by rfl,h])]
  simp [Table.get_set',show reg .r10 = Gpr.r10 by rfl,h]

theorem Writes.immediate {w : IntWidth} {op : AluOp} {n : Int}
    {ctx : NativeLower.Ctx} {a b : MVReg} {code : NativeLower.Code}
    (arch : ctx.arch = .x86_64) (src : ctx.reg a = .ok (.x86Gpr x))
    (dst : ctx.reg b true = .ok (.x86Gpr d)) (hd : Usable d) (hx : Usable x)
    (ok : NativeLower.simple ctx (.aluImm op w n a b) = .ok code) (t : FileRegs) :
    Writes (native code) t d (bin op w (t.get (reg x)) (w.trunc64 (mssaImm n)).toBitVec) := by
  let m := NativeLower.disp .x86_64 n % 2^w.bitWidth
  have bound : m < 2^w.bitWidth := Nat.mod_lt _ (Nat.two_pow_pos _)
  have cut : (w.trunc64 (mssaImm n)).toBitVec = BitVec.ofNat 64 m := by
    rw [← clip_word]
    apply BitVec.eq_of_toNat_eq
    rw [clip_low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)))]
    change NativeLower.disp .x86_64 n % 2^64 % 2^w.bitWidth = _
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (bits_le w))
  rw [cut]
  simp only [NativeLower.simple,arch,src,dst,bind,Except.bind,move_ok] at ok
  generalize he : NativeLower.disp .x86_64 n % 2^w.bitWidth = k at ok
  change m = k at he
  rw [he] at bound ⊢
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,ops⟩ := h
    cases Except.ok.inj ok
    change Writes _ _ _ (bin op .u64 _ 0#64)
    rw [bin_zero (by cases op <;> first | decide | contradiction),clip64]
    exact Writes.ofEffect (Effect.move t d x)
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    cases Except.ok.inj ok
    change Writes _ _ _ (bin .mul .u64 _ _)
    rw [bin_mul,clip64,show BitVec.ofNat 64 1 = 1#64 by rfl,BitVec.mul_one]
    exact Writes.ofEffect (Effect.move t d x)
  split at ok
  · rename_i code' found
    cases Except.ok.inj ok
    exact Writes.ofEffect (Effect.xaluImm t bound found)
  change Except.ok (NativeLower.literal (.x86Gpr .r10) k ++ NativeLower.xalu op w d x .r10) = Except.ok code at ok
  cases Except.ok.inj ok
  have last := Writes.xalu op w (t.set (reg .r10) (BitVec.ofNat 64 k)) hd hx
    (y := .r10) (by decide) (by decide)
  rw [Table.get_set_self,read_other hx.2.1] at last
  refine Writes.pre (Effect.literal t .r10 k) last ?_ hd.1
  intro g h
  simp at h
  simp [Table.get_set',show reg .r10 = Gpr.r10 by rfl,h]

theorem Writes.divide (r s : Bool) (d x y : X86Reg) (t : FileRegs)
    (hd : Usable d) (hx : Usable x) (hy : Usable y) (nz : t.get (reg y) ≠ 0#64) :
    Writes (native [.x (.divNz r s d x y)]) t d
      (evalDivNz .w64 r s ⟨t.get (reg x)⟩ ⟨t.get (reg y)⟩).toBitVec := by
  have nd : reg d ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hd.1
  have nx : reg x ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hx.1
  have ny : reg y ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hy.1
  have same : (finalDiv r s d x y t).get .rsp = t.get .rsp := by
    simp [finalDiv,Table.get_set',Ne.symm nd]
  have core (p : U64) : Effect (atoms (divBody r s d x y)) (t.set .rsp p)
      ((finalDiv r s d x y t).set .rsp p) := by
    have a := Effect.divBody r s d x y (t.set .rsp p) hx.2.2 (by simp [Table.get_set',ny,nz])
    simp only [finalDiv,Table.get_set',nx,ny,↓reduceIte,commute (by decide : Gpr.r11 ≠ .rsp),
      commute (by decide : Gpr.rax ≠ .rsp),commute (by decide : Gpr.rdx ≠ .rsp),commute nd] at a
    exact a
  have a := Saves.pair d core same
  have eq : LambekBackend.X86.divide r s d x y = pairCode d (divBody r s d x y) := by
    simp [LambekBackend.X86.divide,divBody,LambekBackend.X86.readReg,
      LambekBackend.X86.tmp,x86ScratchGpr,hd.1,hx.1,hy.1,hx.2.2,pairCode,List.append_assoc,
      show copy d d = [] by simp [copy]]
  let val := quotient r s (t.get (reg x)) (t.get (reg y))
  have out := restore_pair (t := t) (u := finalDiv r s d x y t)
    (target := (t.set .r11 (t.get (reg y))).set (reg d) val)
    (d := d) (by simp [finalDiv,Table.get_set_self,val]) (by
      intro g ng ga gb; simp [finalDiv,Table.get_set',ng,ga,gb])
    (fun h => (read_other (Ne.symm h) _ _).trans rfl)
    (fun h => (read_other (Ne.symm h) _ _).trans rfl)
  rw [out,← eq] at a
  rw [← div_eval]
  refine ⟨_,(a.plain rfl).weaken (by decide),Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1,h.2.2]

end LambekX86Proof.Flat.Stitch.ScratchAlu
