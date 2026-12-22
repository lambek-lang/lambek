import LambekX86Proof.ValFlatTemplatesAluStack

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (push pop copy extend mov tmp)

def mask : IntWidth → LambekBackend.X86.Code
  | .u8 => [.imm .band .rcx 7] | .u16 => [.imm .band .rcx 15] | _ => []

def masked (w : IntWidth) (v : U64) :=
  match w with
  | .u8 => v &&& 7#64 | .u16 => v &&& 15#64 | _ => v

theorem Effect.mask (t : FileRegs) (w : IntWidth) :
    Effect (atoms (Alu.mask w)) t (t.set .rcx (masked w (t.get .rcx))) := by
  cases w with
  | u8 | u16 =>
    rw [Alu.mask]
    apply Effect.atom rfl
    intro _
    exact Effect.sets (fun _ => rfl) (.aluScalar .and .b64 _ (.imm _)) rfl
  | u32 | u64 => simp only [masked,set_same]; exact Effect.nil

theorem cl_amount (t : FileRegs) (w : IntWidth) (y : U64)
    (count : t.get .rcx = masked w y) :
    WpEnv.shiftAmount (width w) t .cl = y.toNat % w.bitWidth := by
  have eq7 : (y &&& 7#64).toNat = y.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod y.toNat 3
  have eq15 : (y &&& 15#64).toNat = y.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod y.toNat 4
  cases w <;> simp only [WpEnv.shiftAmount,WpEnv.lowBitsOf,Bits.field,Bits.toNat,Bits.slice,
    Bits.zext,width,Insn.countBits,BitVec.ushiftRight_zero,BitVec.toNat_setWidth,
    count,masked,eq7,eq15,IntWidth.bitWidth,IntWidth.byteWidth,Size.bits] <;> omega

def clRaw (op : ShiftImmOp) (w : IntWidth) (x y : U64) :=
  WpEnv.writeback (width w) x ((modelShift op).apply (x.setWidth (width w).bits)
    (y.toNat % w.bitWidth))

theorem cl_clip (op : ShiftImmOp) (w : IntWidth) (x y : U64) :
    clip w (clRaw op w x y) = bin (shiftOp op) w x y := by
  rw [bin_shift]
  unfold clip clRaw WpEnv.writeback shifted
  cases w with
  | u8 | u16 =>
    simp only [width,Size.bits,IntWidth.bitWidth,IntWidth.byteWidth,Nat.reduceMul,
      show (8 <ᵇ 32) = true by decide,show (16 <ᵇ 32) = true by decide,↓reduceIte]
    rw [clip_splice (by decide)]
  | u64 => rfl
  | u32 =>
    simp only [width,Size.bits,IntWidth.bitWidth,IntWidth.byteWidth,Nat.reduceMul,
      show (32 <ᵇ 32) = false by decide,Bool.false_eq_true,↓reduceIte,Bits.zext]
    congr 1
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

theorem Effect.shiftCL (op : ShiftImmOp) (w : IntWidth) (d : X86Reg) (t : FileRegs)
    (y : U64) (count : t.get .rcx = masked w y) :
    Effect (atoms [.shift op w d]) t
      (t.set (reg d) (clRaw op w (t.get (reg d)) y)) := by
  apply Effect.atom rfl
  intro _
  refine Effect.sets (fun _ => rfl) (.shift (modelShift op) (width w) (reg d) .cl) ?_
  rw [cl_amount _ _ _ count]; rfl

theorem Effect.shiftWork (op : ShiftImmOp) (w : IntWidth) (d s : X86Reg)
    (ne : d ≠ .rcx) (t : FileRegs) :
    Effect (atoms (LambekBackend.X86.copy .rcx s ++ Alu.mask w ++ [.shift op w d])) t
      ((t.set .rcx (masked w (t.get (reg s)))).set (reg d)
        (clRaw op w (t.get (reg d)) (t.get (reg s)))) := by
  have a := (Effect.copy t .rcx s).atomsAppend (Effect.mask _ w)
  change Effect _ t (((t.set .rcx _).set .rcx (masked w ((t.set .rcx _).get .rcx)))) at a
  rw [Table.get_set_self,set_twice] at a
  have b := a.atomsAppend (Effect.shiftCL op w d _ (t.get (reg s)) (Table.get_set_self ..))
  rw [Table.get_set',ite_eq_right (show reg d ≠ Gpr.rcx from mt (reg_inj (y := .rcx)).mp ne)] at b
  exact b

theorem Effect.shiftToCx (op : ShiftImmOp) (w : IntWidth) (s : X86Reg)
    (ne : s ≠ .r11) (t : FileRegs) :
    Effect (atoms (LambekBackend.X86.shift op w .rcx s)) t
      ((t.set .r11 (clRaw op w (t.get .rcx) (t.get (reg s)))).set .rcx
        (bin (shiftOp op) w (t.get .rcx) (t.get (reg s)))) := by
  have m : Effect (atoms [LambekBackend.X86.mov tmp .rcx]) t (t.set (reg .r11) (t.get .rcx)) :=
    fun f => (Run.mov t .r11 .rcx f).weaken fun _ _ => trivial
  have a := (m.atomsAppend (Effect.shiftWork op w .r11 s (by decide) _)).atomsAppend
    (Effect.extend w _ .rcx .r11)
  rw [read_other ne,Table.get_set_self,Table.get_set_self,cl_clip] at a
  have norm (x y z b : U64) :
      (((t.set .r11 x).set .rcx y).set .r11 z).set .rcx b = (t.set .r11 z).set .rcx b := by
    apply Table.ext; intro g
    by_cases h : g = .rcx <;> by_cases k : g = .r11 <;> simp [Table.get_set',h,k] <;> contradiction
  change Effect _ _ ((((t.set .r11 _).set .rcx _).set .r11 _).set .rcx _) at a
  rw [norm] at a
  simp only [LambekBackend.X86.shift,tmp,x86ScratchGpr,ne,↓reduceIte,List.append_assoc]
  simp only [List.append_assoc] at a
  cases w <;> exact a

theorem Saves.shiftSaved (op : ShiftImmOp) (w : IntWidth) (d s : X86Reg)
    (ne : d ≠ .rcx) (hd : d ≠ .rsp) (hs : s ≠ .rsp) (t : FileRegs) :
    Saves 8 (atoms ([push .rcx] ++ (copy .rcx s ++ mask w ++ [.shift op w d]) ++
      [pop .rcx] ++ extend w d d)) t
      (t.set (reg d) (bin (shiftOp op) w (t.get (reg d)) (t.get (reg s)))) := by
  let val := clRaw op w (t.get (reg d)) (t.get (reg s))
  have dr : reg d ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp hd
  have dc : reg d ≠ Gpr.rcx := mt (reg_inj (y := .rcx)).mp ne
  have mid : Saves (0+8) (atoms ([push .rcx] ++ (copy .rcx s ++ mask w ++ [.shift op w d]) ++
      [pop .rcx])) t (t.set (reg d) val) := by
    apply Saves.wrap
    · rw [Table.get_set',ite_eq_right (Ne.symm dr)]
    · exact read_other (Ne.symm ne) _ _
    intro p
    have a := Effect.shiftWork op w d s ne (t.set .rsp p)
    simp only [Table.get_set',ite_eq_right dr,ite_eq_right (show reg s ≠ Gpr.rsp from mt (reg_inj (y := .rsp)).mp hs)] at a
    refine ⟨_,a.saves,?_,?_⟩
    · simp [Table.get_set',Ne.symm dr]
    intro g nr nc
    change g ≠ Gpr.rcx at nc
    simp [Table.get_set',nr,nc,val]
  have result := mid.post (Effect.extend w _ d d)
  rw [Table.get_set_self,set_twice] at result
  unfold val at result
  rw [cl_clip] at result
  rw [atoms_append]; exact result

theorem Saves.shiftOther (op : ShiftImmOp) (w : IntWidth) (d s : X86Reg)
    (ne : d ≠ .rcx) (hd : d ≠ .rsp) (hs : s ≠ .rsp) (t : FileRegs) :
    Saves 8 (atoms (LambekBackend.X86.shift op w d s)) t
      (t.set (reg d) (bin (shiftOp op) w (t.get (reg d)) (t.get (reg s)))) := by
  simp only [LambekBackend.X86.shift,ne,hd,hs,LambekBackend.X86.readReg,
    false_and,↓reduceIte,show copy d d = [] by simp [LambekBackend.X86.copy],List.append_nil]
  by_cases sc : s = .rcx
  · subst s
    cases w with
    | u8 => exact Saves.shiftSaved op .u8 d .rcx ne hd hs t
    | u16 => exact Saves.shiftSaved op .u16 d .rcx ne hd hs t
    | u32 =>
      have a := (Effect.shiftCL op .u32 d t (t.get .rcx) rfl).atomsAppend (Effect.extend .u32 _ d d)
      rw [Table.get_set_self,set_twice,cl_clip] at a
      exact a.saves
    | u64 =>
      have a := (Effect.shiftCL op .u64 d t (t.get .rcx) rfl).atomsAppend (Effect.extend .u64 _ d d)
      rw [Table.get_set_self,set_twice,cl_clip] at a
      exact a.saves
  have a := Saves.shiftSaved op w d s ne hd hs t
  simp only [sc,decide_false,Bool.false_and,Bool.not_false,↓reduceIte,List.append_assoc]
  simp only [List.append_assoc] at a
  cases w <;> exact a

end LambekX86Proof.Flat.Alu
