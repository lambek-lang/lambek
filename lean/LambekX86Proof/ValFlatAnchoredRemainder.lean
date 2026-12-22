import LambekX86Proof.ValFlatAnchoredCompare

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.X86 (copy)

theorem divide (free : Free r) (nz : t.get .r11 ≠ 0#64) :
    ScratchAlu.Saves headroom (native (p.map [.x (.divNz true false .r10 r .r11)])) t
      (t.set .r10 (t.get (reg r) % t.get .r11)) := by
  let body := finalDiv true false .r10 r .r11 t
  have nx : reg r ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp free.2.2
  have core (q : U64) : Effect (atoms (divBody true false .r10 r .r11)) (t.set .rsp q)
      (body.set .rsp q) := by
    have a := Effect.divBody true false .r10 r .r11 (t.set .rsp q) free.2.1 nz
    simp only [body,finalDiv,nx,Table.get_set',↓reduceIte,
      show reg .r11 = Gpr.r11 by rfl,show reg .r10 = Gpr.r10 by rfl,
      commute (by decide : Gpr.r11 ≠ .rsp),commute (by decide : Gpr.rax ≠ .rsp),
      commute (by decide : Gpr.rdx ≠ .rsp),commute (by decide : Gpr.r10 ≠ .rsp)] at a ⊢
    exact a
  have work := ScratchAlu.Saves.pair .r10 core rfl
  have eq : LambekBackend.X86.divide true false .r10 r .r11 =
      pairCode .r10 (divBody true false .r10 r .r11) := by
    cases r <;> first | rfl | exact False.elim (free.2.1 rfl) | exact False.elim (free.2.2 rfl)
  have out := restore_pair (t := t) (u := body)
    (target := t.set .r10 (t.get (reg r) % t.get .r11)) (d := .r10) rfl (by
      intro g ng ga gb
      change g ≠ Gpr.r10 at ng
      simp [body,finalDiv,show reg .r10 = Gpr.r10 by rfl,
        show reg .r11 = Gpr.r11 by rfl,set_same,Table.get_set',ng,ga,gb])
    (fun _ => rfl) (fun _ => rfl)
  rw [out,← eq] at work
  exact (work.plain (p := .divNz true false .r10 r .r11) rfl).weaken (by decide)

theorem zeroTest (x : X86Reg) (ne : x ≠ .r11) :
    Test p (immCmp x 0) t (fun f => f.zf = ((t.get (reg x)).toNat == 0)) := by
  apply (compareN p t x 0 ne).imp
  rintro _ ⟨_,rfl⟩
  rw [WpEnv.cmp_zf]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← BitVec.toNat_inj,beq_iff_eq]; rfl)

theorem divTest (free : Free r) (pos : 0 < n) (small : n < 2^64) :
    Test p (NativeLower.literal (.x86Gpr .r11) n ++ [.x (.divNz true false .r10 r .r11)] ++
      immCmp .r10 0) t (fun f => f.zf = ((t.get (reg r)).toNat % n == 0)) := by
  rw [List.append_assoc]
  apply purePre (literal p n t) (keep11 _)
  let u := t.set .r11 (BitVec.ofNat 64 n)
  have read : u.get (reg r) = t.get (reg r) := read_other free.2.1 _ _
  have den : BitVec.toNat (u.get .r11) = n := Nat.mod_eq_of_lt small
  have nz : u.get .r11 ≠ 0#64 := by
    intro eq
    rw [eq,BitVec.toNat_zero] at den
    omega
  apply savedTest (xs := [.x (.divNz true false .r10 r .r11)]) (divide free nz) (keep10 _)
  apply (zeroTest .r10 (by decide)).imp
  intro fl h
  change fl.zf = (BitVec.toNat (u.get (reg r) % u.get .r11) == 0) at h
  rwa [BitVec.toNat_umod,read,den] at h

theorem andTest (free : Free r) (small : n < 2^64) :
    Test p (NativeLower.literal (.x86Gpr .r11) n ++
      NativeLower.xalu .and .u64 .r10 r .r11 ++ immCmp .r10 0) t
      (fun f => f.zf = ((t.get (reg r)).toNat &&& n == 0)) := by
  have eq : NativeLower.xalu .and .u64 .r10 r .r11 =
      [.x (.movReg .r10 r)] ++ [NativeInstr.x (.alu .and .u64 .r10 .r11)] := by
    simp [NativeLower.xalu,Ne.symm free.1,NativeLower.intel]
  rw [eq,List.append_assoc,List.append_assoc]
  apply purePre (literal p n t) (keep11 _)
  let u := t.set .r11 (BitVec.ofNat 64 n)
  apply purePre (xs := [.x (.movReg .r10 r)]) (Effect.mov u .r10 r) (keep10 _)
  let z := u.set .r10 (u.get (reg r))
  have eff : Effect (native (p.map [.x (.alu .and .u64 .r10 .r11)])) z
      (z.set .r10 (z.get .r10 &&& z.get .r11)) :=
    Effect.plain (a := [.rr .band .u64 .r10 .r11]) (p := .alu .and .u64 .r10 .r11)
      (Effect.atom rfl fun _ => Effect.sets (fun _ => rfl)
        (.aluScalar .and .b64 .r10 (.reg (.low .r11))) rfl) rfl
  apply purePre eff (keep10 _)
  refine (zeroTest .r10 (by decide)).imp ?_
  intro f h
  change f.zf = (BitVec.toNat ((z.set .r10 _).get .r10) == 0) at h
  rw [Table.get_set_self,BitVec.toNat_and,show z.get .r10 = t.get (reg r) from
    read_other free.2.1 _ _,show BitVec.toNat (z.get .r11) = n from Nat.mod_eq_of_lt small] at h
  exact h

theorem multipleTest (free : Free r) (n : Nat) :
    Test p (multCode r n) t (fun f => f.zf = ((t.get (reg r)).toNat % n == 0)) := by
  unfold multCode
  split
  · rename_i h
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with rfl|large
    · rw [Nat.mod_zero]; exact zeroTest r free.2.1
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (t.get (reg r)).isLt large)]
    exact zeroTest r free.2.1
  rename_i h
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  split
  · rename_i pow2
    have eq (x : Nat) : x % n = x &&& (n-1) := by
      obtain ⟨k,e⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega : n ≠ 0)).mp
        (eq_of_beq pow2)
      rw [e,Nat.and_two_pow_sub_one_eq_mod]
    simp only [eq]
    split
    · exact maskTest _ _ _ _ (by assumption)
    · exact andTest free (by omega)
  · exact divTest free (by omega) (by omega)

end LambekX86Proof.Flat.Stitch.Branch
