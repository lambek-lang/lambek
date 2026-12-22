import LambekX86Proof.ValFlatTemplatesAluTemp

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def unsignedCode (d m k : UInt64) (r : Bool) (z x : X86Reg) : NativeLower.Code :=
  [.x (.movReg .r10 x)] ++ (qcode m k ++ remCode (ISel.magnitude .w64 false d) r) ++ finishCode z

theorem magicLower (off : Nat) (d m k : UInt64) (r s : Bool) (z x : X86Reg) :
    NativeLower.magicDiv off d m k r s (.x86Gpr z) (.x86Gpr x) =
    .ok (if s then signedCode off d m k r z x else if ISel.powerOfTwo d.toNat then
      powerCode r z x d.toNat else unsignedCode d m k r z x) := by
  cases s
  · have eq : ISel.magnitude .w64 false d = d.toNat := rfl
    simp only [NativeLower.magicDiv,NativeReg.arch,ArchId.wordWidth,eq,Bool.not_false,
      Bool.true_and,Bool.false_eq_true,↓reduceIte,move_ok]
    split
    · simp only [powerCode]
      split
      · rfl
      split
      · rfl
      split <;> rfl
    simp only [unsignedCode,qcode,remCode,finishCode,eq,beq_iff_eq,List.append_assoc,List.append_nil]
    rfl
  · simp only [NativeLower.magicDiv,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    have sign : BitVec.msb d.toBitVec = decide (d.toNat ≥ WordWidth.w64.halfAddr) :=
      BitVec.msb_eq_decide _
    simp only [signedCode,prepare,saveMask,loadMask,qcode,remCode,signPost,adjust,
      invert,finishCode,sign,beq_iff_eq,List.append_assoc]
    rfl

theorem unsignedMagic {d m k : UInt64} (valid : divConstValid d m k false = true)
    (r : Bool) (z x : X86Reg) (t : FileRegs) :
    ∃ u, Effect (native (unsignedCode d m k r z x)) t u ∧
      u.get (reg z) = quotient r false (t.get (reg x)) d.toBitVec ∧
      Framed t u (reg z :: divTemps) := by
  have init := Effect.mov t .r10 x
  obtain ⟨y,work,eq,rest⟩ := magicBody valid r (t.get (reg x)) _ (show
    (t.set (reg .r10) (t.get (reg x))).get .r10 = _ from Table.get_set_self ..)
  refine ⟨_,(init.append work).append (Effect.finishCode _ z),
    (Table.get_set_self ..).trans eq,?_⟩
  intro g ng
  have free : g ∉ divTemps := fun h => ng (List.mem_cons_of_mem _ h)
  simp [divTemps] at ng
  rw [Table.get_set',ite_eq_right ng.1,rest g free]
  simp [show reg .r10 = Gpr.r10 by rfl,Table.get_set',ng.2.2.2.1]

def dirty (top off : Nat) (sign : Bool) (v y : V) :=
  if sign then Changes (top+off) (top+off+8) v y else Changes (top-headroom) top v y

def temps (d : UInt64) (sign : Bool) :=
  if !sign && ISel.powerOfTwo d.toNat then [Gpr.r10,.r11] else divTemps

/-- WP at the two byte cursors of a checked fragment. -/
def Exec (c : Context) (i j : Nat) (v : V) (t : FileRegs) (post : FileRegs → V → Prop) : Prop :=
  ∀ ⦃Q : Post⦄ ⦃f : Flags⦄, (∀ u y flags, RuntimeWP.Code c.view c.base c.fp y →
    post u y → c.wp Q ⟨u,c.pcAt j,flags⟩ y) → c.wp Q ⟨t,c.pcAt i,f⟩ v

variable {c : Context} {v : V} {t : FileRegs} {i j off : Nat} {xs : NativeLower.Code}

theorem divConst_block {d m k : UInt64} {r s : Bool} {z x : X86Reg}
    (valid : divConstValid d m k s = true)
    (lower : NativeLower.magicDiv off d m k r s (.x86Gpr z) (.x86Gpr x) = .ok xs)
    (span : Span c (native xs) i j) (room : Space c v (t.get .rsp).toNat headroom)
    (temp : s = true → Temp c v t off) :
    Exec c i j v t (fun u y =>
      u.get (reg z) = (ISel.evalDivConst .w64 d m k r s ⟨t.get (reg x)⟩).toBitVec ∧
      Framed t u (reg z :: temps d s) ∧ dirty (t.get .rsp).toNat off s v y) := by
  rw [magicLower] at lower
  cases Except.ok.inj lower
  intro Q f next
  simp only [divConstValid_eval valid,show (evalDivNz .w64 r s ⟨t.get (reg x)⟩ d).toBitVec =
    quotient r s (t.get (reg x)) d.toBitVec from (div_eval r s _ _).symm] at next
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte] at span
    split at span
    · rename_i h
      have work := Effect.powerDiv r z x d.toNat h d.toNat_lt t
      have eq : BitVec.ofNat 64 d.toNat = d.toBitVec :=
        (BitVec.ofNat_toNat 64 d.toBitVec).trans (BitVec.setWidth_eq _)
      rw [eq] at work
      apply work f span room.code
      intro flags _
      refine next _ _ flags room.code ⟨Table.get_set_self ..,?_,Changes.refl⟩
      intro g ng
      simp [temps,h] at ng
      simp [Table.get_set',ng.1]
    · rename_i h
      obtain ⟨u,work,eq,rest⟩ := unsignedMagic valid r z x t
      exact work f span room.code fun flags _ => next u v flags room.code
        ⟨eq,by simpa [temps,h] using rest,Changes.refl⟩
  · exact signed_block valid span room (temp rfl) fun u y flags code mem eq rest =>
      next u y flags code ⟨eq,rest,mem⟩

end LambekX86Proof.Flat.Alu
