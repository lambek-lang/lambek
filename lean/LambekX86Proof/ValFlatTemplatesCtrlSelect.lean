import LambekX86Proof.ValFlatTemplatesCtrlDiv

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {p : Plan} {ls : List Nat} {xs : NativeLower.Code}
  {l m h arm : Nat} {cc : CondCode} {test : Bool}

def Selected (c : Context) (p : Plan) (xs : NativeLower.Code) (t : FileRegs) (ls : List Nat)
    (arm : Nat) : Prop :=
  ∃ id, ls[arm]? = some id ∧ ∀ f, Reaches c p xs t f id

def AllLabels (c : Context) (p : Plan) (ls : List Nat) := ∀ id ∈ ls, Label c p id

theorem selected_go {id : Nat} (ok : AllLabels c p ls) (atId : ls[arm]? = some id) :
    Selected c p [.x (.jmp (p.fn,id))] t ls arm :=
  ⟨id,atId,fun _ => go (ok id (List.mem_of_getElem? atId))⟩

theorem selected_binary (ok : AllLabels c p (l::m::ls))
    (run : Produces p xs t (fun f => (cond cc).holds f = !test)) :
    Selected c p (xs ++ pair p cc m l) t (l::m::ls) (MachCond.arm test) :=
  ⟨if test then l else m,by cases test <;> rfl,fun _ =>
    binary run (ok l (.head _)) (ok m (.tail _ (.head _)))⟩

theorem nz_selected (ok : AllLabels c p (l::m::ls)) (x : X86Reg) :
    Selected c p ([.x (.testReg x x)] ++ pair p .eq m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg x)).toNat != 0)) := by
  apply selected_binary ok
  refine produces_run (u := t) (fun f => (Run.test t x f).weaken ?_) (.refl _)
  intro z hz
  change z.zf = _
  rw [hz]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj]
  simp [Bits.toNat]

theorem atLeast_selected (ok : AllLabels c p (l::m::ls)) (free : Free r) (small : n < 2^64) :
    Selected c p (immCmp r n ++ pair p .lt m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg r)).toNat ≥ n)) := by
  apply selected_binary ok
  apply (cmpN p t r n free.2.1).imp
  rintro _ ⟨_,rfl⟩
  simp [cond,Insn.Cond.holds,WpEnv.cmp_cf,BitVec.ult_eq_decide,
    Nat.mod_eq_of_lt small,Bits.toNat]
  apply Bool.eq_iff_iff.mpr; simp

theorem compare3_selected (ok : AllLabels c p (l::m::h::ls)) (x y : X86Reg) :
    let a := (t.get (reg x)).toNat
    let b := (t.get (reg y)).toNat
    Selected c p ([.x (.cmpReg x y)] ++ ([.x (.jcc .gt (p.fn,h))] ++ pair p .eq m l))
      t (l::m::h::ls) (if a < b then 0 else if a == b then 1 else 2) := by
  let a := (t.get (reg x)).toNat
  let b := (t.get (reg y)).toNat
  refine ⟨if a < b then l else if a == b then m else h,?_,?_⟩
  · dsimp only [a,b]
    split <;> first | rfl | split <;> rfl
  intro f
  have work : Produces p [.x (.cmpReg x y)] t (fun z =>
      z.zf = (a == b) ∧ z.cf = decide (a < b)) := by
    refine produces_run (u := t) (fun g => (Run.plain (p := .cmpReg x y)
      (cmpReg x y t g) rfl).weaken ?_) (.refl _)
    rintro z rfl
    rw [WpEnv.cmp_cf,WpEnv.cmp_zf]
    exact ⟨Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← BitVec.toNat_inj,beq_iff_eq]),rfl⟩
  apply prepend ((pair_stable p .eq m l).append _) work
  rintro u z ⟨eq,lt⟩ _
  apply early (pair_stable p .eq m l) (ok h (by simp))
  · simp [cond,Insn.Cond.holds,lt,eq]
    intros
    split <;> omega
  · intro skip
    have result := pair_block (cc := .eq) (t := u) (f := z) (ok m (by simp)) (ok l (by simp))
    simp only [cond,Insn.Cond.holds,eq,lt] at skip result
    by_cases small : a < b
    · simp [small,Nat.ne_of_lt small] at result ⊢
      exact result
    · simp [small] at skip
      simp [skip] at result ⊢
      exact result

theorem mod_selected (ok : AllLabels c p (l::m::ls)) (free : Free r) (n) :
    Selected c p (multCode r n ++ pair p .ne m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg r)).toNat % n == 0)) :=
  selected_binary ok ((multiple_test free n).imp fun _ h => congrArg (!·) h)

theorem pod_selected (ok : AllLabels c p (l::m::ls)) {x y : X86Reg}
    (fx : Free x) (fy : Free y) (a n : Nat) :
    let check := if a == 1 then [] else multCode x a ++ [.x (.jcc .ne (p.fn,m))]
    let out := if n == 1 then check ++ [.x (.jmp (p.fn,l))]
      else check ++ (multCode y n ++ pair p .ne m l)
    Selected c p out t (l::m::ls) (MachCond.arm
      ((t.get (reg x)).toNat % a == 0 && (t.get (reg y)).toNat % n == 0)) := by
  dsimp only
  by_cases one : a = 1
  · subst a
    simp only [beq_self_eq_true,↓reduceIte,Nat.mod_one,Bool.true_and,List.nil_append]
    split
    · rename_i h; cases eq_of_beq h
      rw [Nat.mod_one]; exact selected_go ok rfl
    · exact mod_selected ok fy n
  rw [ite_eq_right (mt eq_of_beq one)]
  split
  · rename_i h; cases eq_of_beq h
    rw [Nat.mod_one,beq_self_eq_true,Bool.and_true,List.append_assoc]
    exact mod_selected ok fx a
  let A := (t.get (reg x)).toNat % a == 0
  let B := (t.get (reg y)).toNat % n == 0
  refine ⟨if A && B then l else m,?_,?_⟩
  · change (l::m::ls)[MachCond.arm (A && B)]? = _
    cases A <;> cases B <;> rfl
  intro f
  rw [List.append_assoc]
  have stable := (pair_stable p .ne m l).append (multCode y n)
  apply prepend (stable.append _) (multiple_test fx a)
  intro u z hz keep
  change z.zf = A at hz
  apply early stable (ok m (by simp))
  · simp [cond,Insn.Cond.holds,hz]; intro h; simp [h]
  intro skip
  have ha : A = true := by simpa [cond,Insn.Cond.holds,hz] using skip
  have same := keep (reg y) (mt (reg_inj (y := .r10)).mp fy.1) (mt (reg_inj (y := .r11)).mp fy.2.1)
  simp only [ha,Bool.true_and]
  apply binary _ (ok l (by simp)) (ok m (by simp))
  apply (multiple_test fy n).imp
  intro _ eq
  rw [same] at eq
  exact congrArg (!·) eq

end Ctrl
end LambekX86Proof.Flat
