import LambekX86Proof.ValFlatAnchoredPairJump
import LambekX86Proof.ValFlatAnchoredRemainder

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {id y z arm : Nat} {cc : CondCode}
  {xs ys : NativeLower.Code} {P : Flags → Prop} {ls : List Nat}
  {active : MSSAState → Post} {s : MSSAState}

variable {l m h : Nat} {test : Bool}

theorem selectTwo (ok : AllLabels c.ctx p (l::m::ls))
    (run : Test p xs t (fun f => (cond cc).holds f = !test)) :
    Chosen c p (xs ++ pair p cc m l) t (l::m::ls) (MachCond.arm test) :=
  ⟨if test then l else m,by cases test <;> rfl,.inr ⟨(pairTail ..).append _,fun _ =>
    twoArms run (ok l (.head _)) (ok m (.tail _ (.head _)))⟩⟩

theorem nzChoice (ok : AllLabels c.ctx p (l::m::ls)) (x : X86Reg) :
    Chosen c p ([.x (.testReg x x)] ++ pair p .eq m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg x)).toNat != 0)) := by
  apply selectTwo ok
  refine pureTest (u := t) (fun f => (Run.test t x f).weaken ?_) (.refl _)
  intro z hz
  change z.zf = _
  rw [hz]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj]
  simp [Bits.toNat]

theorem atLeastChoice (ok : AllLabels c.ctx p (l::m::ls)) (free : Free r) (small : n < 2^64) :
    Chosen c p (immCmp r n ++ pair p .lt m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg r)).toNat ≥ n)) := by
  apply selectTwo ok
  apply (compareN p t r n free.2.1).imp
  rintro _ ⟨_,rfl⟩
  simp [cond,Insn.Cond.holds,WpEnv.cmp_cf,BitVec.ult_eq_decide,
    Nat.mod_eq_of_lt small,Bits.toNat]
  apply Bool.eq_iff_iff.mpr; simp

theorem compare3Choice (ok : AllLabels c.ctx p (l::m::h::ls)) (x y : X86Reg) :
    let a := (t.get (reg x)).toNat
    let b := (t.get (reg y)).toNat
    Chosen c p ([.x (.cmpReg x y)] ++ ([.x (.jcc .gt (p.fn,h))] ++ pair p .eq m l))
      t (l::m::h::ls) (if a < b then 0 else if a == b then 1 else 2) := by
  let a := (t.get (reg x)).toNat
  let b := (t.get (reg y)).toNat
  refine ⟨if a < b then l else if a == b then m else h,?_,.inr ⟨((pairTail ..).append _).append _,?_⟩⟩
  · dsimp only [a,b]
    split <;> first | rfl | split <;> rfl
  intro f
  have work : Test p [.x (.cmpReg x y)] t (fun z =>
      z.zf = (a == b) ∧ z.cf = decide (a < b)) := by
    refine pureTest (u := t) (fun g => (Run.plain (p := .cmpReg x y)
      (cmpReg x y t g) rfl).weaken ?_) (.refl _)
    rintro z rfl
    rw [WpEnv.cmp_cf,WpEnv.cmp_zf]
    exact ⟨Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← BitVec.toNat_inj,beq_iff_eq]),rfl⟩
  apply before ((pair_stable p .eq m l).append _) work
  rintro u z ⟨eq,lt⟩ _
  apply earlyJump (pair_stable p .eq m l) (ok h (by simp))
  · simp [cond,Insn.Cond.holds,lt,eq]
    intros
    split <;> omega
  · intro skip
    have result := jumpPair (cc := .eq) (t := u) (f := z) (ok m (by simp)) (ok l (by simp))
    simp only [cond,Insn.Cond.holds,eq,lt] at skip result
    by_cases small : a < b
    · simp [small,Nat.ne_of_lt small] at result ⊢
      exact result
    · simp [small] at skip
      simp [skip] at result ⊢
      exact result

theorem modChoice (ok : AllLabels c.ctx p (l::m::ls)) (free : Free r) (n) :
    Chosen c p (multCode r n ++ pair p .ne m l) t (l::m::ls)
      (MachCond.arm ((t.get (reg r)).toNat % n == 0)) :=
  selectTwo ok ((multipleTest free n).imp fun _ h => congrArg (!·) h)

theorem podChoice (ok : AllLabels c.ctx p (l::m::ls)) {x y : X86Reg}
    (fx : Free x) (fy : Free y) (a n : Nat) :
    let check := if a == 1 then [] else multCode x a ++ [.x (.jcc .ne (p.fn,m))]
    let out := if n == 1 then check ++ [.x (.jmp (p.fn,l))]
      else check ++ (multCode y n ++ pair p .ne m l)
    Chosen c p out t (l::m::ls) (MachCond.arm
      ((t.get (reg x)).toNat % a == 0 && (t.get (reg y)).toNat % n == 0)) := by
  dsimp only
  by_cases one : a = 1
  · subst a
    simp only [beq_self_eq_true,↓reduceIte,Nat.mod_one,Bool.true_and,List.nil_append]
    split
    · rename_i h; cases eq_of_beq h
      rw [Nat.mod_one]; exact direct ok rfl
    · exact modChoice ok fy n
  rw [ite_eq_right (mt eq_of_beq one)]
  split
  · rename_i h; cases eq_of_beq h
    rw [Nat.mod_one,beq_self_eq_true,Bool.and_true,List.append_assoc]
    exact modChoice ok fx a
  let A := (t.get (reg x)).toNat % a == 0
  let B := (t.get (reg y)).toNat % n == 0
  refine ⟨if A && B then l else m,?_,.inr ⟨?_,?_⟩⟩
  · change (l::m::ls)[MachCond.arm (A && B)]? = _
    cases A <;> cases B <;> rfl
  · exact ((pairTail ..).append _).append _
  intro f
  rw [List.append_assoc]
  have stable := (pair_stable p .ne m l).append (multCode y n)
  apply before (stable.append _) (multipleTest fx a)
  intro u z hz keep
  change z.zf = A at hz
  apply earlyJump stable (ok m (by simp))
  · simp [cond,Insn.Cond.holds,hz]; intro h; simp [h]
  intro skip
  have ha : A = true := by simpa [cond,Insn.Cond.holds,hz] using skip
  have same := keep (reg y) (mt (reg_inj (y := .r10)).mp fy.1) (mt (reg_inj (y := .r11)).mp fy.2.1)
  simp only [ha,Bool.true_and]
  apply twoArms _ (ok l (by simp)) (ok m (by simp))
  apply (multipleTest fy n).imp
  intro _ eq
  rw [same] at eq
  exact congrArg (!·) eq

end LambekX86Proof.Flat.Stitch.Branch
