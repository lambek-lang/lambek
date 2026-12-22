import LambekX86Proof.ValFlatAnchoredJcc

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {id y z arm : Nat} {cc : CondCode}
  {xs ys : NativeLower.Code} {P : Flags → Prop} {ls : List Nat}
  {active : MSSAState → Post} {s : MSSAState}

theorem jumpPair (yes : Label c.ctx p y) (no : Label c.ctx p z) :
    Travel c p (pair p cc y z) t f (if (cond cc).holds f then y else z) := by
  intro i j v active s l span room _ k
  obtain ⟨a,da⟩ := yes
  obtain ⟨b,db⟩ := no
  have code := room.code
  have left (h : (cond cc).holds f ≠ false) : c.run.block (c.run.resume active s) ⟨t,c.ctx.pcAt a,f⟩ v := by
    rw [ite_eq_left (by simpa using h)] at k
    exact k _ _ _ _ da (.refl _) .refl
  have right (h : (cond cc).holds f = false) : c.run.block (c.run.resume active s) ⟨t,c.ctx.pcAt b,f⟩ v := by
    rw [h] at k
    exact k _ _ _ _ db (.refl _) .refl
  have normal (h : AtCode c.ctx i j (pair p cc (p.dest y) (p.dest z))) : c.run.Fragment active s ⟨t,c.ctx.pcAt i,f⟩ v := by
    unfold pair at h
    rw [l.owner] at h
    obtain ⟨_,br,jmp⟩ := cut (xs := [.x (.jcc cc (c.fn.native.id,p.dest y))])
      (ys := [.x (.jmp (c.fn.native.id,p.dest z))]) h
    apply LinuxAttempt.ofStep
    apply branchStep (inv := false) (cc := cc) br code rfl da rfl
    change c.run.block (c.run.resume active s) ⟨t,c.ctx.pcAt (if (cond cc).holds f = false then _ else _),f⟩ v
    split
    · exact .step (.ofStep (Listing.jumpStep jmp code rfl db (right (by assumption)))) fun _ _ h => h
    · exact left (by assumption)
  simp only [Plan.finish,Plan.map,pair,List.map_cons,List.map_nil,Flow.jump_to,Flow.branch_to] at span
  cases h : p.next with
  | none => rw [h] at span; exact normal span
  | some d =>
    rw [h] at span
    change AtCode c.ctx i j (Flow.fallthrough p.fn d
      ([] ++ [NativeInstr.x (.jcc cc (p.fn,p.dest y)),.x (.jmp (p.fn,p.dest z))])) at span
    rw [Flow.fall_branch] at span
    split at span
    · rename_i eq
      subst d
      rw [l.owner] at span
      apply LinuxAttempt.ofStep
      apply branchStep (inv := false) (cc := cc) span code rfl da rfl
      split
      · exact fallBlock l h db code (right (by assumption))
      · exact left (by assumption)
    · split at span
      · rename_i eq
        subst d
        rw [l.owner] at span
        apply LinuxAttempt.ofStep
        apply branchStep (inv := true) (cc := cc) span code rfl db rfl
        split
        · exact fallBlock l h da code (left (by simp_all))
        · exact right (by simp_all)
      · exact normal span

theorem twoArms {test : Bool} (run : Test p xs t (fun f => (cond cc).holds f = !test))
    (yes : Label c.ctx p y) (no : Label c.ctx p z) :
    Travel c p (xs ++ pair p cc z y) t f (if test then y else z) := by
  apply before (pair_stable p cc z y) run
  intro u f' h _
  have same := jumpPair (cc := cc) (t := u) (f := f') no yes
  rw [h] at same
  cases test <;> exact same

end LambekX86Proof.Flat.Stitch.Branch
