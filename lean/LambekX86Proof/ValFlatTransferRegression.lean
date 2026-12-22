import LambekX86Proof.ValFlatTransferEntry
import LambekX86Proof.ValFlatTransferFallthrough

/-! The example has a finite virtual execution for every allocation stream.
The failure of the original direct rule persists for a safe program. -/
namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

variable {view : ElfView} {l : FlatLayout} {base : Nat}

private def initial (view : ElfView) (l : FlatLayout) (base : Nat)
    (choices : Nat → RawChoice) : MSSAState :=
  {heap := {codeAddrs := codeMap view l prog base}, funcId := 0, expr := body,
   nextAddr := base + l.roAddr, choices}

private theorem initEq (pos : 0 < base + l.roAddr) (choices : Nat → RawChoice) :
    initMSSAStateWith prog [] (codeMap view l prog base) (base + l.roAddr) choices =
      some (initial view l base choices) := by
  unfold initMSSAStateWith
  rw [show decide (0 < base + l.roAddr) = true from decide_eq_true pos]
  rfl

private def ProgressAt (s : MSSAState) : Prop :=
  ∀ t, MSSAStar (machine prog) s t → t.status = .running →
    t.expr ≠ .trap ∧ ∃ u, MSSAStep (machine prog) t u

private theorem earlier {s u : MSSAState} (edge : MSSAStep (machine prog) s u)
    (ok : s.expr ≠ .trap) (next : ProgressAt u) : ProgressAt s := by
  intro t path live
  cases path with
  | refl => exact ⟨ok,u,edge⟩
  | cons step more =>
    rw [← mssaStep_deterministic edge step] at more
    exact next _ more live

private theorem terminal {s : MSSAState} (done : s.status = .halted [.word 252]) :
    ProgressAt s := by
  intro t path live
  cases path with
  | refl => cases done.symm.trans live
  | cons step _ => cases (stepMSSA_halted_none _ done).symm.trans step

theorem safe (view : ElfView) (pos : 0 < base + l.roAddr) : Safe view l prog base := by
  refine ⟨fun cs => ⟨_,initEq pos cs⟩,?_⟩
  rintro s ⟨cs,init⟩ t path run _
  have eq := Option.some.inj ((initEq pos cs).symm.trans init)
  subst s
  let s := initial view l base cs
  let a := {s with expr := MSSAExpr.step (.movImm 252 0) (.ret [0] abi)}
  let b := {a with expr := MSSAExpr.ret [0] abi, regs := a.regs.insert 0 (.word 252)}
  let c := {b with status := RawStatus.halted [.word 252]}
  let vm := machine prog
  have branch : MSSAStep vm s a := rfl
  have mov : MSSAStep vm a b := rfl
  have ret : MSSAStep vm b c := rfl
  have last : ProgressAt c := terminal rfl
  exact earlier branch (by intro h; cases h)
    (earlier mov (by intro h; cases h)
      (earlier ret (by intro h; cases h) last)) t path run

private theorem textSize {text off fs gs}
    (eq : layoutFrom view text off fs = some gs) : view.textBytes.length = view.textEnd := by
  induction fs generalizing off gs with
  | nil =>
    simp only [layoutFrom,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
      Option.some.injEq] at eq
    exact eq.1.1.2
  | cons _ _ ih =>
    rw [layoutFrom] at eq
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,tail,_⟩ := Option.map_eq_some_iff.mp h
    exact ih tail

private theorem positive (layout : flatLayout view prog = some l)
    (byte : view.textBytes[view.entryOff+l.mainOff+1]? = some 0xfc#8) :
    0 < base + l.roAddr := by
  obtain ⟨_,_,_,laid,linked⟩ := flatLayout_lower layout
  have sz := textSize laid
  obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp byte
  simp only [Flat.link,Option.ite_none_right_eq_some,Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at linked
  obtain ⟨_,_,_,_,_,_,_,last⟩ := linked
  have eq : align (view.baseVaddr + align view.textEnd 4096) 4096 = l.roAddr :=
    congrArg FlatLayout.roAddr last
  rw [← eq]
  unfold align NativeLower.alignUp
  omega

theorem failure {ω : Type} {W : World interface ω} {e : Evidence} {h : Host}
    {launch : Launch} {s : Closed interface State ω} {x : ProcessImage}
    (valid : checkFlatX86 view prog = true) (layout : flatLayout view prog = some l)
    (byte : view.textBytes[view.entryOff+l.mainOff+1]? = some 0xfc#8)
    (ready : ReadyHost e h .any launch W) (out : 1 ∈ launch.descriptors)
    (image : InitialImage view base h launch s x)
    (room : s.kernel.stack.low * pageBytes + 16 ≤ x.rsp) :
    FlatSim view prog ∧
    ¬ (∀ r : Run view l prog, ∃ active, r.Preserved active) := by
  refine ⟨sound valid,?_⟩
  let r : Run view l prog := ⟨ω,W,e,h,launch,base,s,x,valid,layout,ready,out,image,
    safe view (positive layout byte)⟩
  obtain ⟨_,f,_,_,_,mem,loc,_⟩ := entryScript valid layout
  have test : emptyStart prog view l = true := by
    simp only [emptyStart,Bool.and_eq_true,Option.any_eq_true,List.any_eq_true,
      beq_iff_eq,List.isEmpty_iff]
    refine ⟨⟨⟨fn,rfl,rfl⟩,f,mem,⟨?_,loc⟩,⟨⟨0,[]⟩,?_,rfl,rfl⟩⟩,byte⟩
    all_goals rw [shape layout mem]; rfl
  exact fun all => noPreservation r room test (all r)

end LambekX86Proof.Flat.Stitch.EmptyEntry
