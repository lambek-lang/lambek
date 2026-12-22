import LambekX86Proof.ValFlatBodyReturn

/-! The return admitted by the entry allocation point can fail both
alternatives of the postcondition at the runtime continuation. -/
namespace LambekX86Proof.Flat.Stitch.ReturnExample
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {r : Run view l prog}
  {t s u : MSSAState} {b : IntRegs} {y : V}

private theorem fromInit (r : Run view l prog) (h : Initial view l prog r.base s) :
    r.Main fn s := by
  obtain ⟨cs,init⟩ := h
  have src : Initial view l prog r.base s := ⟨cs,init⟩
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
  obtain ⟨_,_,g,hit,_,_,_,regs,rfl⟩ := init
  have same : fn = g := Option.some.inj (show some fn = some g from hit)
  subst g
  exact ⟨⟨src,rfl,rfl,(Option.some.inj regs).symm,rfl,rfl,rfl,rfl,rfl,rfl⟩,hit,by decide,rfl⟩

private theorem terminal (main : r.Main fn t) :
    Edge prog {returned t with status := .halted [.word 42]} (returned t) := by
  obtain ⟨step,value⟩ := returnStep main
  have reached := (Reached.initial main.init).step step
  obtain ⟨_,w,words,read,tail,edge⟩ := reached.returnRoot r.safe main.running
    (x := 0) (xs := []) (ports := abi) rfl main.root
  cases Option.some.inj (value.symm.trans read)
  cases (show ([] : List UInt64) = words from Option.some.inj tail)
  exact edge

private theorem onlyResult (r : Run view l prog) (h : Initial view l prog r.base t)
    (steps : MSSAStar (machine prog) t u) {w} (res : Result u w) : w = 42 := by
  have main := fromInit r h
  have live := main.running
  cases steps with
  | refl => simp [Result,live] at res
  | cons first tail =>
    have step : MSSAStep (machine prog) t (returned t) :=
      (returnStep main).1.replay t.choices (fun _ _ => rfl)
    cases Option.some.inj (step.symm.trans first)
    cases tail with
    | refl =>
      have running : (returned t).status = .running := live
      simp [Result,running] at res
    | cons last rest =>
      have halt : MSSAStep (machine prog) (returned t)
          {returned t with status := .halted [.word 42]} :=
        (terminal main).replay t.choices (fun _ _ => rfl)
      cases Option.some.inj (halt.symm.trans last)
      cases rest with
      | refl =>
        simp [Result] at res
        exact res.symm
      | cons impossible _ => cases (show none = some _ from
          (stepMSSA_halted_none _ (vs := [.word 42]) rfl).symm.trans impossible)

theorem noZero (r : Run view l prog) (tr) :
    ¬ Matches view l prog r.base tr (.exited 0#8) := by
  rintro ⟨s,u,init,steps,(⟨w,res,_,_,eq⟩|⟨abort,_⟩)⟩
  · rw [onlyResult r init steps res] at eq
    exact (by decide : (0#8) ≠ (42 : UInt64).toUInt8.toBitVec) (ExitStatus.exited.inj eq)
  · rcases abort with ⟨_,eq⟩|⟨_,_,code,_,_,_,ne,eq⟩
    · cases eq
    exact ne (ExitStatus.exited.inj eq).symm

private theorem edgeLive (e : Edge prog s t) : t.status = .running := by
  have h := e.replay s.choices (fun _ _ => rfl)
  unfold MSSAStep stepMSSA at h
  split at h
  · assumption
  contradiction

private theorem firstLive (p : Progress prog s t) (live : s.status = .running) :
    ∃ u, Edge prog u t ∧ u.status = .running := by
  induction p with
  | single e => exact ⟨_,e,live⟩
  | tail _ e ih =>
    obtain ⟨_,prev,_⟩ := ih
    exact ⟨_,e,edgeLive prev⟩

theorem badPost (entry : r.Direct t b y) :
    ∃ d : IntRegs, Reached view l prog r.base (returned t) ∧ r.BodyCut (returned t) d y ∧
      (returned t).expr ≠ .trap ∧ d.rip = pc view r.base (l.mainOff+5) ∧
      At view (l.mainOff+5) 1 ret.2 ∧ d.gpr.get .rsp = stackAt r.x.rsp 8 ∧
      ReturnSlot r.fp y (stackAt r.x.rsp 8) (pc view r.base 63) ∧
      ¬ r.resume r.ActiveRel (returned t)
        {d.set .rsp (stackAt r.x.rsp 0) with rip := pc view r.base 63} y := by
  obtain ⟨d,path,_,_,_,cut,zero,ip,sp,slot,code,_⟩ := arbitraryRax entry 0#64
  refine ⟨d,path,cut,by simp [returned,after,result],ip,code,sp,slot,?_⟩
  rintro (post|⟨u,steps,active⟩)
  · have eq := post.2.2.2
    change Matches view l prog r.base y.trace (.exited ((d.gpr.get .rax).slice 0 8)) at eq
    rw [zero] at eq
    exact noZero r _ eq
  · have live : u.status = .running := by
      rcases active with h|h|h <;> exact h.1
    obtain ⟨v,e,running⟩ := firstLive steps live
    obtain ⟨g,_,_,_,_,main,_⟩ := entry
    have same : fn = g := Option.some.inj (show some fn = some g from main.found)
    subst g
    have a := (terminal main).replay v.choices (e.keep)
    have z := e.replay v.choices (fun _ _ => rfl)
    have eq := congrArg (fun s : MSSAState => s.status) (Option.some.inj (a.symm.trans z))
    cases eq.trans running

/-- A synchronized point forces the correct register contents even if
the current reservation is still waiting for its first store. -/
theorem siteResult (entry : r.Direct t b y) {d : IntRegs}
    (cut : r.SiteCut (returned t) d y) : d.gpr.get .rax = 42#64 := by
  obtain ⟨g,_,_,_,_,main,_⟩ := entry
  have same : fn = g := Option.some.inj (show some fn = some g from main.found)
  subst g
  have home : ∀ f ∈ prog.funcs, f.id = (returned t).funcId →
      (RegAlloc.homes f)[0]?.join = some (.reg (.x86Gpr .rax)) := by
    intro f mem _
    have eq : f = fn := List.mem_singleton.mp mem
    subst f
    rfl
  obtain ⟨w,read,rax⟩ := cut.returnReg (x := 0) (xs := []) (abi := abi) rfl home
  cases Option.some.inj ((returnStep main).2.symm.trans read)
  exact rax

theorem strict (entry : r.Direct t b y) :
    ∃ d, Reached view l prog r.base (returned t) ∧ r.BodyCut (returned t) d y ∧
      ¬r.SiteCut (returned t) d y := by
  obtain ⟨d,path,_,_,_,cut,zero,_⟩ := arbitraryRax entry 0#64
  exact ⟨d,path,cut,fun h => (by decide : (0#64) ≠ 42#64) (zero.symm.trans (siteResult entry h))⟩

end LambekX86Proof.Flat.Stitch.ReturnExample
