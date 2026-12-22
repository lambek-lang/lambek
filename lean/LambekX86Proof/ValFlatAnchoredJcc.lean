import LambekX86Proof.ValFlatAnchoredRoute

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {id y z arm : Nat} {cc : CondCode}
  {xs ys : NativeLower.Code} {P : Flags → Prop} {ls : List Nat}
  {active : MSSAState → Post} {s : MSSAState}

theorem branchStep {c : Context} {id cc test inv}
    (span : AtCode c i j [.x (.jcc (if inv then NativeLower.inverse cc else cc)
      (c.fn.native.id,id))])
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (target : Target c id dest) (flags : (cond cc).holds a.flags = test)
    (k : Q {a with rip := c.pcAt (if test = inv then j else dest)} v) : Step c.host.config c.fp c.world c.goal a v Q := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jcc (if inv then NativeLower.inverse cc else cc))
    (target := .pc (c.fn.native.id,id)) (n := 6) span ip
  simp only [resolve,address,FlatFunc.target,target.1,beq_self_eq_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,guard,↓reduceIte] at res
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := res

  have eq : (cond (if inv then NativeLower.inverse cc else cc)).holds a.flags = (test != inv) := by
    cases inv <;> simp [cond_inverse,flags]
  refine .compute (site.ins.fetch code site.here c.ready rfl) fun _ _ _ _ _ =>
    .jccOf eq ?_ ?_ ?_
  · rw [relocated]; exact target.2
  · intro h
    rw [relocated]
    rwa [ite_eq_right (bne_iff_ne.mp h)] at k
  · intro h
    rwa [ite_eq_left (by simpa using h)] at k

theorem fallBlock {d off} (l : Layout c.ctx p j) (next : p.next = some d)
    (target : Target c.ctx d off) (code : Code c.view c.run.base c.run.fp v)
    (k : c.run.block Q ⟨t,c.ctx.pcAt off,f⟩ v) :
    c.run.block Q ⟨t,c.ctx.pcAt j,f⟩ v :=
  LinuxBlock.seq (LinuxBlock.ofBlock (fall l next target code
    (Q := c.run.block Q) (.done k))) fun _ _ h => h

theorem earlyJump (stable : StableEnd p ys) (hit : Label c.ctx p y)
    (take : (cond cc).holds f = true → id = y)
    (skip : (cond cc).holds f = false → Travel c p ys t f id) :
    Travel c p ([.x (.jcc cc (p.fn,y))] ++ ys) t f id := by
  intro i j v active s l span room tables k
  rw [stable] at span
  obtain ⟨_,br,post⟩ := cut span
  obtain ⟨off,d⟩ := hit
  simp only [Plan.map,List.map_cons,List.map_nil,Flow.branch_to,l.owner] at br
  apply LinuxAttempt.ofStep
  apply branchStep (inv := false) (cc := cc) br room.code rfl d rfl
  change c.run.block _ ⟨t,c.ctx.pcAt (if (cond cc).holds f = false then _ else _),f⟩ v
  split
  · exact .step (skip (by assumption) l post room tables k) fun _ _ h => h
  · rw [take (by simpa using ‹(cond cc).holds f ≠ false›)] at k
    exact k _ _ _ _ d (.refl _) .refl

end LambekX86Proof.Flat.Stitch.Branch
