import LambekX86Proof.ValFlatAnchoredHints
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Recover the assignments used by Ctx.reg from a submitted ordinary
point. The scratch search excludes resident operands and live-throughs. -/
namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {pt : Point}
  {c : NativeLower.Ctx} {x : Nat} {g : NativeReg} {h : Homes}

theorem resident (hit : regAt h x = some g) : h[x]?.join = some (.reg g) := by
  unfold regAt at hit
  split at hit <;> try contradiction
  cases hit
  assumption

theorem located (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (hit : regAt (homes fn) x = some g) : Allowed g := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).1
  simp only [V4.respectsABI,Bool.and_eq_true] at abi
  have good := List.all_eq_true.mp abi.1.2 _ (homeMember (resident hit))
  rw [(checkFlatX86_iff.mp ok).1] at good
  simp only [V4.classOK,scalarClass ok member,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem] at good
  have bank : g.bank = .gpr := good.1.1.1.1.2
  exact allowed (cc := fn.cc) (bank ▸ good.1.1.1.2)

def busyIn (h : Homes) (pt : Point) :=
  pt.constraint.clobbers ++ pt.liveIn.filterMap (regAt h)

def busyOut (h : Homes) (pt : Point) :=
  (pt.through ++ pt.defs).filterMap (regAt h)

structure Assignments (c : NativeLower.Ctx) (pt : Point) : Prop where
  home : c.h = homes c.f
  physical : ∀ x g, regAt c.h x = some g → Allowed g
  immutable : ∀ (x : Nat) q, c.h[x]?.join = some (.remat q) → immutableRemat q = true
  one : ∀ x, pt.defs = [x] → regAt c.h x = none → ∃ g, c.outs = [(x,g)]
  inputs : Correct c.h (busyIn c.h pt) pt.uses.eraseDups c.ins
  outputs : Correct c.h (busyOut c.h pt) pt.defs c.outs

theorem assignments (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (home : c.h = homes c.f) (ordinary : pt.ordinary = true)
    (run : temporaries (targetABI m.arch c.f.cc) c.f.classes c.h pt = some (c.ins,c.outs)) :
    Assignments c pt := by
  rw [(checkFlatX86_iff.mp ok).1] at run
  let a := targetABI .x86_64 c.f.cc
  have eq : temporaries a c.f.classes c.h pt = (do
      unless pt.ordinary do return ([],[])
      return (← choose a c.f.classes c.h (busyIn c.h pt) pt.uses.eraseDups,
        ← choose a c.f.classes c.h (busyOut c.h pt) pt.defs)) := by rfl
  rw [eq,ordinary] at run
  simp only [↓reduceIte,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨_,left,_,right,rfl,rfl⟩ := run
  refine ⟨home,fun _ _ h => located ok member (home ▸ h),
    fun _ _ h => scalarHome ok member (home ▸ h),?_,correct (scalarClass ok member) left,
    correct (scalarClass ok member) right⟩
  intro x eq no
  rw [eq,choose,List.foldlM_cons,add,no] at right
  simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,bind,pure,
    List.foldlM_nil,Option.bind_eq_some_iff,Option.some.injEq] at right
  obtain ⟨_,⟨g,_,rfl⟩,h⟩ := right
  exact ⟨_,h.symm⟩

namespace Assignments
variable (asgn : Assignments c pt)
include asgn

theorem output (hit : x ∈ pt.defs) :
    ∃ r : X86Reg, c.reg x true = .ok (.x86Gpr r) ∧ Alu.Usable r ∧ r ≠ .rbp := by
  rw [NativeLower.Ctx.reg]
  cases eq : regAt c.h x with
  | none =>
    obtain ⟨g,found,mem⟩ := asgn.outputs.lookup hit eq
    obtain ⟨r,rfl,good⟩ := (asgn.outputs.assigned _ _ mem).2.2.1
    exact ⟨r,by simp [found,pure,Except.pure],good⟩
  | some g =>
    obtain ⟨r,rfl,good⟩ := asgn.physical _ _ eq
    exact ⟨r,rfl,good⟩

theorem defs {i : MSSAInstr} (eq : pt.defs = i.defs) : Alu.Outputs c i := by
  intro x mem
  obtain ⟨r,hit,free,_⟩ := asgn.output (eq.symm ▸ mem : x ∈ pt.defs)
  exact ⟨r,hit,free⟩

theorem excludes {r : X86Reg} (mem : x ∈ pt.liveIn) (whereAt : regAt c.h x = some (.x86Gpr r))
    (y : Nat) (u : X86Reg) (hint : (y,NativeReg.x86Gpr u) ∈ c.ins) : reg r ≠ reg u := by
  intro eq
  cases toX86Gpr_injective eq
  exact (asgn.inputs.assigned _ _ hint).2.2.2
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,mem,whereAt⟩))

end Assignments
end LambekX86Proof.Flat.Stitch.Hint
