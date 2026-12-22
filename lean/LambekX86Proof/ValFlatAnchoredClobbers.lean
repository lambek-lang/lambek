import LambekX86Proof.ValFlatAnchoredAssignments
import LambekX86Proof.ValFlatAnchoredShrink

/-! The cached register order in the shrink-wrap check and the per-site
order in lowering produce exactly the same assignments. -/
namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc RuntimeWP

def cached (a : TargetABI) : RegBank → List NativeReg
  | .gpr => ordered a .gpr
  | .vec => ordered a .vec

def pick (a : TargetABI) (cs : Classes) (h : Homes) (busy : List NativeReg)
    (t : Hints) (x : Nat) : Option Hints := do
  if (regAt h x).isSome then return t
  let r ← (cached a (cls cs x).bank).find? fun r =>
    !busy.contains r && !t.any (fun m => m.2 == r)
  return (x,r)::t

theorem same (a : TargetABI) (cs : Classes) (h : Homes) (busy : List NativeReg)
    (xs : List Nat) (t : Hints) :
    xs.foldlM (pick a cs h busy) t = xs.foldlM (add a cs h busy) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    have eq : pick a cs h busy t x = add a cs h busy t x := by
      unfold pick add
      cases (cls cs x).bank <;> rfl
    rw [eq]
    cases add a cs h busy t x with
    | none => rfl
    | some u => exact ih u

def compute (a : TargetABI) (cs : Classes) (h : Homes) (pt : Point) :
    Option (Hints × Hints) := do
  unless pt.ordinary do return ([],[])
  return (← scratch a cs h (busyIn h pt) pt.uses.eraseDups,
    ← scratch a cs h (busyOut h pt) pt.defs)

theorem compute_eq (a : TargetABI) (cs : Classes) (h : Homes) (pt : Point) :
    compute a cs h pt = temporaries a cs h pt := by
  have eq (busy xs) : scratch a cs h busy xs = choose a cs h busy xs :=
    same a cs h busy xs []
  unfold compute
  rw [eq,eq]
  rfl

variable {c : NativeLower.Ctx} {pt : Point} {u : X86Reg} {x : Nat} {g : NativeReg}

def Written (c : NativeLower.Ctx) (pt : Point) (g : NativeReg) : Prop :=
  g ∈ pt.defs.filterMap (regAt c.h) ++ (c.ins ++ c.outs).map Prod.snd ++ pt.constraint.clobbers

theorem covered (home : c.h = homes c.f)
    (run : temporaries (targetABI .x86_64 c.f.cc) c.f.classes c.h pt = some (c.ins,c.outs))
    (cs : CalleeSaved (toX86Gpr u)) (w : Written c pt (.x86Gpr u)) :
    NativeReg.x86Gpr u ∈ writes (targetABI .x86_64 c.f.cc) c.f.classes (homes c.f) pt := by
  let a := targetABI .x86_64 c.f.cc
  have eq : writes a c.f.classes c.h pt =
      (let pair := (compute a c.f.classes c.h pt).getD ([],[])
       let rs := pt.defs.filterMap (regAt c.h) ++ (pair.1 ++ pair.2).map Prod.snd ++
         pt.constraint.clobbers
       ((if pt.cross then [] else []) ++ rs.filter a.calleeSaved.contains).eraseDups) := rfl
  rw [← home,eq,compute_eq,run]
  apply List.mem_eraseDups.mpr
  apply List.mem_append_right
  refine List.mem_filter.mpr ⟨w,List.contains_iff_mem.mpr ?_⟩
  change NativeReg.x86Gpr u ∈ ([.x86Gpr .rbx,.x86Gpr .rbp,.x86Gpr .r12,.x86Gpr .r13,
    .x86Gpr .r14,.x86Gpr .r15] : List NativeReg)
  unfold CalleeSaved at cs
  cases u <;> first | decide | (simp [toX86Gpr,X86Reg.encoding,_root_.X86.Gpr.ofNumber,
    _root_.X86.Gpr.ofBits] at cs)

theorem inputsWritten (hit : (x,g) ∈ c.ins) (pt : Point) : Written c pt g :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨_,List.mem_append_left _ hit,rfl⟩))

theorem outputsWritten (rd : c.reg x true = .ok g) (hit : x ∈ pt.defs) : Written c pt g := by
  apply List.mem_append_left
  rw [NativeLower.Ctx.reg] at rd
  cases eq : regAt c.h x with
  | some z =>
    rw [eq] at rd
    cases rd
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hit,eq⟩)
  | none =>
    rw [eq] at rd
    cases find : c.outs.lookup x with
    | none => simp [find] at rd
    | some z =>
      simp [find,pure,Except.pure] at rd
      subst z
      obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp find
      have mem : (x,g) ∈ c.outs := by rw [parts]; simp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_append_right _ mem,rfl⟩)

end LambekX86Proof.Flat.Stitch.Hint
