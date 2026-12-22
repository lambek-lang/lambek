import LambekX86Proof.ValFlatAnchoredLeafMoves

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


open Flow

def unframed : NativeInstr → Bool
  | .x (.enterFrame ..) | .x (.pushReg .rbp) => false
  | _ => true

def Frameless (xs : Code) := xs.all unframed = true

theorem Linear.frameless (plain : Linear xs) : Frameless xs := by
  apply List.all_eq_true.mpr
  intro i hit
  have ok := List.all_eq_true.mp plain _ hit
  cases i <;> try rfl
  case x op =>
    cases op <;> first | rfl | try contradiction
    rename_i r; cases r <;> first | rfl | contradiction

theorem Frameless.append (a : Frameless xs) (b : Frameless ys) : Frameless (xs ++ ys) := by
  rw [Frameless,List.all_append,a,b]; rfl

theorem Frameless.redirect (h : Frameless xs) (fn : Nat) (links : Links) (n : Nat) :
    Frameless (xs.map (Flow.redirect fn links n)) := by
  apply List.all_eq_true.mpr
  intro i hit
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
  have ok := List.all_eq_true.mp h _ mem
  cases i <;> try rfl
  case x op => cases op <;> exact ok
  case a op =>
    cases op <;> try rfl
    case symBranch flag dst => cases flag <;> cases dst <;> rfl
    all_goals rename_i z; cases z <;> try rfl

theorem Frameless.fall (h : Frameless xs) (fn next : Nat) :
    Frameless (fallthrough fn next xs) := by
  rw [fall_eq]
  split
  · exact h
  split
  · exact List.all_eq_true.mpr fun _ hit =>
      List.all_eq_true.mp h _ (List.dropLast_subset _ hit)
  split
  all_goals try exact h
  all_goals
    rename_i eq
    split
    · have kept := congrArg List.reverse eq
      rw [List.reverse_reverse,List.reverse_cons,List.reverse_cons] at kept
      rw [kept,Frameless,List.all_append,List.all_append] at h
      rw [List.reverseAux_eq]
      exact Frameless.append (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 rfl
    exact h

theorem Frameless.unlinked {g : NativeFunc} (h : Frameless xs)
    (blocks : g.blocks = forwardJumps i (⟨0,xs⟩::bs)) : linked g = false := by
  have no {ys : Code} {tail : List NativeBlock} (line : Frameless ys)
      (eq : g.blocks = ⟨0,ys⟩::tail) : linked g = false := by
    rw [linked,eq]
    cases ys with
    | nil => rfl
    | cons hd tl =>
      have good := List.all_eq_true.mp line _ (.head _)
      cases hd <;> try rfl
      case x op =>
        cases op <;> first | rfl | try contradiction
        rename_i r
        cases r <;> first | rfl | contradiction
  let all := (⟨0,xs⟩ : NativeBlock)::bs
  let t := links i all
  let later := bs.foldr (emit i t all.length) []
  have zero : t.get 0 = none := noZero ..
  rw [replay,List.foldr_cons,emit] at blocks
  change g.blocks = if (t.get 0).isSome then later else _ at blocks
  rw [zero] at blocks
  let mapped := xs.map (Flow.redirect i t all.length)
  change g.blocks = ⟨0,match later.head? with
    | some next => fallthrough i next.id mapped
    | none => mapped⟩ :: later at blocks
  cases eq : later.head? <;> rw [eq] at blocks
  · exact no (h.redirect i t all.length) blocks
  exact no ((h.redirect i t all.length).fall _ _) blocks

end LambekX86Proof.Flat.Stitch.Listing
