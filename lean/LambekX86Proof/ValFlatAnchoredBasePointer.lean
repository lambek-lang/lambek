import LambekX86Proof.ValFlatAnchoredActivation

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}

namespace BasePointer

def Free (p : Point) := NativeReg.x86Gpr .rbp ∉ p.constraint.clobbers

theorem absent (arch : ArchId) (i : MSSAInstr) (bmi : Bool) :
    NativeReg.x86Gpr .rbp ∉ (RegAlloc.fixed arch i bmi).clobbers := by
  cases arch <;> try exact List.not_mem_nil
  unfold RegAlloc.fixed
  dsimp only
  split <;> repeat' first | exact List.not_mem_nil | dsimp only | decide | split

mutual
def tree : RegAlloc.Tree → Prop
  | .node p cs => Free p ∧ forest cs
def forest : List RegAlloc.Tree → Prop
  | [] => True
  | b::bs => tree b ∧ forest bs
end

theorem analyzed (c : RegAlloc.Env) (e : MSSAExpr) : tree (analyze c e) := by
  induction e using MSSAExpr.rec (motive_2 := fun es => ∀ c, forest (analyzeArms c es)) generalizing c
  case nil => exact trivial
  case cons ih rest c => exact ⟨ih _,rest _⟩
  all_goals rw [analyze.eq_def]
  case step ih => exact ⟨absent _ _ _,ih _,trivial⟩
  case jp ih other => exact ⟨List.not_mem_nil,other _,⟨List.not_mem_nil,ih _,trivial⟩,trivial⟩
  case spawn ih other => exact ⟨List.not_mem_nil,⟨List.not_mem_nil,ih _,trivial⟩,other _,trivial⟩
  case call ih | join ih | loop ih => exact ⟨List.not_mem_nil,ih _,trivial⟩
  case branch ih => exact ⟨List.not_mem_nil,ih _⟩
  case jmp | contLoop =>
    simp only [tree,Free,forest,transfer]
    split <;> exact ⟨List.not_mem_nil,trivial⟩
  all_goals exact ⟨List.not_mem_nil,trivial⟩

def Safe (xs : Array Point) := ∀ p ∈ xs.toList, Free p

mutual
theorem number (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (b : RegAlloc.Tree) (ok : Safe acc) (all : tree b) :
    Safe (numberTree env rs locked depth acc b) := by
  cases b with
  | node p cs =>
    rw [numberTree.eq_def]
    refine arms _ _ _ _ _ _ _ ?_ all.2
    intro q hit
    rw [Array.toList_push] at hit
    rcases List.mem_append.mp hit with left|right
    · exact ok _ left
    cases List.mem_singleton.mp right
    exact all.1

theorem arms (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (cs : List RegAlloc.Tree) (ok : Safe acc)
    (all : forest cs) : Safe (numberArms env rs locked split depth acc cs) := by
  cases cs with
  | nil => rw [numberArms]; exact ok
  | cons b bs =>
    rw [numberArms]
    exact arms _ _ _ _ _ _ _ (number _ _ _ _ _ _ ok all.1) all.2
end

theorem point (mem : pt ∈ liveness m.arch fn) : Free pt := by
  unfold liveness at mem
  refine number _ _ _ _ #[] _ (by simp [Safe]) ?_ _ mem
  exact ⟨List.not_mem_nil,analyzed _ _,trivial⟩

end BasePointer

end LambekX86Proof.Flat.Stitch
