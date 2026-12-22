import LambekX86Proof.ValFlatTemplatesMemParallel

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


open NativeLower (HomeMove HomeSlot)
abbrev Sites := List (HomeSlot × Cell)

def known (sites : Sites) : Places := fun h u => (h,u) ∈ sites

deriving instance DecidableEq for Cell

def fitsB (size : Nat) : Cell → Bool
  | .cpu r => decide (reg r ≠ .rsp)
  | .stack n => n%8 == 0 && n+8 ≤ size

def different : Cell → Cell → Bool
  | .cpu r,.cpu t => decide (reg r ≠ reg t)
  | .stack n,.stack m => n != m
  | _,_ => true

def scratchOK (s d u : Cell) :=
  match s,d with
  | .stack _,.stack _ => different u (.cpu .r11)
  | _,_ => true

def canKeep (size : Nat) (s d : Cell) (t : HomeSlot) (p : HomeSlot × Cell) : Bool :=
  if p.1 = t then decide (p.2 = d)
  else fitsB size p.2 && different p.2 d && scratchOK s d p.2

def prior (r t : HomeSlot) (s : Cell) (mid : Sites) : Sites :=
  (r,s) :: mid.filter (fun p => p.1 != t)

/-- Compute just the required sources, backwards from observable output
homes. The test handles repeated reads and the last use of a saved cycle.
Every match is against the physical schedule returned by the compiler. -/
def verifyRoute (size stage captures : Nat) (post : Sites) :
    Copies.Moves HomeSlot → List HomeMove → Option Sites
  | [],[] => some post
  | (r,t)::todo,(src,dst,.gpr)::ms => do
    let s ← physical stage captures src
    let d ← physical stage captures dst
    let mid ← verifyRoute size stage captures post todo ms
    guard (fitsB size s && fitsB size d && mid.all (canKeep size s d t))
    return prior r t s mid
  | _,_ => none

variable {size stage captures : Nat} {s d : Cell} {pre post : Sites}
  {todo : Copies.Moves HomeSlot} {ms : List HomeMove} {c : NativeLower.Ctx}

private theorem fits (h : fitsB size s = true) : Fits size s := by
  cases s <;> simpa [fitsB,Fits] using h

private theorem diff (h : different s d = true) : Distinct s d := by
  cases s <;> cases d <;> simp [different,Distinct] at * <;> assumption

theorem verifyRoute_sound (ok : verifyRoute size stage captures post todo ms = some pre) :
    Route size stage captures todo ms (known pre) (known post) := by
  induction todo generalizing ms pre with
  | nil =>
    cases ms with
    | nil => cases ok; exact .nil
    | cons => contradiction
  | cons pair todo ih =>
    obtain ⟨r,t⟩ := pair
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨src,dst,cl⟩ := m
      cases cl <;> rw [verifyRoute] at ok <;> try contradiction
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,guard] at ok
      obtain ⟨s,read,d,write,mid,rest,_,test,rfl⟩ := ok
      split at test <;> try contradiction
      rename_i good
      simp only [Bool.and_eq_true,List.all_eq_true] at good
      refine .cons read write (fits good.1.1) (fits good.1.2) (.head _) ?_ ?_ (ih rest)
      · intro u hit
        have eq := good.2 (t,u) hit
        simpa [canKeep] using eq
      intro h u ne hit
      have valid := good.2 (h,u) hit
      simp only [canKeep,ite_eq_right ne,Bool.and_eq_true] at valid
      refine ⟨.tail _ (List.mem_filter.mpr ⟨hit,bne_iff_ne.mpr ne⟩),
        fits valid.1.1, diff valid.1.2,?_⟩
      rintro i j rfl rfl
      exact diff valid.2

def checkHomes (size : Nat) (c : NativeLower.Ctx) (ms : List HomeMove) (post : Sites) :=
  verifyRoute size c.fr.stage (captureStart c ms) post
    (Copies.schedule .temp (homePairs ms).length (homePairs ms)) (NativeLower.scheduleHomes ms)

theorem checkHomes_sound (ok : checkHomes size c ms post = some pre) :
    Route size c.fr.stage (captureStart c ms)
      (Copies.schedule .temp (homePairs ms).length (homePairs ms))
      (NativeLower.scheduleHomes ms) (known pre) (known post) :=
  verifyRoute_sound ok

end LambekX86Proof.Flat.Mem
