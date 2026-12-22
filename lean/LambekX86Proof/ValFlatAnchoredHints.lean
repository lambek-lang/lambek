import LambekX86Proof.ValFlatAnchoredScript
import LambekX86Proof.ValFlatTemplatesMemReload

/-! Characterize the scratch register search in temporaries. Input and
output searches have different exclusion sets and may reuse a register
across the operation. -/
namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc

def Allowed (g : NativeReg) :=
  ∃ x : X86Reg, g = .x86Gpr x ∧ Alu.Usable x ∧ x ≠ .rbp

variable {cs : Classes} {h : Homes} {cc : LambekSpec.CallConv} {busy : List NativeReg}
  {xs : List Nat} {hs out : Hints} {x : Nat} {r : NativeReg}

theorem allowed (mem : r ∈ pool (targetABI .x86_64 cc) .gpr) : Allowed r := by
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp
    (show r ∈ ([.rax,.rcx,.rdx,.rsi,.rdi,.r8,.r9,.rbx,.r12,.r13,.r14,.r15] :
      List X86Reg).map NativeReg.x86Gpr from mem)
  refine ⟨x,rfl,?_⟩
  cases x <;> first | (unfold Alu.Usable; decide) | (simp at hit)

theorem orderedAllowed (mem : r ∈ ordered (targetABI .x86_64 cc) .gpr) : Allowed r := by
  apply allowed (cc := cc)
  rcases List.mem_append.mp mem with a|b
  · exact (List.mem_filter.mp a).1
  exact (List.mem_filter.mp b).1

def add (a : TargetABI) (cs : Classes) (h : Homes) (busy : List NativeReg)
    (t : Hints) (x : Nat) : Option Hints := do
  if (regAt h x).isSome then return t
  let r ← (ordered a (cls cs x).bank).find? fun r =>
    !busy.contains r && !t.any (fun m => m.2 == r)
  return (x,r)::t

def choose (a : TargetABI) (cs : Classes) (h : Homes) (busy : List NativeReg) (xs : List Nat) :=
  xs.foldlM (add a cs h busy) ([] : Hints)

structure Correct (h : Homes) (busy : List NativeReg) (xs : List Nat) (hs : Hints) : Prop where
  unique : (hs.map Prod.snd).Nodup
  assigned : ∀ x r, (x,r) ∈ hs → x ∈ xs ∧ regAt h x = none ∧ Allowed r ∧ r ∉ busy
  covered : ∀ x ∈ xs, regAt h x = none → ∃ r, (x,r) ∈ hs

private theorem next (cl : ∀ x, cls cs x = .gpr)
    (run : add (targetABI .x86_64 cc) cs h busy hs x = some out)
    (old : Correct h busy xs hs) : Correct h busy (x::xs) out := by
  rw [add] at run
  cases reg : regAt h x with
  | some g =>
    rw [reg] at run
    cases run
    refine ⟨old.unique,fun y r m => ?_,?_⟩
    · obtain ⟨hit,more⟩ := old.assigned _ _ m
      exact ⟨.tail _ hit,more⟩
    intro y hit none
    rcases List.mem_cons.mp hit with rfl|tail
    · rw [reg] at none; contradiction
    exact old.covered _ tail none
  | none =>
    rw [reg] at run
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,cl,bind,pure,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨g,find,rfl⟩ := run
    have pool := orderedAllowed (cc := cc) (List.mem_of_find?_eq_some find)
    have test := List.find?_some find
    simp only [Bool.and_eq_true,Bool.not_eq_true',
      List.any_eq_false,beq_iff_eq] at test
    refine ⟨List.nodup_cons.mpr ⟨?_,old.unique⟩,?_,?_⟩
    · intro mem
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
      exact test.2 p hp eq
    · intro y r hit
      rcases List.mem_cons.mp hit with eq|tail
      · cases eq; exact ⟨.head _,reg,pool,fun h => Bool.false_ne_true (test.1.symm.trans (List.contains_iff_mem.mpr h))⟩
      obtain ⟨hy,rest⟩ := old.assigned _ _ tail
      exact ⟨.tail _ hy,rest⟩
    intro y hit no
    rcases List.mem_cons.mp hit with rfl|tail
    · exact ⟨_,.head _⟩
    obtain ⟨r,m⟩ := old.covered _ tail no
    exact ⟨r,.tail _ m⟩

private theorem fold (cl : ∀ x, cls cs x = .gpr) (ys : List Nat)
    (run : ys.foldlM (add (targetABI .x86_64 cc) cs h busy) hs = some out)
    (old : Correct h busy xs hs) : Correct h busy (ys ++ xs) out := by
  induction ys generalizing hs xs with
  | nil => cases run; exact old
  | cons y ys ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp run
    have ok := ih tail (next cl head old)
    have eq (z : Nat) : z ∈ (y::ys) ++ xs ↔ z ∈ ys ++ y::xs := by
      simp only [List.mem_append,List.mem_cons]
      exact ⟨fun h => h.elim (fun a => a.elim (fun b => .inr (.inl b)) .inl)
          (fun b => .inr (.inr b)),
        fun h => h.elim (fun b => .inl (.inr b))
          (fun a => a.elim (fun b => .inl (.inl b)) .inr)⟩
    refine ⟨ok.unique,fun z g hit => ?_,fun z m => ok.covered z ((eq z).mp m)⟩
    obtain ⟨m,rest⟩ := ok.assigned _ _ hit
    exact ⟨(eq z).mpr m,rest⟩

theorem correct (cl : ∀ x, cls cs x = .gpr)
    (run : choose (targetABI .x86_64 cc) cs h busy xs = some out) :
    Correct h busy xs out := by
  have t := fold cl xs run (xs := []) ⟨List.nodup_nil,by simp,by simp⟩
  rwa [List.append_nil] at t

theorem Correct.lookup (ok : Correct h busy xs hs) (mem : x ∈ xs) (no : regAt h x = none) :
    ∃ r, hs.lookup x = some r ∧ (x,r) ∈ hs := by
  obtain ⟨r,hit⟩ := ok.covered _ mem no
  clear ok
  induction hs with
  | nil => contradiction
  | cons pair hs ih =>
    obtain ⟨i,g⟩ := pair
    by_cases same : x = i
    · subst i; exact ⟨g,by simp [List.lookup],.head _⟩
    rcases List.mem_cons.mp hit with eq|tail
    · exact (same (Prod.mk.inj eq).1).elim
    obtain ⟨u,find,mem⟩ := ih tail
    exact ⟨u,by simp [List.lookup,beq_eq_false_iff_ne.mpr same,find],.tail _ mem⟩

end LambekX86Proof.Flat.Stitch.Hint
