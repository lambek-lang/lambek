import LambekX86Proof.ValFlatTemplatesCtrlSetup
import LambekX86Proof.ValFlatAnchoredSignature

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}

variable {e next : MSSAExpr} {xs ds : List Nat} {k : MCallTarget}

theorem scalar (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (xs : List Nat) : ∀ v ∈ valClasses fn.classes xs, v = .gpr := by
  intro v hit
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
  exact scalarClass ok member x

theorem returns (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs) :
    ∀ v ∈ fn.abi.rets.map CallSlot.cls, v = .gpr := by
  intro v hit
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp hit
  exact eq_of_beq (List.all_eq_true.mp (scalarFeats ok member).2.2 _ h)

theorem function (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs) :
    Signature fn.abi ∧ fn.abi.args.length = fn.params.length := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).1
  simp only [V4.respectsABI,Bool.and_eq_true,beq_iff_eq,(checkFlatX86_iff.mp ok).1] at abi
  have ps : ∀ v ∈ fn.params.map Prod.snd, v = .gpr := by
    intro v hit
    obtain ⟨⟨x,cl⟩,mem,rfl⟩ := List.mem_map.mp hit
    have same := eq_of_beq (List.all_eq_true.mp abi.1.1.1.1 _ mem)
    rw [← scalarClass ok member x]
    simp [cls,same]
  have info := signature fn.cc ps (returns ok member)
  rw [← abi.1.1.1.2] at info
  exact ⟨info.1,by simpa using info.2.1⟩

theorem Signature.scalarResult (h : Signature fn.abi) : Run.ScalarResult fn := by
  rcases h.result with ⟨e,_⟩|⟨e,_⟩|⟨e,_,_,_,pos⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr ⟨e,pos⟩)

theorem Signature.validResult (h : Signature abi) : Ctrl.ValidResult abi := by
  intro g eq
  rcases h.result with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] at eq <;> cases eq
  rfl

theorem inside (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (sub : Inside e fn.body) : V4.abiExpr m fn e = true := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).1
  simp only [V4.respectsABI,Bool.and_eq_true] at abi
  suffices ∀ b, Inside e b → V4.abiExpr m fn b = true → V4.abiExpr m fn e = true from
    this _ sub abi.1.1.2
  intro b path h
  induction path with
  | here => exact h
  | step _ ih => exact ih h
  | call _ ih | join _ ih | loop _ ih | jpRight _ ih | spawnRight _ ih =>
    exact ih (Bool.and_eq_true_iff.mp h).2
  | jpLeft _ ih | spawnLeft _ ih =>
    exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | arm hit _ ih =>
    apply ih
    change V4.abiArms m fn _ = true at h
    clear ih
    induction hit with
    | head => exact (Bool.and_eq_true_iff.mp h).1
    | tail _ _ rest => exact rest (Bool.and_eq_true_iff.mp h).2

theorem canonical (checked : V4.callOK m k ps rs abi = true) :
    ∃ cc, abi = callABI m.arch cc ps rs := by
  cases k with
  | indirect | closure => exact ⟨.fast,eq_of_beq checked⟩
  | direct id =>
    rw [V4.callOK] at checked
    cases eq : V4.callee m id <;> rw [eq] at checked
    · contradiction
    exact ⟨_,eq_of_beq (Bool.and_eq_true_iff.mp checked).2⟩
  | extern id =>
    rw [V4.callOK] at checked
    cases eq : m.externs.find? (·.id == id) <;> rw [eq] at checked
    · contradiction
    exact ⟨_,eq_of_beq checked⟩

theorem call (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (sub : Inside (.call k xs ds abi next) fn.body) :
    Signature abi ∧ abi.args.length = xs.length ∧ abi.rets.length = ds.length := by
  obtain ⟨cc,rfl⟩ := canonical (k := k) (Bool.and_eq_true_iff.mp (inside ok member sub)).1
  rw [(checkFlatX86_iff.mp ok).1]
  simpa only [valClasses,List.length_map] using
    signature cc (scalar ok member xs) (scalar ok member ds)

theorem tail (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (sub : Inside (.tailCall k xs abi) fn.body) :
    Signature abi ∧ abi.args.length = xs.length ∧ abi.returnABI = fn.abi.returnABI ∧
      abi.rets = fn.abi.rets ∧ abi.stackBytes ≤ fn.abi.stackBytes := by
  have h := inside ok member sub
  simp only [V4.abiExpr,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨?_,?_,h.1.1.2,h.1.2,h.2⟩
  all_goals
    obtain ⟨cc,eq⟩ := canonical h.1.1.1
    rw [eq,(checkFlatX86_iff.mp ok).1]
    have sig := signature cc (scalar ok member xs) (returns ok member)
    first | exact sig.1 | simpa only [valClasses,List.length_map] using sig.2.1

end LambekX86Proof.Flat.Stitch.Abi
