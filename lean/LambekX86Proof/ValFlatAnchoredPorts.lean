import LambekX86Proof.ValFlatAnchoredSiteSave

/-! Scalar x86 calling conventions. Every argument and returned slot
is either caller-saved or an aligned word in the advertised area. -/
namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}

def Volatile (g : NativeReg) :=
  ∃ x : X86Reg, g = .x86Gpr x ∧ Alu.Usable x ∧ ¬CalleeSaved (reg x)

def Valid (limit : Nat) : CallSlot → Prop
  | .reg g .gpr => Volatile g
  | .mem n .gpr => n % 8 = 0 ∧ n+8 ≤ limit
  | _ => False

structure Slots (limit : Nat) (ss : List CallSlot) : Prop where
  valid : ∀ s ∈ ss, Valid limit s
  apart : ss.Pairwise (CallSlot.Separate .w64)

theorem Slots.widen {n : Nat} (h : Slots n ss) (le : n ≤ limit) : Slots limit ss := by
  refine ⟨?_,h.apart⟩
  intro s hit
  have slot := h.valid s hit
  cases s with
  | reg _ cl => cases cl <;> exact slot
  | mem _ cl =>
    cases cl <;> try contradiction
    exact ⟨slot.1,Nat.le_trans slot.2 le⟩

abbrev Layout := List NativeReg → List NativeReg → Nat → List VClass → List CallSlot × Nat

structure Places (p : Layout) : Prop where
  nil : ∀ gs vs n, p gs vs n [] = ([],n)
  reg : ∀ r gs vs n cs, p (r::gs) vs n (.gpr::cs) =
    (.reg r .gpr :: (p gs vs n cs).1,(p gs vs n cs).2)
  mem : ∀ vs n cs, let start := n + (8-n%8)%8
    p [] vs n (.gpr::cs) = (.mem start .gpr :: (p [] vs (start+8) cs).1,
      (p [] vs (start+8) cs).2)

def Registers (ss : List CallSlot) := ∀ s ∈ ss, ∃ g, s = .reg g .gpr
def Memory (ss : List CallSlot) := ∀ s ∈ ss, ∃ n, s = .mem n .gpr

structure Arranged (gs : List NativeReg) (off : Nat) (cs : List VClass)
    (out : List CallSlot × Nat) : Prop where
  count : out.1.length = cs.length
  valid : ∀ s ∈ out.1, Valid out.2 s
  size : out.2 = off + 8*(cs.length - gs.length)
  regs : cs.length ≤ gs.length → Registers out.1
  mem : gs = [] → Memory out.1

theorem Places.arranged {p : Layout} (plan : Places p)
    (scalar : ∀ cl ∈ ps, cl = .gpr)
    (pool : ∀ r ∈ gs, Volatile r) (pad : off % 8 = 0) :
    Arranged gs off ps (p gs vs off ps) := by
  induction ps generalizing gs off with
  | nil =>
    rw [plan.nil]
    exact ⟨rfl,(fun _ h => nomatch h),by simp,(fun _ _ h => nomatch h),(fun _ _ h => nomatch h)⟩
  | cons cl ps ih =>
    cases scalar _ (.head _)
    have tail := fun c h => scalar c (.tail _ h)
    cases gs with
    | nil =>
      have next := ih tail (gs := []) (fun _ h => nomatch h) (off := off+8) (by omega)
      rw [plan.mem]
      simp only [pad,Nat.sub_zero,Nat.mod_self,Nat.add_zero]
      have size := next.size
      simp only [List.length_nil,Nat.sub_zero] at size
      refine ⟨congrArg Nat.succ next.count,?_,by simp; omega,
        fun h => False.elim (by simp at h),?_⟩
      · intro s hit
        rcases List.mem_cons.mp hit with rfl|later
        · exact ⟨pad,by omega⟩
        exact next.valid _ later
      intro _ s hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨_,rfl⟩
      exact next.mem rfl _ later
    | cons r gs =>
      have next := ih tail (gs := gs) (fun _ h => pool _ (.tail _ h)) pad
      rw [plan.reg]
      refine ⟨congrArg Nat.succ next.count,?_,by simpa using next.size,?_,fun h => nomatch h⟩
      · intro s hit
        rcases List.mem_cons.mp hit with rfl|later
        · exact pool _ (.head _)
        exact next.valid _ later
      intro len s hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨_,rfl⟩
      exact next.regs (Nat.le_of_succ_le_succ len) _ later

end LambekX86Proof.Flat.Stitch.Abi
