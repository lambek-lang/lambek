import LambekX86Proof.ValFlatAnchoredHidden
import LambekX86Proof.ValFlatTemplatesAluPair

/-! A balanced scalar template may touch the reserved page on a PUSH.
Carry the same reservation through its nested saves, allowing the Linux
growth or abort step at the actual instruction that probes the page. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom)

namespace ScratchAlu
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Stitch.Run view l m}
  {s : MSSAState} {fn : FlatFunc} {mem : fn ∈ l.funcs} {v y : V}
  {cursor top i j n : Nat} {xs ys : Option Template} {t u z : FileRegs}
  {Q : Post} {f : Flags} {a : List Atom}

structure Room (r : Stitch.Run view l m) (s : MSSAState) (v : V) (cursor top n : Nat) : Prop where
  path : Reached view l m r.base s
  code : Code view r.base r.fp v
  reserve : Reservation r.fp v r.x.frames r.x.rsp cursor
  trace : TraceRel v s.ioLog
  align : top % 8 = 0
  above : cursor+n ≤ top
  limit : top ≤ r.x.rsp
  below : r.base+view.baseVaddr+view.textBytes.length ≤ cursor

abbrev WritesTo (r : Stitch.Run view l m) (cursor top n : Nat) (v y : V) :=
  Stores r.fp r.x.frames r.x.rsp cursor (top-n) top v y

def Saves (n : Nat) (xs : Option Template) (t u : FileRegs) : Prop :=
  ∀ ⦃view l m⦄ ⦃r : Stitch.Run view l m⦄ ⦃s fn mem i j v cursor Q f⦄,
    Span (r.context fn mem) xs i j → Room r s v cursor (t.get .rsp).toNat n →
    (∀ y flags, WritesTo r cursor (t.get .rsp).toNat n v y →
      r.block Q ⟨u,pc view r.base j,flags⟩ y) → r.block Q ⟨t,pc view r.base i,f⟩ v

theorem effect (a : Effect xs t u) : Saves n xs t u := by
  intro view l m r s fn mem i j v cursor Q f span room next
  apply LinuxBlock.seq (LinuxBlock.ofBlock (a f span room.code
    (Q := fun b y => ∃ flags, b = ⟨u,pc view r.base j,flags⟩ ∧ y = v)
    (fun flags _ => .done ⟨flags,rfl,rfl⟩)))
  rintro _ _ ⟨flags,rfl,rfl⟩
  exact next _ _ .refl

theorem Saves.pre (a : Effect xs t u) (b : Saves n ys u z) (sp : u.get .rsp = t.get .rsp) :
    Saves n (cat xs ys) t z := by
  intro view l m r s fn mem i j v cursor Q f span room next
  obtain ⟨_,first,last⟩ := span.cut
  apply LinuxBlock.seq (LinuxBlock.ofBlock (a f first room.code
    (Q := r.block Q) (fun flags _ => .done ?_)))
  · exact fun _ _ h => h
  · apply b last <;> rwa [sp]

theorem Saves.post (a : Saves n xs t u) (b : Effect ys u z) :
    Saves n (cat xs ys) t z := by
  intro view l m r s fn mem i j v cursor Q f span room next
  obtain ⟨_,first,last⟩ := span.cut
  apply a first room
  intro y flags writes
  have code := writes.code room.code (Nat.le_trans room.below (Nat.le_sub_of_add_le room.above))
  exact LinuxBlock.ofBlock (b flags last code (Q := r.block Q) fun fl _ => .done (next y fl writes)) |>.seq
    (fun _ _ h => h)

theorem Saves.plain {p : PhysInstr} (run : Saves n (atoms a) t u)
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain a) :
    Saves n (native [.x p]) t u := by
  intro view l m r s fn mem i j v cursor Q f span
  exact run (span.plain lower)

theorem Saves.weaken {k} (run : Saves n xs t u) (le : n ≤ k) : Saves k xs t u := by
  intro view l m r s fn mem i j v cursor Q f span room next
  have h := room.above
  exact run span {room with above := by omega} fun y flags writes =>
    next y flags (writes.widen (by omega) (Nat.le_refl _))

end ScratchAlu
end LambekX86Proof.Flat.Stitch
