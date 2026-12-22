import LambekX86Proof.ValFlatAnchoredConventions

/-! A packet can be read from either side of a call. Its memory words
are indexed by absolute virtual addresses, independent of the current
choice of RSP or RBP as the base register. -/
namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor lo hi base n x : Nat}
  {a b : IntRegs} {v y : V} {src : X86Reg} {word : U64} {Q : Post}
  {c : NativeLower.Ctx} {addr : NativeLower.Base} {code : NativeLower.Code}
  {fp : Footprint} {first top : Nat}

variable {h : RawHeap} {vals : List RawVal} {ws : List U64} {s : CallSlot} {w : U64}

inductive Words (h : RawHeap) : List RawVal → List U64 → Prop
  | nil : Words h [] []
  | cons {x xs w ws : _} (head : ValRel h x w) (tail : Words h xs ws) :
      Words h (x::xs) (w::ws)

theorem Words.length (words : Words h vals ws) : vals.length = ws.length := by
  induction words with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def Word (fp : Footprint) (v : V) (n : Nat) (w : U64) :=
  PointsTo v.kernel.space fp v.mem .read n w.toBytes

def Holds (fp : Footprint) (v : V) (a : IntRegs) (base : Nat) (w : U64) : CallSlot → Prop
  | .reg (.x86Gpr x) .gpr => a.gpr.get (reg x) = w
  | .mem n .gpr => Word fp v (base+n) w
  | _ => False

inductive Packet (fp : Footprint) (v : V) (a : IntRegs) (base : Nat) :
    List CallSlot → List U64 → Prop
  | nil : Packet fp v a base [] []
  | cons {s ss w ws : _} (head : Holds fp v a base w s)
      (tail : Packet fp v a base ss ws) : Packet fp v a base (s::ss) (w::ws)

theorem Packet.length (packet : Packet fp v a base ss ws) : ss.length = ws.length := by
  induction packet with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Packet.preserve (packet : Packet fp v a base ss ws)
    (regs : ∀ x, .reg (.x86Gpr x) .gpr ∈ ss → b.gpr.get (reg x) = a.gpr.get (reg x))
    (memory : ∀ n, .mem n .gpr ∈ ss → ∀ w, Word fp v (base+n) w → Word fp y (base+n) w) :
    Packet fp y b base ss ws := by
  induction packet with
  | nil => exact .nil
  | @cons s ss w ws head tail ih =>
    refine .cons ?_ (ih (fun _ h => regs _ (.tail _ h)) (fun _ h => memory _ (.tail _ h)))
    cases s with
    | reg g cl =>
      cases cl <;> cases g <;> try contradiction
      exact (regs _ (.head _)).trans head
    | mem n cl =>
      cases cl <;> try contradiction
      exact memory n (.head _) w head

theorem Volatile.free {x : X86Reg} (allowed : Volatile (.x86Gpr x)) :
    Alu.Usable x ∧ x ≠ .rbp ∧ ¬CalleeSaved (reg x) := by
  obtain ⟨_,eq,good,no⟩ := allowed
  cases eq
  exact ⟨good,fun e => no (by rw [e]; exact .inr (.inl rfl)),no⟩

theorem Volatile.allowed {g : NativeReg} (vol : Volatile g) : Hint.Allowed g := by
  obtain ⟨x,rfl,_⟩ := (show Volatile g from vol)
  exact ⟨x,rfl,vol.free.1,vol.free.2.1⟩

theorem Slots.tail (ok : Slots limit (s::ss)) : Slots limit ss :=
  ⟨fun _ h => ok.valid _ (.tail _ h),(List.pairwise_cons.mp ok.apart).2⟩

theorem Slots.stack (ok : Slots limit ss) (hit : .mem n .gpr ∈ ss) :
    n % 8 = 0 ∧ n+8 ≤ limit := ok.valid _ hit

theorem Slots.reg {x : X86Reg} (ok : Slots limit ss) (hit : .reg (.x86Gpr x) .gpr ∈ ss) :
    Volatile (.x86Gpr x) := ok.valid _ hit

end LambekX86Proof.Flat.Stitch.Abi
