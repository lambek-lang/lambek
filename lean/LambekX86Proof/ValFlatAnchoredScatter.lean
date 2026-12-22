import LambekX86Proof.ValFlatAnchoredMaterial

/-! A common schedule for sending arguments and receiving results.
Memory destinations drain first. The last phase reads only memory or
immutable recipes and cannot depend on the register permutation. -/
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
  {core : MSSACore} {start low stop : Nat} {d : X86Reg} {z : V} {u : IntRegs}
variable {pre post mid : NativeLower.Code} {ms : Mem.Moves}
  {p q : X86Reg} {j' : Nat}

def Still (a b : IntRegs) := ∀ g, g ≠ .r11 → b.gpr.get g = a.gpr.get g

theorem Still.stable (same : Still a b) : Stable a b :=
  ⟨same _ (by decide),same _ (by decide)⟩

theorem Still.trans (left : Still a b) (right : Still b u) : Still a u :=
  fun _ h => (right _ h).trans (left _ h)

structure Destination (r : Run view l m) (addr : NativeLower.Base)
    (a : IntRegs) (v : V) (lo hi base n : Nat) : Prop where
  here : AtBase addr a base
  safe : reg (Mem.baseReg addr) ≠ .r11
  mapped : addr ≠ .sp → v.kernel.stack.low * pageBytes ≤ base
  left : lo ≤ base+n
  right : base+n+8 ≤ hi
  pad : (base+n)%8 = 0

inductive Supply (r : Run view l m) (f : FlatFunc) (a : IntRegs) (v : V) (lo hi : Nat) (w : U64) :
    X86Reg → NativeLower.Code → Prop
  | register {g} (safe : g ≠ .r11) (read : a.gpr.get (reg g) = w) :
      Supply r f a v lo hi w g []
  | load {pre : _} (get : Material r f a v lo hi .r11 w pre) :
      Supply r f a v lo hi w .r11 pre

theorem Supply.linear (supply : Supply r f a v lo hi w src code) : Listing.Linear code := by
  cases supply with
  | register => rfl
  | load get => exact get.linear

theorem Supply.get (supply : Supply r f a v lo hi w src code)
    (same : Still a b) (writes : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (text : Code view r.base r.fp y)
    (span : AtCode (r.context f mem) i j code) (ip : b.rip = pc view r.base i)
    (k : ∀ u, u.rip = pc view r.base j → Still b u → u.gpr.get (reg src) = w →
      r.block Q u y) : r.block Q b y := by
  cases supply with
  | register safe read =>
    exact k b (by rw [span.empty]; exact ip) (fun _ _ => rfl)
      ((same _ (mt (Alu.reg_inj (y := .r11)).mp safe)).trans read)
  | load get =>
    exact get.load same.stable writes text span ip fun flags =>
      k _ rfl (fun _ hg => (Table.get_set' ..).trans (ite_eq_right hg)) (Table.get_set_self ..)

inductive Scatter (r : Run view l m) (f : FlatFunc) (a : IntRegs) (v : V) (lo hi base : Nat) :
    List CallSlot → List U64 → NativeLower.Code → Mem.Moves → NativeLower.Code → Prop where
  | nil : Scatter r f a v lo hi base [] [] [] [] []
  | early {addr n src code w ss ws pre ms post : _}
      (dst : Destination r addr a v lo hi base n)
      (value : Supply r f a v lo hi w src code)
      (tail : Scatter r f a v lo hi base ss ws pre ms post) :
      Scatter r f a v lo hi base (.mem n .gpr::ss) (w::ws)
        ((code ++ Mem.writeSlot src addr n) ++ pre) ms post
  | perm {p q w ss ws pre ms post : _}
      (safe : p ≠ X86Reg.r11) (read : a.gpr.get (reg p) = w)
      (valid : Hint.Allowed (.x86Gpr q))
      (tail : Scatter r f a v lo hi base ss ws pre ms post) :
      Scatter r f a v lo hi base (.reg (.x86Gpr q) .gpr::ss) (w::ws)
        pre (ms ++ [(.x86Gpr p,.x86Gpr q,.v128)]) post
  | late {q w ss ws pre ms code post : _}
      (valid : Hint.Allowed (.x86Gpr q))
      (get : Material r f a v lo hi q w code)
      (tail : Scatter r f a v lo hi base ss ws pre ms post) :
      Scatter r f a v lo hi base (.reg (.x86Gpr q) .gpr::ss) (w::ws)
        pre ms (code ++ post)

theorem Scatter.linear (plan : Scatter r f a v lo hi base ss ws pre ms post) :
    Listing.Linear pre ∧ Mem.Scalar ms ∧ Listing.Linear post := by
  induction plan with
  | nil => exact ⟨rfl,(fun _ h => nomatch h),rfl⟩
  | @early addr n src _ _ _ _ _ _ _ _ value _ ih =>
    exact ⟨(value.linear.append (show Listing.Linear (Mem.writeSlot src addr n) from rfl)).append ih.1,ih.2⟩
  | perm _ _ _ _ ih =>
    refine ⟨ih.1,?_,ih.2.2⟩
    intro x h
    rcases List.mem_append.mp h with left|right
    · exact ih.2.1 _ left
    cases List.mem_singleton.mp right
    exact ⟨_,_,_,rfl⟩
  | late _ get _ ih => exact ⟨ih.1,ih.2.1,get.linear.append ih.2.2⟩

end LambekX86Proof.Flat.Stitch.Abi
