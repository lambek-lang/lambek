import LambekX86Proof.ValFlatAnchoredOutgoing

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

variable {xs ds : List Nat} {sp : Nat} {val : RawVal} {loc : AllocLoc}
open NativeLower
variable {before after : Array NativeLower.Code} {moves : Mem.Moves}

abbrev SBatch := Array NativeLower.Code × Array NativeLower.Code × Mem.Moves ×
  Array NativeLower.Code × Nat × List CallSlot

def sending (c : Ctx) (base : Base) (x : Nat) (b : SBatch) :
    NativeLower.Result (ForInStep SBatch) := do
  let pre := b.1
  let before := b.2.1
  let moves := b.2.2.1
  let after := b.2.2.2.1
  let pos := b.2.2.2.2.1
  let rest := b.2.2.2.2.2
  match Std.Stream.next? rest with
  | none => pure (.done (pre,before,moves,after,pos,rest))
  | some (s,tail) => do
    match s, regAt c.h x with
    | .reg d cl,some r => return .yield (pre,before,(r,d,cl.width)::moves,after,pos,tail)
    | .mem n cl,some r =>
      return .yield (pre,before.push (← NativeLower.memory true r base n (wordW c.arch) (vecWidth cl)),
        moves,after,pos,tail)
    | _,none =>
      if stages c.h x then
        let pre := pre.push (← toMem c x .sp pos s.cls)
        let next := pos + s.cls.abiBytes c.arch.wordWidth
        match s with
        | .reg d cl =>
          return .yield (pre,before,moves,after.push (← NativeLower.memory false d .sp pos (wordW c.arch)
            (vecWidth cl)),next,tail)
        | .mem n cl =>
          return .yield (pre,before.push (← copyValue c .sp pos base n cl),moves,after,next,tail)
      else
        match s with
        | .reg d _ => return .yield (pre,before,moves,after.push (← reloadCode c x d),pos,tail)
        | .mem n cl => return .yield (pre,before.push (← toMem c x base n cl),moves,after,pos,tail)

theorem sent (run : Mem.sendPlan c xs ss addr = .ok (pre,ms,post)) :
    ∃ b : SBatch, forIn xs (#[],#[],[],#[],c.fr.stage,ss) (sending c addr) = .ok b ∧
      b.1.toList.flatten ++ b.2.1.toList.flatten = pre ∧
      b.2.2.1 = ms ∧ b.2.2.2.1.toList.flatten = post := by
  rw [Mem.sendPlan] at run
  dsimp only at run
  obtain ⟨b,scan,last⟩ := Mem.bindOk run
  cases last
  exact ⟨_,scan,rfl,rfl,rfl⟩

structure Destinations (r : Run view l m) (addr : Base) (a : IntRegs) (v : V)
    (lo hi base : Nat) (ss : List CallSlot) : Prop where
  words : ∀ n, .mem n .gpr ∈ ss → Destination r addr a v lo hi base n

variable {out : SBatch}

def Emitted (b : SBatch) (before : Array NativeLower.Code) (moves : Mem.Moves)
    (after : Array NativeLower.Code) (pre : NativeLower.Code) (ms : Mem.Moves)
    (post : NativeLower.Code) : Prop :=
  b.1 = #[] ∧ b.2.1.toList.flatten = before.toList.flatten ++ pre ∧
    b.2.2.1 = ms ++ moves ∧ b.2.2.2.1.toList.flatten = after.toList.flatten ++ post

end LambekX86Proof.Flat.Stitch.Abi
