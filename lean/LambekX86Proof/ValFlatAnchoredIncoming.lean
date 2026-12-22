import LambekX86Proof.ValFlatAnchoredTargets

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
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}

abbrev RBatch := Array NativeLower.Code × Mem.Moves × Array NativeLower.Code × List CallSlot

def receiving (c : Ctx) (base : Base) (d : Nat) (b : RBatch) :
    NativeLower.Result (ForInStep RBatch) := do
  let before := b.1
  let moves := b.2.1
  let after := b.2.2.1
  let rest := b.2.2.2
  match Std.Stream.next? rest with
  | none => pure (.done (before,moves,after,rest))
  | some (s,tail) => do
    match s, c.h[d]?.join with
    | .reg r cl,some (.reg z) => return .yield (before,(r,z,cl.width)::moves,after,tail)
    | .reg r _,_ => return .yield (before.push (← saveCode c d r),moves,after,tail)
    | .mem n cl,some (.reg z) =>
      return .yield (before,moves,after.push (← NativeLower.memory false z base n (wordW c.arch)
        (vecWidth cl)),tail)
    | .mem n cl,some (.spill k ..) =>
      return .yield (before.push (← copyValue c base n .sp (← c.spill k) cl),moves,after,tail)
    | _,_ => throw "invalid incoming slot"

theorem received (run : Mem.receivePlan c ds ss addr = .ok (pre,ms,post)) :
    ∃ b : RBatch, forIn ds (#[],[],#[],ss) (receiving c addr) = .ok b ∧
      b.1.toList.flatten = pre ∧ b.2.1 = ms ∧ b.2.2.1.toList.flatten = post := by
  rw [Mem.receivePlan] at run
  dsimp only at run
  obtain ⟨b,scan,last⟩ := Mem.bindOk run
  cases last
  exact ⟨_,scan,rfl,rfl,rfl⟩

structure Receiving (r : Run view l m) (c : Ctx) (a : IntRegs) (v : V)
    (sp low stop : Nat) : Prop where
  ok : checkFlatX86 view m = true
  member : c.f ∈ m.funcs
  cfg : Copy.Setup c
  arch : c.arch = .x86_64
  rsp : (a.gpr.get .rsp).toNat = sp
  pad : sp%8 = 0
  bank : Spill.Bank low stop c.fr.spills

def Incoming (a : IntRegs) (addr : Base) (lo hi base : Nat) (ss : List CallSlot) :=
  ∀ n, .mem n .gpr ∈ ss → (addr = .sp ∨ addr = .incoming) ∧ AtBase addr a base ∧
    (base+n)%8 = 0 ∧ base+n+8 ≤ 2^47 ∧ (base+n+8 ≤ lo ∨ hi ≤ base+n)

theorem Receiving.destination {k : Nat} (ctx : Receiving r c a v sp low stop)
    (slot : c.fr.spills[k]? = some off) :
    Destination r .sp a v (sp+low) (sp+stop) sp off := by
  obtain ⟨l,pad,h⟩ := ctx.bank.word _ _ slot
  have := ctx.pad
  exact ⟨⟨ctx.rsp⟩,by decide,fun h => False.elim (h rfl),by omega,by omega,by omega⟩

variable {out : RBatch}

def InPlan (r : Run view l m) (f : FlatFunc) (c : Ctx) (a : IntRegs) (v : V)
    (sp low stop : Nat) (ds : List Nat) (ws : List U64) (out : RBatch)
    (before : Array NativeLower.Code) (moves : Mem.Moves) (after : Array NativeLower.Code) :=
  ∃ ts pre ms post, Targets c ds ts ∧ Scatter r f a v (sp+low) (sp+stop) sp ts ws pre ms post ∧
    out.1.toList.flatten = before.toList.flatten ++ pre ∧ out.2.1 = ms ++ moves ∧
    out.2.2.1.toList.flatten = after.toList.flatten ++ post

end LambekX86Proof.Flat.Stitch.Abi
