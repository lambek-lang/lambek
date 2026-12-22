import LambekX86Proof.ValFlatAnchoredResultArea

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
variable {out : SretBatch} {pos endp : Nat}

theorem Fields.execute (plan : Fields r f c a v lo hi ss ws code)
    (area : ResultArea r f c a v lo pos base hi)
    (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi y)
    (same : Still a b) (prior : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (slots : Slots limit ss) (upper : base+limit ≤ hi)
    (lower : ∀ n, .mem n .gpr ∈ ss → off ≤ n)
    (span : AtCode (r.context f mem) i j code) (ip : b.rip = pc view r.base i)
    (k : ∀ u z, u.rip = pc view r.base j → Still a u → Packet r.fp z u base ss ws →
      Stores r.fp r.x.frames r.x.rsp cursor lo hi v z → Interval r.fp y z pos (base+off) →
      r.block Q u z) : r.block Q b y := by
  induction plan generalizing off i b y with
  | nil => exact k b y (by rw [span.empty]; exact ip) same .nil prior (fun _ _ h => h)
  | @direct w src pre ss ws post n supply tail ih | @staged w src pre ss ws post n size supply tail ih =>
    have run : ∀ (u : IntRegs) (z : V) {mid : Nat}, u.rip = pc view r.base mid →
        Still a u → FieldWrite r cursor lo pos base hi n y z w →
        AtCode (r.context f mem) mid j post → r.block Q u z := by
      intro u z mid rip fixed writes rest
      have sep : ∀ k, .mem k .gpr ∈ ss → n+8 ≤ k :=
        fun _ h => (List.pairwise_cons.mp slots.apart).1 _ h
      refine ih (room.advance writes.1) fixed (prior.trans writes.1)
        slots.tail sep rest rip ?_
      intro d z' pc' stable packet stores frame
      have endp := area.stop
      have word := frame (by omega : pos ≤ base+n)
        (by rw [toBytes8]; omega : base+n+w.toBytes.length ≤ base+(n+8)) writes.2.2
      have first := lower n (.head _)
      refine k d z' pc' stable (.cons word packet) stores ?_
      intro kind la bs l h pt
      exact frame l (by omega) (writes.2.1 l (by omega) pt)
    obtain ⟨pad,bound⟩ := slots.stack (.head _)
    simp only [List.append_assoc] at span
    obtain ⟨p,hd,tl⟩ := cut span
    refine supply.get same prior room.code hd ip ?_
    intro d rip stable held
    have same' := same.trans stable
    first
    | rw [← List.append_assoc] at tl
      obtain ⟨_,copy,last⟩ := cut tl
      refine area.replay path room same' prior pad (by omega) size held copy rip ?_
      exact fun _ _ back final effect => run _ _ back final effect last
    | obtain ⟨_,save,last⟩ := cut tl
      refine area.put path room same' prior pad (by omega) held save rip ?_
      exact fun _ effect => run _ _ rfl same' effect last

end LambekX86Proof.Flat.Stitch.Abi
