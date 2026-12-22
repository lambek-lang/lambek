import LambekX86Proof.ValFlatAnchoredProduce
import LambekX86Proof.ValFlatAnchoredLeave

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
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}

theorem ten (val : U64) (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (regs : RegsRel fp v a core fn fr sp xs) : RegsRel fp v (a.set .r10 val) core fn fr sp xs := by
  intro x hit
  obtain ⟨z,w,loc,get,bits,hw,read⟩ := regs _ hit
  refine ⟨z,w,loc,get,bits,hw,?_⟩
  cases loc with
  | reg g =>
    obtain ⟨g,rfl,good,_⟩ := Hint.located (x := x) (g := g) ok member (by simp [regAt,hw])
    exact (Alu.read_other (d := .r10) good.2.1 _ val).trans read
  | spill _ bank => cases bank <;> exact read
  | _ => exact read

theorem Still.callee (h : Still a b) : PreservesCallee a b := by
  intro g cs
  exact h _ (by intro eq; rw [eq] at cs; simp [CalleeSaved] at cs)

theorem Outside.callee (ok : Slots limit ss) (h : Outside a b ss) : PreservesCallee a b := by
  intro g cs
  have one (u : X86Reg) (eq : g = reg u) : b.gpr.get g = a.gpr.get g := by
    subst g
    apply h
    · intro eq; subst u; exact (by unfold CalleeSaved; decide : ¬ CalleeSaved (reg .r11)) cs
    exact fun hit => (ok.reg hit).free.2.2 cs
  rcases cs with h|h|h|h|h|h
  · exact one .rbx h
  · exact one .rbp h
  · exact one .r12 h
  · exact one .r13 h
  · exact one .r14 h
  exact one .r15 h

theorem Fields.run (plan : Fields r f c (a.set .r10 ptr) v lo hi ss ws code)
    (area : ResultArea r f c (a.set .r10 ptr) v lo pos ptr.toNat hi)
    (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi v)
    (slots : Slots limit ss) (upper : ptr.toNat+limit ≤ hi)
    (span : AtCode (r.context f mem) i j (indirect c ++ code)) (ip : a.rip = pc view r.base i)
    (k : ∀ u z, u.rip = pc view r.base j → PreservesCallee a u →
      u.gpr.get .rsp = a.gpr.get .rsp → Packet r.fp z u ptr.toNat ss ws →
      Stores r.fp r.x.frames r.x.rsp cursor lo hi v z → Interval r.fp v z pos ptr.toNat →
      r.block Q u z) : r.block Q a v := by
  obtain ⟨mid,get,tl⟩ := cut span
  refine area.hidden.load (cursor := cursor) ⟨rfl,rfl⟩ .refl room.code get ip ?_
  intro flags
  refine plan.execute area path room (fun _ _ => rfl) .refl slots upper
    (off := 0) (fun _ _ => Nat.zero_le _) tl rfl ?_
  intro d z rip same packet writes keep
  refine k _ _ rip ?_ same.stable.rsp packet writes keep
  intro g cs
  have ne : g ≠ .r10 := by intro eq; rw [eq] at cs; simp [CalleeSaved] at cs
  exact (same.callee _ cs).trans ((Table.get_set' ..).trans (ite_eq_right ne))

theorem hiddenMapped (res : Reservation fp v first top cursor)
    (guarded : StackGuard v) (lo : cursor ≤ base) (held : Word fp v base ptr) :
    v.kernel.stack.low * pageBytes ≤ base := by
  have len := toBytes8 ptr
  cases eq : ptr.toBytes with
  | nil => rw [eq] at len; contradiction
  | cons hd tl =>
    unfold Word at held
    rw [eq] at held
    obtain ⟨_,found,_⟩ := held.head
    obtain ⟨_,hit,_⟩ := lookupPage (v := v) found
    apply Nat.le_of_not_gt
    intro miss
    have := guarded.gap (base/pageBytes) (by unfold pageBytes at *; omega) (by rw [hit]; rfl)
    have := guarded.guardPos
    have := res.near
    unfold pageBytes at *
    omega

end LambekX86Proof.Flat.Stitch.Abi
