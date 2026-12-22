import LambekX86Proof.ValFlatAnchoredWake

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
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}
  {kind : MCallTarget} {tail : Bool} {target : U64} {key : Nat} {num : UInt64}



theorem Slots.adjust (ok : Slots limit ss) (pad : off % 8 = 0) :
    Slots (off+limit) (ss.map (NativeLower.adjust off)) := by
  constructor
  · intro s hit
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hit
    have allowed := ok.valid _ mem
    cases s with
    | reg _ cl => cases cl <;> exact allowed
    | mem n cl =>
      cases cl <;> try contradiction
      obtain ⟨div,le⟩ := ok.stack mem
      exact ⟨by omega,by omega⟩
  rw [List.pairwise_map]
  apply ok.apart.imp
  intro x y h
  cases x <;> cases y <;> simp only [NativeLower.adjust,CallSlot.Separate] at * <;>
    first | exact h | omega

theorem Packet.adjust (data : Packet fp v a base ss ws)
    (addr : ∀ n, .mem n .gpr ∈ ss → base = sp+off) :
    Packet fp v a sp (ss.map (NativeLower.adjust off)) ws := by
  induction data with
  | nil => exact .nil
  | @cons s ss w ws head tail ih =>
    refine .cons ?_ (ih (fun _ h => addr _ (.tail _ h)))
    cases s with
    | reg g cl => cases g <;> cases cl <;> exact head
    | mem n cl =>
      cases cl <;> try contradiction
      rw [Holds,addr n (.head _),Nat.add_assoc] at head
      exact head

def offsetOf (fr : Frame) (abi : CallABI) := if abi.returnABI == .bare then 0 else fr.result

theorem adjusted (place : Placement fr sp start stop limit caller abi)
    (layout : Spill.Stage fn fr (requirements m fn) start low stop limit)
    (sig : Signature abi) (pad : sp%8 = 0) (hi : sp+limit ≤ 2^47)
    (data : Packet fp v a (startOf caller abi) abi.rets ws)
    (rsp : ((returnedRegs a caller target).gpr.get .rsp).toNat = sp) :
    let slots := abi.rets.map (NativeLower.adjust (offsetOf fr abi))
    Slots (offsetOf fr abi + resultSize abi) slots ∧
    Incoming (returnedRegs a caller target) .sp (sp+low) (sp+stop) sp slots ∧
    Packet fp v (returnedRegs a caller target) sp slots ws := by
  have div : offsetOf fr abi % 8 = 0 := by
    unfold offsetOf
    split
    · rfl
    rw [layout.same,layout.aligned]
  have ok := sig.retSlots.adjust div
  have eq (n) (hit : .mem n .gpr ∈ abi.rets) : startOf caller abi = sp+offsetOf fr abi := by
    rcases sig.result with ⟨_,regs,_⟩|⟨kind,_⟩|⟨kind,_⟩
    · obtain ⟨_,bad⟩ := regs _ hit; contradiction
    · simp [startOf,kind,offsetOf,place.rsp]
    simp [startOf,kind,offsetOf,place.ptr kind]
  refine ⟨ok,?_,Packet.adjust (Packet.preserve data ?_ (fun _ _ _ h => h)) eq⟩
  · intro n hit
    have aligned := (ok.stack hit).1
    obtain ⟨s,mem,addr⟩ := List.mem_map.mp hit
    cases s with
    | reg => contradiction
    | mem x cl =>
      cases addr
      have := eq _ mem
      have := (sig.retSlots.stack mem).2
      have bound := place.upper
      have separate := place.split
      have := layout.spill.saves.bank.le
      unfold endOf at bound separate
      exact ⟨.inl rfl,⟨rsp⟩,by omega,by omega,by omega⟩
  intro x hit
  have ne : reg x ≠ .rsp := mt (Alu.reg_inj (y := .rsp)).mp (sig.retSlots.reg hit).free.1.1
  simp only [returnedRegs,IntRegs.set,Table.get_set',ite_eq_right ne]

end LambekX86Proof.Flat.Stitch.Abi
