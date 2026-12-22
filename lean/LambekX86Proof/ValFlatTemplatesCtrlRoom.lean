import LambekX86Proof.ValFlatTemplatesCtrlKeys
import LambekX86Proof.ValFlatTemplatesCtrlDispatch
import LambekX86Proof.ValFlatProofControl

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.RegAlloc

variable {top : U64} {y : V} {s : MSSAState} {fn : MSSAFunc} {pt : Point}
  {fr : NativeLower.Frame} {img : ImageOffsets} {root : U64} {map : HeapMap}

structure Mapped (c : Context) (top : U64) (v : V) : Prop where
  bias : c.base % 4 = 0
  low : c.base+c.layout.roAddr+c.layout.roBytes.length < 2^47
  ro : PointsTo v.kernel.space c.fp v.mem .read (c.base+c.layout.roAddr) c.layout.roBytes
  roBelow : c.base+c.layout.roAddr+c.layout.roBytes.length+16 ≤ top.toNat
  textBelow : c.base+c.view.baseVaddr+c.view.textBytes.length+16 ≤ top.toNat
  aligned : top.toNat % 8 = 0

private theorem slotAddr (size : n = 8 ∨ n = 16) (enough : 16 ≤ top.toNat) :
    (top - BitVec.ofNat 64 n).toNat = top.toNat - n := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_sub_of_not_usubOverflow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.usubOverflow,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  omega

private structure Ready (c : Context) (top : U64) (v : V) : Prop where
  mapped : Mapped c top v
  code : Code c.view c.base c.fp v
  apart : v.kernel.space.Apart
  pushes : Scratch c.fp v (top.toNat-24) top.toNat

private theorem Ready.after (h : Ready c top v) (changeV : Changes top v y) : Ready c top y := by
  induction changeV with
  | refl => exact h
  | push word n size =>
    have below := h.mapped.roBelow
    have text := h.mapped.textBelow
    have eq := slotAddr size (show 16 ≤ top.toNat by omega)
    refine ⟨{ h.mapped with ro := ?_ },⟨?_,h.code.low⟩,h.apart,h.pushes.changeMem _⟩
    · exact h.mapped.ro.store_outside h.apart (.inl (by rw [eq]; omega))
    · exact h.code.text.store_outside h.apart (.inl (by rw [eq]; omega))
  | trans _ _ left right => exact right (left h)

theorem dispatch_room
    (rel : FlatStackRel c.view c.base img c.prog fn pt fr root c.fp map s a v)
    (image : Mapped c (a.gpr.get .rsp) v)
    (changeV : Changes (a.gpr.get .rsp) v y) : Room c (a.gpr.get .rsp) y := by
  let top := a.gpr.get .rsp
  have h := Ready.after ⟨image,rel.code,rel.apart,rel.room.pushes⟩ changeV
  have limit : top.toNat ≤ taskSize := rel.room.low
  unfold taskSize pageBytes at limit
  have below : 24 ≤ top.toNat := rel.room.headroom
  have al : top.toNat % 8 = 0 := image.aligned
  refine ⟨h.code,h.apart,Nat.le_trans (by decide : 16 ≤ 24) below,?_,
    fun _ _ _ => Link.mapped (Link.unique_keys c) image.bias image.low h.mapped.ro⟩
  intro n size
  have eq := slotAddr size (show 16 ≤ top.toNat by omega)
  have scratch : Scratch c.fp y (top.toNat-24) top.toNat := h.pushes
  obtain ⟨bs,len,rd,wr⟩ := scratch.slotBytes (j := top.toNat - n) 8 (by omega) (by omega)
  refine ⟨bs,?_⟩
  change Slot _ _ (top - BitVec.ofNat 64 n) _
  constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega

end Ctrl
end LambekX86Proof.Flat
