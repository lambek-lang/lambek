import LambekX86Proof.ValFlatTemplatesCtrlStart

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.RegAlloc
variable {ctx : NativeLower.Ctx} {rs prev : List NativeReg} {xs : NativeLower.Code}
  {entry b : IntRegs} {fr : NativeLower.Frame} {top : U64} {pt : Point}
  {off site : Nat} {save : Bool}


def Callees (rs : List NativeReg) : Prop :=
  ∀ x ∈ rs, ∃ r, x = NativeReg.x86Gpr r ∧ CalleeSaved (reg r)

def sequence (fr : NativeLower.Frame) (save : Bool) (rs : List NativeReg) :=
  NativeLower.concat rs fun x => do
    let some n := fr.saved.lookup x | throw "unassigned callee save"
    return NativeLower.slot save x n

theorem protect_eq :
    NativeLower.protect ctx site save = sequence ctx.fr save
      (((if save then ctx.f.shrinkWrap.saves else ctx.f.shrinkWrap.restores).lookup site).getD []) :=
  rfl

theorem head_slot {x}
    (ok : Callees (x::rs)) (plan : sequence fr save (x::rs) = .ok xs) :
    ∃ r n rest, x = .x86Gpr r ∧ CalleeSaved (reg r) ∧ fr.saved.lookup x = some n ∧
      sequence fr save rs = .ok rest ∧ xs = NativeLower.slot save x n ++ rest := by
  obtain ⟨r,eq,cal⟩ := ok x (.head _)
  have cons : sequence fr save (x::rs) = (do
      let some n := fr.saved.lookup x | throw "unassigned callee save"
      return NativeLower.slot save x n ++ (← sequence fr save rs)) := by
    unfold sequence NativeLower.concat
    rw [List.mapM_cons]
    cases fr.saved.lookup x with
    | none => rfl
    | some n =>
      generalize h : (List.mapM _ rs : Except String (List NativeLower.Code)) = a
      cases a <;> rfl
  rw [cons] at plan
  cases h : fr.saved.lookup x with
  | none => rw [h] at plan; contradiction
  | some n =>
    rw [h] at plan
    cases t : sequence fr save rs with
    | error => rw [t] at plan; contradiction
    | ok rest =>
      rw [t] at plan
      exact ⟨r,n,rest,eq,cal,rfl,rfl,(Except.ok.inj plan).symm⟩

def addrAt (top : U64) (off : Nat) := top + Bits.ofInt 64 (Int.ofNat off)

structure SaveArea (c : Context) (fr : NativeLower.Frame) (top : U64) (v : V) : Prop where
  code : Code c.view c.base c.fp v
  apart : v.kernel.space.Apart
  aligned : top.toNat % 8 = 0
  low : top.toNat + fr.spec.bytes < 2^47
  below : c.base+c.view.baseVaddr+c.view.textBytes.length ≤ top.toNat
  room : Scratch c.fp v top.toNat (top.toNat+fr.spec.bytes)
  slots : ∀ x n, fr.saved.lookup x = some n → n % 8 = 0 ∧ n+8 ≤ fr.spec.bytes

theorem saveArea_frame {fn h slots target} (code : Code c.view c.base c.fp v)
    (apart : v.kernel.space.Apart) (aligned : (a.gpr.get .rsp).toNat % 8 = 0)
    (below : c.base+c.view.baseVaddr+c.view.textBytes.length ≤ (a.gpr.get .rsp).toNat)
    (frame : FrameRel c.prog c.fp v h fn pt fr slots entry a target) :
    SaveArea c fr (a.gpr.get .rsp) v := by
  refine ⟨code,apart,aligned,?_,below,frame.frame,frame.saveSlots⟩
  have := frame.ret.low
  cases link : fr.link with
  | false => obtain ⟨zero,sp,_⟩ := frame.leaf link; rw [zero,sp,Nat.add_zero]; assumption
  | true => obtain ⟨bp,_,_,_,_,stop⟩ := frame.linked link; omega

theorem SaveArea.slot {x} (area : SaveArea c fr top v) (atSlot : fr.saved.lookup x = some off) :
    (addrAt top off).toNat = top.toNat+off ∧ ∃ old, Slot c.fp v (addrAt top off) old := by
  obtain ⟨al,stop⟩ := area.slots _ _ atSlot
  have := area.aligned
  have := area.low
  have eq : (addrAt top off).toNat = top.toNat+off := by
    rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    change (top.toNat + off%2^64)%2^64 = _
    omega
  obtain ⟨bs,len,rd,wr⟩ := area.room.slotBytes (j := top.toNat+off) 8 (by omega) (by omega)
  exact ⟨eq,bs,by constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega⟩

theorem SaveArea.write {x} (area : SaveArea c fr top v)
    (atSlot : fr.saved.lookup x = some off) (word : U64) :
    SaveArea c fr top (storeAt v (addrAt top off) word) := by
  have eq := (area.slot atSlot).1
  have := area.below
  exact {area with room := area.room.changeMem _,code :=
    ⟨area.code.text.store_outside area.apart (.inl (by rw [eq]; omega)),area.code.low⟩}

theorem uniqueWord {x y : U64}
    (h : PointsTo v.kernel.space c.fp v.mem .read n x.toBytes)
    (g : PointsTo v.kernel.space c.fp v.mem .read n y.toBytes) : x = y := by
  have same : x.toBytes = y.toBytes := by
    apply List.ext_getElem
    · rw [toBytes8,toBytes8]
    intro i a b
    obtain ⟨_,u,p,_⟩ := h.byte _ _ (List.getElem?_eq_getElem a)
    obtain ⟨_,w,q,_⟩ := g.byte _ _ (List.getElem?_eq_getElem b)
    cases AddressSpace.address_unique u w
    exact p.symm.trans q
  have val := congrArg (Bits.ofBytes 64) same
  rwa [Encode.ofBytes_toBytes (by decide),Encode.ofBytes_toBytes (by decide),
    Encode.zext_self,Encode.zext_self] at val

end Ctrl
end LambekX86Proof.Flat
