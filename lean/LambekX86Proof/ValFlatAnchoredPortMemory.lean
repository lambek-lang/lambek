import LambekX86Proof.ValFlatTemplatesMemCopy
import LambekX86Proof.ValFlatAnchoredSiteSave

/-! Addressing for ABI words. Outgoing slots can still be pending.
Writes into a caller's incoming or indirect result area are mapped. -/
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

structure AtBase (addr : NativeLower.Base) (a : IntRegs) (base : Nat) : Prop where
  start : (a.gpr.get (reg (Mem.baseReg addr))).toNat + Mem.offset addr 0 = base

structure Region (r : Run view l m) (state : MSSAState) (cursor lo hi : Nat) (v : V) : Prop where
  ambient : Ambient r.fp r.x.frames r.x.rsp cursor state.ioLog v
  code : Code view r.base r.fp v
  low : cursor ≤ lo
  below : r.base+view.baseVaddr+view.textBytes.length ≤ lo
  high : hi ≤ r.x.rsp

theorem Region.advance (room : Region r state cursor lo hi v)
    (writes : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y) :
    Region r state cursor lo hi y := by
  induction writes with
  | refl => exact room
  | cons left _ store _ ih =>
    exact ih {room with
      ambient := room.ambient.write store
      code := store.code room.code (Nat.le_trans room.below left)}

theorem AtBase.plus (h : AtBase addr a base) (bound : base+n+8 ≤ 2^47) :
    (Mem.slotAddr a addr n).toNat = base+n := by
  have eq : Mem.offset addr n = Mem.offset addr 0 + n := by
    unfold Mem.offset
    split <;> omega
  have := h.start
  rw [Mem.slotAddr,Mem.plus,Bits.toNat,Bits.ofInt,BitVec.ofInt_natCast,BitVec.toNat_add,
    BitVec.toNat_ofNat,eq]
  change ((a.gpr.get (reg (Mem.baseReg addr))).toNat + (Mem.offset addr 0 + n)%2^64)%2^64 = _
  omega

theorem AtBase.preserve (h : AtBase addr a base)
    (same : b.gpr.get (reg (Mem.baseReg addr)) = a.gpr.get (reg (Mem.baseReg addr))) :
    AtBase addr b base := ⟨by rw [same,h.start]⟩

theorem knownWrite (a : IntRegs) {p : U64} (res : Reservation fp v first top cursor)
    (lo : cursor ≤ p.toNat) (mapped : v.kernel.stack.low * pageBytes ≤ p.toNat)
    (fit : p.toNat+8 ≤ top) (al : p.toNat%8 = 0) (word : U64) :
    (∃ old, Slot fp v p old) ∧ StackWrite fp v (storeAt v p word) first top cursor p word := by
  have probe := res.probe lo fit al
  obtain ⟨bs,len,rd,wr⟩ := res.pages.mapped.slotBytes 8 mapped fit
  have high := res.pages.low
  unfold taskSize pageBytes at high
  have slot : Slot fp v p bs := ⟨by omega,al,rd,wr,len⟩
  have stored : Stored fp v first top p word a a (storeAt v p word) :=
    ⟨v,.inl rfl,rfl,rfl,fun _ l => (res.pages.mapped.changeMem (storeAt v p word).mem) _ (Nat.le_trans mapped l),
      slot.saved res.pages.apart word⟩
  exact ⟨⟨_,slot⟩,(res.write probe lo stored).2⟩

theorem store (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi v) (atBase : AtBase addr a base)
    (mapped : addr ≠ .sp → v.kernel.stack.low * pageBytes ≤ base)
    (left : lo ≤ base+n) (right : base+n+8 ≤ hi) (al : (base+n)%8 = 0)
    (span : AtCode (r.context f mem) i j (Mem.writeSlot src addr n))
    (ip : a.rip = pc view r.base i)
    (k : ∀ y, StackWrite r.fp v y r.x.frames r.x.rsp cursor
        (Mem.slotAddr a addr n) (a.gpr.get (reg src)) →
      (Mem.slotAddr a addr n).toNat = base+n →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  have limit := room.ambient.reservation.pages.low
  unfold taskSize pageBytes at limit
  have start := room.low
  have stop := room.high
  have eq := atBase.plus (n := n) (by omega)
  by_cases same : addr = .sp
  · subst addr
    have pos : (a.gpr.get .rsp).toNat = base := atBase.start
    exact Run.storeWord (src := src) (off := n) path room.ambient room.code span ip
      (by omega) (by omega) (by omega) fun y write => k y write eq
  have here := mapped same
  obtain ⟨⟨old,slot⟩,write⟩ := knownWrite a (p := Mem.slotAddr a addr n)
    room.ambient.reservation (by omega) (by omega) (by omega) (by omega) (a.gpr.get (reg src))
  exact (LinuxBlock.ofBlock (Mem.saveWord r.ready room.code ip (r := src) (b := Mem.baseReg addr)
    (off := Mem.offset addr n) (Ctrl.window span) (old := old) slot (Q := r.block Q)
    (.done (k _ write eq)))).seq fun _ _ h => h

end LambekX86Proof.Flat.Stitch.Abi
