import LambekX86Proof.ValFlatAnchoredLinear
import LambekX86Proof.ValFlatTemplatesMemEmit

/-! A partially initialized copy area. Its offset bounds cover both
spills and the cycle slot. Only the source word has to be present. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {a b : IntRegs} {v y : V} {i j cursor low limit : Nat}
  {src dst u : Cell} {sp w z : U64} {xs : NativeLower.Code} {Q : Post}

def Place (low limit : Nat) (u : Cell) :=
  Mem.Fits limit u ∧ ∀ n, u = .stack n → low ≤ n

structure Space (r : Run view l m) (t : MSSAState) (a : IntRegs) (v : V)
    (sp : U64) (cursor low limit : Nat) : Prop where
  ambient : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v
  code : Code view r.base r.fp v
  fixed : a.gpr.get .rsp = sp
  aligned : sp.toNat % 8 = 0
  above : cursor ≤ sp.toNat + low
  below : r.base+view.baseVaddr+view.textBytes.length ≤ sp.toNat + low
  room : sp.toNat + limit ≤ r.x.rsp

theorem Space.legal {n : Nat} (room : Space r t a v sp cursor low limit)
    (fit : Mem.Fits limit (.stack n)) :
    (cellAddr sp n).toNat = sp.toNat+n ∧ Legal .u64 (plus a .rsp n) := by
  have high := room.ambient.reservation.pages.low
  unfold taskSize pageBytes at high
  have := room.room
  have eq := cellNat (sp := sp) (by omega) fit
  refine ⟨eq,?_⟩
  have al := room.aligned
  have addr : plus a .rsp n = cellAddr sp n := by rw [← room.fixed]; rfl
  rw [addr]
  unfold Mem.Fits at fit
  constructor
  · rw [eq]; omega
  rw [eq]; change _ % 8 = 0; omega

theorem Space.next (room : Space r t a v sp cursor low limit)
    (fixed : b.gpr.get .rsp = sp)
    (writes : Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y) :
    Space r t b y sp cursor low limit := by
  refine {room with fixed,code := writes.code room.code room.below,ambient := ?_}
  have before := room.ambient
  clear room
  induction writes with
  | refl => exact before
  | cons _ _ head _ ih => exact ih (before.write head)

theorem keepWord {fp : Footprint} {first top n : Nat}
    (write : StackWrite fp v y first top cursor (cellAddr sp n) w)
    (bound : sp.toNat+limit ≤ 2^47) (fit : Mem.Fits limit (.stack n))
    (ok : Mem.Fits limit u) (ne : Mem.Distinct u (.stack n)) (val : Contains fp sp a v z u) :
    Contains fp sp a y z u := by
  cases u with
  | cpu => exact val
  | stack k =>
    rw [Contains] at val ⊢
    have x := cellNat bound fit
    have h := cellNat bound ok
    unfold Mem.Fits at fit ok
    change k ≠ n at ne
    by_cases lt : k < n
    · exact write.below (by rw [toBytes8]; omega) val
    exact write.above (by omega) val

theorem operationLine (lower : operation src dst = .ok xs) : Listing.Linear xs := by
  cases src <;> cases dst
  · exact Listing.Linear.mov (w := .v128) lower
  all_goals cases lower; rfl

end LambekX86Proof.Flat.Stitch.Copy
