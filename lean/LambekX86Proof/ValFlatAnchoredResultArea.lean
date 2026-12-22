import LambekX86Proof.ValFlatAnchoredFields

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

structure ResultArea (r : Run view l m) (f : FlatFunc) (c : Ctx) (a : IntRegs)
    (v : V) (lo pos base hi : Nat) : Prop where
  ptr : (a.gpr.get .r10).toNat = base
  align : base%8 = 0
  mapped : v.kernel.stack.low * pageBytes ≤ base
  order : lo ≤ pos
  stop : pos ≤ base
  high : hi ≤ r.x.rsp
  hidden : Material r f a v lo hi .r10 (a.gpr.get .r10) (indirect c)
  space : 8 ≤ (requirements m c.f).stage →
    let la := (a.gpr.get .rsp).toNat+c.fr.stage
    lo ≤ la ∧ la+8 ≤ pos ∧ la%8 = 0

def FieldWrite (r : Run view l m) (cursor lo pos base hi n : Nat)
    (v y : V) (w : U64) :=
  Stores r.fp r.x.frames r.x.rsp cursor lo hi v y ∧
  Interval r.fp v y pos (base+n) ∧ Word r.fp y (base+n) w

theorem ResultArea.put (area : ResultArea r f c a v lo pos base hi)
    (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi y)
    (same : Still a b) (prior : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (pad : n%8 = 0) (endAt : base+n+8 ≤ hi)
    (held : b.gpr.get (reg src) = w)
    (span : AtCode (r.context f mem) i j (Mem.writeSlot src Sret n))
    (ip : b.rip = pc view r.base i)
    (k : ∀ z, FieldWrite r cursor lo pos base hi n y z w →
      r.block Q {b with rip := pc view r.base j} z) : r.block Q b y := by
  have ptr : AtBase Sret b base :=
    (show AtBase Sret a base from ⟨area.ptr⟩).preserve (same _ (by decide))
  have start := Nat.le_trans area.order area.stop
  have := area.align
  refine store path room ptr (fun _ => Nat.le_trans (Abi.mapped prior) area.mapped)
    (by omega) endAt (by omega) span ip ?_
  intro z write eq
  refine k z ⟨.cons (by rw [eq]; omega) (by rw [eq]; exact endAt) write .refl,
    fun _ bound => write.below (by rw [eq]; exact bound),?_⟩
  rw [← held,← eq]
  exact write.held

theorem ResultArea.replay (area : ResultArea r f c a v lo pos base hi)
    (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi y)
    (same : Still a b) (prior : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (pad : n%8 = 0) (endAt : base+n+8 ≤ hi)
    (size : 8 ≤ (requirements m c.f).stage) (held : b.gpr.get (reg src) = w)
    (span : AtCode (r.context f mem) i j
      (Mem.writeSlot src .sp c.fr.stage ++ replaySlot c n))
    (ip : b.rip = pc view r.base i)
    (k : ∀ u z, u.rip = pc view r.base j → Still a u → FieldWrite r cursor lo pos base hi n y z w →
      r.block Q u z) : r.block Q b y := by
  obtain ⟨mid,hd,tl⟩ := cut span
  obtain ⟨left,right,al⟩ := area.space size
  have endp := area.stop
  have low := area.high
  have spEq : AtBase .sp b (a.gpr.get .rsp).toNat :=
    (show AtBase .sp a (a.gpr.get .rsp).toNat from ⟨rfl⟩).preserve same.stable.rsp
  refine store path room spEq (fun ne => (ne rfl).elim) left (by omega) al hd ip ?_
  intro z write eq
  have one : Stores r.fp r.x.frames r.x.rsp cursor lo hi y z :=
    .cons (by rw [eq]; exact left) (by rw [eq]; omega) write .refl
  have room' := room.advance one
  have all := prior.trans one
  unfold replaySlot at tl
  obtain ⟨idx,get,rest⟩ := cut tl
  obtain ⟨idx',read,save⟩ := cut rest
  refine area.hidden.load (b := {b with rip := pc view r.base mid})
    ⟨same.stable.rsp,same.stable.rbp⟩ all room'.code get rfl ?_
  intro flags
  have res : Still a (b.set .r10 (a.gpr.get .r10)) := by
    intro g ne
    change (b.gpr.set _ _).get _ = _
    rw [Table.get_set']
    split
    · subst g; rfl
    exact same _ ne
  have bound := room'.ambient.reservation.pages.low
  unfold taskSize pageBytes at bound
  have staged : Material r f a z (a.gpr.get .rsp).toNat (a.gpr.get .rsp).toNat .r11 w
      (Mem.readSlot .r11 .sp c.fr.stage) :=
    .read (addr := .sp) (base := (a.gpr.get .rsp).toNat) (n := c.fr.stage) (.inl rfl)
      ⟨rfl⟩ al (by omega) (.inr (Nat.le_add_right ..)) (by rw [← held,← eq]; exact write.held)
  let d := {b.set .r10 (a.gpr.get .r10) with rip := pc view r.base idx,flags}
  refine staged.load (b := d) (cursor := cursor) ⟨res.stable.rsp,res.stable.rbp⟩ .refl room'.code read rfl ?_
  intro flags'
  let u := {d.set .r11 w with rip := pc view r.base idx',flags := flags'}
  have final : Still a u := res.trans (fun _ ne => (Table.get_set' ..).trans (ite_eq_right ne))
  refine area.put (b := u) (src := .r11) path room' final all pad endAt
    (Table.get_set_self ..) save rfl ?_
  intro z' effect
  exact k _ z' rfl final ⟨one.trans effect.1,fun l h pt =>
    effect.2.1 l h (write.above (by rw [eq]; omega) pt),effect.2.2⟩

end LambekX86Proof.Flat.Stitch.Abi
