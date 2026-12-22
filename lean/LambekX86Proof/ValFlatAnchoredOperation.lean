import LambekX86Proof.ValFlatAnchoredCell

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {a b : IntRegs} {v y : V} {i j cursor low limit : Nat}
  {src dst u : Cell} {sp w z : U64} {xs : NativeLower.Code} {Q : Post}

theorem Space.write {n : Nat} {s : X86Reg} (room : Space r t a v sp cursor low limit)
    (path : Reached view l m r.base t) (slot : Place low limit (.stack n))
    (span : AtCode (r.context f mem) i j (writeSlot s .sp n))
    (ip : a.rip = pc view r.base i)
    (k : ∀ y, Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      Contains r.fp sp a y (a.gpr.get (reg s)) (.stack n) →
      (∀ u z, Mem.Fits limit u → Mem.Distinct u (.stack n) → Contains r.fp sp a v z u →
        Contains r.fp sp a y z u) →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  obtain ⟨eq,_⟩ := room.legal slot.1
  have before := room.above
  have fit := slot.1
  have start := slot.2 _ rfl
  have pad := room.aligned
  have endAt := room.room
  have high := room.ambient.reservation.pages.low
  unfold taskSize pageBytes at high
  unfold Mem.Fits at fit
  refine Run.storeWord (src := s) (off := n) path room.ambient room.code span ip
    (by rw [room.fixed]; omega) (by rw [room.fixed]; omega) (by rw [room.fixed]; omega) ?_
  intro y write
  rw [room.fixed] at write
  change StackWrite _ _ _ _ _ _ (cellAddr sp n) _ at write
  exact k y (.cons (by omega) (by omega) write .refl) write.held
    fun _ _ => keepWord write (by omega) slot.1

theorem Space.execute (room : Space r t a v sp cursor low limit)
    (path : Reached view l m r.base t) (fs : Place low limit src) (fd : Place low limit dst)
    (val : Contains r.fp sp a v w src)
    (lower : operation src dst = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i)
    (k : ∀ b y, b.rip = pc view r.base j → b.gpr.get .rsp = sp →
      Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      Contains r.fp sp b y w dst →
      (∀ u z, Mem.Fits limit u → Clear src dst u → Contains r.fp sp a v z u →
        Contains r.fp sp b y z u) →
      r.block Q b y) : r.block Q a v := by
  have fixed (g : X86Reg) (h : Mem.Fits limit (.cpu g)) :
      (a.set (reg g) w).gpr.get .rsp = sp :=
    ((Table.get_set' ..).trans (ite_eq_right (Ne.symm h))).trans room.fixed
  cases src <;> cases dst
  · rename_i s d
    change a.gpr.get (reg s) = w at val
    subst w
    refine (LinuxBlock.ofBlock (Mem.mov r.ready room.code ip (sz := .v128) (r := d) (b := s)
      lower (Ctrl.window span) (Q := r.block Q) (.done ?_))).seq fun _ _ h => h
    exact k _ _ rfl (fixed d fd.1) .refl (Table.get_set_self ..) fun _ _ _ cl pre => pre.set cl.1
  · rename_i s n
    cases lower
    change a.gpr.get (reg s) = w at val
    subst w
    exact room.write (s := s) path fd span ip fun y written held keep =>
      k _ y rfl room.fixed written held fun u z fit cl pre => keep u z fit cl.1 pre
  · rename_i n d
    cases lower
    have read : Contains r.fp (a.gpr.get .rsp) a v w (.stack n) := room.fixed.symm ▸ val
    refine (LinuxBlock.ofBlock (loadWord r.ready room.code ip (r := d) (b := .rsp) (off := n)
      (Ctrl.window span) (room.legal fs.1).2 (y := w) read (Q := r.block Q) (.done ?_))).seq
        fun _ _ h => h
    exact k _ _ rfl (fixed d fd.1) .refl (Table.get_set_self ..) fun _ _ _ cl pre => pre.set cl.1
  rename_i n m
  rw [memCopyCode (m := n) (n := m) (src := .sp) (dst := .sp) lower] at span
  obtain ⟨mid,hd,tl⟩ := cut span
  have read : Contains r.fp (a.gpr.get .rsp) a v w (.stack n) := room.fixed.symm ▸ val
  refine (LinuxBlock.ofBlock (loadWord r.ready room.code ip (r := .r11) (b := .rsp) (off := n)
    (Ctrl.window hd) (room.legal fs.1).2 (y := w) read (Q := r.block Q) (.done ?_))).seq
      fun _ _ h => h
  let b := {a.set .r11 w with rip := pc view r.base mid}
  have eq : b.gpr.get .rsp = sp := fixed .r11 (by change reg .r11 ≠ .rsp; decide)
  refine (room.next eq .refl).write (s := .r11) path fd tl rfl ?_
  intro y writes held keep
  erw [show b.gpr.get (reg .r11) = w from Table.get_set_self ..] at held
  exact k _ _ rfl eq writes held fun u z fit cl pre =>
    keep u z fit cl.1 (pre.set (r := .r11) (cl.2 n m rfl rfl))

end LambekX86Proof.Flat.Stitch.Copy
