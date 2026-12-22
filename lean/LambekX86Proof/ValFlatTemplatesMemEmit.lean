import LambekX86Proof.ValFlatTemplatesMemHome

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {sp x : U64} {size captures : Nat} {s d : Cell}
  {c : NativeLower.Ctx} {xs : NativeLower.Code}

theorem emitHome {fromHome toHome : NativeLower.HomeSlot}
    (ready : ReadyHost e h .any launch W) (ar : Arena view base fp sp size a v)
    (rip : a.rip = pc view base i) (arch : c.arch = .x86_64)
    (src : physical c.fr.stage captures fromHome = some s)
    (dst : physical c.fr.stage captures toHome = some d)
    (fs : Fits size s) (fd : Fits size d) (val : Contains fp sp a v x s)
    (lower : NativeLower.emitHome c captures (fromHome,toHome,.gpr) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ (b : IntRegs) (y : V), b.rip = pc view base j →
      Arena view base fp sp size b y → Contains fp sp b y x d →
      (∀ u z, Fits size u → Clear s d u → Contains fp sp a v z u → Contains fp sp b y z u) →
      Block h.config fp W goal Q b y) : Block h.config fp W goal Q a v := by
  rw [emitHomeCode arch src dst] at lower
  have ptr (n : Nat) : plus a .rsp n = cellAddr sp n := by
    unfold plus cellAddr
    rw [← ar.fixed]; rfl
  cases s <;> cases d
  · rename_i r t
    change a.gpr.get (reg r) = x at val
    subst x
    exact mov ready ar.text rip (r := t) (b := r) (sz := .v128) lower win
      (k _ _ rfl (ar.set (r := t) fd) (Table.get_set_self ..) fun _ _ _ cl pre => pre.set cl.1)
  · rename_i r n
    cases lower
    obtain ⟨old,slot⟩ := ar.slot fd
    change a.gpr.get (reg r) = x at val
    subst x
    refine saveWord ready ar.text rip (r := r) (b := .rsp) (off := n) win
      (old := old) (by rw [ptr]; exact slot) ?_
    rw [ptr]
    exact k _ _ rfl (ar.write fd) (slot.saved ar.apart _)
      fun _ _ f cl pre => pre.write ar f fd cl.1
  · rename_i n r
    cases lower
    obtain ⟨_,slot⟩ := ar.slot fs
    exact loadWord ready ar.text rip (r := r) (b := .rsp) (off := n) win
      (by rw [ptr]; exact ⟨slot.low,slot.aligned⟩) (y := x) (by rw [ptr]; exact val)
      (k _ _ rfl (ar.set (r := r) fd) (Table.get_set_self ..) fun _ _ _ cl pre => pre.set cl.1)
  · rename_i m n
    obtain ⟨_,fromSlot⟩ := ar.slot fs
    obtain ⟨old,toSlot⟩ := ar.slot fd
    have eq (n) : slotAddr a .sp n = cellAddr sp n := ptr n
    refine memCopy ready ar.text rip (src := .sp) (dst := .sp) (m := m) (n := n) lower win
      (by rw [eq]; exact ⟨fromSlot.low,fromSlot.aligned⟩) (y := x) (by rw [eq]; exact val)
      (by decide) (old := old) (by rw [eq]; exact toSlot) ar.apart ?_
    rw [eq]
    intro saved
    have ar' := ar.set (r := .r11) (y := x) (pc' := pc view base j) (by decide)
    exact k _ _ rfl (ar'.write fd) saved fun u z f cl pre =>
      (pre.set (r := .r11) (y := x) (cl.2 m n rfl rfl)).write ar' f fd cl.1

end LambekX86Proof.Flat.Mem
