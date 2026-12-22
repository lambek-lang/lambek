import LambekX86Proof.ValFlatAnchoredPortData
import LambekX86Proof.ValFlatAnchoredPortMemory
import LambekX86Proof.ValFlatAnchoredLate

/-! Sources for the two straight-line phases surrounding the register
permutation. Stack reads and immutable recipes survive all the writes
to the destination area and changes to allocatable registers. -/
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

structure Stable (a b : IntRegs) : Prop where
  rsp : b.gpr.get .rsp = a.gpr.get .rsp
  rbp : b.gpr.get .rbp = a.gpr.get .rbp

theorem Stable.refl (a : IntRegs) : Stable a a := ⟨rfl,rfl⟩

theorem Stable.trans (h : Stable a b) (next : Stable b u) : Stable a u :=
  ⟨next.rsp.trans h.rsp,next.rbp.trans h.rbp⟩

theorem Stable.baseReg (h : Stable a b) (which : addr = .sp ∨ addr = .incoming) :
    b.gpr.get (reg (Mem.baseReg addr)) = a.gpr.get (reg (Mem.baseReg addr)) := by
  rcases which with rfl|rfl
  · exact h.rsp
  exact h.rbp

theorem earlier {p : U64} (write : StackWrite fp v y first top cursor p w) :
    y.kernel.stack.low ≤ v.kernel.stack.low := by
  obtain ⟨z,path,rfl⟩ := write.path
  rcases path with rfl | grew
  · exact Nat.le_refl _
  change z.kernel.stack.low ≤ _
  rw [grew.same.2.2.2]
  exact Nat.le_of_lt grew.below

theorem mapped (writes : Stores fp first top cursor lo hi v y) :
    y.kernel.stack.low * pageBytes ≤ v.kernel.stack.low * pageBytes := by
  induction writes with
  | refl => exact Nat.le_refl _
  | cons _ _ head _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_right _ (earlier head))

inductive Material (r : Run view l m) (f : FlatFunc) (a : IntRegs) (v : V)
    (lo hi : Nat) (d : X86Reg) (w : U64) : NativeLower.Code → Prop where
  | read {addr base n : _} (which : addr = .sp ∨ addr = .incoming)
      (here : AtBase addr a base) (aligned : (base+n)%8 = 0)
      (bound : base+n+8 ≤ 2^47) (free : base+n+8 ≤ lo ∨ hi ≤ base+n)
      (held : Word r.fp v (base+n) w) :
      Material r f a v lo hi d w (Mem.readSlot d addr n)
  | replay {c core x start low stop code : _}
      (val : Copy.Recipe c core x w) (syms : Mem.Symbols view l f r.base core)
      (bounds : Spill.Bounds c.f c.fr start low stop)
      (aligned : (a.gpr.get .rsp).toNat % 8 = 0)
      (bound : (a.gpr.get .rsp).toNat + c.fr.spec.bytes ≤ 2^47)
      (lower : NativeLower.reloadCode c x (.x86Gpr d) = .ok code) :
      Material r f a v lo hi d w code

theorem Material.linear (src : Material r f a v lo hi d w code) :
    Listing.Linear code := by
  cases src with
  | read => rfl
  | replay val _ _ _ _ lower => exact val.linear lower

theorem Material.load (source : Material r f a v lo hi d w code)
    (stable : Stable a b) (writes : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (text : Code view r.base r.fp y)
    (span : AtCode (r.context f mem) i j code) (ip : b.rip = pc view r.base i)
    (k : ∀ flags, r.block Q {b.set (reg d) w with rip := pc view r.base j,flags} y) :
    r.block Q b y := by
  cases source with
  | @read addr base n which here aligned bound free held =>
    have eq := (here.preserve (stable.baseReg which)).plus bound
    have read : Word r.fp y (base+n) w := by
      rcases free with left|right
      · exact writes.keepBelow (by rw [toBytes8]; exact left) held
      exact writes.above right held
    rw [← eq] at read aligned bound
    exact (LinuxBlock.ofBlock (Mem.loadWord r.ready text ip (r := d) (y := w)
      (b := Mem.baseReg addr) (off := Mem.offset addr n) (Ctrl.window span)
      ⟨by change (Mem.slotAddr b addr n).toNat < 2^47; omega,aligned⟩ read (Q := r.block Q) (.done (k _)))).seq fun _ _ h => h
  | replay val syms bounds aligned bound lower =>
    obtain ⟨q,h,imm,read⟩ := val.data
    have slots := Spill.addresses (a := b) bounds (by rw [stable.rsp]; exact bound)
      (by rw [stable.rsp]; exact aligned)
    exact (LinuxBlock.ofBlock (Spill.reloadOne r.ready text ip h
      (y := w) read (fun _ eq => by cases eq; exact imm) syms slots lower
      (Ctrl.window span) (Q := r.block Q) (fun flags => .done (k flags)))).seq fun _ _ h => h

end LambekX86Proof.Flat.Stitch.Abi
