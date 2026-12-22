import LambekX86Proof.ValFlatTemplatesMemSpill

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}


variable {ins : NativeInstr} {xs : NativeLower.Code} {P : Post}

/-- One scalar copy. The postcondition tracks the GPRs and memory.
The checked window supplies instruction lengths and the next RIP. -/
def copyOne (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (a : IntRegs) (v : V) (P : Post) : NativeInstr → Prop
  | .x (.movReg d s) => P (a.set (reg d) (a.gpr.get (reg s))) v
  | .x (.loadMem .u64 d b (.ofNat n)) =>
    Legal .u64 (plus a b n) ∧ ∃ x : U64,
      PointsTo v.kernel.space fp v.mem .read (plus a b n).toNat x.toBytes ∧ P (a.set (reg d) x) v
  | .x (.storeMem .u64 b (.ofNat n) s) =>
    (∃ old, Slot fp v (plus a b n) old) ∧
    (base + view.baseVaddr + view.textBytes.length ≤ (plus a b n).toNat ∨
      (plus a b n).toNat + 8 ≤ base + view.baseVaddr) ∧
    P a (storeAt v (plus a b n) (a.gpr.get (reg s)))
  | .xv (.xor32 d) => ∀ flags, P {a.set (reg d) 0#64 with flags} v
  | .xv (.movImm32 d n) => ∀ flags, P {a.set (reg d) (Bits.zext 64 n.toBitVec) with flags} v
  | .x (.movImm d n) => ∀ flags, P {a.set (reg d) n.toBitVec with flags} v
  | .x (.leaRipFn d id) => ∃ dst, (∀ pos, address view l f pos (.func id) = some dst) ∧
    P (a.set (reg d) (BitVec.ofNat 64 base + Bits.ofInt 64 dst)) v
  | .x (.leaRipStatic d id off) => ∃ dst, (∀ pos, address view l f pos (.static id off) = some dst) ∧
    P (a.set (reg d) (BitVec.ofNat 64 base + Bits.ofInt 64 dst)) v
  | _ => False

def copyWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat) (fp : Footprint)
    (P : Post) : NativeLower.Code → Post
  | [] => P
  | ins :: xs => fun a v => copyOne view l f base fp a v (copyWP view l f base fp P xs) ins

theorem copyAppend (ys : NativeLower.Code) :
    copyWP view l f base fp P (xs ++ ys) =
      copyWP view l f base fp (copyWP view l f base fp P ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,copyWP,ih]

theorem copyStep (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (win : Window view p l f i j [ins])
    (wp : copyOne view l f base fp a v P ins)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y) :
    Block h.config fp W goal Q {a with rip := pc view base i} v := by
  let b := {a with rip := pc view base i}
  unfold copyOne at wp
  split at wp
  · rename_i d s
    obtain ⟨_,atSite,rfl⟩ := win.plain (z := .rr .mov .u64 d s) rfl rfl
      (ins := movR .b64 (reg d) (reg s))
    exact .compute (atSite.fetch code rfl ready rfl) fun _ _ _ _ _ =>
      .movScalar .b64 (reg d) (.reg (.low (reg s))) (k _ _ code apart wp)
  · rename_i d src off
    obtain ⟨legal,x,held,next⟩ := wp
    exact loadWord ready code (a := b) rfl (r := d) (b := src) (off := off) win legal
      (y := x) held (k (a.set (reg d) x) _ code apart next)
  · rename_i dst off src
    obtain ⟨⟨old,slot⟩,sep,next⟩ := wp
    exact saveWord ready code (a := b) rfl (r := src) (b := dst) (off := off) win slot
      (k a _ ⟨code.text.store_outside apart (by rw [toBytes8]; exact sep),code.low⟩ apart next)
  · rename_i d
    obtain ⟨_,op,rfl⟩ := win.extraOp (ins := clear (reg d)) rfl
    exact .sets (op.fetch code rfl ready rfl) .xor32 fun flags => k _ _ code apart (wp flags)
  · rename_i d n
    obtain ⟨_,op,rfl⟩ := win.extraOp (ins := imm (reg d) n.toBitVec) rfl
    exact .sets (op.fetch code rfl ready rfl) .movImm32 fun flags => k _ _ code apart (wp flags)
  · rename_i d n
    obtain ⟨_,op,rfl⟩ := win.plain (z := .movabs d n) rfl
      (ins := .move (.mov .b64 (.reg (.low (reg d)) (.imm n.toBitVec)))) rfl
    exact .sets (op.fetch code rfl ready rfl) .movImm fun flags => k _ _ code apart (wp flags)
  · rename_i d id
    obtain ⟨_,hit,next⟩ := wp
    exact leaRip ready code (a := b) rfl win (r := d) rfl (hit i) (k (a.set (reg d) _) _ code apart next)
  · rename_i d id off
    obtain ⟨_,hit,next⟩ := wp
    exact leaRip ready code (a := b) rfl win (r := d) rfl (hit i) (k (a.set (reg d) _) _ code apart next)
  · contradiction

theorem copyBlock (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
    (win : Window view p l f i j xs)
    (wp : copyWP view l f base fp P xs a v)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y) :
    Block h.config fp W goal Q a v := by
  suffices ∀ (i : Nat) (a : IntRegs) (v : V), Code view base fp v → v.kernel.space.Apart →
      Window view p l f i j xs → copyWP view l f base fp P xs a v →
      Block h.config fp W goal Q {a with rip := pc view base i} v by
    have result := this i a v code apart win wp
    rwa [← rip] at result
  clear win wp
  induction xs with
  | nil =>
    intro i a v code apart win post
    rw [win.empty]
    exact k _ _ code apart post
  | cons ins xs ih =>
    intro i a v code apart win pre
    obtain ⟨_,first,rest⟩ := Window.split (xs := [ins]) (ys := xs) win
    exact copyStep ready code apart first (P := copyWP view l f base fp P xs) pre
      fun t y ok dis next => ih _ t y ok dis rest next

end LambekX86Proof.Flat.Mem
