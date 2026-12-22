import LambekX86Proof.ValFlatTemplatesMemPlans

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {b : NativeLower.Base}

def BeforeShuffle (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (P : Post) (ms : Moves) (after : NativeLower.Code) : Post :=
  fun a v => ∀ t : IntRegs,
    (∀ m ∈ edges ms, gprValue t m.2 = gprValue a m.1) →
    (∀ r : X86Reg, r ≠ .r11 → NativeReg.x86Gpr r ∉ (edges ms).map Prod.snd →
      t.gpr.get (reg r) = a.gpr.get (reg r)) →
    copyWP view l f base fp P after t v

/-- Scalar call and result transfers. The code on either side of the
permutation is interpreted by the word-copy WP, including spill stores,
incoming RBP-relative slots and rematerialized results. -/
def AbiWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (P : Post) (a : IntRegs) (v : V)
    (plan : NativeLower.Result (NativeLower.Code × Moves × NativeLower.Code)) :=
  ∀ before ms after, plan = .ok (before,ms,after) →
    Scalar ms ∧ ((edges ms).map Prod.snd).Nodup ∧
    NativeReg.x86Gpr .r11 ∉ (edges ms).map Prod.snd ∧
    copyWP view l f base fp (BeforeShuffle view l f base fp P ms after) before a v

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
    (arch : c.arch = .x86_64)
    (win : Window view p l f i j xs)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y)
include ready code apart rip arch win k

theorem abiBlock {plan}
    (parts : ∃ before moves after middle, plan = Except.ok (ε := String) (before,moves,after) ∧
      NativeLower.shuffle c.arch c.fr.vecTemp moves = .ok middle ∧ xs = before ++ middle ++ after)
    (pre : AbiWP view l f base fp P a v plan) : Block h.config fp W goal Q a v := by
  obtain ⟨before,ms,after,middle,hit,lower,rfl⟩ := parts
  obtain ⟨scalar,unique,fresh,wp⟩ := pre _ _ _ hit
  rw [arch] at lower
  obtain ⟨_,init,last⟩ := win.split
  obtain ⟨_,first,perm⟩ := init.split
  refine copyBlock ready code apart rip first wp fun t y ok dis next =>
    shuffle ready ok rfl scalar unique fresh lower perm fun z back moves keep => ?_
  exact copyBlock ready ok dis back last (next z moves keep) k

theorem sendValues (lower : NativeLower.sendValues c vs slots b false = .ok xs)
    (pre : AbiWP view l f base fp P a v (sendPlan c vs slots b)) :
    Block h.config fp W goal Q a v :=
  abiBlock ready code apart rip arch win k (sendParts lower) pre

theorem receive (lower : NativeLower.receive c vs slots b = .ok xs)
    (pre : AbiWP view l f base fp P a v (receivePlan c vs slots b)) :
    Block h.config fp W goal Q a v :=
  abiBlock ready code apart rip arch win k (receiveParts lower) pre

end LambekX86Proof.Flat.Mem
