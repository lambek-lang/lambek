import LambekX86Proof.ValMachCut
import LambekX86Proof.ValMachIdxTypes
import LambekX86Proof.ValMachScratchStep

/-! Instantiation of the private interval for splitIdxPos. The erased
isOne witness separates the two length destinations. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s : MSSAState} {c : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low high i n d j p stride pre one post : Nat} {u w : UInt64}
  {env : Verify.Env} {f : Func} {e : Expr}

theorem Supply.identity (h : Supply a s c r x low high)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low)
    (rt : c.runtime d = true) (idx : ∀ v, Scoped r x v → v (c.reg i) = u) :
    Supply a s (c.identity i d) (RawMachine.put r d (.word u)) y low high := by
  rcases identityCases c i d false rt with eq|eq <;> rw [eq]
  · apply h.bind fresh le bound (w := u) rfl
    intro v hv dst _
    exact (Arithmetic.mov (dst.trans (idx v hv).symm)).localOp
  refine ⟨bound,h.room,?_⟩
  intro v hv
  obtain ⟨prev,_⟩ := Scoped.put (r := r) (val := .word u) fresh le hv
  obtain ⟨z,fill,real⟩ := h.realize v prev
  obtain ⟨num,b⟩ := real.equations
  exact ⟨z,fill,real.tracked.replace rfl rfl rfl (.refl _),
    ⟨num,⟨{b.facts with},b.history,b.bounded,b.epoch⟩⟩,real.available⟩

theorem Supply.erased (h : Supply a s c r x low high)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (bound : y.vs.size ≤ low) :
    Supply a s c (RawMachine.put r d .zeroSlot) y low high := by
  refine ⟨bound,h.room,?_⟩
  intro v hv
  obtain ⟨prev,_⟩ := Scoped.put (r := r) (val := .zeroSlot) fresh le hv
  obtain ⟨z,fill,real⟩ := h.realize v prev
  exact ⟨z,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩

def idxResult (r : RawState) (u w : UInt64) (pre one post : Nat) :=
  RawMachine.put (RawMachine.put (RawMachine.put r pre (.word u)) one .zeroSlot)
    post (RawMachine.num (w.toNat-u.toNat-1))

theorem splitIndex_eq :
    RawMachine.splitIndex r u.toNat w.toNat pre one post = some (idxResult r u w pre one post) := by
  unfold RawMachine.splitIndex RawMachine.num
  rw [UInt64.ofNat_toNat]
  rfl

theorem Supply.splitIndex {m k}
    (h : Supply a s c r x low high) (al : Aliases c r) (bd : Bound c x)
    (run : Verify.memory env x (.splitIdxPos pre one post m k i n) = some y)
    (trace : Traced env f c y e) (bound : y.vs.size ≤ low)
    (idx : RawMachine.word r i = some u) (len : RawMachine.word r n = some w)
    (lt : u.toNat < w.toNat) :
    Supply a s ((c.identity i pre).split high (c.reg i) (c.reg n) post)
      (idxResult r u w pre one post) y low (high+1) := by
  obtain ⟨_,_,_,tn,ti,seg,start,_⟩ := idxTypes run
  have rt : c.runtime pre = true := by simp [Ctx.runtime,trace.values start]; rfl
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  have ix (v) (sc : Scoped r x v) := sc.word al bd idx (valBound ti)
  have nx (v) (sc : Scoped r x v) := sc.word al bd len (valBound tn)
  have first := h.identity (y := frontier one) ids.1 (by rw [frontier_size]; omega)
    (by rw [frontier_size]; omega) rt ix
  have mid := first.erased (y := frontier post) (frontier_size one).symm
    (by rw [frontier_size]; omega) (by rw [frontier_size]; omega)
  have l₁ : pre < (frontier one).vs.size := by rw [frontier_size]; omega
  have l₂ : one < (frontier post).vs.size := by rw [frontier_size]; omega
  apply mid.split (u := u) (w := w) _ _ lt (frontier_size post).symm (by omega) bound
  all_goals
    intro v sc
    obtain ⟨prev,_⟩ := Scoped.put (y := frontier post) (r := RawMachine.put r pre (.word u)) (val := .zeroSlot)
      (frontier_size one).symm l₂ sc
    obtain ⟨before,_⟩ := Scoped.put (y := frontier one) (r := r) (val := .word u)
      ids.1 l₁ prev
    first | exact ix v before | exact nx v before

end LambekX86Proof.ValMach
