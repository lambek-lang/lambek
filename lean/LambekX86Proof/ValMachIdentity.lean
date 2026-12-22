import LambekX86Proof.ValMachBatch
import LambekX86Proof.ValMachSwitch

/-! A freshly refined scalar either occupies no slot, aliases an existing
SSA name, or needs an explicit move to preserve a dependency. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r : RawState} {s : MSSAState}
  {c t : Ctx} {x y : Verify.Ctx} {e : Expr} {d j : Nat} {w : UInt64} {nz : Bool}

def renamed (c : Ctx) (j d : VReg) := {c with aliases := c.aliases.put d (c.reg j)}

theorem identityCases (c : Ctx) (j d : VReg) (nz : Bool) (rt : c.runtime d = true) :
    c.identity j d nz = c.add (.movReg (c.reg j) d) ∨ c.identity j d nz = renamed c j d := by
  unfold Ctx.identity
  rw [rt]
  split
  · contradiction
  split <;> first | exact .inl rfl | exact .inr rfl

theorem sameIdentity (c : Ctx) (j d : VReg) (nz : Bool) :
    SameSite c (c.identity j d nz) := by
  cases rt : c.runtime d with
  | false =>
    rw [Ctx.identity,rt]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    rcases identityCases c j d nz rt with eq|eq <;> rw [eq]
    · exact sameAdd ..
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Bound.rename (h : Bound c x) (fresh : d = x.vs.size) (le : d < y.vs.size)
    (lt : j < x.vs.size) : Bound (renamed c j d) y := by
  intro i
  have below := h.reg lt
  have grow : x.vs.size ≤ y.vs.size := by rw [← fresh]; exact Nat.le_of_lt le
  by_cases same : i = d
  · subst i
    right
    have root : (renamed c j d).reg d = c.reg j := by
      simp only [renamed,Ctx.reg,Verify.Table.get_put_same,Option.getD_some]
    rw [root]
    exact ⟨le,Nat.lt_of_lt_of_le below grow⟩
  have eq : (renamed c j d).reg i = c.reg i := by
    simp only [renamed,Ctx.reg,Verify.Table.get_put_ne _ _ same]
  rw [eq]
  rcases h i with hit|⟨a,b⟩
  · exact .inl hit
  exact .inr ⟨Nat.lt_of_lt_of_le a grow,Nat.lt_of_lt_of_le b grow⟩

theorem Batch.copy (fresh : d = x.vs.size) (le : d < y.vs.size) (rt : c.runtime d = true)
    (lt : j < x.vs.size) (word : RawMachine.word r j = some w) :
    Batch x c r y (c.identity j d nz) (RawMachine.put r d (.word w)) := by
  rcases identityCases c j d nz rt with eq|eq <;> rw [eq]
  · apply Batch.slot (by rw [fresh]; exact Nat.le_refl _) le (w := w) rfl (.word rfl)
    intro v hv al bound dst
    exact .mov (dst.trans (hv.word al bound word lt).symm)
  · refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.install rfl fresh le rfl (.refl _) rfl,rfl,
      fun lim old => old.put (Nat.lt_of_lt_of_le le lim),?_⟩
    intro a s low high bound h
    obtain ⟨_,hv⟩ := h.words
    have hit : r.regs.find? j = some (.word w) := by
      obtain ⟨b,find,ok⟩ := option_bind_some word
      split at ok <;> try contradiction
      cases ok
      exact find
    have root : r.regs.find? (c.reg j) = some (.word w) := by
      rcases h.aliases.copy j with same|⟨_,get,atRoot⟩
      · rwa [same]
      rw [hit] at get
      cases get
      exact atRoot
    refine ⟨?_,h.bound.rename fresh le lt,hv.put (val := .word w) (w := w) rfl d,
      {(h.routed.put (val := .word w) (Nat.le_of_eq fresh.symm) le) with},bound,h.supply.room,?_⟩
    · apply h.aliases.install (s := RawMachine.put r d (.word w)) (t := renamed c j d) h.bound fresh (a := .word w) rfl rfl _ _ (by intro eq; cases eq)
      · intro i ne
        simp only [renamed,Ctx.reg,Verify.Table.get_put_ne _ _ ne]
      · right
        have eq : (renamed c j d).reg d = c.reg j := by
          simp only [renamed,Ctx.reg,Verify.Table.get_put_same,Option.getD_some]
        rw [eq]
        exact ⟨w,rfl,h.bound.reg lt,root⟩
    intro u hu
    obtain ⟨old,_⟩ := Scoped.put (r := r) (val := .word w) fresh le hu
    obtain ⟨v,fill,real⟩ := h.supply.realize u old
    obtain ⟨num,b⟩ := real.equations
    exact ⟨v,fill,real.tracked.replace rfl rfl rfl (.refl _),
      ⟨num,⟨{b.facts with},b.history,b.bounded,b.epoch⟩⟩,real.available⟩

def refined (c : Ctx) (r : RawState) (d : VReg) (w : UInt64) :=
  RawMachine.put r d (if c.runtime d then .word w else .zeroSlot)

end LambekX86Proof.ValMach
