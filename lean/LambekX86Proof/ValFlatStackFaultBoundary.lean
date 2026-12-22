import LambekX86Proof.ValFlatStackFaultDispatch

/-! Comparison of the two translation rules. Linux only permits an
unpromised successful translation for an unspecified access. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.User.Linux

variable {v : V} {sp : U64} {cfg : UserConfig} {f : Footprint}

theorem Gap.translate (gap : Gap v sp) :
    v.kernel.space.translate sp write64 = .pageFault .notPresent := by
  have none : v.kernel.space.get (sp.toNat / pageBytes) = none :=
    congrArg (Option.map UserPage.promised) gap.absent
  rw [AddressSpace.translate,show write64.kind = .write from rfl, gap.lookup, none]
  rfl

theorem Gap.answer {s : UserMachine interface State} {i : Nat} {r r' : Regs} {m : Memory Nat}
    {a : Translation} {S : Scope} (gap : Gap v sp) (same : s.kernel = v.kernel)
    (ans : UserAnswer cfg S.linux s i r (.translate sp write64) a r' m) :
    a = .pageFault .notPresent := by
  cases ans with
  | translate =>
    change s.kernel.space.translate sp write64 = _
    rw [same,gap.translate]
  | unpromised strays =>
    rw [same] at strays
    exact (gap.noMayReach _ strays).elim

/-- A witness required by ReqWp but excluded by UserAnswer. The first
unused frame is outside the physical image of every mapping. -/
theorem Gap.extra (gap : Gap v sp) (heap : HeapReady v) :
    ∃ p, v.kernel.space.MayMap .write sp.toNat p ∧ v.kernel.space.Unreachable p := by
  let p := v.kernel.nextFrame * pageBytes + sp.toNat % pageBytes
  have unreach : v.kernel.space.Unreachable p := by
    intro k a found
    obtain ⟨m,eq,h⟩ := RuntimeWP.lookupPage (v := v) found
    have := heap.bounded _ _ eq
    unfold p pageBytes at *
    omega
  refine ⟨p,⟨gap.lookup,by simp [p,Nat.add_mod],.inr ⟨unreach,?_⟩⟩,unreach⟩
  have none : v.kernel.space.get (sp.toNat / pageBytes) = none :=
    congrArg (Option.map UserPage.promised) gap.absent
  simp [AddressSpace.lingering,none]

/-- At the exact instruction boundary used by Advance.compute, even
accepting *every* exception is insufficient for the demo WP. -/
theorem WriteAt.noWp {α : Type} {t : Prog α} {x : InstrState}
    {Q : α → InstrState → Prop} {E : Exception → InstrState → Prop}
    (hit : WriteAt sp t) (gap : Gap v sp) (heap : HeapReady v)
    (aligned : sp.toNat % 8 = 0) : ¬ Wp cfg v.kernel.space f Q E t x := by
  induction hit with
  | @choice d k _ ih =>
    have possible : ∃ b, (cfg.cfg.profile d).admits b := by
      cases cfg.cfg.profile d
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨b,h⟩ := possible
    exact fun w => ih b (w.2 b h)
  | translate _ ok =>
    intro w
    obtain ⟨p,may,unreachable⟩ := gap.extra heap
    have off := may.offset
    obtain ⟨bytes,mem,next,eq⟩ := ok p (by simp only [PAddr, pageBytes] at off ⊢; omega)
    have store := w.2.2.2 p may
    change Wp _ _ _ _ _ _ _ at store
    rw [eq] at store
    obtain ⟨a,found⟩ := store.1 p mem
    exact unreachable .write a found

/-- The run premise of Advance.compute fails at an ordinary post-fetch
register state, independently of the chosen continuation. -/
theorem WriteAt.noComputes {env : WpEnv} {x : InstrState} {r : Regs} {insn : Instr}
    {Q : IntRegs → Contents → Prop} (hit : WriteAt sp (insn.dispatch env.env r))
    (gap : Gap v sp) (heap : HeapReady v) (aligned : sp.toNat % 8 = 0)
    (same : env.space = v.kernel.space) (o : Ordinary env.config r) :
    ¬ env.Computes insn (intRegs r.user) x Q := by
  intro computes
  have w := computes r o rfl
  unfold WpEnv.Runs WpEnv.Wp at w
  rw [same] at w
  exact hit.noWp gap heap aligned w

end LambekX86Proof.Flat.StackFault
