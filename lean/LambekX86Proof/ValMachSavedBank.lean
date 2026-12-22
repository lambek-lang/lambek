import LambekX86Proof.ValMachScratchCapture
import LambekX86Proof.ValMachPopEvent
import LambekX86Proof.ValMachBind

/-! A block boundary separates the register environment from the
pending computation, so a transfer can restore the lexical environment
before binding the appropriate ports. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s m : MSSAState} {c t : Ctx} {r u : RawState}
  {x y : Verify.Ctx} {low high next : Nat}

theorem Local.bank (h : Local a r s c x low high) : Bank x c r s.toMSSACore low high := by
  refine ⟨h.aliases,h.bound,h.words,h.supply.fits,h.supply.room,h.routed.known,?_⟩
  intro v hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v hv
  obtain ⟨_,block⟩ := real.equations
  exact ⟨w,fill,real.tracked,block.facts,real.available⟩

theorem Bank.localState (h : Bank x c r s.toMSSACore low high)
    (clean : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (storage : Storage c.frames.size r s.toMSSACore) (io : r.ioLog = s.ioLog) :
    Local a r s c x low high := by
  refine ⟨h.aliases,h.bound,h.words,.reset h.origin clean,h.fits,h.room,?_⟩
  intro v hv
  obtain ⟨w,fill,tr,facts,av⟩ := h.known v hv
  refine ⟨w,fill,tr,⟨s.attempts,?_⟩,av⟩
  rw [storage.shadow io,finish,clean.2.2]
  exact Block.empty facts rfl ⟨rfl,rfl⟩ clean.1 clean.2.1 clean.2.2

theorem Bank.extendHeap {heap : RawHeap}
    (saved : Bank x c r s.toMSSACore low high) (original : s.heap = r.heap)
    (mem : Extends r.heap heap) :
    Bank x c {r with heap} {s.toMSSACore with heap} low high := by
  have mach : Extends s.heap heap := original.symm ▸ mem
  obtain ⟨w,ok⟩ := saved.words
  refine ⟨saved.aliases.change rfl rfl rfl,saved.bound,⟨w,?_⟩,saved.fits,saved.room,saved.origin,?_⟩
  · intro j a hit
    exact (ok j a hit).imp_left mem.bits
  intro v hv
  have old := hv.prior saved.words mem (Nat.le_refl _) (fun _ _ => rfl)
  obtain ⟨z,fill,tr,facts,av⟩ := saved.known v old
  refine ⟨z,fill,tr.replace rfl rfl rfl mem,facts,?_⟩
  intro j hit
  obtain ⟨_,get,bits⟩ := option_bind_some (av j hit)
  exact Option.bind_eq_some_iff.mpr ⟨_,get,mach.bits bits⟩

theorem Bank.ready {i} (h : Bank x c r s.toMSSACore low high)
    (hit : c.ready.get i = some ()) :
    i < x.vs.size ∨ low ≤ i ∧ i < high := by
  by_cases lt : i < x.vs.size
  · exact .inl lt
  by_cases used : low ≤ i ∧ i < high
  · exact .inr used
  obtain ⟨v,hv⟩ := h.words
  have fix (w : UInt64) : s.toMSSACore.word i = some w := by
    have sc : Scoped r x (Patched v i w) := by
      intro j small a get
      rw [Patched,ite_eq_right (by omega : j ≠ i)]
      exact hv j a get
    obtain ⟨_,fill,_,_,av⟩ := h.known _ sc
    rw [av i hit]
    rcases Nat.lt_or_ge i low with below|above
    · rw [fill.source i below,Patched,ite_eq_left rfl]
    rw [fill.future i (by omega),Patched,ite_eq_left rfl]
  have no := Option.some.inj ((fix 0).symm.trans (fix 1))
  contradiction

theorem Bank.restore (old : Bank x c r s.toMSSACore low high)
    (now : Bank y t u m.toMSSACore low next)
    (keep : Captures x c r y t u) (pres : Retains c s m)
    (ready : ReadyRoots c ∨ low = high ∧ low = next) (roots : t.frames = c.frames) :
    Bank x c u m.toMSSACore low high := by
  have back (w : Values) (hw : Scoped u x w) : Scoped r x w := by
    intro i lt val get
    rcases hw i lt val ((keep.regs _ lt).trans get) with bits|zero
    · obtain ⟨_,env⟩ := old.words
      rcases env i val get with prev|zero
      · exact .inl (prev.trans ((keep.heap.bits prev).symm.trans bits))
      exact .inr zero
    exact .inr zero
  refine ⟨⟨?_,?_⟩,old.bound,now.words,old.fits,old.room,?_,?_⟩
  · intro i
    rcases old.aliases.copy i with eq|⟨w,hit,root⟩
    · exact .inl eq
    by_cases eq : c.reg i = i
    · exact .inl eq
    obtain ⟨lt,lt'⟩ := (old.bound i).resolve_left eq
    exact .inr ⟨_,(keep.regs _ lt).trans hit,(keep.regs _ lt').trans root⟩
  · intro i proof
    rw [Ctx.runtime,← keep.ft]
    exact now.aliases.proof i proof
  · intro j hit val get l o eq
    obtain ⟨lt,compat⟩ := now.origin j (keep.ready j hit) val get l o eq
    exact ⟨(old.ready hit).resolve_right (fun ge => Nat.not_lt_of_ge ge.1
      (Nat.lt_of_lt_of_le lt now.fits)),compat⟩
  intro v hv
  obtain ⟨w,fill,tr,facts,before⟩ := old.known v (back _ hv)
  have av := pres.available before
  refine ⟨w,fill,⟨?_,fun hit => (tr.shape hit).more keep.heap⟩,facts,av⟩
  intro k j hit
  obtain ⟨z,hz⟩ := now.words
  obtain ⟨other,nowFill,cur,_,atEnd⟩ := now.known z hz.scoped
  have eq : w j = other j := by
    rcases ready with live|⟨a,b⟩
    · have active := live k j hit
      exact Option.some.inj ((av j active).symm.trans (atEnd j (keep.ready j active)))
    obtain ⟨prior,oldFill,saved,_⟩ := old.known z (back _ hz.scoped)
    obtain ⟨_,_,lhs,first⟩ := tr.roots _ _ hit
    obtain ⟨_,_,rhs,last⟩ := saved.roots _ _ hit
    rw [lhs] at rhs
    cases rhs
    rw [Option.some.inj (first.symm.trans last)]
    rcases Nat.lt_or_ge j low with lt|ge
    · exact (oldFill.source j lt).trans (nowFill.source j lt).symm
    exact (oldFill.future j (by omega)).trans (nowFill.future j (by omega)).symm
  rw [eq]
  exact cur.roots _ _ (by rw [roots,hit])

end LambekX86Proof.ValMach
