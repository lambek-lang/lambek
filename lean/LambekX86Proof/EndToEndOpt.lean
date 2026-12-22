import LambekX86Proof.EndToEndRuns
import LambekX86Proof.EndToEndSignature

namespace LambekX86Proof
open LambekSpec LambekSpec.Passes Bridge

/-- All starts, including every admissible code and static placement.
Only the source of a stack-shrinking optimization needs this condition. -/
def RawNoOverflow (p : Prog) : Prop :=
  ∀ rt r, RawStart p rt r → ∀ ct code addr s,
    collectProgTypes p = some ct → CodeAddrsOk p code →
    initRawState p [] code addr = some r → initConcState p [] code addr = some s →
    ¬(top p ct).overflows s

variable {p : Prog}

/-- Raw traps are split by the current instruction. A trap produced by
a call or stack allocation is an overflow, unlike an explicit trap. -/
theorem RawNoOverflow.of_raw
    (no : ∀ rt r, RawStart p rt r → ∀ cs c y,
      let x := raw p rt WordWidth.w64.maxAddr cs r
      x.status = .running → stepRaw p rt zeroMmio noRawExtern WordWidth.w64.maxAddr c x = .ok y →
      y.status = .trapped → ∃ k, x.expr = .trap k) : RawNoOverflow p := by
  rintro rt r init ct code addr s col _ first conc ⟨ds,hit⟩
  have agree := collectRawProgTypes_agree col init.2.2.1
  obtain ⟨solo,eq⟩ := init_solo_sim init.1 conc first
  suffices ∀ u xs, sourceHitStackOverflow (top p ct) u xs → SoloState p u →
      ∀ cs, RawEquiv u (raw p rt WordWidth.w64.maxAddr cs r) → False from
    this s ds hit solo [] eq
  intro u xs over
  induction over with
  | @hit u d v ev ad step action =>
    intro ss cs pr
    obtain ⟨t,get,_⟩ := ss.thread
    have sim := stepConc_admissible_sim agree ss pr zeroMmio WordWidth.w64.maxAddr ad
    have go : stepConc p ct zeroMmio noExtern WordWidth.w64.maxAddr u d = .ok v ev := step
    rw [go] at sim
    generalize act : stepRaw _ _ _ _ _ _ _ = result at sim
    cases sim with
    | ok _ proj =>
      have trap := (facts ss ad get go).trapped.mpr (.inl action)
      obtain ⟨k,pc⟩ := no rt r init cs d.toRaw _ (pr.status.trans (by rw [ad.1]; rfl))
        act (proj.status.trans (by rw [trap]; rfl))
      rw [projection pr get] at pc
      change t.expr = .trap k at pc
      unfold stepConc at go
      rw [ss.unique_tid ad,get,ad.1] at go
      dsimp only at go
      split at go <;> try contradiction
      split at go <;> try contradiction
      rw [Conc.transition,pc] at go
      cases go; cases action
  | @more u d v ev _ ad step _ ih =>
    intro ss cs pr
    have sim := stepConc_admissible_sim agree ss pr zeroMmio WordWidth.w64.maxAddr ad
    have go : stepConc p ct zeroMmio noExtern WordWidth.w64.maxAddr u d = .ok v ev := step
    rw [go] at sim
    generalize act : stepRaw _ _ _ _ _ _ _ = result at sim
    cases sim with
    | ok next proj =>
      apply ih next (cs ++ [d.toRaw])
      rw [rawAppend,raw,runRaw,pr.status,ad.1]
      dsimp only [ConcStatus.toRaw]
      rw [act]
      exact proj

namespace Bridge

private theorem coversBack {q : Prog} {code} (iface : EntryInterface p q)
    (addr : CodeAddrsOk q code) : CodeAddrsOk p code := by
  refine ⟨addr.keys,addr.values,by rw [← iface.width]; exact addr.bounds,?_⟩
  intro f mem
  have someFunc : ∃ g, p.lookupFunc? f.id = some g := by
    unfold Prog.lookupFunc?
    cases h : p.funcs.find? (fun g => g.id == f.id) with
    | some => exact ⟨_,rfl⟩
    | none =>
      have := List.find?_eq_none.mp h f mem
      simp at this
  obtain ⟨g,found⟩ := someFunc
  obtain ⟨g',found',_⟩ := iface.funcs _ g found
  have same : g'.id = f.id := beq_iff_eq.mp (List.find?_some
    (p := fun g : Func => g.id == f.id) found')
  rw [← same]
  exact addr.covers g' (List.mem_of_find?_eq_some found')

private theorem staticEq {q : Prog} (iface : EntryInterface p q) (code addr) :
    RawHeap.initStaticHeap q code addr = RawHeap.initStaticHeap p code addr := by
  unfold RawHeap.initStaticHeap RawHeap.staticsOk
  rw [iface.statics,iface.width]

theorem pairOfStart (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (closed : p.hasExtern = false) (entry : entryOK p = true) (no : RawNoOverflow p)
    {rt' r'} (target : RawStart (fullOptProg p) rt' r') : Pair p (fullOptProg p) rt' r' := by
  obtain ⟨sol',_,built',code,addr,ok',raw'⟩ := target
  have iface := fullOptProg_refines.interface ver
  have ok := coversBack iface ok'
  obtain ⟨pos,stat⟩ := Entry.staticHeap raw'
  rw [staticEq iface] at stat
  obtain ⟨f,main,ports⟩ := Entry.ports entry
  obtain ⟨r,init⟩ := Entry.initRaw pos main ports stat
  obtain ⟨s,conc,_⟩ := Entry.liftRaw solo init
  obtain ⟨t,conc',_⟩ := Entry.liftRaw sol' raw'
  obtain ⟨ct,col⟩ := verifyProg_collectProgTypes ver
  obtain ⟨rt,built⟩ := (collectRawProgTypes_iff p).mp ⟨_,col⟩
  obtain ⟨ct',col'⟩ := verifyProg_collectProgTypes (fullOptProg_verify ver)
  have first : RawStart p rt r := ⟨solo,closed,built,code,addr,ok,init⟩
  have src := start ver solo entry built ok init col conc
  have dst := start (fullOptProg_verify ver) sol' (entryOK_fullOptProg.mp entry)
    built' ok' raw' col' conc'
  obtain ⟨_,_,_,_,valid⟩ := ports.init conc
  have addresses : CodeAddrsOk p s.heap.raw.codeAddrs := by
    rw [Entry.heapEq src.eq,ValMach.initCode init]; exact ok
  have ext : ExternOracleWf p.hasExtern p.externs noExtern := by
    rw [closed]; exact .closed _ _
  have ground := Execution.Grounded.of_entry (mmio := zeroMmio) (limit := WordWidth.w64.maxAddr)
    ver col conc addresses main valid ext
  exact ⟨ct,ct',rt,s,t,r,first,src,dst,ground.safe _,no _ _ first _ _ _ _ col ok init conc,
    fullOptProg_refines.simulate ver _ _ _ col col' conc conc' ground⟩

private theorem reach (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (closed : p.hasExtern = false) (entry : entryOK p = true) (no : RawNoOverflow p)
    {y} (run : RawReachable (fullOptProg p) y) :
    ∃ x, RawReachable p x ∧ x.ioLog = y.ioLog ∧ (y.status ≠ .trapped → x.status = y.status) := by
  obtain ⟨_,_,_,_,init,eq,good,mm⟩ := run
  exact (pairOfStart ver solo closed entry no init).replay
    (entryOK_fullOptProg.mp entry) init.2.1 eq good mm

theorem optimizedStart (ver : verifyProg p = .ok ()) (entry : entryOK p = true)
    (sol' : Solo.Program (fullOptProg p)) {rt r} (init : RawStart p rt r) :
    ∃ rt' r', RawStart (fullOptProg p) rt' r' := by
  obtain ⟨_,closed,_,code,addr,ok,raw⟩ := init
  have iface := fullOptProg_refines.interface ver
  obtain ⟨pos,stat⟩ := Entry.staticHeap raw
  rw [← staticEq iface] at stat
  obtain ⟨_,main,ports⟩ := Entry.ports (entryOK_fullOptProg.mp entry)
  obtain ⟨_,raw'⟩ := Entry.initRaw pos main ports stat
  obtain ⟨_,built⟩ := (collectRawProgTypes_iff _).mp
    (verifyProg_collectProgTypes (fullOptProg_verify ver))
  exact ⟨_,_,sol',fullOptProg_noExtern closed,built,_,_,iface.code ok,raw'⟩

end Bridge

theorem MatchesOrResourceAbort_of_fullOptProg (ver : verifyProg p = .ok ())
    (solo : Solo.Program p) (closed : p.hasExtern = false) (entry : entryOK p = true)
    (hnoovf : RawNoOverflow p) {tr status}
    (obs : MatchesOrResourceAbort (fullOptProg p) tr status) :
    MatchesOrResourceAbort p tr status := by
  rcases obs with ⟨io,code,⟨y,run,log,v,lo,out⟩,ok,bytes,exit⟩ | ⟨abort,y,run,pre⟩
  · obtain ⟨x,path,eq,st⟩ := reach ver solo closed entry hnoovf run
    have ne : y.status ≠ .trapped := by
      rcases out with h|⟨_,h⟩ <;> rw [h] <;> intro e <;> cases e
    refine .inl ⟨io,code,⟨x,path,eq.trans log,v,lo,?_⟩,ok,bytes,exit⟩
    rw [st ne]; exact out
  obtain ⟨x,path,eq,_⟩ := reach ver solo closed entry hnoovf run
  exact .inr ⟨abort,x,path,by rw [eq]; exact pre⟩

theorem RawTerminates_fullOptProg_of_solo (ver : verifyProg p = .ok ())
    (solo : Solo.Program p) (closed : p.hasExtern = false) (entry : entryOK p = true)
    (hnoovf : RawNoOverflow p) (sol' : Solo.Program (fullOptProg p))
    (term : RawTerminates p) : RawTerminates (fullOptProg p) := by
  obtain ⟨_,_,init⟩ := term.1
  refine ⟨optimizedStart ver entry sol' init,?_⟩
  intro rt r target
  exact (pairOfStart ver solo closed entry hnoovf target).terminates
    (entryOK_fullOptProg.mp entry) target.2.1 term

end LambekX86Proof
