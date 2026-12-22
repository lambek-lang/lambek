import LambekX86Proof.ValFlatProofObs
import LambekX86Proof.EndToEndStep

namespace LambekX86Proof.Bridge
open LambekSpec LambekSpec.Passes

variable {p : Prog} {ct : ProgTypes} {rt : RawProgTypes} {lim k : Nat}
  {s u : ConcState} {r y : RawState} {cs : List RawChoice}

theorem stopped (ne : r.status ≠ .running) (xs) : raw p rt lim xs r = r := by
  cases xs with
  | nil => rfl
  | cons =>
    unfold raw
    rw [runRaw]
    cases e : r.status <;> first | rfl | exact (ne e).elim

theorem rawAppend (p rt lim xs ys r) :
    raw p rt lim (xs ++ ys) r = raw p rt lim ys (raw p rt lim xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    by_cases run : r.status = .running
    · unfold raw
      rw [List.cons_append,runRaw,runRaw.eq_2 p rt zeroMmio noRawExtern lim r c cs,run]
      cases stepRaw p rt zeroMmio noRawExtern lim c r with
      | ok => exact ih _
      | stuck => exact (stopped (by intro h; cases h) ys).symm
    rw [stopped run,stopped run,stopped run]

theorem nextNoOverflow {a : Execution} {c ev}
    (no : ¬a.overflows s) (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev) :
    ev.action ≠ .stackOverflow ∧ ¬a.overflows u :=
  ⟨fun h => no ⟨_,.hit ad step h⟩,fun ⟨_,h⟩ => no ⟨_,.more ad step h⟩⟩

structure Start (p : Prog) (ct : ProgTypes) (rt : RawProgTypes)
    (s : ConcState) (r : RawState) : Prop where
  agree : TypesAgree ct rt
  solo : SoloState p s
  eq : RawEquiv s r
  wf : ConcStateWf p ct s
  live : s.status = .running
  io : r.ioLog = []
  mmio : r.mmioLog = []

theorem start {code addr} (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (entry : entryOK p = true) (built : RawProgTypes.build p = some rt)
    (ok : CodeAddrsOk p code) (init : initRawState p [] code addr = some r)
    (col : collectProgTypes p = some ct) (conc : initConcState p [] code addr = some s) :
    Start p ct rt s r := by
  obtain ⟨ss,eq⟩ := init_solo_sim solo conc init
  obtain ⟨_,main,ports⟩ := Entry.ports entry
  obtain ⟨_,_,_,_,valid⟩ := ports.init conc
  have addrs : CodeAddrsOk p s.heap.raw.codeAddrs := by
    rw [Entry.heapEq eq,ValMach.initCode init]; exact ok
  refine ⟨collectRawProgTypes_agree col built,ss,eq,initConcState_wf ver col conc addrs main valid,?_,?_,?_⟩
  all_goals
    iterate 4 obtain ⟨_,_,init⟩ := option_bind_some init
    cases init
    first | exact running eq rfl | rfl

/-- Drop a last trapping step for prefix observations. Otherwise replay
exactly the same raw choices, including for every prefix of a live run. -/
structure Lifted (a : Execution) (s : ConcState) (cs : List RawChoice) (y : RawState) : Prop where
  witness : ∃ ds u r, a.legal s ds ∧ a.run s ds = u ∧ RawEquiv u r ∧ ReturnsWord u ∧
    r.ioLog = y.ioLog ∧ r.mmioLog = y.mmioLog ∧
    (y.status ≠ .trapped → ds = cs.map RawChoice.toSolo ∧ r = y)

private theorem beforeTrap {a : Execution} (eq : RawEquiv s r) (word : ReturnsWord s)
    (trap : y.status = .trapped) (io : y.ioLog = r.ioLog) (mmio : y.mmioLog = r.mmioLog) :
    Lifted a s cs y :=
  ⟨[],s,r,Execution.nil _ _,rfl,eq,word,io.symm,mmio.symm,fun ne => (ne trap).elim⟩

theorem liftRun (entry : entryOK p = true) (closed : p.hasExtern = false)
    (agree : TypesAgree ct rt) (solo : SoloState p s) (eq : RawEquiv s r)
    (wf : ConcStateWf p ct s) (word : ReturnsWord s)
    (limit : lim = k ∨ ¬(machine p ct k).overflows s)
    (endRun : raw p rt lim cs r = y) (good : y.status ≠ .stuck) :
    Lifted (machine p ct k) s cs y := by
  induction cs generalizing s r with
  | nil =>
    cases endRun
    exact ⟨[],s,r,Execution.nil _ _,rfl,eq,word,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | cons c cs ih =>
    by_cases live : r.status = .running
    case neg =>
      rw [stopped live] at endRun; subst y
      have dead : s.status ≠ .running := fun h => live (eq.status.trans (by rw [h]; rfl))
      have stop (ds) : (machine p ct k).run s ds = s := by
        cases ds with
        | nil => rfl
        | cons =>
          unfold Execution.run; rw [runSteps]
          cases st : s.status <;> first | rfl | exact (dead st).elim
      refine ⟨_,s,r,?_,stop ((c::cs).map RawChoice.toSolo),eq,word,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
      intro pre _ _ _ _ h
      exact (dead ((congrArg ConcState.status (stop pre)).symm.trans h)).elim
    unfold raw at endRun
    rw [runRaw,live] at endRun
    cases step : stepRaw p rt zeroMmio noRawExtern lim c r with
    | stuck => rw [step] at endRun; cases endRun; exact (good rfl).elim
    | ok z =>
      rw [step] at endRun
      change raw p rt lim cs z = y at endRun
      rcases placement solo eq live step with ad | ⟨trap,io,mmio⟩
      · obtain ⟨v,e,go,wf'⟩ := stepConc_sound (mmio := zeroMmio) (limit := lim)
          wf (ExternContract.closed (ext := noExtern) closed) ad
        have sim := stepRaw_solo_sim agree solo eq ad.1 zeroMmio lim c
        rw [go,step] at sim
        cases sim with
        | ok ss proj =>
          obtain ⟨t,get,_⟩ := solo.thread
          have info := facts solo ad get go
          by_cases trap : v.status = .trapped
          · have tz : z.status = .trapped := proj.status.trans (by rw [trap]; rfl)
            rw [stopped (by rw [tz]; intro h; cases h)] at endRun
            subst y
            have quiet : observeAction e.action = [] := by
              rcases info.trapped.mp trap with over | ⟨i,pc⟩
              · rw [over]; rfl
              unfold stepConc at go
              rw [ad.1,show s.threads.find? c.toSolo.tid = some t from get] at go
              dsimp only at go
              split at go <;> try contradiction
              split at go <;> try contradiction
              rw [Conc.transition,pc] at go
              cases go; rfl
            apply beforeTrap eq word tz
            · rw [(projectLogs proj).1,(projectLogs eq).1,info.logs.io,quiet]; exact List.append_nil _
            rw [(projectLogs proj).2,(projectLogs eq).2,info.logs.mmio,quiet]; exact List.append_nil _
          have replay : (machine p ct k).step s c.toSolo = .ok v e ∧
              (lim = k ∨ ¬(machine p ct k).overflows v) := by
            rcases limit with rfl | no
            · exact ⟨go,.inl rfl⟩
            obtain ⟨u,b,other,_⟩ := stepConc_sound (mmio := zeroMmio) (limit := k)
              wf (ExternContract.closed (ext := noExtern) closed) ad
            obtain ⟨ne,next⟩ := nextNoOverflow no ad other
            obtain ⟨rfl,rfl⟩ := sameStep go other (fun h => trap (info.trapped.mpr (.inl h))) ne
            exact ⟨other,.inr next⟩
          obtain ⟨ds,u,x,legal,run,pr,ret,io,mmio,same⟩ :=
            (ih ss proj wf' (wordStep entry wf solo ad go) replay.2 endRun).witness
          refine ⟨c.toSolo::ds,u,x,Execution.cons (a := machine p ct k) (c := c.toSolo) ad replay.1 legal,?_,pr,ret,io,mmio,?_⟩
          · have act : stepConc p ct zeroMmio noExtern k s c.toSolo = .ok v e := replay.1
            change runSteps p ct zeroMmio noExtern k s _ = _
            rw [runSteps,ad.1,act]; exact run
          intro no
          rw [List.map_cons,(same no).1,(same no).2]
          exact ⟨rfl,rfl⟩
      rw [stopped (by rw [trap]; intro h; cases h)] at endRun
      subst y
      exact beforeTrap eq word trap io mmio

end LambekX86Proof.Bridge

namespace LambekX86Proof.Flat
open LambekSpec Bridge

theorem WordResult.of_entryOK {p : Prog} (ver : verifyProg p = .ok ())
    (entry : entryOK p = true) : WordResult p := by
  rintro y ⟨rt,r,lim,cs,⟨solo,closed,built,code,addr,ok,init⟩,run,good,_⟩ vs halt
  obtain ⟨ct,col⟩ := verifyProg_collectProgTypes ver
  obtain ⟨s,conc,_⟩ := Entry.liftRaw solo init
  have src := start ver solo entry built ok init col conc
  obtain ⟨_,u,_,_,_,pr,word,_,_,same⟩ := (liftRun entry closed src.agree src.solo src.eq
    src.wf (by intro _ h; cases src.live.symm.trans h) (.inl rfl) run good).witness
  obtain ⟨_,rfl⟩ := same (by rw [halt]; intro h; cases h)
  apply word
  rw [pr.status] at halt
  cases st : u.status <;> rw [st] at halt <;> cases halt
  rfl

end LambekX86Proof.Flat
