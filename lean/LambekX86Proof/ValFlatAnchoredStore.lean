import LambekX86Proof.ValFlatAnchoredFault
import LambekX86Proof.ValFlatAnchoredLoad

/-! Execute the first scalar store into the guard page. The fault path
returns a retry on mapped memory or a terminal resource observation. -/
namespace LambekX86Proof.Flat.Stitch.FirstWrite
open X86 X86.User X86.User.Linux RuntimeWP StackFault Insn

variable {cfg : UserConfig} {v : V} {fp : Footprint} {sp : U64} {first top cursor : Nat}
  {seg : Seg} {origin : AddrOrigin} {d : U64} {w : Size} {src : RegImm w}

private theorem dispatch {S : Scope} {x : InstrState} {env : Sem.Env} {r : Regs}
    {E : Exception → InstrState → Prop} {P : Unit × Regs → InstrState → Prop}
    (o : Ordinary cfg r) (plain : Plain x.saved.user)
    (flat : seg = .ds ∨ seg = .ss)
    (address : WpEnv.scalarAddr (intRegs r.user) origin d = sp)
    (low : sp.toNat + w.bytes ≤ 2^47)
    (gap : Gap v sp) (adj : pageOf sp + 1 = v.kernel.stack.low)
    (room : Scratch fp v (v.kernel.stack.low * pageBytes) top) (fits : sp.toNat + w.bytes ≤ top)
    (retry : ∀ hi : U64, (v.kernel.space.lookup .write hi.toNat).isSome →
      ∀ c, E (.pageFault hi write64 c) {x with delayed := true})
    (fail : ∀ delay c, E (.pageFault sp write64 c) {x with delayed := delay}) :
    LinuxWp cfg S.linux v.kernel fp P E
      ((Instr.move (.mov w (.mem ⟨seg,origin,d,.b64⟩ src))).dispatch env r) x := by
  have pos : 0 < w.bytes := by cases w <;> decide
  have small : w.bytes ≤ 8 := by cases w <;> decide
  have span : Span sp w.bytes := ⟨low,pos⟩
  have zero : Segmentation.longModeBase r seg = 0#64 := by rcases flat with rfl | rfl <;> rfl
  have eq : locateMem ⟨seg,origin,d,.b64⟩ w.bytes .write env r =
      Sem.lift (Physical.locate sp w.bytes write64) env r :=
    bind_done (WpEnv.Unaligned.address address)
      (bind_done (o.linearAligned (.flat zero span) span) (bind_done (o.programAccess _) rfl))
  cases src
  case' reg dst => cases dst
  all_goals
    change LinuxWp _ _ _ _ _ _
      ((locateMem ⟨seg,origin,d,.b64⟩ _ .write env r).bind _) _
    rw [eq]
    exact .bind (.bind (locate plain low small gap adj room fits retry fail pos))

variable {ω : Type} {W : World interface ω} {g : TraceSpec interface} {Q : Post}
  {a : IntRegs} {bs : List Byte} {next : U64}

theorem advance (res : Reservation fp v first top cursor)
    (lo : cursor ≤ sp.toNat) (fits : sp.toNat + w.bytes ≤ top)
    (miss : sp.toNat < v.kernel.stack.low * pageBytes)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg fp a v bs
      (.move (.mov w (.mem ⟨seg,origin,d,.b64⟩ src))) next)
    (flat : seg = .ds ∨ seg = .ss)
    (address : WpEnv.scalarAddr {a with rip := next} origin d = sp)
    (mapped : ∀ y, Growth fp v y first (pageOf sp) → Step cfg fp W g a y Q) :
    LinuxAdvance cfg fp W g a v Q := by
  have low : sp.toNat + w.bytes ≤ 2^47 := by
    have := res.pages.low
    unfold taskSize pageBytes at this
    omega
  have pos : 0 < w.bytes := by cases w <;> decide
  have wait := res.state.resolve_left fun h => Nat.not_lt.mpr (Nat.le_trans h.1 lo) miss
  have adj : pageOf sp + 1 = v.kernel.stack.low := by
    have := wait.near
    unfold pageOf pageBytes at *
    omega
  have gap := wait.guardPage sp (by omega) adj
  let insn := Instr.move (.mov w (.mem ⟨seg,origin,d,.b64⟩ src))
  rintro σ p i _ _ retry r j now rfl mode settled
  rw [scalarIsa,isaWithin_plain mode.1.runsPlainly]
  let env : WpEnv := ⟨cfg,v.kernel.space,fp,(p.plan 0).Raised fp p.scope.linux W g 0 i v,
    cfg.cfg.cpu j,r⟩
  have o : Ordinary cfg r := ⟨now.1,mode.1,settled⟩
  let x : InstrState := ⟨r,v.mem,false⟩
  have restarts : env.Restarts x := fun _ _ cause granted =>
    paging_wp rfl (X86.User.Linux.pageFault_wp (cause := cause) now.2.1
      (Option.some_get granted).symm (Program.again now))
  have within := fetch.inSubset _ o rfl
  refine LinuxWp.bind ?_
  change LinuxWp _ _ _ _ _ _ (cycleWithin lambekScalarSubset env.env r) _
  unfold cycleWithin cycleWith
  rw [bind_done (m := Sem.regs) rfl rfl,bind_done o.beforeFetch rfl,bind_done o.dialect rfl]
  refine LinuxWp.bind (.ofWp ?_)
  have fetchWp {P : (Option Instr × Regs) → InstrState → Prop}
      (done : P (some insn,{r with rip := r.rip + Bits.ofNat 64 bs.length}) x) :
      env.Wp (Decode.fetch (lambekScalarSubset r) [] []
        (X86.decode ⟨env.env.cpu,.long64,r.cr4.osxsave && r.xcr0.apx,false⟩) env.env r) x P :=
    WpEnv.Runs.fetch (s := env) (Q := fun val reg => P (val,reg)) (fetch.decodes j _)
      within o now.1 fetch.low fetch.code restarts (fun _ bad => nomatch bad) done
  refine fetchWp ?_
  change LinuxWp _ _ _ _ _ _ (insn.runWithTraps r env.env _) _
  rw [Instr.runWithTraps,Instr.runWithTrapsAs,bind_done (o.afterFetch _) rfl]
  change LinuxWp _ _ _ _ _ _ (Prog.bind _ _) _
  rw [(o.fetched _).watching, Ordinary.run (env := env.env) o]
  refine LinuxWp.bind (dispatch (o.fetched bs.length) now.1 flat ?_ low gap adj
    res.pages.mapped fits (fun hi held c => restarts hi write64 c held) ?_)
  · rw [← fetch.next] at address
    exact address
  intro delay cause
  refine StackFault.pageFault_wp now.2.1 res.pages.empty gap res.pages.reserve dies
    fun y grew junk => ?_
  obtain ⟨j,edge,after⟩ := retry _ _ (mapped y grew)
  have idle : y.kernel.Plain 0 := by
    rw [grew.result]
    simp only [extendStack,grew.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact {now.2.1 with }
  exact .inl ⟨j,edge,{now.1 with },idle,after⟩

end LambekX86Proof.Flat.Stitch.FirstWrite
