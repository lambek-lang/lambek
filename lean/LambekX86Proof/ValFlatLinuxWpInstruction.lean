import LambekX86Proof.ValFlatLinuxWpAddress
import LambekX86Proof.ValFlatLinuxWpInvariant
import LambekX86Proof.ValFlatStackFault

/-! Invert a scalar dispatch that starts with a write. After the first
memory request nothing further needs to be inspected. -/
namespace LambekX86Proof.Flat.StackFault.First
open X86 X86.User X86.Sem X86.Insn
variable {α β : Type} {z : Size} {h : UserConfig} {r : Regs} {env : Env}

theorem Good.mov (i : Move) (ok : LambekX86Proof.scalarOp (.move i)) : Good i.run := by
  cases i <;> try contradiction
  case mov p => exact .bind (.right p) fun _ => .dest _ _
  case extend => exact .bind (.source _) fun _ _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case cwd | lea => exact fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case cmovcc dst src =>
    cases dst <;> try contradiction
    rw [Move.run]
    refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
    dsimp only
    split
    all_goals
      first | refine .bind .showing fun _ => ?_ | refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
      refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
      split
      · exact fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
      exact .bind (.source src) fun _ _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case bswap size _ =>
    cases size
    · exact fun _ _ _ _ => .pick true .any
    all_goals exact fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case nop => exact fun _ _ _ o => .ret o
  case ud2 => exact fun _ _ _ _ => .exit

theorem Good.exchange (i : Exchange) (ok : scalarOp (.exchange i)) : Good i.run := by
  cases i <;> try contradiction
  exact .bind (.read _) fun _ => .bind (.modify _ _) fun _ => .wrote _ _

theorem Good.stack (i : StackInstr) (ok : scalarOp (.stack i)) : Good i.run := by
  cases i <;> try contradiction
  case push => exact .bind (.value _) fun _ => .stop (.push _ _)
  case pop dst =>
    cases dst
    · exact .endBind (.pop _)
    refine .bind ?_ fun _ => .endBind (.pop _)
    unfold movedStack
    exact .bind (fun _ _ _ o => .ret o) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
      .cond (fun _ _ _ o => .pick false (.ret o)) (fun _ _ _ o => .ret o)

theorem Good.arith (i : Arithmetic) (ok : scalarOp (.arithmetic i)) : Good i.run := by
  cases i <;> try contradiction
  case alu operands effect =>
    cases operands <;> cases effect <;> try contradiction
    rename_i x
    cases x
    · exact .bind (.value _) fun _ => .updated _ _ _ fun _ _ => .flags _
    exact .bind (.immediate _) fun _ => .updated _ _ _ fun _ _ => .flags _
  case unary dst effect =>
    cases dst <;> cases effect <;> try contradiction
    rw [Arithmetic.run]
    exact .updated _ _ _ fun _ _ => .flags _
  case not dst =>
    cases dst <;> try contradiction
    rename_i x
    exact .bind (.modify x _) fun _ _ _ _ o => .ret o
  case cmp p =>
    exact .bind (.source _) fun _ => .bind (.right p) fun _ _ _ _ o =>
      .ret ⟨{o.user with},o.system,o.hidden⟩
  case test => exact .bind (.source _) fun _ => .bind (.immediate _) fun _ => .changed _
  case mul effect =>
    cases effect <;> try contradiction
    exact .bind (fun _ _ _ o => .ret o) fun _ => .bind (.source _) fun _ =>
      .bind (.gprWrite _ _ _) fun _ => .bind (.wrote _ _) fun _ => .flags _
  case imul dst _ effect =>
    cases dst <;> cases effect <;> try contradiction
    exact .bind (fun _ _ _ o => .ret o) fun _ => .bind (.source _) fun _ =>
      .bind (.product _ _) fun _ _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case imulImm effect =>
    cases effect <;> try contradiction
    exact .bind (.source _) fun _ => .bind (.product _ _) fun _ _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  case div effect =>
    cases effect <;> try contradiction
    exact .bind (.read _) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
      .bind (.source _) fun _ => .bind (.whether (fun _ _ _ _ => .exit)) fun _ =>
      .bind (.gprWrite _ _ _) fun _ => .bind (.wrote _ _) fun _ => .flags _

theorem Good.loose (n k op) : Good (ShiftOp.loose n k op) := by
  cases op <;> first
    | exact .showing
    | exact fun _ _ _ o => .ret o
    | exact .bind .chip fun _ _ _ _ o => .ret o

theorem Good.shift (i : Shift) (ok : scalarOp (.shift i)) : Good i.run := by
  cases i <;> try contradiction
  rename_i op size dst count eff
  cases dst <;> cases eff <;> try contradiction
  rename_i x
  have masked : Good (count.masked size) := by cases count <;> exact fun _ _ _ o => .ret o
  refine .bind masked fun k => .bind (.whether (.firstFlags (x.rmwDest _) _)) fun _ =>
    .bind ?_ fun _ => .whether (.bind (.loose _ _ _) fun _ => .flags _)
  cases x
  · rename_i reg
    exact .modify (.reg reg) _
  exact .bind .maybeShow fun _ => .cond (.endBind (.mem _ _ _)) (.endBind (.mem _ _ _))

theorem Good.bits (i : BitOps) (ok : scalarOp (.bitOps i)) : Good i.run := by
  cases i <;> try contradiction
  case setcc => exact .bind (fun _ _ _ o => .ret o) fun _ => .dest _ _
  case bt base offset =>
    refine .bind ?_ fun _ => .bind ?_ fun _ _ _ _ _ => .pick true .any
    · cases offset
      · exact .bind (.read _) fun _ _ _ _ o => .ret o
      exact fun _ _ _ o => .ret o
    cases base
    · exact .bind (.read _) fun _ _ _ _ o => .ret o
    exact .bind (fun _ _ _ o => .pick false (.ret o)) fun _ => .bind (.endBind (.mem _ _ _))
      fun _ _ _ _ o => .ret o
  case scan =>
    refine .bind (.source _) fun _ => .bind ?_ fun _ => ?_
    · exact .bind (fun _ _ _ o => .ret o) fun _ => .cond (.whether .skip) (.gprWrite _ _ _)
    exact .bind (fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩) fun _ =>
      .bind .chip fun _ => .cond (fun _ _ _ _ => .pick true .any) .unless

theorem Good.branch (i : Branch) (ok : scalarOp (.branch i)) : Good i.run := by
  cases i <;> try contradiction
  case jmp => exact .bind (fun _ _ _ o => .ret o) fun _ => .stop (.jump _ _)
  case jcc =>
    exact .bind (fun _ _ _ o => .ret o) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
      .whether (.bind (.whether .skip) fun _ =>
        .bind (fun _ _ _ o => .ret o) fun _ => .stop (.jump _ _))
  case call => exact .bind (fun _ _ _ o => .ret o) fun _ => .stop (.call _ _ _)
  case callIndirect => exact .bind (.source _) fun _ => .endBind (.call _ _ _)
  case jmpIndirect => exact .bind (.source _) fun _ => .endBind (.jump _ _)
  case ret =>
    refine .endBind ?_
    intro env r h o
    rw [popReturn,bind_done (m := regs) rfl rfl,shadowOff o,ite_eq_right (by decide)]
    exact Stops.pop _ env r o

theorem Good.map {f : α → Sem β} (ok : ∀ a, Good (f a)) (xs) : Good (Sem.mapM f xs) := by
  induction xs with
  | nil => exact fun _ _ _ o => .ret o
  | cons _ _ ih => exact .bind (ok _) fun _ => .bind ih fun _ _ _ _ o => .ret o

theorem Good.applies (m : MsrSwitch) : Good m.applies := by
  refine .bind ?_ fun _ _ _ _ o => .ret o
  unfold PlatformMsr.setting
  refine .bind (fun _ _ _ o => .ret o) fun _ => .bind ?_ fun _ => ?_
  · unfold PlatformMsr.described
    dsimp only
    split
    · exact fun _ _ _ _ => .msr
    exact fun _ _ _ o => .ret o
  split
  · exact fun _ _ _ _ => .msr
  exact fun _ _ _ o => .ret o

theorem Good.shown (leaf ecx) : Good (shownLeaf leaf ecx) := by
  refine .bind ?_ fun _ => .bind (.map ?_ _) fun _ _ _ _ o => .ret o
  · unfold hiddenByMode
    exact .bind (fun _ _ _ o => .ret o) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
      .cond (fun _ _ _ o => .ret o) (.cond (fun _ _ _ _ => .any) (fun _ _ _ o => .ret o))
  intro x
  unfold hiddenIn
  refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
  exact .cond (.bind (.applies _) fun _ _ _ _ o => .ret o) (fun _ _ _ o => .ret o)

theorem Good.leaf (a b) : Good (cpuidLeaf a b) := by
  unfold cpuidLeaf
  refine .bind (fun _ _ _ o => .ret o) fun c => ?_
  dsimp only
  split
  all_goals
    first | refine .bind (.applies _) fun _ => ?_ | refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
    split
    all_goals
      first | refine .bind (.applies _) fun _ => ?_ | refine .bind (fun _ _ _ o => .ret o) fun _ => ?_
      exact .cond (.bind (fun _ _ _ o => .ret o) fun _ => .bind (.shown _ _) fun _ _ _ _ _ =>
        .pick true .any) (.cond (fun _ _ _ o => .ret o) (.shown _ _))

theorem Good.cpuid : Good SystemInstr.cpuid.run := by
  refine .bind (fun _ _ _ o => .ret o) fun _ =>
    .bind (.whether (.bind (.bind (.map .applies _) fun _ _ _ _ o => .ret o) fun _ =>
      .whether (fun _ _ _ _ => .exit))) fun _ =>
    .bind (fun _ _ _ o => .ret o) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
    .bind (.leaf _ _) fun _ _ _ _ _ => .fence

theorem Good.drop (optional : α → Bool) (xs) : Good (dropAny optional xs) := by
  induction xs with
  | nil => exact fun _ _ _ o => .ret o
  | cons _ _ ih =>
    exact .bind ih fun _ => .cond (fun _ _ _ _ => .any) (fun _ _ _ o => .ret o)

theorem Good.xget : Good (Instr.state .xgetbv).dispatch := by
  refine .bind (fun _ _ _ _ => ?_) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
    .bind ?_ fun _ _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  · rename_i env r h o
    change Head _ _ (udIf (!r.cr4.osxsave) env r)
    cases r.cr4.osxsave
    · exact .exit
    exact .ret o
  refine .bind (fun _ _ _ o => .ret o) fun _ => .bind (fun _ _ _ o => .ret o) fun _ =>
    .cond (fun _ _ _ o => .ret o) (.bind (.whether (fun _ _ _ _ => .exit)) fun _ =>
      .bind (.bind ?_ fun _ => .drop _ _) fun _ _ _ _ o => .ret o)
  exact .bind (fun _ _ _ o => .ret o) fun _ => .bind .chip fun _ =>
    .bind .maybeShow fun _ _ _ _ o => .ret o

theorem dispatch {i : Instr} {sp : U64} (o : Ordinary h r) (ok : scalarOp i)
    (other : i ≠ .far .syscall) (hit : WriteAt sp (i.dispatch env r)) :
    Segmentation.canonical r sp = true := by
  have good : Good i.dispatch := by
    cases i <;> try contradiction
    case move => exact .mov _ ok
    case exchange => exact .exchange _ ok
    case arithmetic => exact .arith _ ok
    case stack => exact .stack _ ok
    case branch => exact .branch _ ok
    case bitOps => exact .bits _ ok
    case shift => exact .shift _ ok
    case far i => cases i <;> contradiction
    case state i => cases i <;> try contradiction
                    exact .xget
    case system i => cases i <;> try contradiction
                     exact .cpuid
  rw [Segmentation.canonical,Cr4.linearBits,o.system.la57]
  exact (good env r o).canon hit

end LambekX86Proof.Flat.StackFault.First

/-! ## From fetched instructions to Linux attempts -/
namespace LambekX86Proof.Flat
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {ω σ α : Type} {W : World interface ω} {cfg : UserConfig} {fp : Footprint}
  {a : IntRegs} {v : V} {g : TraceSpec interface} {sp : U64} {r : Regs} {Q : Post}
  {p : Program σ} {i : σ}

private theorem writeWp {S : Scope} {t : Prog α} {P : α → InstrState → Prop} {E}
    (hit : WriteAt sp t) (gap : Gap v sp) (plain : Plain r.user)
    (can : Segmentation.canonical r sp)
    (fault : ∀ d c, E (.pageFault sp write64 c) ⟨r,v.mem,d⟩) :
    LinuxWp cfg S.linux v.kernel fp P E t ⟨r,v.mem,false⟩ := by
  induction hit with
  | choice _ ih => exact ⟨trivial,fun b _ => ih b⟩
  | translate failed _ =>
    refine ⟨?_,?_,?_⟩
    · simp [Req.Modelled,Access.isShadow,Access.isUser,plain.keys,can]
    · intro s j a eq ans
      rw [gap.answer eq ans,failed]
      exact fault _ _
    intro c
    rw [failed]
    exact fault _ _

/-- SYSCALL has an ordinary WP even with an exception continuation that
rejects every fault. Thus it cannot have a WriteAt prefix. -/
private theorem notSyscall {t : Prog α} {x : InstrState} {P : α → InstrState → Prop}
    {space : AddressSpace} (hit : WriteAt sp t)
    (w : Wp cfg space fp P (fun _ _ => False) t x) : False := by
  induction hit with
  | @choice d _ _ ih =>
    have possible : ∃ b, (cfg.cfg.profile d).admits b := by
      cases cfg.cfg.profile d
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨b,h⟩ := possible
    exact ih b (w.2 b h)
  | translate failed _ =>
    have impossible := w.2.2.1 .notPresent
    change Wp _ _ _ _ _ _ _ at impossible
    rw [failed] at impossible
    exact impossible

private theorem canonical {insn : Instr} {env : WpEnv} {x : InstrState}
    (o : Ordinary env.config r) (ok : scalarOp insn)
    (hit : WriteAt sp (insn.dispatch env.env r)) :
    Segmentation.canonical r sp = true := by
  refine First.dispatch o ok ?_ hit
  rintro rfl
  let s := {env with onFault := fun _ _ => False}
  have w : s.Runs X86.Insn.execSyscall r x (fun _ _ _ => True) :=
    .systemCall o (fun _ _ _ => trivial)
  exact notSyscall hit w

def LinuxInstruction (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (p : Program σ) (i : σ) (a : IntRegs) (v : V) : Prop :=
  ∀ r : Regs, ∀ j, (p.plan 0).Inv i r.user v → intRegs r.user = a →
    ThreadMode cfg (p.scope.linux.hasTiles v.kernel 0) r.system → NothingPending r.hidden →
    LinuxWp cfg p.scope.linux v.kernel fp
      ((p.plan 0).Done fp p.scope.linux W g 0 i v) ((p.plan 0).Raised fp p.scope.linux W g 0 i v)
      (scalarIsa (cfg.cfg.cpu j) r .instruction) ⟨r,v.mem,false⟩

/-- An attempt either advances directly or leaves a mapped retry. The
retry is one ordinary instruction, so growth cannot create a cycle. -/
def LinuxAdvance (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (a : IntRegs) (v : V) (Q : Post) : Prop :=
  ∀ σ (p : Program σ) i, p.scope = .alone →
    (∀ b y, Q b y → p.After i b y) →
    (∀ b y, Step cfg fp W g b y Q → p.After i b y) →
    LinuxInstruction cfg fp W g p i a v

theorem LinuxAdvance.ofAdvance (step : Advance cfg fp W g a v Q) :
    LinuxAdvance cfg fp W g a v Q :=
  fun σ p i scope k _ r j now eq mode settled =>
    .ofWp (step σ p i scope k r j now eq mode settled)

theorem LinuxAdvance.ofStep (step : Step cfg fp W g a v Q) : LinuxAdvance cfg fp W g a v Q :=
  .ofAdvance (.ofStep step)

theorem LinuxAdvance.ofStackAccess (access : StackAccess cfg fp W g a v sp Q) :
    LinuxAdvance cfg fp W g a v Q := by
  rcases access with step | ⟨gap,bs,insn,next,fetch,hit,raised⟩
  · exact .ofStep step
  rintro σ p i _ _ retry r j now rfl mode settled
  rw [scalarIsa,isaWithin_plain mode.1.runsPlainly]
  let env : WpEnv := ⟨cfg,v.kernel.space,fp,(p.plan 0).Raised fp p.scope.linux W g 0 i v,
    cfg.cfg.cpu j,r⟩
  have o : Ordinary cfg r := ⟨now.1,mode.1,settled⟩
  have restarts : env.Restarts ⟨r,v.mem,false⟩ := fun _ _ cause granted =>
    paging_wp rfl (X86.User.Linux.pageFault_wp (cause := cause) now.2.1
      (Option.some_get granted).symm (Program.again now))
  have within := fetch.inSubset _ o rfl
  have after := hit env.env _ (o.fetched bs.length) (by rw [← fetch.next]; rfl)
  let x : InstrState := ⟨r,v.mem,false⟩
  have can : Segmentation.canonical r sp :=
    canonical (env := env) (x := x) (r := {r with user := fetched r.user bs.length})
      (o.fetched _) (Bool.and_eq_true_iff.mp within).1 after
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
  exact writeWp after.bind gap now.1 can (raised σ p i retry r now rfl)

end LambekX86Proof.Flat
