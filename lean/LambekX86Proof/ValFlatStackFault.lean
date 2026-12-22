import LambekX86Proof.ValFlatStackFaultStart

/-! Startup through the first potentially faulting call, with the verified
suffix to main. No minimum stack budget is needed for startupCut_fault. -/
namespace LambekX86Proof.Flat
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {ω : Type} {W : World interface ω} {e h launch}
  {s : Closed interface State ω} {x : ProcessImage} {fp : Footprint}
  {a : IntRegs} {v : V} {g : TraceSpec interface} {cfg : UserConfig}
  {P Q : Post} {sp : U64}

private theorem mapStep (step : Step cfg fp W g a v P) (k : ∀ b y, P b y → Q b y) :
    Step cfg fp W g a v Q :=
  fun _ _ _ after => step _ _ _ fun b y post => after b y (k b y post)

theorem StackAccess.map (access : StackAccess cfg fp W g a v sp P)
    (k : ∀ b y, P b y → Q b y) : StackAccess cfg fp W g a v sp Q := by
  rcases access with step | ⟨gap,bs,insn,next,fetch,hit,raised⟩
  · exact .inl (mapStep step k)
  exact .inr ⟨gap,bs,insn,next,fetch,hit,fun σ p i after =>
    raised σ p i fun b y step => after b y (mapStep step k)⟩

private theorem initialAbort (safe : Safe view l m base) (empty : v.trace = []) :
    Matches view l m base v.trace (.killed SIGSEGV) := by
  obtain ⟨t,eq⟩ := safe.1 (fun _ => {})
  refine stackAbort (src := t) (dst := t) ⟨_,eq⟩ (.refl _) ?_
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := eq
  unfold TraceRel
  rw [empty]
  exact ⟨rfl,rfl⟩

/-- The entry invariant exposes all mapped pages, including any page gained
during startup. LoadedStack.framed recovers the 56-byte invariant when it fits. -/
def MainEntry (view : ElfView) (l : FlatLayout) (base first top : Nat) (launch : Launch)
    (fp : Footprint) : Post := fun b y =>
  b.rip = pc view base l.mainOff ∧ b.gpr.get .rsp = stackAt top 8 ∧
  y.kernel.stack.low * pageBytes + 16 ≤ top ∧
  Start.LoadedStack view base first fp y top launch ∧
  ReturnSlot fp y (stackAt top 8) (pc view base 63)

/-- The first call is the only access which can fault. RSP is aligned to
16 bytes, so if the call slot is mapped, the RBX save is mapped too. -/
theorem startupCut_fault (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (image : InitialImage view base h launch s x)
    (safe : Safe view l m base)
    (main : ∀ b y, MainEntry view l base x.frames x.rsp launch s.kernel.space.footprint b y →
      Block h.config s.kernel.space.footprint W (goal view l m base) Q b y) :
    let f := s.kernel.space.footprint
    let finish := Block h.config f W (goal view l m base) Q
    Block h.config f W (goal view l m base) (fun b y =>
      StackAccess h.config f W (goal view l m base) b y (stackAt x.rsp 8) finish ∧
      (x.stackLow * pageBytes < x.rsp →
        (y.kernel.space.lookup .write (stackAt x.rsp 8).toNat).isSome))
      (intRegs x.regs) s.machine.view := by
  obtain ⟨start,feats,exit⟩ := stubs ok eq
  have u := Start.LoadedStack.initial image
  have rip : (intRegs x.regs).rip = pc view base 0 := by
    change x.regs.rip = _
    rw [image.rip,pc,Nat.add_zero]
  have rsp : (intRegs x.regs).gpr.get .rsp = stackAt x.rsp 0 :=
    (BitVec.ofNat_toNat 64 (x.regs.gpr.get .rsp)).symm
  have more : checkScript view 39 ((startup view l.mainOff).drop 7) = true := suffix_ok 7 start
  have invoke : At view 39 5 (.branch (.call .b64 27)) := (checkScript_cons.mp more).1
  refine Start.prologue ready start u rip rsp image.argc fun b y here stack floor started =>
    .done ⟨?_,?_⟩
  · have target : (pc view base (39+5) + 27#64).toNat < 2^47 := by
      rw [show pc view base (39+5) + 27#64 = pc view base 71 from pc_add _ _ 44 27]
      exact At.low (checkScript_cons.mp feats).1 started.code
    have access := call_or_fault (W := W) (g := goal view l m base) started.probe
      (initialAbort safe started.silent) (invoke.fetch started.code here ready rfl)
      (stack.trans (started.up 0 (by decide)).symm) target
    exact access.map fun _ _ out => Start.afterCall (a := b) ready start feats exit started
      (entryLow ok eq started.code) (fun c z h₁ h₂ room loaded ret =>
        main c z ⟨h₁,h₂,room,loaded,ret⟩) out
  · intro pos
    have low : s.machine.view.kernel.stack.low = x.stackLow := by rw [image.machine]; rfl
    rw [← low,← floor] at pos
    obtain ⟨_,slot⟩ := started.slot 8 (Start.positiveRoom pos image.rsp) (by decide)
    obtain ⟨p,found,_⟩ := slot.write.at (k := 0) (by rw [slot.size]; decide)
    exact Option.isSome_iff_exists.mpr ⟨p,found⟩

/-- Even one byte of positive room suffices, by the loader's alignment.
In particular, this covers launches with a 37-byte guarantee. -/
theorem positiveOfLaunch (image : InitialImage view base h launch s x)
    (positive : 0 < launch.stackBytes) :
    x.stackLow * pageBytes < x.rsp := by
  have above := image.valid.stackAbove
  have mapped := image.valid.stackSize.2.2.1
  unfold Launch.stackBytes pageBytes at *
  omega

theorem Cuts.startup_positive (ok : checkFlatX86 view m = true)
    (eq : flatLayout view m = some l) (ready : ReadyHost e h .any launch W)
    (image : InitialImage view base h launch s x)
    (safe : Safe view l m base) (positive : x.stackLow * pageBytes < x.rsp)
    {ι : Type} (R : ι → ι → Prop) (atCut : ι → Post)
    (main : ∀ b y, MainEntry view l base x.frames x.rsp launch s.kernel.space.footprint b y →
      Block h.config s.kernel.space.footprint W (goal view l m base)
        (fun c z => ∃ j, atCut j c z) b y)
    (next : ∀ i b y, atCut i b y →
      Advance h.config s.kernel.space.footprint W (goal view l m base) b y
        (Block h.config s.kernel.space.footprint W (goal view l m base) (fun c z =>
          MainPost view base s.kernel.space.footprint x.rsp (goal view l m base) c z ∨
          ∃ j, R j i ∧ atCut j c z)))
    (down : Terminates view l m base → ∀ i b y, atCut i b y → Acc R i) :
    Cuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view := by
  refine ⟨ι,R,atCut,(startupCut_fault ok eq ready image safe main).seq ?_,?_,down⟩
  · rintro b y ⟨step | ⟨gap,_⟩,mapped⟩
    · exact .step step fun _ _ block => block
    have := mapped positive
    rw [gap.lookup] at this
    contradiction
  · intro i b y here σ prog idx scope k
    refine next i b y here σ prog idx scope fun c z more => k c z (more.seq ?_)
    rintro d w (returned|again)
    · exact finishMain ok eq ready returned _
    exact .done again

/-- Without an access below the first page, the old 56-byte invariant
cannot be obtained merely by changing registers or memory contents. -/
theorem noFramedOfShort (image : InitialImage view base h launch s x)
    (short : x.rsp < x.stackLow * pageBytes + 56)
    (same : v.kernel.pages = s.kernel.pages) (bottom : Nat) :
    ¬ Start.Framed view base bottom fp v x.rsp launch := by
  intro u
  have before := image.belowStack
  have above := image.valid.stackSize.2.1
  have high := u.low
  unfold taskSize pageBytes at high
  let j := x.stackLow * pageBytes - 1
  have lo : x.rsp - 56 ≤ j := by unfold j pageBytes at *; omega
  have hi : j < x.rsp := by unfold j pageBytes at *; omega
  let ptr := Bits.ofNat 64 j
  have addr : ptr.toNat = j := Nat.mod_eq_of_lt (by omega)
  have below : pageOf ptr + 1 = x.stackLow := by
    unfold pageOf
    rw [addr]
    unfold j pageBytes at *
    omega
  have absent := (Start.initialGap image (by rw [addr];omega) below).absent
  obtain ⟨_,rd,_⟩ := u.room j lo hi
  obtain ⟨_,found,_⟩ := rd.head
  obtain ⟨_,mapped,_⟩ := lookupPage (v := v) found
  change s.kernel.pages.get (ptr.toNat / pageBytes) = none at absent
  rw [addr] at absent
  rw [same,absent] at mapped
  contradiction

end LambekX86Proof.Flat
