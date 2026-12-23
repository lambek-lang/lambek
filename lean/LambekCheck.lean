import Lean
import LambekSpec
import LambekBackend
import LambekSpec.PCMTests
import LambekSpec.SimdArithTests
import LambekSpec.ConcViewTests
import LambekSpec.IndexTests
import LambekSpec.SyntaxTests
import LambekSpec.VerifyTests
import LambekSpec.PackSemanticsTests
import LambekSpec.CodecBinTests
import LambekSpec.RawMachineTests
import LambekSpec.ConcMemoryTests
import LambekSpec.ConcMachineTests
import LambekSpec.ConcHBTests
import LambekSpec.RichFactsTests
import LambekSpec.Passes.Tests
import LambekSpec.Passes.AlgOptTests
import LambekSpec.Passes.CertMemOpt
import LambekSpec.Passes.CertMemOptProof
import LambekSpec.Passes.CertTransportTests
import LambekSpec.Passes.MemOptTests
import LambekSpec.Passes.StructOptTests
import LambekBackend.ArchSpecTests
import LambekBackend.PhysMachineTests
import LambekBackend.EncodeX86Tests
import LambekBackend.DecodeX86Checks
import LambekBackend.SeedX86Tests
import LambekBackend.DecodeAArch64Tests
import LambekBackend.SeedAArch64Tests
import LambekBackend.DecodeRV32Tests
import LambekBackend.DecodeArm32Tests
import LambekBackend.DecodeThumb2Tests
import LambekBackend.Native.ArchTargetTests
import LambekBackend.Native.MSSASem
import LambekBackend.Native.ValMach
import LambekBackend.Native.V1V2Tests
import LambekBackend.Native.V3V4Tests
import LambekBackend.Native.VecX86Tests
import LambekBackend.Native.VecAArch64Tests
import LambekBackend.Native.LowerArm32
import LambekBackend.Native.LowerThumb2
import LambekBackend.Native.LowerRV32
import LambekBackend.Native.Tests
import LambekBackend.EmitWasmTests
import LambekBackend.PhysMachineTSOTests
import LambekProof.ArithVC
import LambekProof.CallWP
import LambekProof.CertFacts
import LambekProof.ConcDeadBranch
import LambekProof.ConcDeadBranchTests
import LambekProof.DeadBranch
import LambekProof.Examples
import LambekProof.Lifter
import LambekProof.MultiReplay
import LambekProof.RawWP
import LambekProof.SeedX86Compose
import LambekProof.Tests
import LambekProof.VCGen
import LambekProof.VCGenReplay
import LambekProof.VCGenReplayVerify
import LambekProof.VCGenTests

/-! Pin the M0, M1, M2, and M2.5 (ARMv8.0-A codec) propositions, including their
hypotheses, by checking the imported proof terms directly against the required types. -/

open LambekSpec LambekBackend

example : ∀ v : UInt64, IntWidth.u64.trunc64 v = v :=
  IntWidth.trunc64_u64

example : ∀ (w : IntWidth) (v : UInt64), decodeLE w (encodeLE w v) = some (w.trunc64 v) :=
  decodeLE_encodeLE

example : ∀ {w bs v}, decodeLE w bs = some v → encodeLE w v = bs :=
  @encodeLE_decodeLE

example : ∀ {ℓ lo mid hi : Nat} {m : Perm}, lo ≤ mid → mid ≤ hi →
    PCM.op (WorldPerm.slotRange ℓ lo mid m) (WorldPerm.slotRange ℓ mid hi m) =
      some (WorldPerm.slotRange ℓ lo hi m) :=
  @WorldPerm.slotRange_split

example : ∀ {ℓ lo hi : Nat} {a b c : Perm}, PCM.op a b = some c →
    PCM.op (WorldPerm.slotRange ℓ lo hi a) (WorldPerm.slotRange ℓ lo hi b) =
      some (WorldPerm.slotRange ℓ lo hi c) :=
  @WorldPerm.slotRange_op

example : ∀ {sh : SimdShape} {xs : List UInt64}, SimdValWf sh xs →
    decodeSimdBytes sh (encodeSimdBytes sh xs) = some xs :=
  @decode_encode_simd

example : ∀ {sh bs xs}, decodeSimdBytes sh bs = some xs → encodeSimdBytes sh xs = bs :=
  @encode_decode_simd

example : ∀ (a b : View) (k : Loc × Nat), (a.join b).get k = max (a.get k) (b.get k) :=
  View.get_join

example : ∀ {a b c : View}, a.le c → b.le c → (a.join b).le c :=
  @View.lub

example : ∀ {a : View} (d : RegDep a) (rs : List VReg), (d.joinDeps rs).le a :=
  @RegDep.joinDeps_bound

example : ∀ {a : View} (d : RegDep a) (live : List VReg), (d.pushFrame live).popFrame = d :=
  @RegDep.popFrame_pushFrame

example : ∀ {Γ : NomScope} (i : Inst) {s n} (v : Nat),
    Γ.freshNom s n = true → InstStable Γ i (i.setNom s n v) :=
  @InstStable.set_fresh

example : ∀ {Γ i j}, InstStable Γ i j → ∀ {σ : CallSubst}, Γ.closedCallSubst σ = true →
    ∀ (s : NomSort) (n : Nat), (Γ.memNom s n = true ∨ ((σ.bindings s).lookup n).isSome) →
    i.evalAtom s (σ.substNom s n) = j.evalAtom s (σ.substNom s n) :=
  @InstStable.substNom

example : ∀ {Γ i j}, InstStable Γ i j → ∀ {e}, Γ.closedPosExpr e = true →
    i.evalPos e = j.evalPos e :=
  @InstStable.evalPos

example : ∀ {Γ i j}, InstStable Γ i j → ∀ {e : ShareExpr}, e.varsIn Γ.shares = true →
    i.evalShare e = j.evalShare e :=
  @InstStable.evalShare

example : ∀ r : X86Reg, X86Reg.ofEncoding r.encoding = some r :=
  X86Reg.ofEncoding_encoding

example : ∀ r : X86Xmm, X86Xmm.ofEncoding r.encoding = some r :=
  X86Xmm.ofEncoding_encoding

example : ∀ (m : PhysMem) (a : PhysAddr) (w : IntWidth) (v : UInt64),
    (m.writeSharedBytes a (encodeLE w v)).read a w = some (w.trunc64 v) :=
  PhysMem.read_writeLE

example : ∀ {s t : PhysState} {frameBytes maxAlign : Nat},
    16 < maxAlign → s.enterFrame frameBytes maxAlign = some t → t.sp % maxAlign = 0 :=
  @PhysState.enterFrame_aligned

example : ∀ (frame : Option Nat) (i : PhysInstr), X86.isScalar i = true →
    ∃ code : X86.Scalar, X86.lower frame i = .scalar code :=
  no_xmm_in_scalar_encode

example : ∀ (fid : FuncId) (i : PhysInstr) (c : EncodedChunk) (d : DecodedChunk),
    X86.isScalar i = true → encodeInstr fid i = .ok c → decodeChunk c = some d →
    d.ops.flatMap HwOp.xmms = [] :=
  no_xmm_in_scalar_decode

example : ∀ (fid : FuncId) (i : PhysInstr), i.zeroByteFence = true →
    encodeInstr fid i = .ok ⟨[], []⟩ :=
  encode_system_fence_empty

example : ∀ (fid : FuncId) (i : PhysInstr), i.zeroByteFence = true →
    encodeInstr fid i = .ok ⟨[], []⟩ ∧ decodeChunk ⟨[], []⟩ = some ⟨[], []⟩ ∧
      (X86.lower none i).ops = [] :=
  decode_system_fence_empty

example : ∀ (fid : FuncId) (i : PhysInstr) (c : EncodedChunk), encodeInstr fid i = .ok c →
    c.fixups = [] ∨ ∃ off t, c.fixups = [⟨off, t, -4⟩] ∧ off + 4 ≤ c.bytes.length :=
  encode_fixup_bounds

example : ∀ (frame : Option Nat) (i : PhysInstr) (c : EncodedChunk), X86.encodeAt frame i = .ok c →
    decodeChunk c = some ⟨(X86.lower frame i).ops, c.fixups⟩ :=
  decodeChunk_encodeAt

example : ∀ (fid : FuncId) (i : PhysInstr) (c : EncodedChunk), encodeInstr fid i = .ok c →
    decodeChunk c = some ⟨(X86.lower none i).ops, c.fixups⟩ :=
  decodeChunk_encodeInstr

example : ∀ (a b : EncodedChunk) (x y : DecodedChunk),
    decodeChunk a = some x → decodeChunk b = some y →
    decodeChunk (a.append b) =
      some ⟨x.ops ++ y.ops, x.fixups ++ y.fixups.map (Fixup.rebase a.bytes.length)⟩ :=
  decodeChunk_append

example : ∀ {tid f g : Nat}, f ≠ g →
    PCM.Compat (WorldPerm.stackTopPerm tid f) (WorldPerm.stackTopPerm tid g) :=
  @stackTop_disjoint_frame

example : ∀ {p h code start}, RawHeap.initStaticHeap p code start = some h →
    StateWf p h [] 0 0 {} .empty [] [] .empty :=
  @StateWf.initStatics

example : ∀ {l m}, PackLogExt l m → ∀ {k e}, listGet l k = some e → listGet m k = some e :=
  @PackLogExt.lookup

example : ∀ {l m i pid ps v e}, LogRef l i pid ps v e →
    PackLogExt l m → LogRef m i pid ps v e :=
  @LogRef.mono_log

example : ∀ {p h l m e pd a}, EntrySat p h l e pd a →
    PackLogExt l m → EntrySat p h m e pd a :=
  @EntrySat.mono_log

section
variable {p : Prog} {h : RawHeap} {l m : PackLog} {tid frameId : Nat}

example : ∀ {i cap w}, CapDenote p h l tid frameId i cap w →
    PackLogExt l m → CapDenote p h m tid frameId i cap w :=
  @CapDenote.mono_log p h l m tid frameId

example : ∀ {i cs w}, CapListDenote p h l tid frameId i cs w →
    PackLogExt l m → CapListDenote p h m tid frameId i cs w :=
  @CapListDenote.mono_log p h l m tid frameId

example : ∀ {i : Inst} {r : PoolVar} {mode : PoolMode} {w s a b d x y},
    CapDenote p h l tid frameId i (.poolCap (.var r) (.share s) mode) w →
    i.evalShare s = some d → i.evalShare a = some x → i.evalShare b = some y →
    x.add? y = some d →
    ∃ left right,
      CapDenote p h l tid frameId i (.poolCap (.var r) (.share a) mode) left ∧
      CapDenote p h l tid frameId i (.poolCap (.var r) (.share b) mode) right ∧
      PCM.op left right = some w :=
  @poolCap_share_split p h l tid frameId
end

/-! M2 headline propositions (Propositions 6.2–6.7 and SeedX86 soundness). -/

example : ∀ {p : Prog} {types : ProgTypes} {s₀ : ConcState} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {args : List RawVal}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}
    {log : PackLog} {i : Inst} {w0 w : WorldPerm},
    verifyProg p = .ok () → collectProgTypes p = some types →
    initConcState p args code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    InitEntryOk p f args s₀.heap.raw log i w0 w → ExternContract p types ext →
    ∀ (cs : List SchedChoice), AdmissibleSchedule p types mmio ext limit s₀ cs →
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  @conc_sound_no_stuck

example : ∀ {p : Prog} {types : ProgTypes} {s₀ : ConcState} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] → p.hasExtern = false →
    ∀ (cs : List SchedChoice), AdmissibleSchedule p types mmio ext limit s₀ cs →
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  @conc_sound_no_stuck_nullary

example : ∀ {p : Prog} {f : Func} {s₀ : ConcState} {code : List (FuncId × PhysAddr)} {start : PhysAddr}
    {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat} {cs : List SchedChoice},
    verifyProg p = .ok () → collectProgTypes p = some types →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [(0, .effect .sync)] → p.hasExtern = false →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  @conc_sound_no_stuck_sync

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.noTrapAt limit = true → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    ScheduleAddrFits p types mmio ext limit s₀ cs →
    (∀ pre c tail, cs = pre ++ c :: tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ CleanStep s' ev) ∧
    (runSteps p types mmio ext limit s₀ cs).status ≠ .trapped :=
  @conc_trap_free_nullary

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.noTrapAt limit = true → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [(0, .effect .sync)] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    ScheduleAddrFits p types mmio ext limit s₀ cs →
    (∀ pre c tail, cs = pre ++ c :: tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ CleanStep s' ev) ∧
    (runSteps p types mmio ext limit s₀ cs).status ≠ .trapped :=
  @conc_trap_free_sync

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.noTrapAt limit = true → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      (∀ tid, AdmissibleChoice p u {tid} → StepAddrFits p.wordWidth u {tid}) →
      ∃ c s' ev, AdmissibleChoice p u c ∧ stepConc p types mmio ext limit u c = .ok s' ev ∧
        s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow :=
  @conc_progress_nullary

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.noTrapAt limit = true → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [(0, .effect .sync)] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      (∀ tid, AdmissibleChoice p u {tid} → StepAddrFits p.wordWidth u {tid}) →
      ∃ c s' ev, AdmissibleChoice p u c ∧ stepConc p types mmio ext limit u c = .ok s' ev ∧
        s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow :=
  @conc_progress_sync

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {cs : List SchedChoice} {s₀ : ConcState}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    Conc.TraceDRF (runTrace p types mmio ext limit s₀ cs) :=
  @conc_typed_drf_nullary

example : ∀ {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {cs : List SchedChoice} {s₀ : ConcState}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func},
    verifyProg p = .ok () → collectProgTypes p = some types → p.hasExtern = false →
    initConcState p [] code start = some s₀ →
    CodeAddrsOk p s₀.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [(0, .effect .sync)] →
    AdmissibleSchedule p types mmio ext limit s₀ cs →
    Conc.TraceDRF (runTrace p types mmio ext limit s₀ cs) :=
  @conc_typed_drf_sync

example : ∀ {p : Prog} {ct : ProgTypes} {rt : RawProgTypes} {s : ConcState} {r : RawState},
    Solo.Program p → collectProgTypes p = some ct → RawProgTypes.build p = some rt →
    ∀ {args code start}, initConcState p args code start = some s →
    initRawState p args code start = some r →
    ∀ (mm : MmioOracle) (lim : Nat) (o : RawOutcome),
    (∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps p ct mm noExtern lim s cs).outcome = some o.toConc) ↔
    (∃ cs : List RawChoice, (runRaw p rt mm noRawExtern lim cs r).outcome? = some o) :=
  @conc_solo_collapse

example : ∀ {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] →
    p.usesAddrObs = false → p.hasExtern = false →
    initConcState p [] code start₁ = some s →
    initConcState p [] code start₂ = some t →
    CodeAddrsOk p s.heap.raw.codeAddrs →
    Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds →
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome :=
  @placement_independent

example : ∀ {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat},
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.lookupFunc? p.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [(0, .effect .sync)] →
    p.usesAddrObs = false → p.hasExtern = false →
    initConcState p [] code start₁ = some s →
    initConcState p [] code start₂ = some t →
    CodeAddrsOk p s.heap.raw.codeAddrs →
    Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds →
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome :=
  @placement_independent_sync

example : ∀ {p : Prog} {types : ProgTypes} {limit : Nat}
    {f : Func} {s : ConcState} {code start cs ds} {o₁ o₂ : ConcOutcome},
    DetClosed p limit → collectProgTypes p = some types →
    p.lookupFunc? p.main = some f → f.quant = {} →
    initConcState p [] code start = some s →
    CodeAddrsOk p s.heap.raw.codeAddrs →
    DetSpace p types limit s →
    DetSchedule p types limit s cs →
    DetSchedule p types limit s ds →
    (runSteps p types zeroMmio noExtern limit s cs).outcome = some o₁ →
    (runSteps p types zeroMmio noExtern limit s ds).outcome = some o₂ →
    Conc.NamingEquiv o₁ o₂ :=
  @par_drf_deterministic_verified

example : ∃ types s o₁ o₂, collectProgTypes Det.forkJoin = some types ∧
    initConcState Det.forkJoin [] [(0, 8), (1, 16)] 4096 = some s ∧
    DetRunWf Det.forkJoin types 1 s Det.Fork.parentFirstSchedule ∧
    DetRunWf Det.forkJoin types 1 s Det.Fork.childFirstSchedule ∧
    (runSteps Det.forkJoin types zeroMmio noExtern 1 s Det.Fork.parentFirstSchedule).outcome = some o₁ ∧
    (runSteps Det.forkJoin types zeroMmio noExtern 1 s Det.Fork.childFirstSchedule).outcome = some o₂ ∧
    Conc.NamingEquiv o₁ o₂ :=
  Det.Fork.verified

example : ∀ {prog : Prog} {q : PhysProg} {types : RawProgTypes} {ct : ProgTypes}
    {sc : ConcState} {r : RawState} {lim : Nat} {rt : SoloRuntimeContract}
    {mm : RawMmioOracle} {o : RawOutcome} {code : List (FuncId × PhysAddr)}
    {start : PhysAddr} {m : PhysMem} {rsp : UInt64} {f : Func},
    verifyProg prog = .ok () → Solo.Program prog → prog.externs = [] →
    lowerSeedX86 prog = .ok q → collectProgTypes prog = some ct →
    RawProgTypes.build prog = some types →
    initConcState prog [] code start = some sc →
    initRawState prog [] code start = some r →
    prog.lookupFunc? prog.main = some f →
    f.quant = {} → f.paramVals = [] → f.paramCaps = [] →
    CodeAddrsOk prog r.heap.codeAddrs → SeedHeap r.heap m rt.zone →
    (∀ l b, r.heap.getBlock l = some b → b.isStack = false) →
    (∀ cs, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o →
      PhysRunBudget prog q types mm rt lim cs r (seedStart r m rsp)) →
    (∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps prog ct mm noExtern lim sc cs).outcome = some o.toConc) →
    ∃ cs out, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o ∧
      PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out :=
  @seedX86_conc_solo_sound_verified

/-! M2.5 ARMv8.0-A ISA & codec propositions. -/

example : ∀ r : A64Reg, A64Reg.ofEncoding r.encoding = some r :=
  A64Reg.ofEncoding_encoding

example : ∀ {i : A64Instr} {w : Nat}, encodeWord i = .ok w → w < 4294967296 :=
  @encodeWord_lt

example : ∀ {i : A64Instr} {w : Nat}, encodeWord i = .ok w → decodeWord w = some i :=
  @decodeWord_encodeWord

example : ∀ {i : A64Instr} {w : Nat}, decodeWord w = some i → encodeWord i = .ok w :=
  @encodeWord_decodeWord

example : ∀ {i : A64Instr} {bs : List UInt8}, A64.encodeInstr i = .ok bs → decodeBytes bs = some i :=
  @decodeAArch64_encodeAArch64

example : ∀ {is : List A64Instr} {bs : List UInt8}, encodeWords is = .ok bs → decodeStream bs = some is :=
  @decodeStream_encodeWords

example : ∀ {items : List A64Item} {c : A64Chunk},
    encodeItems items = .ok c → decodeStream c.bytes = some (items.map A64Item.placeholder) :=
  @decodeChunkA64_encodeItems

/-! PLAN-CORTEX Phase 2B: Hazard3 RV32IMA + Zba + Zbb + Zifencei + Zihintpause codec propositions. -/

example : ∀ r : RV32Reg, RV32Reg.ofEncoding r.encoding = some r :=
  RV32Reg.ofEncoding_encoding

example : ∀ {i : RV32Instr} {w : Nat}, encodeRV32Word i = .ok w → w < 2 ^ 32 :=
  @encodeRV32Word_lt

example : ∀ {i : RV32Instr} {bs : List UInt8}, encodeRV32Bytes i = .ok bs → bs.length = 4 :=
  @encodeRV32Bytes_length

example : ∀ {i : RV32Instr} {w : Nat}, encodeRV32Word i = .ok w → decodeRV32Word w = some i :=
  @decodeRV32Word_encodeRV32Word

example : ∀ {i : RV32Instr} {w : Nat}, decodeRV32Word w = some i → encodeRV32Word i = .ok w :=
  @encodeRV32Word_decodeRV32Word

example : ∀ {i : RV32Instr} {bs : List UInt8}, encodeRV32Bytes i = .ok bs → decodeRV32Bytes bs = some i :=
  @decodeRV32Bytes_encodeRV32Bytes

example : ∀ {is : List RV32Instr} {bs : List UInt8}, encodeRV32Words is = .ok bs → decodeRV32Stream bs = some is :=
  @decodeRV32Stream_encodeRV32Words

example : ∀ {items : List RV32Item} {c : RV32Chunk},
    encodeRV32Items items = .ok c → decodeChunkRV32 c = some (items.map RV32Item.placeholder) :=
  @decodeChunkRV32_encodeItems

/-! PLAN-ARMv6 Phase 1. ARM1176JZF-S A32 codec propositions. -/

example : ∀ r : Arm32ValReg, Arm32ValReg.ofEncoding r.encoding = some r :=
  Arm32ValReg.ofEncoding_encoding

example : ∀ c : Arm32BranchCond, c.invert.invert = c :=
  Arm32BranchCond.invert_invert

example : ∀ {i j : Arm32Instr} {w : Nat},
    encodeArm32Word i = .ok w → encodeArm32Word j = .ok w → i = j :=
  @encodeArm32Word_injective

example : ∀ r : Arm32Reg, Arm32Reg.ofEncoding r.encoding = some r :=
  Arm32Reg.ofEncoding_encoding

example : ∀ {i : Arm32Instr} {w : Nat}, encodeArm32Word i = .ok w → w < 2 ^ 32 :=
  @encodeArm32Word_lt

example : ∀ {i : Arm32Instr} {bs : List UInt8}, encodeArm32Bytes i = .ok bs → bs.length = 4 :=
  @encodeArm32Bytes_length

example : ∀ {i : Arm32Instr} {w : Nat}, encodeArm32Word i = .ok w → decodeArm32Word w = some i :=
  @decodeArm32Word_encodeArm32Word

example : ∀ {i : Arm32Instr} {w : Nat}, decodeArm32Word w = some i → encodeArm32Word i = .ok w :=
  @encodeArm32Word_decodeArm32Word

example : ∀ {i : Arm32Instr} {bs : List UInt8}, encodeArm32Bytes i = .ok bs → decodeArm32Bytes bs = some i :=
  @decodeArm32Bytes_encodeArm32Bytes

example : ∀ {is : List Arm32Instr} {bs : List UInt8}, encodeArm32Words is = .ok bs → decodeArm32Stream bs = some is :=
  @decodeArm32Stream_encodeArm32Words

example : ∀ {items : List Arm32Item} {c : Arm32Chunk},
    encodeArm32Items items = .ok c → decodeChunkArm32 c = some (items.map Arm32Item.placeholder) :=
  @decodeChunkArm32_encodeItems

/-! PLAN-CORTEX Phase 2A: ARMv8-M Cortex-M33 Thumb-2 codec propositions. -/

example : ∀ r : T2ValReg, T2ValReg.ofEncoding r.encoding = some r :=
  T2ValReg.ofEncoding_encoding

example : ∀ r : T2Reg, T2Reg.ofEncoding r.encoding = some r :=
  T2Reg.ofEncoding_encoding

example : ∀ {i : T2Instr} {bs : List UInt8},
    encodeT2Bytes i = .ok bs → bs.length = 2 * i.halfwords :=
  @encodeT2_length

example : ∀ {i : T2Instr} {bs : List UInt8},
    encodeT2Bytes i = .ok bs → ∀ rest, decodeT2 (bs ++ rest) = some (i, rest) :=
  fun h rest => decodeT2_encodeT2 h rest

example : ∀ {i : T2Instr} {bs rest : List UInt8},
    decodeT2 bs = some (i, rest) → ∃ pref, encodeT2Bytes i = .ok pref ∧ bs = pref ++ rest :=
  @encodeT2_decodeT2

/-! Pin G1 RichFacts and verified ConcMachine passes. -/
example : ∀ {p : Prog}, verifyProg p = .ok () → ∃ pf, RichFacts.extractProgFacts p = some pf :=
  @RichFacts.extractProgFacts_some_of_verifyProg

example : ∀ {p : Prog}, verifyProg p = .ok () → verifyProg (Passes.optProg p) = .ok () :=
  @Passes.optProg_verify

example : ∀ {p : Prog} {types types' : ProgTypes} {s s' : ConcState} {mmio : MmioOracle}
    {ext : ExternOracle} {limit : Nat} {args : List RawVal} {code : List (FuncId × PhysAddr)}
    {start : PhysAddr} {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm},
    verifyProg p = .ok () → collectProgTypes p = some types →
    collectProgTypes (Passes.optProg p) = some types' →
    initConcState p args code start = some s →
    initConcState (Passes.optProg p) args code start = some s' →
    CodeAddrsOk p s.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    InitEntryOk p f args s.heap.raw log i w0 w → ExternContract p types ext →
    ∀ cs', AdmissibleSchedule (Passes.optProg p) types' mmio ext limit s' cs' →
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps (Passes.optProg p) types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome :=
  @Passes.optProg_refines

example : ∀ {p : Prog} {types types' : ProgTypes} {s s' : ConcState} {mmio : MmioOracle}
    {ext : ExternOracle} {limit : Nat} {args : List RawVal} {code : List (FuncId × PhysAddr)}
    {start : PhysAddr} {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm},
    verifyProg p = .ok () → collectProgTypes p = some types →
    collectProgTypes (Passes.optProg p) = some types' →
    initConcState p args code start = some s →
    initConcState (Passes.optProg p) args code start = some s' →
    CodeAddrsOk p s.heap.raw.codeAddrs → p.lookupFunc? p.main = some f →
    InitEntryOk p f args s.heap.raw log i w0 w → p.hasExtern = false →
    ∀ cs', AdmissibleSchedule (Passes.optProg p) types' mmio ext limit s' cs' →
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps (Passes.optProg p) types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome :=
  @Passes.optProg_refines_closed

example : ∀ {p : Prog}, verifyProg p = .ok () → verifyProg (Passes.fullOptProg p) = .ok () :=
  @Passes.fullOptProg_verify

example : ∀ {p : Prog}, Passes.WfProgRefines p (Passes.structOptProg p) :=
  @Passes.structOptProg_refines

example : ∀ {p : Prog}, Passes.WfProgRefines p (Passes.concMemOptProg p) :=
  @Passes.concMemOptProg_refines

example : ∀ {p : Prog}, Passes.WfProgRefines p (Passes.algOptProg p) :=
  @Passes.algOptProg_refines

example : ∀ {p : Prog}, Passes.WfProgRefines p (Passes.fullOptProg p) :=
  @Passes.fullOptProg_refines

example : ∀ {p : Prog} {facts : LambekProof.CertFactPlan},
    LambekProof.ClosedCertFactBundle p facts → verifyProg p = .ok () :=
  @LambekProof.ClosedCertFactBundle.verifyProg

example : LambekProof.ClosedCertFactBundle LambekProof.CertFactsExample.program
    LambekProof.CertFactsExample.facts :=
  LambekProof.CertFactsExample.bundle

example : ∀ {p : Prog} {plan : Passes.CertLivePlan}, verifyProg p = .ok () →
    LambekProof.ClosedDeadArmBundle p plan → Passes.WfProgRefines p (Passes.certMemOptProg p plan) :=
  @Passes.certMemOptProg_refines_solo

example : ∀ {p : Prog} {plan : Passes.CertLivePlan}, verifyProg p = .ok () →
    LambekProof.ConcDeadArmBundle p plan → Passes.WfProgRefines p (Passes.certMemOptProg p plan) :=
  @Passes.certMemOptProg_refines_conc

example : LambekProof.ClosedDeadArmBundle Passes.CertMemOptTests.source Passes.CertMemOptTests.sites :=
  Passes.CertMemOptTests.bundle

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for required in [
      `LambekSpec, `LambekSpec.Base, `LambekSpec.PCM, `LambekSpec.SimdArith,
      `LambekSpec.ConcView, `LambekSpec.RegDep, `LambekSpec.PCMTests,
      `LambekSpec.SimdArithTests, `LambekSpec.ConcViewTests,
      `LambekSpec.Index, `LambekSpec.Syntax, `LambekSpec.Verify, `LambekSpec.VerifyProps,
      `LambekSpec.PackSemantics,
      `LambekSpec.RawMachine, `LambekSpec.ConcMemory, `LambekSpec.ConcMachine,
      `LambekSpec.ConcSoloCollapse, `LambekSpec.ConcHB, `LambekSpec.ConcStateWf,
      `LambekSpec.ConcProgress, `LambekSpec.ConcViewHB, `LambekSpec.ConcDRF,
      `LambekSpec.PlacementIndep, `LambekSpec.ConcDet, `LambekSpec.GhostStep,
      `LambekSpec.ProvInv, `LambekSpec.SoundnessEffect, `LambekSpec.SoundnessPureGhost,
      `LambekSpec.SoundnessMemPack, `LambekSpec.SoundnessControl,
      `LambekSpec.SoundnessBranch, `LambekSpec.Soundness,
      `LambekSpec.SoundnessProgress, `LambekSpec.SoundnessDRF,
      `LambekSpec.SoundnessPlacement, `LambekSpec.SoundnessDet,
      `LambekSpec.RichFacts, `LambekSpec.RichFactsTests,
      `LambekSpec.Passes.Renumber, `LambekSpec.Passes.Local,
      `LambekSpec.Passes.Pipeline, `LambekSpec.Passes.Refines, `LambekSpec.Passes.Tests,
      `LambekSpec.Passes.WfRefines, `LambekSpec.Passes.StructOpt, `LambekSpec.Passes.StructOptProof,
      `LambekSpec.Passes.MemOptConc, `LambekSpec.Passes.MemOptProof,
      `LambekProof.CertFacts, `LambekSpec.Passes.CertMemOpt, `LambekSpec.Passes.CertMemOptProof,
      `LambekSpec.Passes.AlgOpt, `LambekSpec.Passes.AlgOptProof, `LambekSpec.Passes.OptPipeline,
      `LambekSpec.IndexTests, `LambekSpec.SyntaxTests, `LambekSpec.VerifyTests,
      `LambekSpec.PackSemanticsTests,
      `LambekSpec.RawMachineTests, `LambekSpec.ConcMemoryTests,
      `LambekSpec.ConcMachineTests, `LambekSpec.ConcHBTests,
      `LambekBackend, `LambekBackend.ArchSpec, `LambekBackend.PhysMachine,
      `LambekBackend.EncodeX86, `LambekBackend.DecodeX86, `LambekBackend.ArchSpecTests,
      `LambekBackend.PhysMachineTests, `LambekBackend.EncodeX86Tests,
      `LambekBackend.DecodeX86Checks, `LambekBackend.SeedX86, `LambekBackend.SeedX86Tests,
      `LambekBackend.SeedX86Proof, `LambekBackend.SeedX86Bridge,
      `LambekBackend.AArch64Spec, `LambekBackend.EncodeAArch64,
      `LambekBackend.DecodeAArch64, `LambekBackend.DecodeAArch64Tests,
      `LambekBackend.SeedAArch64, `LambekBackend.SeedAArch64Tests,
      `LambekBackend.Native.LowerArm32,
      `LambekBackend.Native.LowerThumb2, `LambekBackend.Native.LowerRV32,
      `LambekBackend.RV32Spec, `LambekBackend.EncodeRV32,
      `LambekBackend.DecodeRV32, `LambekBackend.DecodeRV32Tests,
      `LambekBackend.Arm32Spec, `LambekBackend.EncodeArm32,
      `LambekBackend.DecodeArm32, `LambekBackend.DecodeArm32Tests,
      `LambekBackend.Thumb2Spec, `LambekBackend.EncodeThumb2,
      `LambekBackend.DecodeThumb2, `LambekBackend.DecodeThumb2Tests] do
    unless env.header.moduleNames.contains required do
      throwError m!"Missing M0/M1/M2 module {required}"
  for name in [
      ``LambekSpec.IntWidth.trunc64_u64, ``LambekSpec.decodeLE_encodeLE, ``LambekSpec.encodeLE_decodeLE,
      ``LambekSpec.WorldPerm.slotRange_split, ``LambekSpec.WorldPerm.slotRange_op,
      ``LambekSpec.decode_encode_simd, ``LambekSpec.encode_decode_simd,
      ``LambekSpec.View.get_join, ``LambekSpec.View.lub,
      ``LambekSpec.RegDep.joinDeps_bound, ``LambekSpec.RegDep.popFrame_pushFrame,
      ``LambekSpec.InstStable.set_fresh, ``LambekSpec.InstStable.substNom,
      ``LambekSpec.InstStable.evalPos, ``LambekSpec.InstStable.evalShare,
      ``LambekSpec.stackTop_disjoint_frame,
      ``LambekSpec.StateWf.initStatics, ``LambekSpec.PackLogExt.lookup,
      ``LambekSpec.LogRef.mono_log, ``LambekSpec.EntrySat.mono_log,
      ``LambekSpec.CapDenote.mono_log, ``LambekSpec.CapListDenote.mono_log,
      ``LambekSpec.poolCap_share_split,
      ``LambekSpec.conc_sound_no_stuck, ``LambekSpec.conc_sound_no_stuck_closed,
      ``LambekSpec.conc_sound_no_stuck_nullary, ``LambekSpec.conc_sound_no_stuck_sync,
      ``LambekSpec.conc_trap_free, ``LambekSpec.conc_trap_free_nullary, ``LambekSpec.conc_trap_free_sync,
      ``LambekSpec.conc_progress, ``LambekSpec.conc_progress_nullary, ``LambekSpec.conc_progress_sync,
      ``LambekSpec.conc_typed_drf, ``LambekSpec.conc_typed_drf_nullary, ``LambekSpec.conc_typed_drf_sync,
      ``LambekSpec.conc_solo_collapse,
      ``LambekSpec.placement_independent, ``LambekSpec.placement_independent_sync,
      ``LambekSpec.placement_independent_outcomes, ``LambekSpec.placement_independent_sync_outcomes,
      ``LambekSpec.par_drf_deterministic_verified, ``LambekSpec.Det.Fork.verified,
      ``LambekBackend.X86Reg.ofEncoding_encoding, ``LambekBackend.X86Xmm.ofEncoding_encoding,
      ``LambekBackend.PhysMem.read_writeLE, ``LambekBackend.no_xmm_in_scalar_decode,
      ``LambekBackend.PhysState.enterFrame_aligned, ``LambekBackend.no_xmm_in_scalar_encode,
      ``LambekBackend.encode_system_fence_empty, ``LambekBackend.decode_system_fence_empty,
      ``LambekBackend.encode_fixup_bounds, ``LambekBackend.decodeChunk_encodeAt,
      ``LambekBackend.decodeChunk_encodeInstr, ``LambekBackend.decodeChunk_append,
      ``LambekBackend.seedX86_solo_sound_verified, ``LambekBackend.seedX86_schedule_sound_verified,
      ``LambekBackend.seedX86_conc_solo_sound_verified,
      ``LambekBackend.A64Reg.ofEncoding_encoding, ``LambekBackend.encodeWord_lt,
      ``LambekBackend.decodeWord_encodeWord, ``LambekBackend.encodeWord_decodeWord,
      ``LambekBackend.decodeAArch64_encodeAArch64, ``LambekBackend.decodeStream_encodeWords,
      ``LambekBackend.decodeChunkA64_encodeItems,
      ``LambekBackend.RV32Reg.ofEncoding_encoding, ``LambekBackend.encodeRV32Word_lt,
      ``LambekBackend.encodeRV32Bytes_length, ``LambekBackend.decodeRV32Word_encodeRV32Word,
      ``LambekBackend.encodeRV32Word_decodeRV32Word, ``LambekBackend.decodeRV32Bytes_encodeRV32Bytes,
      ``LambekBackend.decodeRV32Stream_encodeRV32Words, ``LambekBackend.decodeChunkRV32_encodeItems,
      ``LambekBackend.Arm32ValReg.ofEncoding_encoding, ``LambekBackend.Arm32BranchCond.invert_invert,
      ``LambekBackend.encodeArm32Word_injective,
      ``LambekBackend.Arm32Reg.ofEncoding_encoding, ``LambekBackend.encodeArm32Word_lt,
      ``LambekBackend.encodeArm32Bytes_length, ``LambekBackend.decodeArm32Word_encodeArm32Word,
      ``LambekBackend.encodeArm32Word_decodeArm32Word, ``LambekBackend.decodeArm32Bytes_encodeArm32Bytes,
      ``LambekBackend.decodeArm32Stream_encodeArm32Words, ``LambekBackend.decodeChunkArm32_encodeItems,
      ``LambekBackend.T2ValReg.ofEncoding_encoding, ``LambekBackend.T2Reg.ofEncoding_encoding,
      ``LambekBackend.T2Cond.ofEncoding_encoding, ``LambekBackend.T2Cond.invert_invert,
      ``LambekBackend.encodeT2_length, ``LambekBackend.decodeT2_encodeT2,
      ``LambekBackend.encodeT2_decodeT2, ``LambekBackend.DecodeThumb2Tests.golden,
      ``LambekBackend.DecodeThumb2Tests.reject_malformed,
      ``LambekBackend.DecodeThumb2Tests.reject_invalid,
      ``LambekSpec.RichFacts.extractProgFacts_some_of_verifyProg,
      ``LambekSpec.RichFacts.solo_iff, ``LambekSpec.RichFacts.noAddrObs_iff,
      ``LambekSpec.RichFacts.staticLoadPtrs_are_static,
      ``LambekSpec.RichFacts.roPoolPtrs_are_dynamic,
      ``LambekSpec.RichFacts.depAtomicDsts_complete,
      ``LambekSpec.RichFacts.noaliasParams_exclusive,
      ``LambekSpec.RichFacts.noaliasParams_disjoint,
      ``LambekSpec.RichFacts.nonnullParams_nonnull,
      ``LambekSpec.RichFacts.nzVals_runtime,
      ``LambekSpec.RichFacts.alignFacts_witness,
      ``LambekSpec.RichFacts.sigMatchTailCalls_match,
      ``LambekSpec.Passes.renumberProg_verify,
      ``LambekSpec.Passes.memOptProg_verify, ``LambekSpec.Passes.memOptProg_refines,
      ``LambekSpec.Passes.optProg_verify, ``LambekSpec.Passes.optProg_init,
      ``LambekSpec.Passes.optProg_refines, ``LambekSpec.Passes.optProg_refines_closed,
      ``LambekSpec.Passes.WfProgRefines.trans, ``LambekSpec.Passes.WfProgRefines.refines,
      ``LambekSpec.Passes.WfProgRefines.refines_closed,
      ``LambekSpec.Passes.structOptProg_verify, ``LambekSpec.Passes.structOptProg_refines,
      ``LambekSpec.Passes.concMemOptProg_verify, ``LambekSpec.Passes.concMemOptProg_refines,
      ``LambekSpec.Passes.algOptProg_verify, ``LambekSpec.Passes.algOptProg_refines,
      ``LambekSpec.Passes.fullOptProg_verify, ``LambekSpec.Passes.fullOptProg_refines,
      ``LambekBackend.A64Vec.ofEncoding_encoding, ``LambekBackend.decodeNativeReg_encoding,
      ``LambekBackend.allocGprs_reserved, ``LambekBackend.saved_disjoint,
      ``LambekBackend.savesAux_eq_calleeSaved,
      ``LambekBackend.callABI_deterministic, ``LambekBackend.callABI_nonoverlap,
      ``LambekBackend.checkISel_ok, ``LambekBackend.checkSched_exchanges,
      ``LambekBackend.checkSched_preserves_deps, ``LambekBackend.checkSched_preserves_roach_motel,
      ``LambekBackend.checkSched_preserves_regdep,
      ``LambekBackend.checkSpill_preserves_ro_remat, ``LambekBackend.checkAlloc_no_interference,
      ``LambekBackend.checkAlloc_respects_abi, ``LambekBackend.verifySW_balanced,
      ``LambekBackend.decodeVecX86_encodeVecX86, ``LambekBackend.encodeVecX86_prefix_injective,
      ``LambekBackend.encodeVecX86_nonempty,
      ``LambekBackend.decodeVecA64_encodeVecA64, ``LambekBackend.encodeVecA64_decodeVecA64,
      ``LambekBackend.decodeVecA64Bytes_encodeVecA64Bytes,
      ``LambekBackend.encodeVecA64Bytes_decodeVecA64Bytes,
      ``LambekBackend.parCopy_sound,
      ``LambekBackend.compileNative_sound, ``LambekBackend.compileNative_checked,
      ``LambekBackend.compileNative_zero_ghosts, ``LambekBackend.compileNative_zero_lse_aarch64,
      ``LambekBackend.compileNative_regdep_zero_barrier_aarch64,
      ``LambekBackend.compileNative_regdep_zero_barrier_armv6,
      ``LambekBackend.compileNative_regdep_zero_barrier_thumbv8m,
      ``LambekBackend.compileNative_regdep_zero_barrier_riscv32,
      ``LambekSpec.CodecBin.getVarNat_putVarNat, ``LambekSpec.CodecBin.putVarNat_getVarNat,
      ``LambekSpec.CodecBin.decodeProgList_encodeProgList,
      ``LambekSpec.CodecBin.encodeProgList_decodeProgList,
      ``LambekSpec.CodecBin.encodeProgList_injective,
      ``LambekSpec.CodecBin.decodeProg_encodeProg, ``LambekSpec.CodecBin.encodeProg_decodeProg,
      ``LambekBackend.emitWasm_verified,
      ``LambekBackend.readTso_empty, ``LambekBackend.readTso_own_write,
      ``LambekBackend.flush_preserves_self_read, ``LambekBackend.readTso_disjoint_write,
      ``LambekBackend.tso_solo_collapse, ``LambekBackend.tso_solo_trace_eq,
      ``LambekBackend.sb_relaxed_reorders_in_tso, ``LambekBackend.sb_mfence_forbids_zero_zero,
      ``LambekBackend.mp_tso_forbids_stale_read,
      ``LambekBackend.a64_llsc_atomic_cas_progress,
      ``LambekBackend.a64_mp_relaxed_allows_stale,
      ``LambekBackend.a64_mp_stlr_regdep_forbids_stale,
      ``LambekProof.Tests.Closed.bundle,
      ``LambekProof.ClosedCertFactBundle.verifyProg, ``LambekProof.CertFactsExample.bundle,
      ``LambekSpec.Passes.certMemOptProg_refines_solo, ``LambekSpec.Passes.certMemOptProg_refines_conc,
      ``LambekSpec.Passes.CertMemOptTests.bundle,
      ``LambekProof.vcgen_sound,
      ``LambekProof.concDeadArmPlan_sound] do
    unless (env.find? name).any (·.isTheorem) do
      throwError m!"Missing M0/M1/M2 theorem {name}"

  -- Fail-closed completeness check (matching X86.checkProved): every .lean file
  -- under LambekSpec/, LambekBackend/, and LambekProof/ must be imported.
  let roots : List Name := [`LambekSpec, `LambekBackend, `LambekProof]
  let here ← getMainModule
  let leanDir := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p)
    (← getFileName)
  for root in roots do
    let folder := leanDir / root.toString
    for file in ← folder.walkDir do
      if file.extension == some "lean" then
        let below := (file.withExtension "").components.drop folder.components.length
        let name := below.foldl Name.mkStr root
        unless name == here || env.header.moduleNames.contains name do
          throwError m!"Trusted module {name} is not imported by LambekCheck"

  -- Fail-closed LCNF .base walk rejecting runtime Quot.* references.
  let rec codeUsesQuot : Nat → Compiler.LCNF.Code .pure → Bool
    | 0, _ => true
    | fuel + 1, .let d k =>
      let hit := match d.value with
        | .const n .. => n.getRoot == `Quot
        | _ => false
      hit || codeUsesQuot fuel k
    | fuel + 1, .fun d k | fuel + 1, .jp d k =>
      codeUsesQuot fuel d.value || codeUsesQuot fuel k
    | fuel + 1, .cases cs =>
      cs.alts.any fun a => codeUsesQuot fuel a.getCode
    | _ + 1, .jmp .. | _ + 1, .return .. | _ + 1, .unreach .. => false
  let declUsesQuot (d : Compiler.LCNF.Decl .pure) : Bool :=
    match d.value with
    | .code c => codeUsesQuot 8192 c
    | .extern .. => true

  -- Option B + Option 1 audit across LambekSpec, LambekBackend, and LambekProof:
  -- (1) Logical soundness: standard Lean axioms {propext, Classical.choice, Quot.sound},
  --     no Mathlib, no user-written unsafe, no compiled-code replacement attributes.
  -- (2) Executable computability: !Lean.isNoncomputable (unless allowlisted as a pure
  --     non-executable spec bridge) and Quot-free compiled LCNF .base bodies.
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let replaces : List Name := [``externAttr, ``exportAttr, ``regularInitAttr, ``builtinInitAttr]
  let noncomputableSpecModules : List Name := []
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut baseChecked : Nat := 0
  let checkEnv := env.setExporting false
  let checked := checkEnv.checked.get
  let mut visited : Std.HashSet Name := {}
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.getRoot == `Mathlib then throwError m!"Forbidden import {mod}"
    unless roots.contains mod.getRoot do continue
    let data := env.header.moduleData[idx]!
    for (ext, entries) in data.entries do
      if replaces.contains ext && !entries.isEmpty then
        throwError m!"{mod}: replaces compiled code via {ext}"
    for (decl, impl) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
      let autoCtorIdx := (isCtorIdxCore? env decl).isSome &&
        impl == Name.mkStr decl "_impl" && (← findDeclarationRanges? impl).isNone
      unless autoCtorIdx do
        throwError m!"{mod}: replaces compiled code ({decl} -> {impl})"
    for decl in data.constants do
      if decl.isUnsafe then
        if (← findDeclarationRanges? decl.name).isSome ||
            (← liftTermElabM (Meta.isProp decl.type)) then
          throwError m!"{mod}: unsafe declaration {decl.name}"
        let autoCtorIdx := match decl.name with
          | .str parent "_impl" => (isCtorIdxCore? env parent).isSome
          | _ => false
        unless autoCtorIdx do
          match Compiler.isUnsafeRecName? decl.name with
          | none => throwError m!"{mod}: unsafe declaration {decl.name}"
          | some base =>
            unless (← getConstInfo base) matches .opaqueInfo _ ||
                (← liftCoreM (Meta.isRecursiveDefinition base)) do
              throwError m!"{mod}: non-recursive unsafe helper {decl.name}"
      else
        if !visited.contains decl.name then
          let mut stack : Array Name := #[decl.name]
          while h : stack.size > 0 do
            let c := stack[stack.size - 1]
            stack := stack.pop
            if visited.contains c then continue
            visited := visited.insert c
            match checked.find? c with
            | some (.axiomInfo v) =>
              if (checkEnv.getModuleIdxFor? c).isSome &&
                  !(Lean.getOriginalConstKind? checkEnv c matches some .axiom) then
                throwError m!"{mod}: {decl.name} depends on unresolved imported declaration {c}"
              else if !allowedAxioms.contains c then
                throwError m!"{mod}: {decl.name} depends on forbidden axiom {c}"
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.defnInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.thmInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.opaqueInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.quotInfo _) => pure ()
            | some (.ctorInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.recInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.inductInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for ctor in v.ctors do
                if !visited.contains ctor then stack := stack.push ctor
            | none => pure ()
        if decl matches .defnInfo _ then
          if Lean.isNoncomputable env decl.name && !noncomputableSpecModules.contains mod then
            throwError m!"{mod}: executable def {decl.name} is noncomputable"
          if let some baseDecl ← liftCoreM <| Compiler.LCNF.getBaseDecl? decl.name then
            baseChecked := baseChecked + 1
            if declUsesQuot baseDecl then
              throwError m!"{mod}: executable def {decl.name} uses Quot/extern in LCNF .base"
      if isPrivateName decl.name then
        privateCount := privateCount + 1
      else
        publicCount := publicCount + 1
  let total := publicCount + privateCount
  if total == 0 then
    throwError "LambekCheck found no trusted declarations"
  logInfo (m!"LambekCheck audited {total} LambekSpec + LambekBackend + LambekProof declarations " ++
    m!"({publicCount} public, {privateCount} private, {baseChecked} LCNF .base checked)" ++
    " — axioms ⊆ {propext, Classical.choice, Quot.sound}; computable & Quot-free")
