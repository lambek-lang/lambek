import LambekX86Proof.ValFlatBlock

/-! Boundary between the virtual machine and the Linux observations.
Fix the image bias before choosing heap and stack placements. -/
namespace LambekX86Proof.Flat
open LambekBackend LambekSpec LambekSpec.Passes
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

def codeMap (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) :=
  (l.funcs.take m.funcs.length).map fun f => (f.native.id, base + (origin view + f.start))

def Initial (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (s : MSSAState) : Prop :=
  ∃ choices, initMSSAStateWith m [] (codeMap view l m base) (base + l.roAddr)
    choices = some s

/-- Only use the progress contract at admissible placements. Stack overflow
in the hardware is accounted for at the instruction that faults. -/
def Safe (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) : Prop :=
  (∀ choices, ∃ s, initMSSAStateWith m [] (codeMap view l m base) (base + l.roAddr)
    choices = some s) ∧
  ∀ s, Initial view l m base s → ∀ t, MSSAStar ⟨m,WordWidth.w64.maxAddr⟩ s t →
    t.status = .running → MSSAPlacementOK t →
      t.expr ≠ .trap ∧ ∃ u, MSSAStep ⟨m,WordWidth.w64.maxAddr⟩ t u

def Terminates (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) : Prop :=
  ∀ s, Initial view l m base s → ∀ f, ¬MSSAInfinite ⟨m,WordWidth.w64.maxAddr⟩ s f

def Result (t : MSSAState) (code : UInt64) : Prop :=
  t.status = .exited code ∨ ∃ rest, t.status = .halted (.word code :: rest)

def Matches (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (tr : List (Event interface)) (status : ExitStatus) : Prop :=
  ∃ s t, Initial view l m base s ∧ MSSAStar ⟨m,WordWidth.w64.maxAddr⟩ s t ∧
    ((∃ w, Result t w ∧ soloTraceOk tr = true ∧ output 1#64 tr = formatIoLog t.ioLog ∧
       status = .exited w.toUInt8.toBitVec) ∨
     (ResourceAbort tr status ∧ output 1#64 tr <+: formatIoLog t.ioLog))

def goal (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) : TraceSpec interface where
  allowed tr := soloTraceOk tr = true
  post := Matches view l m base
  mayWait := False

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {p : Prog} {types : RawProgTypes} {r : RawState} {s t : MSSAState} {code : UInt64}
  {tr : List (Event interface)} {status : ExitStatus}

abbrev run (p : Prog) (types : RawProgTypes) (r : RawState) :=
  fun cs => runRaw p types zeroMmio noRawExtern WordWidth.w64.maxAddr cs r

theorem rawPrefix (start : RawStart p types r)
    (refines : MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s)
    (reach : MSSAStar ⟨m,WordWidth.w64.maxAddr⟩ s t) :
    ∃ u, RawReachable p u ∧ u.ioLog = t.ioLog := by
  obtain ⟨cs,ok,mmio,log⟩ := refines.prefixes t reach
  exact ⟨_,⟨types,r,_,cs,start,rfl,ok,mmio⟩,log⟩

/-- mssaRawOutcome erases zero-slot results and projects pointers. A
word-valued first source port is what permits the inverse projection. -/
def WordResult (p : Prog) : Prop :=
  ∀ u, RawReachable p u → ∀ vs, u.status = .halted vs → ∃ w rest, vs = .word w :: rest

private theorem project {u : RawState} {vs io mmio}
    (eq : mssaRawOutcome u = some (.halted (.word code :: vs) io mmio))
    (first : ∀ xs, u.status = .halted xs → ∃ w rest, xs = .word w :: rest) :
    ∃ rest, u.status = .halted (.word code :: rest) := by
  cases h : u.status <;> simp only [mssaRawOutcome, RawState.outcome?, h, bind,
    Option.bind_none, Option.bind_some, pure, Option.some.injEq] at eq <;> try contradiction
  obtain ⟨w,rest,rfl⟩ := first _ h
  simp only [List.filter_cons, show (RawVal.word w != .zeroSlot) = true by rfl, ↓reduceIte,
    List.mapM_cons, mssaBits, Option.bind_eq_bind, Option.bind_some] at eq
  cases e : rest.filter (· != .zeroSlot) |>.mapM (mssaBits u.heap) <;>
    rw [e] at eq <;> try contradiction
  cases eq
  exact ⟨_,rfl⟩

theorem rawResult (start : RawStart p types r) (first : WordResult p)
    (refines : MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s)
    (reach : MSSAStar ⟨m,WordWidth.w64.maxAddr⟩ s t) (result : Result t code) :
    RawRunOutcome p t.ioLog code.toUInt8 := by
  have terminal : ∃ out, t.outcome? = some out := by
    rcases result with h|⟨_,h⟩ <;> rw [MSSAState.outcome?,h] <;> exact ⟨_,rfl⟩
  obtain ⟨out,hout⟩ := terminal
  obtain ⟨cs,mmio,log,same⟩ := refines.terminates _ _ ⟨t,reach,rfl,hout⟩
  let u := run p types r cs
  have eq : u.ioLog = t.ioLog := (List.map_inj_right (f := ObsEvent.io)
    (fun _ _ h => ObsEvent.io.inj h)).mp log
  have good : u.status ≠ .stuck := by
    intro stuck
    change mssaRawOutcome u = _ at same
    have bad : mssaRawOutcome u = some .stuck := by rw [mssaRawOutcome,RawState.outcome?,stuck]; rfl
    rw [bad] at same
    cases same
    rcases result with h|⟨_,h⟩ <;> simp [MSSAState.outcome?,h] at hout
  have reached : RawReachable p u := ⟨types,r,_,cs,start,rfl,good,mmio⟩
  refine ⟨u,reached,eq,code,rfl,?_⟩
  change mssaRawOutcome u = _ at same
  rcases result with h|⟨_,h⟩ <;> rw [MSSAState.outcome?,h] at hout <;> cases hout
  · left
    cases hu : u.status <;> simp [mssaRawOutcome, RawState.outcome?, hu, Option.bind_eq_some_iff] at same
    exact congrArg RawStatus.exited same.1
  · exact .inr (project same (first _ reached))

theorem Matches.raw (matchObs : Matches view l m base tr status) (first : WordResult p)
    (back : ∀ s, Initial view l m base s → ∃ types r, RawStart p types r ∧
      MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s) :
    MatchesOrResourceAbort p tr status := by
  obtain ⟨s,t,init,reach,obs⟩ := matchObs
  obtain ⟨types,r,start,refines⟩ := back _ init
  rcases obs with ⟨w,result,ok,out,done⟩|⟨abort,pre⟩
  · exact .inl ⟨_,_,rawResult start first refines reach result,ok,out,done⟩
  obtain ⟨u,reached,eq⟩ := rawPrefix start refines reach
  exact .inr ⟨abort,u,reached,eq.symm ▸ pre⟩

/-- Unbounded output determines a unique stream. Each index can be
read at any sufficiently long finite prefix of the path. -/
private theorem streamOfChain (xs : Nat → ObsTrace) (mono : ∀ i j, i ≤ j → xs i <+: xs j)
    (large : ∀ i, ∃ n, i < (xs n).length) : ∃ obs, InfiniteTrace xs obs := by
  let obs := fun i => (xs (large i).choose)[i]'(large i).choose_spec
  have eq (n) : streamPrefix obs (xs n).length = xs n := by
    refine List.ext_getElem (by simp [streamPrefix]) ?_
    intro i _ h
    simp only [streamPrefix,List.getElem_map,List.getElem_range,obs]
    rcases Nat.le_total (large i).choose n with le | le
    · exact (mono _ _ le).getElem (large i).choose_spec
    exact ((mono _ _ le).getElem h).symm
  refine ⟨obs,fun n => ⟨(xs n).length,by rw [eq]; exact List.prefix_refl _⟩,?_⟩
  intro i
  obtain ⟨n,lt⟩ := large i
  have pre := Execution.streamMono obs (Nat.le_of_lt lt)
  rw [eq] at pre
  exact ⟨n,pre⟩

theorem infiniteRaw {f : Nat → MSSAState}
    (refines : MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s)
    (inf : MSSAInfinite ⟨m,WordWidth.w64.maxAddr⟩ s f) :
    ∃ obs, MSSARawInfinite (run p types r) obs := by
  let xs := fun n => (f n).obsTrace
  have mono : ∀ i j, i ≤ j → xs i <+: xs j := fun _ _ le =>
    Execution.chain (xs := xs) (fun n => (mssaStep_ioLog_prefix (inf.2 n)).map _) le
  by_cases settled : ∃ n, ∀ j ≥ n, xs j = xs n
  · obtain ⟨n,eq⟩ := settled
    obtain ⟨obs,path,_⟩ := refines.diverges (xs n) ⟨f,inf,n,eq⟩
    exact ⟨obs,path⟩
  have large (i : Nat) : ∃ n, i ≤ (xs n).length := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      apply Classical.byContradiction
      intro none
      apply settled
      refine ⟨n,fun j le => Eq.symm ((mono n j le).eq_of_length ?_)⟩
      have bound : ¬ i+1 ≤ (xs j).length := fun hj => none ⟨j,hj⟩
      exact Nat.le_antisymm (mono n j le).length_le (by omega)
  obtain ⟨tr,htr⟩ := streamOfChain xs mono (fun i => large (i+1))
  obtain ⟨obs,path,_⟩ := refines.reacts tr ⟨f,inf,htr⟩
  exact ⟨obs,path⟩

theorem terminatesOfRaw (term : RawTerminates p)
    (back : ∀ s, Initial view l m base s → ∃ types r, RawStart p types r ∧
      MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s) :
    Terminates view l m base := by
  intro s init f inf
  obtain ⟨types,r,start,refines⟩ := back s init
  obtain ⟨_,choices,path⟩ := infiniteRaw refines inf
  obtain ⟨n,h⟩ := term.2 types r start WordWidth.w64.maxAddr choices (fun i =>
    fun stuck => by have eq : RawStatus.running = .stuck := (path i).1.symm.trans stuck; contradiction)
  exact h (path n).1

/-- The source entry point is instantiated at exactly the addresses
of the loaded program. No arbitrary source heap can be substituted. -/
structure RawInput (p : Prog) (view : ElfView) (l : FlatLayout) (m : MSSAProg)
    (base : Nat) : Prop where
  solo : Solo.Program p
  closed : p.hasExtern = false
  addresses : CodeAddrsOk p (codeMap view l m base)
  start : ∃ types f r, RawProgTypes.build p = some types ∧ p.lookupFunc? p.main = some f ∧
    initRawState p [] (codeMap view l m base) (base + l.roAddr) = some r ∧
    ∃ log i w₀ w, InitEntryOk p f [] r.heap log i w₀ w

def Back (p : Prog) (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) : Prop :=
  ∀ s, Initial view l m base s → ∃ types r, RawStart p types r ∧
    MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s

/-- RawStart and the scalar entry both use the all-false feature map. -/
theorem RawInput.refinement (input : RawInput p view l m base) (mach : SoloRefines p m)
    (choices : Nat → RawChoice) :
    ∃ s, initMSSAStateWith m [] (codeMap view l m base) (base + l.roAddr) choices = some s ∧
      ∃ types r, RawStart p types r ∧ MSSARefines (run p types r) ⟨m,WordWidth.w64.maxAddr⟩ s := by
  obtain ⟨types,f,r,built,lookup,init,ports⟩ := input.start
  have caps : r.caps = fun _ => false := by
    have eq := init
    simp only [initRawState,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := eq
    rfl
  obtain ⟨s,h,refines⟩ := mach [] _ _ (fun _ => false) WordWidth.w64.maxAddr choices types r f
    built input.addresses lookup init ports
  have same : {r with caps := fun _ => false} = r := by rw [← caps]
  rw [same] at refines
  exact ⟨s,h,types,r,⟨input.solo,input.closed,built,_,_,input.addresses,init⟩,refines⟩

theorem RawInput.back (input : RawInput p view l m base) (mach : SoloRefines p m) :
    Back p view l m base := by
  rintro s ⟨choices,init⟩
  obtain ⟨t,eq,rest⟩ := input.refinement mach choices
  cases Option.some.inj (eq.symm.trans init)
  exact rest

def TrapFree (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat) : Prop :=
  ∀ s, Initial view l m base s → ∀ t, MSSAStar ⟨m,WordWidth.w64.maxAddr⟩ s t →
    t.status = .running → MSSAPlacementOK t → t.expr ≠ .trap

theorem RawInput.safe (input : RawInput p view l m base) (mach : SoloRefines p m)
    (noTrap : TrapFree view l m base) : Safe view l m base := by
  constructor
  · intro choices
    obtain ⟨s,init,_⟩ := input.refinement mach choices
    exact ⟨s,init⟩
  intro s init t reach live ok
  obtain ⟨_,_,_,refines⟩ := input.back mach s init
  exact ⟨noTrap _ init t reach live ok,refines.progress t reach live ok⟩

end LambekX86Proof.Flat
