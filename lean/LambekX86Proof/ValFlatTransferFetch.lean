import LambekX86Proof.ValFlatLinuxWp
import X86User.Exec.SystemRegs

/-! A byte outside the scalar subset cannot start a Linux attempt.
Use the mapped translation, leaving the paging alternatives untouched. -/
namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open X86 X86.User X86.User.Linux X86.Sem X86.Decode RuntimeWP

variable {α β : Type} {h : UserConfig} {z : State} {f : Footprint}
  {x : InstrState} {r : Regs} {env : Env} {E : Exception → InstrState → Prop}
  {Q : α → InstrState → Prop}

private theorem unbind {t : Prog β} {g : β → Prog α}
    (w : LinuxWp h Scope.alone.linux z f Q E (t.bind g) x) :
    LinuxWp h Scope.alone.linux z f (fun a => LinuxWp h Scope.alone.linux z f Q E (g a)) E t x := by
  induction t generalizing x with
  | ret => exact w
  | exit e => cases e <;> exact w
  | ask _ _ ih => exact ⟨w.1,w.2.mono fun a _ => ih a⟩

private theorem next {b : Byte}
    (o : Ordinary h r) (low : r.rip.toNat < 2^47)
    (code : PointsTo z.space f x.mem .execute r.rip.toNat [b])
    {P : (Option (Byte × Bytes) × Regs) → InstrState → Prop}
    (w : LinuxWp h Scope.alone.linux z f P E (nextByte [] env r) x) :
    ∃ held, P (some (b,held),{r with rip := r.rip + 1#64}) x := by
  obtain ⟨a,found,rfl,_⟩ := code.byte 0 b rfl
  have sep := o.checkSeparation (env := env) (size := 1) .cs .execute
    (msb_low low) (by simpa using msb_low low)
  simp only [nextByte,locateCode,translateLinear,bind,regs,Prog.bind,
    o.linearCode (canonical_low low),sep,o.programAccess,lift,
    Physical.translate,wrap64,Prog.request] at w
  let m : UserMachine interface State := ⟨[],z,.initial x.mem,none⟩
  let acc : Access := ⟨.execute,.user,.b64⟩
  have tr : (m.space Scope.alone.linux).translate r.rip acc = .ok a := by
    change z.space.translate r.rip acc = _
    rw [Nat.add_zero] at found
    simp only [AddressSpace.translate,acc,found]
  have cont := w.2.1 m 0 _ rfl .translate
  simp only [wrap64,show (m.space Scope.alone.linux).translate r.rip
    ⟨.execute,.user,.b64⟩ = .ok a from tr, Prog.bind,ite_self,pure] at cont
  exact ⟨_,cont.2.2⟩

theorem cld : portableBytes [] [0xfc#8] (.flag .cld) := by
  unfold portableBytes
  decide

private theorem forbidden {b : Byte} {i : Instr} {p : Parser Instr}
    (o : Ordinary h r) (low : r.rip.toNat < 2^47)
    (code : PointsTo z.space f x.mem .execute r.rip.toNat [b])
    (decoded : p.run [b] = some i) (bad : scalarOp i = false)
    {P : (Option Instr × Regs) → InstrState → Prop}
    (w : LinuxWp h Scope.alone.linux z f P E
      (fetch (lambekScalarSubset r) [] [] p env r) x) : False := by
  cases p with
  | next k =>
    rw [fetch] at w
    obtain ⟨held,h₁⟩ := next (env := env) o low code (unbind w)
    change LinuxWp _ _ _ _ P E (fetch _ [b] held (k b) _ _) _ at h₁
    change (k b).run [] = some i at decoded
    generalize k b = endParser at decoded h₁
    cases endParser <;> cases decoded
    rw [fetch,within,lambekScalarSubset,bad] at h₁
    exact h₁
  | _ => cases decoded

theorem noCycle {cpu : CpuModel} (o : Ordinary h r)
    (low : r.rip.toNat < 2^47)
    (code : PointsTo z.space f x.mem .execute r.rip.toNat [0xfc#8])
    {P : Regs → InstrState → Prop}
    (w : LinuxWp h Scope.alone.linux z f P E (scalarIsa cpu r .instruction) x) : False := by
  rw [scalarIsa,isaWithin_plain o.system.runsPlainly] at w
  have work := unbind w
  simp only [EntryPoint.run,cycleWithin,cycleWith,bind,regs,Prog.bind,o.beforeFetch,o.dialect] at work
  exact forbidden (env := ⟨cpu,r⟩) o low code (cld.decode (cpu := cpu) rfl _) rfl (unbind work)

private theorem mode (h : UserConfig) (x : Option Bool) :
    ThreadMode h x { h.systemRegs 0 with xfd := h.xfdValue (x.getD false) } := by
  constructor
  · constructor <;> dsimp only [UserConfig.systemRegs] <;>
      first | trivial | exact id | exact fun _ => rfl | exact ⟨_, rfl⟩ | nofun
  · cases x <;> simp

theorem noAttempt {ω : Type} {W : World interface ω} {spec : TraceSpec interface}
    {a : IntRegs} {v : V} {u : UserRegs} {post : Post}
    (plain : Plain u) (idle : v.kernel.Plain 0)
    (low : a.rip.toNat < 2^47)
    (code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat [0xfc#8]) :
    ¬ LinuxAttempt h f W spec a v post := by
  intro step
  let p : Program Unit := ⟨.alone,fun _ _ _ => True,fun _ _ => True⟩
  let tiles := p.scope.linux.hasTiles v.kernel 0
  let s : Regs := ⟨{u with rip := a.rip, gpr := a.gpr, flags := a.flags},
    {h.systemRegs 0 with xfd := h.xfdValue (tiles.getD false)},.initial⟩
  have pl : Plain s.user := {plain with}
  have w := step _ p () rfl (fun _ _ _ => ⟨(),trivial,trivial⟩) s 0
    ⟨pl,idle,trivial⟩ rfl (mode h tiles) rfl
  exact noCycle (r := s) (h := h) ⟨pl,(mode h tiles).1,rfl⟩ low code w

end LambekX86Proof.Flat.Stitch.EmptyEntry
