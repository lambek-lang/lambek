import LambekX86Proof.ValFlatTemplatesAluMisc

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {op : MSSAInstr} {v : V} {c : Context} {i j : Nat} {xs : NativeLower.Code}
  {e : MSSAExpr}

theorem dispatch (family : PureInstr op) (env : Setup c v t ctx s)
    (input : Inputs ctx t s op) (output : Outputs ctx op)
    (lower : NativeLower.simple ctx op = .ok xs) (span : Span c (native xs) i j)
    (path : Inside (.step op e) ctx.f.body)
    (temp : needsTemp op = true → Temp c v t ctx.fr.temp)
    (step : stepMSSAInstr machine s op = some (s',log)) :
    Done c i j v t ctx op s s' log := by
  cases op <;> try contradiction
  case depPreserve => exact depPreserve_step env lower span step
  all_goals obtain ⟨z,dst,hz⟩ := output _ (List.mem_cons_self ..)
  case movImm => exact movImm_step env dst lower span step
  case movReg => exact movReg_step env input dst lower span step
  case slotCast => exact slotCast_step env input dst lower span step
  case leaAddr => exact leaAddr_block env input dst lower span step
  case alu => exact alu_step env input dst hz lower span step
  case aluImm => exact aluImm_step env input dst hz lower span step
  case unop => exact unop_step env input dst lower span step
  case divNz => exact divNz_step env input dst hz lower span step
  case divConst => exact divConst_step env input dst lower span path temp step
  case select => exact select_step env input dst lower span step
  case ptrEq => exact ptrEq_step env input dst hz lower span step
  case fnAddr => exact fnAddr_step env dst lower span step
  case hasFeat => exact hasFeat_step env dst lower span step

theorem scratch_free : Gpr.rsp ∉ scratchRegs op := by
  cases op <;> simp [scratchRegs]
  unfold temps
  split <;> decide

theorem Assigned.sp {u : FileRegs} (h : Assigned ctx op s' t u) (out : Outputs ctx op) :
    u.get .rsp = t.get .rsp := by
  apply h.2 .rsp scratch_free
  intro d mem r dst
  obtain ⟨z,eq,free⟩ := out d mem
  rw [dst] at eq
  cases eq
  exact Ne.symm (mt (reg_inj (y := .rsp)).mp free.1)

theorem Changes.outside {lo hi : Nat} {y : V} {fp : Footprint}
    (m : Changes lo hi v y) (apart : v.kernel.space.Apart)
    {kind la} {bs : List Byte} (sep : la + bs.length ≤ lo ∨ hi ≤ la)
    (held : PointsTo v.kernel.space fp v.mem kind la bs) :
    PointsTo y.kernel.space fp y.mem kind la bs := by
  induction m with
  | refl => exact held
  | store prev start stop _ ih =>
    exact ih.store_outside (by rw [prev.kernel]; exact apart) (by rw [toBytes8]; omega)

def SavedSlots (fp : Footprint) (v y : V) (fr : NativeLower.Frame) (top : Nat) :=
  ∀ r off, fr.saved.lookup r = some off → ∀ {kind} {bs : List Byte}, bs.length = 8 →
    PointsTo v.kernel.space fp v.mem kind (top+off) bs →
    PointsTo y.kernel.space fp y.mem kind (top+off) bs

/-- Only signed constant division uses a private frame word. -/
structure Protection (c : Context) (v : V) (t : FileRegs) (ctx : NativeLower.Ctx)
    (s : MSSACore) (op : MSSAInstr) (map : HeapMap) : Prop where
  heap : HeapRel c.fp v s.heap map
  stack : StackRoom c.fp v s.heap map (t.get .rsp).toNat
  temp : needsTemp op = true → Temp c v t ctx.fr.temp
  slots : needsTemp op = true → ∀ r off, ctx.fr.saved.lookup r = some off →
    off + 8 ≤ ctx.fr.temp ∨ ctx.fr.temp + 8 ≤ off
  separate : needsTemp op = true → ∀ l b, Live s.heap l b → ∀ a, HeapMap.holds b (map l) a →
    a < (t.get .rsp).toNat + ctx.fr.temp ∨ (t.get .rsp).toNat + ctx.fr.temp + 8 ≤ a

theorem Protection.preserved {map : HeapMap} {y : V}
    (p : Protection c v t ctx s op map) (apart : v.kernel.space.Apart)
    (mem : dirty (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y) :
    y.kernel = v.kernel ∧ HeapRel c.fp y s.heap map ∧
    SavedSlots c.fp v y ctx.fr (t.get .rsp).toNat := by
  unfold dirty at mem
  split at mem
  · rename_i h
    refine ⟨mem.kernel,mem.heap apart p.heap (p.separate h),?_⟩
    intro r off lookup kind bs len held
    have := p.slots h r off lookup
    exact mem.outside apart (by omega) held
  · refine ⟨mem.kernel,mem.heap apart p.heap p.stack.separate,?_⟩
    intro r off _ kind bs _ held
    exact mem.above apart (Nat.le_add_right ..) held

end LambekX86Proof.Flat.Alu
