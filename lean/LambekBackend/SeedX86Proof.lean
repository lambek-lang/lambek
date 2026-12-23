import LambekSpec.ConcSoloCollapse
import LambekBackend.SeedX86

namespace LambekBackend
open LambekSpec

/-- The state at a boundary also contains the reverse physical event log. -/
inductive PhysOutcome where
  | running (s : PhysState)
  | halted (s : PhysState)
  | trapped (s : PhysState)
  | exited (code : UInt64) (s : PhysState)

def PhysEvent.isMmio : PhysEvent → Bool
  | .mmioRead .. | .mmioWrite .. => true
  | _ => false

def PhysState.mmioIndex (s : PhysState) := (s.traceRev.filter PhysEvent.isMmio).length

/-- The runtime reserves a half-open interval for the entire stack, including
return addresses and saved frame pointers. Empty ranges use the same bounds. -/
structure StackRegion where
  low : Nat
  high : Nat
  ordered : low ≤ high
  bounded : high ≤ 2^64

def StackRegion.contains (z : StackRegion) (addr size : Nat) :=
  z.low ≤ addr ∧ addr + size ≤ z.high

def StackRegion.outside (z : StackRegion) (addr size : Nat) :=
  addr + size ≤ z.low ∨ z.high ≤ addr

def StackRegion.placed (z : StackRegion) (b : AllocBlock) :=
  if b.isStack then z.contains b.baseAddr b.size else z.outside b.baseAddr b.size

structure SeedHeap (h : RawHeap) (m : PhysMem) (z : StackRegion) : Prop where
  region : ∀ l b, h.getBlock l = some b → b.alive = true → z.placed b
  writable : ∀ l b, h.getBlock l = some b → b.alive = true → b.isStatic = false →
    ∀ i n, i + n ≤ b.size → m.writable (b.baseAddr + i) n = true
  wellFormed : h.wellFormed .w64 = true
  bytes : ∀ l b i v, h.getBlock l = some b → b.alive = true → b.bytes[i]? = some (some v) →
    PhysMem.getByte m.sharedBytes (b.baseAddr + i) = some v
  code : ∀ fid addr, h.codeAddrs.lookup fid = some addr →
    (m.code.find? fun x => x.1 == (fid,0)).map Prod.snd = some addr
  resolve : ∀ fid addr, h.codeAddrs.lookup fid = some addr →
    (m.code.find? fun x => x.1.2 == 0 && x.2 == addr).map (fun x => x.1.1) = some fid
  statics : ∀ id l, h.staticLocs.lookup id = some l → ∃ b, h.getBlock l = some b ∧
    (m.statics.find? fun x => x.1 == id).map Prod.snd = some b.baseAddr ∧
    (b.baseAddr,b.size) ∈ m.readOnlyRanges

/-- The allocator may select any address allowed by the raw choice.
The embedding describes the bytes supplied by the runtime. -/
structure SoloRuntimeContract where
  zone : StackRegion
  invoke : PhysExtern → PhysState → PhysOutcome → Prop
  alloc : ∀ {s : PhysState} {h : RawHeap} (c : RawChoice) (next : Nat),
    SeedHeap h s.mem zone →
    let a := (s.gprs.get .rsi).toNat
    let n := (s.gprs.get .rdi).toNat
    let b := c.allocAddr.getD (rawPaddedStackBytes next a)
    let result := if c.allocSuccess && Verify.pow2 a then h.allocBlock .w64 b n a false else none
    (∀ l h', result = some (l,h') → zone.outside b n ∧ s.mem.writable b n = true) →
    match result with
    | none => invoke ⟨0,"rt_alloc_aligned",.sysv⟩ s (.running (s.setGpr .rax 0))
    | some (_,h') => SeedHeap h' s.mem zone ∧
        invoke ⟨0,"rt_alloc_aligned",.sysv⟩ s
          (.running (s.setGpr .rax (UInt64.ofNat b)))
  free : ∀ {s : PhysState} {h h' : RawHeap} {l : Loc},
    SeedHeap h s.mem zone → h.ptrWord .w64 l 0 = some (s.gprs.get .rdi) →
    h.freeBlock l = some h' → SeedHeap h' s.mem zone ∧
      invoke ⟨1,"rt_free_cell",.sysv⟩ s (.running s)
  exit : ∀ s, invoke ⟨3,"rt_exit",.sysv⟩ s (.exited (s.gprs.get .rdi) s)

/-- Finite execution, including a zero-step path at a running boundary. -/
inductive PhysExec (p : PhysProg) (mm : RawMmioOracle) (rt : SoloRuntimeContract) :
    PhysState → PhysOutcome → Prop where
  | refl (s) : PhysExec p mm rt s (.running s)
  | next {s t o} : stepPhys p s = some (.next t) →
      PhysExec p mm rt t o → PhysExec p mm rt s o
  | read {s t o w a d} : stepPhys p s = some (.mmioRead w a d t) →
      PhysExec p mm rt (t.resumeMmio w a d (mm t.mmioIndex w a)) o → PhysExec p mm rt s o
  | external {s t decl u o} : stepPhys p s = some (.external decl t) →
      rt.invoke decl t (.running u) → PhysExec p mm rt u o → PhysExec p mm rt s o
  | exited {s t decl code u} : stepPhys p s = some (.external decl t) →
      rt.invoke decl t (.exited code u) → PhysExec p mm rt s (.exited code u)
  | returned {s t} : stepPhys p s = some (.returned t) → PhysExec p mm rt s (.halted t)
  | trapped {s t} : stepPhys p s = some (.trapped t) → PhysExec p mm rt s (.trapped t)

structure SeedProgram (p : Prog) (q : PhysProg) : Prop where
  verified : verifyProg p = .ok ()
  solo : Solo.Program p
  closed : p.externs = []
  lowered : lowerSeedX86 p = .ok q

theorem SeedProgram.width {p : Prog} {q : PhysProg} (h : SeedProgram p q) :
    p.wordWidth = .w64 := by
  have lo := h.lowered
  unfold lowerSeedX86 at lo
  cases eq : p.wordWidth <;> rw [eq] at lo
  · contradiction

theorem runtime_closed {p : Prog} (h : p.externs = []) (id name) :
    SeedX86.runtime p id name = .callExtern id name := by
  unfold SeedX86.runtime
  rw [h]
  exact congrArg (fun n => PhysInstr.callExtern n name) (Nat.zero_add id)

variable {p : PhysProg} {mm : RawMmioOracle} {rt : SoloRuntimeContract} {s t : PhysState}

theorem PhysExec.trans {o} (a : PhysExec p mm rt s (.running t))
    (b : PhysExec p mm rt t o) : PhysExec p mm rt s o := by
  generalize he : PhysOutcome.running t = u at a
  induction a with
  | refl => cases he; exact b
  | next h _ ih => exact .next h (ih he)
  | read h _ ih => exact .read h (ih he)
  | external h r _ ih => exact .external h r (ih he)
  | _ => cases he

def CodeAt (fn : PhysFunc) (pc : Nat) (insns : List PhysInstr) : Prop :=
  ∀ i op, insns[i]? = some op → fn.instrs[pc + i]? = some op

def AtCode (p : PhysProg) (s : PhysState) (is : List PhysInstr) : Prop :=
  ∃ fn, (p.funcs.find? fun f => f.id == s.pc.1) = some fn ∧ CodeAt fn s.pc.2 is

def PhysState.advance (s : PhysState) : PhysState :=
  { s with pc := (s.pc.1, s.pc.2 + 1) }

variable {op : PhysInstr} {is : List PhysInstr}

theorem AtCode.head (h : AtCode p s (op :: is)) : p.fetch s.pc = some op := by
  obtain ⟨f, hf, hc⟩ := h
  have get (xs : List PhysInstr) (i : Nat) : listGet xs i = xs[i]? := by
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  unfold PhysProg.fetch
  rw [hf]
  exact (get f.instrs s.pc.2).trans (hc 0 op rfl)

theorem AtCode.tail (h : AtCode p s (op :: is)) (e : t.pc = s.advance.pc := by rfl) :
    AtCode p t is := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨f, by rw [e]; exact hf, ?_⟩
  intro i x hx
  rw [e]
  change f.instrs[s.pc.2 + 1 + i]? = _
  rw [Nat.add_right_comm]
  exact hc (i+1) x hx

theorem AtCode.left {xs ys} (h : AtCode p s (xs ++ ys)) : AtCode p s xs := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨f, hf, fun i x hx => hc i x ?_⟩
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.getElem?_append_left lt, hx]

theorem AtCode.right {xs ys} (h : AtCode p s (xs ++ ys))
    (e : t.pc = (s.pc.1, s.pc.2 + xs.length)) : AtCode p t ys := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨f, by rw [e]; exact hf, ?_⟩
  intro i x hx
  rw [e]
  change f.instrs[s.pc.2 + xs.length + i]? = _
  rw [Nat.add_assoc]
  apply hc
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hx]

def PhysState.putSlot (s : PhysState) (k : Nat) (r : X86Reg) : PhysState :=
  { s.advance with mem := s.mem.writePrivateSpill k (encodeLE .u64 (s.gprs.get r)) }

def cmpFlags (x y : UInt64) : Flags :=
  let z := evalAluOp .sub .u64 x y
  let sx := decide (2^63 ≤ x.toNat)
  let sy := decide (2^63 ≤ y.toNat)
  let sz := decide (2^63 ≤ z.toNat)
  ⟨z.toNat == 0, decide (x.toNat < y.toNat), sz, sx != sy && sx != sz⟩

theorem step_mov {d r} (h : p.fetch s.pc = some (.movReg d r)) :
    PhysExec p mm rt s (.running (s.advance.setGpr d (s.gprs.get r))) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

theorem step_movImm {d v} (h : p.fetch s.pc = some (.movImm d v)) :
    PhysExec p mm rt s (.running (s.advance.setGpr d v)) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

theorem step_loadPrivateSpill {k d v} (h : p.fetch s.pc = some (.loadPrivateSpill k d))
    (r : s.mem.readPrivateSpill k = some (encodeLE .u64 v)) :
    PhysExec p mm rt s (.running (s.advance.setGpr d v)) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [h]
  change ((s.mem.readPrivateSpill k).bind fun bs =>
    (decodeLE .u64 bs).bind fun x => some (PhysStep.next (s.advance.setGpr d x))) = _
  rw [r, Option.bind_some, decodeLE_encodeLE, IntWidth.trunc64_u64]
  rfl

theorem step_storePrivateSpill {k r} (h : p.fetch s.pc = some (.storePrivateSpill k r)) :
    PhysExec p mm rt s (.running (s.putSlot k r)) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

theorem step_alu {a w d r} (h : p.fetch s.pc = some (.alu a w d r)) :
    PhysExec p mm rt s (.running { s.advance.setGpr d
      (evalAluOp a w (s.gprs.get d) (s.gprs.get r)) with flagsValid := false }) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

theorem step_cmpImm {r i} (h : p.fetch s.pc = some (.cmpImm r i)) :
    PhysExec p mm rt s (.running { s.advance with
      flagsValid := true, flags := cmpFlags (s.gprs.get r) (addDisp 0 i) }) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

theorem step_jmp {pc} (h : p.fetch s.pc = some (.jmp pc)) :
    PhysExec p mm rt s (.running { s with pc }) := by
  exact .next (by unfold stepPhys; rw [h]; rfl) (.refl _)

private theorem step_cond {cc pc} (h : p.fetch s.pc = some (.jcc cc pc))
    (v : s.flagsValid = true) : PhysExec p mm rt s
      (.running (if s.flags.holds cc then { s with pc } else s.advance)) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [h]
  change (guard (s.flagsValid = true) >>= fun _ : Unit =>
    some (PhysStep.next (if s.flags.holds cc then { s with pc } else s.advance))) = _
  rw [show (guard (s.flagsValid = true) : Option Unit) = some () from ite_eq_left v]
  rfl

theorem step_cond_true {cc pc} (h : p.fetch s.pc = some (.jcc cc pc))
    (v : s.flagsValid = true) (b : s.flags.holds cc = true) :
    PhysExec p mm rt s (.running { s with pc }) := by
  have e := step_cond (mm := mm) (rt := rt) h v
  rwa [ite_eq_left b] at e

theorem step_cond_false {cc pc} (h : p.fetch s.pc = some (.jcc cc pc))
    (v : s.flagsValid = true) (b : s.flags.holds cc = false) :
    PhysExec p mm rt s (.running s.advance) := by
  have e := step_cond (mm := mm) (rt := rt) h v
  rwa [b, ite_eq_right (by decide : ¬ false = true)] at e

theorem step_trap (h : p.fetch s.pc = some .trap) : PhysExec p mm rt s (.trapped s) := by
  exact .trapped (by unfold stepPhys; rw [h]; rfl)

namespace SeedX86

def enterFrame (fn : PhysFunc) : PhysInstr := .enterFrame fn.frameBytes fn.maxAlign
def leaveFrame (fn : PhysFunc) : PhysInstr := .leaveFrame fn.frameBytes fn.maxAlign

def reserve (s : PhysState) (n a : Nat) : PhysState :=
  { s.setGpr .rsp (UInt64.ofNat (PhysState.frameSP s.sp n a)) with flagsValid := false }

variable {fn : PhysFunc}

theorem exec_enterFrame (h : p.fetch s.pc = some (enterFrame fn))
    (ok : s.advance.enterFrame fn.frameBytes fn.maxAlign = some t) :
    PhysExec p mm rt s (.running t) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [h]
  change ((s.advance.enterFrame fn.frameBytes fn.maxAlign).bind fun u => some (PhysStep.next u)) = _
  rw [ok]
  rfl

theorem exec_leaveFrame (h : p.fetch s.pc = some (leaveFrame fn))
    (ok : s.advance.leaveFrame fn.frameBytes fn.maxAlign = some t) :
    PhysExec p mm rt s (.running t) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [h]
  change ((s.advance.leaveFrame fn.frameBytes fn.maxAlign).bind fun u => some (PhysStep.next u)) = _
  rw [ok]
  rfl

theorem enter_short (h : p.fetch s.pc = some (enterFrame fn)) (a : fn.maxAlign ≤ 16)
    (space : fn.frameBytes ≤ s.sp) :
    PhysExec p mm rt s (.running { s.advance.setGpr .rsp
      (UInt64.ofNat (s.sp - fn.frameBytes)) with flagsValid := false }) := by
  apply exec_enterFrame h
  unfold PhysState.enterFrame
  rw [ite_eq_right (Nat.not_lt_of_ge a)]
  dsimp only [guard]
  rw [ite_eq_left (show fn.frameBytes ≤ s.advance.sp from space)]
  change some (reserve s.advance fn.frameBytes fn.maxAlign) = _
  unfold reserve PhysState.frameSP
  rw [ite_eq_right (Nat.not_lt_of_ge a)]
  rfl

theorem leave_short (h : p.fetch s.pc = some (leaveFrame fn)) (a : fn.maxAlign ≤ 16)
    (space : s.sp + fn.frameBytes < 2^64) :
    PhysExec p mm rt s (.running { s.advance.setGpr .rsp
      (UInt64.ofNat (s.sp + fn.frameBytes)) with flagsValid := false }) := by
  apply exec_leaveFrame h
  unfold PhysState.leaveFrame
  rw [ite_eq_right (Nat.not_lt_of_ge a)]
  dsimp only [guard]
  rw [ite_eq_left (show s.advance.sp + fn.frameBytes < 2^64 from space)]
  rfl

theorem enter_aligned (h : p.fetch s.pc = some (enterFrame fn)) (a : 16 < fn.maxAlign)
    (valid : (fn.maxAlign < 2^64 && (fn.maxAlign &&& (fn.maxAlign - 1)) == 0) = true)
    (push : s.advance.push (s.gprs.get .rbp) = some t) (space : fn.frameBytes ≤ t.sp) :
    PhysExec p mm rt s (.running
      (reserve (t.setGpr .rbp (t.gprs.get .rsp)) fn.frameBytes fn.maxAlign)) := by
  apply exec_enterFrame h
  unfold PhysState.enterFrame
  rw [ite_eq_left a]
  dsimp only [guard]
  rw [ite_eq_left valid]
  dsimp only [bind, Option.bind, pure, Pure.pure]
  change s.advance.push (s.advance.gprs.get .rbp) = some t at push
  rw [push]
  dsimp only [Option.bind]
  rw [ite_eq_left space]
  rfl

theorem leave_aligned (h : p.fetch s.pc = some (leaveFrame fn)) (a : 16 < fn.maxAlign)
    (space : fn.frameBytes ≤ (s.gprs.get .rbp).toNat)
    (base : s.sp = PhysState.frameSP (s.gprs.get .rbp).toNat fn.frameBytes fn.maxAlign)
    (pop : (s.advance.setGpr .rsp (s.gprs.get .rbp)).pop .rbp = some t) :
    PhysExec p mm rt s (.running t) := by
  apply exec_leaveFrame h
  unfold PhysState.leaveFrame
  rw [ite_eq_left a]
  dsimp only [guard]
  rw [ite_eq_left (show fn.frameBytes ≤ (s.advance.gprs.get .rbp).toNat ∧
    s.advance.sp = PhysState.frameSP (s.advance.gprs.get .rbp).toNat fn.frameBytes fn.maxAlign
    from ⟨space, base⟩)]
  exact pop

/-- The order of the pairs is the machine order, including repeated destinations. -/
def Out.loadWords (xs : List (Nat × X86Reg)) : List PhysInstr :=
  xs.map fun (k,r) => .loadPrivateSpill k r

def Out.storeWords (xs : List (Nat × X86Reg)) : List PhysInstr :=
  xs.map fun (k,r) => .storePrivateSpill k r

theorem exec_loadWords (xs : List (Nat × X86Reg)) (v : Nat → UInt64)
    (h : AtCode p s (Out.loadWords xs))
    (read : ∀ x ∈ xs, s.mem.readPrivateSpill x.1 = some (encodeLE .u64 (v x.1))) :
    PhysExec p mm rt s (.running
      (xs.foldl (fun u x => u.advance.setGpr x.2 (v x.1)) s)) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons x xs ih =>
    change AtCode p s (.loadPrivateSpill x.1 x.2 :: Out.loadWords xs) at h
    exact (step_loadPrivateSpill h.head (read x (.head _))).trans
      (ih (h.tail rfl) (fun y hy => read y (.tail _ hy)))

theorem exec_storeWords (xs : List (Nat × X86Reg)) (h : AtCode p s (Out.storeWords xs)) :
    PhysExec p mm rt s (.running (xs.foldl (fun u x => u.putSlot x.1 x.2) s)) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons x xs ih =>
    change AtCode p s (.storePrivateSpill x.1 x.2 :: Out.storeWords xs) at h
    exact (step_storePrivateSpill h.head).trans (ih (h.tail rfl))

def copies (xs ys : List Nat) : List PhysInstr :=
  (xs.zip ys).flatMap fun (x,y) => [.loadPrivateSpill x .rax, .storePrivateSpill y .rax]

private theorem phase_code (out : Out) (xs : List Nat) (base i : Nat) (back : Bool) :
    ((xs.zipIdx i).foldl (fun u x => if back then u.copy (base + x.2) x.1
      else u.copy x.1 (base + x.2)) out).code.toList =
    out.code.toList ++ (let tmp := List.range' (base+i) xs.length
      if back then copies tmp xs else copies xs tmp) := by
  induction xs generalizing i out with
  | nil =>
    cases back <;> exact (List.append_nil _).symm
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih]
    rw [List.length_cons, List.range'_succ, Nat.add_assoc base i 1]
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte, Out.copy, Out.add,
      List.foldl_cons, List.foldl_nil, Out.emit, Array.toList_push, copies,
      List.zip_cons_cons, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]

def edgeCode (base : Nat) (xs ys : List Nat) : List PhysInstr :=
  let tmp := List.range' base xs.length
  copies xs tmp ++ copies tmp ys

-- Avoid routing natural-number equality through the general order instance.
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true
  rfl := nat_beq_self _

theorem parallel_code {out u : Out} {args : List VReg} {ps : ValPorts}
    (ok : parallel out args ps = .ok u) :
    let xs := args.flatMap out.words
    let ys := ps.flatMap fun x => out.words x.1
    xs.length = ys.length ∧ u.code.toList = out.code.toList ++ edgeCode out.nextSlot xs ys := by
  unfold parallel at ok
  dsimp only [bind, Except.bind, pure, Except.pure] at ok
  cases Nat.decEq args.length ps.length with
  | isTrue arity =>
    have ar := beq_iff_eq.mpr arity
    rw [ite_eq_left ar] at ok
    cases Nat.decEq (args.flatMap out.words).length (ps.flatMap fun x => out.words x.1).length with
    | isTrue h =>
      rw [ite_eq_left (beq_iff_eq.mpr h)] at ok
      cases ok
      refine ⟨h, ?_⟩
      have a := phase_code out (args.flatMap out.words) out.nextSlot 0 false
      have b (z) := phase_code z (ps.flatMap fun x => out.words x.1) out.nextSlot 0 true
      let xs := args.flatMap out.words
      let ys := ps.flatMap fun x => out.words x.1
      let z := xs.zipIdx.foldl (fun u x => u.copy x.1 (out.nextSlot + x.2)) out
      refine (b z).trans ?_
      change z.code.toList ++ copies (List.range' out.nextSlot ys.length) ys = _
      change z.code.toList = out.code.toList ++ copies xs (List.range' out.nextSlot xs.length) at a
      change xs.length = ys.length at h
      rw [a, ← h, List.append_assoc]
      rfl
    | isFalse h =>
      rw [ite_eq_right (mt beq_iff_eq.mp h)] at ok
      cases ok
  | isFalse arity =>
    rw [ite_eq_right (mt beq_iff_eq.mp arity)] at ok
    cases ok

theorem spill_other (m : PhysMem) {i j : Nat} (h : i ≠ j) (bs) :
    (m.writePrivateSpill j bs).readPrivateSpill i = m.readPrivateSpill i := by
  unfold PhysMem.readPrivateSpill PhysMem.writePrivateSpill
  dsimp
  rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  have aux (xs : PrivateSpills) :
      (xs.filter fun x => x.1 != j).find? (fun x => x.1 == i) =
      xs.find? (fun x => x.1 == i) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.find?_cons]
      cases Nat.decEq x.1 j with
      | isTrue e =>
        rw [e, bne_self_eq_false, ite_eq_right (by decide : ¬ false = true),
            beq_eq_false_iff_ne.mpr (Ne.symm h)]
        exact ih
      | isFalse e => rw [ite_eq_left (bne_iff_ne.mpr e), List.find?_cons, ih]
  rw [aux]


inductive Holds (m : PhysMem) : List Nat → List UInt64 → Prop where
  | nil : Holds m [] []
  | cons {x xs v vs} : m.readPrivateSpill x = some (encodeLE .u64 v) →
      Holds m xs vs → Holds m (x::xs) (v::vs)

theorem Holds.write {m : PhysMem} {xs vs i} (h : Holds m xs vs) (ne : i ∉ xs) (bs) :
    Holds (m.writePrivateSpill i bs) xs vs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    rw [List.mem_cons, not_or] at ne
    exact .cons ((spill_other m (Ne.symm ne.1) bs).trans r) (ih ne.2)

/-- Precise effects on scratch register, PC and private slots for either phase. -/
def writes (s : PhysState) (ys : List Nat) (vs : List UInt64) : PhysState :=
  (ys.zip vs).foldl (fun u y => (u.advance.setGpr .rax y.2).putSlot y.1 .rax) s

theorem exec_copies {xs ys vs} (h : AtCode p s (copies xs ys)) (r : Holds s.mem xs vs)
    (len : xs.length = ys.length) (nd : ys.Nodup) (sep : ∀ i ∈ ys, i ∉ xs) :
    PhysExec p mm rt s (.running (writes s ys vs)) ∧ Holds (writes s ys vs).mem ys vs ∧
    (writes s ys vs).pc = (s.pc.1, s.pc.2 + (copies xs ys).length) ∧
    ∀ i ∉ ys, (writes s ys vs).mem.readPrivateSpill i = s.mem.readPrivateSpill i := by
  induction xs generalizing s ys vs with
  | nil =>
    cases r
    cases ys with
    | nil => exact ⟨.refl _, .nil, rfl, fun _ _ => rfl⟩
    | cons => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      cases r with
      | @cons _ _ v vs read rest =>
        let t := s.advance.setGpr .rax v
        let u := t.putSlot y .rax
        change AtCode p s (.loadPrivateSpill x .rax :: .storePrivateSpill y .rax :: copies xs ys) at h
        have h' := h.tail (t := t) rfl
        have step : PhysExec p mm rt s (.running u) :=
          (step_loadPrivateSpill h.head read).trans (step_storePrivateSpill h'.head)
        have tail : Holds u.mem xs vs :=
          rest.write (fun hy => sep y (.head _) (.tail _ hy)) (encodeLE .u64 v)
        obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
        obtain ⟨ex,ok,pc,keep⟩ := ih (h'.tail (t := u) rfl) tail (Nat.succ.inj len) nd'
          (fun i hi hx => sep i (.tail _ hi) (.tail _ hx))
        refine ⟨step.trans ex, .cons ((keep y fresh).trans
          (PhysMem.readPrivateSpill_writePrivateSpill s.mem y (encodeLE .u64 v))) ok, ?_, ?_⟩
        · change (writes u ys vs).pc = (s.pc.1, s.pc.2 + ((copies xs ys).length + 2))
          rw [pc]
          change (s.pc.1, s.pc.2 + 2 + (copies xs ys).length) = _
          rw [Nat.add_right_comm, Nat.add_assoc]
        · intro i hi
          rw [List.mem_cons, not_or] at hi
          exact (keep i hi.2).trans (spill_other s.mem hi.1 _)

private theorem workSlots (b n : Nat) :
    (List.range' b n).Nodup ∧ ∀ i ∈ List.range' b n, b ≤ i := by
  induction n generalizing b with
  | zero => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | succ n ih =>
    rw [List.range'_succ]
    obtain ⟨nd, bound⟩ := ih (b+1)
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl b (bound b h), nd⟩, ?_⟩
    intro i hi
    cases hi with
    | head => exact Nat.le_refl _
    | tail _ h => exact Nat.le_of_lt (bound i h)

/-- Sources may repeat and overlap destinations, including cyclic permutations. -/
theorem exec_parallel {out u : Out} {args : List VReg} {ps : ValPorts} {vs : List UInt64}
    (ok : parallel out args ps = .ok u) :
    let xs := args.flatMap out.words
    let ys := ps.flatMap fun x => out.words x.1
    let tmp := List.range' out.nextSlot xs.length
    let t := writes (writes s tmp vs) ys vs
    AtCode p s (edgeCode out.nextSlot xs ys) → Holds s.mem xs vs → ys.Nodup →
    (∀ i ∈ xs, i < out.nextSlot) → (∀ i ∈ ys, i < out.nextSlot) →
    PhysExec p mm rt s (.running t) ∧ Holds t.mem ys vs ∧
    t.pc = (s.pc.1, s.pc.2 + (edgeCode out.nextSlot xs ys).length) ∧
    ∀ i < out.nextSlot, i ∉ ys → t.mem.readPrivateSpill i = s.mem.readPrivateSpill i := by
  intro xs ys tmp t h r nd src dst
  obtain ⟨fresh, bound⟩ := workSlots out.nextSlot xs.length
  have len : tmp.length = xs.length := List.length_range'
  change AtCode p s (copies xs tmp ++ copies tmp ys) at h
  obtain ⟨ex, saved, pc, keep⟩ := exec_copies (mm := mm) (rt := rt) h.left r len.symm fresh
    (fun i hi hx => Nat.not_lt_of_ge (bound i hi) (src i hx))
  obtain ⟨ex', done, pc', keep'⟩ := exec_copies (mm := mm) (rt := rt) (h.right pc) saved
    (len.trans (parallel_code ok).1) nd (fun i hy hi => Nat.not_lt_of_ge (bound i hi) (dst i hy))
  refine ⟨ex.trans ex', done, pc'.trans ?_, fun i lt ne =>
    (keep' i ne).trans (keep i fun hi => Nat.not_lt_of_ge (bound i hi) lt)⟩
  rw [pc]
  change (s.pc.1, s.pc.2 + (copies xs tmp).length + (copies tmp ys).length) =
    (s.pc.1, s.pc.2 + (copies xs tmp ++ copies tmp ys).length)
  rw [List.length_append, Nat.add_assoc]

end SeedX86

open SeedX86

/-- Prefix at an expression boundary and final layout used to resolve its patches. -/
structure SeedSite where
  src : Func
  fn : PhysFunc
  ctx : Scope
  cursor : Out
  layout : Out

def SeedSite.linked (a : SeedSite) (p : Prog) (q : PhysProg) (fid : FuncId) : Prop :=
  p.lookupFunc? fid = some a.src ∧ a.src.id = fid ∧
  (q.funcs.find? fun f => f.id == fid) = some a.fn ∧
  function p a.src = .ok a.fn ∧ finish a.src a.layout = .ok a.fn ∧ a.ctx.cc = a.src.cc

def SeedSite.atExpr (a : SeedSite) (p : Prog) (ctx : Scope) (start : Out) (e : Expr) : Prop :=
  ∃ stop fn, lower p ctx start e = .ok stop ∧
    finish a.src { a.layout with code := stop.code, patches := stop.patches } = .ok fn ∧
    CodeAt a.fn 0 fn.instrs

def SeedSite.headOk (a : SeedSite) (p : Prog) (ctx : Scope) :
    Option (List VReg × Expr) → Prop
  | none => ctx.head = none
  | some (vs,e) => ∃ l ps, ∃ start : Out, ctx.head = some (l,ps) ∧ ps.map Prod.fst = vs ∧
      a.layout.labels[l]? = some start.code.size ∧ a.atExpr p ctx start e

def SeedSite.labels (a : SeedSite) (p : Prog)
    (joins : SortedMap JoinId (List VReg × Expr))
    (loops : SortedMap JoinId (Option (List VReg × Expr))) (head : Option (List VReg × Expr)) : Prop :=
  a.headOk p a.ctx head ∧ ∀ j vs e, joins.find? j = some (vs,e) →
    ∃ l ps ctx saved, ∃ start : Out, a.ctx.joins.lookup j = some (l,ps) ∧ ps.map Prod.fst = vs ∧
      a.layout.labels[l]? = some start.code.size ∧ loops.find? j = some saved ∧
      a.headOk p ctx saved ∧ a.atExpr p ctx start e

/-- Register pointers may denote the right endpoint, even after release.
The stricter interior check belongs to serialization into a pack. -/
def RegAddr (h : RawHeap) (l off : Nat) (w : UInt64) : Prop :=
  ∃ b, h.getBlock l = some b ∧ w = UInt64.ofNat (b.baseAddr + off)

def SeedRegs (heap : RawHeap) (regs : RegEnv) (m : PhysMem) (out : Out) : Prop :=
  ∀ x val, regs.find? x = some val →
    let slots := out.words x
    (∀ i ∈ slots, i < out.nextSlot) ∧
    match val with
    | .zeroSlot => slots = []
    | .word w => Holds m slots [w]
    | .ptr l off => ∃ w, RegAddr heap l off w ∧ Holds m slots [w]
    | .vec sh lanes => SimdValWf sh lanes ∧ ∃ ws, Holds m slots ws ∧
        ws.flatMap (encodeLE .u64) = lanes.flatMap (encodeLE sh.lane)

def SeedCells (heap : RawHeap) (sp n : Nat) (stack : List (Loc × Nat)) : Prop :=
  ∀ l charge, (l,charge) ∈ stack → ∃ b, heap.getBlock l = some b ∧ b.isStack = true ∧
    sp ≤ b.baseAddr ∧ b.baseAddr + b.size ≤ sp + n

/-- The return PC points at the receive sequence, before binding the output ports. -/
def SeedCaller (p : Prog) (q : PhysProg) (heap : RawHeap) (m : PhysMem)
    (r : RawFrame) (c : PhysCaller) : Prop :=
  ∃ a : SeedSite, a.linked p q r.funcId ∧ c.pc.1 = r.funcId ∧
    SeedRegs heap r.regs { m with privateSpills := c.spills } a.cursor ∧
    SeedCells heap (c.sp + 8) a.fn.frameBytes r.hwStack ∧
    a.labels p r.joins r.joinLoops r.loopTarget ∧
    (∃ rip, m.read c.sp .u64 = some rip ∧
      (m.code.find? fun x => x.1 == c.pc).map Prod.snd = some rip.toNat) ∧
    ∃ target args callee pre post, resolve p a.cursor target args false = .ok callee ∧
      marshal a.cursor .call callee.cc callee.args = .ok pre ∧
      c.pc.2 = (pre.add callee.setup).code.size + 1 ∧
      invoke p a.cursor target args r.outVals = .ok post ∧ a.atExpr p a.ctx post r.next

inductive SeedStack (p : Prog) (q : PhysProg) (h : RawHeap) (m : PhysMem) :
    List RawFrame → List PhysCaller → Prop where
  | nil : SeedStack p q h m [] []
  | cons {r c rs cs} : SeedCaller p q h m r c → SeedStack p q h m rs cs →
      SeedStack p q h m (r::rs) (c::cs)

def PhysEvent.io? : PhysEvent → Option UInt64
  | .emit v => some v
  | _ => none

def PhysEvent.mmio? : PhysEvent → Option MmioEvent
  | .mmioRead w a v => some (.load w a v)
  | .mmioWrite w a v => some (.store w a v)
  | _ => none

/-- A local obligation for each running boundary. Use the raw operations themselves
to account for the logical limit independently of the physical frame extent. -/
structure SufficientBudget (p : Prog) (ext : RawExternOracle) (lim : Nat) (c : RawChoice)
    (r : RawState) (s : PhysState) (a : SeedSite) (z : StackRegion) : Prop where
  frame : z.contains s.sp a.fn.frameBytes
  work : a.layout.work ≤ a.fn.frameBytes
  aligned : s.sp % ArchId.x86_64.stackAlign = 0
  scratch : ∀ l b, r.heap.getBlock l = some b → b.alive = true → b.isStack = true →
    b.baseAddr + b.size ≤ s.sp ∨ s.sp + a.layout.work ≤ b.baseAddr
  alloc : ∀ size ar minA cell lo hi len ptr al mem base arms n k l h,
    r.expr = .branch (.brAllocCell size ar minA cell lo hi len ptr al mem base) arms →
    RawMachine.word r size = some n → RawMachine.word r ar = some k →
    c.allocSuccess = true → Verify.pow2 k.toNat = true → minA ≤ k.toNat →
    let addr := c.allocAddr.getD (rawPaddedStackBytes r.nextAddr k.toNat)
    r.heap.allocBlock .w64 addr n.toNat k.toNat false = some (l,h) →
      z.outside addr n.toNat ∧ s.mem.writable addr n.toNat = true
  used : r.stackUsed ≤ lim
  backing : s.sp + a.fn.frameBytes ≤ 2^64 ∧ s.mem.writable s.sp a.fn.frameBytes = true
  call : ∀ target xs caps ds outs sub fresh next,
    r.expr = .call target xs caps ds outs sub fresh next →
    8 ≤ s.sp ∧ z.low ≤ s.sp - 8 ∧ s.mem.writable (s.sp - 8) 8 = true ∧
    ∃ t, RawMachine.call p ext lim r target xs ds next = some t ∧
      t.status = .running ∧ t.stackUsed ≤ lim ∧
      ∀ k ≥ lim, RawMachine.call p ext k r target xs ds next = some t
  push : ∀ n align cell lo hi st len ptr proof top top' frame mem next,
    r.expr = .step (.mem (.pushStack n align cell lo hi st len ptr proof top top' frame mem)) next →
    let start := if a.layout.cells == 0 then a.layout.work else alignUp a.layout.work a.layout.align
    let off := start + alignUp a.cursor.cells align
    a.layout.work ≤ off ∧ off + n ≤ a.fn.frameBytes ∧ c.allocAddr = some (s.sp + off) ∧
      ∃ t, RawMachine.push .w64 r lim c n align len ptr proof = some t ∧
        t.status = .running ∧ t.stackUsed ≤ lim ∧
        ∀ k ≥ lim, RawMachine.push .w64 r k c n align len ptr proof = some t

/-- Entry precedes the prologue. A body boundary carries the emitter state
at the current expression, including the in-scope join and loop destinations. -/
inductive SeedControl (p : Prog) (q : PhysProg) (r : RawState) (s : PhysState) : Prop where
  | entry (f : Func) : p.lookupFunc? p.main = some f → f.paramVals = [] →
      r.funcId = f.id → r.expr = f.body → s.pc = (f.id,0) → r.regs = .empty →
      r.joins = .empty → r.joinLoops = .empty → r.loopTarget = none → r.hwStack = [] →
      SeedControl p q r s
  | body (a : SeedSite) : a.linked p q r.funcId → s.pc = (r.funcId, a.cursor.code.size) →
      a.atExpr p a.ctx a.cursor r.expr →
      a.labels p r.joins r.joinLoops r.loopTarget → SeedRegs r.heap r.regs s.mem a.cursor →
      SeedCells r.heap s.sp a.fn.frameBytes r.hwStack → SeedControl p q r s

structure SeedSim (z : StackRegion) (p : Prog) (q : PhysProg) (r : RawState) (s : PhysState) : Prop where
  program : SeedProgram p q
  addresses : CodeAddrsOk p r.heap.codeAddrs
  heap : SeedHeap r.heap s.mem z
  running : r.status = .running
  control : SeedControl p q r s
  stack : SeedStack p q r.heap s.mem r.callStack s.callers
  io : s.traceRev.reverse.filterMap PhysEvent.io? = r.ioLog
  mmio : s.traceRev.reverse.filterMap PhysEvent.mmio? = r.mmioLog

/-- A closed nullary entry starts with the linked image and the host's initial RSP.
No physical prologue or raw instruction has yet executed. -/
theorem seedSim_init {z : StackRegion} {prog : Prog} {q : PhysProg} {r : RawState} {code start} {m : PhysMem}
    (program : SeedProgram prog q) (init : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m z) (rsp : UInt64) :
    SeedSim z prog q r { pc := (r.funcId,0), mem := m, gprs := { rsp } } := by
  unfold initRawState at init
  dsimp only [guard, bind, Option.bind, pure, Pure.pure] at init
  split at init
  · cases init
  · cases hf : prog.lookupFunc? prog.main with
    | none => rw [hf] at init; cases init
    | some f =>
      rw [hf] at init
      dsimp only at init
      cases hh : RawHeap.initStaticHeap prog code start with
      | none => rw [hh] at init; cases init
      | some heap =>
        rw [hh] at init
        dsimp only at init
        cases hp : f.paramVals with
        | cons => rw [hp] at init; cases init
        | nil =>
          rw [hp] at init
          cases init
          exact ⟨program, addresses, image, rfl,
            .entry f hf hp rfl rfl rfl rfl rfl rfl rfl rfl, .nil, rfl, rfl⟩


variable {z : StackRegion} {h : RawHeap} {m : PhysMem} {prog : Prog} {q : PhysProg}
  {r : RawState} {a : SeedSite}

def Vacant (h : RawHeap) (base size : Nat) : Prop :=
  ∀ l b, h.getBlock l = some b → b.alive = true →
    b.baseAddr + b.size ≤ base ∨ base + size ≤ b.baseAddr

theorem SeedHeap.vacant (image : SeedHeap h m z) {base size}
    (inside : z.contains base size)
    (cells : ∀ l b, h.getBlock l = some b → b.alive = true → b.isStack = true →
      b.baseAddr + b.size ≤ base ∨ base + size ≤ b.baseAddr) :
    Vacant h base size := by
  intro l b get live
  have pos := image.region l b get live
  unfold StackRegion.placed at pos
  split at pos
  · exact cells l b get live (by assumption)
  · exact Or.imp (fun e => Nat.le_trans e inside.1) (Nat.le_trans inside.2) pos

theorem SufficientBudget.vacant {ext lim c} (budget : SufficientBudget prog ext lim c r s a z)
    (image : SeedHeap r.heap s.mem z) : Vacant r.heap s.sp a.layout.work :=
  image.vacant ⟨budget.frame.1, Nat.le_trans (Nat.add_le_add_left budget.work _) budget.frame.2⟩
    budget.scratch

theorem SeedHeap.spills (image : SeedHeap h m z) (spills : PrivateSpills) :
    SeedHeap h { m with privateSpills := spills } z :=
  ⟨image.region, image.writable, image.wellFormed, image.bytes, image.code,
    image.resolve, image.statics⟩

theorem block_size {l b} (wf : h.wellFormed .w64 = true) (get : h.getBlock l = some b) :
    b.bytes.length = b.size := by
  obtain ⟨xs,k,st,code⟩ := h
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (_ && tail.wellFormed .w64) = true at wf
    split at get
    · cases get
      simp only [Bool.and_eq_true] at wf
      exact Nat.eq_of_beq_eq_true wf.1.1.1.1.1.1.1.2
    · exact ih (Bool.and_eq_true_iff.mp wf).2 get

theorem SeedHeap.scratch (image : SeedHeap h m z) {base n addr} {bs : List UInt8}
    (vac : Vacant h base n) (lo : base ≤ addr) (hi : addr + bs.length ≤ base + n) :
    SeedHeap h (m.writeSharedBytes addr bs) z := by
  refine ⟨image.region, image.writable, image.wellFormed, ?_, image.code,
    image.resolve, image.statics⟩
  intro l b i v get live byte
  refine (PhysMem.writeBytes_outside _ _ _ _ ?_).trans (image.bytes l b i v get live byte)
  cases vac l b get live with
  | inl left =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp byte
    have len : b.bytes.length = b.size := by
      exact block_size image.wellFormed get
    rw [len] at lt
    exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (Nat.le_trans left lo))
  | inr right => exact .inr (Nat.le_trans hi (Nat.le_trans right (Nat.le_add_right _ _)))

theorem SeedHeap.push {v : UInt64} (image : SeedHeap h s.mem z)
    (space : Vacant h (s.sp - 8) 8) (push : s.push v = some t) : SeedHeap h t.mem z := by
  unfold PhysState.push at push
  dsimp only [guard] at push
  split at push
  · dsimp only [bind, Option.bind, pure, Pure.pure, PhysMem.store, PhysMem.storeBytes] at push
    cases hw : s.mem.writable (s.sp - 8) (encodeLE .u64 v).length with
    | false => rw [hw] at push; cases push
    | true =>
      rw [hw] at push
      cases push
      exact image.scratch (bs := encodeLE .u64 v) space (Nat.le_refl _)
        (by rw [encodeLE_length]; exact Nat.le_refl _)
  · cases push

/-- Linking facts at the initial cursor, independent of the host stack. -/
structure EntrySite (prog : Prog) (q : PhysProg) (r : RawState) (a : SeedSite) : Prop where
  linked : a.linked prog q r.funcId
  first : a.fn.instrs[0]? = some (enterFrame a.fn)
  cursor : a.cursor.code.size = 1
  body : a.atExpr prog a.ctx a.cursor r.expr
  head : a.ctx.head = none

structure EntryBudget (z : StackRegion) (s : PhysState) (fn : PhysFunc) : Prop where
  room : fn.frameBytes ≤ s.sp
  aligned : 16 < fn.maxAlign →
    (fn.maxAlign < 2^64 && (fn.maxAlign &&& (fn.maxAlign - 1)) == 0) = true ∧
    z.contains (s.sp - 8) 8 ∧
    (∃ t, s.advance.push (s.gprs.get .rbp) = some t ∧ fn.frameBytes ≤ t.sp)

theorem sim_entry (sim : SeedSim z prog q r s) (site : EntrySite prog q r a)
    (entry : s.pc = (r.funcId, 0)) (empty : r.regs = .empty)
    (joins : r.joins = .empty) (cells : r.hwStack = []) (head : r.loopTarget = none)
    (stack : r.callStack = []) (callers : s.callers = [])
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (budget : EntryBudget z s a.fn) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ SeedSim z prog q r t ∧ t.pc = (r.funcId,1) := by
  have code : AtCode q s [enterFrame a.fn] := by
    refine ⟨a.fn, by rw [entry]; exact site.linked.2.2.1, ?_⟩
    rw [entry]
    intro i op get
    cases i with
    | zero => cases get; exact site.first
    | succ i => cases get
  have done (u : PhysState) 
      (heap : SeedHeap r.heap u.mem z) (pc : u.pc = s.advance.pc)
      (cs : u.callers = s.callers) (log : u.traceRev = s.traceRev) :
      SeedSim z prog q r u ∧ u.pc = (r.funcId,1) := by
    have pos : u.pc = (r.funcId,1) := by rw [pc, PhysState.advance, entry]
    refine ⟨⟨sim.program, sim.addresses, heap, sim.running,
      .body a site.linked (by rw [site.cursor, pos]) site.body ?_ ?_ ?_,
      by rw [stack, cs, callers]; exact .nil, by rw [log, sim.io], by rw [log, sim.mmio]⟩, pos⟩
    · rw [head, joins]
      refine ⟨site.head, ?_⟩
      intro j vs e hj
      rw [SortedMap.find?_empty] at hj
      contradiction
    · rw [empty]
      intro x v hx
      rw [SortedMap.find?_empty] at hx
      contradiction
    · rw [cells]
      exact fun _ _ h => nomatch h
  cases Nat.decLt 16 a.fn.maxAlign with
  | isFalse short =>
    have ex := enter_short (mm := mm) (rt := rt) code.head (Nat.le_of_not_lt short) budget.room
    exact ⟨_, ex, done _ sim.heap rfl rfl rfl⟩
  | isTrue tall =>
    obtain ⟨valid, inside, u, push, room⟩ := budget.aligned tall
    have ex := enter_aligned (mm := mm) (rt := rt) code.head tall valid push room
    have vac := sim.heap.vacant inside (fun l b get _ st => by rw [initial l b get] at st; cases st)
    have img := SeedHeap.push (s := s.advance) sim.heap vac push
    have same : u.pc = s.advance.pc ∧ u.callers = s.callers ∧ u.traceRev = s.traceRev := by
      unfold PhysState.push at push
      dsimp only [guard] at push
      split at push
      · dsimp only [bind, Option.bind, pure, Pure.pure] at push
        cases hm : s.advance.mem.store (s.advance.sp - 8) .u64 (s.gprs.get .rbp) with
        | none => rw [hm] at push; cases push
        | some m => rw [hm] at push; cases push; exact ⟨rfl,rfl,rfl⟩
      · cases push
    exact ⟨_, ex, done _ img same.1 same.2.1 same.2.2⟩


namespace SeedX86

variable {out u : Out} {x y d : VReg} {v w : UInt64} {xs : List PhysInstr}

abbrev Read (m : PhysMem) (x : Nat) (v : UInt64) :=
  m.readPrivateSpill x = some (encodeLE .u64 v)

theorem read_first {slots} (holds : Holds m slots [v]) (shape : slots = [x]) : Read m x v := by
  subst slots
  cases holds with | cons get _ => exact get

theorem read_word (regs : SeedRegs r.heap r.regs m out)
    (get : RawMachine.word r x = some v) : Read m x v := by
  unfold RawMachine.word at get
  cases hv : r.regs.find? x with
  | none => rw [hv] at get; cases get
  | some val =>
    rw [hv] at get
    cases val <;> try cases get
    have holds : Holds m (out.words x) [_] := (regs _ _ hv).2
    unfold Out.words at holds
    cases e : out.rep x <;> rw [e] at holds <;> cases holds <;> assumption

theorem read_ptr {l off b} (regs : SeedRegs r.heap r.regs m out)
    (get : RawMachine.ptr r x = some (l,off)) (block : r.heap.getBlock l = some b) :
    Read m x (UInt64.ofNat (b.baseAddr + off)) := by
  unfold RawMachine.ptr at get
  cases hv : r.regs.find? x with
  | none => rw [hv] at get; cases get
  | some val =>
    rw [hv] at get
    cases val <;> try cases get
    obtain ⟨_,⟨_,hb,rfl⟩,holds⟩ := (regs _ _ hv).2
    rw [block] at hb
    cases hb
    unfold Out.words at holds
    cases e : out.rep x <;> rw [e] at holds <;> cases holds <;> assumption

theorem read_addr (regs : SeedRegs r.heap r.regs m out)
    (get : RawMachine.addr r x = some v) : Read m x v := by
  unfold RawMachine.addr RawMachine.addrNat at get
  cases hp : RawMachine.ptr r x with
  | none => rw [hp] at get; cases get
  | some pair =>
    obtain ⟨l,off⟩ := pair
    rw [hp] at get
    dsimp only [bind, Option.bind, guard, pure, Pure.pure] at get
    cases hb : r.heap.getBlock l with
    | none => rw [hb] at get; cases get
    | some b =>
      rw [hb] at get
      dsimp only at get
      cases Nat.decLe off b.size with
      | isTrue e => rw [ite_eq_left e] at get; cases get; exact read_ptr regs hp hb
      | isFalse e => rw [ite_eq_right e] at get; cases get

/-- A straight-line fragment. Its other scratch registers and flags are dead. -/
structure Fragment (mm : RawMmioOracle) (rt : SoloRuntimeContract) (q : PhysProg)
    (s t : PhysState) (n : Nat) (m : PhysMem) (log : List PhysEvent) : Prop where
  run : PhysExec q mm rt s (.running t)
  pc : t.pc = (s.pc.1,s.pc.2 + n)
  sp : t.sp = s.sp
  bp : t.gprs.get .rbp = s.gprs.get .rbp
  callers : t.callers = s.callers
  mem : t.mem = m
  trace : t.traceRev = log ++ s.traceRev

def Executes (mm : RawMmioOracle) (rt : SoloRuntimeContract) (q : PhysProg)
    (s : PhysState) (xs : List PhysInstr) (m : PhysMem) (log : List PhysEvent := []) : Prop :=
  AtCode q s xs → ∃ t, Fragment mm rt q s t xs.length m log

theorem exec_nil : Executes mm rt q s [] s.mem :=
  fun _ => ⟨s,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_const (v : UInt64) (d : Nat) :
    Executes mm rt q s [.movImm .rax v, .storePrivateSpill d .rax] (setSlot s.mem d v) := by
  intro code
  exact ⟨_, (step_movImm code.head).trans (step_storePrivateSpill (code.tail rfl).head),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_copy (read : Read s.mem x v) (d : Nat) :
    Executes mm rt q s [.loadPrivateSpill x .rax, .storePrivateSpill d .rax]
      (setSlot s.mem d v) := by
  intro code
  exact ⟨_, (step_loadPrivateSpill code.head read).trans
    (step_storePrivateSpill (code.tail rfl).head),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_unop (read : Read s.mem x v) (d : Nat) (op : UnOp) :
    Executes mm rt q s [.loadPrivateSpill x .rax, .unop op .rax .rax, .storePrivateSpill d .rax]
      (setSlot s.mem d (evalUnOp .w64 op v)) := by
  intro code
  let t := s.advance.setGpr .rax v
  have mid := code.tail (t := t) rfl
  let u := { t.advance.setGpr .rax (evalUnOp .w64 op v) with flagsValid := false }
  have step : PhysExec q mm rt t (.running u) :=
    .next (by unfold stepPhys; rw [mid.head]; rfl) (.refl _)
  exact ⟨_, (step_loadPrivateSpill code.head read).trans (step.trans
    (step_storePrivateSpill (mid.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_select {c k} (rc : Read s.mem c k) (rx : Read s.mem x v)
    (ry : Read s.mem y w) (d : Nat) (width : IntWidth) :
    Executes mm rt q s [.loadPrivateSpill c .rax,.loadPrivateSpill x .rcx,
      .loadPrivateSpill y .rdx,.select width,.storePrivateSpill d .rax]
      (setSlot s.mem d (evalSelect width k v w)) := by
  intro code
  let a := s.advance.setGpr .rax k
  let b := a.advance.setGpr .rcx v
  let t := b.advance.setGpr .rdx w
  let u := {t.advance.setGpr .rax (evalSelect width k v w) with flagsValid := false}
  have ca := code.tail (t := a) rfl
  have cb := ca.tail (t := b) rfl
  have ct := cb.tail (t := t) rfl
  have go : PhysExec q mm rt t (.running u) :=
    .next (by unfold stepPhys; rw [ct.head]; rfl) (.refl _)
  exact ⟨_,(step_loadPrivateSpill code.head rc).trans
    ((step_loadPrivateSpill ca.head rx).trans ((step_loadPrivateSpill cb.head ry).trans
      (go.trans (step_storePrivateSpill (ct.tail rfl).head)))),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_alu (rx : Read s.mem x v) (ry : Read s.mem y w) (d : Nat) (op : AluOp)
    (width : IntWidth) :
    Executes mm rt q s [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .alu op width .rax .rcx, .storePrivateSpill d .rax]
      (setSlot s.mem d (evalAluOp op width v w)) := by
  intro code
  have mid := code.tail (t := s.advance.setGpr .rax v) rfl
  have last := mid.tail (t := (s.advance.setGpr .rax v).advance.setGpr .rcx w) rfl
  exact ⟨_, (step_loadPrivateSpill code.head rx).trans
    ((step_loadPrivateSpill mid.head ry).trans ((step_alu last.head).trans
      (step_storePrivateSpill (last.tail rfl).head))),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_divNz (rx : Read s.mem x v) (ry : Read s.mem y w) (nz : w.toNat ≠ 0)
    (d : Nat) (rem signed : Bool) :
    Executes mm rt q s [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .divNz rem signed .rax .rax .rcx, .storePrivateSpill d .rax]
      (setSlot s.mem d (evalDivNz .w64 rem signed v w)) := by
  intro code
  have mid := code.tail (t := s.advance.setGpr .rax v) rfl
  let t := (s.advance.setGpr .rax v).advance.setGpr .rcx w
  have last := mid.tail (t := t) rfl
  let u := { t.advance.setGpr .rax (evalDivNz .w64 rem signed v w) with flagsValid := false }
  have div : PhysExec q mm rt t (.running u) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [last.head]
    change (guard (w.toNat ≠ 0) >>= fun _ : Unit => some (PhysStep.next u)) = _
    rw [show (guard (w.toNat ≠ 0) : Option Unit) = some () from ite_eq_left nz]
    rfl
  exact ⟨_, (step_loadPrivateSpill code.head rx).trans
    ((step_loadPrivateSpill mid.head ry).trans (div.trans
      (step_storePrivateSpill (last.tail rfl).head))),rfl,rfl,rfl,rfl,rfl,rfl⟩

end SeedX86


namespace SeedX86
variable {out u : Out} {x y d : VReg} {v w : UInt64} {xs : List PhysInstr}

private theorem pow256_8_eq : (256 ^ 8 : Nat) = 2 ^ 64 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

theorem pow2_64_eq_size : (2 ^ 64 : Nat) = UInt64.size := by decide

theorem sub_word (ge : w.toNat ≤ v.toNat) :
    evalAluOp .sub .u64 v w = UInt64.ofNat (v.toNat - w.toNat) := by
  have hv : v.toNat < 2^64 := v.toBitVec.isLt
  have hw : w.toNat < 2^64 := w.toBitVec.isLt
  change UInt64.ofNat ((v.toNat % 256^8 + 256^8 - w.toNat % 256^8) % 256^8) = _
  rw [pow256_8_eq, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw, Nat.add_comm, Nat.add_sub_assoc ge,
    Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv)]

theorem cmp_eq (v w : UInt64) :
    (cmpFlags v w).holds .eq = true ↔ v.toNat = w.toNat := by
  have hv : v.toNat < 2^64 := v.toBitVec.isLt
  have hw : w.toNat < 2^64 := w.toBitVec.isLt
  change ((evalAluOp .sub .u64 v w).toNat == 0) = true ↔ _
  rw [Nat.beq_eq_true_eq]
  cases Nat.decLe w.toNat v.toNat with
  | isTrue ge =>
    rw [sub_word ge, uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv),
      Nat.sub_eq_zero_iff_le]
    exact ⟨fun le => Nat.le_antisymm le ge, fun eq => Nat.le_of_eq eq⟩
  | isFalse lt =>
    have le := Nat.le_trans (Nat.le_of_lt hw) (Nat.le_add_left (2^64) v.toNat)
    have small : v.toNat + 2^64 - w.toNat < 2^64 := by
      refine Nat.lt_of_add_lt_add_right (show _ + w.toNat < 2^64 + w.toNat from ?_)
      rw [Nat.sub_add_cancel le, Nat.add_comm (2^64)]
      exact Nat.add_lt_add_right (Nat.lt_of_not_ge lt) _
    change (UInt64.ofNat ((v.toNat % 256^8 + 256^8 - w.toNat % 256^8) % 256^8)).toNat = 0 ↔ _
    rw [pow256_8_eq, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt small,
      uint64_toNat_ofNat_lt small, Nat.sub_eq_zero_iff_le]
    exact ⟨fun e => False.elim (Nat.not_le_of_lt hw (Nat.le_trans (Nat.le_add_left _ _) e)),
      fun e => False.elim (lt (Nat.le_of_eq e.symm))⟩

def eqCode (x y d : Nat) (pc : PC) : List PhysInstr :=
  [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx, .cmpReg .rax .rcx,
   .movImm .rax 1, .jcc .eq (pc.1, pc.2 + 6), .movImm .rax 0, .storePrivateSpill d .rax]

theorem exec_ptrEq (rx : Read s.mem x v) (ry : Read s.mem y w) (d : Nat) :
    Executes mm rt q s (eqCode x y d s.pc)
      (setSlot s.mem d (UInt64.ofNat (if v.toNat = w.toNat then 1 else 0))) := by
  intro code
  unfold eqCode at code
  let a := s.advance.setGpr .rax v
  let b := a.advance.setGpr .rcx w
  let c := { b.advance with flags := cmpFlags v w, flagsValid := true }
  let f := c.advance.setGpr .rax 1
  have ca := code.tail (t := a) rfl
  have cb := ca.tail (t := b) rfl
  have cc := cb.tail (t := c) rfl
  have cf := cc.tail (t := f) rfl
  have pre : PhysExec q mm rt s (.running f) :=
    (step_loadPrivateSpill code.head rx).trans ((step_loadPrivateSpill ca.head ry).trans
      (.next (by unfold stepPhys; rw [cb.head]; rfl) (step_movImm cc.head)))
  have cz := cf.tail (t := f.advance) rfl
  cases Nat.decEq v.toNat w.toNat with
  | isTrue eq =>
    rw [ite_eq_left eq]
    exact ⟨_, pre.trans ((step_cond_true cf.head rfl ((cmp_eq v w).mpr eq)).trans
      (step_storePrivateSpill (cz.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩
  | isFalse ne =>
    rw [ite_eq_right ne]
    have no := Bool.eq_false_iff.mpr (mt (cmp_eq v w).mp ne)
    exact ⟨_, pre.trans ((step_cond_false cf.head rfl no).trans ((step_movImm cz.head).trans
      (step_storePrivateSpill (cz.tail rfl).head))),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exec_ioEmit (rx : Read s.mem x v) :
    Executes mm rt q s [.loadPrivateSpill x .rdi, .ioEmit .rdi] s.mem [.emit v] := by
  intro code
  let u := s.advance.setGpr .rdi v
  refine ⟨{ u.advance with traceRev := .emit v :: s.traceRev },
    (step_loadPrivateSpill code.head rx).trans (.next ?_ (.refl _)),rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold stepPhys
  rw [(code.tail (t := u) rfl).head]
  rfl

theorem exec_mmioStore (rx : Read s.mem x v) (ry : Read s.mem y w) (k : IntWidth) :
    Executes mm rt q s [.loadPrivateSpill x .r10, .loadPrivateSpill y .rax,
      .mmioStore k .r10 .rax] s.mem [.mmioWrite k v (k.trunc64 w)] := by
  intro code
  let u := s.advance.setGpr .r10 v
  let t := u.advance.setGpr .rax w
  have mid := code.tail (t := u) rfl
  refine ⟨{t.advance with traceRev := .mmioWrite k v (k.trunc64 w) :: s.traceRev},
    (step_loadPrivateSpill code.head rx).trans ((step_loadPrivateSpill mid.head ry).trans
      (.next ?_ (.refl _))),rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold stepPhys
  rw [(mid.tail (t := t) rfl).head]
  rfl

theorem exec_mmioLoad (rx : Read s.mem x v) (k : IntWidth) (d : Nat) :
    let value := k.trunc64 (mm s.mmioIndex k v)
    Executes mm rt q s [.loadPrivateSpill x .r10, .mmioLoad k .rax .r10,
      .storePrivateSpill d .rax] (setSlot s.mem d value) [.mmioRead k v value] := by
  intro value code
  let u := s.advance.setGpr .r10 v
  have mid := code.tail (t := u) rfl
  have read : stepPhys q u = some (.mmioRead k v .rax u.advance) := by
    unfold stepPhys
    rw [mid.head]
    rfl
  exact ⟨_, (step_loadPrivateSpill code.head rx).trans
    (.read read (step_storePrivateSpill (mid.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mmio_index (sim : SeedSim z prog q r s) : s.mmioIndex = r.mmioLog.length := by
  rw [← sim.mmio, List.filterMap_reverse, List.length_reverse]
  unfold PhysState.mmioIndex
  generalize s.traceRev = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> rw [List.filter_cons, List.filterMap_cons] <;>
      first | exact ih | exact congrArg Nat.succ ih

end SeedX86


variable {out u : Out} {x y d : VReg} {v w : UInt64} {xs : List PhysInstr}
  {i : Instr} {next : Expr} {ft : RawFuncTypes} {env : RegEnv}

theorem SeedStack.spills {rs cs} (stk : SeedStack prog q h m rs cs) (ps : PrivateSpills) :
    SeedStack prog q h {m with privateSpills := ps} rs cs := by
  induction stk with
  | nil => exact .nil
  | cons caller _ ih => exact .cons caller ih

/-- Only names still in scope have to survive a definition. SSA excludes
the destination from the slots of every retained name. -/
structure SlotUpdate (out u : Out) (d : VReg) (slots : List Nat) : Prop where
  shape : u.words d = slots
  bound : ∀ j ∈ slots, j < u.nextSlot
  grows : out.nextSlot ≤ u.nextSlot
  keep : ∀ x, x ≠ d → u.words x = out.words x
  fresh : ∀ x, x ≠ d → d ∉ out.words x

theorem SeedRegs.insert {val : RawVal} {slots : List Nat} {ps : PrivateSpills}
    (regs : SeedRegs h env m out) (layout : SlotUpdate out u d slots)
    (same : ∀ j, j ≠ d → ({m with privateSpills := ps} : PhysMem).readPrivateSpill j =
      m.readPrivateSpill j)
    (new :
      let t := {m with privateSpills := ps}
      match val with
      | .zeroSlot => slots = []
      | .word w => Holds t slots [w]
      | .ptr l off => ∃ w, RegAddr h l off w ∧ Holds t slots [w]
      | .vec sh lanes => SimdValWf sh lanes ∧ ∃ ws, Holds t slots ws ∧
          ws.flatMap (encodeLE .u64) = lanes.flatMap (encodeLE sh.lane)) :
    SeedRegs h (env.insert d val) {m with privateSpills := ps} u := by
  intro x a hit
  cases Nat.decEq x d with
  | isTrue e =>
    subst x
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    dsimp only
    rw [layout.shape]
    exact ⟨layout.bound, new⟩
  | isFalse ne =>
    rw [SortedMap.find?_insert_ne _ _ ne] at hit
    have old := regs _ _ hit
    dsimp only at old ⊢
    rw [layout.keep x ne]
    refine ⟨fun j hj => Nat.lt_of_lt_of_le (old.1 _ hj) layout.grows, ?_⟩
    have keep {ks vs} (r : Holds m ks vs) (no : d ∉ ks) :
        Holds {m with privateSpills := ps} ks vs := by
      induction r with
      | nil => exact .nil
      | cons read _ ih =>
        rw [List.mem_cons, not_or] at no
        exact .cons ((same _ (Ne.symm no.1)).trans read) (ih no.2)
    have fresh := layout.fresh x ne
    cases a with
    | zeroSlot => exact old.2
    | word => exact keep old.2 fresh
    | ptr => obtain ⟨w,addr,holds⟩ := old.2; exact ⟨w,addr,keep holds fresh⟩
    | vec => obtain ⟨wf,ws,holds,bytes⟩ := old.2; exact ⟨wf,ws,keep holds fresh,bytes⟩

theorem SeedRegs.word (regs : SeedRegs h env m out) (layout : SlotUpdate out u d [d]) (v) :
    SeedRegs h (env.insert d (.word v)) (setSlot m d v) u :=
  regs.insert layout (fun _ ne => spill_other m ne _)
    (.cons (PhysMem.readPrivateSpill_writePrivateSpill m d _) .nil)

theorem SeedRegs.ptr {l off} (regs : SeedRegs h env m out) (layout : SlotUpdate out u d [d])
    (addr : RegAddr h l off v) :
    SeedRegs h (env.insert d (.ptr l off)) (setSlot m d v) u :=
  regs.insert layout (fun _ ne => spill_other m ne _)
    ⟨v,addr,.cons (PhysMem.readPrivateSpill_writePrivateSpill m d _) .nil⟩

theorem SeedRegs.erase (regs : SeedRegs h env m out) (layout : SlotUpdate out u d []) :
    SeedRegs h (env.insert d .zeroSlot) m u :=
  regs.insert (ps := m.privateSpills) layout (fun _ _ => rfl) rfl

structure BodyAt (z : StackRegion) (prog : Prog) (q : PhysProg) (r : RawState) (s : PhysState)
    (a : SeedSite) (i : Instr) (next : Expr) : Prop where
  sim : SeedSim z prog q r s
  expr : r.expr = .step i next
  linked : a.linked prog q r.funcId
  pc : s.pc = (r.funcId, a.cursor.code.size)
  here : a.atExpr prog a.ctx a.cursor (.step i next)
  labels : a.labels prog r.joins r.joinLoops r.loopTarget
  regs : SeedRegs r.heap r.regs s.mem a.cursor
  cells : SeedCells r.heap s.sp a.fn.frameBytes r.hwStack

/-- Final patch placement for the emitted interval. -/
structure StepLink (prog : Prog) (q : PhysProg) (s : PhysState) (a : SeedSite) (i : Instr)
    (u : Out) (xs : List PhysInstr) : Prop where
  emit : step prog a.cursor i = .ok u
  code : AtCode q s xs
  size : u.code.size = a.cursor.code.size + xs.length

theorem BodyAt.after (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u xs) : a.atExpr prog a.ctx u next := by
  obtain ⟨stop,fn,lo,fin,atFn⟩ := b.here
  rw [lower, link.emit] at lo
  exact ⟨stop,fn,lo,fin,atFn⟩

def SimNext (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (s : PhysState) (r : RawState) (next : Expr) :=
  ∃ t, PhysExec q mm rt s (.running t) ∧ SeedSim z prog q {r with expr := next} t ∧
    t.sp = s.sp ∧ t.gprs.get .rbp = s.gprs.get .rbp

theorem BodyAt.finish {ps : PrivateSpills} {log : List PhysEvent}
    (b : BodyAt z prog q r s a i next) (link : StepLink prog q s a i u xs)
    (exec : Executes mm rt q s xs {s.mem with privateSpills := ps} log)
    (regs : SeedRegs r.heap env {s.mem with privateSpills := ps} u) :
    SimNext z prog q mm rt s {r with
      regs := env, ioLog := r.ioLog ++ log.reverse.filterMap PhysEvent.io?,
      mmioLog := r.mmioLog ++ log.reverse.filterMap PhysEvent.mmio?} next := by
  obtain ⟨t,f⟩ := exec link.code
  refine ⟨t,f.run,⟨b.sim.program,b.sim.addresses,?_,b.sim.running,
    .body {a with cursor := u} b.linked ?_ (b.after link) b.labels ?_ ?_,
    ?_,?_,?_⟩,f.sp,f.bp⟩
  · rw [f.mem]; exact b.sim.heap.spills ps
  · rw [f.pc,b.pc]; exact congrArg (Prod.mk r.funcId) link.size.symm
  · rw [f.mem]; exact regs
  · rw [f.sp]; exact b.cells
  · rw [f.mem,f.callers]; exact b.sim.stack.spills ps
  · rw [f.trace,List.reverse_append,List.filterMap_append,b.sim.io]
  · rw [f.trace,List.reverse_append,List.filterMap_append,b.sim.mmio]

theorem BodyAt.scalar (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u xs) (layout : SlotUpdate a.cursor u d [d])
    (exec : Executes mm rt q s xs (setSlot s.mem d v)) :
    SimNext z prog q mm rt s (RawMachine.put r d (.word v)) next := by
  have res := b.finish (ps := (setSlot s.mem d v).privateSpills) link exec (b.regs.word layout v)
  dsimp only [List.reverse_nil, List.filterMap_nil] at res
  rw [List.append_nil, List.append_nil] at res
  exact res


variable {lim : Nat} {choice : RawChoice}

def RunsOp (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (s : PhysState) (next : Expr) (raw : Option RawState) :=
  ∃ y, raw = some y ∧ SimNext z prog q mm rt s y next

theorem sim_const (k : IntWidth) (v : UInt64)
    (b : BodyAt z prog q r s a (.pure (.const k v) [] d) next)
    (link : StepLink prog q s a (.pure (.const k v) [] d) u
      [.movImm .rax (k.trunc64 v), .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.const k v) []).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_const _ _)⟩
  rfl

theorem sim_toWord (hx : RawMachine.word r x = some v)
    (b : BodyAt z prog q r s a (.pure .toWord [x] d) next)
    (link : StepLink prog q s a (.pure .toWord [x] d) u
      [.loadPrivateSpill x .rax, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r .toWord [x]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_copy (read_word b.regs hx) d)⟩
  rw [RawMachine.evalPure,hx]
  rfl

theorem sim_ptrAddr (hx : RawMachine.addr r x = some v)
    (b : BodyAt z prog q r s a (.pure .ptrAddr [x] d) next)
    (link : StepLink prog q s a (.pure .ptrAddr [x] d) u
      [.loadPrivateSpill x .rax, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r .ptrAddr [x]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_copy (read_addr b.regs hx) d)⟩
  rw [RawMachine.evalPure,hx]
  rfl

theorem sim_unop (op : UnOp) (hx : RawMachine.word r x = some v)
    (b : BodyAt z prog q r s a (.pure (.unop op) [x] d) next)
    (link : StepLink prog q s a (.pure (.unop op) [x] d) u
      [.loadPrivateSpill x .rax, .unop op .rax .rax, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.unop op) [x]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_unop (read_word b.regs hx) d op)⟩
  rw [RawMachine.evalPure,hx]
  rfl

theorem sim_select {c k} (width : IntWidth) (hc : RawMachine.word r c = some k)
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (b : BodyAt z prog q r s a (.pure (.select width) [c,x,y] d) next)
    (link : StepLink prog q s a (.pure (.select width) [c,x,y] d) u
      [.loadPrivateSpill c .rax,.loadPrivateSpill x .rcx,.loadPrivateSpill y .rdx,
       .select width,.storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.select width) [c,x,y]).map (RawMachine.put r d)) := by
  refine ⟨_,?_,b.scalar link slots (exec_select (read_word b.regs hc)
    (read_word b.regs hx) (read_word b.regs hy) d width)⟩
  rw [RawMachine.evalPure,hc,hx,hy]
  rfl

theorem sim_alu (op : AluOp) (hx : RawMachine.word r x = some v)
    (hy : RawMachine.word r y = some w) (ty : ft.valTy x = some (.bits (.int (a.cursor.width x))))
    (b : BodyAt z prog q r s a (.pure (.alu op) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.alu op) [x,y] d) u
      [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .alu op (a.cursor.width x) .rax .rcx, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.alu op) [x,y]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_alu (read_word b.regs hx) (read_word b.regs hy) d op _)⟩
  rw [RawMachine.evalPure,ty,hx,hy]
  rfl

theorem sim_divNz (rem sign : Bool) (hx : RawMachine.word r x = some v)
    (hy : RawMachine.word r y = some w) (nz : w.toNat ≠ 0)
    (b : BodyAt z prog q r s a (.pure (.divNz rem sign) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.divNz rem sign) [x,y] d) u
      [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .divNz rem sign .rax .rax .rcx, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.divNz rem sign) [x,y]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_divNz (read_word b.regs hx) (read_word b.regs hy) nz d rem sign)⟩
  rw [RawMachine.evalPure,hx,hy]
  dsimp only [bind, Option.bind, guard, pure, Pure.pure]
  rw [ite_eq_left nz]
  rfl

theorem sim_ptrEq (hx : RawMachine.addr r x = some v)
    (hy : RawMachine.addr r y = some w)
    (b : BodyAt z prog q r s a (.pure .ptrEq [x,y] d) next)
    (link : StepLink prog q s a (.pure .ptrEq [x,y] d) u
      (eqCode x y d s.pc))
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r .ptrEq [x,y]).map (RawMachine.put r d)) := by
  refine ⟨_, ?_, b.scalar link slots (exec_ptrEq (read_addr b.regs hx) (read_addr b.regs hy) d)⟩
  rw [RawMachine.evalPure,hx,hy]
  rfl

theorem sim_ioEmit {cap} (hx : RawMachine.word r x = some v)
    (b : BodyAt z prog q r s a (.effect (.ioEmit x cap)) next)
    (link : StepLink prog q s a (.effect (.ioEmit x cap)) u
      [.loadPrivateSpill x .rdi, .ioEmit .rdi]) :
    RunsOp z prog q mm rt s next (RawMachine.effect mm r (.ioEmit x cap)) := by
  have he : u = a.cursor.add [.loadPrivateSpill x .rdi, .ioEmit .rdi] := by
    have e := link.emit
    exact (Except.ok.inj e).symm
  subst u
  have res := b.finish (ps := s.mem.privateSpills) link
    (exec_ioEmit (mm := mm) (rt := rt) (read_word b.regs hx)) b.regs
  change SimNext z prog q mm rt s {r with ioLog := r.ioLog ++ [v], mmioLog := r.mmioLog ++ []}
    next at res
  rw [List.append_nil] at res
  exact ⟨_, by rw [RawMachine.effect,hx]; rfl,res⟩

theorem sim_mmioStore {cap k} (hx : RawMachine.word r x = some v)
    (hy : RawMachine.word r y = some w)
    (b : BodyAt z prog q r s a (.effect (.mmioStore k x y cap)) next)
    (link : StepLink prog q s a (.effect (.mmioStore k x y cap)) u
      [.loadPrivateSpill x .r10, .loadPrivateSpill y .rax, .mmioStore k .r10 .rax]) :
    RunsOp z prog q mm rt s next (RawMachine.effect mm r (.mmioStore k x y cap)) := by
  have he : u = a.cursor.add [.loadPrivateSpill x .r10, .loadPrivateSpill y .rax,
      .mmioStore k .r10 .rax] := (Except.ok.inj link.emit).symm
  subst u
  have res := b.finish (ps := s.mem.privateSpills) link
    (exec_mmioStore (mm := mm) (rt := rt) (read_word b.regs hx) (read_word b.regs hy) k) b.regs
  change SimNext z prog q mm rt s {r with
    ioLog := r.ioLog ++ [], mmioLog := r.mmioLog ++ [.store k v (k.trunc64 w)]} next at res
  rw [List.append_nil] at res
  exact ⟨_, by rw [RawMachine.effect,hx,hy]; rfl,res⟩

theorem sim_mmioLoad {cap k} (hx : RawMachine.word r x = some v)
    (b : BodyAt z prog q r s a (.effect (.mmioLoad d k x cap)) next)
    (link : StepLink prog q s a (.effect (.mmioLoad d k x cap)) u
      [.loadPrivateSpill x .r10, .mmioLoad k .rax .r10, .storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.effect mm r (.mmioLoad d k x cap)) := by
  let value := k.trunc64 (mm s.mmioIndex k v)
  have res := b.finish (ps := (setSlot s.mem d value).privateSpills) link
    (exec_mmioLoad (mm := mm) (rt := rt) (read_word b.regs hx) k d) (b.regs.word slots value)
  change SimNext z prog q mm rt s {r with
    regs := r.regs.insert d (.word value), ioLog := r.ioLog ++ [],
    mmioLog := r.mmioLog ++ [.load k v value]} next at res
  unfold value at res
  rw [List.append_nil, mmio_index b.sim] at res
  exact ⟨_, by rw [RawMachine.effect,hx]; rfl,res⟩


theorem BodyAt.silent {ps : PrivateSpills}
    (b : BodyAt z prog q r s a i next) (link : StepLink prog q s a i u xs)
    (exec : Executes mm rt q s xs {s.mem with privateSpills := ps})
    (regs : SeedRegs r.heap env {s.mem with privateSpills := ps} u) :
    SimNext z prog q mm rt s {r with regs := env} next := by
  have res := b.finish link exec regs
  dsimp only [List.reverse_nil, List.filterMap_nil] at res
  rw [List.append_nil, List.append_nil] at res
  exact res

theorem BodyAt.empty (b : BodyAt z prog q r s a i next)
    (emit : step prog a.cursor i = .ok u) (size : u.code.size = a.cursor.code.size) :
    StepLink prog q s a i u [] := by
  refine ⟨emit, ⟨a.fn, ?_, ?_⟩, size⟩
  · rw [b.pc]; exact b.linked.2.2.1
  · intro j op get; cases j <;> cases get

def AliasLayout (out u : Out) (x d : VReg) (xs : List PhysInstr) :=
  (out.words x = [] ∧ SlotUpdate out u d [] ∧ xs = []) ∨
  (out.words x = [x] ∧ SlotUpdate out u d [d] ∧
    xs = [.loadPrivateSpill x .rax, .storePrivateSpill d .rax])

theorem BodyAt.alias {val : RawVal} (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u xs) (slots : AliasLayout a.cursor u x d xs)
    (get : r.regs.find? x = some val) (scalar : ∀ sh lanes, val ≠ .vec sh lanes) :
    SimNext z prog q mm rt s (RawMachine.put r d val) next := by
  have old := (b.regs x val get).2
  cases val with
  | vec sh lanes => exact False.elim (scalar sh lanes rfl)
  | zeroSlot =>
    rcases slots with ⟨_,dst,rfl⟩ | ⟨src,_,_⟩
    · exact b.silent (ps := s.mem.privateSpills) link exec_nil (b.regs.erase dst)
    · cases (show a.cursor.words x = [] from old).symm.trans src
  | word w =>
    change Holds s.mem (a.cursor.words x) [w] at old
    rcases slots with ⟨src,_,_⟩ | ⟨src,dst,rfl⟩
    · rw [src] at old; cases old
    · exact b.scalar link dst (exec_copy (read_first old src) d)
  | ptr l off =>
    obtain ⟨w,addr,holds⟩ := old
    rcases slots with ⟨src,_,_⟩ | ⟨src,dst,rfl⟩
    · rw [src] at holds; cases holds
    · exact b.silent (ps := (setSlot s.mem d w).privateSpills) link
        (exec_copy (read_first holds src) d) (b.regs.ptr dst addr)

/-- Ghosts use zero or one machine word. The atomic conversions are excluded
by the Solo fragment and have no successful raw step. -/
def GhostLayout (r : RawState) (out u : Out) (xs : List PhysInstr) : GhostOp → Prop
  | .castPosVal d _ x _ | .castMem _ d x .. | .uncastMem d x _ =>
    AliasLayout out u x d xs ∧ ∃ val, r.regs.find? x = some val ∧ ∀ sh lanes, val ≠ .vec sh lanes
  | .deposit d _ x .. =>
    AliasLayout out u x d xs ∧ ∃ l off, r.regs.find? x = some (.ptr l off)
  | .alignWeaken d .. | .alignStep d .. => SlotUpdate out u d [] ∧ xs = []
  | .promoteAtomic .. | .demoteAtomic .. => False
  | _ => u = out ∧ xs = []

theorem sim_ghost {op : GhostOp} (b : BodyAt z prog q r s a (.ghost op) next)
    (link : StepLink prog q s a (.ghost op) u xs) (layout : GhostLayout r a.cursor u xs op) :
    RunsOp z prog q mm rt s next (RawMachine.ghost r op) := by
  cases op with
  | castPosVal | castMem | uncastMem =>
    obtain ⟨slots,val,get,scalar⟩ := layout
    exact ⟨_, by rw [RawMachine.ghost,get]; rfl, b.alias link slots get scalar⟩
  | deposit =>
    obtain ⟨slots,l,off,get⟩ := layout
    refine ⟨_,?_,b.alias link slots get (fun _ _ h => nomatch h)⟩
    rw [RawMachine.ghost,RawMachine.ptr,get]
    rfl
  | alignWeaken | alignStep =>
    obtain ⟨slots,rfl⟩ := layout
    exact ⟨_, rfl, b.silent (ps := s.mem.privateSpills) link exec_nil (b.regs.erase slots)⟩
  | promoteAtomic | demoteAtomic => exact False.elim layout
  | _ =>
    obtain ⟨rfl,rfl⟩ := layout
    exact ⟨_, rfl, b.silent (ps := s.mem.privateSpills) link exec_nil b.regs⟩


theorem SeedX86.Executes.thenDo {ys : List PhysInstr} {m' : PhysMem}
    (left : Executes mm rt q s xs m)
    (right : ∀ t : PhysState, t.mem = m → Executes mm rt q t ys m') :
    Executes mm rt q s (xs ++ ys) m' := by
  intro code
  obtain ⟨t,f⟩ := left code.left
  obtain ⟨u,g⟩ := right t f.mem (code.right f.pc)
  refine ⟨u,f.run.trans g.run,?_,g.sp.trans f.sp,g.bp.trans f.bp,g.callers.trans f.callers,
    g.mem,g.trace.trans f.trace⟩
  rw [g.pc,f.pc,List.length_append]
  exact congrArg (Prod.mk s.pc.1) (Nat.add_assoc _ _ _)

theorem word_add (v w : UInt64) : evalAluOp .add .u64 v w = UInt64.ofNat (v.toNat+w.toNat) := by
  change UInt64.ofNat ((v.toNat % 256^8 + w.toNat % 256^8) % 256^8) = _
  rw [pow256_8_eq, Nat.add_mod_mod, Nat.mod_add_mod, pow2_64_eq_size, UInt64.ofNat_mod_size]

theorem word_mul (v : UInt64) (n : Nat) :
    evalAluOp .mul .u64 v (UInt64.ofNat n) = UInt64.ofNat (v.toNat*n) := by
  change UInt64.ofNat ((v.toNat % 256^8 * ((UInt64.ofNat n).toNat % 256^8)) % 256^8) = _
  rw [pow256_8_eq, pow2_64_eq_size, Nat.mul_mod_mod, Nat.mod_mul_mod, UInt64.toNat_ofNat',
    Nat.mul_mod_mod, UInt64.ofNat_mod_size]

def scaleCode (x n d : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.movImm .rcx (UInt64.ofNat n),.alu .mul .u64 .rax .rcx,
   .storePrivateSpill d .rax]

theorem exec_scale (rx : Read s.mem x v) (n d : Nat) :
    Executes mm rt q s (scaleCode x n d) (setSlot s.mem d (UInt64.ofNat (v.toNat*n))) := by
  intro code
  unfold scaleCode at code
  have mid := code.tail (t := s.advance.setGpr .rax v) rfl
  have last := mid.tail (t := (s.advance.setGpr .rax v).advance.setGpr .rcx (UInt64.ofNat n)) rfl
  rw [← word_mul]
  exact ⟨_, (step_loadPrivateSpill code.head rx).trans
    ((step_movImm mid.head).trans ((step_alu last.head).trans
      (step_storePrivateSpill (last.tail rfl).head))),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sim_lenJoin (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (b : BodyAt z prog q r s a (.mem (.lenJoin d x y)) next)
    (link : StepLink prog q s a (.mem (.lenJoin d x y)) u
      [.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.alu .add .u64 .rax .rcx,
       .storePrivateSpill d .rax]) (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.lenJoin d x y)) := by
  refine ⟨_,?_,b.scalar link slots (exec_alu (read_word b.regs hx) (read_word b.regs hy) d _ _)⟩
  rw [word_add,RawMachine.memory,hx,hy]
  rfl

theorem sim_lenBytes {n} (hx : RawMachine.word r x = some v)
    (b : BodyAt z prog q r s a (.mem (.lenBytes d n x)) next)
    (link : StepLink prog q s a (.mem (.lenBytes d n x)) u (scaleCode x n d))
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.lenBytes d n x)) :=
  ⟨_, by rw [RawMachine.memory,hx]; rfl,b.scalar link slots (exec_scale (read_word b.regs hx) n d)⟩

theorem sim_oneLen (b : BodyAt z prog q r s a (.mem (.oneLen d x)) next)
    (link : StepLink prog q s a (.mem (.oneLen d x)) u [.movImm .rax 1,.storePrivateSpill d .rax])
    (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.oneLen d x)) :=
  ⟨_,rfl,b.scalar link slots (exec_const 1 d)⟩

theorem sim_zeroLen {n hi} (b : BodyAt z prog q r s a (.mem (.zeroLen d n x hi)) next)
    (link : StepLink prog q s a (.mem (.zeroLen d n x hi)) u
      [.movImm .rax 0,.storePrivateSpill d .rax]) (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.zeroLen d n x hi)) :=
  ⟨_,rfl,b.scalar link slots (exec_const 0 d)⟩

theorem sim_ptrJoin {l off} (get : r.regs.find? x = some (.ptr l off))
    (b : BodyAt z prog q r s a (.mem (.ptrJoin d x y)) next)
    (link : StepLink prog q s a (.mem (.ptrJoin d x y)) u xs)
    (slots : AliasLayout a.cursor u x d xs) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.ptrJoin d x y)) :=
  ⟨_,by rw [RawMachine.memory,get]; rfl,b.alias link slots get (fun _ _ h => nomatch h)⟩

theorem sim_mkClosure {l off sid idx one cap ps} (get : r.regs.find? x = some (.ptr l off))
    (b : BodyAt z prog q r s a (.mem (.mkClosure d sid idx x one cap ps)) next)
    (link : StepLink prog q s a (.mem (.mkClosure d sid idx x one cap ps)) u xs)
    (slots : AliasLayout a.cursor u x d xs) :
    RunsOp z prog q mm rt s next
      (RawMachine.memory prog ft lim choice r (.mkClosure d sid idx x one cap ps)) :=
  ⟨_,by rw [RawMachine.memory,get]; rfl,b.alias link slots get (fun _ _ h => nomatch h)⟩

private theorem lookup_present {k v : Nat} {xs : List (Nat × Nat)}
    (get : xs.lookup k = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => cases get
  | cons p xs ih =>
    obtain ⟨i,a⟩ := p
    rw [List.lookup_cons] at get
    split at get
    · rename_i eq
      have h := Nat.eq_of_beq_eq_true eq
      cases h
      cases get
      exact .head _
    · exact .tail _ (ih get)

theorem sim_mkFnPtr {fid sid addr} (get : r.heap.codeAddrs.lookup fid = some addr)
    (b : BodyAt z prog q r s a (.mem (.mkFnPtr d fid sid)) next)
    (link : StepLink prog q s a (.mem (.mkFnPtr d fid sid)) u
      [.leaRipFn .rax fid,.storePrivateSpill d .rax]) (slots : SlotUpdate a.cursor u d [d]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.mkFnPtr d fid sid)) := by
  have mem : (fid,addr) ∈ r.heap.codeAddrs := lookup_present get
  have bound : addr < 2^64 := by
    have h := (b.sim.addresses.bounds _ mem).2
    rw [b.sim.program.width] at h
    exact h
  refine ⟨RawMachine.put r d (RawMachine.num addr),by rw [RawMachine.memory,get]; rfl,
    b.scalar link slots ?_⟩
  intro code
  let t := s.advance.setGpr .rax (UInt64.ofNat addr)
  have first : PhysExec q mm rt s (.running t) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [code.head]
    change (((s.mem.code.find? fun x => x.1 == (fid,0)).map Prod.snd).bind fun n =>
      (guard (n < 2^64) : Option Unit).bind fun _ =>
        some (PhysStep.next (s.advance.setGpr .rax (UInt64.ofNat n)))) = _
    rw [b.sim.heap.code _ _ get, Option.bind_some]
    rw [show (guard (addr < 2^64) : Option Unit) = some () from ite_eq_left bound]
    rfl
  exact ⟨_,first.trans (step_storePrivateSpill (code.tail rfl).head),rfl,rfl,rfl,rfl,rfl,rfl⟩


def copyCode (x d : VReg) : List PhysInstr := [.loadPrivateSpill x .rax,.storePrivateSpill d .rax]

def diffCode (x y d : VReg) (pred : Bool) : List PhysInstr :=
  [.loadPrivateSpill y .rax,.loadPrivateSpill x .rcx,.alu .sub .u64 .rax .rcx] ++
    (if pred then [.leaDisp .rax .rax (-1)] else []) ++ [.storePrivateSpill d .rax]

theorem exec_pred (rx : Read s.mem x v) (ry : Read s.mem y w) (lt : v.toNat < w.toNat)
    (d : VReg) : Executes mm rt q s (diffCode x y d true)
      (setSlot s.mem d (UInt64.ofNat (w.toNat - v.toNat - 1))) := by
  have bound : w.toNat - v.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.toBitVec.isLt
  obtain ⟨dv, hdv⟩ : ∃ dv, dv = evalAluOp .sub .u64 w v := ⟨_, rfl⟩
  have eq : addDisp dv.toNat (-1) = UInt64.ofNat (w.toNat - v.toNat - 1) := by
    rw [hdv, sub_word (Nat.le_of_lt lt), uint64_toNat_ofNat_lt bound]
    change UInt64.ofNat (w.toNat - v.toNat + 2^64 - ((0 + 1) % 2^64)) = _
    rw [Nat.mod_eq_of_lt (show 0 + 1 < 2^64 by decide)]
    rw [Nat.add_comm, Nat.add_sub_assoc (Nat.sub_pos_of_lt lt)]
    rw [pow2_64_eq_size, ← UInt64.ofNat_mod_size, Nat.add_mod_left, UInt64.ofNat_mod_size]
  intro code
  change AtCode q s [.loadPrivateSpill y .rax,.loadPrivateSpill x .rcx,
    .alu .sub .u64 .rax .rcx,.leaDisp .rax .rax (-1),.storePrivateSpill d .rax] at code
  let a := s.advance.setGpr .rax w
  let b := a.advance.setGpr .rcx v
  let c := { b.advance.setGpr .rax dv with flagsValid := false }
  have ca := code.tail (t := a) rfl
  have cb := ca.tail (t := b) rfl
  have cc := cb.tail (t := c) rfl
  have alu : PhysExec q mm rt b (.running c) := by
    have h := step_alu (mm := mm) (rt := rt) cb.head
    change PhysExec q mm rt b (.running { b.advance.setGpr .rax (evalAluOp .sub .u64 w v) with flagsValid := false }) at h
    rwa [← hdv] at h
  have pre : PhysExec q mm rt s (.running c) :=
    (step_loadPrivateSpill code.head ry).trans
      ((step_loadPrivateSpill ca.head rx).trans alu)
  have lea : PhysExec q mm rt c (.running (c.advance.setGpr .rax
      (UInt64.ofNat (w.toNat - v.toNat - 1)))) := by
    rw [← eq]
    exact .next (by unfold stepPhys; rw [cc.head]; rfl) (.refl _)
  exact ⟨_, pre.trans (lea.trans (step_storePrivateSpill (cc.tail rfl).head)),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Read.after {t : PhysState} (rx : Read m x v) (ne : x ≠ d)
    (eq : t.mem = setSlot m d w) : Read t.mem x v := by
  rw [eq]
  exact (spill_other m ne _).trans rx

theorem sim_splitCut {lo hi mid} (hx : RawMachine.word r x = some v)
    (hy : RawMachine.word r y = some w) (le : v.toNat ≤ w.toNat) (nx : x ≠ lo) (ny : y ≠ lo)
    (b : BodyAt z prog q r s a (.mem (.splitCut lo hi mid x y)) next)
    (link : StepLink prog q s a (.mem (.splitCut lo hi mid x y)) u
      (copyCode x lo ++ diffCode x y hi false))
    (fst : SlotUpdate a.cursor out lo [lo]) (snd : SlotUpdate out u hi [hi]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r (.splitCut lo hi mid x y)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  let z' := UInt64.ofNat (w.toNat - v.toNat)
  have ex : Executes mm rt q s (copyCode x lo ++ diffCode x y hi false)
      (setSlot (setSlot s.mem lo v) hi z') := by
    apply Executes.thenDo (xs := copyCode x lo) (exec_copy rx lo)
    intro t eq
    have e := exec_alu (q := q) (mm := mm) (rt := rt)
      (Read.after ry ny eq) (Read.after rx nx eq) hi .sub .u64
    rw [sub_word le,eq] at e
    exact e
  exact ⟨_, by rw [RawMachine.memory,hx,hy]; rfl,
    b.silent (ps := (setSlot (setSlot s.mem lo v) hi z').privateSpills) link ex
      ((b.regs.word fst v).word snd z')⟩

theorem sim_splitIdxPos {lo hi one p1 p2 aux} (hx : RawMachine.word r x = some v)
    (hy : RawMachine.word r y = some w) (lt : v.toNat < w.toNat) (nx : x ≠ lo) (ny : y ≠ lo)
    (b : BodyAt z prog q r s a (.mem (.splitIdxPos lo one hi p1 p2 x y)) next)
    (link : StepLink prog q s a (.mem (.splitIdxPos lo one hi p1 p2 x y)) u
      (copyCode x lo ++ diffCode x y hi true))
    (fst : SlotUpdate a.cursor out lo [lo]) (erased : SlotUpdate out aux one [])
    (snd : SlotUpdate aux u hi [hi]) :
    RunsOp z prog q mm rt s next
      (RawMachine.memory prog ft lim choice r (.splitIdxPos lo one hi p1 p2 x y)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  let z' := UInt64.ofNat (w.toNat - v.toNat - 1)
  have ex : Executes mm rt q s (copyCode x lo ++ diffCode x y hi true)
      (setSlot (setSlot s.mem lo v) hi z') := by
    apply Executes.thenDo (xs := copyCode x lo) (exec_copy rx lo)
    intro t eq
    have e := exec_pred (q := q) (mm := mm) (rt := rt)
      (Read.after rx nx eq) (Read.after ry ny eq) lt hi
    rw [eq] at e
    exact e
  refine ⟨_,?_,b.silent (ps := (setSlot (setSlot s.mem lo v) hi z').privateSpills) link ex
    (((b.regs.word fst v).erase erased).word snd z')⟩
  rw [RawMachine.memory,hx,hy]
  change RawMachine.splitIndex r v.toNat w.toNat lo one hi = _
  rw [RawMachine.splitIndex,RawMachine.num,UInt64.ofNat_toNat]
  rfl


/-! Pointer arithmetic takes place in the word ring. A split can produce
a one-past pointer, so it does not require the serialization guard. -/

theorem ofNat_add (n k : Nat) :
    UInt64.ofNat ((UInt64.ofNat n).toNat + k) = UInt64.ofNat (n+k) := by
  rw [UInt64.toNat_ofNat', ← UInt64.ofNat_mod_size, Nat.mod_add_mod, UInt64.ofNat_mod_size]

def offsetCode (x y stride d : Nat) : List PhysInstr :=
  [.loadPrivateSpill y .rax,.movImm .rcx (UInt64.ofNat stride),.alu .mul .u64 .rax .rcx,
   .loadPrivateSpill x .rcx,.alu .add .u64 .rax .rcx,.storePrivateSpill d .rax]

theorem exec_offset {n} (rx : Read s.mem x (UInt64.ofNat n)) (ry : Read s.mem y v)
    (k d : Nat) : Executes mm rt q s (offsetCode x y k d)
      (setSlot s.mem d (UInt64.ofNat (n + k*v.toNat))) := by
  obtain ⟨prod,hp⟩ : ∃ t, t = evalAluOp .mul .u64 v (UInt64.ofNat k) := ⟨_,rfl⟩
  obtain ⟨sum,hs⟩ : ∃ t, t = evalAluOp .add .u64 prod (UInt64.ofNat n) := ⟨_,rfl⟩
  have eq : sum = UInt64.ofNat (n + k*v.toNat) := by
    rw [hs,word_add,hp,word_mul,ofNat_add,Nat.add_comm,ofNat_add,Nat.mul_comm]
  rw [← eq]
  intro code
  unfold offsetCode at code
  let a := s.advance.setGpr .rax v
  let b := a.advance.setGpr .rcx (UInt64.ofNat k)
  let c := { b.advance.setGpr .rax prod with flagsValid := false }
  let e := c.advance.setGpr .rcx (UInt64.ofNat n)
  let f := { e.advance.setGpr .rax sum with flagsValid := false }
  have ca := code.tail (t := a) rfl
  have cb := ca.tail (t := b) rfl
  have cc := cb.tail (t := c) rfl
  have ce := cc.tail (t := e) rfl
  have cf := ce.tail (t := f) rfl
  have mul : PhysExec q mm rt b (.running c) := by
    unfold c
    rw [hp]
    exact step_alu cb.head
  have add : PhysExec q mm rt e (.running f) := by
    unfold f
    rw [hs]
    exact step_alu ce.head
  exact ⟨_,(step_loadPrivateSpill code.head ry).trans ((step_movImm ca.head).trans
    (mul.trans ((step_loadPrivateSpill cc.head rx).trans (add.trans
      (step_storePrivateSpill cf.head))))),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sim_ptrSplit {lo hi k l off block rest}
    (hx : RawMachine.ptr r x = some (l,off)) (hb : r.heap.getBlock l = some block)
    (hy : RawMachine.word r y = some v) (nx : x ≠ lo) (ny : y ≠ lo)
    (b : BodyAt z prog q r s a (.mem (.ptrSplit lo hi k x y rest)) next)
    (link : StepLink prog q s a (.mem (.ptrSplit lo hi k x y rest)) u
      (copyCode x lo ++ offsetCode x y k hi))
    (fst : SlotUpdate a.cursor out lo [lo]) (snd : SlotUpdate out u hi [hi]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.ptrSplit lo hi k x y rest)) := by
  have rx := read_ptr b.regs hx hb
  have ry := read_word b.regs hy
  let addr := block.baseAddr + off
  let m := setSlot s.mem lo (UInt64.ofNat addr)
  let hiVal := UInt64.ofNat (addr + k * v.toNat)
  have ex : Executes mm rt q s (copyCode x lo ++ offsetCode x y k hi) (setSlot m hi hiVal) := by
    apply Executes.thenDo (xs := copyCode x lo) (exec_copy rx lo)
    intro t eq
    have e := exec_offset (q := q) (mm := mm) (rt := rt)
      (Read.after rx nx eq) (Read.after ry ny eq) k hi
    rw [eq] at e
    exact e
  have low : RegAddr r.heap l off (UInt64.ofNat addr) := ⟨block,hb,rfl⟩
  have high : RegAddr r.heap l (off + k*v.toNat) hiVal :=
    ⟨block,hb,congrArg UInt64.ofNat (Nat.add_assoc _ _ _)⟩
  exact ⟨_,by rw [RawMachine.memory,hx,hy]; rfl,
    b.silent (ps := (setSlot m hi hiVal).privateSpills) link ex
      ((b.regs.ptr fst low).ptr snd high)⟩

def fieldCode (x d off : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.leaDisp .rax .rax (.ofNat off),.storePrivateSpill d .rax]

theorem sim_ptrField {l off block one tid arm idx proof cl ar f}
    (hx : RawMachine.ptr r x = some (l,off)) (hb : r.heap.getBlock l = some block)
    (hc : prog.schema.lookup? tid = some cl) (ha : listGet cl.arms arm = some ar)
    (hf : listGet ar.fields idx = some f)
    (b : BodyAt z prog q r s a (.mem (.ptrField d one tid arm idx x proof)) next)
    (link : StepLink prog q s a (.mem (.ptrField d one tid arm idx x proof)) u
      (fieldCode x d f.off))
    (dst : SlotUpdate a.cursor out d [d]) (erase : SlotUpdate out u one []) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.ptrField d one tid arm idx x proof)) := by
  let addr := UInt64.ofNat (block.baseAddr + off)
  let val := addDisp addr.toNat (.ofNat f.off)
  have high : RegAddr r.heap l (off + f.off) val := by
    refine ⟨block,hb,?_⟩
    unfold val addr
    rw [addDisp,ofNat_add,Nat.add_assoc]
  refine ⟨_,?_,b.silent (ps := (setSlot s.mem d val).privateSpills) link ?_
    ((b.regs.ptr dst high).erase erase)⟩
  · rw [RawMachine.memory,hx,hc]
    dsimp only [bind,Option.bind]
    rw [ha]
    dsimp only
    rw [hf]
    rfl
  intro code
  unfold fieldCode at code
  let t := s.advance.setGpr .rax addr
  have mid := code.tail (t := t) rfl
  have lea : PhysExec q mm rt t (.running (t.advance.setGpr .rax val)) :=
    .next (by unfold stepPhys; rw [mid.head]; rfl) (.refl _)
  exact ⟨_,(step_loadPrivateSpill code.head (read_ptr b.regs hx hb)).trans
    (lea.trans (step_storePrivateSpill (mid.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem SeedRegs.swap {v w : RawVal}
    (regs : SeedRegs h ((env.insert x v).insert y w) m out) (ne : x ≠ y) :
    SeedRegs h ((env.insert y w).insert x v) m out := by
  rwa [SortedMap.insert_insert_comm _ ne] at regs

def addressCode (len n ptr : Nat) (lea : PhysInstr) : List PhysInstr :=
  [.movImm .rax (UInt64.ofNat n),.storePrivateSpill len .rax,lea,.storePrivateSpill ptr .rax]

theorem exec_address {lea : PhysInstr} (len n ptr : Nat)
    (addr : ∀ t : PhysState, t.mem.statics = s.mem.statics → t.sp = s.sp →
      q.fetch t.pc = some lea → PhysExec q mm rt t (.running (t.advance.setGpr .rax v))) :
    Executes mm rt q s (addressCode len n ptr lea)
      (setSlot (setSlot s.mem len (UInt64.ofNat n)) ptr v) := by
  intro code
  unfold addressCode at code
  let t := s.advance.setGpr .rax (UInt64.ofNat n)
  have mid := code.tail (t := t) rfl
  have rest := mid.tail (t := t.putSlot len .rax) rfl
  exact ⟨_,(step_movImm code.head).trans ((step_storePrivateSpill mid.head).trans
    ((addr (t.putSlot len .rax) rfl rfl rest.head).trans (step_storePrivateSpill (rest.tail rfl).head))),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sim_staticPtr {len lo hi id st l stride}
    (get : prog.lookupStatic? id = some st) (loc : r.heap.staticLocs.lookup id = some l)
    (size : st.elemTy.byteSize? .w64 prog.schema = some stride) (pos : stride > 0) (ne : len ≠ x)
    (b : BodyAt z prog q r s a (.mem (.staticPtr x len lo hi id)) next)
    (link : StepLink prog q s a (.mem (.staticPtr x len lo hi id)) u
      (addressCode len (st.bytes.length / stride) x (.leaRipStatic .rax id 0)))
    (fst : SlotUpdate a.cursor out len [len]) (snd : SlotUpdate out u x [x]) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.staticPtr x len lo hi id)) := by
  obtain ⟨block,hb,lookup,_⟩ := b.sim.heap.statics id l loc
  let n := st.bytes.length / stride
  let v := UInt64.ofNat block.baseAddr
  have addr : RegAddr r.heap l 0 v := ⟨block,hb,rfl⟩
  refine ⟨_,?_,b.silent (ps := (setSlot (setSlot s.mem len (UInt64.ofNat n)) x v).privateSpills)
    link (exec_address len n x ?_) (((b.regs.word fst (UInt64.ofNat n)).ptr snd addr).swap ne)⟩
  · rw [RawMachine.memory,get,loc]
    dsimp only [bind,Option.bind]
    rw [b.sim.program.width,size]
    dsimp only [bind,Option.bind,guard]
    rw [ite_eq_left pos]
    rfl
  intro t same _ fetch
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [fetch]
  change ((t.mem.statics.find? fun e => e.1 == id).bind fun e =>
    some (PhysStep.next (t.advance.setGpr .rax (addDisp e.2 0)))) = _
  rw [same]
  cases hit : s.mem.statics.find? fun e => e.1 == id with
  | none => rw [hit] at lookup; cases lookup
  | some e =>
    rw [hit] at lookup
    have eq : e.2 = block.baseAddr := Option.some.inj lookup
    rw [Option.bind_some,eq]
    rfl

/-! Reuse the raw block edit lemmas from the view semantics, independently
of message histories. -/
private theorem alloc_geometry {addr n al l g} (wf : h.wellFormed .w64 = true)
    (ha : h.allocBlock .w64 addr n al true = some (l,g)) : g.wellFormed .w64 = true := by
  unfold RawHeap.allocBlock at ha
  split at ha
  · rename_i good
    cases ha
    obtain ⟨_,pos,align,div,hi,vac⟩ := good
    apply (ViewHeap.valid_cons).mpr
    refine ⟨Nat.lt_succ_self _,List.length_replicate,?_,rfl,?_,ViewHeap.valid_succ wf⟩
    · simp only [Bool.and_eq_true,decide_eq_true_iff]
      exact ⟨⟨⟨align,pos⟩,Nat.beq_eq.mpr div⟩,hi⟩
    · intro a mem
      have va : (!a.alive || addr + n ≤ a.baseAddr || a.baseAddr + a.size ≤ addr) = true :=
        (ViewHeap.all_iff).mp vac a mem
      have ne : (a.loc != h.nextLoc) = true := by
        unfold bne
        cases en : a.loc == h.nextLoc with
        | false => rfl
        | true => exact False.elim (Nat.ne_of_lt (ViewHeap.valid_mem wf mem).1 (Nat.beq_eq.mp en))
      change (a.loc != h.nextLoc && (!a.alive || !true ||
        a.baseAddr + a.size ≤ addr || addr + n ≤ a.baseAddr)) = true
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_true] at va ⊢
      exact ⟨ne,va.elim (fun d => d.elim (fun dead => .inl (.inl (.inl dead))) Or.inr)
        (fun before => .inl (.inr before))⟩
  · contradiction


/-- Neither deallocation nor a byte write invalidates a register address.
The raw heap retains dead locations with their original base. -/
structure StableBlocks (h g : RawHeap) : Prop where
  code : g.codeAddrs = h.codeAddrs
  kept : ∀ l b, h.getBlock l = some b → ∃ c, g.getBlock l = some c ∧
    c.baseAddr = b.baseAddr ∧ c.size = b.size ∧ c.isStack = b.isStack

variable {g : RawHeap} {m' : PhysMem}

theorem StableBlocks.refl (h) : StableBlocks h h :=
  ⟨rfl,fun _ b get => ⟨b,get,rfl,rfl,rfl⟩⟩

theorem StableBlocks.regs (st : StableBlocks h g) (regs : SeedRegs h env m out)
    (ps : m'.privateSpills = m.privateSpills) : SeedRegs g env m' out := by
  intro j val hit
  have old := regs j val hit
  have move {ks vs} (r : Holds m ks vs) : Holds m' ks vs := by
    induction r with
    | nil => exact .nil
    | cons read _ ih => exact .cons (by unfold PhysMem.readPrivateSpill; rw [ps]; exact read) ih
  refine ⟨old.1,?_⟩
  cases val with
  | zeroSlot => exact old.2
  | word => exact move old.2
  | ptr =>
    obtain ⟨w,⟨b,hb,rfl⟩,holds⟩ := old.2
    obtain ⟨c,hc,base,_⟩ := st.kept _ _ hb
    exact ⟨_,⟨c,hc,by rw [base]⟩,move holds⟩
  | vec =>
    obtain ⟨wf,ws,holds,bytes⟩ := old.2
    exact ⟨wf,ws,move holds,bytes⟩

theorem StableBlocks.cells {sp n stack} (st : StableBlocks h g) (cs : SeedCells h sp n stack) :
    SeedCells g sp n stack := by
  intro l charge mem
  obtain ⟨b,get,stack,lo,hi⟩ := cs l charge mem
  obtain ⟨c,hc,base,size,tag⟩ := st.kept _ _ get
  exact ⟨c,hc,tag.trans stack,by rwa [base],by rwa [base,size]⟩

def SavedWords (cs : List PhysCaller) (m m' : PhysMem) :=
  ∀ c ∈ cs, m'.read c.sp .u64 = m.read c.sp .u64

theorem StableBlocks.stack {rs cs} (st : StableBlocks h g) (stk : SeedStack prog q h m rs cs)
    (code : m'.code = m.code) (saved : SavedWords cs m m') :
    SeedStack prog q g m' rs cs := by
  induction stk with
  | nil => exact .nil
  | @cons r c rs cs caller _ ih =>
    obtain ⟨site,link,pc,regs,cells,labels,⟨rip,read,addr⟩,rest⟩ := caller
    exact .cons ⟨site,link,pc,st.regs regs rfl,st.cells cells,labels,
      ⟨rip,(saved c (.head _)).trans read,by rw [code]; exact addr⟩,rest⟩
      (ih fun _ mem => saved _ (.tail _ mem))

theorem BodyAt.memory {hw used addr}
    (b : BodyAt z prog q r s a i next) (link : StepLink prog q s a i u xs)
    (ex : Executes mm rt q s xs m) (stable : StableBlocks r.heap g) (img : SeedHeap g m z)
    (regs : SeedRegs g env m u) (cells : SeedCells g s.sp a.fn.frameBytes hw)
    (code : m.code = s.mem.code) (saved : SavedWords s.callers s.mem m) :
    SimNext z prog q mm rt s {r with heap := g, regs := env, hwStack := hw, stackUsed := used, nextAddr := addr} next := by
  obtain ⟨t,f⟩ := ex link.code
  refine ⟨t,f.run,⟨b.sim.program,?_,?_,b.sim.running,
    .body {a with cursor := u} b.linked ?_ (b.after link) b.labels ?_ ?_,
    ?_,?_,?_⟩,f.sp,f.bp⟩
  · change CodeAddrsOk prog g.codeAddrs
    rw [stable.code]
    exact b.sim.addresses
  · rw [f.mem]; exact img
  · rw [f.pc,b.pc]; exact congrArg (Prod.mk r.funcId) link.size.symm
  · rw [f.mem]; exact regs
  · rw [f.sp]; exact cells
  · rw [f.mem,f.callers]; exact stable.stack b.sim.stack code saved
  · rw [f.trace]; exact b.sim.io
  · rw [f.trace]; exact b.sim.mmio

theorem SeedHeap.release {l} (image : SeedHeap h m z) (free : h.freeBlock l = some g) :
    StableBlocks h g ∧ SeedHeap g m z := by
  obtain ⟨a,ha,⟨_,atKey,other,wf,_⟩⟩ := ViewHeap.free_edit image.wellFormed free
  have same : g.codeAddrs = h.codeAddrs ∧ g.staticLocs = h.staticLocs := by
    unfold RawHeap.freeBlock at free
    rw [ha] at free
    dsimp only at free
    split at free <;> cases free
    exact ⟨rfl,rfl⟩
  have kept : StableBlocks h g := by
    refine ⟨same.1,?_⟩
    intro k b get
    cases Nat.decEq k l with
    | isTrue e =>
      subst k
      rw [ha] at get
      cases get
      exact ⟨_,atKey,rfl,rfl,rfl⟩
    | isFalse ne => exact ⟨b,(other _ ne).trans get,rfl,rfl,rfl⟩
  have liveOld : ∀ k b, g.getBlock k = some b → b.alive = true → h.getBlock k = some b := by
    intro k b get live
    cases Nat.decEq k l with
    | isTrue e => subst k; rw [atKey] at get; cases get; cases live
    | isFalse ne => exact (other _ ne).symm.trans get
  refine ⟨kept,⟨fun k b get live => image.region k b (liveOld _ _ get live) live,
    fun k b get live => image.writable k b (liveOld _ _ get live) live,
    wf image.wellFormed,fun k b j v get live => image.bytes k b j v (liveOld _ _ get live) live,
    ?_,?_,?_⟩⟩
  · rw [same.1]; exact image.code
  · rw [same.1]; exact image.resolve
  · rw [same.2]
    intro id k hit
    obtain ⟨b,get,info⟩ := image.statics _ _ hit
    obtain ⟨c,hc,base,size,_⟩ := kept.kept _ _ get
    exact ⟨c,hc,by rwa [base,size]⟩

theorem sim_popStack {l block top frame mem top' charge rest}
    (ptr : RawMachine.ptr r x = some (l,0)) (get : r.heap.getBlock l = some block)
    (kind : (!block.isStatic && block.isStack == true) = true)
    (free : r.heap.freeBlock l = some g) (stack : r.hwStack = (l,charge)::rest)
    (b : BodyAt z prog q r s a (.mem (.popStack x top frame mem top')) next) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.popStack x top frame mem top')) := by
  obtain ⟨stable,img⟩ := b.sim.heap.release free
  have link := b.empty (u := a.cursor) rfl rfl
  refine ⟨_,?_,b.memory (used := r.stackUsed-charge) (addr := r.nextAddr) (hw := rest)
    link exec_nil stable img (stable.regs b.regs rfl) (stable.cells ?_) rfl (fun _ _ => rfl)⟩
  · rw [RawMachine.memory,RawMachine.release,ptr]
    change (do
      let c ← r.heap.getBlock l
      guard (!c.isStatic && c.isStack == true)
      let h ← r.heap.freeBlock l
      let (k,n)::tail := r.hwStack | none
      guard (k == l)
      return {r with heap := h, hwStack := tail, stackUsed := r.stackUsed-n}) = _
    rw [get,free,stack]
    dsimp only [bind,Option.bind]
    rw [kind,nat_beq_self]
    rfl
  · intro j n hit
    exact b.cells j n (by rw [stack]; exact .tail _ hit)


theorem sim_freeCell {l block base mem}
    (ptr : RawMachine.ptr r x = some (l,0)) (get : r.heap.getBlock l = some block)
    (kind : (!block.isStatic && block.isStack == false) = true)
    (free : r.heap.freeBlock l = some g)
    (word : r.heap.ptrWord .w64 l 0 = some (UInt64.ofNat (block.baseAddr + 0)))
    (aligned : s.sp % ArchId.x86_64.stackAlign = 0)
    (decl : (q.externs.find? fun e => e.id == 1 && decide (e.name = "rt_free_cell")) =
      some ⟨1,"rt_free_cell",.sysv⟩)
    (b : BodyAt rt.zone prog q r s a (.mem (.freeCell x base mem)) next)
    (link : StepLink prog q s a (.mem (.freeCell x base mem)) (a.cursor.add
      [.loadPrivateSpill x .rdi,.callExtern 1 "rt_free_cell"])
      [.loadPrivateSpill x .rdi,.callExtern 1 "rt_free_cell"]) :
    RunsOp rt.zone prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.freeCell x base mem)) := by
  let t := s.advance.setGpr .rdi (UInt64.ofNat (block.baseAddr + 0))
  let resume := {t.advance with flagsValid := false}
  obtain ⟨img,invoke⟩ := rt.free (s := resume) b.sim.heap word free
  have stable := (b.sim.heap.release free).1
  refine ⟨_,?_,b.memory (used := r.stackUsed) (addr := r.nextAddr) (hw := r.hwStack)
    (m := s.mem) link ?_ stable img (stable.regs b.regs rfl) (stable.cells b.cells)
    rfl (fun _ _ => rfl)⟩
  · rw [RawMachine.memory,RawMachine.release,ptr]
    change (do
      let c ← r.heap.getBlock l
      guard (!c.isStatic && c.isStack == false)
      let h ← r.heap.freeBlock l
      return {r with heap := h}) = _
    rw [get,free]
    dsimp only [bind,Option.bind]
    rw [kind]
    rfl
  intro code
  have mid := code.tail (t := t) rfl
  have ext : stepPhys q t = some (.external ⟨1,"rt_free_cell",.sysv⟩ resume) := by
    unfold stepPhys
    rw [mid.head]
    change ((guard (s.sp % ArchId.x86_64.stackAlign = 0) : Option Unit).bind fun _ =>
      (q.externs.find? fun e => e.id == 1 && decide (e.name = "rt_free_cell")).bind
        fun e => some (PhysStep.external e resume)) = _
    rw [decl,show (guard (s.sp % ArchId.x86_64.stackAlign = 0) : Option Unit) = some ()
      from ite_eq_left aligned]
    rfl
  exact ⟨_,(step_loadPrivateSpill code.head (read_ptr b.regs ptr get)).trans
    (.external ext invoke (.refl _)),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem PhysMem.subrange {base n i k : Nat} (ok : m.writable base n = true)
    (fit : i + k ≤ n) : m.writable (base+i) k = true := by
  obtain ⟨bound,bytes⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left fit _) (of_decide_eq_true bound)),?_⟩
  clear bound ok
  induction n generalizing base i k with
  | zero =>
    have e := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) fit)
    subst k
    rfl
  | succ n ih =>
    change (!PhysMem.isReadOnly m.readOnlyRanges base &&
      PhysMem.writableBytes m.readOnlyRanges (base+1) n) = true at bytes
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp bytes
    cases i with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.zero_add] at fit
        exact Bool.and_eq_true_iff.mpr ⟨head,ih (i := 0)
          (by rw [Nat.zero_add]; exact Nat.le_of_succ_le_succ fit) tail⟩
    | succ i =>
      rw [Nat.succ_add] at fit
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih (Nat.le_of_succ_le_succ fit) tail

theorem SeedHeap.allocate {l addr n al} (image : SeedHeap h m z)
    (ha : h.allocBlock .w64 addr n al true = some (l,g)) (inside : z.contains addr n)
    (space : m.writable addr n = true) : StableBlocks h g ∧ SeedHeap g m z := by
  have stable : StableBlocks h g := by
    refine ⟨?_,fun _ b get => ⟨b,RawHeap.alloc_preserves ha get,rfl,rfl,rfl⟩⟩
    unfold RawHeap.allocBlock at ha
    split at ha <;> cases ha
    rfl
  have wf := alloc_geometry image.wellFormed ha
  unfold RawHeap.allocBlock at ha
  split at ha
  · cases ha
    refine ⟨stable,⟨?_,?_,wf,?_,image.code,image.resolve,?_⟩⟩
    · intro k b get live
      change (if h.nextLoc = k then some _ else h.getBlock k) = some b at get
      split at get
      · cases get; exact inside
      · exact image.region _ _ get live
    · intro k b get live dyn i len fit
      change (if h.nextLoc = k then some _ else h.getBlock k) = some b at get
      split at get
      · cases get; exact PhysMem.subrange space fit
      · exact image.writable _ _ get live dyn _ _ fit
    · intro k b j val get live byte
      change (if h.nextLoc = k then some _ else h.getBlock k) = some b at get
      split at get
      · cases get
        change (List.replicate n (none : Option UInt8))[j]? = some (some val) at byte
        rw [List.getElem?_replicate] at byte
        split at byte <;> cases byte
      · exact image.bytes _ _ _ _ get live byte
    · intro id k hit
      obtain ⟨b,get,info⟩ := image.statics _ _ hit
      obtain ⟨c,hc,base,size,_⟩ := stable.kept _ _ get
      exact ⟨c,hc,by rwa [base,size]⟩
  · contradiction

def cellOffset (a : SeedSite) (al : Nat) :=
  (if a.layout.cells == 0 then a.layout.work else alignUp a.layout.work a.layout.align) +
    alignUp a.cursor.cells al

theorem sim_pushStack {ext n al cell lo hi st len ptr proof top top' frame mem aux}
    (b : BodyAt z prog q r s a
      (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) next)
    (budget : SufficientBudget prog ext lim choice r s a z)
    (link : StepLink prog q s a
      (.mem (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) u
      (addressCode len n ptr (.leaDisp .rax .rsp (.ofNat (cellOffset a al)))))
    (fst : SlotUpdate a.cursor out len [len]) (snd : SlotUpdate out aux ptr [ptr])
    (erase : SlotUpdate aux u proof []) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.pushStack n al cell lo hi st len ptr proof top top' frame mem)) := by
  obtain ⟨_,fit,addr,t,push,run,_⟩ := budget.push _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.expr
  let off := cellOffset a al
  change off + n ≤ a.fn.frameBytes at fit
  change choice.allocAddr = some (s.sp + off) at addr
  rw [RawMachine.memory,b.sim.program.width]
  refine ⟨t,push,?_⟩
  unfold RawMachine.push at push
  rw [addr] at push
  dsimp only [Option.getD] at push
  split at push
  · cases push; cases run
  · unfold RawMachine.allocate at push
    cases ha : r.heap.allocBlock .w64 (s.sp+off) n al true with
    | none => rw [ha] at push; cases push
    | some pair =>
      obtain ⟨l,g⟩ := pair
      rw [ha] at push
      cases push
      have inside : z.contains (s.sp+off) n :=
        ⟨Nat.le_trans budget.frame.1 (Nat.le_add_right _ _),
         by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left fit _) budget.frame.2⟩
      obtain ⟨stable,img⟩ := b.sim.heap.allocate ha inside (PhysMem.subrange budget.backing.2 fit)
      obtain ⟨_,eq,_,get⟩ := RawHeap.alloc_fresh ha
      let v := UInt64.ofNat (s.sp+off)
      let m := setSlot (setSlot s.mem len (UInt64.ofNat n)) ptr v
      have reg : RegAddr g l 0 v := ⟨_,get,rfl⟩
      have regs := stable.regs (m' := s.mem) b.regs rfl
      refine b.memory (used := r.stackUsed + rawPaddedStackBytes n al)
        (addr := max r.nextAddr (s.sp+off+n))
        (hw := (r.heap.nextLoc,rawPaddedStackBytes n al)::r.hwStack)
        link (exec_address len n ptr ?_) stable (img.spills m.privateSpills)
        (((regs.word fst (UInt64.ofNat n)).ptr snd reg).erase erase) ?_ rfl (fun _ _ => rfl)
      · intro t _ sp fetch
        have lea : addDisp (t.gprs.get .rsp).toNat (.ofNat (cellOffset a al)) = v := by
          change UInt64.ofNat (t.sp + off) = v
          rw [sp]
        rw [← lea]
        exact .next (by unfold stepPhys; rw [fetch]; rfl) (.refl _)
      · intro k charge hit
        rcases List.mem_cons.mp hit with pair | tail
        · have e := congrArg Prod.fst pair
          change k = r.heap.nextLoc at e
          rw [e,← eq]
          exact ⟨_,get,rfl,Nat.le_add_right _ _,by
            change s.sp+off+n ≤ _
            rw [Nat.add_assoc]; exact Nat.add_le_add_left fit _⟩
        · exact stable.cells b.cells k charge tail


/-! Packs transfer one scalar per occupied slot. Padding initializes a word,
whereas opening a witness adds no instruction. -/
inductive WordImage (h : RawHeap) : RawVal → UInt64 → Prop where
  | word (w : UInt64) : WordImage h (.word w) w
  | ptr {l off : Nat} {w : UInt64} : RegAddr h l off w → WordImage h (.ptr l off) w

theorem WordImage.unique {val} (a : WordImage h val v) (b : WordImage h val w) : v = w := by
  cases a <;> cases b
  · rfl
  · rename_i one two
    obtain ⟨_,ha,rfl⟩ := one
    obtain ⟨_,hb,rfl⟩ := two
    rw [ha] at hb
    cases hb
    rfl

theorem WordImage.read {val} (a : WordImage h val v) (regs : SeedRegs h env m out)
    (get : env.find? x = some val) : Read m x v := by
  have old := (regs _ _ get).2
  have first {w} (holds : Holds m (out.words x) [w]) : Read m x w := by
    unfold Out.words at holds
    cases e : out.rep x <;> rw [e] at holds <;> cases holds <;> assumption
  cases a with
  | word => exact first old
  | ptr addr =>
    obtain ⟨w,addr',holds⟩ := old
    rw [WordImage.unique (.ptr addr) (.ptr addr')]
    exact first holds

theorem WordImage.write {val} (a : WordImage h val v) (regs : SeedRegs h env m out)
    (slot : SlotUpdate out u d [d]) : SeedRegs h (env.insert d val) (setSlot m d v) u := by
  cases a with
  | word => exact regs.word slot _
  | ptr addr => exact regs.ptr slot addr

inductive WordSlots : Out → List VReg → Out → Prop where
  | nil {out : Out} : WordSlots out [] out
  | cons {out u : Out} {d : VReg} {t ds} : SlotUpdate out t d [d] → WordSlots t ds u → WordSlots out (d::ds) u

inductive WitnessSlots : Out → List VReg → Out → Prop where
  | nil {out : Out} : WitnessSlots out [] out
  | cons {out u : Out} {d : VReg} {t ds} : SlotUpdate out t d [] → WitnessSlots t ds u → WitnessSlots out (d::ds) u

def Binds (mm : RawMmioOracle) (rt : SoloRuntimeContract) (q : PhysProg) (m : PhysMem)
    (xs : List PhysInstr) (h : RawHeap) (env : RegEnv) (ds : List VReg) (vs : List RawVal)
    (u : Out) :=
  ∃ ps env', RawMachine.bindVals env ds vs = some env' ∧
    (∀ s : PhysState, s.mem = m → Executes mm rt q s xs {m with privateSpills := ps}) ∧
    SeedRegs h env' {m with privateSpills := ps} u


theorem Binds.prepend {ds vs val ys}
    (left : ∀ s : PhysState, s.mem = m → Executes mm rt q s xs (setSlot m d v))
    (right : Binds mm rt q (setSlot m d v) ys h (env.insert d val) ds vs u) :
    Binds mm rt q m (xs ++ ys) h env (d::ds) (val::vs) u := by
  obtain ⟨ps,env',eq,run,regs⟩ := right
  exact ⟨ps,env',eq,fun t e => (left t e).thenDo run,regs⟩

def padCode (ds : List VReg) : List PhysInstr :=
  ds.flatMap fun d => [.movImm .rax 0,.storePrivateSpill d .rax]

theorem WordSlots.pad {ds} (slots : WordSlots out ds u) (regs : SeedRegs h env m out) :
    Binds mm rt q m (padCode ds) h env ds (List.replicate ds.length (.word 0)) u := by
  induction slots generalizing env m with
  | nil => exact ⟨m.privateSpills,env,rfl,fun _ e => by rw [← e]; exact exec_nil,regs⟩
  | @cons _ _ d _ ds slot _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact Binds.prepend (xs := [.movImm .rax 0,.storePrivateSpill d .rax])
      (fun t e => by rw [← e]; exact exec_const 0 d) (ih (regs.word slot 0))

theorem WitnessSlots.erase {ds} (slots : WitnessSlots out ds u) (regs : SeedRegs h env m out) :
    Binds mm rt q m [] h env ds (List.replicate ds.length .zeroSlot) u := by
  induction slots generalizing env with
  | nil => exact ⟨m.privateSpills,env,rfl,fun _ e => by rw [← e]; exact exec_nil,regs⟩
  | cons slot _ ih =>
    rw [List.length_cons,List.replicate_succ]
    obtain ⟨ps,env',eq,run,reg⟩ := ih (regs.erase slot)
    exact ⟨ps,env',eq,run,reg⟩


variable {ds src : List VReg} {vs : List RawVal} {ws : List UInt64}

inductive WordImages (h : RawHeap) : List RawVal → List UInt64 → Prop where
  | nil : WordImages h [] []
  | cons {val w vs ws} : WordImage h val w → WordImages h vs ws → WordImages h (val::vs) (w::ws)

theorem read_many (regs : SeedRegs h env m out) (vals : src.mapM env.find? = some vs)
    (flat : ∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes) :
    ∃ ws, Holds m src ws ∧ WordImages h vs ws := by
  induction src generalizing vs with
  | nil => cases vals; exact ⟨[],.nil,.nil⟩
  | cons j js ih =>
    rw [Verify.mapM_cons] at vals
    cases hit : env.find? j <;> rw [hit] at vals
    · cases vals
    cases rest : js.mapM env.find? <;> rw [rest] at vals
    · cases vals
    cases vals
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp flat
    obtain ⟨ws,holds,imgs⟩ := ih rest tail
    rename_i value _
    have add {w} (img : WordImage h value w) :=
      And.intro (Holds.cons (img.read regs hit) holds) (WordImages.cons img imgs)
    cases value with
    | word w => exact ⟨_,add (.word w)⟩
    | ptr l off =>
      obtain ⟨w,addr,_⟩ := (regs _ _ hit).2
      exact ⟨w::ws,add (.ptr addr)⟩
    | zeroSlot => exact False.elim (head.1 rfl)
    | vec => exact False.elim (head.2 _ _ rfl)

theorem WordSlots.copy {tail ys extras aux}
    (slots : WordSlots out ds u) (regs : SeedRegs h env m out)
    (reads : Holds m src ws) (imgs : WordImages h vs ws)
    (arity : src.length = ds.length) (fresh : ∀ d ∈ ds, d ∉ src)
    (after : ∀ env m, SeedRegs h env m u → Binds mm rt q m ys h env tail extras aux) :
    Binds mm rt q m (copies src ds ++ ys) h env (ds ++ tail) (vs ++ extras) aux := by
  induction slots generalizing m env src ws vs with
  | nil =>
    cases reads with
    | nil => cases imgs; exact after _ _ regs
    | cons => cases arity
  | @cons _ _ d _ ds slot _ ih =>
    cases reads with
    | nil => cases arity
    | @cons x src w ws read rest =>
      cases imgs with
      | cons img imgs =>
        have ne := fresh d (.head _)
        have tailFresh := fun j (hit : j ∈ ds) => ((not_or.mp ∘ mt List.mem_cons.mpr) (fresh j (.tail _ hit))).2
        have keep := rest.write ((not_or.mp ∘ mt List.mem_cons.mpr) ne).2 (encodeLE .u64 w)
        have next := ih (img.write regs slot) keep imgs (Nat.succ.inj arity) tailFresh after
        exact Binds.prepend (xs := copyCode x d)
          (fun t e => by rw [← e]; exact exec_copy (by rw [e]; exact read) d) next

theorem sim_openPack {pid pools pv binders tok zs caps aux}
    (vals : RawMachine.values r (src.take ds.length) = some vs)
    (flat : ∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes)
    (arity : ds.length ≤ src.length) (fresh : ∀ d ∈ ds, d ∉ src.take ds.length)
    (b : BodyAt z prog q r s a (.mem (.openPack pid pools pv binders src tok ds zs caps)) next)
    (link : StepLink prog q s a (.mem (.openPack pid pools pv binders src tok ds zs caps)) u
      (copies (src.take ds.length) ds))
    (slots : WordSlots a.cursor ds aux) (zero : WitnessSlots aux zs u) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.openPack pid pools pv binders src tok ds zs caps)) := by
  obtain ⟨_,read,img⟩ := read_many b.regs vals flat
  obtain ⟨ps,env,eq,ex,regs⟩ := slots.copy (mm := mm) (rt := rt) (q := q) b.regs read img
    (by rw [List.length_take,Nat.min_eq_left arity]) fresh (fun _ _ rs => zero.erase rs)
  rw [List.append_nil] at ex
  refine ⟨_,?_,b.silent link (ex s rfl) regs⟩
  rw [RawMachine.memory,RawMachine.unpack,vals]
  dsimp only [bind,Option.bind,RawMachine.bind]
  rw [eq]
  rfl


private theorem bind_tag {tag val} {env' : RegEnv}
    (free : tag ∉ ds) (eq : RawMachine.bindVals env ds vs = some env') :
    RawMachine.bindVals (env.insert tag val) ds vs = some (env'.insert tag val) := by
  induction ds generalizing env vs with
  | nil => cases vs <;> cases eq; rfl
  | cons d ds ih =>
    cases vs with
    | nil => cases eq
    | cons v vs =>
      rw [List.mem_cons,not_or] at free
      rw [RawMachine.bindVals,SortedMap.insert_insert_comm _ free.1]
      exact ih free.2 eq

def packCode (tag : Option VReg) (arm : Nat) (src ds : List VReg) : List PhysInstr :=
  (match tag with
    | none => []
    | some t => [PhysInstr.movImm .rax (UInt64.ofNat arm),.storePrivateSpill t .rax]) ++
    (copies src (ds.take src.length) ++ padCode (ds.drop src.length))

def TagSlot (out u : Out) (src ds : List VReg) : Option VReg → Prop
  | none => u = out
  | some t => SlotUpdate out u t [t] ∧ t ∉ src ∧ t ∉ ds

private theorem images_length (img : WordImages h vs ws) : vs.length = ws.length := by
  induction img <;> simp_all only [List.length_cons,List.length_nil]

private theorem holds_length (rd : Holds m src ws) : src.length = ws.length := by
  induction rd <;> simp_all only [List.length_cons,List.length_nil]

theorem sim_mkPack {pid pools arm pv wit tag tok zs caps aux pd env'}
    (get : prog.packs.lookup? pid = some pd)
    (size : ds.length = pd.slotCount) (arity : src.length ≤ ds.length)
    (vals : RawMachine.values r src = some vs)
    (binds : RawMachine.bindVals r.regs ds (vs ++ List.replicate (ds.length-vs.length) (.word 0))
      = some env')
    (flat : ∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes)
    (fresh : ∀ d ∈ ds.take src.length, d ∉ src)
    (b : BodyAt z prog q r s a (.mem (.mkPack pid pools arm pv wit tag ds tok src zs caps)) next)
    (link : StepLink prog q s a (.mem (.mkPack pid pools arm pv wit tag ds tok src zs caps)) u
      (packCode tag arm src ds))
    (tagged : TagSlot a.cursor out src ds tag)
    (slots : WordSlots out (ds.take src.length) aux)
    (pad : WordSlots aux (ds.drop src.length) u) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.mkPack pid pools arm pv wit tag ds tok src zs caps)) := by
  obtain ⟨ws,read,img⟩ := read_many b.regs vals flat
  have count : vs.length = src.length := (images_length img).trans (holds_length read).symm
  have test : (ds.length == pd.slotCount && decide (src.length ≤ pd.slotCount)) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr size,decide_eq_true (size ▸ arity)⟩
  rw [RawMachine.memory,get]
  dsimp only [bind,Option.bind]
  rw [test,vals]
  dsimp only [guard,bind,Option.bind,RawMachine.bind]
  rw [binds]
  have copy {env m} (rs : SeedRegs r.heap env m out) (rd : Holds m src ws) := slots.copy
    (mm := mm) (q := q) (rt := rt) rs rd img
    (by rw [List.length_take,Nat.min_eq_left arity]) fresh (fun _ _ regs => pad.pad regs)
  cases tag with
  | none =>
    change out = a.cursor at tagged
    subst out
    obtain ⟨ps,e,eq,ex,regs⟩ := copy b.regs read
    rw [List.take_append_drop,List.length_drop,← count] at eq
    rw [binds] at eq
    cases eq
    exact ⟨_,rfl,b.silent link (ex s rfl) regs⟩
  | some t =>
    obtain ⟨slot,ns,nd⟩ := tagged
    let val := UInt64.ofNat arm
    obtain ⟨ps,e,eq,ex,regs⟩ := copy (b.regs.word slot val) (read.write ns _)
    rw [List.take_append_drop,List.length_drop,← count] at eq
    rw [bind_tag nd binds] at eq
    cases eq
    exact ⟨_,rfl,b.silent link ((exec_const val t).thenDo ex) regs⟩


/-! Shared byte ranges. Splitting a range is independent of the widths
subsequently used to read its two parts. -/

variable {bs cs : List UInt8} {base off n : Nat}

def BytesAt (m : PhysMem) (base : Nat) (bs : List UInt8) :=
  ∀ i v, bs[i]? = some v → PhysMem.getByte m.sharedBytes (base+i) = some v

theorem BytesAt.read (atB : BytesAt m base bs) :
    PhysMem.readBytes m.sharedBytes base bs.length = some bs := by
  induction bs generalizing base with
  | nil => rfl
  | cons v vs ih =>
    have tail : BytesAt m (base+1) vs := by
      intro i w get
      rw [Nat.add_right_comm]
      exact atB (i+1) _ get
    rw [List.length_cons,PhysMem.readBytes,show PhysMem.getByte m.sharedBytes base = some v from atB 0 v rfl,ih tail]
    rfl

theorem BytesAt.split (atB : BytesAt m base (bs ++ cs)) :
    BytesAt m base bs ∧ BytesAt m (base+bs.length) cs := by
  constructor
  · intro j v hit
    exact atB _ _ (by rw [List.getElem?_append_left (by obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit; exact lt),hit])
  · intro j v hit
    rw [Nat.add_assoc]
    exact atB _ _ (by rw [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,hit])

theorem BytesAt.written (m : PhysMem) (base : Nat) (bs : List UInt8) :
    BytesAt (m.writeSharedBytes base bs) base bs := by
  induction bs generalizing m base with
  | nil => intro i v hit; cases i <;> cases hit
  | cons y ys ih =>
    intro i v hit
    cases i with
    | zero =>
      cases hit
      exact (PhysMem.writeBytes_outside _ _ _ _ (.inl (Nat.lt_succ_self base))).trans
        (PhysMem.getByte_setByte_same _ _ _)
    | succ i =>
      rw [Nat.succ_eq_add_one,← Nat.add_assoc,Nat.add_right_comm]
      exact ih {m with sharedBytes := PhysMem.setByte m.sharedBytes base y} (base+1) _ _ hit

theorem write_append (m : PhysMem) (base : Nat) (bs cs : List UInt8) :
    m.writeSharedBytes base (bs ++ cs) =
      (m.writeSharedBytes base bs).writeSharedBytes (base+bs.length) cs := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih {m with sharedBytes := PhysMem.setByte m.sharedBytes base b} (base+1)

def ClearOf (callers : List PhysCaller) (base n : Nat) :=
  ∀ c ∈ callers, c.sp + 8 ≤ base ∨ base + n ≤ c.sp

theorem ClearOf.saved {callers} (no : ClearOf callers base bs.length) (m : PhysMem) :
    SavedWords callers m (m.writeSharedBytes base bs) := by
  have aux (a n : Nat) (apart : a + n ≤ base ∨ base + bs.length ≤ a) :
      PhysMem.readBytes (m.writeSharedBytes base bs).sharedBytes a n =
        PhysMem.readBytes m.sharedBytes a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have here := apart.imp_left (fun le => Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) le)
      have rest := apart.imp (fun le => (show a+1+n ≤ base by rw [Nat.add_right_comm]; exact le)) Nat.le_succ_of_le
      rw [PhysMem.readBytes,PhysMem.readBytes,ih _ rest]
      exact congrArg (fun x => x.bind fun b =>
        (PhysMem.readBytes m.sharedBytes (a+1) n).bind fun ys => some (b :: ys))
        (PhysMem.writeBytes_outside _ _ _ _ here)
  intro c mem
  unfold PhysMem.read
  rw [IntWidth.byteWidth,aux c.sp _ (no c mem)]

private theorem heapIndex {α} (xs : List α) (j : Nat) : listGet xs j = xs[j]? :=
  ViewHeap.atIndex xs j

theorem SeedHeap.read {l b} (image : SeedHeap h m z) (get : h.getBlock l = some b)
    (read : h.readBytes l off bs.length = some bs) :
    BytesAt m (b.baseAddr+off) bs ∧ b.baseAddr+off+bs.length ≤ 2^64 := by
  have good : b.alive = true ∧ off+bs.length ≤ b.size ∧ b.bytes.length = b.size := by
    unfold RawHeap.readBytes at read
    rw [get] at read
    dsimp only at read
    split at read
    · assumption
    · contradiction
  constructor
  · intro i v hit
    rw [Nat.add_assoc]
    apply image.bytes _ _ _ _ get good.1
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    have eq := ViewHeap.raw_at get read (Nat.le_add_right off i) (Nat.add_lt_add_left lt off)
    rw [heapIndex b.bytes _,Nat.add_sub_cancel_left,heapIndex bs _,hit] at eq
    exact eq
  · have bound := (Verify.block_geometry image.wellFormed get).2.2.1
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left good.2.1 _) (Nat.le_of_lt bound)


private theorem separate {l k a b} (wf : h.wellFormed .w64 = true)
    (ga : h.getBlock l = some a) (gb : h.getBlock k = some b)
    (la : a.alive = true) (lb : b.alive = true) (ne : k ≠ l) :
    a.baseAddr+a.size ≤ b.baseAddr ∨ b.baseAddr+b.size ≤ a.baseAddr := by
  obtain ⟨xs,n,ss,cs⟩ := h
  induction xs with
  | nil => cases ga
  | cons c xs ih =>
    obtain ⟨_,_,_,_,sep,tail⟩ := (ViewHeap.valid_cons).mp wf
    change (if c.loc = l then some c else (RawHeap.mk xs n ss cs).getBlock l) = _ at ga
    change (if c.loc = k then some c else (RawHeap.mk xs n ss cs).getBlock k) = _ at gb
    have apart (d) (mem : d ∈ xs) (hc : c.alive = true) (hd : d.alive = true) :
        d.baseAddr+d.size ≤ c.baseAddr ∨ c.baseAddr+c.size ≤ d.baseAddr := by
      have ok : (!d.alive || !c.alive || d.baseAddr+d.size ≤ c.baseAddr ||
          c.baseAddr+c.size ≤ d.baseAddr) = true := (Bool.and_eq_true_iff.mp (sep d mem)).2
      simp only [hc,hd,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_iff] at ok
      exact ok
    split at ga
    · rename_i eq
      rw [ite_eq_right (fun e => ne (e.symm.trans eq))] at gb
      cases ga
      exact (apart b (ViewHeap.located gb).2 la lb).symm
    split at gb
    · cases gb; exact apart a (ViewHeap.located ga).2 lb la
    · exact ih tail ga gb

theorem SeedHeap.write {l a} (image : SeedHeap h m z) (get : h.getBlock l = some a)
    (write : h.writeBytes l off bs = some g) :
    StableBlocks h g ∧ m.writable (a.baseAddr+off) bs.length = true ∧
      SeedHeap g (m.writeSharedBytes (a.baseAddr+off) bs) z := by
  obtain ⟨old,new,go,⟨_,atKey,other,wf,_⟩,dyn,_,_,_,_,_,inside,outside⟩ := ViewHeap.written write
  rw [get] at go
  cases go
  unfold RawHeap.writeBytes at write
  rw [get] at write
  dsimp only at write
  split at write
  · rename_i good
    cases write
    have loc := RawHeap.loc_of_find get
    have eq := RawHeap.find_replace get {a with bytes := RawHeap.patch a.bytes off bs} loc
    cases Option.some.inj (atKey.symm.trans eq)
    have stable : StableBlocks h {h with blocks := RawHeap.replace {a with bytes := RawHeap.patch a.bytes off bs} h.blocks} := by
      refine ⟨rfl,?_⟩
      intro k b hit
      cases Nat.decEq k l with
      | isTrue e =>
        subst k
        rw [get] at hit
        cases hit
        exact ⟨_,eq,rfl,rfl,rfl⟩
      | isFalse e => exact ⟨_,(other k e).trans hit,rfl,rfl,rfl⟩
    refine ⟨stable,image.writable _ _ get good.1 dyn _ _ good.2.2.1,
      ⟨?_,?_,wf image.wellFormed,?_,image.code,image.resolve,?_⟩⟩
    · intro k b hit live
      cases Nat.decEq k l with
      | isTrue e =>
        subst k
        cases Option.some.inj (hit.symm.trans eq)
        exact image.region l a get live
      | isFalse e => exact image.region _ _ ((other k e).symm.trans hit) live
    · intro k b hit live nd
      cases Nat.decEq k l with
      | isTrue e =>
        subst k
        cases Option.some.inj (hit.symm.trans eq)
        exact image.writable l a get live nd
      | isFalse e => exact image.writable _ _ ((other k e).symm.trans hit) live nd
    · intro k b i v hit live byte
      cases Nat.decEq k l with
      | isTrue e =>
        subst k
        cases Option.some.inj (hit.symm.trans eq)
        by_cases cover : off ≤ i ∧ i < off+bs.length
        · have atI := inside i cover.1 cover.2
          rw [heapIndex,byte,heapIndex] at atI
          have out := BytesAt.written m (a.baseAddr+off) bs _ _ (Option.some.inj atI.symm)
          rw [Nat.add_assoc,Nat.add_sub_of_le cover.1] at out
          exact out
        · have atI := outside i cover
          rw [heapIndex,byte,heapIndex] at atI
          refine (PhysMem.writeBytes_outside _ _ _ _ ?_).trans (image.bytes l a i v get live atI.symm)
          cases Nat.decLe off i with
          | isTrue le =>
            rw [Nat.add_assoc]
            exact .inr (Nat.add_le_add_left (Nat.le_of_not_lt (fun lt => cover ⟨le,lt⟩)) _)
          | isFalse lt => exact .inl (Nat.add_lt_add_left (Nat.lt_of_not_ge lt) _)
      | isFalse ne =>
        have old := (other k ne).symm.trans hit
        refine (PhysMem.writeBytes_outside _ _ _ _ ?_).trans (image.bytes _ _ _ _ old live byte)
        rcases separate image.wellFormed get old good.1 live ne with left | right
        · rw [Nat.add_assoc]
          exact .inr (Nat.le_trans (Nat.add_le_add_left good.2.2.1 _)
            (Nat.le_trans left (Nat.le_add_right _ _)))
        · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp byte
          rw [block_size image.wellFormed old] at lt
          exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _)
            (Nat.le_trans right (Nat.le_add_right _ _)))
    · intro id k hit
      obtain ⟨b,hb,info⟩ := image.statics _ _ hit
      obtain ⟨c,hc,base,size,_⟩ := stable.kept _ _ hb
      exact ⟨c,hc,by rwa [base,size]⟩
  · contradiction


/-! A run of fixed-width moves is shared by scalar transfers, pack transfers
and vector staging. The address register survives the entire run. -/

variable {reg : X86Reg} {width : IntWidth}

theorem step_storeMem {src : X86Reg} (fetch : q.fetch s.pc = some
    (.storeMem width reg (.ofNat off) src)) (addr : s.gprs.get reg = UInt64.ofNat base)
    (val : s.gprs.get src = v) (space : s.mem.writable (base+off) width.byteWidth = true) :
    PhysExec q mm rt s (.running {s.advance with
      mem := s.mem.writeSharedBytes (base+off) (encodeLE width v)}) := by
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp space).1
  have eq : s.addr reg (.ofNat off) = base+off := by
    rw [PhysState.addr,addr,addDisp,ofNat_add,uint64_toNat_ofNat_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right width.byteWidth_pos) bound)]
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [fetch]
  change ((s.mem.store (s.addr reg (.ofNat off)) width (s.gprs.get src)).bind fun m =>
    some (PhysStep.next {s.advance with mem := m})) = _
  rw [eq,val,PhysMem.store,PhysMem.storeBytes,encodeLE_length,space]
  rfl

theorem step_loadMem {dst : X86Reg} (fetch : q.fetch s.pc = some
    (.loadMem width dst reg (.ofNat off))) (addr : s.gprs.get reg = UInt64.ofNat base)
    (atB : BytesAt s.mem (base+off) (encodeLE width v))
    (bound : base+off+width.byteWidth ≤ 2^64) :
    PhysExec q mm rt s (.running (s.advance.setGpr dst (width.trunc64 v))) := by
  have eq : s.addr reg (.ofNat off) = base+off := by
    rw [PhysState.addr,addr,addDisp,ofNat_add,uint64_toNat_ofNat_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right width.byteWidth_pos) bound)]
  have read := atB.read
  rw [encodeLE_length] at read
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [fetch]
  change (((guard (s.addr reg (.ofNat off) + width.byteWidth ≤ 2^64) : Option Unit).bind
    fun _ => s.mem.read (s.addr reg (.ofNat off)) width).bind fun x =>
      some (PhysStep.next (s.advance.setGpr dst x))) = _
  rw [eq,show (guard (base+off+width.byteWidth ≤ 2^64) : Option Unit) = some ()
    from ite_eq_left bound,PhysMem.read,read]
  dsimp only [bind,Option.bind]
  rw [decodeLE_encodeLE]

def moveCode (store : Bool) (reg : X86Reg) (width : IntWidth) :
    Nat → List Nat → List PhysInstr
  | _, [] => []
  | off, x::xs =>
    (if store then [.loadPrivateSpill x .rax,.storeMem width reg (.ofNat off) .rax]
     else [.loadMem width .rax reg (.ofNat off),.storePrivateSpill x .rax]) ++
    moveCode store reg width (off+width.byteWidth) xs

theorem putWords_spills (m : PhysMem) (ds ws) :
    putWords m ds ws = {m with privateSpills := (putWords m ds ws).privateSpills} := by
  induction ds generalizing m ws with
  | nil => rfl
  | cons d ds ih => cases ws with
    | nil => rfl
    | cons v ws => exact ih (setSlot m d v) ws

theorem putWords_other {j} (ne : j ∉ ds) (m : PhysMem) (ws) :
    (putWords m ds ws).readPrivateSpill j = m.readPrivateSpill j := by
  induction ds generalizing m ws with
  | nil => rfl
  | cons d ds ih =>
    rw [List.mem_cons,not_or] at ne
    cases ws with
    | nil => rfl
    | cons w ws => exact (ih ne.2 (setSlot m d w) ws).trans (spill_other m ne.1 _)

private theorem reg_rax (s : PhysState) (v) (ne : reg ≠ .rax) :
    (s.advance.setGpr .rax v).gprs.get reg = s.gprs.get reg :=
  GprFile.get_set_ne _ _ _ _ ne

theorem writeRun_keep (regOk : reg ≠ .rax) (addr : s.gprs.get reg = UInt64.ofNat base)
    (rd : Holds s.mem src ws)
    (space : s.mem.writable (base+off) (ws.flatMap (encodeLE width)).length = true) :
    AtCode q s (moveCode true reg width off src) → ∃ t,
      Fragment mm rt q s t (moveCode true reg width off src).length
        (s.mem.writeSharedBytes (base+off) (ws.flatMap (encodeLE width))) [] ∧
      t.gprs.get .r10 = s.gprs.get .r10 := by
  induction src generalizing s ws off with
  | nil => cases rd; exact fun _ => ⟨s,⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | cons j js ih =>
    cases rd with
    | @cons _ _ w ws first rest =>
      rw [List.flatMap_cons,List.length_append,encodeLE_length] at space
      rw [List.flatMap_cons,write_append,encodeLE_length,Nat.add_assoc]
      let t := s.advance.setGpr .rax w
      let u := {t.advance with mem := s.mem.writeSharedBytes (base+off) (encodeLE width w)}
      have here := PhysMem.subrange (i := 0) space
        (show 0 + width.byteWidth ≤ _ by rw [Nat.zero_add]; exact Nat.le_add_right _ _)
      have next := PhysMem.subrange space (Nat.le_refl _)
      rw [Nat.add_assoc] at next
      have tail : Holds u.mem js ws := by
        clear ih space next
        induction rest with
        | nil => exact .nil
        | cons get _ acc => exact .cons get acc
      intro code
      rw [moveCode] at code
      have mid := code.left.tail (t := t) rfl
      have wr : PhysExec q mm rt t (.running u) := step_storeMem mid.head
        ((reg_rax s w regOk).trans addr) rfl here
      obtain ⟨z,f,keep⟩ := ih (s := u) ((reg_rax s w regOk).trans addr) tail next (code.right rfl)
      refine ⟨z,⟨(step_loadPrivateSpill code.left.head first).trans (wr.trans f.run),
        ?_,f.sp,f.bp,f.callers,f.mem,f.trace⟩,keep⟩
      rw [f.pc,moveCode,List.length_append]
      exact congrArg (Prod.mk s.pc.1) (Nat.add_assoc s.pc.2 2 _)

theorem exec_readRun (regOk : reg ≠ .rax) (addr : s.gprs.get reg = UInt64.ofNat base)
    (rd : BytesAt s.mem (base+off) (ws.flatMap (encodeLE width)))
    (bound : base+off+(ws.flatMap (encodeLE width)).length ≤ 2^64)
    (len : ds.length = ws.length) (trunc : ∀ w ∈ ws, width.trunc64 w = w) :
    Executes mm rt q s (moveCode false reg width off ds) (putWords s.mem ds ws) := by
  induction ds generalizing s ws off with
  | nil => cases ws <;> cases len; exact exec_nil
  | cons j js ih =>
    cases ws with
    | nil => cases len
    | cons w ws =>
      rw [List.flatMap_cons] at rd
      rw [List.flatMap_cons,List.length_append,encodeLE_length,← Nat.add_assoc] at bound
      obtain ⟨first,rest⟩ := rd.split
      rw [encodeLE_length,Nat.add_assoc] at rest
      have here := Nat.le_trans (Nat.le_add_right _ _) bound
      rw [Nat.add_assoc base off] at bound
      let t := s.advance.setGpr .rax w
      let u := t.putSlot j .rax
      intro code
      rw [moveCode] at code
      have load := step_loadMem (mm := mm) (rt := rt) code.left.head addr first here
      rw [trunc w (.head _)] at load
      obtain ⟨z,f⟩ := ih (s := u) ((reg_rax s w regOk).trans addr)
        (fun i v hit => rest i v hit) bound (Nat.succ.inj len)
        (List.forall_mem_cons.mp trunc).2 (code.right rfl)
      refine ⟨z,load.trans ((step_storePrivateSpill (code.left.tail (t := t) rfl).head).trans
        f.run),?_,f.sp,f.bp,f.callers,f.mem,f.trace⟩
      rw [f.pc,moveCode,List.length_append]
      exact congrArg (Prod.mk s.pc.1) (Nat.add_assoc s.pc.2 2 _)


def tagCode (x arm off : Nat) (k : IntWidth) : List PhysInstr :=
  [.loadPrivateSpill x .r10,.movImm .rax (UInt64.ofNat arm),.storeMem k .r10 (.ofNat off) .rax]

inductive TagLayout (x arm : Nat) : DiscSpec → List PhysInstr → Prop where
  | unit : TagLayout x arm .unit []
  | skip {j} : arm ≠ 0 → TagLayout x arm (.nicheZero j) []
  | zero {j} : arm = 0 → TagLayout x arm (.nicheZero j) (tagCode x arm j .u64)
  | tag {j k} : arm < 2^64 → TagLayout x arm (.tag j k) (tagCode x arm j k)

theorem BodyAt.tag {l block arm j k}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (tagCode x arm j k))
    (same : ∀ v, u.words v = a.cursor.words v) (grows : a.cursor.nextSlot ≤ u.nextSlot)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (write : r.heap.writeBytes l (off+j) (encodeBytesNat k.byteWidth arm) = some g)
    (clear : ClearOf s.callers (block.baseAddr+(off+j)) k.byteWidth)
    (bound : arm < 2^64) :
    SimNext z prog q mm rt s {r with heap := g} next := by
  obtain ⟨stable,space,img⟩ := b.sim.heap.write get write
  have regs : SeedRegs r.heap r.regs s.mem u := by
    intro v val hit
    dsimp only
    rw [same]
    have old := b.regs _ _ hit
    exact ⟨fun _ h => Nat.lt_of_lt_of_le (old.1 _ h) grows,old.2⟩
  refine b.memory link ?_ stable img (stable.regs regs rfl) (stable.cells b.cells) rfl
    (ClearOf.saved (by rw [encodeBytesNat_length]; exact clear) _)
  rw [encodeBytesNat_length,← Nat.add_assoc] at space
  rw [← Nat.add_assoc,show encodeBytesNat k.byteWidth arm = encodeLE k (UInt64.ofNat arm) by
    unfold encodeLE encodeWidth; rw [uint64_toNat_ofNat_lt bound]]
  intro code
  unfold tagCode at code
  let t := s.advance.setGpr .r10 (UInt64.ofNat (block.baseAddr+off))
  let v := UInt64.ofNat arm
  let u := t.advance.setGpr .rax v
  have mid := code.tail (t := t) rfl
  have last := mid.tail (t := u) rfl
  have wr := step_storeMem (mm := mm) (rt := rt) last.head
    (base := block.baseAddr+off) rfl (v := v) rfl space
  exact ⟨_,(step_loadPrivateSpill code.head (read_ptr b.regs ptr get)).trans
    ((step_movImm mid.head).trans wr),rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem natNe {n : Nat} (ne : n ≠ 0) : (n == 0) = false := by
  cases h : n == 0 with
  | false => rfl
  | true => exact False.elim (ne (Nat.beq_eq.mp h))

theorem sim_putTag {tid arm one cap cap' cl}
    (getCl : prog.schema.lookup? tid = some cl)
    (b : BodyAt z prog q r s a (.mem (.putTag tid arm x one cap cap')) next)
    (link : StepLink prog q s a (.mem (.putTag tid arm x one cap cap')) u xs)
    (layout : TagLayout x arm cl.disc xs)
    (same : ∀ v, u.words v = a.cursor.words v) (grows : a.cursor.nextSlot ≤ u.nextSlot)
    (target : ∀ j n, Verify.discRange .w64 cl.disc arm = (j,n) → n ≠ 0 →
      ∃ l off block g, RawMachine.ptr r x = some (l,off) ∧ r.heap.getBlock l = some block ∧
        r.heap.writeBytes l (off+j) (encodeBytesNat n arm) = some g ∧
        ClearOf s.callers (block.baseAddr+(off+j)) n) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.putTag tid arm x one cap cap')) := by
  rw [RawMachine.memory,getCl,b.sim.program.width]
  dsimp only [bind,Option.bind]
  have idle (nil : xs = []) : SimNext z prog q mm rt s r next := by
    subst xs
    apply b.silent (ps := s.mem.privateSpills) link exec_nil
    intro v val hit
    dsimp only
    rw [same]
    have old := b.regs _ _ hit
    exact ⟨fun _ h => Nat.lt_of_lt_of_le (old.1 _ h) grows,old.2⟩
  have go (j k) (eq : Verify.discRange .w64 cl.disc arm = (j,IntWidth.byteWidth k))
      (ins : xs = tagCode x arm j k) (lt : arm < 2^64) :
      ∃ l off g, RawMachine.ptr r x = some (l,off) ∧
        r.heap.writeBytes l (off+j) (encodeBytesNat k.byteWidth arm) = some g ∧
        SimNext z prog q mm rt s {r with heap := g} next := by
    subst xs
    obtain ⟨_,_,_,_,ptr,hb,write,no⟩ := target _ _ eq (Nat.ne_of_gt k.byteWidth_pos)
    exact ⟨_,_,_,ptr,write,b.tag link same grows ptr hb write no lt⟩
  generalize disc : cl.disc = disc' at *
  cases layout with
  | unit => exact ⟨_,rfl,idle rfl⟩
  | skip ne =>
    rw [Verify.discRange,natNe ne]
    exact ⟨_,rfl,idle rfl⟩
  | @zero j eq =>
    subst arm
    obtain ⟨l,off,_,ptr,write,done⟩ := go j .u64 rfl rfl (by decide)
    refine ⟨_,?_,done⟩
    rw [ptr]
    change ((r.heap.writeBytes l (off+j) (encodeBytesNat IntWidth.u64.byteWidth 0)).bind
      fun h => some {r with heap := h}) = _
    rw [write]
    rfl
  | @tag j k lt =>
    obtain ⟨_,_,_,ptr,write,done⟩ := go j k rfl rfl lt
    refine ⟨_,?_,done⟩
    rw [Verify.discRange,ptr]
    dsimp only
    rw [natNe (Nat.ne_of_gt k.byteWidth_pos),write]
    rfl


theorem WordSlots.bind {env'} (slots : WordSlots out ds u) (regs : SeedRegs h env m out)
    (imgs : WordImages h vs ws) (binds : RawMachine.bindVals env ds vs = some env') :
    SeedRegs h env' (putWords m ds ws) u ∧ ds.length = ws.length := by
  induction slots generalizing env vs ws m with
  | nil =>
    cases imgs with
    | nil => cases binds; exact ⟨regs,rfl⟩
    | cons => cases binds
  | cons slot _ ih =>
    cases imgs with
    | nil => cases binds
    | cons img rest =>
      obtain ⟨rs,len⟩ := ih (img.write regs slot) rest binds
      exact ⟨rs,congrArg Nat.succ len⟩

theorem WordImages.holds (imgs : WordImages h vs ws) (regs : SeedRegs h env m out)
    (get : src.mapM env.find? = some vs) : Holds m src ws := by
  induction imgs generalizing src with
  | nil =>
    cases src with
    | nil => exact .nil
    | cons x xs =>
      rw [Verify.mapM_cons] at get
      cases hit : env.find? x <;> rw [hit] at get
      · cases get
      cases rest : xs.mapM env.find? <;> rw [rest] at get <;> cases get
  | cons img _ ih =>
    cases src with
    | nil => cases get
    | cons x xs =>
      rw [Verify.mapM_cons] at get
      cases hit : env.find? x <;> rw [hit] at get
      · cases get
      cases rest : xs.mapM env.find? <;> rw [rest] at get <;> cases get
      exact .cons (img.read regs hit) (ih rest)

theorem exec_pointer {ys} (rd : Read s.mem x (UInt64.ofNat base))
    (tail : ∀ t : PhysState, t.mem = s.mem → t.sp = s.sp →
      t.gprs.get .r10 = UInt64.ofNat base → Executes mm rt q t ys m) :
    Executes mm rt q s (.loadPrivateSpill x .r10 :: ys) m := by
  intro code
  let t := s.advance.setGpr .r10 (UInt64.ofNat base)
  obtain ⟨u,f⟩ := tail t rfl rfl rfl (code.tail rfl)
  refine ⟨u,(step_loadPrivateSpill code.head rd).trans f.run,?_,f.sp,f.bp,f.callers,f.mem,f.trace⟩
  rw [f.pc]
  exact congrArg (Prod.mk s.pc.1) (Nat.add_right_comm _ 1 _)

def transferCode (store : Bool) (x : VReg) (width : IntWidth) (ds : List VReg) :=
  PhysInstr.loadPrivateSpill x .r10 :: moveCode store .r10 width 0 ds

theorem BodyAt.loadWords {l block env'}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (transferCode false x width ds))
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (read : r.heap.readBytes l off bs.length = some bs)
    (img : WordImages r.heap vs ws) (enc : ws.flatMap (encodeLE width) = bs)
    (trunc : ∀ w ∈ ws, width.trunc64 w = w)
    (slots : WordSlots a.cursor ds u)
    (binds : RawMachine.bindVals r.regs ds vs = some env') :
    SimNext z prog q mm rt s {r with regs := env'} next := by
  subst bs
  obtain ⟨regs,len⟩ := slots.bind b.regs img binds
  obtain ⟨bytes,bound⟩ := b.sim.heap.read get read
  have e := putWords_spills s.mem ds ws
  rw [e] at regs
  refine b.silent link ?_ regs
  rw [← e]
  apply exec_pointer (read_ptr b.regs ptr get)
  intro t eq _ addr
  rw [← eq]
  exact exec_readRun (by decide) addr (off := 0) (by rw [eq]; exact bytes) bound len trunc

theorem SeedRegs.relayout (regs : SeedRegs h env m out)
    (same : ∀ j, u.words j = out.words j) (grows : out.nextSlot ≤ u.nextSlot) :
    SeedRegs h env m u := by
  intro j val hit
  dsimp only
  rw [same]
  have old := regs _ _ hit
  exact ⟨fun _ h => Nat.lt_of_lt_of_le (old.1 _ h) grows,old.2⟩

theorem BodyAt.storeWords {l block}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (transferCode true x width src))
    (same : ∀ j, u.words j = a.cursor.words j) (grows : a.cursor.nextSlot ≤ u.nextSlot)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (vals : RawMachine.values r src = some vs)
    (img : WordImages r.heap vs ws) (enc : ws.flatMap (encodeLE width) = bs)
    (write : r.heap.writeBytes l off bs = some g)
    (clear : ClearOf s.callers (block.baseAddr+off) bs.length) :
    SimNext z prog q mm rt s {r with heap := g} next := by
  subst bs
  obtain ⟨stable,space,image⟩ := b.sim.heap.write get write
  refine b.memory link ?_ stable image (stable.regs (b.regs.relayout same grows) rfl) (stable.cells b.cells)
    rfl (clear.saved _)
  apply exec_pointer (read_ptr b.regs ptr get)
  intro t eq _ addr
  rw [← eq]
  intro code
  obtain ⟨t,f,_⟩ := writeRun_keep (mm := mm) (rt := rt) (by decide : X86Reg.r10 ≠ .rax) addr
    (off := 0) (width := width) (src := src) (ws := ws)
    (by rw [eq]; exact img.holds b.regs vals) (by rw [eq]; exact space) code
  exact ⟨t,f⟩


variable {sh : SimdShape} {lanes : List UInt64}

theorem laneBytes (sh : SimdShape) (lanes : List UInt64) :
    lanes.flatMap (encodeLE sh.lane) = encodeSimdBytes sh lanes := by
  induction lanes with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,encodeSimdBytes,ih]

theorem wordChunks {n : Nat} (len : bs.length = n*8) :
    ∃ ws : List UInt64, ws.length = n ∧ ws.flatMap (encodeLE .u64) = bs := by
  induction n generalizing bs with
  | zero =>
    rw [Nat.zero_mul] at len
    cases bs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => cases len
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have le : 8 ≤ bs.length := by rw [len]; exact Nat.le_add_left _ _
    have head := List.length_take_of_le le
    have dec : decodeLE .u64 (bs.take 8) = some (UInt64.ofNat (decodeBytesNat (bs.take 8))) := by
      unfold decodeLE decodeWidth
      rw [head]; rfl
    obtain ⟨ws,sz,enc⟩ := ih (bs := bs.drop 8) (by rw [List.length_drop,len,Nat.add_sub_cancel])
    refine ⟨UInt64.ofNat (decodeBytesNat (bs.take 8))::ws,congrArg Nat.succ sz,?_⟩
    rw [List.flatMap_cons,encodeLE_decodeLE dec,enc,List.take_append_drop]

theorem putWords_holds (m : PhysMem) (nd : ds.Nodup) (len : ds.length = ws.length) :
    Holds (putWords m ds ws) ds ws := by
  induction ds generalizing m ws with
  | nil => cases ws <;> cases len; exact .nil
  | cons d ds ih =>
    cases ws with
    | nil => cases len
    | cons v vs =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      exact .cons ((putWords_other ne (setSlot m d v) vs).trans
        (PhysMem.readPrivateSpill_writePrivateSpill m d _)) (ih _ nd (Nat.succ.inj len))

structure VectorSlot (out u : Out) (d : VReg) (sh : SimdShape) : Prop extends
    SlotUpdate out u d (u.words d) where
  size : (u.words d).length * 8 = sh.byteSize
  distinct : (u.words d).Nodup
  freshWords : ∀ j, j ≠ d → ∀ k ∈ out.words j, k < out.nextSlot → k ∉ u.words d

theorem VectorSlot.insert (slot : VectorSlot out u d sh) (regs : SeedRegs h env m out)
    (wf : SimdValWf sh lanes) (len : ws.length = (u.words d).length)
    (enc : ws.flatMap (encodeLE .u64) = encodeSimdBytes sh lanes) :
    SeedRegs h (env.insert d (.vec sh lanes)) (putWords m (u.words d) ws) u := by
  intro j val hit
  cases Nat.decEq j d with
  | isTrue e =>
    subst j
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact ⟨slot.bound,wf,ws,putWords_holds _ slot.distinct len.symm,enc.trans (laneBytes _ _).symm⟩
  | isFalse ne =>
    rw [SortedMap.find?_insert_ne _ _ ne] at hit
    have old := regs _ _ hit
    dsimp only at old ⊢
    rw [slot.keep j ne]
    have move {ks vs} (rd : Holds m ks vs) (no : ∀ k ∈ ks, k ∉ u.words d) :
        Holds (putWords m (u.words d) ws) ks vs := by
      induction rd with
      | nil => exact .nil
      | cons read _ ih =>
        exact .cons ((putWords_other (no _ (.head _)) _ _).trans read) (ih fun _ mem => no _ (.tail _ mem))
    have no := fun k hk => slot.freshWords j ne k hk (old.1 k hk)
    refine ⟨fun _ h => Nat.lt_of_lt_of_le (old.1 _ h) slot.grows,?_⟩
    cases val with
    | zeroSlot => exact old.2
    | word => exact move old.2 no
    | ptr => obtain ⟨w,addr,rd⟩ := old.2; exact ⟨w,addr,move rd no⟩
    | vec => obtain ⟨ok,words,rd,e⟩ := old.2; exact ⟨ok,words,move rd no,e⟩


def Scratch (h : RawHeap) (s : PhysState) (n : Nat) :=
  s.mem.writable s.sp n = true ∧ Vacant h s.sp n ∧ ClearOf s.callers s.sp n

theorem SufficientBudget.scratchSpace {ext}
    (budget : SufficientBudget prog ext lim choice r s a z)
    (image : SeedHeap r.heap s.mem z) (fit : n ≤ a.layout.work)
    (clear : ClearOf s.callers s.sp n) : Scratch r.heap s n := by
  refine ⟨PhysMem.subrange (i := 0) (k := n) budget.backing.2
    (by rw [Nat.zero_add]; exact Nat.le_trans fit budget.work),?_,clear⟩
  intro l block get live
  exact (budget.vacant image _ _ get live).imp_right
    (Nat.le_trans (Nat.add_le_add_left fit _))

def vecCopy (w : SimdWidth) (src dst : X86Reg) : List PhysInstr :=
  [.loadVec w .xmm0 src 0,.storeVec w dst 0 .xmm0]

theorem exec_vecCopy {w : SimdWidth} {fromReg toReg : X86Reg} {dst}
    (srcAddr : s.gprs.get fromReg = UInt64.ofNat base)
    (dstAddr : s.gprs.get toReg = UInt64.ofNat dst)
    (size : bs.length = w.byteSize) (rd : BytesAt s.mem base bs)
    (bound : base+bs.length ≤ 2^64) (space : s.mem.writable dst bs.length = true) :
    Executes mm rt q s (vecCopy w fromReg toReg) (s.mem.writeSharedBytes dst bs) := by
  intro code
  unfold vecCopy at code
  let t := s.advance.setXmm .xmm0 bs
  have pos : 0 < w.byteSize := by cases w <;> decide
  have a : s.addr fromReg 0 = base := by
    change (UInt64.ofNat ((s.gprs.get fromReg).toNat+0)).toNat = _
    rw [srcAddr,Nat.add_zero,UInt64.ofNat_toNat]
    exact uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (size.symm ▸ pos)) bound)
  have b : t.addr toReg 0 = dst := by
    change (UInt64.ofNat ((s.gprs.get toReg).toNat+0)).toNat = _
    rw [dstAddr,Nat.add_zero,UInt64.ofNat_toNat]
    exact uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (size.symm ▸ pos))
      (of_decide_eq_true (Bool.and_eq_true_iff.mp space).1))
  have load : PhysExec q mm rt s (.running t) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [code.head]
    change ((guard (s.addr fromReg 0 + w.byteSize ≤ 2^64) : Option Unit).bind fun _ =>
      (PhysMem.readBytes s.mem.sharedBytes (s.addr fromReg 0) w.byteSize).bind fun bytes =>
        some (PhysStep.next (s.advance.setXmm .xmm0 bytes))) = _
    rw [a,← size,rd.read,show (guard (base+bs.length ≤ 2^64) : Option Unit) = some ()
      from ite_eq_left bound]
    rfl
  have store : PhysExec q mm rt t (.running {t.advance with mem := s.mem.writeSharedBytes dst bs}) := by
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [(code.tail (t := t) rfl).head]
    let bytes := (s.xmms.set .xmm0 bs).get .xmm0
    change (((guard (bytes.length = w.byteSize) : Option Unit).bind fun _ => some bytes).bind
      fun ys => (s.mem.storeBytes (t.addr toReg 0) ys).bind fun m =>
        some (PhysStep.next {t.advance with mem := m})) = _
    unfold bytes
    rw [XmmFile.get_set_same,b,show (guard (bs.length = w.byteSize) : Option Unit) = some ()
      from ite_eq_left size,Option.bind_some,Option.bind_some,PhysMem.storeBytes,space]
    rfl
  exact ⟨_,load.trans store,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem spWord (s : PhysState) : s.gprs.get .rsp = UInt64.ofNat s.sp :=
  UInt64.ofNat_toNat.symm

def stageCode (store : Bool) (out : Out) (x off : Nat) :=
  moveCode store .rsp .u64 off (out.words x)

theorem SeedX86.Fragment.join {t u : PhysState} {k n}
    (f : Fragment mm rt q s t k m []) (f' : Fragment mm rt q t u n m' []) :
    Fragment mm rt q s u (k+n) m' [] := by
  refine ⟨f.run.trans f'.run,?_,f'.sp.trans f.sp,f'.bp.trans f.bp,f'.callers.trans f.callers,
    f'.mem,f'.trace.trans f.trace⟩
  rw [f'.pc,f.pc]
  exact congrArg (Prod.mk s.pc.1) (Nat.add_assoc _ _ _)

theorem stageIn (regs : SeedRegs h env s.mem out) (get : env.find? x = some (.vec sh lanes))
    (space : s.mem.writable (s.sp+off) sh.byteSize = true)
    (code : AtCode q s (stageCode true out x off)) :
    ∃ t, Fragment mm rt q s t (stageCode true out x off).length
      (s.mem.writeSharedBytes (s.sp+off) (encodeSimdBytes sh lanes)) [] ∧
      t.gprs.get .r10 = s.gprs.get .r10 := by
  obtain ⟨wf,ws,rd,eq⟩ := (regs _ _ get).2
  rw [laneBytes] at eq
  rw [← encodeSimdBytes_length wf,← eq] at space
  rw [← eq]
  exact writeRun_keep (by decide) (spWord s) rd space code

theorem stageOut (slot : VectorSlot out u d sh) (regs : SeedRegs h env s.mem out)
    (wf : SimdValWf sh lanes) (atB : BytesAt s.mem s.sp (encodeSimdBytes sh lanes))
    (bound : s.sp + sh.byteSize ≤ 2^64) (code : AtCode q s (stageCode false u d 0)) :
    ∃ t ps, Fragment mm rt q s t (stageCode false u d 0).length
      {s.mem with privateSpills := ps} [] ∧
      SeedRegs h (env.insert d (.vec sh lanes)) {s.mem with privateSpills := ps} u := by
  obtain ⟨words,len,enc⟩ := wordChunks ((encodeSimdBytes_length wf).trans slot.size.symm)
  have rs := slot.insert regs wf len enc
  have run := exec_readRun (q := q) (mm := mm) (rt := rt) (by decide) (spWord s)
    (off := 0) (width := .u64) (ws := words) (by rw [enc]; exact atB)
    (by rw [enc,encodeSimdBytes_length wf]; exact bound) len.symm
    (fun _ _ => IntWidth.trunc64_u64 _) code
  rw [putWords_spills] at run rs
  obtain ⟨t,f⟩ := run
  exact ⟨t,_,f,rs⟩


structure WorkFrame (z : StackRegion) (h : RawHeap) (s t : PhysState) : Prop where
  heap : SeedHeap h t.mem z
  code : t.mem.code = s.mem.code
  saved : SavedWords s.callers s.mem t.mem
  spills : t.mem.privateSpills = s.mem.privateSpills

theorem WorkFrame.write {t : PhysState} (image : SeedHeap h s.mem z)
    (room : Scratch h s n) (fit : bs.length ≤ n)
    (eq : t.mem = s.mem.writeSharedBytes s.sp bs) : WorkFrame z h s t := by
  constructor <;> rw [eq]
  · exact image.scratch room.2.1 (Nat.le_refl _) (Nat.add_le_add_left fit _)
  · rfl
  · apply ClearOf.saved
    exact fun c hit => (room.2.2 c hit).imp_right (Nat.le_trans (Nat.add_le_add_left fit _))
  · rfl

theorem BodyAt.vector {ys t m}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (ys ++ stageCode false u d 0))
    (slot : VectorSlot a.cursor u d sh) (wf : SimdValWf sh lanes)
    (f : Fragment mm rt q s t ys.length m []) (frame : WorkFrame z r.heap s t)
    (bytes : BytesAt t.mem t.sp (encodeSimdBytes sh lanes)) (bound : t.sp + sh.byteSize ≤ 2^64) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  obtain ⟨v,ps,g,regs⟩ := stageOut (mm := mm) (rt := rt) slot
    ((StableBlocks.refl _).regs b.regs frame.spills) wf bytes bound (link.code.right f.pc)
  refine b.memory link ?_ (.refl _) (frame.heap.spills ps) regs b.cells frame.code frame.saved
  intro _
  rw [List.length_append]
  exact ⟨_,f.join g⟩

def vecInCode (x : VReg) (sh : SimdShape) : List PhysInstr :=
  .loadPrivateSpill x .r10 :: vecCopy sh.width .r10 .rsp

theorem BodyAt.loadVec {l block}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (vecInCode x sh ++ stageCode false u d 0))
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (read : r.heap.readBytes l off bs.length = some bs)
    (decode : decodeSimdBytes sh bs = some lanes)
    (room : Scratch r.heap s sh.byteSize) (slot : VectorSlot a.cursor u d sh) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  have wf := decodeSimdBytes_wf decode
  have enc := encode_decode_simd decode
  subst bs
  have size := encodeSimdBytes_length wf
  obtain ⟨rd,bound⟩ := b.sim.heap.read get read
  have pre : Executes mm rt q s (vecInCode x sh)
      (s.mem.writeSharedBytes s.sp (encodeSimdBytes sh lanes)) := by
    apply exec_pointer (read_ptr b.regs ptr get)
    intro t eq sp addr
    rw [← eq,← sp]
    exact exec_vecCopy addr (spWord t) size (by rw [eq]; exact rd) bound
      (by rw [eq,sp,size]; exact room.1)
  obtain ⟨t,f⟩ := pre link.code.left
  exact b.vector link slot wf f (WorkFrame.write b.sim.heap room (Nat.le_of_eq size) f.mem)
    (by rw [f.mem,f.sp]; exact BytesAt.written _ _ _)
    (by rw [f.sp]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1)

def vecOutCode (out : Out) (x y : VReg) (sh : SimdShape) :=
  PhysInstr.loadPrivateSpill x .r10 :: (stageCode true out y 0 ++ vecCopy sh.width .rsp .r10)

theorem BodyAt.storeVec {l block}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (vecOutCode a.cursor x y sh))
    (same : ∀ j, u.words j = a.cursor.words j) (grows : a.cursor.nextSlot ≤ u.nextSlot)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (src : r.regs.find? y = some (.vec sh lanes))
    (write : r.heap.writeBytes l off (encodeSimdBytes sh lanes) = some g)
    (room : Scratch r.heap s sh.byteSize)
    (clear : ClearOf s.callers (block.baseAddr+off) sh.byteSize) :
    SimNext z prog q mm rt s {r with heap := g} next := by
  have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
  have size := encodeSimdBytes_length wf
  let bytes := encodeSimdBytes sh lanes
  let tmp := s.mem.writeSharedBytes s.sp bytes
  have tmpImg : SeedHeap r.heap tmp z := b.sim.heap.scratch room.2.1 (Nat.le_refl _)
    (Nat.add_le_add_left (Nat.le_of_eq size) _)
  obtain ⟨stable,space,image⟩ := tmpImg.write get write
  have saved : SavedWords s.callers s.mem tmp := ClearOf.saved (by rw [size]; exact room.2.2) _
  have saved' := ClearOf.saved (bs := bytes) (by unfold bytes; rw [size]; exact clear) tmp
  refine b.memory link ?_ stable image (stable.regs (b.regs.relayout same grows) rfl)
    (stable.cells b.cells) rfl (fun c hit => (saved' c hit).trans (saved c hit))
  apply exec_pointer (read_ptr b.regs ptr get)
  intro t eq sp addr code
  obtain ⟨p,f,keep⟩ := stageIn (s := t) (mm := mm) (rt := rt) (off := 0)
    (by rw [eq]; exact b.regs : SeedRegs r.heap r.regs t.mem a.cursor) src
    (by rw [sp]; exact show t.mem.writable s.sp _ = true by rw [eq]; exact room.1) code.left
  have mem : p.mem = tmp := by rw [f.mem,eq,sp]; rfl
  have bp : p.sp = s.sp := f.sp.trans sp
  have ex := exec_vecCopy (q := q) (mm := mm) (rt := rt) (spWord p) (keep.trans addr)
    (w := sh.width) size (by rw [mem,bp]; exact BytesAt.written _ _ _)
    (by rw [bp,size]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1)
    (by rw [mem]; exact space)
  rw [mem] at ex
  obtain ⟨v,g⟩ := ex (code.right f.pc)
  rw [List.length_append]
  exact ⟨v,f.join g⟩


/-! Serialization and pointer recovery. The inverse direction uses uniqueness
of the block identity to recover a register address from a decoded slot. -/

private theorem memberBlock {b : AllocBlock} (wf : h.wellFormed .w64 = true) (mem : b ∈ h.blocks) :
    h.getBlock b.loc = some b := by
  obtain ⟨xs,n,ss,cs⟩ := h
  change b ∈ xs at mem
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    change (if a.loc = b.loc then some a else (RawHeap.mk xs n ss cs).getBlock b.loc) = _
    rcases List.mem_cons.mp mem with rfl | hit
    · exact ite_eq_left rfl
    obtain ⟨_,_,_,_,sep,tail⟩ := (ViewHeap.valid_cons).mp wf
    have ne : (b.loc != a.loc) = true := (Bool.and_eq_true_iff.mp (sep _ hit)).1
    have diff : a.loc ≠ b.loc := by
      intro eq
      unfold bne at ne
      rw [eq,nat_beq_self] at ne
      cases ne
    rw [ite_eq_right diff]
    exact ih tail hit

private theorem resolveImage {val} (wf : h.wellFormed .w64 = true)
    (dec : resolvePtr h w = some val) : WordImage h val w := by
  unfold resolvePtr at dec
  cases hit : h.blocks.find? (containsAddr w.toNat) with
  | none => rw [hit] at dec; cases dec
  | some b =>
    rw [hit] at dec
    cases dec
    have ok : (b.alive && decide (b.baseAddr ≤ w.toNat ∧ w.toNat < b.baseAddr+b.size)) = true :=
      List.find?_some (p := containsAddr w.toNat) hit
    have le := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).1
    exact .ptr ⟨b,memberBlock wf (List.mem_of_find?_eq_some hit),
      by rw [Nat.add_sub_of_le le,UInt64.ofNat_toNat]⟩

private theorem slotImage {val rep} (wf : h.wellFormed .w64 = true)
    (dec : decodeSlot h rep w = some val) : WordImage h val w := by
  cases rep with
  | word nz =>
    change (if nz && w.toNat == 0 then none else some (RawVal.word w)) = some val at dec
    split at dec <;> cases dec
    exact .word _
  | ptr => exact resolveImage wf dec
  | optPtr =>
    change (if w.toNat = 0 then some (RawVal.word w) else resolvePtr h w) = some val at dec
    split at dec
    · cases dec; exact .word _
    · exact resolveImage wf dec

theorem decodedImages {reps} (wf : h.wellFormed .w64 = true)
    (dec : decodeSlotBytes .w64 h reps bs = some vs) :
    ∃ ws, WordImages h vs ws ∧ ws.flatMap (encodeLE .u64) = bs := by
  induction reps generalizing bs vs with
  | nil => cases bs <;> cases dec; exact ⟨[],.nil,rfl⟩
  | cons rep reps ih =>
    rw [decodeSlotBytes,show WordWidth.w64.intWidth = .u64 from rfl,
      show WordWidth.w64.byteWidth = 8 from rfl] at dec
    cases word : decodeWidth .u64 (bs.take 8) with
    | none => rw [word] at dec; cases dec
    | some w =>
      rw [word] at dec
      dsimp only [bind,Option.bind] at dec
      cases head : decodeSlot h rep w <;> rw [head] at dec
      · cases dec
      cases tail : decodeSlotBytes .w64 h reps (bs.drop 8) <;> rw [tail] at dec
      · cases dec
      cases dec
      obtain ⟨ws,imgs,bytes⟩ := ih tail
      exact ⟨w::ws,.cons (slotImage wf head) imgs,by
        rw [List.flatMap_cons,encodeLE_decodeLE word,bytes,List.take_append_drop]⟩

private theorem ptrImage {l off} (enc : h.ptrWord .w64 l off = some w) : RegAddr h l off w := by
  unfold RawHeap.ptrWord at enc
  cases get : h.getBlock l with
  | none => rw [get] at enc; cases enc
  | some b =>
    rw [get] at enc
    dsimp only [bind,Option.bind,guard] at enc
    split at enc <;> cases enc
    exact ⟨b,get,rfl⟩

private theorem encodedImage {val rep}
    (enc : h.slotWord .w64 rep val = some w) : WordImage h val w := by
  cases rep <;> cases val <;> rw [RawHeap.slotWord] at enc <;> try contradiction
  · split at enc <;> cases enc; exact .word _
  · exact .ptr (ptrImage enc)
  · split at enc <;> cases enc; exact .word _
  · exact .ptr (ptrImage enc)

theorem encodedImages {reps} (enc : h.slotBytes .w64 reps vs = some bs) :
    ∃ ws, WordImages h vs ws ∧ ws.flatMap (encodeLE .u64) = bs := by
  induction reps generalizing vs bs with
  | nil => cases vs <;> cases enc; exact ⟨[],.nil,rfl⟩
  | cons rep reps ih =>
    cases vs with
    | nil => cases enc
    | cons val vs =>
      rw [RawHeap.slotBytes] at enc
      cases head : h.slotWord .w64 rep val with
      | none => rw [head] at enc; cases enc
      | some w =>
        rw [head] at enc
        cases tail : h.slotBytes .w64 reps vs <;> rw [tail] at enc <;> cases enc
        obtain ⟨ws,imgs,bytes⟩ := ih tail
        exact ⟨w::ws,.cons (encodedImage head) imgs,by rw [List.flatMap_cons,bytes]; rfl⟩


inductive WordType : ElemTy PoolRef → IntWidth → Prop where
  | int {k} {a : Bool} : WordType (.bits (.int k) a) k
  | f32 {a : Bool} : WordType (.bits (.float .f32) a) .u32
  | f64 {a : Bool} : WordType (.bits (.float .f64) a) .u64
  | pack {pid ps reps} : WordType (.pack pid ps reps) .u64

private theorem decodedWidth (len : bs.length = width.byteWidth) :
    ∃ ws, WordImages h [RawMachine.num (decodeBytesNat bs)] ws ∧
      ws.flatMap (encodeLE width) = bs ∧ ∀ w ∈ ws, width.trunc64 w = w := by
  let v := UInt64.ofNat (decodeBytesNat bs)
  have dec : decodeLE width bs = some v := by
    unfold decodeLE decodeWidth
    rw [len,nat_beq_self]; rfl
  have enc := encodeLE_decodeLE dec
  have norm := decodeLE_encodeLE width v
  rw [enc,dec] at norm
  refine ⟨[v],.cons (.word _) .nil,?_,?_⟩
  · rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,enc]
  · intro w hit
    cases hit with
    | head => exact (Option.some.inj norm).symm
    | tail _ no => cases no

theorem WordType.decode {ty} (shape : WordType ty width) (wf : h.wellFormed .w64 = true)
    (dec : RawMachine.decodeElem .w64 h ty bs = some vs) :
    ∃ ws, WordImages h vs ws ∧ ws.flatMap (encodeLE width) = bs ∧
      ∀ w ∈ ws, width.trunc64 w = w := by
  cases shape with
  | pack =>
    obtain ⟨ws,imgs,bytes⟩ := decodedImages wf dec
    exact ⟨ws,imgs,bytes,fun _ _ => IntWidth.trunc64_u64 _⟩
  | int | f32 | f64 =>
    rw [RawMachine.decodeElem] at dec
    case x => exact fun _ e => nomatch e
    split at dec
    · rename_i len
      cases dec
      exact decodedWidth len
    · contradiction

theorem WordType.encode {ty} (shape : WordType ty width)
    (enc : RawMachine.encodeElem .w64 h ty vs = some bs) :
    ∃ ws, WordImages h vs ws ∧ ws.flatMap (encodeLE width) = bs := by
  cases shape with
  | pack => exact encodedImages enc
  | int | f32 | f64 =>
    cases vs with
    | nil => cases enc
    | cons val vs =>
      cases vs with
      | cons => cases val <;> cases enc
      | nil =>
        cases val <;> cases enc
        exact ⟨[_],.cons (.word _) .nil,by rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] <;> rfl⟩

/-- Each scalar transfer has one lane width. Packs use a run of u64 lanes.
Vectors instead cross the XMM bank through the frame's temporary area. -/
inductive LoadLayout (h : RawHeap) (s : PhysState) (out u : Out) (x : VReg) :
    ElemTy PoolRef → List VReg → List PhysInstr → Prop where
  | words {ty ds k} : WordSlots out ds u → WordType ty k →
      LoadLayout h s out u x ty ds (transferCode false x k ds)
  | vector {d : VReg} {sh : SimdShape} {align} : VectorSlot out u d sh → Scratch h s sh.byteSize →
      LoadLayout h s out u x (.bits (.vec sh) align) [d] (vecInCode x sh ++ stageCode false u d 0)

inductive StoreLayout (h : RawHeap) (s : PhysState) (out : Out) (x : VReg) :
    ElemTy PoolRef → List VReg → List PhysInstr → Prop where
  | words {ty src k} : WordType ty k →
      StoreLayout h s out x ty src (transferCode true x k src)
  | vector {y : VReg} {sh : SimdShape} {align} : Scratch h s sh.byteSize →
      StoreLayout h s out x (.bits (.vec sh) align) [y] (vecOutCode out x y sh)

structure LoadSite (r : RawState) (s : PhysState) (ft : RawFuncTypes)
    (out u : Out) (x : VReg) (ds : List VReg) (xs : List PhysInstr) : Prop where
  inputs : ∃ ty owner lo hi l off block bs vs env,
    ft.valTy x = some (.ptr ty owner lo hi) ∧ RawMachine.ptr r x = some (l,off) ∧
    r.heap.getBlock l = some block ∧ ty.byteSize? .w64 [] = some (List.length bs) ∧
    r.heap.readBytes l off bs.length = some bs ∧ RawMachine.decodeElem .w64 r.heap ty bs = some vs ∧
    RawMachine.bindVals r.regs ds vs = some env ∧ LoadLayout r.heap s out u x ty ds xs

structure StoreSite (r : RawState) (s : PhysState) (ft : RawFuncTypes)
    (out u : Out) (x : VReg) (src : List VReg) (xs : List PhysInstr) : Prop where
  same : ∀ j, u.words j = out.words j
  grows : out.nextSlot ≤ u.nextSlot
  inputs : ∃ ty owner lo hi l off block vs bs g,
    ft.valTy x = some (.ptr ty owner lo hi) ∧ RawMachine.ptr r x = some (l,off) ∧
    r.heap.getBlock l = some block ∧ RawMachine.values r src = some vs ∧
    RawMachine.encodeElem .w64 r.heap ty vs = some bs ∧ 0 < bs.length ∧
    r.heap.writeBytes l off bs = some g ∧ ClearOf s.callers (block.baseAddr+off) bs.length ∧
    StoreLayout r.heap s out x ty src xs

theorem BodyAt.load (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u xs) (site : LoadSite r s ft a.cursor u x ds xs) :
    RunsOp z prog q mm rt s next (RawMachine.access .w64 ft r x ds false) := by
  obtain ⟨ty,owner,lo,hi,l,off,block,bs,vs,env,t,ptr,get,size,read,dec,binds,layout⟩ := site.inputs
  refine ⟨{r with regs := env},?_,?_⟩
  · unfold RawMachine.access
    rw [t,ptr]
    change (do
      let bytes ← r.heap.readBytes l off (← ty.byteSize? .w64 [])
      RawMachine.bind r ds (← RawMachine.decodeElem .w64 r.heap ty bytes)) = _
    rw [size]
    dsimp only [bind,Option.bind]
    rw [read]
    dsimp only
    rw [dec]
    dsimp only [RawMachine.bind,bind,Option.bind]
    rw [binds]
    rfl
  cases layout with
  | words slots shape =>
    obtain ⟨_,img,enc,trunc⟩ := shape.decode b.sim.heap.wellFormed dec
    exact b.loadWords link ptr get read img enc trunc slots binds
  | @vector d sh _ slot room =>
    rw [RawMachine.decodeElem] at dec
    cases decode : decodeSimdBytes sh bs <;> rw [decode] at dec <;> cases dec
    cases binds
    exact b.loadVec link ptr get read decode room slot

theorem BodyAt.store (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u xs) (site : StoreSite r s ft a.cursor u x src xs) :
    RunsOp z prog q mm rt s next (RawMachine.access .w64 ft r x src true) := by
  obtain ⟨ty,owner,lo,hi,l,off,block,vs,bs,g,t,ptr,get,vals,enc,pos,write,no,layout⟩ := site.inputs
  refine ⟨{r with heap := g},?_,?_⟩
  · unfold RawMachine.access
    rw [t,ptr]
    change (do
      let bytes ← RawMachine.encodeElem .w64 r.heap ty (← RawMachine.values r src)
      guard (0 < bytes.length)
      return {r with heap := ← r.heap.writeBytes l off bytes}) = _
    rw [vals]
    dsimp only [bind,Option.bind]
    rw [enc]
    dsimp only [guard]
    rw [ite_eq_left pos,write]
    rfl
  cases layout with
  | words shape =>
    obtain ⟨_,img,bytes⟩ := shape.encode enc
    exact b.storeWords link site.same site.grows ptr get vals img bytes write no
  | @vector y sh _ room =>
    unfold RawMachine.values at vals
    rw [Verify.mapM_cons] at vals
    cases hit : r.regs.find? y with
    | none => rw [hit] at vals; cases vals
    | some val =>
      rw [hit] at vals
      cases vals
      cases val with
      | zeroSlot | word | ptr => cases enc
      | vec other lanes =>
        change (if decide (other = sh) && wfVec sh lanes then some (encodeSimdBytes sh lanes)
          else none) = some bs at enc
        split at enc
        · rename_i good
          have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
          subst other
          cases enc
          have wf : SimdValWf sh lanes := (b.regs _ _ hit).2.1
          rw [encodeSimdBytes_length wf] at no
          exact b.storeVec link site.same site.grows ptr get hit write room no
        · contradiction

theorem sim_load {one cap pools feat pk}
    (b : BodyAt z prog q r s a (.mem (.load x one cap pools feat ds pk)) next)
    (link : StepLink prog q s a (.mem (.load x one cap pools feat ds pk)) u xs)
    (site : LoadSite r s ft a.cursor u x ds xs) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.load x one cap pools feat ds pk)) :=
  by rw [RawMachine.memory,b.sim.program.width]; exact b.load link site

theorem sim_take {one cap cap' pools feat pk}
    (b : BodyAt z prog q r s a (.mem (.take x one cap cap' pools feat ds pk)) next)
    (link : StepLink prog q s a (.mem (.take x one cap cap' pools feat ds pk)) u xs)
    (site : LoadSite r s ft a.cursor u x ds xs) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.take x one cap cap' pools feat ds pk)) :=
  by rw [RawMachine.memory,b.sim.program.width]; exact b.load link site

theorem sim_store {one cap pools feat}
    (b : BodyAt z prog q r s a (.mem (.store x one cap pools feat src)) next)
    (link : StepLink prog q s a (.mem (.store x one cap pools feat src)) u xs)
    (site : StoreSite r s ft a.cursor u x src xs) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.store x one cap pools feat src)) :=
  by rw [RawMachine.memory,b.sim.program.width]; exact b.store link site

theorem sim_put {one cap cap' pools feat pk}
    (b : BodyAt z prog q r s a (.mem (.put x one cap cap' pools feat src pk)) next)
    (link : StepLink prog q s a (.mem (.put x one cap cap' pools feat src pk)) u xs)
    (site : StoreSite r s ft a.cursor u x src xs) :
    RunsOp z prog q mm rt s next (RawMachine.memory prog ft lim choice r
      (.put x one cap cap' pools feat src pk)) :=
  by rw [RawMachine.memory,b.sim.program.width]; exact b.store link site


/-! The scalar ALU uses Nat.bitwise, while the specification recurses on
the width. Compare their recursions pointwise, without function equality. -/
namespace Lane

private def count (p : (_ : Nat) ×' Nat) : Nat := PSigma.casesOn p fun n _ => n

private def bitsStep (f : Bool → Bool → Bool) (p : (_ : Nat) ×' Nat)
    (recur : ∀ q, count q < count p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p => (∀ q, count q < count p → Nat) → Nat) p
    (fun x y go =>
      if h : x = 0 then (if _ : f false true = true then y else 0)
      else if _ : y = 0 then (if _ : f true false = true then x else 0)
      else
        let r := go ⟨x/2,y/2⟩ (Nat.bitwise_rec_lemma h)
        if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true then r+r+1 else r+r)
    recur

private def bits (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) count (bitsStep f) k ⟨x,y⟩ lt

private theorem bitsSucc (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k+1) :
    bits f (k+1) x y lt =
      if h : x = 0 then (if _ : f false true = true then y else 0)
      else if _ : y = 0 then (if _ : f true false = true then x else 0)
      else
        let r := bits f k (x/2) (y/2)
          (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma h) (Nat.le_of_lt_succ lt))
        if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true then r+r+1 else r+r := rfl

private theorem bitsEq (f : Bool → Bool → Bool) (k l x y : Nat) (hk : x < k) (hl : x < l) :
    bits f k x y hk = bits f l x y hl := by
  induction k generalizing l x y with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      rw [bitsSucc,bitsSucc]
      split
      · rfl
      · rename_i ne
        split
        · rfl
        · have e := ih l (x/2) (y/2)
            (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma ne) (Nat.le_of_lt_succ hk))
            (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma ne) (Nat.le_of_lt_succ hl))
          exact congrArg (fun r => if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true
            then r+r+1 else r+r) e

private theorem bitsFuel (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k) :
    Nat.bitwise f x y = bits f k x y lt := by
  have h : x < WellFounded.Nat.eager (x+1) := by
    rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _
  exact Eq.trans (by rfl') (bitsEq f _ k x y h lt)

private theorem bitsUnroll (f : Bool → Bool → Bool) (x y : Nat) :
    Nat.bitwise f x y =
      if x = 0 then (if f false true then y else 0)
      else if y = 0 then (if f true false then x else 0)
      else
        let r := Nat.bitwise f (x/2) (y/2)
        if f (decide (x%2 = 1)) (decide (y%2 = 1)) then r+r+1 else r+r := by
  rw [bitsFuel f _ _ _ (Nat.lt_succ_self x)]
  rw [bitsSucc]
  by_cases hx : x = 0
  · rw [dite_eq_left hx,ite_eq_left hx]; split <;> rfl
  rw [dite_eq_right hx,ite_eq_right hx]
  by_cases hy : y = 0
  · rw [dite_eq_left hy,ite_eq_left hy]; split <;> rfl
  rw [dite_eq_right hy,ite_eq_right hy,bitsFuel f _ _ _ (Nat.bitwise_rec_lemma hx)]
  split <;> rfl

private theorem lowBit (x : Nat) :
    (decide (x % 2 = 1)).toNat + 2*(x/2) = x := by
  have e := Nat.mod_add_div x 2
  rcases Nat.mod_two_eq_zero_or_one x with eq|eq <;> rw [eq] at e ⊢ <;> exact e

private theorem bitsRec {f : Bool → Bool → Bool} (zero : f false false = false) (x y : Nat) :
    Nat.bitwise f x y = (f (decide (x%2 = 1)) (decide (y%2 = 1))).toNat +
      2 * Nat.bitwise f (x/2) (y/2) := by
  rw [bitsUnroll]
  split
  · subst x
    rw [bitsUnroll,ite_eq_left (show 0/2 = 0 from rfl)]
    change _ = (f false (decide (y%2 = 1))).toNat + _
    cases e : f false true <;> cases b : decide (y%2 = 1) <;>
      (first | rw [zero] | rw [e]) <;> try rfl
    all_goals have h := lowBit y; rw [b] at h; exact h.symm
  split
  · subst y
    have right : Nat.bitwise f (x/2) (0/2) = if f true false then x/2 else 0 := by
      rw [bitsUnroll]
      split
      · rename_i eq; rw [eq]; split <;> split <;> rfl
      · rfl
    rw [right]
    change _ = (f (decide (x%2 = 1)) false).toNat + _
    cases e : f true false <;> cases b : decide (x%2 = 1) <;>
      (first | rw [zero] | rw [e]) <;> try rfl
    all_goals have h := lowBit x; rw [b] at h; exact h.symm
  · dsimp only
    rw [Nat.two_mul,Nat.add_comm (Bool.toNat _)]
    cases f (decide (x%2 = 1)) (decide (y%2 = 1)) <;> rfl


private theorem bitwiseWidth {f : Bool → Bool → Bool} (zero : f false false = false)
    (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n) :
    Nat.bitwise f x y = laneBitsWith f n x y := by
  induction n generalizing x y with
  | zero =>
    have ex := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
    have ey := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
    rw [ex,ey,bitsUnroll]
    split <;> try contradiction
    split <;> rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    rw [bitsRec zero,ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy)]
    rfl

/-- With the lower k bits of the right argument clear, OR and XOR
pass the low bits of the left argument through unchanged. -/
private theorem highBits {f : Bool → Bool → Bool} (low : ∀ b, f b false = b)
    (k x y : Nat) :
    Nat.bitwise f x (2^k*y) =
      x % 2^k + 2^k * Nat.bitwise f (x / 2^k) y := by
  induction k generalizing x with
  | zero => rw [Nat.pow_zero,Nat.mod_one,Nat.div_one,Nat.one_mul,Nat.one_mul,Nat.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,bitsRec (low false),Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by decide)]
    change (f _ false).toNat + _ = _
    rw [low,ih,Nat.div_div_eq_div_mul,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
    have e : x % (2 * 2^k) = (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) := by
      have decomp := lowBit x
      have split := Nat.mod_add_div (x/2) (2^k)
      have repr : (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) +
          2 * 2^k * (x/2 / 2^k) = x := by
        rw [Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,split,decomp]
      have lt : (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) < 2 * 2^k := by
        have small := Nat.mod_lt (x/2) (Nat.pow_pos (n := k) (by decide : 0 < 2))
        have le := Nat.mul_le_mul_left 2 small
        rw [Nat.mul_succ,Nat.add_comm] at le
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by cases decide (x%2=1) <;> decide) _) le
      exact (congrArg (· % (2*2^k)) repr.symm).trans
        ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt lt))
    rw [e]


private theorem xorSign {k x : Nat} (hx : x < 2^(k+1)) :
    x ^^^ 2^k = (x + 2^k) % 2^(k+1) := by
  have eq := highBits (f := bne) (by intro b; cases b <;> rfl) k x 1
  rw [Nat.mul_one] at eq
  rw [Nat.pow_succ] at hx ⊢
  change Nat.bitwise bne x _ = _
  rw [eq]
  have pos := Nat.pow_pos (n := k) (by decide : 0 < 2)
  have small := (Nat.div_lt_iff_lt_mul pos).mpr ((Nat.mul_comm _ _) ▸ hx : x < 2 * 2^k)
  have lo := Nat.mod_lt x pos
  have h := Nat.mod_add_div x (2^k)
  match e : x / 2^k with
  | 0 =>
    rw [e,Nat.mul_zero,Nat.add_zero] at h
    rw [show Nat.bitwise bne 0 1 = 1 by rfl',Nat.mul_one,h]
    apply (Nat.mod_eq_of_lt _).symm
    rw [Nat.mul_two]
    exact Nat.add_lt_add_right (h ▸ lo) _
  | 1 =>
    rw [e,Nat.mul_one] at h
    rw [show Nat.bitwise bne 1 1 = 0 by rfl',Nat.mul_zero,Nat.add_zero]
    have repr : x + 2^k = x % 2^k + 2^k*2 := by rw [Nat.mul_two,← Nat.add_assoc,h]
    rw [repr,Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo
      (by rw [Nat.mul_two]; exact Nat.le_add_right _ _))]
  | n+2 =>
    rw [e] at small
    exact False.elim (Nat.not_lt_of_le (Nat.le_add_left _ _) small)

private theorem orFill {bits x k : Nat} (hx : x < 2^bits) (hk : k < bits) :
    (x >>> k) ||| (2^bits - 2^(bits-k)) = (x >>> k) + (2^bits - 2^(bits-k)) := by
  have eq : 2^(bits-k)*2^k = 2^bits := by rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have lt : x >>> k < 2^(bits-k) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rwa [eq]
  have e := highBits (f := or) (by intro b; cases b <;> rfl) (bits-k) (x >>> k) (2^k-1)
  rw [Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,show Nat.bitwise or 0 (2^k-1) = 2^k-1 by rw [bitsUnroll]; rfl,Nat.mul_sub_one,eq] at e
  exact e

theorem modulus (w : IntWidth) : 256^w.byteWidth = 2^w.bitWidth := by
  rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul,Nat.mul_comm]; rfl

theorem small (ok : sh.lane.trunc64 v = v) : v.toNat < 256^sh.lane.byteWidth := by
  have e : sh.wrap v.toNat = v := ok
  have r := sh.wrap_toNat v.toNat
  rw [e] at r
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq r) (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem signed (ok : sh.lane.trunc64 v = v) :
    v.toNat ^^^ 2^(sh.lane.bitWidth-1) = signedKey sh v.toNat := by
  have h := small (sh := sh) ok
  rw [modulus] at h
  have e := Nat.sub_add_cancel (show 1 ≤ sh.lane.bitWidth by cases sh.lane <;> decide)
  have xor := xorSign (k := sh.lane.bitWidth-1) (x := v.toNat) (by rwa [e])
  rw [e] at xor
  exact xor

def shiftOp : SimdShiftOp → AluOp
  | .shl => .shl | .shr => .shr | .sar => .sar

theorem shift (op : SimdShiftOp) (ok : sh.lane.trunc64 v = v) (amt : UInt64) :
    evalAluOp (shiftOp op) sh.lane v amt =
    sh.wrap (shiftLane op sh.laneBits (amt.toNat % sh.laneBits) v) := by
  have h := small (sh := sh) ok
  have div : sh.lane.bitWidth ∣ 256^sh.lane.byteWidth := by cases sh.lane <;> decide
  dsimp only [evalAluOp]
  rw [Nat.mod_eq_of_lt h,Nat.mod_mod_of_dvd _ div]
  cases op with
  | shl | shr => rfl
  | sar =>
    have hk := Nat.mod_lt amt.toNat (show 0 < sh.lane.bitWidth by cases sh.lane <;> decide)
    rw [modulus] at h
    let k := amt.toNat % sh.lane.bitWidth
    change UInt64.ofNat ((if v.toNat < 2^(sh.lane.bitWidth-1) then v.toNat >>> k else
      (v.toNat >>> k) ||| (256^sh.lane.byteWidth - 2^(sh.lane.bitWidth-k))) % _) =
      UInt64.ofNat (((v.toNat >>> k) + (if v.toNat < 2^(sh.lane.bitWidth-1) then 0 else
        2^sh.lane.bitWidth - 2^(sh.lane.bitWidth-k))) % _)
    rw [modulus,orFill h hk]
    split <;> rfl


inductive Kernel where
  | extended (op : LaneOp)
  | plain (op : AluOp)
  | mask (op : AluOp)
  | select (op : AluOp) (minimum : Bool)

def kernel : SimdBinOp → Kernel
  | .andnot => .extended .andnot
  | .uaddSat => .extended .uaddSat
  | .usubSat => .extended .usubSat
  | .saddSat => .extended .saddSat
  | .ssubSat => .extended .ssubSat
  | .umulhi => .extended .umulhi
  | .smulhi => .extended .smulhi
  | .umin => .select .lt true | .umax => .select .lt false
  | .smin => .select .slt true | .smax => .select .slt false
  | .eq => .mask .eq | .lt => .mask .lt | .slt => .mask .slt
  | .sub => .plain .sub | .mul => .plain .mul | .and => .plain .and
  | .or => .plain .or | .xor => .plain .xor | _ => .plain .add

def Kernel.eval (k : Kernel) (lane : IntWidth) (v w : UInt64) : UInt64 :=
  match k with
  | .extended op => op.eval lane v w
  | .plain op => evalAluOp op lane v w
  | .mask op => evalAluOp .mul lane (evalAluOp op lane v w) lane.mask
  | .select op minimum =>
    let z := (evalAluOp op lane v w).toNat = 0
    if minimum then (if ¬z then v else w) else (if z then v else w)

private theorem cmpWord (k : IntWidth) (b : Bool) :
    UInt64.ofNat ((if b then 1 else 0) % 256^k.byteWidth) = (if b then 1 else 0) := by
  have one : 1 < 256^k.byteWidth := by cases k <;> decide
  cases b
  · exact congrArg UInt64.ofNat (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.zero_lt_succ _) one))
  · exact congrArg UInt64.ofNat (Nat.mod_eq_of_lt one)

private theorem compareEq (hv : sh.lane.trunc64 v = v) (hw : sh.lane.trunc64 w = w) :
    evalAluOp .eq sh.lane v w = if v.toNat = w.toNat then 1 else 0 := by
  dsimp only [evalAluOp]
  rw [Nat.mod_eq_of_lt (small (sh := sh) hv),Nat.mod_eq_of_lt (small (sh := sh) hw),
    cmpWord]
  split
  · rename_i h; rw [ite_eq_left (Nat.beq_eq.mp h)]
  · rename_i h; rw [ite_eq_right (mt Nat.beq_eq.mpr h)]

private theorem compareLt (hv : sh.lane.trunc64 v = v) (hw : sh.lane.trunc64 w = w) :
    evalAluOp .lt sh.lane v w = if v.toNat < w.toNat then 1 else 0 := by
  dsimp only [evalAluOp]
  rw [Nat.mod_eq_of_lt (small (sh := sh) hv),Nat.mod_eq_of_lt (small (sh := sh) hw)]
  split
  · exact cmpWord _ true
  · exact cmpWord _ false

private theorem compareSlt (hv : sh.lane.trunc64 v = v) (hw : sh.lane.trunc64 w = w) :
    evalAluOp .slt sh.lane v w =
      if signedKey sh v.toNat < signedKey sh w.toNat then 1 else 0 := by
  dsimp only [evalAluOp]
  rw [Nat.mod_eq_of_lt (small (sh := sh) hv),Nat.mod_eq_of_lt (small (sh := sh) hw),
    signed (sh := sh) hv,signed (sh := sh) hw]
  split
  · exact cmpWord _ true
  · exact cmpWord _ false

private theorem mask_one (sh : SimdShape) :
    evalAluOp .mul sh.lane 1 sh.lane.mask = sh.wrap sh.laneMask.toNat := by
  have one : (1 : UInt64).toNat < 256^sh.lane.byteWidth := by cases sh.lane <;> decide
  dsimp only [evalAluOp]
  rw [Nat.mod_eq_of_lt one,show (1 : UInt64).toNat = 1 from rfl,Nat.one_mul,Nat.mod_mod]
  rfl

private theorem mask_zero (sh : SimdShape) :
    evalAluOp .mul sh.lane 0 sh.lane.mask = sh.wrap 0 := by
  dsimp only [evalAluOp]
  rw [show (0 : UInt64).toNat = 0 from rfl,Nat.zero_mod,Nat.zero_mul]
  rfl

def bin (sh : SimdShape) (op : SimdBinOp) (v w : UInt64) :=
  sh.wrap (binLane sh op v w)

theorem bin_eq (op : SimdBinOp) (hv : sh.lane.trunc64 v = v) (hw : sh.lane.trunc64 w = w) :
    (kernel op).eval sh.lane v w = bin sh op v w := by
  have a := small (sh := sh) hv
  have b := small (sh := sh) hw
  have av : sh.wrap v.toNat = v := hv
  have bw : sh.wrap w.toNat = w := hw
  have lt := compareLt (sh := sh) hv hw
  have slt := compareSlt (sh := sh) hv hw
  have eq := compareEq (sh := sh) hv hw
  have l := a
  have r := b
  rw [modulus] at l r
  cases op with
  | andnot | uaddSat | usubSat | saddSat | ssubSat | umulhi | smulhi => rfl
  | add | hadd | mul | sub =>
    dsimp only [kernel,Kernel.eval,evalAluOp]
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
    first | rfl | (rw [modulus]; unfold bin SimdShape.wrap; rw [modulus]; rfl)
  | and | or | xor =>
    dsimp only [kernel,Kernel.eval,evalAluOp]
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
    first
    | exact congrArg sh.wrap (bitwiseWidth (f := and) rfl _ _ _ l r)
    | exact congrArg sh.wrap (bitwiseWidth (f := or) rfl _ _ _ l r)
    | exact congrArg sh.wrap (bitwiseWidth (f := bne) rfl _ _ _ l r)
  | eq | lt | slt =>
    dsimp only [kernel,Kernel.eval]
    first | rw [eq] | rw [lt] | rw [slt]
    first
    | change _ = sh.wrap (if v.toNat = w.toNat then sh.laneMask.toNat else 0)
    | change _ = sh.wrap (if v.toNat < w.toNat then sh.laneMask.toNat else 0)
    | change _ = sh.wrap (if signedKey sh v.toNat < signedKey sh w.toNat
        then sh.laneMask.toNat else 0)
    split <;> first | exact mask_one sh | exact mask_zero sh
  | umin =>
    change (if ¬(evalAluOp .lt sh.lane v w).toNat = 0 then v else w) =
      sh.wrap (min v.toNat w.toNat)
    rw [lt]
    split
    · rename_i h; rw [Nat.min_eq_left (Nat.le_of_lt h),av]; rfl
    · rename_i h; rw [Nat.min_eq_right (Nat.le_of_not_lt h),bw]; rfl
  | umax =>
    change (if (evalAluOp .lt sh.lane v w).toNat = 0 then v else w) =
      sh.wrap (max v.toNat w.toNat)
    rw [lt]
    split
    · rename_i h; rw [Nat.max_eq_right (Nat.le_of_lt h),bw]; rfl
    · rename_i h; rw [Nat.max_eq_left (Nat.le_of_not_lt h),av]; rfl
  | smin | smax =>
    dsimp only [kernel,Kernel.eval]
    rw [slt]
    first
    | change _ = sh.wrap (if signedKey sh v.toNat < signedKey sh w.toNat
        then v.toNat else w.toNat)
    | change _ = sh.wrap (if signedKey sh v.toNat < signedKey sh w.toNat
        then w.toNat else v.toNat)
    by_cases h : signedKey sh v.toNat < signedKey sh w.toNat <;>
      (first | rw [ite_eq_left h,ite_eq_left h] | rw [ite_eq_right h,ite_eq_right h]) <;>
      first | exact av.symm | exact bw.symm


def Kernel.code (k : Kernel) (lane : IntWidth) (pc : PC) : List PhysInstr :=
  match k with
  | .extended op => [.lane op lane]
  | .plain op => [.alu op lane .rax .rcx]
  | .mask op => [.alu op lane .rax .rcx,.movImm .rdx lane.mask,.alu .mul lane .rax .rdx]
  | .select op minimum =>
    [.movReg .rdx .rax,.alu op lane .rdx .rcx,.cmpImm .rdx 0,
     .jcc (if minimum then .ne else .eq) (pc.1,pc.2+5),.movReg .rax .rcx]

private theorem cmpZero (fetch : q.fetch s.pc = some (.cmpImm .rdx 0))
    (eq : s.gprs.get .rdx = v) :
    PhysExec q mm rt s (.running {s.advance with flags := cmpFlags v 0,flagsValid := true}) := by
  have cmp := step_cmpImm (mm := mm) (rt := rt) fetch
  rw [eq,show addDisp 0 0 = 0 from rfl] at cmp
  exact cmp

theorem Kernel.run (k : Kernel) (lane : IntWidth)
    (code : AtCode q s (k.code lane s.pc)) :
    ∃ t, Fragment mm rt q s t (k.code lane s.pc).length s.mem [] ∧
      t.gprs.get .rax = k.eval lane (s.gprs.get .rax) (s.gprs.get .rcx) := by
  cases k with
  | extended op =>
    rw [Kernel.code] at code
    let t := {s.advance.setGpr .rax (op.eval lane (s.gprs.get .rax) (s.gprs.get .rcx))
      with flagsValid := false}
    have go : PhysExec q mm rt s (.running t) :=
      .next (by unfold stepPhys; rw [code.head]; rfl) (.refl _)
    exact ⟨_,⟨go,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | plain op =>
    rw [Kernel.code] at code
    exact ⟨_,⟨step_alu code.head,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | mask op =>
    rw [Kernel.code] at code
    let a := {s.advance.setGpr .rax (evalAluOp op lane (s.gprs.get .rax) (s.gprs.get .rcx))
      with flagsValid := false}
    let b := a.advance.setGpr .rdx lane.mask
    have mid := code.tail (t := a) rfl
    have last := mid.tail (t := b) rfl
    exact ⟨_,⟨(step_alu code.head).trans ((step_movImm mid.head).trans (step_alu last.head)),
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | select op minimum =>
    rw [Kernel.code] at code
    let v := evalAluOp op lane (s.gprs.get .rax) (s.gprs.get .rcx)
    let a := s.advance.setGpr .rdx (s.gprs.get .rax)
    let b := {a.advance.setGpr .rdx v with flagsValid := false}
    let c := {b.advance with flags := cmpFlags v 0,flagsValid := true}
    let cc := if minimum then CondCode.ne else .eq
    have ca := code.tail (t := a) rfl
    have cb := ca.tail (t := b) rfl
    have jump := cb.tail (t := c) rfl
    have last := jump.tail (t := c.advance) rfl
    have pre : PhysExec q mm rt s (.running c) :=
      (step_mov code.head).trans ((step_alu ca.head).trans (cmpZero (v := v) cb.head rfl))
    have zf : c.flags.zf = true ↔ v.toNat = 0 := cmp_eq v 0
    have keep (test : c.flags.holds cc = true)
        (eq : (Kernel.select op minimum).eval lane (s.gprs.get .rax) (s.gprs.get .rcx) =
          s.gprs.get .rax) :
        ∃ t, Fragment mm rt q s t 5 s.mem [] ∧
          t.gprs.get .rax = (Kernel.select op minimum).eval lane (s.gprs.get .rax) (s.gprs.get .rcx) :=
      ⟨_,⟨pre.trans (step_cond_true jump.head rfl test),rfl,rfl,rfl,rfl,rfl,rfl⟩,eq.symm⟩
    have take (test : c.flags.holds cc = false)
        (eq : (Kernel.select op minimum).eval lane (s.gprs.get .rax) (s.gprs.get .rcx) =
          s.gprs.get .rcx) :
        ∃ t, Fragment mm rt q s t 5 s.mem [] ∧
          t.gprs.get .rax = (Kernel.select op minimum).eval lane (s.gprs.get .rax) (s.gprs.get .rcx) :=
      ⟨_,⟨pre.trans ((step_cond_false jump.head rfl test).trans (step_mov last.head)),
        rfl,rfl,rfl,rfl,rfl,rfl⟩,eq.symm⟩
    have no {f : Flags} (h : f.zf = true) : f.holds .ne = false := by rw [Flags.holds,h]; rfl
    have yes {f : Flags} (h : f.zf = false) : f.holds .ne = true := by rw [Flags.holds,h]; rfl
    cases minimum
    · by_cases eq : v.toNat = 0
      · exact keep (zf.mpr eq) (ite_eq_left eq)
      · exact take (Bool.eq_false_iff.mpr (mt zf.mp eq)) (ite_eq_right eq)
    · by_cases eq : v.toNat = 0
      · exact take (no (f := c.flags) (zf.mpr eq)) (ite_eq_right (not_not_intro eq))
      · exact keep (yes (f := c.flags) (Bool.eq_false_iff.mpr (mt zf.mp eq))) (ite_eq_left eq)


def offset (sh : SimdShape) (i : Nat) := i * sh.lane.byteWidth

theorem succOff (sh : SimdShape) (i : Nat) :
    offset sh (i+1) = offset sh i + sh.lane.byteWidth := Nat.succ_mul _ _

structure At (sh : SimdShape) (m : PhysMem) (base i : Nat) (v : UInt64) : Prop where
  bytes : BytesAt m (base+offset sh i) (encodeLE sh.lane v)
  fits : base+offset sh i+sh.lane.byteWidth ≤ 2^64
  norm : sh.lane.trunc64 v = v

theorem At.load {j dst} (a : At sh s.mem s.sp j v)
    (fetch : q.fetch s.pc = some (.loadMem sh.lane dst .rsp (.ofNat (offset sh j)))) :
    PhysExec q mm rt s (.running (s.advance.setGpr dst v)) := by
  have e := step_loadMem (mm := mm) (rt := rt) fetch (spWord s) a.bytes a.fits
  rwa [a.norm] at e

theorem At.after {i j} (a : At sh m base j v) (lt : i < j) (w : UInt64) :
    At sh (m.writeSharedBytes (base+offset sh i) (encodeLE sh.lane w)) base j v := by
  refine ⟨?_,a.fits,a.norm⟩
  intro k byte hit
  apply Eq.trans _ (a.bytes k byte hit)
  apply PhysMem.writeBytes_outside
  rw [encodeLE_length,Nat.add_assoc base (offset sh i),← succOff]
  exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _)
    (Nat.le_add_right _ _))

theorem laneAt {i} (rd : BytesAt m base (encodeSimdBytes sh lanes))
    (fit : base+(encodeSimdBytes sh lanes).length ≤ 2^64)
    (ok : ∀ w ∈ lanes, sh.lane.trunc64 w = w) (get : lanes[i]? = some v) :
    At sh m base i v := by
  induction lanes generalizing base i with
  | nil => cases i <;> cases get
  | cons w ws ih =>
    rw [encodeSimdBytes] at rd fit
    rw [List.length_append,encodeLE_length,← Nat.add_assoc] at fit
    obtain ⟨head,tail⟩ := rd.split
    obtain ⟨hw,hws⟩ := List.forall_mem_cons.mp ok
    cases i with
    | zero =>
      cases get
      exact ⟨by rw [show offset sh 0 = 0 from Nat.zero_mul _]; exact head,by rw [show offset sh 0 = 0 from Nat.zero_mul _]; exact Nat.le_trans (Nat.le_add_right _ _) fit,hw⟩
    | succ i =>
      rw [encodeLE_length] at tail
      obtain ⟨bytes,hi,trunc⟩ := ih tail fit hws (i := i) get
      rw [Nat.add_right_comm base] at bytes hi
      refine ⟨?_,?_,trunc⟩ <;> rw [succOff,← Nat.add_assoc] <;> assumption

inductive Pass where
  | splat (v : UInt64)
  | shift (op : SimdShiftOp) (amt : UInt64)
  | bin (op : SimdBinOp)

def Pass.ready (p : Pass) (s : PhysState) : Prop :=
  match p with
  | .splat v => s.gprs.get .rax = v
  | .shift _ amt => s.gprs.get .rcx = amt
  | .bin _ => True

def left (op : SimdBinOp) (j : Nat) := if op = .hadd then 2*j else j
def right (sh : SimdShape) (op : SimdBinOp) (j : Nat) :=
  if op = .hadd then 2*j+1 else sh.laneCount+j

inductive Input (sh : SimdShape) (m : PhysMem) (base j : Nat) : Pass → UInt64 → Prop where
  | splat {v : UInt64} : Input sh m base j (.splat v) v
  | shift {v : UInt64} {amt op} : At sh m base j v →
      Input sh m base j (.shift op amt) (evalAluOp (shiftOp op) sh.lane v amt)
  | bin {v w : UInt64} {op} :
      At sh m base (left op j) v → At sh m base (right sh op j) w →
      Input sh m base j (.bin op) (bin sh op v w)

theorem Input.after {i j p} (a : Input sh m base j p v) (lt : i < j) (w : UInt64) :
    Input sh (m.writeSharedBytes (base+offset sh i) (encodeLE sh.lane w)) base j p v := by
  cases a with
  | splat => exact .splat
  | shift r => exact .shift (r.after lt w)
  | @bin _ _ op x y =>
    have le : j ≤ 2*j := by rw [Nat.two_mul]; exact Nat.le_add_right _ _
    have hl : j ≤ left op j := by unfold left; split <;> first | exact le | exact Nat.le_refl _
    have hr : j ≤ right sh op j := by
      unfold right
      split
      · exact Nat.le_succ_of_le le
      · exact Nat.le_add_left _ _
    exact .bin (x.after (Nat.lt_of_lt_of_le lt hl) w) (y.after (Nat.lt_of_lt_of_le lt hr) w)

def Pass.body (p : Pass) (sh : SimdShape) (i : Nat) (pc : PC) : List PhysInstr :=
  let load := fun r j => PhysInstr.loadMem sh.lane r .rsp (.ofNat (offset sh j))
  match p with
  | .splat _ => []
  | .shift op _ => [load .rax i,.alu (shiftOp op) sh.lane .rax .rcx]
  | .bin op => [load .rax (left op i),load .rcx (right sh op i)] ++
      (kernel op).code sh.lane (pc.1,pc.2+2)

def Pass.code (p : Pass) (sh : SimdShape) (i : Nat) (pc : PC) :=
  p.body sh i pc ++ [.storeMem sh.lane .rsp (.ofNat (offset sh i)) .rax]

theorem Input.compute {j p} (a : Input sh s.mem s.sp j p v) (reg : p.ready s)
    (code : AtCode q s (p.body sh j s.pc)) :
    ∃ t, Fragment mm rt q s t (p.body sh j s.pc).length s.mem [] ∧
      t.gprs.get .rax = v ∧ p.ready t := by
  cases a with
  | splat => exact ⟨s,⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩,reg,reg⟩
  | @shift v amt op src =>
    change s.gprs.get .rcx = amt at reg
    subst amt
    rw [Pass.body] at code
    exact ⟨_,⟨(src.load code.head).trans (step_alu (code.tail rfl).head),
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  | @bin v w op rx ry =>
    rw [Pass.body] at code
    let a := s.advance.setGpr .rax v
    let b := a.advance.setGpr .rcx w
    have ry' : At sh a.mem a.sp (right sh op j) w := ry
    have pre : Fragment mm rt q s b 2 s.mem [] :=
      ⟨(rx.load code.left.head).trans (ry'.load (code.left.tail rfl).head),rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨t,f,eq⟩ := (kernel op).run (mm := mm) (rt := rt) (q := q) (s := b) sh.lane
      (code.right pre.pc)
    rw [Pass.body,List.length_append,← bin_eq (sh := sh) op rx.norm ry.norm]
    exact ⟨t,pre.join f,eq,True.intro⟩


theorem Input.run {j p} (a : Input sh s.mem s.sp j p v) (reg : p.ready s)
    (space : s.mem.writable (s.sp+offset sh j) sh.lane.byteWidth = true)
    (code : AtCode q s (p.code sh j s.pc)) :
    ∃ t, Fragment mm rt q s t (p.code sh j s.pc).length
      (s.mem.writeSharedBytes (s.sp+offset sh j) (encodeLE sh.lane v)) [] ∧ p.ready t := by
  unfold Pass.code at code ⊢
  obtain ⟨t,f,rax,keep⟩ := a.compute (mm := mm) (rt := rt) reg code.left
  have sp : t.gprs.get .rsp = UInt64.ofNat s.sp := (spWord t).trans (congrArg _ f.sp)
  have last := step_storeMem (mm := mm) (rt := rt) (code.right f.pc).head sp rax
    (by rw [f.mem]; exact space)
  rw [List.length_append]
  refine ⟨_,f.join ⟨last,rfl,rfl,rfl,rfl,?_,rfl⟩,?_⟩
  · exact congrArg (fun m : PhysMem => m.writeSharedBytes _ _) f.mem
  · cases p <;> exact keep

def bump (pc : PC) (n : Nat) : PC := (pc.1,pc.2+n)

def sweep (p : Pass) (sh : SimdShape) : Nat → Nat → PC → List PhysInstr
  | 0, _, _ => []
  | n+1, i, pc =>
    let head := p.code sh i pc
    head ++ sweep p sh n (i+1) (bump pc head.length)

theorem runSweep {j} {p : Pass}
    (ready : p.ready s)
    (inputs : ∀ i w, lanes[i]? = some w → Input sh s.mem s.sp (j+i) p w)
    (space : s.mem.writable (s.sp+offset sh j) (encodeSimdBytes sh lanes).length = true)
    (code : AtCode q s (sweep p sh lanes.length j s.pc)) :
    ∃ t, Fragment mm rt q s t (sweep p sh lanes.length j s.pc).length
      (s.mem.writeSharedBytes (s.sp+offset sh j) (encodeSimdBytes sh lanes)) [] := by
  induction lanes generalizing s j with
  | nil => exact ⟨s,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons w ws ih =>
    rw [List.length_cons,sweep] at code ⊢
    rw [encodeSimdBytes,List.length_append,encodeLE_length] at space
    have first := PhysMem.subrange (i := 0) space
      (show 0 + sh.lane.byteWidth ≤ _ by rw [Nat.zero_add]; exact Nat.le_add_right _ _)
    have rest := PhysMem.subrange space (Nat.le_refl _)
    obtain ⟨t,f,keep⟩ := (inputs 0 w rfl).run (mm := mm) (rt := rt) ready first code.left
    have step : t.sp + offset sh (j+1) = s.sp + offset sh j + sh.lane.byteWidth := by
      rw [f.sp,succOff,Nat.add_assoc]
    have tail : AtCode q t (sweep p sh ws.length (j+1) t.pc) := by
      rw [f.pc]
      exact code.right f.pc
    obtain ⟨u,g⟩ := ih keep (fun i v hit => by
      rw [f.mem,f.sp,Nat.add_right_comm j]
      exact (inputs (i+1) v hit).after (Nat.lt_add_of_pos_right (Nat.zero_lt_succ i)) w)
      (by rw [step,f.mem]; exact rest) tail
    rw [f.mem,step,f.pc] at g
    rw [List.length_append,encodeSimdBytes,write_append,encodeLE_length]
    exact ⟨u,f.join g⟩


private theorem zipAt {α β γ : Type} {f : α → β → γ} {xs ys z} {i : Nat}
    (hit : (List.zipWith f xs ys)[i]? = some z) :
    ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ z = f x y := by
  induction xs generalizing i ys with
  | nil => cases i <;> cases hit
  | cons x xs ih =>
    cases ys with
    | nil => cases i <;> cases hit
    | cons y ys =>
      cases i with
      | zero => cases hit; exact ⟨x,y,rfl,rfl,rfl⟩
      | succ i => exact ih (i := i) (ys := ys) hit

private theorem pairAt {i n} (hit : (pairSums sh lanes)[i]? = some n) :
    ∃ x y, lanes[2*i]? = some x ∧ lanes[2*i+1]? = some y ∧ n = binLane sh .hadd x y := by
  induction i generalizing lanes with
  | zero =>
    match lanes with
    | [] | [_] => cases hit
    | x::y::_ => cases hit; exact ⟨x,y,rfl,rfl,rfl⟩
  | succ i ih =>
    match lanes with
    | [] | [_] => cases hit
    | _::_::tail =>
      rw [Nat.mul_succ]
      exact ih (lanes := tail) hit

def Staged (sh : SimdShape) (m : PhysMem) (base start : Nat) (lanes : List UInt64) :=
  ∀ i w, lanes[i]? = some w → At sh m base (start+i) w

theorem staged {start}
    (rd : BytesAt m (base+offset sh start) (encodeSimdBytes sh lanes))
    (fit : base+offset sh start+sh.byteSize ≤ 2^64) (wf : SimdValWf sh lanes) :
    Staged sh m base start lanes := by
  intro i w get
  have e := laneAt rd (by rw [encodeSimdBytes_length wf]; exact fit) wf.2 get
  obtain ⟨b,h,t⟩ := e
  have eq : base+offset sh (start+i) = base+offset sh start+offset sh i := by
    unfold offset; rw [Nat.add_mul,Nat.add_assoc]
  exact ⟨by rw [eq]; exact b,by rw [eq]; exact h,t⟩

theorem binaryInputs {op a b}
    (eval : simdBinOp op sh a b = some lanes)
    (sa : Staged sh m base 0 a) (sb : Staged sh m base sh.laneCount b) :
    ∀ i v, lanes[i]? = some v → Input sh m base (0+i) (.bin op) v := by
  unfold simdBinOp at eval
  split at eval
  · rename_i ok
    obtain ⟨va,vb⟩ := Bool.and_eq_true_iff.mp ok
    split at eval
    · rename_i eq
      subst op
      cases eval
      intro i v hit
      rw [Nat.zero_add]
      rw [List.getElem?_map] at hit
      have len := pairSums_length sh a _
        ((wfVec_iff.mp va).1.trans sh.laneCount_even.symm)
      cases Nat.decLt i (sh.laneCount/2) with
      | isTrue lt =>
        rw [List.getElem?_append_left (len.symm ▸ lt)] at hit
        cases e : (pairSums sh a)[i]? <;> rw [e] at hit <;> cases hit
        obtain ⟨x,y,l,r,eq⟩ := pairAt e
        cases eq
        apply Input.bin (v := x) (w := y)
        · have atL := sa _ _ l; rw [Nat.zero_add] at atL; exact atL
        · have atR := sa _ _ r; rw [Nat.zero_add] at atR; exact atR
      | isFalse ge =>
        have le := Nat.le_of_not_lt ge
        rw [List.getElem?_append_right (len.symm ▸ le),len] at hit
        cases e : (pairSums sh b)[i-sh.laneCount/2]? <;> rw [e] at hit <;> cases hit
        obtain ⟨x,y,l,r,eq⟩ := pairAt e
        have index : sh.laneCount + 2*(i-sh.laneCount/2) = 2*i := by
          have half : sh.laneCount = 2*(sh.laneCount/2) := by
            rw [Nat.two_mul,sh.laneCount_even]
          exact (congrArg (· + 2*(i-sh.laneCount/2)) half).trans
            (by rw [← Nat.mul_add,Nat.add_sub_of_le le])
        cases eq
        apply Input.bin (v := x) (w := y)
        · have e := sb _ _ l; rw [index] at e; exact e
        · have e := sb _ _ r; rw [← Nat.add_assoc,index] at e; exact e
    · rename_i ne
      cases eval
      intro i v hit
      obtain ⟨x,y,l,r,rfl⟩ := zipAt hit
      apply Input.bin (v := x) (w := y)
      · rw [left,ite_eq_right ne]; exact sa _ _ l
      · rw [right,ite_eq_right ne,Nat.zero_add]; exact sb _ _ r
  · contradiction

theorem shiftInputs {op a amt}
    (eval : simdShift op sh a amt = some lanes) (sa : Staged sh m base 0 a) :
    ∀ i v, lanes[i]? = some v → Input sh m base (0+i) (.shift op amt) v := by
  unfold simdShift at eval
  split at eval
  · cases eval
    intro i v hit
    rw [List.getElem?_map] at hit
    cases e : a[i]? <;> rw [e] at hit <;> cases hit
    have src := sa _ _ e
    rw [Function.comp_apply,← shift (sh := sh) op src.norm amt]
    exact .shift src
  · contradiction


def sweepCode (p : Pass) (sh : SimdShape) (pre : List PhysInstr) (pc : PC)
    (u : Out) (d : VReg) :=
  (pre ++ sweep p sh sh.laneCount 0 (bump pc pre.length)) ++ stageCode false u d 0

theorem finishSweep {pre p t m}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (sweepCode p sh pre s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (wf : SimdValWf sh lanes)
    (before : Fragment mm rt q s t pre.length m [])
    (work : WorkFrame z r.heap s t) (room : Scratch r.heap t sh.byteSize)
    (ready : p.ready t)
    (inputs : ∀ i w, lanes[i]? = some w → Input sh t.mem t.sp (0+i) p w) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have pc : t.pc = bump s.pc pre.length := before.pc
  have code := link.code.left.right before.pc
  rw [← pc,← wf.1] at code
  obtain ⟨v,f⟩ := runSweep (mm := mm) (rt := rt) ready inputs
    (by rw [encodeSimdBytes_length wf,zero]; exact room.1) code
  rw [wf.1,pc,zero] at f
  have frame := WorkFrame.write (t := v) work.heap room (Nat.le_of_eq (encodeSimdBytes_length wf)) f.mem
  have final : WorkFrame z r.heap s v := by
    refine ⟨frame.heap,frame.code.trans work.code,?_,frame.spills.trans work.spills⟩
    intro c hit
    exact (frame.saved _ (by rw [before.callers]; exact hit)).trans (work.saved _ hit)
  refine b.vector (m := t.mem.writeSharedBytes t.sp (encodeSimdBytes sh lanes)) link slot wf ?_ final ?_ ?_
  · rw [List.length_append]
    exact before.join f
  · rw [f.mem,f.sp]; exact BytesAt.written _ _ _
  · rw [f.sp]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp room.1).1

theorem splat {feat}
    (hx : RawMachine.word r x = some v) (norm : sh.lane.trunc64 v = v)
    (b : BodyAt z prog q r s a (.pure (.simd (.splat sh) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.splat sh) feat) [x] d) u
      (sweepCode (.splat v) sh [.loadPrivateSpill x .rax] s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh (simdSplat sh v))) next := by
  let t := s.advance.setGpr .rax v
  have before : Fragment mm rt q s t 1 s.mem [] :=
    ⟨step_loadPrivateSpill link.code.left.left.head (read_word b.regs hx),rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine finishSweep b link slot (simdSplat_wf sh v) before
    ⟨b.sim.heap,rfl,fun _ _ => rfl,rfl⟩ room rfl ?_
  intro j w hit
  rw [simdSplat,List.getElem?_replicate,norm] at hit
  split at hit <;> cases hit
  exact .splat

theorem oneStage {t : PhysState} {n} (image : SeedHeap h s.mem z) (room : Scratch h s n)
    (size : bs.length = n)
    (sp : t.sp = s.sp) (cs : t.callers = s.callers)
    (eq : t.mem = s.mem.writeSharedBytes s.sp bs) :
    WorkFrame z h s t ∧ Scratch h t n ∧ BytesAt t.mem t.sp bs := by
  refine ⟨WorkFrame.write image room (Nat.le_of_eq size) eq,?_,?_⟩
  · unfold Scratch
    rw [eq,sp,cs]
    exact room
  · rw [eq,sp]; exact BytesAt.written _ _ _

theorem shifting {op feat aVals amt}
    (hx : r.regs.find? x = some (.vec sh aVals)) (hy : RawMachine.word r y = some amt)
    (eval : simdShift op sh aVals amt = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.shift op sh) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.shift op sh) feat) [x,y] d) u
      (sweepCode (.shift op amt) sh (stageCode true a.cursor x 0 ++ [.loadPrivateSpill y .rcx])
        s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  have code := link.code.left.left
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs hx room.1 code.left
  let p := t.advance.setGpr .rcx amt
  have g : Fragment mm rt q t p 1 t.mem [] :=
    ⟨step_loadPrivateSpill (code.right f.pc).head (by rw [f.mem]; exact (read_word b.regs hy : Read s.mem y amt)),
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  have wf : SimdValWf sh aVals := (b.regs _ _ hx).2.1
  obtain ⟨work,space,bytes⟩ := oneStage (t := p) b.sim.heap room (encodeSimdBytes_length wf)
    f.sp f.callers f.mem
  refine finishSweep (t := p) (m := t.mem) b link slot (simdShift_wf eval) ?_ work space rfl
    (shiftInputs eval (staged ?_ ?_ wf))
  · rw [List.length_append]; exact f.join g
  · rw [show offset sh 0 = 0 from Nat.zero_mul _]; exact bytes
  · rw [show offset sh 0 = 0 from Nat.zero_mul _]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1


theorem binary {op feat as bs}
    (hx : r.regs.find? x = some (.vec sh as)) (hy : r.regs.find? y = some (.vec sh bs))
    (eval : simdBinOp op sh as bs = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.bin op sh) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.bin op sh) feat) [x,y] d) u
      (sweepCode (.bin op) sh (stageCode true a.cursor x 0 ++ stageCode true a.cursor y sh.byteSize)
        s.pc u d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s (sh.byteSize+sh.byteSize)) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  have code := link.code.left.left
  have first := PhysMem.subrange (i := 0) room.1
    (show 0 + sh.byteSize ≤ _ by rw [Nat.zero_add]; exact Nat.le_add_right _ _)
  have rest := PhysMem.subrange room.1 (Nat.le_refl _)
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs hx first code.left
  have regs : SeedRegs r.heap r.regs t.mem a.cursor :=
    (StableBlocks.refl _).regs b.regs (by rw [f.mem]; rfl)
  obtain ⟨p,g,_⟩ := stageIn (mm := mm) (rt := rt) regs hy
    (by rw [f.sp,f.mem]; exact rest) (code.right f.pc)
  have wa : SimdValWf sh as := (b.regs _ _ hx).2.1
  have wb : SimdValWf sh bs := (b.regs _ _ hy).2.1
  let bytes := encodeSimdBytes sh as ++ encodeSimdBytes sh bs
  have sz : bytes.length = sh.byteSize+sh.byteSize := by
    unfold bytes
    rw [List.length_append,encodeSimdBytes_length wa,encodeSimdBytes_length wb]
  have pre := f.join g
  have eq : p.mem = s.mem.writeSharedBytes s.sp bytes := by
    unfold bytes
    rw [g.mem,f.sp,f.mem,write_append,encodeSimdBytes_length wa,Nat.add_zero]
  obtain ⟨work,space,atB⟩ := oneStage b.sim.heap room sz pre.sp pre.callers eq
  have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1
  rw [← Nat.add_assoc] at fit
  have le : sh.byteSize ≤ sh.byteSize+sh.byteSize := Nat.le_add_right _ _
  have small : Scratch r.heap p sh.byteSize := by
    refine ⟨by rw [eq,pre.sp]; exact first,?_,?_⟩
    · intro l block get live
      exact (space.2.1 l block get live).imp_right (Nat.le_trans (Nat.add_le_add_left le _))
    · intro c hit
      exact (space.2.2 c hit).imp_right (Nat.le_trans (Nat.add_le_add_left le _))
  obtain ⟨readA,readB⟩ := BytesAt.split atB
  rw [encodeSimdBytes_length wa] at readB
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have full : offset sh sh.laneCount = sh.byteSize := sh.laneCount_mul_byteWidth
  refine finishSweep (t := p) (m := t.mem.writeSharedBytes (t.sp+sh.byteSize) (encodeSimdBytes sh bs)) b link slot (simdBinOp_wf eval) ?_ work small True.intro
    (binaryInputs eval (staged ?_ ?_ wa) (staged ?_ ?_ wb))
  · rw [List.length_append]; exact pre
  · rw [zero]; exact readA
  · rw [zero]; exact Nat.le_trans (Nat.le_add_right _ _) fit
  · rw [full]; exact readB
  · rw [full]; exact fit


/-- A scalar result reads the staged image without any additional shared write. -/
theorem scalar {ys}
    (b : BodyAt z prog q r s a i next)
    (link : StepLink prog q s a i u (stageCode true a.cursor x 0 ++ ys))
    (src : r.regs.find? x = some (.vec sh lanes))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize)
    (finish : ∀ t : PhysState, Staged sh t.mem t.sp 0 lanes →
      Executes mm rt q t ys (setSlot t.mem d v)) :
    SimNext z prog q mm rt s (RawMachine.put r d (.word v)) next := by
  obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs src room.1 link.code.left
  have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
  obtain ⟨work,space,bytes⟩ := oneStage b.sim.heap room (encodeSimdBytes_length wf)
    f.sp f.callers f.mem
  have zero : offset sh 0 = 0 := Nat.zero_mul _
  have ok := staged (base := t.sp) (start := 0) (m := t.mem)
    (by rw [zero]; exact bytes)
    (by rw [zero]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1) wf
  obtain ⟨p,g⟩ := finish t ok (link.code.right f.pc)
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs work.spills
  refine b.memory (m := setSlot t.mem d v) link ?_ (.refl _) (work.heap.spills _)
    (regs.word slot v) b.cells work.code work.saved
  intro _
  rw [List.length_append]
  exact ⟨p,f.join g⟩

def extractCode (out : Out) (sh : SimdShape) (x j d : Nat) :=
  stageCode true out x 0 ++
    [.loadMem sh.lane .rax .rsp (.ofNat (offset sh j)),.storePrivateSpill d .rax]

theorem extract {feat j}
    (src : r.regs.find? x = some (.vec sh lanes)) (eval : simdExtractLane sh lanes j = some v)
    (b : BodyAt z prog q r s a (.pure (.simd (.extract sh j) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.extract sh j) feat) [x] d) u
      (extractCode a.cursor sh x j d))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize) :
    SimNext z prog q mm rt s (RawMachine.put r d (.word v)) next := by
  unfold simdExtractLane at eval
  split at eval
  · apply scalar b link src slot room
    intro t ready code
    have load := ready j v eval
    rw [Nat.zero_add] at load
    exact ⟨_,(load.load code.head).trans (step_storePrivateSpill (code.tail rfl).head),
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

def sumCode (sh : SimdShape) (d : VReg) : Nat → Nat → List PhysInstr
  | 0,_ => [.storePrivateSpill d .rax]
  | n+1,i => .loadMem sh.lane .rcx .rsp (.ofNat (offset sh i)) ::
      .alu .add sh.lane .rax .rcx :: sumCode sh d n (i+1)

private theorem addWrap (sh : SimdShape) (v w : UInt64) :
    evalAluOp .add sh.lane v w = sh.wrap (v.toNat+w.toNat) := by
  dsimp only [evalAluOp]
  rw [Nat.add_mod_mod,Nat.mod_add_mod]
  rfl

private theorem zero_norm (k : IntWidth) : k.trunc64 0 = 0 := by
  unfold IntWidth.trunc64
  rw [show (0 : UInt64).toNat = 0 from rfl,Nat.zero_mod]
  rfl

theorem sumRun {j} (st : Staged sh s.mem s.sp j lanes) (d : VReg)
    (norm : sh.lane.trunc64 (s.gprs.get .rax) = s.gprs.get .rax) :
    Executes mm rt q s (sumCode sh d lanes.length j)
      (setSlot s.mem d (sh.wrap ((s.gprs.get .rax).toNat + laneSum lanes))) := by
  induction lanes generalizing s j with
  | nil =>
    intro code
    rw [List.length_nil,sumCode] at code
    refine ⟨_,step_storePrivateSpill code.head,rfl,rfl,rfl,rfl,?_,rfl⟩
    change setSlot s.mem d (s.gprs.get .rax) = setSlot s.mem d (sh.lane.trunc64 (s.gprs.get .rax))
    rw [norm]
  | cons w ws ih =>
    intro code
    rw [List.length_cons,sumCode] at code ⊢
    let a := s.advance.setGpr .rcx w
    let b := {a.advance.setGpr .rax (evalAluOp .add sh.lane (s.gprs.get .rax) w)
      with flagsValid := false}
    have mid := code.tail (t := a) rfl
    have pre : PhysExec q mm rt s (.running b) :=
      ((st 0 w rfl).load code.head).trans (step_alu mid.head)
    have rest : Staged sh b.mem b.sp (j+1) ws := by
      intro i v hit
      rw [Nat.add_right_comm j]
      exact st (i+1) _ hit
    obtain ⟨t,f⟩ := ih rest (by
      change sh.lane.trunc64 (evalAluOp .add sh.lane _ _) = evalAluOp .add sh.lane _ _
      rw [addWrap]; exact sh.wrap_trunc _) (mid.tail (t := b) rfl)
    refine ⟨t,pre.trans f.run,?_,f.sp,f.bp,f.callers,?_,f.trace⟩
    · rw [f.pc,List.length_cons,List.length_cons]
      exact congrArg (Prod.mk s.pc.1) (Nat.add_right_comm _ 2 _)
    · rw [f.mem]
      change setSlot s.mem d (sh.wrap ((evalAluOp .add sh.lane (s.gprs.get .rax) w).toNat +
        laneSum ws)) = setSlot s.mem d (sh.wrap
          ((s.gprs.get .rax).toNat + (w.toNat + laneSum ws)))
      rw [addWrap,SimdShape.wrap_toNat,← Nat.add_assoc]
      unfold SimdShape.wrap
      rw [Nat.mod_add_mod]

def hsumCode (out : Out) (sh : SimdShape) (x d : VReg) :=
  stageCode true out x 0 ++ (.movImm .rax 0 :: sumCode sh d sh.laneCount 0)

theorem hsum {feat}
    (src : r.regs.find? x = some (.vec sh lanes)) (eval : simdHsum sh lanes = some v)
    (b : BodyAt z prog q r s a (.pure (.simd (.hsum sh) feat) [x] d) next)
    (link : StepLink prog q s a (.pure (.simd (.hsum sh) feat) [x] d) u
      (hsumCode a.cursor sh x d))
    (slot : SlotUpdate a.cursor u d [d]) (room : Scratch r.heap s sh.byteSize) :
    SimNext z prog q mm rt s (RawMachine.put r d (.word v)) next := by
  have wf : SimdValWf sh lanes := (b.regs _ _ src).2.1
  rw [simdHsum,ite_eq_left (wfVec_iff.mpr wf)] at eval
  cases eval
  apply scalar b link src slot room
  intro t ready code
  rw [← wf.1] at code ⊢
  let a := t.advance.setGpr .rax 0
  obtain ⟨u,f⟩ := sumRun (mm := mm) (rt := rt) (q := q) (s := a) ready d
    (by change sh.lane.trunc64 0 = 0; exact zero_norm _) (code.tail rfl)
  refine ⟨u,(step_movImm code.head).trans f.run,?_,f.sp,f.bp,f.callers,?_,f.trace⟩
  · rw [f.pc]; exact congrArg (Prod.mk t.pc.1) (Nat.add_right_comm _ 1 _)
  · rw [f.mem,show (a.gprs.get .rax).toNat = 0 from rfl,Nat.zero_add]
    rfl


private theorem bytesAppend (a : BytesAt m base bs) (b : BytesAt m (base+bs.length) cs) :
    BytesAt m base (bs ++ cs) := by
  intro i v hit
  cases Nat.decLt i bs.length with
  | isTrue lt =>
    rw [List.getElem?_append_left lt] at hit
    exact a i v hit
  | isFalse ge =>
    have le := Nat.le_of_not_lt ge
    rw [List.getElem?_append_right le] at hit
    have e := b _ _ hit
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at e

private theorem updateLane {j : Nat} (rd : BytesAt m base (encodeSimdBytes sh lanes))
    (ok : j < lanes.length) (v : UInt64) :
    BytesAt (m.writeSharedBytes (base+offset sh j) (encodeLE sh.lane v)) base
      (encodeSimdBytes sh (lanes.set j v)) := by
  induction lanes generalizing base j with
  | nil => cases ok
  | cons w ws ih =>
    rw [encodeSimdBytes] at rd
    obtain ⟨head,tail⟩ := rd.split
    rw [encodeLE_length] at tail
    cases j with
    | zero =>
      rw [show offset sh 0 = 0 from Nat.zero_mul _,Nat.add_zero]
      change BytesAt _ _ (encodeLE sh.lane v ++ encodeSimdBytes sh ws)
      apply bytesAppend (BytesAt.written _ _ _)
      rw [encodeLE_length]
      intro i b hit
      exact (PhysMem.writeBytes_outside _ _ _ _
        (.inr (by rw [encodeLE_length]; exact Nat.le_add_right _ _))).trans (tail i b hit)
    | succ j =>
      rw [succOff,Nat.add_comm (offset sh j),← Nat.add_assoc]
      change BytesAt _ _ (encodeLE sh.lane w ++ encodeSimdBytes sh (ws.set j v))
      apply bytesAppend
      · intro i b hit
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
        rw [encodeLE_length] at lt
        exact (PhysMem.writeBytes_outside _ _ _ _ (.inl
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (Nat.le_add_right _ _)))).trans
            (head i b hit)
      · rw [encodeLE_length]; exact ih tail (Nat.lt_of_succ_lt_succ ok)

def insertCode (out u : Out) (sh : SimdShape) (x y j d : Nat) :=
  (stageCode true out x 0 ++ [.loadPrivateSpill y .rax,
    .storeMem sh.lane .rsp (.ofNat (offset sh j)) .rax]) ++ stageCode false u d 0

theorem insert {feat j vals}
    (src : r.regs.find? x = some (.vec sh vals)) (hy : RawMachine.word r y = some v)
    (norm : sh.lane.trunc64 v = v) (eval : simdInsertLane sh vals j v = some lanes)
    (b : BodyAt z prog q r s a (.pure (.simd (.insert sh j) feat) [x,y] d) next)
    (link : StepLink prog q s a (.pure (.simd (.insert sh j) feat) [x,y] d) u
      (insertCode a.cursor u sh x y j d))
    (slot : VectorSlot a.cursor u d sh) (room : Scratch r.heap s sh.byteSize) :
    SimNext z prog q mm rt s (RawMachine.put r d (.vec sh lanes)) next := by
  have wf := simdInsertLane_wf eval
  have valid : SimdValWf sh vals := (b.regs _ _ src).2.1
  unfold simdInsertLane at eval
  split at eval
  · rename_i ok
    rw [norm] at eval
    cases eval
    obtain ⟨t,f,_⟩ := stageIn (mm := mm) (rt := rt) b.regs src room.1 link.code.left.left
    obtain ⟨work,space,bytes⟩ := oneStage b.sim.heap room (encodeSimdBytes_length valid)
      f.sp f.callers f.mem
    have fit : offset sh j + sh.lane.byteWidth ≤ sh.byteSize := by
      rw [← succOff]
      exact Nat.le_trans (Nat.mul_le_mul_right _ ok.2) (Nat.le_of_eq sh.laneCount_mul_byteWidth)
    have code := link.code.left.right f.pc
    let a := t.advance.setGpr .rax v
    have rd : Read t.mem y v := by rw [f.mem]; exact (read_word b.regs hy : Read s.mem y v)
    have store := step_storeMem (mm := mm) (rt := rt) (code.tail (t := a) rfl).head
      (spWord t) (v := v) rfl (PhysMem.subrange space.1 fit)
    let m := t.mem.writeSharedBytes (t.sp+offset sh j) (encodeLE sh.lane v)
    let p := {a.advance with mem := m}
    have after : Fragment mm rt q t p 2 m [] :=
      ⟨(step_loadPrivateSpill code.head rd).trans store,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have bound : t.sp+offset sh j+(encodeLE sh.lane v).length ≤ t.sp+sh.byteSize := by
      rw [encodeLE_length,Nat.add_assoc]; exact Nat.add_le_add_left fit _
    have frame : WorkFrame z r.heap s p := by
      refine ⟨work.heap.scratch space.2.1 (Nat.le_add_right _ _) bound,work.code,?_,work.spills⟩
      have clear : ClearOf s.callers (t.sp+offset sh j) (encodeLE sh.lane v).length := by
        intro c hit
        exact (space.2.2 c (by rw [f.callers]; exact hit)).imp
          (fun le => Nat.le_trans le (Nat.le_add_right _ _)) (Nat.le_trans bound)
      exact fun _ hit => (clear.saved t.mem _ hit).trans (work.saved _ hit)
    refine b.vector (m := m) link slot wf ?_ frame
      (updateLane bytes (by rw [valid.1]; exact ok.2) v)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp space.1).1)
    rw [List.length_append]
    exact f.join after
  · contradiction

end Lane


/-- Operational inputs and patched code at a SIMD site. The operand lengths
and lane normal forms of vectors come from SeedRegs. -/
inductive SimdLayout (r : RawState) (s : PhysState) (out u : Out) (d : VReg) :
    SimdOp → List VReg → List PhysInstr → Prop where
  | bin {x y : VReg} {sh : SimdShape} {op as result} {bs : List UInt64} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.vec sh bs) →
      simdBinOp op sh as bs = some result → VectorSlot out u d sh →
      Scratch r.heap s (sh.byteSize+sh.byteSize) →
      SimdLayout r s out u d (.bin op sh) [x,y]
        (Lane.sweepCode (.bin op) sh (stageCode true out x 0 ++ stageCode true out y sh.byteSize)
          s.pc u d)
  | shift {x y : VReg} {sh : SimdShape} {op as amt result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word amt) →
      simdShift op sh as amt = some result → VectorSlot out u d sh → Scratch r.heap s sh.byteSize →
      SimdLayout r s out u d (.shift op sh) [x,y]
        (Lane.sweepCode (.shift op amt) sh (stageCode true out x 0 ++ [.loadPrivateSpill y .rcx])
          s.pc u d)
  | splat {x : VReg} {sh : SimdShape} {v : UInt64} :
      r.regs.find? x = some (.word v) → sh.lane.trunc64 v = v →
      VectorSlot out u d sh → Scratch r.heap s sh.byteSize →
      SimdLayout r s out u d (.splat sh) [x]
        (Lane.sweepCode (.splat v) sh [.loadPrivateSpill x .rax] s.pc u d)
  | extract {x : VReg} {sh : SimdShape} {as j result} :
      r.regs.find? x = some (.vec sh as) → simdExtractLane sh as j = some result →
      SlotUpdate out u d [d] → Scratch r.heap s sh.byteSize →
      SimdLayout r s out u d (.extract sh j) [x] (Lane.extractCode out sh x j d)
  | insert {x y : VReg} {sh : SimdShape} {v : UInt64} {as j result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word v) →
      sh.lane.trunc64 v = v → simdInsertLane sh as j v = some result →
      VectorSlot out u d sh → Scratch r.heap s sh.byteSize →
      SimdLayout r s out u d (.insert sh j) [x,y] (Lane.insertCode out u sh x y j d)
  | hsum {x : VReg} {sh : SimdShape} {as result} :
      r.regs.find? x = some (.vec sh as) → simdHsum sh as = some result →
      SlotUpdate out u d [d] → Scratch r.heap s sh.byteSize →
      SimdLayout r s out u d (.hsum sh) [x] (Lane.hsumCode out sh x d)

private theorem valuesOne {val} (hx : r.regs.find? x = some val) :
    RawMachine.values r [x] = some [val] := by
  rw [RawMachine.values,Verify.mapM_cons,hx]
  rfl

private theorem valuesTwo {a b} (hx : r.regs.find? x = some a) (hy : r.regs.find? y = some b) :
    RawMachine.values r [x,y] = some [a,b] := by
  rw [RawMachine.values,Verify.mapM_cons,hx,Verify.mapM_cons,hy]
  rfl

private theorem wordGet (hx : r.regs.find? x = some (.word v)) :
    RawMachine.word r x = some v := by rw [RawMachine.word,hx]; rfl

theorem sim_simd {op feat args}
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (link : StepLink prog q s a (.pure (.simd op feat) args d) u xs)
    (site : SimdLayout r s a.cursor u d op args xs) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.simd op feat) args).map (RawMachine.put r d)) := by
  rw [RawMachine.evalPure]
  cases site with
  | bin hx hy eval slot room =>
    refine ⟨_,?_,Lane.binary hx hy eval b link slot room⟩
    rw [valuesTwo hx hy]
    dsimp only [bind,Option.bind,RawMachine.evalSimdOp]
    rw [eval]
    rfl
  | shift hx hy eval slot room =>
    refine ⟨_,?_,Lane.shifting hx (wordGet hy) eval b link slot room⟩
    rw [valuesTwo hx hy]
    dsimp only [bind,Option.bind,RawMachine.evalSimdOp]
    rw [eval]
    rfl
  | splat hx norm slot room =>
    exact ⟨_,by rw [valuesOne hx]; rfl,Lane.splat (wordGet hx) norm b link slot room⟩
  | extract hx eval slot room =>
    refine ⟨_,?_,Lane.extract hx eval b link slot room⟩
    rw [valuesOne hx]
    dsimp only [bind,Option.bind,RawMachine.evalSimdOp]
    rw [eval]
    rfl
  | insert hx hy norm eval slot room =>
    refine ⟨_,?_,Lane.insert hx (wordGet hy) norm eval b link slot room⟩
    rw [valuesTwo hx hy]
    dsimp only [bind,Option.bind,RawMachine.evalSimdOp]
    rw [eval]
    rfl
  | hsum hx eval slot room =>
    refine ⟨_,?_,Lane.hsum hx eval b link slot room⟩
    rw [valuesOne hx]
    dsimp only [bind,Option.bind,RawMachine.evalSimdOp]
    rw [eval]
    rfl


/-! Linking is pointwise. Only patches at the requested index affect its
instruction. In particular a prefix may be linked against the final layout. -/
namespace SeedX86

def Out.cellsAt (o : Out) := if o.cells == 0 then o.work else alignUp o.work o.align

def Out.frame (o : Out) :=
  let used := o.cellsAt + o.cells + 8 * o.slots
  if o.align > 16 then alignUp used 16 else alignUp (used + 8) 16 - 8

def incoming (frame align off : Nat) (write : Bool) : PhysInstr :=
  let (base, disp) := if align > 16 then (X86Reg.rbp, off + 16)
                      else (X86Reg.rsp, frame + 8 + off)
  if write then .storeMem .u64 base (Int.ofNat disp) .rax
  else .loadMem .u64 .rax base (Int.ofNat disp)

def Out.target (o : Out) (fid l : Nat) : PC := (fid,o.labels.getD l 0)

def Out.resolvePatch (o : Out) (fid : Nat) : Patch → PhysInstr
  | .jump l => .jmp (o.target fid l)
  | .cond cc l => .jcc cc (o.target fid l)
  | .table ls => .jmpTable .rax (ls.map (o.target fid))
  | .enter => .enterFrame o.frame o.align
  | .leave => .leaveFrame o.frame o.align
  | .cell j => .leaDisp .rax .rsp (.ofNat (o.cellsAt + j))
  | .incoming j b => incoming o.frame o.align j b

def Out.patched (o : Out) (fid j : Nat) : Option PhysInstr :=
  o.patches.foldl (fun old e => if e.1 = j then some (o.resolvePatch fid e.2) else old) o.code[j]?

def Located (o : Out) (fid start : Nat) (xs : List PhysInstr) :=
  ∀ i op, xs[i]? = some op → start+i < o.code.size ∧ o.patched fid (start+i) = some op

private theorem patch_index (resolve : Patch → PhysInstr) (ps : List (Nat × Patch))
    (buf : Array PhysInstr) {j : Nat} (lt : j < buf.size) :
    (ps.foldl (fun b e => b.setIfInBounds e.1 (resolve e.2)) buf)[j]? =
    ps.foldl (fun old e => if e.1 = j then some (resolve e.2) else old) buf[j]? := by
  induction ps generalizing buf with
  | nil => rfl
  | cons e ps ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (by rwa [Array.size_setIfInBounds]),
      Array.getElem?_setIfInBounds]
    split
    · rename_i eq
      rw [ite_eq_left (eq.symm ▸ lt : e.1 < buf.size)]
    · rfl

private theorem pass_guard {P : Prop} [Decidable P] {err : String} {x y : PhysFunc}
    (h : (if P then Except.error err else Except.ok x) = .ok y) : x = y := by
  split at h
  · cases h
  · cases h; rfl

theorem finish_code {f : Func} {fn : PhysFunc} (ok : finish f out = .ok fn) :
    fn.frameBytes = out.frame ∧ fn.maxAlign = out.align ∧
    ∀ j < out.code.size, fn.instrs[j]? = out.patched f.id j := by
  unfold finish at ok
  dsimp only [bind, Except.bind, pure, Except.pure] at ok
  have eq := pass_guard ok
  subst fn
  refine ⟨rfl,rfl,fun j lt => ?_⟩
  rw [Array.getElem?_toList]
  exact patch_index (out.resolvePatch f.id) out.patches out.code lt

theorem Located.codeAt {f : Func} {fn : PhysFunc} {j}
    (loc : Located out f.id j xs) (ok : finish f out = .ok fn) : CodeAt fn j xs := by
  intro i op hit
  obtain ⟨lt,eq⟩ := loc i op hit
  exact ((finish_code ok).2.2 _ lt).trans eq

end SeedX86

structure ControlAt (z : StackRegion) (prog : Prog) (q : PhysProg) (r : RawState)
    (s : PhysState) (a : SeedSite) (e : Expr) : Prop where
  sim : SeedSim z prog q r s
  expr : r.expr = e
  linked : a.linked prog q r.funcId
  pc : s.pc = (r.funcId, a.cursor.code.size)
  here : a.atExpr prog a.ctx a.cursor e
  labels : a.labels prog r.joins r.joinLoops r.loopTarget
  regs : SeedRegs r.heap r.regs s.mem a.cursor
  cells : SeedCells r.heap s.sp a.fn.frameBytes r.hwStack

variable {e : Expr} {args : List VReg} {ps : ValPorts} {pc : PC}

theorem ControlAt.code (b : ControlAt z prog q r s a e)
    (loc : Located a.layout a.src.id a.cursor.code.size xs) : AtCode q s xs :=
  ⟨a.fn,by rw [b.pc]; exact b.linked.2.2.1,by
    rw [b.pc]; exact loc.codeAt b.linked.2.2.2.2.1⟩

theorem BodyAt.link (b : BodyAt z prog q r s a i next)
    (emit : step prog a.cursor i = .ok u)
    (loc : Located a.layout a.src.id a.cursor.code.size xs)
    (size : u.code.size = a.cursor.code.size + xs.length) :
    StepLink prog q s a i u xs :=
  ⟨emit,ControlAt.code ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩ loc,size⟩

def SameLog (r : RawState) (s : PhysState) :=
  s.traceRev.reverse.filterMap PhysEvent.io? = r.ioLog ∧
  s.traceRev.reverse.filterMap PhysEvent.mmio? = r.mmioLog

theorem sim_trap {cap} (b : ControlAt z prog q r s a (.trap cap)) (code : AtCode q s [.trap]) :
    PhysExec q mm rt s (.trapped s) ∧ SameLog r s :=
  ⟨step_trap code.head,b.sim.io,b.sim.mmio⟩

def RuntimeDecl (q : PhysProg) (id : Nat) (name : String) :=
  (q.externs.find? fun e => e.id == id && decide (e.name = name)) = some ⟨id,name,.sysv⟩

theorem step_runtime {id name} (decl : RuntimeDecl q id name)
    (al : s.sp % ArchId.x86_64.stackAlign = 0)
    (fetch : q.fetch s.pc = some (.callExtern id name)) :
    stepPhys q s = some (.external ⟨id,name,.sysv⟩ {s.advance with flagsValid := false}) := by
  unfold stepPhys
  rw [fetch]
  change ((guard (s.sp % ArchId.x86_64.stackAlign = 0) : Option Unit).bind fun _ =>
    (q.externs.find? fun e => e.id == id && decide (e.name = name)).bind
      fun e => some (PhysStep.external e {s.advance with flagsValid := false})) = _
  unfold RuntimeDecl at decl
  rw [decl,show (guard (s.sp % ArchId.x86_64.stackAlign = 0) : Option Unit) = some ()
    from ite_eq_left al]
  rfl

theorem sim_exit {cap} (b : ControlAt z prog q r s a (.exit x cap))
    (get : RawMachine.word r x = some v) (decl : RuntimeDecl q 3 "rt_exit")
    (al : s.sp % ArchId.x86_64.stackAlign = 0)
    (code : AtCode q s [.loadPrivateSpill x .rdi,.callExtern 3 "rt_exit"]) :
    ∃ t, PhysExec q mm rt s (.exited v t) ∧ SameLog r t := by
  let t := s.advance.setGpr .rdi v
  exact ⟨_,(step_loadPrivateSpill code.head (read_word b.regs get)).trans
    (.exited (step_runtime decl al (code.tail (t := t) rfl).head) (rt.exit _)),b.sim.io,b.sim.mmio⟩


variable {e : Expr} {args : List VReg} {ps : ValPorts} {pc : PC} {env : RegEnv}
  {ws : List UInt64} {vs : List RawVal}

def Advances (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (s : PhysState) (y : RawState) :=
  ∃ t, PhysExec q mm rt s (.running t) ∧ SeedSim z prog q y t

def SeedSite.withScope (a : SeedSite) (ctx : Scope) (u : Out) :=
  {a with ctx, cursor := u}

theorem sim_jp {j caps noms body cont} {start : Out}
    (b : ControlAt z prog q r s a (.jp j ps caps noms body cont))
    (_ports : u = (a.cursor.reserve 1).ports ps)
    (size : u.code.size = a.cursor.code.size)
    (keep : ∀ x val, r.regs.find? x = some val → u.words x = a.cursor.words x)
    (grow : a.cursor.nextSlot ≤ u.nextSlot)
    (head : a.headOk prog {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins} r.loopTarget)
    (label : a.layout.labels[a.cursor.labels.size]? = some start.code.size)
    (site : a.atExpr prog a.ctx start body)
    (rest : a.atExpr prog {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins} u cont) :
    Advances z prog q mm rt s {r with
      joins := r.joins.insert j (ps.map Prod.fst,body),
      joinLoops := r.joinLoops.insert j r.loopTarget, expr := cont} := by
  let ctx := {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
  refine ⟨s,.refl _,b.sim.program,b.sim.addresses,b.sim.heap,b.sim.running,
    .body (a.withScope ctx u) b.linked (by rw [b.pc,← size]; rfl) rest ?_ ?_ b.cells,
    b.sim.stack,b.sim.io,b.sim.mmio⟩
  · refine ⟨head,?_⟩
    intro k vs e hit
    change (r.joins.insert j (ps.map Prod.fst,body)).find? k = _ at hit
    change ∃ l ps' ctx' saved, ∃ start' : Out, ctx.joins.lookup k = some (l,ps') ∧
      ps'.map Prod.fst = vs ∧ a.layout.labels[l]? = some start'.code.size ∧
      (r.joinLoops.insert j r.loopTarget).find? k = some saved ∧
      a.headOk prog ctx' saved ∧ a.atExpr prog ctx' start' e
    cases Nat.decEq k j with
    | isTrue eq =>
      subst k
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact ⟨_,ps,a.ctx,_,start,(by rw [List.lookup_cons,nat_beq_self]),rfl,label,
        SortedMap.find?_insert_same _ _ _,b.labels.1,site⟩
    | isFalse ne =>
      rw [SortedMap.find?_insert_ne _ _ ne] at hit
      obtain ⟨l,p,c,g,o,find,more⟩ := b.labels.2 _ _ _ hit
      rw [SortedMap.find?_insert_ne _ _ ne]
      refine ⟨l,p,c,g,o,?_,more⟩
      unfold ctx
      dsimp only
      rw [List.lookup_cons,show (k == j) = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true ne)]
      exact find
  · intro j v hit
    have old := b.regs _ _ hit
    dsimp only [SeedSite.withScope]
    rw [keep _ _ hit]
    exact ⟨fun _ h => Nat.lt_of_lt_of_le (old.1 _ h) grow,old.2⟩

structure Untouched (s t : PhysState) : Prop where
  mem : t.mem = {s.mem with privateSpills := t.mem.privateSpills}
  sp : t.sp = s.sp
  bp : t.gprs.get .rbp = s.gprs.get .rbp
  callers : t.callers = s.callers
  trace : t.traceRev = s.traceRev

theorem Untouched.trans {u : PhysState} (l : Untouched s t) (r : Untouched t u) : Untouched s u :=
  ⟨r.mem.trans (congrArg (fun m => {m with privateSpills := u.mem.privateSpills}) l.mem),
   r.sp.trans l.sp,r.bp.trans l.bp,r.callers.trans l.callers,r.trace.trans l.trace⟩

theorem writes_frame (s : PhysState) (ds : List Nat) (ws : List UInt64) :
    Untouched s (writes s ds ws) := by
  induction ds generalizing s ws with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons d ds ih =>
    cases ws with
    | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | cons w ws =>
      exact Untouched.trans (t := (s.advance.setGpr .rax w).putSlot d .rax) ⟨rfl,rfl,rfl,rfl,rfl⟩ (ih ((s.advance.setGpr .rax w).putSlot d .rax) ws)

namespace Edge

def source (o : Out) (args : List VReg) := args.flatMap o.words
def dest (o : Out) (ps : ValPorts) := ps.flatMap fun p => o.words p.1
def code (o : Out) (args : List VReg) (ps : ValPorts) :=
  edgeCode o.nextSlot (source o args) (dest o ps)

/-- A simultaneous substitution on private slots, independent of copy order. -/
structure Layout (r : RawState) (m : PhysMem) (o : Out) (args : List VReg) (ps : ValPorts)
    (dst : Out) (env : RegEnv) : Prop where
  emitted : ∃ stop, parallel o args ps = .ok stop
  nd : (dest o ps).Nodup
  inputs : ∀ i ∈ source o args, i < o.nextSlot
  outputs : ∀ i ∈ dest o ps, i < o.nextSlot
  transfer : ∃ vs ws, RawMachine.values r args = some vs ∧
    RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some env ∧ Holds m (source o args) ws ∧
    ∀ m', Holds m' (dest o ps) ws →
      (∀ i < o.nextSlot, i ∉ dest o ps → m'.readPrivateSpill i = m.readPrivateSpill i) →
        SeedRegs r.heap env m' dst

theorem run {dst : Out} {ys}
    (layout : Layout r s.mem out args ps dst env)
    (atC : AtCode q s (code out args ps ++ ys)) :
    ∃ t, PhysExec q mm rt s (.running t) ∧ Untouched s t ∧ SeedRegs r.heap env t.mem dst ∧
      t.pc = (s.pc.1,s.pc.2 + (code out args ps).length) ∧ AtCode q t ys := by
  obtain ⟨_,ok⟩ := layout.emitted
  obtain ⟨_,ws,_,_,rd,write⟩ := layout.transfer
  obtain ⟨ex,done,pos,keep⟩ := exec_parallel (mm := mm) (rt := rt) ok atC.left rd layout.nd
    layout.inputs layout.outputs
  exact ⟨_,ex,(writes_frame _ _ ws).trans (writes_frame _ _ ws),write _ done keep,
    pos,atC.right pos⟩

theorem raw {dst : Out} {m : PhysMem} {head}
    (layout : Layout r m out args ps dst env) (e : Expr) :
    RawMachine.jump {r with loopTarget := head} (ps.map Prod.fst,e) args =
      some {r with loopTarget := head, expr := e, regs := env} := by
  obtain ⟨_,_,read,binds,_⟩ := layout.transfer
  unfold RawMachine.jump
  change (RawMachine.values r args >>= fun vs => RawMachine.bind
    {r with loopTarget := head, expr := e} (ps.map Prod.fst) vs) = _
  rw [read]
  dsimp only [bind,Option.bind,RawMachine.bind]
  rw [binds]
  rfl

theorem arrive {dst : Out} {ctx head body}
    (b : ControlAt z prog q r s a e) (cc : ctx.cc = a.ctx.cc)
    (site : a.atExpr prog ctx dst body)
    (labels : (a.withScope ctx dst).labels prog r.joins r.joinLoops head)
    (pos : t.pc = (r.funcId,dst.code.size))
    (keep : Untouched s t) (regs : SeedRegs r.heap env t.mem dst) :
    SeedSim z prog q {r with loopTarget := head, expr := body, regs := env} t := by
  have link := b.linked
  refine ⟨b.sim.program,b.sim.addresses,?_,b.sim.running,.body (a.withScope ctx dst)
    ⟨link.1,link.2.1,link.2.2.1,link.2.2.2.1,link.2.2.2.2.1,cc.trans link.2.2.2.2.2⟩
      pos site labels regs ?_,?_,?_,?_⟩
  · rw [keep.mem]; exact b.sim.heap.spills _
  · rw [keep.sp]; exact b.cells
  · rw [keep.mem,keep.callers]; exact b.sim.stack.spills _
  · rw [keep.trace]; exact b.sim.io
  · rw [keep.trace]; exact b.sim.mmio

def Result (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (s : PhysState) (jump : Option RawState) :=
  ∃ y, jump = some y ∧ Advances z prog q mm rt s y

theorem jump {dst : Out} {ctx : Scope} {head body}
    (b : ControlAt z prog q r s a e) (cc : ctx.cc = a.ctx.cc)
    (site : a.atExpr prog ctx dst body)
    (labels : (a.withScope ctx dst).labels prog r.joins r.joinLoops head)
    (layout : Layout r s.mem a.cursor args ps dst env)
    (atC : AtCode q s (code a.cursor args ps ++ [.jmp (r.funcId,dst.code.size)])) :
    Result z prog q mm rt s (RawMachine.jump {r with loopTarget := head} (ps.map Prod.fst,body) args) := by
  obtain ⟨t,ex,keep,regs,_,endC⟩ := run (mm := mm) (rt := rt) layout atC
  exact ⟨_,raw layout body,_,ex.trans (step_jmp endC.head),
    arrive b cc site labels rfl ⟨keep.mem,keep.sp,keep.bp,keep.callers,keep.trace⟩ regs⟩

end Edge

theorem sim_jmp {j caps wit head body} {ctx : Scope}
    (b : ControlAt z prog q r s a (.jmp j args caps wit))
    (join : r.joins.find? j = some (ps.map Prod.fst,body))
    (saved : r.joinLoops.find? j = some head)
    (cc : ctx.cc = a.ctx.cc) (site : a.atExpr prog ctx u body)
    (labels : (a.withScope ctx u).labels prog r.joins r.joinLoops head)
    (layout : Edge.Layout r s.mem a.cursor args ps u env)
    (code : AtCode q s (Edge.code a.cursor args ps ++ [.jmp (r.funcId,u.code.size)])) :
    Edge.Result z prog q mm rt s (do
      let target ← r.joins.find? j
      RawMachine.jump {r with loopTarget := (r.joinLoops.find? j).getD none} target args) := by
  rw [join,saved]
  exact Edge.jump b cc site labels layout code

theorem sim_contLoop {caps wit body}
    (b : ControlAt z prog q r s a (.contLoop args caps wit))
    (head : r.loopTarget = some (ps.map Prod.fst,body))
    (site : a.atExpr prog a.ctx u body)
    (layout : Edge.Layout r s.mem a.cursor args ps u env)
    (code : AtCode q s (Edge.code a.cursor args ps ++ [.jmp (r.funcId,u.code.size)])) :
    Edge.Result z prog q mm rt s (do RawMachine.jump r (← r.loopTarget) args) := by
  rw [head]
  exact Edge.jump (head := r.loopTarget) b rfl site b.labels layout code

theorem sim_loop {caps wit outs noms body}
    (b : ControlAt z prog q r s a (.loop args caps wit ps outs noms body))
    (ports : out = (a.cursor.reserve 1).ports ps)
    (site : a.atExpr prog {a.ctx with head := some (a.cursor.labels.size,ps)} u body)
    (label : a.layout.labels[a.cursor.labels.size]? = some u.code.size)
    (layout : Edge.Layout r s.mem out args ps u env)
    (size : u.code.size = a.cursor.code.size + (Edge.code out args ps).length)
    (code : AtCode q s (Edge.code out args ps)) :
    Edge.Result z prog q mm rt s (RawMachine.jump
      {r with loopTarget := some (ps.map Prod.fst,body)} (ps.map Prod.fst,body) args) := by
  subst out
  rw [← List.append_nil (Edge.code _ _ _)] at code
  obtain ⟨t,ex,keep,regs,pos,_⟩ := Edge.run (mm := mm) (rt := rt) layout code
  exact ⟨_,Edge.raw layout body,t,ex,Edge.arrive (dst := u) (ctx := {a.ctx with head := some (a.cursor.labels.size,ps)}) b rfl site
    ⟨⟨_,ps,u,rfl,rfl,label,site⟩,b.labels.2⟩ (by rw [pos,b.pc,size]) keep regs⟩



theorem Untouched.setFlags (s : PhysState) (f : Flags) (ok : Bool) :
    Untouched s {s.advance with flagsValid := ok, flags := f} := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Untouched.setGpr (s : PhysState) {reg : X86Reg} {v : UInt64}
    (nr : reg ≠ .rsp) (nb : reg ≠ .rbp) :
    Untouched s (s.advance.setGpr reg v) := by
  cases reg <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

namespace Branch
variable {yes no : PC} {cc : CondCode} {k : Nat} {dest : Nat → PC}

def Route (q : PhysProg) (mm : RawMmioOracle) (rt : SoloRuntimeContract)
    (s : PhysState) (xs : List PhysInstr) (pc : PC) (m : PhysMem) :=
  AtCode q s xs → ∃ t, PhysExec q mm rt s (.running t) ∧ t.pc = pc ∧
    Untouched s t ∧ t.mem = m

theorem Route.pre {ys op} (run : p.fetch s.pc = some op → PhysExec p mm rt s (.running t))
    (keep : Untouched s t) (pos : t.pc = s.advance.pc)
    (tail : Route p mm rt t ys pc m) : Route p mm rt s (op::ys) pc m := by
  intro code
  obtain ⟨u,ex,atU,frame,mem⟩ := tail (code.tail pos)
  exact ⟨u,(run code.head).trans ex,atU,keep.trans frame,mem⟩

theorem jump : Route q mm rt s [.jmp pc] pc s.mem :=
  fun c => ⟨_,step_jmp c.head,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem taken (valid : s.flagsValid = true) (test : s.flags.holds cc = true) :
    Route q mm rt s (.jcc cc pc :: xs) pc s.mem :=
  fun c => ⟨_,step_cond_true c.head valid test,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem fall (valid : s.flagsValid = true) (test : s.flags.holds cc = false)
    (tail : Route q mm rt s.advance xs pc m) : Route q mm rt s (.jcc cc no :: xs) pc m :=
  Route.pre (fun h => step_cond_false h valid test) ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl tail

def two (cc : CondCode) (yes no : PC) : List PhysInstr := [.jcc cc yes,.jmp no]

theorem select {ok : Bool} (valid : s.flagsValid = true) (test : s.flags.holds cc = ok) :
    Route q mm rt s (two cc yes no) (if ok then yes else no) s.mem := by
  cases ok
  · exact fall valid test jump
  · exact taken valid test

def withFlags (s : PhysState) (f : Flags) :=
  {s.advance with flagsValid := true, flags := f}

theorem cmp {a b : X86Reg} (ha : s.gprs.get a = v) (hb : s.gprs.get b = w)
    (tail : ∀ f, f = cmpFlags v w → Route q mm rt (withFlags s f) xs pc m) :
    Route q mm rt s (.cmpReg a b :: xs) pc m := by
  subst v w
  exact Route.pre (fun h => .next (by unfold stepPhys; rw [h]; rfl) (.refl _))
    (Untouched.setFlags s _ true) rfl (tail _ rfl)

theorem imm {a : X86Reg} {i : Int} (ha : s.gprs.get a = v)
    (tail : ∀ f, f = cmpFlags v (addDisp 0 i) → Route q mm rt (withFlags s f) xs pc m) :
    Route q mm rt s (.cmpImm a i :: xs) pc m := by
  subst v
  exact Route.pre step_cmpImm (Untouched.setFlags s _ true) rfl (tail _ rfl)

theorem load {a : X86Reg} (read : Read s.mem x v)
    (tail : Route q mm rt (s.advance.setGpr a v) xs pc m)
    (nr : a ≠ .rsp := by decide) (nb : a ≠ .rbp := by decide) :
    Route q mm rt s (.loadPrivateSpill x a :: xs) pc m :=
  Route.pre (fun h => step_loadPrivateSpill h read) (Untouched.setGpr s nr nb) rfl tail

theorem save {a : X86Reg} (tail : Route q mm rt (s.putSlot x a) xs pc m) :
    Route q mm rt s (.storePrivateSpill x a :: xs) pc m :=
  Route.pre step_storePrivateSpill ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl tail

theorem literal {a : X86Reg} (tail : Route q mm rt (s.advance.setGpr a v) xs pc m)
    (nr : a ≠ .rsp := by decide) (nb : a ≠ .rbp := by decide) :
    Route q mm rt s (.movImm a v :: xs) pc m :=
  Route.pre step_movImm (Untouched.setGpr s nr nb) rfl tail

theorem table {targets : List PC} (hit : listGet targets (s.gprs.get .rax).toNat = some pc) :
    Route q mm rt s [.jmpTable .rax targets] pc s.mem := by
  intro c
  refine ⟨{s with pc},.next ?_ (.refl _),rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  unfold stepPhys
  rw [c.head]
  change ((listGet targets (s.gprs.get .rax).toNat).bind fun loc =>
    some (PhysStep.next {s.advance with pc := loc})) = _
  rw [hit]; rfl

def switchCode (dest : Nat → PC) : Nat → List PhysInstr
  | 0 => [.jmp (dest 0)]
  | n+1 => [.cmpImm .rax (.ofNat (n+1)), .jcc .ge (dest (n+1)),
             .jmpTable .rax ((List.range (n+1)).map dest)]

theorem runDispatch (bound : k < 2^64) (val : s.gprs.get .rax = v) :
    Route q mm rt s (switchCode dest k) (dest (min v.toNat k)) s.mem := by
  cases k with
  | zero => rw [Nat.min_eq_right (Nat.zero_le _)]; exact jump
  | succ n =>
    rw [switchCode]
    apply imm val
    intro f hf
    have test : f.holds .ge = !decide (v.toNat < n+1) := by
      rw [hf]
      change (!decide (v.toNat < (UInt64.ofNat (0+(n+1))).toNat)) = _
      rw [Nat.zero_add,uint64_toNat_ofNat_lt bound]
    cases Nat.decLt v.toNat (n+1) with
    | isTrue lt =>
      rw [Nat.min_eq_left (Nat.le_of_lt lt)]
      rw [decide_eq_true lt] at test
      apply fall rfl test
      apply table
      change listGet ((List.range (n+1)).map dest) (s.gprs.get .rax).toNat = _
      rw [val,heapIndex,List.getElem?_map,List.getElem?_range lt]
      rfl
    | isFalse ge =>
      rw [Nat.min_eq_right (Nat.le_of_not_lt ge)]
      rw [decide_eq_false ge] at test
      exact taken rfl test

end Branch


namespace Branch

variable {dest : Nat → PC} {k : Nat} {cc : CondCode} {c : NarrowCond}
  {arms : List Expr} {val : RawVal} {ok : Bool} {ys : List PhysInstr}

def choose (b : Bool) : Nat := if b then 0 else 1

theorem decideTwo (valid : s.flagsValid = true) (test : s.flags.holds cc = ok) :
    Route q mm rt s (two cc (dest 0) (dest 1)) (dest (choose ok)) s.mem := by
  cases ok <;> exact select valid test

theorem zeroFlag {f : Flags} (eq : f = cmpFlags v w) :
    f.holds .eq = (v.toNat == w.toNat) := by
  rw [eq,Bool.eq_iff_iff,cmp_eq,Nat.beq_eq_true_eq]

theorem leFlag {f : Flags} (eq : f = cmpFlags v w) :
    f.holds .le = decide (v.toNat ≤ w.toNat) := by
  change (f.holds .lt || f.holds .eq) = _
  rw [zeroFlag eq,eq,Bool.eq_iff_iff,Bool.or_eq_true,Nat.beq_eq_true_eq]
  change (decide (v.toNat < w.toNat) = true ∨ _) ↔ _
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun h => h.elim Nat.le_of_lt Nat.le_of_eq, Nat.lt_or_eq_of_le⟩

def compareCode (dest : Nat → PC) (x y d : Nat) (cc : CondCode) :=
  [PhysInstr.loadPrivateSpill x .rax,.storePrivateSpill d .rax,
    .loadPrivateSpill y .rcx,.cmpReg .rax .rcx] ++ two cc (dest 0) (dest 1)

theorem compare (rx : Read s.mem x v) (ry : Read s.mem y w) (ne : y ≠ d)
    (test : (cmpFlags v w).holds cc = ok) :
    Route q mm rt s (compareCode dest x y d cc) (dest (choose ok)) (setSlot s.mem d v) := by
  unfold compareCode
  apply load rx
  apply save
  apply load (v := w) ((spill_other s.mem ne _).trans ry)
  apply cmp (v := v) (w := w) rfl rfl
  intro f hf
  exact decideTwo rfl (show f.holds cc = ok by rw [hf,test])

def nzCode (dest : Nat → PC) (x : Nat) (d : Option Nat) :=
  PhysInstr.loadPrivateSpill x .rax :: (d.toList.map fun j => PhysInstr.storePrivateSpill j .rax) ++
    (.cmpImm .rax 0 :: two .ne (dest 0) (dest 1))

theorem nz (rx : Read s.mem x v) (slot : Option Nat) :
    Route q mm rt s (nzCode dest x slot) (dest (choose (v.toNat != 0)))
      (match slot with | some j => setSlot s.mem j v | none => s.mem) := by
  have last {t : PhysState} (hv : t.gprs.get .rax = v) :
      Route q mm rt t (.cmpImm .rax 0 :: two .ne (dest 0) (dest 1))
        (dest (choose (v.toNat != 0))) t.mem := by
    apply imm hv
    intro f hf
    exact decideTwo rfl (congrArg Bool.not (zeroFlag hf))
  cases slot with
  | none => exact load rx (last rfl)
  | some j => exact load rx (save (last rfl))


/-- The selected label precedes arm-local projections. -/
structure Arm (a : SeedSite) (prog : Prog) (arms : List Expr)
    (dest : Nat → PC) (k : Nat) (u : Out) (ys : List PhysInstr := []) : Prop where
  entry : CodeAt a.fn (dest k).2 ys
  func : (dest k).1 = a.src.id
  size : u.code.size = (dest k).2 + ys.length
  body : ∃ e, listGet arms k = some e ∧ a.atExpr prog a.ctx u e

def Result (z : StackRegion) (prog : Prog) (q : PhysProg) (mm : RawMmioOracle)
    (rt : SoloRuntimeContract) (s : PhysState) (arms : List Expr)
    (test : Option (Nat × RawState)) :=
  Edge.Result z prog q mm rt s (do
    let (i,y) ← test
    return {y with expr := ← listGet arms i})

theorem arrive {addr} {ps : PrivateSpills}
    (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) m) (code : AtCode q s xs)
    (arm : Arm a prog arms dest k u ys)
    (run : ∀ t : PhysState, t.mem = m → Executes mm rt q t ys {s.mem with privateSpills := ps})
    (regs : SeedRegs g env {s.mem with privateSpills := ps} u)
    (stable : StableBlocks r.heap g) (img : SeedHeap g s.mem z) :
    Result z prog q mm rt s arms (some (k,{r with regs := env,heap := g,nextAddr := addr})) := by
  obtain ⟨t,ex,pos,keep,mem⟩ := route code
  have fid := arm.func.trans b.linked.2.1
  have atT : AtCode q t ys :=
    ⟨a.fn,by rw [pos,fid]; exact b.linked.2.2.1,by rw [pos]; exact arm.entry⟩
  obtain ⟨t',frag⟩ := run t mem atT
  obtain ⟨e,hit,site⟩ := arm.body
  refine ⟨{r with regs := env,heap := g,nextAddr := addr,expr := e},by dsimp only [bind,Option.bind]; rw [hit]; rfl,
    t',ex.trans frag.run,b.sim.program,by rw [stable.code]; exact b.sim.addresses,
    by rw [frag.mem]; exact img.spills _,b.sim.running,.body (a.withScope a.ctx u)
      b.linked (by rw [frag.pc,pos,fid]; exact congrArg (Prod.mk _) arm.size.symm)
      site b.labels (by rw [frag.mem]; exact regs)
      (by rw [frag.sp,keep.sp]; exact stable.cells b.cells),?_,?_,?_⟩
  · rw [frag.mem,frag.callers,keep.callers]
    exact stable.stack b.sim.stack rfl (fun _ _ => rfl)
  · rw [frag.trace,keep.trace]; exact b.sim.io
  · rw [frag.trace,keep.trace]; exact b.sim.mmio

theorem simple {ps : PrivateSpills} (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) {s.mem with privateSpills := ps})
    (code : AtCode q s xs) (arm : Arm a prog arms dest k u)
    (regs : SeedRegs r.heap env {s.mem with privateSpills := ps} u) :
    Result z prog q mm rt s arms (some (k,{r with regs := env})) :=
  arrive b route code arm (fun t e => by rw [← e]; exact exec_nil) regs
    (.refl _) b.sim.heap

theorem binary {ps : PrivateSpills} (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest (choose ok)) {s.mem with privateSpills := ps})
    (code : AtCode q s xs) (arm : Arm a prog arms dest (choose ok) u)
    (regs : SeedRegs r.heap (if ok then r.regs.insert d val else r.regs)
      {s.mem with privateSpills := ps} u) :
    Result z prog q mm rt s arms (RawMachine.binary r ok d val) := by
  cases ok <;> exact simple b route code arm regs

theorem sim_brSwitch (b : ControlAt z prog q r s a (.branch (.brSwitch x k) arms))
    (get : RawMachine.word r x = some v) (bound : k < 2^64)
    (code : AtCode q s (.loadPrivateSpill x .rax :: switchCode dest k))
    (arm : Arm a prog arms dest (min v.toNat k) u)
    (regs : SeedRegs r.heap r.regs s.mem u) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brSwitch x k)) := by
  rw [RawMachine.narrow,get]
  exact simple (ps := s.mem.privateSpills) b
    (load (read_word b.regs get) (runDispatch bound (v := v) rfl)) code arm regs


/-- Layout changes for slots that are not bound by the selected arm. -/
structure Retains (env : RegEnv) (o u : Out) (writes : List Nat := []) : Prop where
  shape : ∀ x val, env.find? x = some val → u.words x = o.words x
  grows : o.nextSlot ≤ u.nextSlot
  separate : ∀ x val, env.find? x = some val → ∀ i ∈ o.words x, i ∉ writes

theorem Retains.regs {writes} (keep : Retains env out u writes)
    (regs : SeedRegs h env m out)
    (same : ∀ i, i ∉ writes → m'.readPrivateSpill i = m.readPrivateSpill i) :
    SeedRegs h env m' u := by
  intro j val hit
  have old := regs j val hit
  dsimp only at old ⊢
  rw [keep.shape j val hit]
  have move {ks vs} (r : Holds m ks vs) (no : ∀ i ∈ ks, i ∉ writes) : Holds m' ks vs := by
    induction r with
    | nil => exact .nil
    | cons read _ ih =>
      exact .cons ((same _ (no _ (.head _))).trans read) (ih (fun _ x => no _ (.tail _ x)))
  have no := keep.separate j val hit
  refine ⟨fun _ hi => Nat.lt_of_lt_of_le (old.1 _ hi) keep.grows,?_⟩
  cases val with
  | zeroSlot => exact old.2
  | word => exact move old.2 no
  | ptr =>
    obtain ⟨w,addr,holds⟩ := old.2
    exact ⟨w,addr,move holds no⟩
  | vec =>
    obtain ⟨wf,ws,holds,bytes⟩ := old.2
    exact ⟨wf,ws,move holds no,bytes⟩

theorem Retains.same (keep : Retains env out u) (regs : SeedRegs h env m out) :
    SeedRegs h env m u := keep.regs regs (fun _ _ => rfl)

theorem speculative (regs : SeedRegs h env m out)
    (success : ok = true → SlotUpdate out u d [d])
    (fail : ok = false → Retains env out u [d]) :
    SeedRegs h (if ok then env.insert d (.word v) else env) (setSlot m d v) u := by
  cases ok
  · exact (fail rfl).regs regs (fun _ ne => spill_other m (fun eq => ne (List.mem_singleton.mpr eq)) _)
  · exact regs.word (success rfl) v

theorem sim_brNz_word {width}
    (b : ControlAt z prog q r s a (.branch (.brNz x d) arms))
    (get : RawMachine.word r x = some v) (ty : ft.valTy x = some (.bits (.int width)))
    (code : AtCode q s (nzCode dest x (some d)))
    (arm : Arm a prog arms dest (choose (v.toNat != 0)) u)
    (yes : (v.toNat != 0) = true → SlotUpdate a.cursor u d [d])
    (no : (v.toNat != 0) = false → Retains r.regs a.cursor u [d]) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brNz x d)) := by
  rw [RawMachine.narrow,get,ty]
  exact binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (nz (read_word b.regs get) (some d)) code arm (speculative b.regs yes no)

theorem erased (regs : SeedRegs h env m out)
    (yes : ok = true → SlotUpdate out u d [])
    (no : ok = false → Retains env out u) :
    SeedRegs h (if ok then env.insert d .zeroSlot else env) m u := by
  cases ok
  · exact (no rfl).same regs
  · exact regs.erase (yes rfl)

theorem sim_brNz_len {stride lo hi}
    (b : ControlAt z prog q r s a (.branch (.brNz x d) arms))
    (get : RawMachine.word r x = some v) (ty : ft.valTy x = some (.len stride lo hi))
    (code : AtCode q s (nzCode dest x none))
    (arm : Arm a prog arms dest (choose (v.toNat != 0)) u)
    (yes : (v.toNat != 0) = true → SlotUpdate a.cursor u d [])
    (no : (v.toNat != 0) = false → Retains r.regs a.cursor u) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brNz x d)) := by
  rw [RawMachine.narrow,get,ty]
  exact binary (ps := s.mem.privateSpills) (val := .zeroSlot) (d := d) b
    (nz (read_word b.regs get) none) code arm (erased b.regs yes no)

theorem sim_brLt (b : ControlAt z prog q r s a (.branch (.brLt x y d) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w) (ne : y ≠ d)
    (code : AtCode q s (compareCode dest x y d .lt))
    (arm : Arm a prog arms dest (choose (decide (v.toNat < w.toNat))) u)
    (yes : decide (v.toNat < w.toNat) = true → SlotUpdate a.cursor u d [d])
    (no : decide (v.toNat < w.toNat) = false → Retains r.regs a.cursor u [d]) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brLt x y d)) := by
  rw [RawMachine.narrow,hx,hy]
  exact binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (compare (read_word b.regs hx) (read_word b.regs hy) ne (rfl)) code arm
    (speculative b.regs yes no)

theorem sim_brLe (b : ControlAt z prog q r s a (.branch (.brLe x y d) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w) (ne : y ≠ d)
    (code : AtCode q s (compareCode dest x y d .le))
    (arm : Arm a prog arms dest (choose (decide (v.toNat ≤ w.toNat))) u)
    (yes : decide (v.toNat ≤ w.toNat) = true → SlotUpdate a.cursor u d [d])
    (no : decide (v.toNat ≤ w.toNat) = false → Retains r.regs a.cursor u [d]) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brLe x y d)) := by
  rw [RawMachine.narrow,hx,hy]
  exact binary (ps := (setSlot s.mem d v).privateSpills) (val := .word v) (d := d) b
    (compare (read_word b.regs hx) (read_word b.regs hy) ne (leFlag rfl)) code arm
    (speculative b.regs yes no)


def takeCode (dest : Nat → PC) (x k tail : Nat) : List PhysInstr :=
  if k ≥ 2^64 then [.jmp (dest 1)] else
    (.loadPrivateSpill x .rax :: takeCompare k) ++
      (.jcc .lt (dest 1) :: (takeSubtract k tail ++ [.jmp (dest 0)]))

theorem takeStore {tail} (left : s.gprs.get .rax = v)
    (right : s.gprs.get .rcx = UInt64.ofNat k) (enough : k ≤ v.toNat) :
    Route q mm rt s [.alu .sub .u64 .rax .rcx,.storePrivateSpill tail .rax,.jmp pc]
      pc (setSlot s.mem tail (UInt64.ofNat (v.toNat-k))) := by
  have fit : (UInt64.ofNat k).toNat = k :=
    uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt enough v.toBitVec.isLt)
  have diff : evalAluOp .sub .u64 (s.gprs.get .rax) (s.gprs.get .rcx) =
      UInt64.ofNat (v.toNat-k) := by
    rw [left,right,sub_word (by rw [fit]; exact enough),fit]
  exact Route.pre (t := {s.advance.setGpr .rax (UInt64.ofNat (v.toNat-k)) with flagsValid := false})
    (fun h => by
      have step := step_alu (s := s) (p := q) (mm := mm) (rt := rt) h
      rw [diff] at step
      exact step)
    ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl (save jump)

theorem takeRoute {tail} (rx : Read s.mem x v) :
    Route q mm rt s (takeCode dest x k tail)
      (dest (if k ≤ v.toNat then 0 else 1))
      (if k ≤ v.toNat then setSlot s.mem tail (UInt64.ofNat (v.toNat-k)) else s.mem) := by
  unfold takeCode
  split
  · rename_i big
    have short := Nat.not_le_of_lt (Nat.lt_of_lt_of_le (show v.toNat < 2^64 from v.toBitVec.isLt) big)
    rw [ite_eq_right short,ite_eq_right short]
    exact jump
  rename_i small
  have bound := Nat.lt_of_not_ge small
  unfold takeCompare takeSubtract
  split
  · apply load rx
    apply imm (v := v) rfl
    intro f hf
    have test : f.holds .lt = decide (v.toNat < k) := by
      rw [hf]
      change decide (v.toNat < (UInt64.ofNat (0+k)).toNat) = _
      rw [Nat.zero_add,uint64_toNat_ofNat_lt bound]
    split
    · rename_i yes
      rw [decide_eq_false (Nat.not_lt_of_ge yes)] at test
      exact fall rfl test (literal (takeStore (v := v) rfl rfl yes))
    · rename_i no
      rw [decide_eq_true (Nat.lt_of_not_ge no)] at test
      exact taken rfl test
  · apply load rx
    refine literal ?_
    apply cmp (v := v) (w := UInt64.ofNat k) rfl rfl
    intro f hf
    have test : f.holds .lt = decide (v.toNat < k) := by
      rw [hf]
      change decide (v.toNat < (UInt64.ofNat k).toNat) = _
      rw [uint64_toNat_ofNat_lt bound]
    split
    · rename_i yes
      rw [decide_eq_false (Nat.not_lt_of_ge yes)] at test
      exact fall rfl test (takeStore (v := v) rfl rfl yes)
    · rename_i no
      rw [decide_eq_true (Nat.lt_of_not_ge no)] at test
      exact taken rfl test

def unconsCode (dest : Nat → PC) (x tail : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.cmpImm .rax 0,.jcc .eq (dest 0),.leaDisp .rax .rax (-1),
    .storePrivateSpill tail .rax,.jmp (dest 1)]

theorem sim_brTakeBytes {mid one tail}
    (b : ControlAt z prog q r s a (.branch (.brTakeBytes x k mid one tail) arms))
    (get : RawMachine.word r x = some v)
    (code : AtCode q s (takeCode dest x k tail))
    (yes : k ≤ v.toNat → ∃ start o u, Arm a prog arms dest 0 u ∧
      Retains r.regs a.cursor start ∧ SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail])
    (no : v.toNat < k → ∃ u, Arm a prog arms dest 1 u ∧ Retains r.regs a.cursor u) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brTakeBytes x k mid one tail)) := by
  have route := takeRoute (dest := dest) (tail := tail) (s := s) (q := q) (mm := mm)
    (rt := rt) (k := k) (read_word b.regs get)
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  split
  · rename_i enough
    rw [ite_eq_left enough,ite_eq_left enough] at route
    obtain ⟨_,_,_,site,keep,wit,slot⟩ := yes enough
    exact simple (ps := (setSlot s.mem tail (UInt64.ofNat (v.toNat-k))).privateSpills)
      b route code site (((keep.same b.regs).erase wit).word slot _)
  · rename_i short
    rw [ite_eq_right short,ite_eq_right short] at route
    obtain ⟨_,site,keep⟩ := no (Nat.lt_of_not_ge short)
    exact simple (ps := s.mem.privateSpills) b route code site (keep.same b.regs)

theorem sim_brUnconsLen {mid eq one tail}
    (b : ControlAt z prog q r s a (.branch (.brUnconsLen x mid eq one tail) arms))
    (get : RawMachine.word r x = some v)
    (code : AtCode q s (unconsCode dest x tail))
    (empty : v.toNat = 0 → ∃ u, Arm a prog arms dest 0 u ∧
      ∃ start, Retains r.regs a.cursor start ∧ SlotUpdate start u eq [])
    (more : 0 < v.toNat → ∃ start o u, Arm a prog arms dest 1 u ∧
      Retains r.regs a.cursor start ∧ SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail]) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brUnconsLen x mid eq one tail)) := by
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  cases Nat.decEq v.toNat 0 with
  | isTrue e =>
    obtain ⟨u,site,_,keep,slot⟩ := empty e
    rw [ite_eq_left (show (v.toNat == 0) = true from Nat.beq_eq.mpr e)]
    refine simple (ps := s.mem.privateSpills) b ?_ code site ((keep.same b.regs).erase slot)
    apply load (read_word b.regs get)
    apply imm (v := v) rfl
    intro f hf
    exact taken rfl ((zeroFlag hf).trans (Nat.beq_eq.mpr e))
  | isFalse ne =>
    have pos := Nat.pos_of_ne_zero ne
    obtain ⟨_,o,u,site,keep,wit,slot⟩ := more pos
    rw [ite_eq_right (show ¬(v.toNat == 0) = true from mt Nat.beq_eq.mp ne)]
    let pred := UInt64.ofNat (v.toNat-1)
    refine simple (ps := (setSlot s.mem tail pred).privateSpills) b ?_ code site
      (((keep.same b.regs).erase wit).word slot pred)
    apply load (read_word b.regs get)
    apply imm (v := v) rfl
    intro f hf
    apply fall rfl ((zeroFlag hf).trans (Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp ne)))
    have dec : addDisp v.toNat (-1) = pred := by
      change UInt64.ofNat (v.toNat + 2^64 - ((0+1)%2^64)) = _
      rw [Nat.mod_eq_of_lt (show 0+1 < 2^64 by decide),Nat.add_comm,Nat.add_sub_assoc pos,
        pow2_64_eq_size,← UInt64.ofNat_mod_size,Nat.add_mod_left,UInt64.ofNat_mod_size]
    exact Route.pre (fun h => .next (by unfold stepPhys; rw [h,← dec]; rfl) (.refl _))
      (Untouched.setGpr _ (reg := .rax) (v := pred) (by decide) (by decide)) rfl (save jump)

def adjCode (dest : Nat → PC) (x n y : Nat) :=
  [PhysInstr.loadPrivateSpill x .rax,.loadPrivateSpill n .rcx,.alu .add .u64 .rax .rcx,
   .loadPrivateSpill y .rcx,.cmpReg .rax .rcx] ++ two .eq (dest 0) (dest 1)

theorem add (hx : s.gprs.get .rax = v) (hy : s.gprs.get .rcx = w)
    (tail : ∀ t : PhysState, t.mem = s.mem → t.gprs.get .rax = UInt64.ofNat (v.toNat+w.toNat) →
      Route q mm rt t xs pc m) :
    Route q mm rt s (.alu .add .u64 .rax .rcx :: xs) pc m := by
  obtain ⟨dv,eq⟩ : ∃ dv, dv = evalAluOp .add .u64 v w := ⟨_,rfl⟩
  let t := {s.advance.setGpr .rax dv with flagsValid := false}
  have run (fetch : q.fetch s.pc = some (.alu .add .u64 .rax .rcx)) :
      PhysExec q mm rt s (.running t) := by
    unfold t
    rw [eq,← hx,← hy]
    exact step_alu fetch
  exact Route.pre run ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl (tail t rfl (eq.trans (word_add _ _)))

theorem sim_brAdj {len l i j block}
    (b : ControlAt z prog q r s a (.branch (.brAdj x len y d) arms))
    (hx : RawMachine.ptr r x = some (l,i)) (hy : RawMachine.ptr r y = some (l,j))
    (hn : RawMachine.word r len = some v) (get : r.heap.getBlock l = some block)
    (left : block.baseAddr+i+v.toNat < 2^64) (right : block.baseAddr+j < 2^64)
    (code : AtCode q s (adjCode dest x len y))
    (arm : Arm a prog arms dest (choose (i+v.toNat == j)) u)
    (yes : (i+v.toNat == j) = true → SlotUpdate a.cursor u d [])
    (no : (i+v.toNat == j) = false → Retains r.regs a.cursor u) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brAdj x len y d)) := by
  rw [RawMachine.narrow,hx,hy,hn]
  dsimp only [bind,Option.bind]
  rw [nat_beq_self,Bool.true_and]
  refine binary (ps := s.mem.privateSpills) b ?_ code arm (erased b.regs yes no)
  unfold adjCode
  apply load (read_ptr b.regs hx get)
  refine load (v := v) ?_ ?_
  · exact read_word b.regs hn
  apply add (v := UInt64.ofNat (block.baseAddr+i)) (w := v) rfl rfl
  intro t mem sum
  change t.mem = s.mem at mem
  rw [ofNat_add] at sum
  apply load (v := UInt64.ofNat (block.baseAddr+j)) (by rw [mem]; exact read_ptr b.regs hy get)
  apply cmp (v := UInt64.ofNat (block.baseAddr+i+v.toNat)) (w := UInt64.ofNat (block.baseAddr+j)) (by exact sum) rfl
  intro f hf
  rw [← mem]
  apply decideTwo rfl
  change f.holds .eq = _
  rw [zeroFlag hf,uint64_toNat_ofNat_lt left,uint64_toNat_ofNat_lt right,Nat.add_assoc,
      Bool.eq_iff_iff,Nat.beq_eq_true_eq,Nat.beq_eq_true_eq]
  exact ⟨Nat.add_left_cancel,congrArg (block.baseAddr + ·)⟩

private theorem mask_zero (k x : Nat) :
    (x &&& (2^k-1)) = 0 ↔ x % 2^k = 0 := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.mod_one]
    change Nat.bitwise and x 0 = 0 ↔ _
    rw [Lane.bitsUnroll]; split <;> exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have rep : 2^(k+1)-1 = 1+2*(2^k-1) := by
      rw [Nat.pow_succ',Nat.mul_sub,Nat.mul_one,Nat.add_comm,← Nat.sub_add_comm
        (Nat.mul_le_mul_left 2 pos)]
      exact (Nat.succ_sub_succ (2*2^k) 1).symm
    change Nat.bitwise and x _ = 0 ↔ _
    rw [rep,Lane.bitsRec (f := and) rfl,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide),show 1/2 = 0 from rfl,Nat.zero_add]
    change (decide (x%2=1) && true).toNat + 2*(x/2 &&& (2^k-1)) = 0 ↔ _
    rw [Bool.and_true,Nat.add_eq_zero_iff,Nat.mul_eq_zero,or_iff_right (by decide : 2 ≠ 0),ih,
        Nat.pow_succ',← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨low,h⟩
      have e := Lane.lowBit x
      rw [low,Nat.zero_add] at e
      exact e ▸ Nat.mul_dvd_mul_left 2 h
    · rintro ⟨j,rfl⟩
      rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide),Nat.mul_mod_right]
      exact ⟨rfl,Nat.dvd_mul_right _ _⟩



private theorem andSmall (k x y : Nat) (lt : x < 2^k) : x &&& y < 2^k := by
  induction k generalizing x y with
  | zero =>
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)]
    change Nat.bitwise and 0 y < 1
    rw [Lane.bitsUnroll,ite_eq_left rfl]; exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ] at lt ⊢
    change Nat.bitwise and x y < _
    rw [Lane.bitsRec (f := and) rfl]
    have le := Nat.mul_le_mul_left 2 (ih _ (y/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt))
    rw [Nat.mul_succ,Nat.add_comm,Nat.mul_comm 2 (2^k)] at le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by cases (_ && _) <;> decide) _) le

theorem mask_test (bound : 2^k < (2^64 : Nat)) :
    ((evalAluOp .and .u64 v (UInt64.ofNat (2^k-1))).toNat == 0) = (v.toNat % 2^k == 0) := by
  have sm := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) bound
  have hv : v.toNat < 2^64 := v.toBitVec.isLt
  have lt := andSmall 64 v.toNat (2^k-1) hv
  change ((UInt64.ofNat ((v.toNat % 256^8 &&&
    (UInt64.ofNat (2^k-1)).toNat % 256^8) % 256^8)).toNat == 0) = _
  rw [pow256_8_eq,uint64_toNat_ofNat_lt sm,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt sm,
    Nat.mod_eq_of_lt lt,uint64_toNat_ofNat_lt lt,Bool.eq_iff_iff,Nat.beq_eq_true_eq,
    Nat.beq_eq_true_eq,mask_zero]

def alignCode (x al : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.movImm .rcx (UInt64.ofNat (al-1)),.testReg .rax .rcx]

theorem align {al} (rx : Read s.mem x v) (power : al = 2^k) (bound : al < 2^64)
    (tail : ∀ t : PhysState, t.mem = s.mem → t.flagsValid = true →
      t.flags.holds .eq = (v.toNat % al == 0) → Route q mm rt t xs pc m) :
    Route q mm rt s (alignCode x al ++ xs) pc m := by
  subst al
  unfold alignCode
  apply load rx
  refine literal ?_
  let w := UInt64.ofNat (2^k-1)
  let t := (s.advance.setGpr .rax v).advance.setGpr .rcx w
  obtain ⟨dv,eq⟩ : ∃ dv, dv = evalAluOp .and .u64 v w := ⟨_,rfl⟩
  let f : Flags := {zf := dv.toNat == 0, sf := decide (2^63 ≤ dv.toNat)}
  have test : f.holds .eq = (v.toNat % 2^k == 0) := by
    change (dv.toNat == 0) = _
    rw [eq]; exact mask_test bound
  refine Route.pre ?_ (Untouched.setFlags t f true) rfl (tail _ rfl rfl test)
  intro h
  exact .next (by unfold stepPhys; rw [h]; unfold f; rw [eq]; rfl) (.refl _)

theorem sim_brAligned {al}
    (b : ControlAt z prog q r s a (.branch (.brAligned x al d) arms))
    (get : RawMachine.addrNat r x = some n) (small : n < 2^64)
    (power : al = 2^k) (bound : al < 2^64)
    (code : AtCode q s (alignCode x al ++ two .eq (dest 0) (dest 1)))
    (arm : Arm a prog arms dest (choose (n%al == 0)) u)
    (yes : (n%al == 0) = true → SlotUpdate a.cursor u d [])
    (no : (n%al == 0) = false → Retains r.regs a.cursor u) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brAligned x al d)) := by
  rw [RawMachine.narrow,get]
  refine binary (ps := s.mem.privateSpills) (d := d) (val := .zeroSlot)
    b ?_ code arm (erased b.regs yes no)
  apply align (read_addr (v := UInt64.ofNat n) b.regs (by rw [RawMachine.addr,get]; rfl)) power bound
  intro t mem valid test
  rw [uint64_toNat_ofNat_lt small] at test
  change Route _ _ _ _ _ _ s.mem
  rw [← mem]
  exact decideTwo valid test

def divCode (dest : Nat → PC) (x stride d : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.movImm .rcx (UInt64.ofNat stride),.divNz true false .rdx .rax .rcx,
   .cmpImm .rdx 0,.jcc .ne (dest 1),.divNz false false .rax .rax .rcx,
   .storePrivateSpill d .rax,.jmp (dest 0)]

def divided (m : PhysMem) (d : Nat) (v : UInt64) (stride : Nat) :=
  if v.toNat % stride == 0 then setSlot m d (UInt64.ofNat (v.toNat / stride)) else m

theorem divStep {dst : X86Reg} {rem : Bool} (hv : s.gprs.get .rax = v)
    (hw : s.gprs.get .rcx = w) (nz : w.toNat ≠ 0)
    (tail : ∀ dv, dv = evalDivNz .w64 rem false v w →
      Route q mm rt {s.advance.setGpr dst dv with flagsValid := false} xs pc m)
    (nr : dst ≠ .rsp := by decide) (nb : dst ≠ .rbp := by decide) :
    Route q mm rt s (.divNz rem false dst .rax .rcx :: xs) pc m := by
  obtain ⟨dv,hd⟩ : ∃ dv, dv = evalDivNz .w64 rem false v w := ⟨_,rfl⟩
  refine Route.pre (t := {s.advance.setGpr dst dv with flagsValid := false}) ?_ ?_ rfl (tail dv hd)
  case refine_2 =>
    cases dst <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  intro h
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [h]
  subst dv v w
  change ((guard ((s.gprs.get .rcx).toNat ≠ 0) : Option Unit).bind fun _ =>
    some (PhysStep.next {s.advance.setGpr dst (evalDivNz .w64 rem false (s.gprs.get .rax) (s.gprs.get .rcx)) with flagsValid := false})) = _
  rw [show (guard ((s.gprs.get .rcx).toNat ≠ 0) : Option Unit) = some () from ite_eq_left nz]
  rfl

theorem divide {stride} (rx : Read s.mem x v) (pos : 0 < stride) (bound : stride < 2^64) :
    Route q mm rt s (divCode dest x stride d) (dest (choose (v.toNat % stride == 0)))
      (divided s.mem d v stride) := by
  have den := uint64_toNat_ofNat_lt bound
  have ne : (UInt64.ofNat stride).toNat ≠ 0 := by rw [den]; exact Nat.ne_of_gt pos
  unfold divCode
  apply load rx
  refine literal ?_
  refine divStep (v := v) (w := UInt64.ofNat stride) rfl rfl ne ?_
  intro rem hr
  apply imm (v := rem) rfl
  intro f hf
  have test : f.holds .ne = !(v.toNat % stride == 0) := by
    change (!f.holds .eq) = _
    rw [zeroFlag hf,hr]
    change (!((UInt64.ofNat (v.toNat % (UInt64.ofNat stride).toNat)).toNat == 0)) = _
    rw [den,uint64_toNat_ofNat_lt (Nat.lt_trans (Nat.mod_lt _ pos) bound)]
  unfold divided
  cases e : v.toNat % stride == 0 <;> rw [e] at test
  · exact taken rfl test
  · apply fall rfl test
    refine divStep (v := v) (w := UInt64.ofNat stride) rfl rfl ne ?_
    intro quo hq
    change quo = UInt64.ofNat (v.toNat / (UInt64.ofNat stride).toNat) at hq
    rw [den] at hq
    rw [← hq]
    exact save jump


theorem sim_brDivLen {stride}
    (b : ControlAt z prog q r s a (.branch (.brDivLen x stride d) arms))
    (get : RawMachine.word r x = some v) (pos : 0 < stride) (bound : stride < 2^64)
    (code : AtCode q s (divCode dest x stride d))
    (arm : Arm a prog arms dest (choose (v.toNat%stride == 0)) u)
    (yes : (v.toNat%stride == 0) = true → SlotUpdate a.cursor u d [d])
    (no : (v.toNat%stride == 0) = false → Retains r.regs a.cursor u) :
    Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r (.brDivLen x stride d)) := by
  rw [RawMachine.narrow,get]
  have route := divide (mm := mm) (q := q) (rt := rt) (d := d) (dest := dest)
    (read_word b.regs get) pos bound
  dsimp only [bind,Option.bind]
  unfold divided at route
  cases e : v.toNat%stride == 0 <;> rw [e] at route arm
  · exact simple (ps := s.mem.privateSpills) b route code arm ((no e).same b.regs)
  · exact simple (ps := (setSlot s.mem d (UInt64.ofNat (v.toNat/stride))).privateSpills)
      b route code arm (b.regs.word (yes e) _)


def castCode (dest : Nat → PC) (x y d len al stride : Nat) :=
  let copyDiv := copyCode x d ++ divCode dest y stride len
  if al == 1 then copyDiv else alignCode x al ++ (.jcc .ne (dest 1) :: copyDiv)

theorem castRoute {len al stride}
    (power : al = 2^k) (bound : al < 2^64) (pos : 0 < stride) (fits : stride < 2^64)
    (small : n < 2^64) (rx : Read s.mem x (UInt64.ofNat n)) (ry : Read s.mem y v) (ne : y ≠ d) :
    Route q mm rt s (castCode dest x y d len al stride)
      (if n%al == 0 then dest (choose (v.toNat%stride == 0)) else dest 1)
      (if n%al == 0 then divided (setSlot s.mem d (UInt64.ofNat n)) len v stride else s.mem) := by
  let ptr := UInt64.ofNat n
  have rest (t : PhysState) (mem : t.mem = s.mem) :
      Route q mm rt t (copyCode x d ++ divCode dest y stride len)
        (dest (choose (v.toNat%stride == 0))) (divided (setSlot s.mem d ptr) len v stride) := by
    refine load (v := ptr) (by change Read t.mem x ptr; rw [mem]; exact rx) ?_
    apply save
    have read : Read (setSlot s.mem d ptr) y v := (spill_other s.mem ne _).trans ry
    rw [← mem] at read ⊢
    exact divide (s := (t.advance.setGpr .rax ptr).putSlot d .rax) read pos fits
  unfold castCode
  dsimp only
  split
  · rename_i one
    rw [Nat.beq_eq.mp one,Nat.mod_one]
    exact rest s rfl
  apply align rx power bound
  intro t mem valid test
  rw [uint64_toNat_ofNat_lt small] at test
  have comp : t.flags.holds .ne = !(n%al == 0) := congrArg Bool.not test
  cases e : n%al == 0 <;> rw [e] at comp
  · rw [← mem]; exact taken valid comp
  · exact fall valid comp (rest t.advance mem)

theorem rawCast {ty len al stride} (hw : prog.wordWidth = .w64)
    (size : ty.byteSize? .w64 prog.schema = some stride) (alignment : ty.align? .w64 prog.schema = some al)
    (get : RawMachine.addrNat r x = some n) (hx : r.regs.find? x = some val)
    (hy : RawMachine.word r y = some v) :
    RawMachine.narrow prog ft choice r (.brPoolCastPod ty x y d len) =
      (if n % al != 0 || v.toNat % stride != 0 then some (1,r)
       else some (0,{r with regs := (r.regs.insert d val).insert len (RawMachine.num (v.toNat/stride))})) := by
  rw [RawMachine.narrow,hw,size,alignment,get,hy,hx]
  dsimp only [bind,Option.bind]
  split
  · rename_i one
    rw [Nat.beq_eq.mp one,Nat.mod_one]
    unfold bne
    cases v.toNat % stride == 0 <;> rfl
  · split <;> rfl

theorem sim_brPoolCastPod {ty len al stride}
    (b : ControlAt z prog q r s a (.branch (.brPoolCastPod ty x y d len) arms))
    (size : ty.byteSize? .w64 prog.schema = some stride) (alignment : ty.align? .w64 prog.schema = some al)
    (power : al = 2^k) (bound : al < 2^64) (pos : 0 < stride) (fits : stride < 2^64)
    (get : RawMachine.addrNat r x = some n) (small : n < 2^64)
    (hx : r.regs.find? x = some val) (img : WordImage r.heap val (UInt64.ofNat n))
    (hy : RawMachine.word r y = some v) (ne : y ≠ d)
    (code : AtCode q s (castCode dest x y d len al stride))
    (yes : n%al = 0 → v.toNat%stride = 0 → ∃ o u, Arm a prog arms dest 0 u ∧
      SlotUpdate a.cursor o d [d] ∧ SlotUpdate o u len [len])
    (no : n%al ≠ 0 ∨ v.toNat%stride ≠ 0 → ∃ u, Arm a prog arms dest 1 u ∧
      Retains r.regs a.cursor u [d]) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brPoolCastPod ty x y d len)) := by
  let ptr := UInt64.ofNat n
  let m := setSlot s.mem d ptr
  have route := castRoute (dest := dest) (len := len) (s := s) (q := q) (mm := mm) (rt := rt)
    power bound pos fits small (img.read b.regs hx) (read_word b.regs hy) ne
  rw [rawCast b.sim.program.width size alignment get hx hy]
  unfold bne
  cases ea : n%al == 0 <;> rw [ea] at route
  · obtain ⟨u,arm,keep⟩ := no (.inl (fun eq => Bool.noConfusion (ea.symm.trans (Nat.beq_eq.mpr eq))))
    exact simple (ps := s.mem.privateSpills) b route code arm (keep.regs b.regs (fun _ _ => rfl))
  · unfold divided at route
    cases ev : v.toNat%stride == 0 <;> rw [ev] at route
    · obtain ⟨u,arm,keep⟩ := no (.inr (fun eq => Bool.noConfusion (ev.symm.trans (Nat.beq_eq.mpr eq))))
      exact simple (ps := m.privateSpills) b route code arm (keep.regs b.regs
        (fun _ h => spill_other s.mem (fun e => h (List.mem_singleton.mpr e)) _))
    · obtain ⟨o,u,arm,fst,snd⟩ := yes (Nat.beq_eq.mp ea) (Nat.beq_eq.mp ev)
      exact simple (ps := (setSlot m len (UInt64.ofNat (v.toNat/stride))).privateSpills)
        b route code arm ((img.write b.regs fst).word snd _)


def idxCode (dest : Nat → PC) (x y : Nat) : List PhysInstr :=
  [.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx,
   .jcc .lt (dest 0),.jcc .eq (dest 1),.jmp (dest 2)]

def order (v w : UInt64) := if v.toNat < w.toNat then 0 else if v.toNat == w.toNat then 1 else 2

theorem indexRoute (rx : Read s.mem x v) (ry : Read s.mem y w) :
    Route q mm rt s (idxCode dest x y) (dest (order v w)) s.mem := by
  unfold idxCode order
  apply load rx
  refine load (v := w) (by exact ry) ?_
  apply cmp (v := v) (w := w) rfl rfl
  intro f hf
  have lt : f.holds .lt = decide (v.toNat < w.toNat) := by rw [hf]; rfl
  have eq := zeroFlag hf
  split
  · rename_i h; exact taken rfl (lt.trans (decide_eq_true h))
  · rename_i h
    apply fall rfl (lt.trans (decide_eq_false h))
    cases e : v.toNat == w.toNat <;> rw [e] at eq
    · exact fall rfl eq jump
    · exact taken rfl eq

def idxArm (i j n pre post rem : Nat) (extra : Bool) :=
  copyCode i pre ++ (diffCode i n post true ++ (if extra then diffCode i j rem true else []))

def splitEnv (e : RegEnv) (v w : UInt64) (pre one post : Nat) :=
  ((e.insert pre (.word v)).insert one .zeroSlot).insert post (RawMachine.num (w.toNat-v.toNat-1))

structure IndexLayout (o u : Out) (i j n pre one post rem : Nat) (extra : Bool) : Prop where
  fresh : i ≠ pre ∧ n ≠ pre ∧ j ≠ pre ∧ i ≠ post ∧ j ≠ post
  slots : ∃ t t' t'', SlotUpdate o t pre [pre] ∧ SlotUpdate t t' one [] ∧
    SlotUpdate t' t'' post [post] ∧ (if extra then SlotUpdate t'' u rem [rem] else t'' = u)

theorem indexArm {len pre one post rem extra} {size : UInt64}
    (b : ControlAt z prog q r s a (.branch c arms))
    (route : Route q mm rt s xs (dest k) s.mem) (code : AtCode q s xs)
    (rx : Read s.mem x v) (ry : Read s.mem y w) (rn : Read s.mem len size)
    (lt : v.toNat < size.toNat) (lt' : extra = true → v.toNat < w.toNat)
    (arm : Arm a prog arms dest k u (idxArm x y len pre post rem extra))
    (layout : ∃ start, Retains r.regs a.cursor start ∧ IndexLayout start u x y len pre one post rem extra) :
    let e := splitEnv r.regs v size pre one post
    Result z prog q mm rt s arms (some (k,{r with regs := (if extra then (e.insert rem (RawMachine.num (w.toNat-v.toNat-1))) else e)})) := by
  obtain ⟨_,keep,layout⟩ := layout
  obtain ⟨ip,np,jp,iq,jq⟩ := layout.fresh
  obtain ⟨t,t',t'',p,o,h,last⟩ := layout.slots
  let m := setSlot (setSlot s.mem pre v) post (UInt64.ofNat (size.toNat-v.toNat-1))
  have start (t : PhysState) (eq : t.mem = s.mem) :
      Executes mm rt q t (copyCode x pre ++ diffCode x len post true) m := by
    refine Executes.thenDo (xs := copyCode x pre) (exec_copy (v := v) (by rw [eq]; exact rx) pre) ?_
    intro z hz
    rw [eq] at hz
    have e := exec_pred (q := q) (mm := mm) (rt := rt) (Read.after rx ip hz)
      (Read.after rn np hz) lt post
    rw [hz] at e
    exact e
  have regs : SeedRegs r.heap (splitEnv r.regs v size pre one post) m t'' :=
    (((keep.same b.regs).word p v).erase o).word h _
  unfold idxArm at arm
  rw [← List.append_assoc] at arm
  cases extra
  · change t'' = u at last
    subst t''
    rw [ite_eq_right (by decide : ¬ false = true),List.append_nil] at arm
    exact arrive (ps := m.privateSpills) b route code arm start regs (.refl _) b.sim.heap
  · refine arrive (ps := (setSlot m rem (UInt64.ofNat (w.toNat-v.toNat-1))).privateSpills)
      b route code arm ?_ (regs.word last _) (.refl _) b.sim.heap
    intro z eq
    refine (start z eq).thenDo ?_
    intro z' hz
    have ri : Read m x v := (spill_other _ iq _).trans ((spill_other _ ip _).trans rx)
    have rj : Read m y w := (spill_other _ jq _).trans ((spill_other _ jp _).trans ry)
    have e := exec_pred (q := q) (mm := mm) (rt := rt) (s := z')
      (by rw [hz]; exact ri : Read z'.mem x v) (by rw [hz]; exact rj : Read z'.mem y w) (lt' rfl) rem
    rw [hz] at e
    exact e


theorem sim_brLtIdx {len pre one post rem p0 p1} {size : UInt64}
    (b : ControlAt z prog q r s a (.branch (.brLtIdx x y len p0 p1 pre one post rem) arms))
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (hn : RawMachine.word r len = some size)
    (lx : v.toNat < size.toNat) (ly : w.toNat < size.toNat)
    (code : AtCode q s (idxCode dest x y))
    (site : ∀ i j k extra, (i = x ∧ j = y ∧ k = 0 ∧ extra = true) ∨
      (i = x ∧ j = y ∧ k = 1 ∧ extra = false) ∨ (i = y ∧ j = x ∧ k = 2 ∧ extra = true) →
      ∃ u, Arm a prog arms dest k u (idxArm i j len pre post rem extra) ∧
        ∃ start, Retains r.regs a.cursor start ∧ IndexLayout start u i j len pre one post rem extra) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brLtIdx x y len p0 p1 pre one post rem)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  have rn := read_word b.regs hn
  have route := indexRoute (dest := dest) (mm := mm) (q := q) (rt := rt) rx ry
  unfold order at route
  rw [RawMachine.narrow,hx,hy,hn]
  dsimp only [bind,Option.bind,pure,Pure.pure,RawMachine.splitIndex,RawMachine.bind,RawMachine.bindVals]
  rcases Nat.lt_trichotomy v.toNat w.toNat with lt | eq | gt
  · have ne : (v.toNat == w.toNat) = false := Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (Nat.ne_of_lt lt))
    obtain ⟨_,arm,layout⟩ := site x y 0 true (.inl ⟨rfl,rfl,rfl,rfl⟩)
    rw [ite_eq_left lt] at route
    rw [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt),ne,ite_eq_left lt,
      RawMachine.num,UInt64.ofNat_toNat]
    exact indexArm b route code rx ry rn lx (fun _ => lt) arm layout
  · obtain ⟨_,arm,layout⟩ := site x y 1 false (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))
    have same : (v.toNat == w.toNat) = true := Nat.beq_eq.mpr eq
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)),ite_eq_left same] at route
    rw [Nat.min_eq_left (Nat.le_of_eq eq),ite_eq_left same,RawMachine.num,UInt64.ofNat_toNat]
    exact indexArm b route code rx ry rn lx (by intro h; cases h) arm layout
  · have ne : (v.toNat == w.toNat) = false :=
      Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (Ne.symm (Nat.ne_of_lt gt)))
    obtain ⟨_,arm,layout⟩ := site y x 2 true (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),ne] at route
    rw [Nat.min_eq_right (Nat.le_of_lt gt),Nat.max_eq_left (Nat.le_of_lt gt),ne,
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),RawMachine.num,UInt64.ofNat_toNat]
    exact indexArm b route code ry rx rn ly (fun _ => gt) arm layout



def nicheCode (dest : Nat → PC) (x : Nat) :=
  .loadPrivateSpill x .rax :: .cmpImm .rax 0 :: two .eq (dest 0) (dest 1)

theorem niche (rx : Read s.mem x v) :
    Route q mm rt s (nicheCode dest x) (dest (choose (v.toNat == 0))) s.mem := by
  apply load rx
  apply imm (v := v) rfl
  intro f hf
  exact decideTwo rfl (zeroFlag hf)

inductive PackTest (r : RawState) (dest : Nat → PC) (src : List VReg) :
    Option VReg → PackDisc → List PhysInstr → Nat → Prop where
  | unit {tag} : PackTest r dest src tag .unit [.jmp (dest 0)] 0
  | tag {x : VReg} {v : UInt64} {n : Nat} : RawMachine.word r x = some v → v.toNat ≤ n → n < 2^64 →
      PackTest r dest src (some x) .tag (.loadPrivateSpill x .rax :: switchCode dest n) v.toNat
  | zero {tag i} {x : VReg} {v : UInt64} : listGet src i = some x → RawMachine.word r x = some v →
      PackTest r dest src tag (.nicheZero i) (nicheCode dest x) (choose (v.toNat == 0))
  | null {tag i} {x : VReg} {v : UInt64} : listGet src i = some x → r.regs.find? x = some (.word v) →
      v.toNat = 0 → PackTest r dest src tag (.nicheNull i) (nicheCode dest x) 0
  | ptr {tag i} {x l off : Nat} {v : UInt64} : listGet src i = some x → r.regs.find? x = some (.ptr l off) →
      RegAddr r.heap l off v → v.toNat ≠ 0 →
      PackTest r dest src tag (.nicheNull i) (nicheCode dest x) 1

theorem PackTest.run {tag disc} (test : PackTest r dest src tag disc xs k)
    (regs : SeedRegs r.heap r.regs s.mem out) :
    RawMachine.packArm r tag src disc = some k ∧ Route q mm rt s xs (dest k) s.mem := by
  cases test with
  | unit => exact ⟨rfl,jump⟩
  | @tag x v n get le bound =>
    constructor
    · rw [RawMachine.packArm]; dsimp only [bind,Option.bind]; rw [get]; rfl
    · apply load (read_word regs get)
      rw [← Nat.min_eq_left le]
      exact runDispatch bound (v := v) rfl
  | zero slot get =>
    exact ⟨by rw [RawMachine.packArm,slot]; dsimp only [bind,Option.bind]; rw [get]; rfl,niche (read_word regs get)⟩
  | @null tag i x v slot get e =>
    constructor
    · rw [RawMachine.packArm,slot]; dsimp only [bind,Option.bind]; rw [get]; dsimp only; rw [e]; rfl
    · have h := niche (dest := dest) (q := q) (mm := mm) (rt := rt) (s := s)
        ((WordImage.word v).read regs get)
      rw [e] at h; exact h
  | @ptr tag i x l off v slot get addr ne =>
    constructor
    · rw [RawMachine.packArm,slot]; dsimp only [bind,Option.bind]; rw [get]; rfl
    · have h := niche (dest := dest) (q := q) (mm := mm) (rt := rt) (s := s)
        ((WordImage.ptr addr).read regs get)
      unfold choose at h
      rw [ite_eq_right (show ¬(v.toNat == 0) = true from mt Nat.eq_of_beq_eq_true ne)] at h
      exact h

theorem sim_brOpenPack {pid pools pv tag tok specs pd spec aux start}
    (b : ControlAt z prog q r s a (.branch (.brOpenPack pid pools pv tag src tok specs) arms))
    (get : prog.packs.lookup? pid = some pd) (test : PackTest r dest src tag pd.disc xs k)
    (code : AtCode q s xs) (hit : listGet specs k = some spec)
    (vals : RawMachine.values r (src.take spec.valDsts.length) = some vs)
    (flat : ∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes)
    (arity : spec.valDsts.length ≤ src.length)
    (fresh : ∀ d ∈ spec.valDsts, d ∉ src.take spec.valDsts.length)
    (keep : Retains r.regs a.cursor start) (slots : WordSlots start spec.valDsts aux) (zero : WitnessSlots aux spec.zeroWitDsts u)
    (arm : Arm a prog arms dest k u (copies (src.take spec.valDsts.length) spec.valDsts)) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brOpenPack pid pools pv tag src tok specs)) := by
  obtain ⟨idx,route⟩ := test.run (q := q) (mm := mm) (rt := rt) b.regs
  obtain ⟨_,read,img⟩ := read_many b.regs vals flat
  obtain ⟨ps,env,eq,ex,regs⟩ := slots.copy (mm := mm) (rt := rt) (q := q) (keep.same b.regs) read img
    (by rw [List.length_take,Nat.min_eq_left arity]) fresh (fun _ _ rs => zero.erase rs)
  rw [List.append_nil] at ex
  rw [RawMachine.narrow,get]
  dsimp only [bind,Option.bind]
  rw [idx]
  dsimp only
  rw [hit]
  dsimp only
  rw [RawMachine.unpack,vals]
  dsimp only [bind,Option.bind,RawMachine.bind]
  rw [eq]
  exact arrive b route code arm ex regs (.refl _) b.sim.heap


abbrev Projection := (VReg × VReg) × FieldLayout

def projects (x : VReg) (fs : List Projection) :=
  fs.flatMap fun p => fieldCode x p.1.1 p.2.off

def fieldsAt (l off : Nat) (r : RawState) (fs : List Projection) :=
  fs.foldl (fun y ((d,one),f) => RawMachine.field y l off f d one) r

inductive ProjectSlots (x : VReg) : Out → List Projection → Out → Prop where
  | nil {o : Out} : ProjectSlots x o [] o
  | cons {o t t' u : Out} {d one : Nat} {f fs} : x ≠ d → SlotUpdate o t d [d] →
      SlotUpdate t t' one [] → ProjectSlots x t' fs u → ProjectSlots x o (((d,one),f)::fs) u

theorem ProjectSlots.run {fs l} (slots : ProjectSlots x out fs u)
    (regs : SeedRegs r.heap r.regs m out) (addr : RegAddr r.heap l off v) (rx : Read m x v) :
    ∃ env ps, fieldsAt l off r fs = {r with regs := env} ∧
      (∀ s : PhysState, s.mem = m → Executes mm rt q s (projects x fs) {m with privateSpills := ps}) ∧
      SeedRegs r.heap env {m with privateSpills := ps} u := by
  induction slots generalizing r m with
  | nil => exact ⟨_,m.privateSpills,rfl,fun _ e => by rw [← e]; exact exec_nil,regs⟩
  | @cons o t t' u d one f fs ne fst wit _ ih =>
    let w := addDisp v.toNat (.ofNat f.off)
    have high : RegAddr r.heap l (off+f.off) w := by
      obtain ⟨block,get,hv⟩ := addr
      refine ⟨_,get,?_⟩
      unfold w
      rw [hv,addDisp,ofNat_add,Nat.add_assoc]
    obtain ⟨env,ps,eq,ex,rs⟩ := ih (r := RawMachine.field r l off f d one)
      ((regs.ptr fst high).erase wit) addr ((spill_other m ne _).trans rx)
    refine ⟨env,ps,eq,?_,rs⟩
    intro s e
    subst m
    refine Executes.thenDo (xs := fieldCode x d f.off) (m := setSlot s.mem d w) ?_ ex
    intro code
    unfold fieldCode at code
    let a := s.advance.setGpr .rax v
    have mid := code.tail (t := a) rfl
    have lea : PhysExec q mm rt a (.running (a.advance.setGpr .rax w)) :=
      .next (by unfold stepPhys; rw [mid.head]; rfl) (.refl _)
    exact ⟨_,(step_loadPrivateSpill code.head rx).trans
      (lea.trans (step_storePrivateSpill (mid.tail rfl).head)),rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem discBytes (len : bs.length = n) :
    let b : AllocBlock := ⟨0,8,bs.length,8,bs.map some,false,false,true⟩
    let image : RawHeap := {blocks := [b], nextLoc := 1}
    image.readBytes 0 0 n = some bs := by
  subst n
  change (if true = true ∧ 0+bs.length ≤ bs.length ∧ (bs.map some).length = bs.length then
    RawHeap.collect (((bs.map some).drop 0).take bs.length) else none) = some bs
  rw [ite_eq_left (show true = true ∧ 0+bs.length ≤ bs.length ∧ (bs.map some).length = bs.length
    from ⟨rfl,by rw [Nat.zero_add]; exact Nat.le_refl _,List.length_map _⟩),List.drop_zero,
    ← List.map_take,List.take_length,RawHeap.collect_map]

theorem readDisc {l block delta} (image : SeedHeap r.heap s.mem z)
    (regs : SeedRegs r.heap r.regs s.mem out)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (bytes : r.heap.readBytes l (off+delta) width.byteWidth = some bs)
    (len : bs.length = width.byteWidth) (dec : decodeLE width bs = some v)
    (tail : ∀ t : PhysState, t.mem = s.mem → t.gprs.get .rax = v → Route q mm rt t xs pc s.mem) :
    Route q mm rt s (.loadPrivateSpill x .r10 :: .loadMem width .rax .r10 (.ofNat delta) :: xs)
      pc s.mem := by
  obtain ⟨rd,bound⟩ := image.read get (len.symm ▸ bytes : r.heap.readBytes l (off+delta) bs.length = some bs)
  rw [← Nat.add_assoc] at rd bound
  rw [len] at bound
  have enc := encodeLE_decodeLE dec
  have norm := decodeLE_encodeLE width v
  rw [enc,dec] at norm
  rw [← enc] at rd
  apply load (read_ptr regs ptr get)
  let t := s.advance.setGpr .r10 (UInt64.ofNat (block.baseAddr+off))
  refine Route.pre (t := t.advance.setGpr .rax (width.trunc64 v)) ?_
    (Untouched.setGpr t (by decide) (by decide)) rfl (tail _ rfl (Option.some.inj norm).symm)
  exact fun fetch => step_loadMem fetch rfl rd bound


def discCode (dest : Nat → PC) (x n : Nat) : DiscSpec → List PhysInstr
  | .unit => [.jmp (dest 0)]
  | .tag d w => .loadPrivateSpill x .r10 :: .loadMem w .rax .r10 (.ofNat d) :: switchCode dest n
  | .nicheZero d => .loadPrivateSpill x .r10 :: .loadMem .u64 .rax .r10 (.ofNat d) ::
    .cmpImm .rax 0 :: two .eq (dest 0) (dest 1)

theorem discRoute {l block disc} (image : SeedHeap r.heap s.mem z)
    (regs : SeedRegs r.heap r.regs s.mem out)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (bytes : r.heap.readBytes l (off+(Verify.discRange .w64 disc 0).1)
      (Verify.discRange .w64 disc 0).2 = some bs)
    (len : bs.length = (Verify.discRange .w64 disc 0).2)
    (pick : Conc.discArm .w64 disc bs = some k) (le : k ≤ n) (bound : n < 2^64) :
    Route q mm rt s (discCode dest x n disc) (dest k) s.mem := by
  have decode {w : IntWidth} (size : bs.length = w.byteWidth) :
      decodeLE w bs = some (UInt64.ofNat (decodeBytesNat bs)) := by
    unfold decodeLE decodeWidth
    rw [size,nat_beq_self]; rfl
  cases disc with
  | unit => cases pick; exact jump
  | tag d w =>
    change bs.length = w.byteWidth at len
    unfold Conc.discArm at pick
    dsimp only [RawHeap.discArm] at pick
    rw [show WordWidth.w64.byteWidth = 8 from rfl] at pick
    rw [discBytes len] at pick
    cases pick
    apply readDisc image regs ptr get bytes len (decode len)
    intro t mem hv
    rw [← mem,← Nat.min_eq_left le,← uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt le bound)]
    exact runDispatch bound hv
  | nicheZero d =>
    change bs.length = 8 at len
    unfold Conc.discArm at pick
    dsimp only [RawHeap.discArm] at pick
    rw [show WordWidth.w64.byteWidth = 8 from rfl] at pick
    rw [discBytes len] at pick
    cases pick
    apply readDisc image regs ptr get bytes len (decode (w := .u64) len)
    intro t mem hv
    apply imm hv
    intro f hf
    have lt := decodeBytesNat_lt bs
    rw [len,pow256_8_eq] at lt
    have test := zeroFlag hf
    rw [uint64_toNat_ofNat_lt lt] at test
    change f.holds .eq = (decodeBytesNat bs == 0) at test
    rw [← mem]
    have eq : choose (decodeBytesNat bs == 0) = (if decodeBytesNat bs = 0 then 0 else 1) := by
      unfold choose
      cases Nat.decEq (decodeBytesNat bs) 0 with
      | isTrue e => rw [e]; rfl
      | isFalse e => rw [ite_eq_right e,ite_eq_right (show ¬(decodeBytesNat bs == 0) = true from mt Nat.eq_of_beq_eq_true e)]
    rw [← eq]
    exact decideTwo rfl test


inductive MatchSlots (o u : Out) (x k : Nat) (ar : ArmLayout) :
    Owner PoolRef → MatchArmSpecs → List Projection → Prop where
  | cell {cell ss spec} : listGet ss k = some spec → u = o →
      MatchSlots o u x k ar (.cell cell) (.cell ss) []
  | pool {pool dep ss} {ds : List (VReg × VReg)} : listGet ss k = some ds →
      ds.length = ar.fields.length → ProjectSlots x o (ds.zip ar.fields) u →
      MatchSlots o u x k ar (.pool pool dep) (.pool ss) (ds.zip ar.fields)

theorem sim_brMatch {tid one cap specs pools owner lo hi cl l block ar fs start}
    (b : ControlAt z prog q r s a (.branch (.brMatch tid x one cap specs) arms))
    (ty : ft.valTy x = some (.ptr (.data tid pools) owner lo hi))
    (schema : prog.schema.lookup? tid = some cl)
    (ptr : RawMachine.ptr r x = some (l,off)) (get : r.heap.getBlock l = some block)
    (bytes : r.heap.readBytes l (off+(Verify.discRange .w64 cl.disc 0).1)
      (Verify.discRange .w64 cl.disc 0).2 = some bs)
    (len : bs.length = (Verify.discRange .w64 cl.disc 0).2)
    (pick : Conc.discArm .w64 cl.disc bs = some k) (le : k ≤ n) (bound : n < 2^64)
    (hit : listGet cl.arms k = some ar)
    (keep : Retains r.regs a.cursor start) (slots : MatchSlots start u x k ar owner specs fs)
    (code : AtCode q s (discCode dest x n cl.disc))
    (arm : Arm a prog arms dest k u (projects x fs)) :
    Result z prog q mm rt s arms
      (RawMachine.narrow prog ft choice r (.brMatch tid x one cap specs)) := by
  have route := discRoute (mm := mm) (q := q) (rt := rt) (dest := dest)
    b.sim.heap b.regs ptr get bytes len pick le bound
  have raw : RawMachine.matchArm prog ft r tid x specs = some (k,fieldsAt l off r fs) := by
    rw [RawMachine.matchArm,ty,schema,ptr,b.sim.program.width]
    dsimp only [bind,Option.bind,guard]
    rw [nat_beq_self,ite_eq_left rfl]
    dsimp only [pure,Pure.pure]
    rw [bytes]
    dsimp only
    dsimp only [Conc.discArm] at pick
    cases e : cl.disc <;> rw [e] at pick <;> dsimp only at pick ⊢ <;> rw [pick] <;> dsimp only <;> rw [hit]
    all_goals
      cases slots with
      | cell found _ => dsimp only; rw [found]; rfl
      | pool found arity _ =>
        dsimp only
        rw [found]
        dsimp only
        rw [arity,nat_beq_self]; rfl
  have proj : ProjectSlots x start fs u := by
    cases slots with
    | cell _ eq => subst u; exact .nil
    | pool _ _ slots => exact slots
  obtain ⟨env,ps,eq,ex,regs⟩ := proj.run (mm := mm) (rt := rt) (q := q)
    (keep.same b.regs) ⟨block,get,rfl⟩ (read_ptr b.regs ptr get)
  rw [RawMachine.narrow,raw,eq]
  exact arrive b route code arm ex regs (.refl _) b.sim.heap


def allocTail (dest : Nat → PC) (x ptr len : Nat) : List PhysInstr :=
  [.callExtern 0 "rt_alloc_aligned",.cmpImm .rax 0,.jcc .eq (dest 1),
    .storePrivateSpill ptr .rax,.loadPrivateSpill x .rax,.storePrivateSpill len .rax,.jmp (dest 0)]

def allocCode (dest : Nat → PC) (x y minA ptr len : Nat) : List PhysInstr :=
  if minA ≥ 2^64 then [.jmp (dest 1)] else
    [.loadPrivateSpill x .rdi,.loadPrivateSpill y .rsi,.movImm .rdx (UInt64.ofNat minA),
      .cmpReg .rsi .rdx,.jcc .lt (dest 1)] ++ allocTail dest x ptr len

def request (s : PhysState) (v w : UInt64) (minA : Nat) (f : Flags) :=
  let t := ((s.advance.setGpr .rdi v).advance.setGpr .rsi w).advance.setGpr .rdx (UInt64.ofNat minA)
  (withFlags t f).advance

def external (s : PhysState) := {s.advance with flagsValid := false}

theorem allocPrefix {minA ptr len} (rx : Read s.mem x v) (ry : Read s.mem y w)
    (small : minA < 2^64)
    (tail : ∀ f, f = cmpFlags w (UInt64.ofNat minA) →
      (w.toNat < minA → pc = dest 1 ∧ m = s.mem) ∧
      (minA ≤ w.toNat → Route q mm rt (request s v w minA f) (allocTail dest x ptr len) pc m)) :
    Route q mm rt s (allocCode dest x y minA ptr len) pc m := by
  rw [allocCode,ite_eq_right (Nat.not_le_of_lt small)]
  apply load rx
  refine load (v := w) (by exact ry) ?_
  refine literal ?_
  apply cmp (v := w) (w := UInt64.ofNat minA) rfl rfl
  intro f hf
  have test : f.holds .lt = decide (w.toNat < minA) := by
    rw [hf]
    change decide (w.toNat < (UInt64.ofNat minA).toNat) = _
    rw [uint64_toNat_ofNat_lt small]
  cases Nat.decLt w.toNat minA with
  | isTrue lt =>
    obtain ⟨rfl,rfl⟩ := (tail f hf).1 lt
    exact taken rfl (test.trans (decide_eq_true lt))
  | isFalse ge =>
    exact fall rfl (test.trans (decide_eq_false ge)) ((tail f hf).2 (Nat.le_of_not_lt ge))

theorem allocCall {result : UInt64} (decl : RuntimeDecl q 0 "rt_alloc_aligned")
    (al : s.sp % ArchId.x86_64.stackAlign = 0)
    (invoke : rt.invoke ⟨0,"rt_alloc_aligned",.sysv⟩ (external s)
      (.running ((external s).setGpr .rax result)))
    (tail : Route q mm rt ((external s).setGpr .rax result) xs pc m) :
    Route q mm rt s (.callExtern 0 "rt_alloc_aligned" :: xs) pc m :=
  Route.pre (t := (external s).setGpr .rax result)
    (fun h => .external (step_runtime decl al h) invoke (.refl _)) ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl tail

def attempt (r : RawState) (c : RawChoice) (v w : UInt64) :=
  if c.allocSuccess && Verify.pow2 w.toNat then
    r.heap.allocBlock .w64 (c.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat))
      v.toNat w.toNat false
  else none

theorem allocInvoke {minA f} (img : SeedHeap r.heap s.mem rt.zone)
    (outside : ∀ l g, attempt r choice v w = some (l,g) →
      let addr := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)
      rt.zone.outside addr v.toNat ∧ s.mem.writable addr v.toNat = true) :
    let t := external (request s v w minA f)
    let addr := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)
    match attempt r choice v w with
    | none => rt.invoke ⟨0,"rt_alloc_aligned",.sysv⟩ t (.running (t.setGpr .rax 0))
    | some (_,g) => SeedHeap g s.mem rt.zone ∧ rt.invoke ⟨0,"rt_alloc_aligned",.sysv⟩ t
        (.running (t.setGpr .rax (UInt64.ofNat addr))) :=
  rt.alloc (s := external (request s v w minA f)) choice r.nextAddr img outside


def allocated (r : RawState) (g : RawHeap) (l addr len ptr proof : Nat) (v : UInt64) :=
  {r with
    heap := g, nextAddr := max r.nextAddr (addr+v.toNat),
    regs := ((r.regs.insert len (.word v)).insert ptr (.ptr l 0)).insert proof .zeroSlot}

theorem allocRaw {cell lo hi len ptr proof mem base minA} (hw : prog.wordWidth = .w64)
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w) :
    RawMachine.narrow prog ft choice r (.brAllocCell x y minA cell lo hi len ptr proof mem base) =
      if w.toNat < minA then some (1,r) else
        match attempt r choice v w with
        | none => some (1,r)
        | some (l,g) => some (0,allocated r g l
            (choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)) len ptr proof v) := by
  rw [RawMachine.narrow,hw,hx,hy]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  unfold attempt
  cases choice.allocSuccess <;> cases Verify.pow2 w.toNat <;>
    cases e : decide (w.toNat < minA) <;>
    (first | rw [ite_eq_right (of_decide_eq_false e)] | rw [ite_eq_left (of_decide_eq_true e)]) <;>
    try rfl
  unfold RawMachine.allocate
  cases r.heap.allocBlock .w64 (choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat))
      v.toNat w.toNat false with
  | none => rfl
  | some z =>
    obtain ⟨l,g⟩ := z
    unfold RawMachine.num
    rw [UInt64.ofNat_toNat]
    rfl

theorem allocOk {ptr len minA addr} (rx : Read s.mem x v) (ry : Read s.mem y w)
    (le : minA ≤ w.toNat) (ne : x ≠ ptr) (valid : addr ≠ 0) (bound : addr < 2^64)
    (decl : RuntimeDecl q 0 "rt_alloc_aligned") (al : s.sp % ArchId.x86_64.stackAlign = 0)
    (invoke : ∀ f, let t := external (request s v w minA f)
      rt.invoke ⟨0,"rt_alloc_aligned",.sysv⟩ t (.running (t.setGpr .rax (UInt64.ofNat addr)))) :
    Route q mm rt s (allocCode dest x y minA ptr len) (dest 0)
      (setSlot (setSlot s.mem ptr (UInt64.ofNat addr)) len v) := by
  apply allocPrefix rx ry (Nat.lt_of_le_of_lt le w.toBitVec.isLt)
  intro f _
  refine ⟨fun lt => False.elim (Nat.not_lt_of_ge le lt),fun _ => ?_⟩
  apply allocCall decl (by exact al) (invoke f)
  apply imm (v := UInt64.ofNat addr) rfl
  intro flags eq
  have test := zeroFlag eq
  rw [uint64_toNat_ofNat_lt bound] at test
  apply fall rfl (test.trans (Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true valid)))
  apply save
  refine load (v := v) ?_ (save jump)
  exact (spill_other s.mem ne _).trans rx

theorem sim_brAllocCell {cell lo hi len ptr proof mem base minA ext}
    (b : ControlAt rt.zone prog q r s a
      (.branch (.brAllocCell x y minA cell lo hi len ptr proof mem base) arms))
    (budget : SufficientBudget prog ext lim choice r s a rt.zone)
    (hx : RawMachine.word r x = some v) (hy : RawMachine.word r y = some w)
    (decl : minA < 2^64 → RuntimeDecl q 0 "rt_alloc_aligned")
    (ne : x ≠ ptr) (diff : ptr ≠ len)
    (code : AtCode q s (allocCode dest x y minA ptr len))
    (yes : ∃ o t u, Arm a prog arms dest 0 u ∧ SlotUpdate a.cursor o ptr [ptr] ∧
      SlotUpdate o t len [len] ∧ SlotUpdate t u proof [])
    (no : ∃ u, Arm a prog arms dest 1 u ∧ Retains r.regs a.cursor u) :
    Result rt.zone prog q mm rt s arms (RawMachine.narrow prog ft choice r
      (.brAllocCell x y minA cell lo hi len ptr proof mem base)) := by
  have rx := read_word b.regs hx
  have ry := read_word b.regs hy
  let addr := choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr w.toNat)
  obtain ⟨u,site,keep⟩ := no
  have fail (route : Route q mm rt s (allocCode dest x y minA ptr len) (dest 1) s.mem) :=
    simple (ps := s.mem.privateSpills) b route code site (keep.same b.regs)
  rw [allocRaw b.sim.program.width hx hy]
  split
  · rename_i lt
    apply fail
    cases Nat.decLt minA (2^64) with
    | isTrue small =>
      apply allocPrefix rx ry small
      exact fun _ _ => ⟨fun _ => ⟨rfl,rfl⟩,fun ge => False.elim (Nat.not_le_of_lt lt ge)⟩
    | isFalse big => rw [allocCode,ite_eq_left (Nat.le_of_not_lt big)]; exact jump
  · rename_i ge
    have le := Nat.le_of_not_lt ge
    have small : minA < 2^64 := Nat.lt_of_le_of_lt le w.toBitVec.isLt
    have outside : ∀ l g, attempt r choice v w = some (l,g) →
        rt.zone.outside addr v.toNat ∧ s.mem.writable addr v.toNat = true := by
      intro l g e
      unfold attempt at e
      split at e
      · rename_i ok
        obtain ⟨succ,pow⟩ := Bool.and_eq_true_iff.mp ok
        exact budget.alloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.expr hx hy succ pow le e
      · cases e
    have inv (f) := allocInvoke (minA := minA) (f := f) b.sim.heap outside
    cases ha : attempt r choice v w with
    | none =>
      apply fail
      apply allocPrefix rx ry small
      intro f _
      refine ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ?_⟩
      have call := inv f
      rw [ha] at call
      apply allocCall (decl small) (by exact budget.aligned) (result := 0) call
      apply imm (v := 0) rfl
      intro flags eq
      exact taken rfl ((zeroFlag eq).trans rfl)
    | some pair =>
      obtain ⟨l,g⟩ := pair
      have ok : r.heap.allocBlock .w64 addr v.toNat w.toNat false = some (l,g) := by
        unfold attempt at ha
        split at ha
        · exact ha
        · cases ha
      have facts : StableBlocks r.heap g ∧ addr ≠ 0 ∧ addr < 2^64 := by
        refine ⟨⟨?_,fun _ blk hit => ⟨_,RawHeap.alloc_preserves ok hit,rfl,rfl,rfl⟩⟩,?_⟩
        · unfold RawHeap.allocBlock at ok; split at ok <;> cases ok; rfl
        · unfold RawHeap.allocBlock at ok
          split at ok
          · rename_i good
            exact ⟨Nat.ne_of_gt good.2.1,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) good.2.2.2.2.1⟩
          · cases ok
      obtain ⟨stable,pos,lt⟩ := facts
      obtain ⟨o,t,u,arm,pSlot,nSlot,wit⟩ := yes
      have reg : RegAddr g l 0 (UInt64.ofNat addr) := ⟨_,(RawHeap.alloc_fresh ok).2.2.2,rfl⟩
      have regs := (((stable.regs (m' := s.mem) b.regs rfl).ptr pSlot reg).word nSlot v).swap diff
      have img := inv {}
      rw [ha] at img
      refine arrive (ps := (setSlot (setSlot s.mem ptr (UInt64.ofNat addr)) len v).privateSpills)
        b (allocOk rx ry le ne pos lt (decl small) budget.aligned ?_) code arm
        (fun t e => by have h := exec_nil (s := t) (mm := mm) (rt := rt) (q := q); rw [e] at h; exact h) (regs.erase wit) stable img.1
      intro f
      have call := inv f
      rw [ha] at call
      exact call.2

end Branch


namespace SeedX86

/-- An emitter prefix freezes all earlier instruction positions. Label values
and frame sizes are deliberately read from the final output. -/
structure Prefix (o u : Out) : Prop where
  size : o.code.size ≤ u.code.size
  code : ∀ i < o.code.size, u.code[i]? = o.code[i]?
  patches : ∃ later, u.patches = later ++ o.patches ∧ ∀ e ∈ later, o.code.size ≤ e.1

def Below (o : Out) := ∀ e ∈ o.patches, e.1 < o.code.size

variable {o t final : Out} {fid j : Nat} {ys : List PhysInstr}

theorem Prefix.refl (o : Out) : Prefix o o :=
  ⟨Nat.le_refl _,fun _ _ => rfl,[],rfl,by intro _ h; cases h⟩

theorem Prefix.trans (a : Prefix o u) (b : Prefix u t) : Prefix o t := by
  obtain ⟨ys,hy,ly⟩ := b.patches
  obtain ⟨xs,hx,lx⟩ := a.patches
  refine ⟨Nat.le_trans a.size b.size,fun i lt =>
    (b.code _ (Nat.lt_of_lt_of_le lt a.size)).trans (a.code i lt),ys ++ xs,
    by rw [hy,hx,List.append_assoc],?_⟩
  intro e mem
  exact (List.mem_append.mp mem).elim (fun h => Nat.le_trans a.size (ly e h)) (lx e)

theorem Prefix.emit (o : Out) (i : PhysInstr) : Prefix o (o.emit i) := by
  refine ⟨by dsimp only [Out.emit]; rw [Array.size_push]; exact Nat.le_succ _,?_,[],rfl,by intro _ h; cases h⟩
  intro j lt
  exact (Array.getElem?_push_lt lt).trans (Array.getElem?_eq_getElem lt).symm

theorem Prefix.patch (o : Out) (p : Patch) : Prefix o (o.patch p) := by
  refine ⟨by dsimp only [Out.patch]; rw [Array.size_push]; exact Nat.le_succ _,?_,[(o.code.size,p)],rfl,?_⟩
  · intro j lt
    exact (Array.getElem?_push_lt lt).trans (Array.getElem?_eq_getElem lt).symm
  · intro e h
    cases List.mem_singleton.mp h
    exact Nat.le_refl _

private theorem skipPatches (xs : List (Nat × Patch)) (r : Patch → PhysInstr)
    (init : Option PhysInstr) (miss : ∀ e ∈ xs, e.1 ≠ j) :
    xs.foldl (fun old e => if e.1 = j then some (r e.2) else old) init = init := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ite_eq_right (miss _ (.head _))]
    exact ih fun _ h => miss _ (.tail _ h)

def imageAt (final o : Out) (fid j : Nat) :=
  o.patches.foldl (fun old e =>
    if e.1 = j then some (final.resolvePatch fid e.2) else old) o.code[j]?

private theorem foldPatches {α β : Type} (f : α → β → α) (xs ys : List β) (a : α) :
    (xs ++ ys).foldl f a = ys.foldl f (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (f a x)

theorem Prefix.image (p : Prefix o u) (lt : j < o.code.size) :
    imageAt final u fid j = imageAt final o fid j := by
  obtain ⟨xs,es,lo⟩ := p.patches
  unfold imageAt
  rw [es,foldPatches,p.code _ lt,skipPatches xs _ _ (fun e h =>
    Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (lo e h))))]

/-- Composable certificates for mixed streams of literal and patched instructions. -/
structure Span (final : Out) (fid : Nat) (o u : Out) (xs : List PhysInstr) : Prop where
  extendsCode : Prefix o u
  size : u.code.size = o.code.size + xs.length
  valid : Below o → Below u
  image : Below o → ∀ i op, xs[i]? = some op →
    imageAt final u fid (o.code.size+i) = some op

theorem Span.empty (code : u.code = o.code) (patch : u.patches = o.patches) :
    Span final fid o u [] :=
  ⟨⟨by rw [code]; exact Nat.le_refl _,fun _ _ => by rw [code],[],patch,by intro _ h; cases h⟩,
    by rw [code]; rfl,by unfold Below; rw [patch,code]; exact id,by intro _ i _ h; cases i <;> cases h⟩

theorem Span.emit (o : Out) (i : PhysInstr) : Span final fid o (o.emit i) [i] := by
  refine ⟨Prefix.emit o i,Array.size_push i,?_,?_⟩
  · intro lo e h
    dsimp only [Out.emit]; rw [Array.size_push]
    exact Nat.lt_succ_of_lt (lo e h)
  intro lo j op hit
  cases j with
  | zero =>
    cases hit
    dsimp only [imageAt,Out.emit,Nat.add_zero]
    rw [skipPatches _ _ _ (fun e h => Nat.ne_of_lt (lo e h))]
    exact Array.getElem?_push_size
  | succ j => cases hit

theorem Span.patch (o : Out) (p : Patch) :
    Span final fid o (o.patch p) [final.resolvePatch fid p] := by
  refine ⟨Prefix.patch o p,Array.size_push _,?_,?_⟩
  · intro lo e h
    dsimp only [Out.patch]; rw [Array.size_push]
    rcases List.mem_cons.mp h with eq|hit
    · subst e; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (lo _ hit)
  · intro lo j op hit
    cases j with
    | zero =>
      cases hit
      unfold imageAt Out.patch
      dsimp only [List.foldl_cons,Nat.add_zero]
      rw [skipPatches _ _ _ (fun e h => Nat.ne_of_lt (lo e h))]
      exact ite_eq_left rfl
    | succ j => cases hit

theorem Span.thenDo (a : Span final fid o u xs) (b : Span final fid u t ys) :
    Span final fid o t (xs ++ ys) := by
  refine ⟨a.extendsCode.trans b.extendsCode,by rw [b.size,a.size,List.length_append,Nat.add_assoc],
    b.valid ∘ a.valid,?_⟩
  intro lo i op hit
  cases Nat.decLt i xs.length with
  | isTrue lt =>
    rw [List.getElem?_append_left lt] at hit
    rw [b.extendsCode.image (by rw [a.size]; exact Nat.add_lt_add_left lt _)]
    exact a.image lo i op hit
  | isFalse ge =>
    have le := Nat.le_of_not_lt ge
    rw [List.getElem?_append_right le] at hit
    have e := b.image (a.valid lo) _ op hit
    rw [a.size,Nat.add_assoc,Nat.add_sub_of_le le] at e
    exact e

theorem Span.add (o : Out) (xs : List PhysInstr) : Span final fid o (o.add xs) xs := by
  induction xs generalizing o with
  | nil => exact Span.empty rfl rfl
  | cons i xs ih => exact (Span.emit o i).thenDo (ih _)

theorem Span.located (a : Span final fid o u xs) (lo : Below o) (p : Prefix u final) :
    Located final fid o.code.size xs := by
  intro i op hit
  have lt : o.code.size+i < u.code.size := by
    rw [a.size]
    exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hit).1 _
  exact ⟨Nat.lt_of_lt_of_le lt p.size,(p.image lt).trans (a.image lo _ _ hit)⟩

theorem Span.dispatch {l k} (ok : dispatch o l (k+1) = .ok u) :
    Span final fid o u (Branch.switchCode (fun j => final.target fid (l+j)) k) := by
  cases k with
  | zero =>
    cases ok
    exact Span.patch o (.jump l)
  | succ k =>
    unfold SeedX86.dispatch at ok
    dsimp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok
    · split at ok
      · rename_i h; cases Nat.succ.inj (Nat.eq_of_beq_eq_true h)
      · split at ok
        · cases ok
        · cases ok
          rw [Branch.switchCode]
          have e := ((Span.emit (final := final) (fid := fid) o
            (.cmpImm .rax (.ofNat (k+1)))).thenDo (Span.patch _ (.cond .ge (l+(k+1))))).thenDo
              (Span.patch _ (.table (List.range' l (k+1))))
          have tab : (List.range' l (k+1)).map (final.target fid) =
              (List.range (k+1)).map (fun j => final.target fid (l+j)) := by
            rw [List.range'_eq_map_range,List.map_map]; rfl
          dsimp only [Out.resolvePatch,List.append_cons,List.nil_append,List.cons_append] at e
          rw [tab] at e
          exact e

end SeedX86

theorem ControlAt.span (b : ControlAt z prog q r s a e)
    (cert : Span a.layout a.src.id a.cursor u xs)
    (lo : Below a.cursor) (p : Prefix u a.layout) : AtCode q s xs :=
  b.code (cert.located lo p)

theorem BodyAt.span (b : BodyAt z prog q r s a i next)
    (emit : step prog a.cursor i = .ok u)
    (cert : Span a.layout a.src.id a.cursor u xs)
    (lo : Below a.cursor) (p : Prefix u a.layout) : StepLink prog q s a i u xs :=
  b.link emit (cert.located lo p) cert.size



namespace ABI

/- ABI moves give the concrete register and memory images in instruction
order. Stack stores carry the same separation facts as vector staging. -/
variable {fid : FuncId} {ys : List PhysInstr} {reg dst : X86Reg} {xr : X86Xmm}
  {vec : SimdWidth} {fn : PhysFunc} {t u : PhysState}

structure Frame (h : RawHeap) (s t : PhysState) : Prop where
  heap : ∀ {z}, SeedHeap h s.mem z → SeedHeap h t.mem z
  code : t.mem.code = s.mem.code
  saved : SavedWords s.callers s.mem t.mem
  callers : t.callers = s.callers
  trace : t.traceRev = s.traceRev

theorem Frame.refl (s : PhysState) : Frame h s s := ⟨id,rfl,fun _ _ => rfl,rfl,rfl⟩

theorem Frame.trans (a : Frame h s t) (b : Frame h t u) : Frame h s u :=
  ⟨fun img => b.heap (a.heap img),b.code.trans a.code,
   fun c hit => (b.saved _ (by rw [a.callers]; exact hit)).trans (a.saved _ hit),
   b.callers.trans a.callers,b.trace.trans a.trace⟩

theorem Frame.stack {rs} (a : Frame h s t) (stk : SeedStack prog q h s.mem rs s.callers) :
    SeedStack prog q h t.mem rs t.callers := by
  rw [a.callers]
  exact (StableBlocks.refl _).stack stk a.code a.saved

theorem Frame.store (vac : Vacant h base bs.length) (clear : ClearOf s.callers base bs.length) :
    Frame h s {s.advance with mem := s.mem.writeSharedBytes base bs} :=
  ⟨fun img => img.scratch vac (Nat.le_refl _) (Nat.le_refl _),rfl,clear.saved _,rfl,rfl⟩

inductive Move (h : RawHeap) (s : PhysState) : PhysInstr → PhysState → Prop where
  | load {x : Nat} {v : UInt64} {dst : X86Reg} :
      Read s.mem x v → dst ≠ .rsp → dst ≠ .rbp →
      Move h s (.loadPrivateSpill x dst) (s.advance.setGpr dst v)
  | save {x : Nat} {reg : X86Reg} :
      Move h s (.storePrivateSpill x reg) (s.putSlot x reg)
  | zero : Move h s (.movImm .r10 0) (s.advance.setGpr .r10 0)
  | read {b dst : X86Reg} {a off : Nat} {width : IntWidth} {v : UInt64} :
      s.gprs.get b = UInt64.ofNat a → BytesAt s.mem (a+off) (encodeLE width v) →
      a+off+width.byteWidth ≤ 2^64 → dst ≠ .rsp → dst ≠ .rbp →
      Move h s (.loadMem width dst b (.ofNat off)) (s.advance.setGpr dst (width.trunc64 v))
  | write {b src : X86Reg} {a off : Nat} {v : UInt64} :
      s.gprs.get b = UInt64.ofNat a → s.gprs.get src = v → s.mem.writable (a+off) 8 = true →
      Vacant h (a+off) 8 → ClearOf s.callers (a+off) 8 →
      Move h s (.storeMem .u64 b (.ofNat off) src)
        {s.advance with mem := s.mem.writeSharedBytes (a+off) (encodeLE .u64 v)}
  | loadX {vec : SimdWidth} {xr : X86Xmm} {bs : List UInt8} :
      bs.length = vec.byteSize → BytesAt s.mem s.sp bs → s.sp+bs.length ≤ 2^64 →
      Move h s (.loadVec vec xr .rsp 0) (s.advance.setXmm xr bs)
  | storeX {vec : SimdWidth} {xr : X86Xmm} {bs : List UInt8} :
      s.xmms.get xr = bs → bs.length = vec.byteSize → Scratch h s bs.length →
      Move h s (.storeVec vec .rsp 0 xr) {s.advance with mem := s.mem.writeSharedBytes s.sp bs}

theorem Move.exec (move : Move h s op t) (hit : q.fetch s.pc = some op) :
    PhysExec q mm rt s (.running t) := by
  cases move with
  | load rd _ _ => exact step_loadPrivateSpill hit rd
  | save => exact step_storePrivateSpill hit
  | zero => exact step_movImm hit
  | read addr rd bound _ _ => exact step_loadMem hit addr rd bound
  | write addr val space _ _ => exact step_storeMem hit addr val space
  | @loadX vec xr bs size rd bound =>
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [hit]
    change ((guard (s.addr .rsp 0 + vec.byteSize ≤ 2^64) : Option Unit).bind fun _ =>
      (PhysMem.readBytes s.mem.sharedBytes (s.addr .rsp 0) vec.byteSize).bind fun bytes =>
        some (PhysStep.next (s.advance.setXmm xr bytes))) = _
    have a : s.addr .rsp 0 = s.sp := by
      change (UInt64.ofNat (s.gprs.get .rsp).toNat).toNat = _
      rw [UInt64.ofNat_toNat]; rfl
    rw [a,← size,rd.read,show (guard (s.sp+bs.length ≤ 2^64) : Option Unit) = some ()
      from ite_eq_left bound]
    rfl
  | @storeX vec xr bs val size room =>
    refine .next ?_ (.refl _)
    unfold stepPhys
    rw [hit]
    let bytes := s.xmms.get xr
    change (((guard (bytes.length = vec.byteSize) : Option Unit).bind fun _ => some bytes).bind
      fun ys => (s.mem.storeBytes (s.addr .rsp 0) ys).bind fun m =>
        some (PhysStep.next {s.advance with mem := m})) = _
    have a : s.addr .rsp 0 = s.sp := by
      change (UInt64.ofNat (s.gprs.get .rsp).toNat).toNat = _
      rw [UInt64.ofNat_toNat]; rfl
    unfold bytes
    rw [val,a,show (guard (bs.length = vec.byteSize) : Option Unit) = some ()
      from ite_eq_left size,Option.bind_some,Option.bind_some,PhysMem.storeBytes,room.1]
    rfl

theorem Move.frame (move : Move h s op t) :
    Frame h s t ∧ t.sp = s.sp ∧ t.gprs.get .rbp = s.gprs.get .rbp ∧ t.pc = s.advance.pc := by
  cases move with
  | @load _ _ dst _ nr nb | @read _ dst _ _ _ _ _ _ _ nr nb =>
    refine ⟨⟨id,rfl,fun _ _ => rfl,rfl,rfl⟩,?_⟩
    all_goals first | (cases dst <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩)
  | save => exact ⟨⟨fun img => img.spills _,rfl,fun _ _ => rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  | zero | loadX => exact ⟨⟨id,rfl,fun _ _ => rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  | write _ _ _ vac clear =>
    exact ⟨Frame.store (by rw [encodeLE_length]; exact vac)
      (by rw [encodeLE_length]; exact clear),rfl,rfl,rfl⟩
  | storeX _ _ room => exact ⟨Frame.store room.2.1 room.2.2,rfl,rfl,rfl⟩

inductive Transfer (h : RawHeap) : PhysState → List PhysInstr → PhysState → Prop where
  | nil {s : PhysState} : Transfer h s [] s
  | cons {s t u : PhysState} {op : PhysInstr} {xs : List PhysInstr} :
      Move h s op t → Transfer h t xs u → Transfer h s (op::xs) u

theorem Transfer.run (tr : Transfer h s xs t) (code : AtCode q s xs) :
    PhysExec q mm rt s (.running t) ∧ Frame h s t ∧ t.sp = s.sp ∧
    t.gprs.get .rbp = s.gprs.get .rbp ∧ t.pc = (s.pc.1,s.pc.2+xs.length) := by
  induction tr with
  | nil => exact ⟨.refl _,.refl _,rfl,rfl,rfl⟩
  | cons hd _ ih =>
    obtain ⟨keep,sp,bp,pc⟩ := hd.frame
    obtain ⟨ex,rest,sp',bp',endPC⟩ := ih (code.tail pc)
    refine ⟨(hd.exec code.head).trans ex,keep.trans rest,sp'.trans sp,bp'.trans bp,?_⟩
    rw [endPC,pc,PhysState.advance,List.length_cons]
    dsimp only
    rw [Nat.add_right_comm,Nat.add_assoc]



theorem Transfer.append (a : Transfer h s xs t) (b : Transfer h t ys u) :
    Transfer h s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons hd _ ih => exact .cons hd (ih b)

def stackCode (dir : Direction) (n al : Nat) (v : VReg) (off : Nat) : List PhysInstr :=
  match dir with
  | .entry => [incoming n al off false,.storePrivateSpill v .rax]
  | .tail => [.loadPrivateSpill v .rax,incoming n al off true]
  | .call => [.loadPrivateSpill v .rax,.storeMem .u64 .rsp (.ofNat off) .rax]
  | _ => []

def stackBase (s : PhysState) (n al : Nat) :=
  if 16 < al then (s.gprs.get .rbp).toNat + 16 else s.sp+n+8

theorem incomingWord {al}
    (rd : BytesAt s.mem (stackBase s n al+off) (encodeLE .u64 v))
    (fit : stackBase s n al+off+8 ≤ 2^64) :
    Transfer h s (stackCode .entry n al d off) ((s.advance.setGpr .rax v).putSlot d .rax) := by
  have move {base off : Nat} {b : X86Reg} (addr : s.gprs.get b = UInt64.ofNat base)
      (bytes : BytesAt s.mem (base+off) (encodeLE .u64 v)) (bound : base+off+8 ≤ 2^64) :
      Transfer h s [.loadMem .u64 .rax b (.ofNat off),.storePrivateSpill d .rax]
        ((s.advance.setGpr .rax v).putSlot d .rax) := by
    have load := Move.read (h := h) (s := s) (dst := .rax) addr bytes bound (by decide) (by decide)
    rw [IntWidth.trunc64_u64] at load
    exact .cons load (.cons .save .nil)
  unfold stackBase at rd fit
  dsimp only [stackCode,incoming]
  cases Nat.decLt 16 al with
  | isTrue big =>
    rw [ite_eq_left (show al > 16 from big)]
    rw [ite_eq_left big,Nat.add_assoc,Nat.add_comm 16 off] at rd
    rw [ite_eq_left big,Nat.add_assoc (s.gprs.get .rbp).toNat 16 off,Nat.add_comm 16 off] at fit
    exact move (b := .rbp) UInt64.ofNat_toNat.symm rd fit
  | isFalse small =>
    rw [ite_eq_right (show ¬ al > 16 from small)]
    rw [ite_eq_right small,Nat.add_assoc s.sp n 8,Nat.add_assoc s.sp (n+8) off] at rd fit
    exact move (spWord s) rd fit

def stackedState (s : PhysState) (a : Nat) (v : UInt64) :=
  { (s.advance.setGpr .rax v).advance with mem := s.mem.writeSharedBytes a (encodeLE .u64 v) }

theorem stackWord {b : X86Reg} (rx : Read s.mem x v) (addr : s.gprs.get b = UInt64.ofNat base)
    (ne : b ≠ .rax) (space : s.mem.writable (base+off) 8 = true)
    (vac : Vacant h (base+off) 8) (clear : ClearOf s.callers (base+off) 8) :
    Transfer h s [.loadPrivateSpill x .rax,.storeMem .u64 b (.ofNat off) .rax]
      (stackedState s (base+off) v) := by
  refine .cons (.load rx (by decide) (by decide)) (.cons (.write ?_ rfl space vac clear) .nil)
  cases b <;> first | contradiction | exact addr

theorem tailWord {al} (rx : Read s.mem x v)
    (space : s.mem.writable (stackBase s n al+off) 8 = true)
    (vac : Vacant h (stackBase s n al+off) 8) (clear : ClearOf s.callers (stackBase s n al+off) 8) :
    Transfer h s (stackCode .tail n al x off) (stackedState s (stackBase s n al+off) v) := by
  unfold stackBase at space vac clear ⊢
  dsimp only [stackCode,incoming]
  cases Nat.decLt 16 al with
  | isTrue big =>
    rw [ite_eq_left (show al > 16 from big)]
    rw [ite_eq_left big,Nat.add_assoc (s.gprs.get .rbp).toNat 16 off,Nat.add_comm 16 off] at space vac clear ⊢
    exact stackWord (b := .rbp) rx UInt64.ofNat_toNat.symm (by decide) space vac clear
  | isFalse small =>
    rw [ite_eq_right (show ¬ al > 16 from small)]
    rw [ite_eq_right small,Nat.add_assoc s.sp n 8,Nat.add_assoc s.sp (n+8) off] at space vac clear ⊢
    exact stackWord (b := .rsp) rx (spWord s) (by decide) space vac clear

def stackEmit (dir : Direction) (o : Out) (e : Nat × Nat) :=
  match dir with
  | .entry => (o.patch (.incoming e.2 false)).emit (.storePrivateSpill e.1 .rax)
  | .tail => (o.emit (.loadPrivateSpill e.1 .rax)).patch (.incoming e.2 true)
  | .call => o.add (stackCode .call 0 0 e.1 e.2)
  | _ => o

def stackArgs (final : Out) (dir : Direction) (es : List (Nat × Nat)) :=
  es.flatMap fun e => stackCode dir final.frame final.align e.1 e.2

theorem stackSpan {final : Out} (dir : Direction) (o : Out) (es : List (Nat × Nat)) :
    Span final fid o (es.foldl (stackEmit dir) o) (stackArgs final dir es) := by
  induction es generalizing o with
  | nil => exact Span.empty rfl rfl
  | cons e es ih =>
    have hd : Span final fid o (stackEmit dir o e) (stackCode dir final.frame final.align e.1 e.2) := by
      cases dir with
      | entry => exact (Span.patch o (.incoming e.2 false)).thenDo (Span.emit _ _)
      | tail => exact (Span.emit o (.loadPrivateSpill e.1 .rax)).thenDo (Span.patch _ (.incoming e.2 true))
      | call => exact Span.add o _
      | _ => exact Span.empty rfl rfl
    exact hd.thenDo (ih _)

theorem leave (code : AtCode q s (leaveFrame fn :: xs))
    (ok : s.advance.leaveFrame fn.frameBytes fn.maxAlign = some t) :
    PhysExec q mm rt s (.running t) ∧ AtCode q t xs ∧ t.mem = s.mem ∧
    t.callers = s.callers ∧ t.traceRev = s.traceRev ∧ t.gprs.get .r10 = s.gprs.get .r10 ∧
    t.gprs.get .rax = s.gprs.get .rax ∧ t.gprs.get .rdx = s.gprs.get .rdx ∧ t.xmms = s.xmms := by
  refine ⟨exec_leaveFrame code.head ok,?_⟩
  unfold PhysState.leaveFrame at ok
  split at ok
  · dsimp only at ok
    cases hg : (guard (fn.frameBytes ≤ (s.advance.gprs.get .rbp).toNat ∧
        s.advance.sp = PhysState.frameSP (s.advance.gprs.get .rbp).toNat fn.frameBytes fn.maxAlign) :
        Option Unit) <;> rw [hg] at ok
    · cases ok
    dsimp only [bind,Option.bind,PhysState.pop] at ok
    revert ok
    generalize (guard ((s.advance.setGpr .rsp (s.advance.gprs.get .rbp)).sp + 8 < 2^64) : Option Unit) = cond
    cases cond
    · intro ok; cases ok
    dsimp only
    generalize PhysMem.read _ _ _ = rd
    cases rd <;> intro ok <;> cases ok
    exact ⟨code.tail rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · dsimp only [guard,bind,Option.bind] at ok
    split at ok <;> cases ok
    exact ⟨code.tail rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def restore (s : PhysState) (c : PhysCaller) (cs : List PhysCaller) :=
  {s.setGpr .rsp (UInt64.ofNat (s.sp+8)) with
   pc := c.pc, callers := cs, flagsValid := false, mem := {s.mem with privateSpills := c.spills}}

theorem popCaller {c cs rip} (code : q.fetch s.pc = some .ret) (stack : s.callers = c::cs)
    (base : s.sp = c.sp) (bound : c.sp+8 < 2^64)
    (rd : s.mem.read c.sp .u64 = some rip)
    (addr : (s.mem.code.find? fun x => x.1 == c.pc).map Prod.snd = some rip.toNat) :
    PhysExec q mm rt s (.running (restore s c cs)) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [code]
  change (match s.callers with
    | [] => some (PhysStep.returned s)
    | c::cs => do
      guard (s.sp = c.sp ∧ s.sp+8 < 2^64)
      let w ← s.mem.read s.sp .u64
      guard (PhysMem.codeAddr s.mem c.pc = some w.toNat)
      return PhysStep.next (restore s c cs)) = _
  rw [stack]
  dsimp only [guard,bind,Option.bind]
  rw [ite_eq_left (And.intro base (base.symm ▸ bound : s.sp+8 < 2^64)),base,rd]
  dsimp only
  change PhysMem.codeAddr s.mem c.pc = some rip.toNat at addr
  rw [ite_eq_left addr]
  rfl



/-- Result words and vector bytes in the two independent return banks. -/
inductive Results (h : RawHeap) (s : PhysState) :
    List X86Reg → List X86Xmm → List RawVal → Prop where
  | nil {gp vec} : Results h s gp vec []
  | erased {gp vec vals} : Results h s gp vec vals → Results h s gp vec (.zeroSlot::vals)
  | word {gp vec vals val} {r : X86Reg} : WordImage h val (s.gprs.get r) →
      Results h s gp vec vals → Results h s (r::gp) vec (val::vals)
  | scalar {gp vec vals} {r : X86Xmm} {width : FloatWidth} {v : UInt64} :
      decodeWidth (match width with | .f32 => .u32 | .f64 => .u64)
        ((s.xmms.get r).take width.byteWidth) = some v →
      Results h s gp vec vals → Results h s gp (r::vec) (.word v::vals)
  | vector {gp vec vals} {r : X86Xmm} {sh : SimdShape} {lanes : List UInt64} :
      SimdValWf sh lanes → s.xmms.get r = encodeSimdBytes sh lanes →
      Results h s gp vec vals → Results h s gp (r::vec) (.vec sh lanes::vals)

theorem Results.keep {gp vec} (img : Results h s gp vec vs)
    (regs : ∀ r ∈ gp, t.gprs.get r = s.gprs.get r) (xmms : t.xmms = s.xmms) :
    Results h t gp vec vs := by
  induction img with
  | nil => exact .nil
  | erased _ ih => exact .erased (ih regs)
  | word w _ ih =>
    exact .word (by rw [regs _ (.head _)]; exact w) (ih (fun _ hit => regs _ (.tail _ hit)))
  | @scalar _ _ _ _ width _ val _ ih =>
    exact .scalar (width := width) (by rw [xmms]; exact val) (ih regs)
  | vector wf val _ ih => exact .vector wf (by rw [xmms]; exact val) (ih regs)

def Returned (h : RawHeap) (s : PhysState) (cc : CallConv) (vs : List RawVal) :=
  Results h s (x86RetGprs cc) (x86RetXmms cc) vs

theorem Returned.keep {cc} (img : Returned h s cc vs)
    (ax : t.gprs.get .rax = s.gprs.get .rax) (dx : t.gprs.get .rdx = s.gprs.get .rdx)
    (xmms : t.xmms = s.xmms) : Returned h t cc vs := by
  refine Results.keep img ?_ xmms
  intro r hit
  cases cc <;> dsimp only [x86RetGprs] at hit
  all_goals try (cases hit; done)
  all_goals
    rcases List.mem_cons.mp hit with rfl|e
    · exact ax
    · rw [List.mem_singleton.mp e]; exact dx

structure Send (a : SeedSite) (r : RawState) (s t u : PhysState)
    (args : List VReg) (vs : List RawVal) (xs : List PhysInstr) : Prop where
  values : RawMachine.values r args = some vs
  transfers : Transfer r.heap s xs t
  result : Returned r.heap t a.ctx.cc vs
  leave : t.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some u

theorem Send.run (send : Send a r s t u args vs xs)
    (code : AtCode q s (xs ++ [leaveFrame a.fn,.ret])) :
    PhysExec q mm rt s (.running u) ∧ Frame r.heap s u ∧
    Returned r.heap u a.ctx.cc vs ∧ q.fetch u.pc = some .ret := by
  obtain ⟨run,frame,_,_,pos⟩ := send.transfers.run (mm := mm) (rt := rt) code.left
  obtain ⟨endRun,atU,mem,cs,log,_,ax,dx,xmms⟩ :=
    ABI.leave (mm := mm) (rt := rt) (code.right pos) send.leave
  exact ⟨run.trans endRun,frame.trans ⟨by rw [mem]; exact fun x => x,by rw [mem],
    by rw [mem]; exact fun _ _ => rfl,cs,log⟩,send.result.keep ax dx xmms,atU.head⟩

theorem sim_ret_main {caps wit}
    (b : ControlAt z prog q r s a (.ret args caps wit))
    (empty : r.hwStack = []) (main : r.callStack = [])
    (send : Send a r s t u args vs xs)
    (code : AtCode q s (xs ++ [leaveFrame a.fn,.ret])) :
    (do RawMachine.resume .w64 r (← RawMachine.values r args)) = some {r with status := .halted vs} ∧
    PhysExec q mm rt s (.halted u) ∧ SameLog r u ∧ Returned r.heap u a.ctx.cc vs := by
  obtain ⟨run,frame,res,fetch⟩ := send.run (mm := mm) (rt := rt) code
  have emptyCs : u.callers = [] := by
    have stack := frame.stack b.sim.stack
    rw [main] at stack
    generalize u.callers = cs at stack ⊢
    cases stack; rfl
  refine ⟨?_,run.trans (.returned ?_),⟨by rw [frame.trace]; exact b.sim.io,
    by rw [frame.trace]; exact b.sim.mmio⟩,res⟩
  · rw [send.values]
    change RawMachine.resume .w64 r vs = _
    rw [RawMachine.resume,empty,main]; rfl
  · unfold stepPhys
    rw [fetch]
    change (match u.callers with
      | [] => some (PhysStep.returned u)
      | c::cs => do
        guard (u.sp = c.sp ∧ u.sp+8 < 2^64)
        let w ← u.mem.read u.sp .u64
        guard (PhysMem.codeAddr u.mem c.pc = some w.toNat)
        return PhysStep.next (restore u c cs)) = _
    rw [emptyCs]


/-- Slot evidence for a simultaneous binding, including erased parameters.
All reads are in the final private image of the receiving sequence. -/
def Resident (h : RawHeap) (m : PhysMem) (o : Out) (d : VReg) (val : RawVal) :=
  let slots := o.words d
  (∀ i ∈ slots, i < o.nextSlot) ∧
  match val with
  | .zeroSlot => slots = []
  | .word w => Holds m slots [w]
  | .ptr l off => ∃ w, RegAddr h l off w ∧ Holds m slots [w]
  | .vec sh lanes => SimdValWf sh lanes ∧ ∃ ws, Holds m slots ws ∧
      ws.flatMap (encodeLE .u64) = lanes.flatMap (encodeLE sh.lane)

inductive Bindings (h : RawHeap) (m : PhysMem) (o : Out) :
    List VReg → List RawVal → Prop where
  | nil : Bindings h m o [] []
  | cons {d : VReg} {val} {ds : List VReg} {vs : List RawVal} :
      Resident h m o d val → Bindings h m o ds vs → Bindings h m o (d::ds) (val::vs)

theorem Bindings.bind (slots : Bindings h m out ds vs) (prev : SeedRegs h env m out) :
    ∃ regs, RawMachine.bindVals env ds vs = some regs ∧ SeedRegs h regs m out := by
  induction slots generalizing env with
  | nil => exact ⟨env,rfl,prev⟩
  | @cons d val ds vs hd _ ih =>
    have step : SeedRegs h (env.insert d val) m out := by
      intro i v hit
      cases Nat.decEq i d with
      | isTrue e =>
        subst i
        rw [SortedMap.find?_insert_same] at hit
        cases hit
        exact hd
      | isFalse e =>
        rw [SortedMap.find?_insert_ne _ _ e] at hit
        exact prev _ _ hit
    exact ih step

structure Receive (h : RawHeap) (env : RegEnv) (o post : Out) (ds : List VReg)
    (vs : List RawVal) (s t : PhysState) (xs : List PhysInstr) : Prop where
  transfers : Transfer h s xs t
  keep : Branch.Retains env o post (ds.flatMap post.words)
  spills : ∀ i, i ∉ ds.flatMap post.words → t.mem.readPrivateSpill i = s.mem.readPrivateSpill i
  slots : Bindings h t.mem post ds vs

theorem Receive.bind {post} (recv : Receive h env out post ds vs s t xs)
    (regs : SeedRegs h env s.mem out) :
    ∃ rs, RawMachine.bindVals env ds vs = some rs ∧ SeedRegs h rs t.mem post :=
  recv.slots.bind (recv.keep.regs regs recv.spills)

def ResumeLayout (prog : Prog) (q : PhysProg) (h : RawHeap) (f : RawFrame) (c : PhysCaller)
    (s : PhysState) (vs : List RawVal) :=
  ∀ (a : SeedSite) target args callee pre post,
    a.linked prog q f.funcId → resolve prog a.cursor target args false = .ok callee →
    marshal a.cursor .call callee.cc callee.args = .ok pre →
    c.pc.2 = (pre.add callee.setup).code.size+1 →
    invoke prog a.cursor target args f.outVals = .ok post → a.atExpr prog a.ctx post f.next →
    ∃ xs t, CodeAt a.fn c.pc.2 xs ∧ post.code.size = c.pc.2+xs.length ∧
      Receive h f.regs a.cursor post f.outVals vs s t xs

theorem sim_ret {caps wit f fs c cs}
    (b : ControlAt z prog q r s a (.ret args caps wit))
    (empty : r.hwStack = []) (raw : r.callStack = f::fs)
    (send : Send a r s t u args vs xs)
    (code : AtCode q s (xs ++ [leaveFrame a.fn,.ret]))
    (stack : s.callers = c::cs) (base : u.sp = c.sp) (bound : c.sp+8 < 2^64)
    (recv : Returned r.heap (restore u c cs) a.ctx.cc vs →
      ResumeLayout prog q r.heap f c (restore u c cs) vs) :
    Edge.Result z prog q mm rt s (do RawMachine.resume .w64 r (← RawMachine.values r args)) := by
  obtain ⟨run,frame,res,fetch⟩ := send.run (mm := mm) (rt := rt) code
  have callers := frame.callers.trans stack
  have stk := frame.stack b.sim.stack
  rw [raw,callers] at stk
  cases stk with
  | cons head rest =>
    obtain ⟨site,link,fid,regs,cells,labels,⟨rip,rd,addr⟩,
      target,params,callee,pre,post,resolve,marshal,pos,invoke,body⟩ := head
    have popped := popCaller (mm := mm) (rt := rt) fetch callers base bound rd addr
    let start := restore u c cs
    obtain ⟨ops,endS,atC,size,recv⟩ := recv (res.keep rfl rfl rfl)
      site target params callee pre post link resolve marshal pos invoke body
    have atS : AtCode q start ops :=
      ⟨site.fn,by change (q.funcs.find? fun fn => fn.id == c.pc.1) = _
                  rw [fid]; exact link.2.2.1,atC⟩
    obtain ⟨rx,keep,sp,_,pc⟩ := recv.transfers.run (mm := mm) (rt := rt) atS
    obtain ⟨env,binds,rs⟩ := recv.bind regs
    have height : start.sp = c.sp+8 := by
      change (UInt64.ofNat (u.sp+8)).toNat = _
      rw [base,uint64_toNat_ofNat_lt bound]
    let y := {r with
      funcId := f.funcId, expr := f.next, regs := env, joins := f.joins, joinLoops := f.joinLoops,
      loopTarget := f.loopTarget, hwStack := f.hwStack, callStack := fs,
      stackUsed := r.stackUsed - rawCallFrameOverhead .w64}
    refine ⟨y,?_,endS,run.trans (popped.trans rx),b.sim.program,b.sim.addresses,
      keep.heap ((frame.heap b.sim.heap).spills _),b.sim.running,
      .body (site.withScope site.ctx post) link ?_ body labels rs ?_,
      keep.stack (rest.spills _),?_,?_⟩
    · rw [send.values]
      change RawMachine.resume .w64 r vs = _
      rw [RawMachine.resume,empty,raw]
      dsimp only [bind,Option.bind]
      rw [binds]; rfl
    · change endS.pc = (f.funcId,post.code.size)
      rw [pc,size,← fid]; rfl
    · rw [sp,height]; exact cells
    · rw [keep.trace]; change u.traceRev.reverse.filterMap PhysEvent.io? = r.ioLog
      rw [frame.trace]; exact b.sim.io
    · rw [keep.trace]; change u.traceRev.reverse.filterMap PhysEvent.mmio? = r.mmioLog
      rw [frame.trace]; exact b.sim.mmio


/-- Direct labels and code pointers share the same logical entry PC. -/
inductive Jump (fid : FuncId) (s : PhysState) : PhysInstr → PhysInstr → Prop where
  | direct : Jump fid s (.callDirect fid) (.tailJmpDirect fid)
  | indirect : (s.mem.code.find? fun e => e.1.2 == 0 && e.2 == (s.gprs.get .r10).toNat).map
      (fun e => e.1.1) = some fid → Jump fid s (.callIndirect .r10) (.tailJmpIndirect .r10)

variable {callOp tailOp : PhysInstr} {target : CallTarget} {argv : List RawVal}

theorem Jump.keep (j : Jump fid s callOp tailOp) (mem : t.mem = s.mem)
    (reg : t.gprs.get .r10 = s.gprs.get .r10) : Jump fid t callOp tailOp := by
  cases j with
  | direct => exact .direct
  | indirect hit => exact .indirect (by rw [reg,mem]; exact hit)

def jumped (s : PhysState) (fid : FuncId) :=
  {s with pc := (fid,0), flagsValid := false, mem := {s.mem with privateSpills := []}}

private theorem resolveFn {v : UInt64}
    (hit : (m.code.find? fun e => e.1.2 == 0 && e.2 == v.toNat).map
      (fun e => e.1.1) = some fid) : PhysMem.resolveFn m v = some fid := by
  change ((m.code.find? fun e => e.1.2 == 0 && e.2 == v.toNat).bind
    fun e => some e.1.1) = _
  cases eq : m.code.find? fun e => e.1.2 == 0 && e.2 == v.toNat <;> rw [eq] at hit
  · cases hit
  · exact hit

theorem Jump.tail (j : Jump fid s callOp tailOp) (fetch : q.fetch s.pc = some tailOp) :
    PhysExec q mm rt s (.running (jumped s.advance fid)) := by
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [fetch]
  cases j with
  | direct => rfl
  | indirect hit =>
    have found := resolveFn (m := s.mem) (v := s.gprs.get .r10) hit
    change ((PhysMem.resolveFn s.mem (s.gprs.get .r10)).bind fun id => some (PhysStep.next (jumped s.advance id))) = _
    rw [found]; rfl

def caller (s : PhysState) : PhysCaller :=
  ⟨s.advance.pc,s.sp-8,s.mem.privateSpills⟩

def pushed (s : PhysState) (v : UInt64) :=
  {s.advance.setGpr .rsp (UInt64.ofNat (s.sp-8)) with
    mem := s.mem.writeSharedBytes (s.sp-8) (encodeLE .u64 v)}

def called (s : PhysState) (fid rip : Nat) :=
  {jumped (pushed s (UInt64.ofNat rip)) fid with callers := caller s :: s.callers}

structure PushRoom (h : RawHeap) (s : PhysState) : Prop where
  low : 8 ≤ s.sp
  writable : s.mem.writable (s.sp-8) 8 = true
  vacant : Vacant h (s.sp-8) 8
  clear : ClearOf s.callers (s.sp-8) 8

theorem PushRoom.push (room : PushRoom h s) (v : UInt64) :
    s.advance.push v = some (pushed s v) := by
  unfold PhysState.push
  rw [show (guard (8 ≤ s.advance.sp) : Option Unit) = some () from ite_eq_left room.low]
  dsimp only [bind,Option.bind,PhysMem.store,PhysMem.storeBytes]
  rw [encodeLE_length,show s.advance.mem.writable (s.advance.sp-8) IntWidth.u64.byteWidth = true
    from room.writable]
  rfl

theorem PushRoom.frame (room : PushRoom h s) (v : UInt64) : Frame h s (pushed s v) := by
  have f := Frame.store (s := s) (h := h) (base := s.sp-8) (bs := encodeLE .u64 v)
    (by rw [encodeLE_length]; exact room.vacant) (by rw [encodeLE_length]; exact room.clear)
  exact ⟨f.heap,f.code,f.saved,f.callers,f.trace⟩

theorem pushed_sp (s : PhysState) (v : UInt64) : (pushed s v).sp = s.sp-8 :=
  uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s.gprs.get .rsp).toBitVec.isLt)

def doCall (s : PhysState) (fid : FuncId) : Option PhysState := do
  guard (s.sp % ArchId.x86_64.stackAlign = 0)
  let rip ← PhysMem.codeAddr s.mem s.advance.pc
  guard (rip < 2^64)
  let t ← s.advance.push (UInt64.ofNat rip)
  return {jumped t fid with callers := ⟨s.advance.pc,t.sp,s.mem.privateSpills⟩ :: s.callers}

structure CallRoom (h : RawHeap) (s : PhysState) (rip : Nat) : Prop extends PushRoom h s where
  aligned : s.sp % ArchId.x86_64.stackAlign = 0
  addr : (s.mem.code.find? fun x => x.1 == s.advance.pc).map Prod.snd = some rip
  bound : rip < 2^64

theorem Jump.call {rip} (j : Jump fid s callOp tailOp) (fetch : q.fetch s.pc = some callOp)
    (room : CallRoom h s rip) : PhysExec q mm rt s (.running (called s fid rip)) := by
  have run : doCall s fid = some (called s fid rip) := by
    have addr : PhysMem.codeAddr s.mem s.advance.pc = some rip := room.addr
    unfold doCall
    rw [addr]
    dsimp only [bind,Option.bind,guard,pure,Pure.pure]
    rw [ite_eq_left room.aligned]
    dsimp only
    rw [ite_eq_left room.bound]
    dsimp only
    rw [room.toPushRoom.push]
    dsimp only
    rw [pushed_sp]; rfl
  refine .next ?_ (.refl _)
  unfold stepPhys
  rw [fetch]
  cases j with
  | direct =>
    change ((doCall s fid).bind fun t => some (PhysStep.next t)) = _
    rw [run]; rfl
  | indirect hit =>
    have found := resolveFn (m := s.mem) (v := s.gprs.get .r10) hit
    change ((PhysMem.resolveFn s.mem (s.gprs.get .r10)).bind fun id => (doCall s id).bind fun t => some (PhysStep.next t)) = _
    rw [found,Option.bind_some,run]; rfl


def indirectState (s : PhysState) (v : UInt64) := s.advance.setGpr .r10 v

/-- For closures the first physical argument is the environment pointer.
The following singleton proof has no machine port. -/
inductive Target (r : RawState) (s : PhysState) (vs : List RawVal) :
    CallTarget → FuncId → List RawVal → List PhysInstr → PhysState → PhysInstr → PhysInstr → Prop where
  | direct {fid : FuncId} : Target r s vs (.direct fid) fid vs [] s (.callDirect fid) (.tailJmpDirect fid)
  | indirect {fid x : Nat} {v : UInt64} :
      RawMachine.word r x = some v → RawMachine.codeId r.heap v = some fid →
      r.heap.codeAddrs.lookup fid = some v.toNat →
      Target r s vs (.indirect x) fid vs [.loadPrivateSpill x .r10] (indirectState s v)
        (.callIndirect .r10) (.tailJmpIndirect .r10)
  | closure {fid x l off : Nat} {v : UInt64} {bs : List UInt8} {block} :
      RawMachine.ptr r x = some (l,off) → r.heap.getBlock l = some block →
      r.heap.readBytes l off 8 = some bs → decodeWidth .u64 bs = some v →
      RawMachine.codeId r.heap v = some fid → r.heap.codeAddrs.lookup fid = some v.toNat →
      Target r s vs (.closure x) fid (.ptr l off :: .zeroSlot :: vs)
        [.loadPrivateSpill x .r10,.loadMem .u64 .r10 .r10 0]
        (indirectState (indirectState s (UInt64.ofNat (block.baseAddr+off))) v)
        (.callIndirect .r10) (.tailJmpIndirect .r10)

theorem Target.setup (targetOK : Target r s vs target fid argv xs t callOp tailOp)
    (img : SeedHeap r.heap s.mem z) (regs : SeedRegs r.heap r.regs s.mem out) :
    Transfer r.heap s xs t ∧ Jump fid t callOp tailOp ∧ t.mem = s.mem := by
  cases targetOK with
  | direct => exact ⟨.nil,.direct,rfl⟩
  | indirect get _ addr =>
    exact ⟨.cons (.load (read_word regs get) (by decide) (by decide)) .nil,
      .indirect (img.resolve _ _ addr),rfl⟩
  | @closure fid x l off v bs block ptr get read dec _ addr =>
    have enc : encodeLE .u64 v = bs := encodeLE_decodeLE dec
    have size : bs.length = 8 := by rw [← enc,encodeLE_length]; rfl
    obtain ⟨bytes,bound⟩ := img.read get (by rw [size]; exact read : r.heap.readBytes l off bs.length = some bs)
    rw [← enc] at bytes
    rw [size] at bound
    let a := indirectState s (UInt64.ofNat (block.baseAddr+off))
    have move := Move.read (h := r.heap) (s := a) (b := .r10) (dst := .r10) (off := 0)
      (a := block.baseAddr+off) (v := v) (width := .u64) rfl bytes bound (by decide) (by decide)
    rw [IntWidth.trunc64_u64] at move
    exact ⟨.cons (.load (read_ptr regs ptr get) (by decide) (by decide)) (.cons move .nil),
      .indirect (img.resolve _ _ addr),rfl⟩

def entered (r : RawState) (fid : FuncId) (f : Func) (regs : RegEnv) : RawState :=
  {r with funcId := fid, expr := f.body, regs, joins := .empty, joinLoops := .empty,
          loopTarget := none, hwStack := []}

theorem Target.enter {f} (targetOK : Target r s vs target fid argv xs t callOp tailOp)
    (hw : prog.wordWidth = .w64) (get : prog.lookupFunc? fid = some f)
    (binds : RawMachine.bindVals .empty (f.paramVals.map Prod.fst) argv = some env) :
    RawMachine.enter prog r target vs = some (entered r fid f env) := by
  unfold RawMachine.enter
  cases targetOK <;> dsimp only [bind,Option.bind,pure,Pure.pure]
  case indirect word code _ =>
    rw [word]; dsimp only; rw [code]; dsimp only
    rw [get]; dsimp only; rw [binds]; rfl
  case closure ptr _ read dec code _ =>
    rw [ptr]; dsimp only; rw [hw,show WordWidth.w64.byteWidth = 8 from rfl,read]; dsimp only; rw [show WordWidth.w64.intWidth = .u64 from rfl,dec]; dsimp only; rw [code]; dsimp only
    rw [get]; dsimp only; rw [binds]; rfl
  rw [get]; dsimp only; rw [binds]; rfl

theorem Target.internal (targetOK : Target r s vs target fid argv xs t callOp tailOp) :
    ∀ id, target ≠ .extern id := by cases targetOK <;> intro _ e <;> cases e

/-- The prologue's only shared write is the saved base pointer of an
overaligned frame. Both forms advance one logical instruction. -/
theorem enterFrameRun (fetch : q.fetch s.pc = some (enterFrame fn))
    (ok : s.advance.enterFrame fn.frameBytes fn.maxAlign = some t)
    (room : 16 < fn.maxAlign → PushRoom h s) :
    PhysExec q mm rt s (.running t) ∧ Frame h s t ∧ t.pc = s.advance.pc := by
  refine ⟨exec_enterFrame fetch ok,?_⟩
  unfold PhysState.enterFrame at ok
  split at ok
  · rename_i big
    have push := (room big).push (s.advance.gprs.get .rbp)
    have frame := (room big).frame (s.advance.gprs.get .rbp)
    rw [push] at ok
    dsimp only [guard] at ok
    split at ok
    · dsimp only [bind,Option.bind,pure,Pure.pure] at ok
      split at ok <;> cases ok
      exact ⟨⟨frame.heap,frame.code,frame.saved,rfl,rfl⟩,rfl⟩
    · cases ok
  · dsimp only [bind,Option.bind,guard] at ok
    split at ok <;> cases ok
    exact ⟨⟨id,rfl,fun _ _ => rfl,rfl,rfl⟩,rfl⟩


structure Entry (prog : Prog) (q : PhysProg) (h : RawHeap) (fid : FuncId)
    (argv : List RawVal) (s : PhysState) (a : SeedSite) (t u : PhysState)
    (xs : List PhysInstr) : Prop where
  link : a.linked prog q fid
  code : CodeAt a.fn 0 (enterFrame a.fn :: xs)
  size : a.cursor.code.size = 1+xs.length
  body : a.atExpr prog a.ctx a.cursor a.src.body
  head : a.ctx.head = none
  room : 16 < a.fn.maxAlign → PushRoom h s
  space : s.advance.enterFrame a.fn.frameBytes a.fn.maxAlign = some t
  moves : Transfer h t xs u
  params : Bindings h u.mem a.cursor (a.src.paramVals.map Prod.fst) argv

theorem Entry.run
    (layout : Entry prog q r.heap fid argv s a t u xs)
    (pc : s.pc = (fid,0)) (program : SeedProgram prog q)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (img : SeedHeap r.heap s.mem z)
    (running : r.status = .running) (stack : SeedStack prog q r.heap s.mem r.callStack s.callers)
    (logs : SameLog r s) :
    ∃ regs, RawMachine.bindVals .empty (a.src.paramVals.map Prod.fst) argv = some regs ∧
      PhysExec q mm rt s (.running u) ∧ SeedSim z prog q (entered r fid a.src regs) u := by
  have code : AtCode q s (enterFrame a.fn :: xs) :=
    ⟨a.fn,by rw [pc]; exact layout.link.2.2.1,by rw [pc]; exact layout.code⟩
  obtain ⟨enter,f,pos⟩ := enterFrameRun (mm := mm) (rt := rt) code.head layout.space layout.room
  obtain ⟨run,g,_,_,endPC⟩ := layout.moves.run (mm := mm) (rt := rt) (code.tail pos)
  have keep := f.trans g
  obtain ⟨regs,binds,rs⟩ := layout.params.bind (env := .empty) (by
    intro x v hit; rw [SortedMap.find?_empty] at hit; cases hit)
  refine ⟨regs,binds,enter.trans run,program,addresses,keep.heap img,running,
    .body a layout.link ?_ layout.body ?_ rs (by intro _ _ hit; cases hit),
    keep.stack stack,by rw [keep.trace]; exact logs.1,by rw [keep.trace]; exact logs.2⟩
  · rw [endPC,pos,PhysState.advance,pc,layout.size]; rfl
  · refine ⟨layout.head,?_⟩
    intro j vs e hit
    change (SortedMap.empty : SortedMap JoinId (List VReg × Expr)).find? j = some (vs,e) at hit
    rw [SortedMap.find?_empty] at hit; cases hit

def saved (r : RawState) (ds : List VReg) (next : Expr) : RawFrame :=
  ⟨r.funcId,r.regs,r.joins,r.joinLoops,r.loopTarget,r.hwStack,ds,next⟩

def suspend (r : RawState) (ds : List VReg) (next : Expr) :=
  {r with callStack := saved r ds next :: r.callStack,
          stackUsed := r.stackUsed+rawCallFrameOverhead .w64}

theorem callRaw {ext} (hw : prog.wordWidth = .w64) (budget : r.stackUsed+rawCallFrameOverhead .w64 ≤ lim)
    (internal : ∀ id, target ≠ .extern id) (vals : RawMachine.values r args = some vs) :
    RawMachine.call prog ext lim r target args ds next =
      RawMachine.enter prog (suspend r ds next) target vs := by
  unfold RawMachine.call
  rw [hw,ite_eq_right (Nat.not_lt_of_ge budget)]
  cases target with
  | extern id => exact False.elim (internal id rfl)
  | _ =>
    dsimp only
    rw [vals]; rfl

theorem returnSite {caps outs subst fresh callee pre post}
    (b : ControlAt z prog q r s a (.call target args caps ds outs subst fresh next))
    (resolveOK : resolve prog a.cursor target args false = .ok callee)
    (marshalOK : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (invokeOK : invoke prog a.cursor target args ds = .ok post)
    (pos : t.pc = (r.funcId,(pre.add callee.setup).code.size))
    (sp : t.sp = s.sp) (regs : SeedRegs r.heap r.regs t.mem a.cursor)
    {rip} (room : CallRoom r.heap t rip) :
    SeedCaller prog q r.heap (called t fid rip).mem (saved r ds next) (caller t) := by
  have cont : a.atExpr prog a.ctx post next := by
    obtain ⟨stop,fn,lo,fin,atFn⟩ := b.here
    rw [lower,invokeOK] at lo
    exact ⟨stop,fn,lo,fin,atFn⟩
  refine ⟨a,b.linked,by change t.pc.1 = r.funcId; rw [pos],
    (StableBlocks.refl _).regs regs rfl,?_,b.labels,⟨UInt64.ofNat rip,?_,?_⟩,
    target,args,callee,pre,post,resolveOK,marshalOK,?_,invokeOK,cont⟩
  · change SeedCells r.heap (t.sp-8+8) a.fn.frameBytes r.hwStack
    rw [Nat.sub_add_cancel room.low,sp]; exact b.cells
  · change (t.mem.writeSharedBytes (t.sp-8) (encodeLE .u64 (UInt64.ofNat rip))).read (t.sp-8) .u64 = _
    rw [PhysMem.read_writeLE,IntWidth.trunc64_u64]
  · rw [uint64_toNat_ofNat_lt room.bound]
    exact room.addr
  · change t.pc.2+1 = _
    rw [pos]


theorem sim_call {caps outs subst fresh callee pre post ext rip site start endS}
    (b : ControlAt z prog q r s a (.call target args caps ds outs subst fresh next))
    (budget : r.stackUsed+rawCallFrameOverhead .w64 ≤ lim)
    (vals : RawMachine.values r args = some vs)
    (resolveOK : resolve prog a.cursor target args false = .ok callee)
    (marshalOK : marshal a.cursor .call callee.cc callee.args = .ok pre)
    (invokeOK : invoke prog a.cursor target args ds = .ok post)
    (send : Transfer r.heap s xs t) (savedSlots : t.mem.privateSpills = s.mem.privateSpills)
    (targetOK : Target (suspend r ds next) t vs target fid argv callee.setup u callee.jump tailOp)
    (size : (pre.add callee.setup).code.size = a.cursor.code.size + (xs ++ callee.setup).length)
    (code : AtCode q s ((xs ++ callee.setup) ++ [callee.jump]))
    (room : CallRoom r.heap u rip)
    (entry : Entry prog q r.heap fid argv (called u fid rip) site start endS ys) :
    Edge.Result z prog q mm rt s (RawMachine.call prog ext lim r target args ds next) := by
  obtain ⟨_,frame,_,_,_⟩ := send.run (mm := mm) (rt := rt) code.left.left
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs savedSlots
  obtain ⟨setup,jump,same⟩ := targetOK.setup (out := a.cursor) (z := z) (frame.heap b.sim.heap) regs
  obtain ⟨run,keep,sp,_,pos⟩ := (send.append setup).run (mm := mm) (rt := rt) code.left
  have call := jump.call (mm := mm) (rt := rt) (code.right pos).head room
  have loc : u.pc = (r.funcId,(pre.add callee.setup).code.size) := by rw [pos,b.pc,size]
  have head := returnSite (fid := fid) b resolveOK marshalOK invokeOK loc sp
    (by rw [same]; exact regs) room
  have reserve := room.toPushRoom.frame (UInt64.ofNat rip)
  have old := reserve.stack (keep.stack b.sim.stack)
  have stack : SeedStack prog q r.heap (called u fid rip).mem
      (suspend r ds next).callStack (called u fid rip).callers :=
    .cons head (old.spills [])
  have logs : SameLog (suspend r ds next) (called u fid rip) := by
    change SameLog r u
    unfold SameLog
    rw [keep.trace]; exact ⟨b.sim.io,b.sim.mmio⟩
  obtain ⟨env,binds,enteredRun,sim⟩ := entry.run (r := suspend r ds next) (mm := mm) (rt := rt)
    rfl b.sim.program b.sim.addresses ((reserve.heap (keep.heap b.sim.heap)).spills [])
    b.sim.running stack logs
  rw [callRaw b.sim.program.width budget targetOK.internal vals]
  exact ⟨_,targetOK.enter b.sim.program.width entry.link.1 binds,_,run.trans (call.trans enteredRun),sim⟩

theorem sim_tailCall {caps subst wit callee pre site start endS left}
    (b : ControlAt z prog q r s a (.tailCall target args caps subst wit))
    (empty : r.hwStack = []) (vals : RawMachine.values r args = some vs)
    (_resolve : resolve prog a.cursor target args true = .ok callee)
    (_marshal : marshal a.cursor .tail callee.cc callee.args = .ok pre)
    (send : Transfer r.heap s xs t) (savedSlots : t.mem.privateSpills = s.mem.privateSpills)
    (targetOK : Target r t vs target fid argv callee.setup u callOp callee.jump)
    (code : AtCode q s ((xs ++ callee.setup) ++ [leaveFrame a.fn,callee.jump]))
    (space : u.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some left)
    (entry : Entry prog q r.heap fid argv (jumped left.advance fid) site start endS ys) :
    Edge.Result z prog q mm rt s (do
      guard r.hwStack.isEmpty
      RawMachine.enter prog r target (← RawMachine.values r args)) := by
  obtain ⟨_,frame,_,_,_⟩ := send.run (mm := mm) (rt := rt) code.left.left
  have regs := (StableBlocks.refl _).regs (m' := t.mem) b.regs savedSlots
  obtain ⟨setup,jump,_⟩ := targetOK.setup (frame.heap b.sim.heap) regs
  obtain ⟨run,keep,_,_,pos⟩ := (send.append setup).run (mm := mm) (rt := rt) code.left
  obtain ⟨exit,atJ,mem,cs,trace,r10,_⟩ := leave (mm := mm) (rt := rt) (code.right pos) space
  have jmp := (jump.keep mem r10).tail (mm := mm) (rt := rt) atJ.head
  have f : Frame r.heap u left := ⟨by rw [mem]; exact fun x => x,by rw [mem],
    by rw [mem]; exact fun _ _ => rfl,cs,trace⟩
  have total := keep.trans f
  have logs : SameLog r (jumped left.advance fid) := by
    change SameLog r left
    unfold SameLog
    rw [total.trace]; exact ⟨b.sim.io,b.sim.mmio⟩
  obtain ⟨env,binds,enteredRun,sim⟩ := entry.run (r := r) (mm := mm) (rt := rt)
    rfl b.sim.program b.sim.addresses ((total.heap b.sim.heap).spills [])
    b.sim.running ((total.stack b.sim.stack).spills []) logs
  rw [empty,vals]
  exact ⟨_,targetOK.enter b.sim.program.width entry.link.1 binds,_,run.trans (exit.trans (jmp.trans enteredRun)),sim⟩



/-- Register templates are listed in emitter order. A value that exhausts
its bank contributes no register instructions and is handled by stackArgs. -/
def chunk (write : Bool) (slot i : Nat) : List PhysInstr :=
  let d := Int.ofNat (0+i*8)
  if write then [.loadPrivateSpill slot .r10,.storeMem .u64 .rsp d .r10]
  else [.loadMem .u64 .r10 .rsp d,.storePrivateSpill slot .r10]

def chunks (o : Out) (x : VReg) (write : Bool) :=
  (o.words x).zipIdx.flatMap fun p => chunk write p.1 p.2

def portCode (dir : Direction) (m : Moves) (x : VReg) : List PhysInstr :=
  match m.out.rep x with
  | .erased => []
  | .sse w =>
    match m.vec with
    | [] => []
    | r::_ => if dir.reading then
        [.storeVec .v128 .rsp 0 r,.loadMem w .r10 .rsp 0,.storePrivateSpill x .r10]
      else [.loadPrivateSpill x .r10,.storeMem .u64 .rsp 0 .r10,.movImm .r10 0,
        .storeMem .u64 .rsp 8 .r10,.loadVec .v128 r .rsp 0]
  | .vec w _ =>
    match m.vec with
    | [] => []
    | r::_ => if dir.reading then .storeVec w .rsp 0 r :: chunks m.out x false
      else chunks m.out x true ++ [.loadVec w r .rsp 0]
  | _ =>
    match m.gp with
    | [] => []
    | r::_ => [if dir.reading then .storePrivateSpill x r else .loadPrivateSpill x r]

def portsCode (dir : Direction) : Moves → List VReg → List PhysInstr
  | _, [] => []
  | m, x::xs => portCode dir m x ++ portsCode dir (moveOne dir m x) xs

def banks (o : Out) (dir : Direction) (cc : CallConv) : Moves :=
  let ret := match dir with | .send | .receive => true | _ => false
  { out := o, gp := if ret then x86RetGprs cc else x86ArgGprs cc,
    vec := if ret then x86RetXmms cc else x86ArgXmms cc }

variable {final o post : Out} {dir : Direction} {cc : CallConv}

theorem stageSpan (o : Out) (write : Bool) (x : VReg) :
    Span final fid o (stage o x 0 write .r10) (chunks o x write) := by
  have aux (es : List (Nat × Nat)) (t : Out) :
      Span final fid t (es.foldl (fun u e => u.add (chunk write e.1 e.2)) t)
        (es.flatMap fun e => chunk write e.1 e.2) := by
    induction es generalizing t with
    | nil => exact Span.empty rfl rfl
    | cons e es ih => exact (Span.add t _).thenDo (ih _)
  let t := o.space (0+8*(o.words x).length)
  have st : Span final fid o t [] := Span.empty rfl rfl
  cases write <;> exact st.thenDo (aux _ t)

theorem portSpan (m : Moves) (dir : Direction) (x : VReg) :
    Span final fid m.out (moveOne dir m x).out (portCode dir m x) := by
  have space : Span final fid m.out (m.out.space 16) [] := Span.empty rfl rfl
  unfold moveOne portCode
  dsimp only
  cases m.out.rep x with
  | erased => exact Span.empty rfl rfl
  | sse w =>
    cases m.vec with
    | nil => exact Span.empty rfl rfl
    | cons r rs =>
      cases dir.reading <;> exact space.thenDo (Span.add _ _)
  | vec w n =>
    cases m.vec with
    | nil => exact Span.empty rfl rfl
    | cons r rs =>
      cases dir.reading with
      | false => exact (stageSpan m.out true x).thenDo (Span.emit _ _)
      | true => exact (Span.emit m.out (.storeVec w .rsp 0 r)).thenDo (stageSpan _ false x)
  | _ =>
    cases m.gp with
    | nil => exact Span.empty rfl rfl
    | cons r rs => exact Span.emit m.out _

theorem portsSpan (m : Moves) (dir : Direction) (args : List VReg) :
    Span final fid m.out (args.foldl (moveOne dir) m).out (portsCode dir m args) := by
  induction args generalizing m with
  | nil => exact Span.empty rfl rfl
  | cons x xs ih => exact (portSpan m dir x).thenDo (ih _)

def marshalCode (final o : Out) (dir : Direction) (cc : CallConv) (args : List VReg) :=
  let m := banks o dir cc
  portsCode dir m args ++ stackArgs final dir (args.foldl (moveOne dir) m).stack

theorem marshalSpan (ok : marshal o dir cc args = .ok post) :
    Span final fid o post (marshalCode final o dir cc args) := by
  let m := args.foldl (moveOne dir) (banks o dir cc)
  have regs := portsSpan (final := final) (fid := fid) (banks o dir cc) dir args
  have full := regs.thenDo (stackSpan dir m.out m.stack)
  cases dir with
  | entry | call =>
    cases ok
    rw [← List.append_nil (marshalCode _ _ _ _ _)]
    exact full.thenDo (Span.empty rfl rfl)
  | tail =>
    change (if m.bytes > o.incomingBytes then Except.error "tail call grows incoming stack area"
      else Except.ok (m.stack.foldl (stackEmit .tail) m.out)) = .ok post at ok
    split at ok
    · cases ok
    · cases ok; exact full
  | receive | send =>
    change (if m.stack.isEmpty then Except.ok m.out
      else Except.error "return exceeds ABI register banks") = .ok post at ok
    split at ok
    · rename_i empty
      cases ok
      have es : m.stack = [] := List.isEmpty_iff.mp empty
      unfold marshalCode
      dsimp only
      unfold m at es
      rw [es]
      unfold stackArgs
      rw [List.flatMap_nil,List.append_nil]
      exact regs
    · cases ok


theorem marshalRun (ok : marshal o dir cc args = .ok post)
    (lo : Below o) (suffix : Prefix post final)
    (finishOK : finish a.src final = .ok fn)
    (find : (q.funcs.find? fun f => f.id == s.pc.1) = some fn)
    (pos : s.pc = (a.src.id,o.code.size))
    (moves : Transfer h s (marshalCode final o dir cc args) t) :
    PhysExec q mm rt s (.running t) ∧ Frame h s t ∧ t.sp = s.sp ∧
    t.gprs.get .rbp = s.gprs.get .rbp ∧ t.pc = (a.src.id,post.code.size) := by
  have span := marshalSpan (fid := a.src.id) (final := final) ok
  have loc := (span.located lo suffix).codeAt finishOK
  obtain ⟨run,f,sp,bp,endPC⟩ := moves.run (mm := mm) (rt := rt)
    ⟨fn,find,by rw [pos]; exact loc⟩
  exact ⟨run,f,sp,bp,by rw [endPC,pos,span.size]⟩

theorem retSpan {f : Func} (fin : finish f final = .ok fn)
    (send : marshal o .send cc args = .ok post) :
    Span final f.id o ((post.patch .leave).emit .ret)
      (marshalCode final o .send cc args ++ [leaveFrame fn,.ret]) := by
  obtain ⟨frame,al,_⟩ := finish_code fin
  rw [leaveFrame,frame,al]
  exact (marshalSpan send).thenDo ((Span.patch post .leave).thenDo (Span.emit _ .ret))

theorem tailSpan {f : Func} {callee : Callee} (fin : finish f final = .ok fn)
    (send : marshal o .tail callee.cc callee.args = .ok post) :
    Span final f.id o (((post.add callee.setup).patch .leave).emit callee.jump)
      ((marshalCode final o .tail callee.cc callee.args ++ callee.setup) ++
        [leaveFrame fn,callee.jump]) := by
  obtain ⟨frame,al,_⟩ := finish_code fin
  rw [leaveFrame,frame,al]
  exact ((marshalSpan send).thenDo (Span.add _ callee.setup)).thenDo
    ((Span.patch _ .leave).thenDo (Span.emit _ _))

theorem callSpan {callee : Callee} (send : marshal o .call callee.cc callee.args = .ok post) :
    Span final fid o ((post.add callee.setup).emit callee.jump)
      ((marshalCode final o .call callee.cc callee.args ++ callee.setup) ++ [callee.jump]) :=
  ((marshalSpan send).thenDo (Span.add _ _)).thenDo (Span.emit _ _)

theorem entrySpan {f : Func} (fin : finish f final = .ok fn)
    (recv : marshal ((o.patch .enter).ports f.paramVals) .entry f.cc
      (f.paramVals.map Prod.fst) = .ok post) :
    Span final f.id o post (enterFrame fn :: marshalCode final ((o.patch .enter).ports f.paramVals)
      .entry f.cc (f.paramVals.map Prod.fst)) := by
  have ports (o : Out) (ps : ValPorts) : Span final f.id o (o.ports ps) [] := by
    induction ps generalizing o with
    | nil => exact Span.empty rfl rfl
    | cons hd ps ih =>
      have hd' : Span final f.id o (o.bind hd.1 (valRep hd.2)) [] := by
        cases valRep hd.2 <;> exact Span.empty rfl rfl
      exact hd'.thenDo (ih _)
  obtain ⟨frame,al,_⟩ := finish_code fin
  rw [enterFrame,frame,al]
  exact (Span.patch o .enter).thenDo ((ports _ _).thenDo (marshalSpan recv))


end ABI

namespace Branch

variable {dest : Nat → PC} {c : NarrowCond} {arms : List Expr} {cc : CondCode}

theorem Result.transition {types : RawProgTypes} {ext}
    (b : ControlAt z prog q r s a (.branch c arms))
    (get : types.get r.funcId = some ft)
    (run : Result z prog q mm rt s arms (RawMachine.narrow prog ft choice r c)) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  rw [RawMachine.transition,get,b.expr]
  exact run

theorem lowerBranch (b : ControlAt z prog q r s a (.branch c arms)) :
    arms.length ≠ 0 ∧ ∃ t stop,
      test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok t ∧
      lowerArms prog a.ctx t c a.cursor.labels.size 0 arms = .ok stop := by
  obtain ⟨stop,_,lowered,_⟩ := b.here
  rw [lower] at lowered
  cases Nat.decEq arms.length 0 with
  | isTrue e =>
    rw [ite_eq_left (show (arms.length == 0) = true from Nat.beq_eq.mpr e)] at lowered
    cases lowered
  | isFalse ne =>
    rw [ite_eq_right (show ¬(arms.length == 0) = true from mt Nat.eq_of_beq_eq_true ne)] at lowered
    dsimp only [bind,Except.bind,pure,Except.pure] at lowered
    cases ht : test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c with
    | error err => rw [ht] at lowered; cases lowered
    | ok t => rw [ht] at lowered; exact ⟨ne,t,stop,rfl,lowered⟩

/-- Two's complement order compares the signs first. With matching signs
the order agrees with unsigned comparison. -/
def sign (x : UInt64) := decide (2^63 ≤ x.toNat)

def signedLt (x y : UInt64) :=
  if sign x != sign y then sign x else decide (x.toNat < y.toNat)

private theorem half : (2^64 : Nat) = 2^63+2^63 := by
  rw [show 64 = 63+1 from rfl,Nat.pow_succ,Nat.mul_two]

private theorem near (eq : sign v = sign w) : v.toNat < 2^63+w.toNat := by
  unfold sign at eq
  cases Nat.decLe (2^63) v.toNat with
  | isTrue big =>
    have le := of_decide_eq_true (eq.symm.trans (decide_eq_true big))
    have lt : v.toNat < 2^64 := v.toBitVec.isLt
    rw [half] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.add_le_add_left le _)
  | isFalse small => exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge small) (Nat.le_add_right _ _)

private theorem subSign (eq : sign v = sign w) :
    sign (evalAluOp .sub .u64 v w) = decide (v.toNat < w.toNat) := by
  have hv : v.toNat < 2^64 := v.toBitVec.isLt
  have hw : w.toNat < 2^64 := w.toBitVec.isLt
  cases Nat.decLe w.toNat v.toNat with
  | isTrue ge =>
    have lt : v.toNat - w.toNat < 2^63 :=
      Nat.lt_of_add_lt_add_right (show v.toNat-w.toNat+w.toNat < 2^63+w.toNat by
        rw [Nat.sub_add_cancel ge]; exact near eq)
    unfold sign
    rw [sub_word ge,uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv),
      decide_eq_false (Nat.not_le_of_lt lt),decide_eq_false (Nat.not_lt_of_ge ge)]
  | isFalse h =>
    have lt := Nat.lt_of_not_ge h
    have le := Nat.le_trans (Nat.le_of_lt hw) (Nat.le_add_left (2^64) v.toNat)
    have small : v.toNat + 2^64 - w.toNat < 2^64 := by
      refine Nat.lt_of_add_lt_add_right (show _ + w.toNat < 2^64 + w.toNat from ?_)
      rw [Nat.sub_add_cancel le,Nat.add_comm (2^64)]
      exact Nat.add_lt_add_right lt _
    have big : 2^63 ≤ v.toNat+2^64-w.toNat := by
      refine Nat.le_of_add_le_add_right (show _ + w.toNat ≤ _ + w.toNat from ?_)
      rw [Nat.sub_add_cancel le,half,Nat.add_comm v.toNat,Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_of_lt (near eq.symm)) _
    change decide (2^63 ≤ (UInt64.ofNat ((v.toNat % 256^8 + 256^8 -
      w.toNat % 256^8) % 256^8)).toNat) = _
    rw [pow256_8_eq,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt small,
      uint64_toNat_ofNat_lt small,decide_eq_true big,decide_eq_true lt]

theorem sltFlag (v w : UInt64) : (cmpFlags v w).holds .slt = signedLt v w := by
  let z := sign (evalAluOp .sub .u64 v w)
  change (z != ((sign v != sign w) && (sign v != z))) = _
  unfold signedLt
  cases eq : sign v != sign w with
  | false =>
    have same : sign v = sign w := by
      cases a : sign v <;> cases b : sign w <;> rw [a,b] at eq <;> first | rfl | cases eq
    have e : z = decide (v.toNat < w.toNat) := subSign same
    rw [← e]
    cases z <;> rfl
  | true => cases sign v <;> cases z <;> rfl

theorem sleFlag (v w : UInt64) :
    (cmpFlags v w).holds .sle = ((v.toNat == w.toNat) || signedLt v w) := by
  change ((cmpFlags v w).holds .eq || (cmpFlags v w).holds .slt) = _
  rw [zeroFlag rfl,sltFlag]

def pairCode (dest : Nat → PC) (x y : Nat) (cc : CondCode) :=
  [PhysInstr.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx] ++
    two cc (dest 0) (dest 1)

theorem pair {ok : Bool} (rx : Read s.mem x v) (ry : Read s.mem y w)
    (test : (cmpFlags v w).holds cc = ok) :
    Route q mm rt s (pairCode dest x y cc) (dest (choose ok)) s.mem := by
  unfold pairCode
  apply load rx
  refine load (v := w) (by exact ry) ?_
  apply cmp (v := v) (w := w) rfl rfl
  intro f hf
  exact decideTwo rfl (show f.holds cc = ok by rw [hf,test])

theorem brEq (rx : Read s.mem x v) (ry : Read s.mem y w) :
    Route q mm rt s (pairCode dest x y .eq) (dest (choose (v.toNat == w.toNat))) s.mem :=
  pair rx ry (zeroFlag rfl)

theorem brNe (rx : Read s.mem x v) (ry : Read s.mem y w) :
    Route q mm rt s (pairCode dest x y .ne) (dest (choose (v.toNat != w.toNat))) s.mem :=
  pair rx ry (congrArg Bool.not (zeroFlag rfl))

theorem brSlt (rx : Read s.mem x v) (ry : Read s.mem y w) :
    Route q mm rt s (pairCode dest x y .slt) (dest (choose (signedLt v w))) s.mem :=
  pair rx ry (sltFlag v w)

theorem brSle (rx : Read s.mem x v) (ry : Read s.mem y w) :
    Route q mm rt s (pairCode dest x y .sle)
      (dest (choose ((v.toNat == w.toNat) || signedLt v w))) s.mem :=
  pair rx ry (sleFlag v w)

theorem brZero (rx : Read s.mem x v) :
    Route q mm rt s (nicheCode dest x) (dest (choose (v.toNat == 0))) s.mem := niche rx

theorem brNonZero (rx : Read s.mem x v) :
    Route q mm rt s (nzCode dest x none) (dest (choose (v.toNat != 0))) s.mem := nz rx none

end Branch

namespace ABI

variable {es : List (VReg × Nat)} {final : Out} {a : Nat}

inductive StackWords (m : PhysMem) (base : Nat) :
    List (VReg × Nat) → List UInt64 → Prop where
  | nil : StackWords m base [] []
  | cons {slot delta : Nat} {v : UInt64} {es : List (VReg × Nat)} {ws : List UInt64} :
      BytesAt m (base+delta) (encodeLE .u64 v) → base+delta+8 ≤ 2^64 →
      StackWords m base es ws → StackWords m base ((slot,delta)::es) (v::ws)

theorem StackWords.spills (img : StackWords m base es ws)
    (same : m'.sharedBytes = m.sharedBytes) : StackWords m' base es ws := by
  induction img with
  | nil => exact .nil
  | cons rd fit _ ih =>
    exact .cons (fun i v hit => by rw [same]; exact rd i v hit) fit ih

theorem incomingWords (img : StackWords s.mem base es ws)
    (addr : stackBase s final.frame final.align = base) :
    ∃ t, Transfer h s (stackArgs final .entry es) t ∧
      t.mem = putWords s.mem (es.map Prod.fst) ws := by
  induction es generalizing s ws with
  | nil => cases img; exact ⟨s,.nil,rfl⟩
  | cons e es ih =>
    obtain ⟨slot,delta⟩ := e
    cases img with
    | @cons _ _ v _ ws bytes bound rest =>
      let t := (s.advance.setGpr .rax v).putSlot slot .rax
      have head : Transfer h s (stackCode .entry final.frame final.align slot delta) t :=
        incomingWord (by rw [addr]; exact bytes) (by rw [addr]; exact bound)
      obtain ⟨u,tail,eq⟩ := ih (s := t) (rest.spills rfl) addr
      exact ⟨u,head.append tail,eq⟩

def stackArea (s : PhysState) (final : Out) (tail : Bool) :=
  if tail then stackBase s final.frame final.align else s.sp

def stackDir (tail : Bool) := if tail then Direction.tail else Direction.call

structure StackArea (h : RawHeap) (s : PhysState) (base : Nat) (es : List (VReg × Nat)) : Prop where
  room : ∀ e ∈ es, s.mem.writable (base+e.2) 8 = true ∧ Vacant h (base+e.2) 8 ∧
    ClearOf s.callers (base+e.2) 8
  disjoint : es.Pairwise fun i j => base+i.2+8 ≤ base+j.2 ∨ base+j.2+8 ≤ base+i.2

private theorem preserveWord {addr : Nat} (bytes : BytesAt m addr (encodeLE .u64 v))
    (sep : addr+8 ≤ base ∨ base+8 ≤ addr) (w : UInt64) :
    BytesAt (m.writeSharedBytes base (encodeLE .u64 w)) addr (encodeLE .u64 v) := by
  intro i x hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [encodeLE_length] at lt
  have outside : addr+i < base ∨ base+(encodeLE .u64 w).length ≤ addr+i := by
    rw [encodeLE_length]
    exact sep.imp (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _))
      (fun le => Nat.le_trans le (Nat.le_add_right _ _))
  exact (PhysMem.writeBytes_outside _ _ _ _ outside).trans (bytes _ _ hit)

theorem holdsSpills (rd : Holds m ds ws) (eq : m'.privateSpills = m.privateSpills) :
    Holds m' ds ws := by
  induction rd with
  | nil => exact .nil
  | cons read _ ih => exact .cons (by unfold PhysMem.readPrivateSpill; rw [eq]; exact read) ih

/-- Stack pairs are emitted in reverse order. Disjointness, independent
of that order, preserves the words already written. -/
theorem outgoingWords {tail : Bool} (room : StackArea h s base es)
    (addr : stackArea s final tail = base) (rd : Holds s.mem (es.map Prod.fst) ws) :
    ∃ t, Transfer h s (stackArgs final (stackDir tail) es) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧ StackWords t.mem base es ws ∧
      ∀ a v, BytesAt s.mem a (encodeLE .u64 v) →
        (∀ e ∈ es, a+8 ≤ base+e.2 ∨ base+e.2+8 ≤ a) → BytesAt t.mem a (encodeLE .u64 v) := by
  induction es generalizing s ws with
  | nil =>
    cases rd
    exact ⟨s,.nil,rfl,.nil,fun _ _ h _ => h⟩
  | cons e es ih =>
    obtain ⟨x,delta⟩ := e
    cases rd with
    | @cons _ _ v ws rx rest =>
      let t := stackedState s (base+delta) v
      obtain ⟨space,vac,clear⟩ := room.room _ (.head _)
      have hd : Transfer h s (stackCode (stackDir tail) final.frame final.align x delta) t := by
        unfold t
        rw [← addr] at space vac clear ⊢
        cases tail with
        | false => exact stackWord (b := .rsp) (off := delta) rx (spWord s) (by decide) space vac clear
        | true => exact tailWord (off := delta) rx space vac clear
      obtain ⟨sep,pairs⟩ := List.pairwise_cons.mp room.disjoint
      have more : StackArea h t base es := ⟨fun _ h => room.room _ (.tail _ h),pairs⟩
      obtain ⟨u,tr,spills,img,keep⟩ := ih (s := t) more addr (holdsSpills rest rfl)
      refine ⟨u,hd.append tr,spills,.cons (keep _ _ (BytesAt.written _ _ _) sep)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp space).1) img,?_⟩
      intro a w bytes away
      exact keep _ _ (preserveWord bytes (away _ (.head _)) v) (fun _ e => away _ (.tail _ e))


/-- The order on the selected sublist is the order of the ABI bank.
The slot indices on the two sides of the call need not agree. -/
inductive Bank (s : PhysState) : List X86Reg → List UInt64 → Prop where
  | nil : Bank s [] []
  | cons {r rs} {v : UInt64} {ws : List UInt64} : s.gprs.get r = v → Bank s rs ws →
      Bank s (r::rs) (v::ws)

theorem loadBank {rs : List X86Reg} (rd : Holds s.mem src ws)
    (len : src.length = rs.length) (distinct : rs.Nodup)
    (usable : ∀ r ∈ rs, r ≠ .rsp ∧ r ≠ .rbp) :
    ∃ t, Transfer h s (Out.loadWords (src.zip rs)) t ∧ t.mem = s.mem ∧
      Bank t rs ws ∧ ∀ r ∉ rs, t.gprs.get r = s.gprs.get r := by
  induction src generalizing rs ws s with
  | nil =>
    cases rd
    cases rs with
    | nil => exact ⟨s,.nil,rfl,.nil,fun _ _ => rfl⟩
    | cons => cases len
  | cons x src ih =>
    cases rd with
    | @cons _ _ v ws rx rest =>
      cases rs with
      | nil => cases len
      | cons reg rs =>
        have ok := usable _ (.head _)
        obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
        let t := s.advance.setGpr reg v
        obtain ⟨u,tr,same,img,other⟩ := ih (s := t) (rs := rs) (ws := ws) rest
          (Nat.succ.inj len) nd (fun _ hit => usable _ (.tail _ hit))
        refine ⟨u,.cons (.load rx ok.1 ok.2) tr,same,.cons ?_ img,?_⟩
        · rw [other _ fresh]; exact GprFile.get_set_same _ _ _
        · intro r no
          rw [List.mem_cons,not_or] at no
          rw [other _ no.2]
          exact GprFile.get_set_ne _ _ _ _ no.1

theorem storeBank {rs : List X86Reg} (img : Bank s rs ws)
    (len : ds.length = rs.length) :
    ∃ t, Transfer h s (Out.storeWords (ds.zip rs)) t ∧
      t.mem = putWords s.mem ds ws := by
  induction ds generalizing rs ws s with
  | nil =>
    cases img with
    | nil => exact ⟨s,.nil,rfl⟩
    | cons => cases len
  | cons d ds ih =>
    cases img with
    | nil => cases len
    | @cons r rs v ws hd rest =>
      have preserve {t : PhysState} (eq : t.gprs = s.gprs) : Bank t rs ws := by
        clear len
        induction rest with
        | nil => exact .nil
        | cons e _ ih => exact .cons (by rw [eq]; exact e) ih
      obtain ⟨u,tr,mem⟩ := ih (s := s.putSlot d r) (preserve rfl) (Nat.succ.inj len)
      refine ⟨u,.cons .save tr,?_⟩
      rw [mem,putWords,← hd]
      rfl


theorem StackWords.relabel {other : List (VReg × Nat)}
    (img : StackWords m base es ws) (offsets : es.map Prod.snd = other.map Prod.snd) :
    StackWords m base other ws := by
  induction img generalizing other with
  | nil => cases other <;> cases offsets; exact .nil
  | cons bytes fit _ ih =>
    cases other with
    | nil => cases offsets
    | cons hd tl =>
      obtain ⟨x,i⟩ := hd
      obtain ⟨e,rest⟩ := List.cons.inj offsets
      dsimp only at e
      subst i
      exact .cons bytes fit (ih rest)

theorem Bank.results {rs vec} (bank : Bank s rs ws) (imgs : WordImages h vs ws) :
    Results h s rs vec vs := by
  induction bank generalizing vs with
  | nil => cases imgs; exact .nil
  | cons hd _ ih =>
    cases imgs with
    | cons img tail => exact .word (by rw [hd]; exact img) (ih tail)

end ABI

namespace SeedX86

theorem Span.selectTwo {final o : Out} {fid l cc} :
    Span final fid o (selectTwo o l cc)
      (Branch.two cc (final.target fid l) (final.target fid (l+1))) :=
  (Span.patch o (.cond cc l)).thenDo (Span.patch _ (.jump (l+1)))

theorem Span.cell {final o : Out} {fid len ptr n off} :
    Span final fid o (((o.lit len n).patch (.cell off)).emit (.storePrivateSpill ptr .rax))
      (addressCode len n ptr (.leaDisp .rax .rsp (.ofNat (final.cellsAt+off)))) :=
  ((Span.add o [.movImm .rax (UInt64.ofNat n),.storePrivateSpill len .rax]).thenDo
    (Span.patch _ (.cell off))).thenDo (Span.emit _ _)

theorem Out.target_marked {o : Out} {fid l j}
    (mark : o.labels[l]? = some j) : o.target fid l = (fid,j) := by
  rw [Out.target,Array.getD]
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp mark
  rw [dite_eq_left lt]
  exact congrArg (Prod.mk fid) eq

end SeedX86

namespace Branch

theorem Arm.ofSpan {start : Out} {arms : List Expr} {k fid : Nat}
    (link : a.linked prog q fid) (body : a.atExpr prog a.ctx u e)
    (pick : listGet arms k = some e)
    (label : a.layout.labels[a.cursor.labels.size+k]? = some start.code.size)
    (entry : Span a.layout a.src.id start u xs) (lo : Below start) (suffix : Prefix u a.layout) :
    Arm a prog arms (fun j => a.layout.target a.src.id (a.cursor.labels.size+j)) k u xs := by
  have pos := Out.target_marked (fid := a.src.id) label
  refine ⟨?_,rfl,?_,e,pick,body⟩
  · rw [pos]; exact (entry.located lo suffix).codeAt link.2.2.2.2.1
  · rw [pos]; exact entry.size

theorem noSpawn {fn args caps sync hv dst tok subst arms}
    (safe : Solo.Safe (.branch (.brSpawn fn args caps sync hv dst tok subst) arms)) : False :=
  Bool.noConfusion (show true = false from safe.1)

end Branch


namespace SeedX86

variable {o b final : Out} {fid l k : Nat}

/-- Dense names occupy the initial segment. Only the extra words of vectors
can use the suffix, and those words precede the parallel-copy workspace. -/
structure RepsOk (o : Out) : Prop where
  dense : o.reps.size ≤ o.nextSlot
  extra : ∀ x w n, o.rep x = .vec w n →
    o.reps.size ≤ n ∧ n + (w.byteSize / 8 - 1) ≤ o.nextSlot

theorem range_bounds {j start count : Nat} (h : j ∈ List.range' start count) :
    start ≤ j ∧ j < start + count := by
  induction count generalizing start with
  | zero => cases h
  | succ n ih =>
    rw [List.range'_succ] at h
    rcases List.mem_cons.mp h with eq | tail
    · subst j; exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    · obtain ⟨le,lt⟩ := ih tail
      rw [Nat.add_assoc,Nat.add_comm 1] at lt
      exact ⟨Nat.le_of_succ_le le,lt⟩

theorem range_distinct (start count : Nat) : (List.range' start count).Nodup := by
  induction count generalizing start with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    exact ⟨fun h => Nat.not_succ_le_self _ (range_bounds h).1,ih _⟩

theorem RepsOk.fresh (ok : RepsOk o) (lt : d < o.reps.size) (ne : x ≠ d) :
    d ∉ o.words x := by
  unfold Out.words
  cases h : o.rep x with
  | vec w n =>
    intro hit
    rcases List.mem_cons.mp hit with eq | tail
    · exact ne eq.symm
    exact Nat.not_le_of_lt lt (Nat.le_trans (ok.extra _ _ _ h).1 (range_bounds tail).1)
  | erased => exact List.not_mem_nil
  | _ => exact fun hit => ne (List.mem_singleton.mp hit).symm

def placed (o : Out) : Rep → Rep
  | .vec w _ => .vec w o.nextSlot
  | r => r

theorem bind_size (o : Out) (d : VReg) (r : Rep) :
    (o.bind d r).reps.size = o.reps.size := by
  cases r <;> exact Array.size_setIfInBounds

theorem bind_next (o : Out) (d : VReg) (r : Rep) :
    o.nextSlot ≤ (o.bind d r).nextSlot := by
  cases r with
  | vec w n => cases w <;> exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right (by decide))
  | _ => exact Nat.le_refl _

theorem bind_rep (lt : d < o.reps.size) (r : Rep) :
    (o.bind d r).rep d = placed o r := by
  have hit : (o.bind d r).reps[d]? = some (placed o r) := by
    cases r <;> exact Array.getElem?_setIfInBounds_self.trans (ite_eq_left lt)
  obtain ⟨h,e⟩ := Array.getElem?_eq_some_iff.mp hit
  unfold Out.rep Array.getD
  rw [dite_eq_left h]
  exact e

theorem bind_other (ne : x ≠ d) (o : Out) (r : Rep) :
    (o.bind d r).rep x = o.rep x := by
  have same : (o.bind d r).reps[x]? = o.reps[x]? := by
    cases r <;> exact Array.getElem?_setIfInBounds.trans (ite_eq_right (Ne.symm ne))
  unfold Out.rep Array.getD
  split
  · rename_i h
    have lt := h
    rw [bind_size] at lt
    rw [dite_eq_left lt]
    exact Option.some.inj ((Array.getElem?_eq_getElem h).symm.trans
      (same.trans (Array.getElem?_eq_getElem lt)))
  · rename_i h
    rw [bind_size] at h
    rw [dite_eq_right h]

theorem RepsOk.bind (ok : RepsOk o) (d : VReg) (r : Rep) : RepsOk (o.bind d r) := by
  have grows := bind_next o d r
  constructor
  · rw [bind_size]; exact Nat.le_trans ok.dense grows
  intro x w n hit
  rw [bind_size]
  cases Nat.decEq x d with
  | isFalse ne =>
    rw [bind_other ne] at hit
    exact ⟨(ok.extra _ _ _ hit).1,Nat.le_trans (ok.extra _ _ _ hit).2 grows⟩
  | isTrue eq =>
    subst x
    cases Nat.decLt d o.reps.size with
    | isTrue lt =>
      rw [bind_rep lt] at hit
      cases r <;> cases hit
      exact ⟨ok.dense,by cases w <;> exact Nat.le_refl _⟩
    | isFalse no =>
      unfold Out.rep Array.getD at hit
      rw [dite_eq_right (by rw [bind_size]; exact no)] at hit
      cases hit

theorem Span.bind (o : Out) (d : VReg) (r : Rep) : Span final fid o (o.bind d r) [] := by
  cases r <;> exact Span.empty rfl rfl

theorem Span.ports (o : Out) (ps : ValPorts) : Span final fid o (o.ports ps) [] := by
  induction ps generalizing o with
  | nil => exact Span.empty rfl rfl
  | cons p _ ih => exact (Span.bind o p.1 (valRep p.2)).thenDo (ih _)

theorem Span.reserve (o : Out) (n : Nat) : Span final fid o (o.reserve n) [] :=
  Span.empty rfl rfl

theorem Span.mark (o : Out) (l : Nat) : Span final fid o (o.mark l) [] :=
  Span.empty rfl rfl

theorem Span.space (o : Out) (n : Nat) : Span final fid o (o.space n) [] :=
  Span.empty rfl rfl

/-- Compositional invariant for a compiler fragment. The final image can
be chosen after compilation, including when the fragment has forward jumps. -/
structure Grows (o u : Out) : Prop where
  span : ∀ final fid, ∃ xs, Span final fid o u xs
  labels : o.labels.size ≤ u.labels.size
  keep : ∀ i < o.labels.size, u.labels[i]? = o.labels[i]?
  size : u.reps.size = o.reps.size
  next : o.nextSlot ≤ u.nextSlot
  reps : RepsOk o → RepsOk u

namespace Grows

theorem codePrefix (g : Grows o u) : Prefix o u :=
  (g.span u 0).elim fun _ s => s.extendsCode

theorem below (g : Grows o u) : Below o → Below u :=
  (g.span u 0).elim fun _ s => s.valid

theorem trans (g : Grows o b) (h : Grows b u) : Grows o u := by
  refine ⟨?_,Nat.le_trans g.labels h.labels,fun j lt =>
    (h.keep _ (Nat.lt_of_lt_of_le lt g.labels)).trans (g.keep j lt),
    h.size.trans g.size,Nat.le_trans g.next h.next,fun ok => h.reps (g.reps ok)⟩
  intro final fid
  obtain ⟨_,a⟩ := g.span final fid
  obtain ⟨_,b⟩ := h.span final fid
  exact ⟨_,a.thenDo b⟩

theorem refl (o : Out) : Grows o o :=
  ⟨fun _ _ => ⟨[],Span.empty rfl rfl⟩,Nat.le_refl _,fun _ _ => rfl,rfl,Nat.le_refl _,id⟩

theorem emit (o : Out) (i : PhysInstr) : Grows o (o.emit i) :=
  ⟨fun _ _ => ⟨_,Span.emit o i⟩,Nat.le_refl _,fun _ _ => rfl,rfl,Nat.le_refl _,
   fun h => ⟨h.dense,h.extra⟩⟩

theorem patch (o : Out) (p : Patch) : Grows o (o.patch p) :=
  ⟨fun _ _ => ⟨_,Span.patch o p⟩,Nat.le_refl _,fun _ _ => rfl,rfl,Nat.le_refl _,
   fun h => ⟨h.dense,h.extra⟩⟩

theorem space (o : Out) (n : Nat) : Grows o (o.space n) :=
  ⟨fun _ _ => ⟨_,Span.space o n⟩,Nat.le_refl _,fun _ _ => rfl,rfl,Nat.le_refl _,
   fun h => ⟨h.dense,h.extra⟩⟩

theorem bind (o : Out) (d : VReg) (r : Rep) : Grows o (o.bind d r) :=
  ⟨fun _ _ => ⟨_,Span.bind o d r⟩,by cases r <;> exact Nat.le_refl _,
    by cases r <;> intros <;> rfl,bind_size _ _ _,bind_next _ _ _,fun h => h.bind d r⟩

theorem fold {α : Type} (f : Out → α → Out) (os : List α) (o : Out)
    (each : ∀ b a, Grows b (f b a)) : Grows o (os.foldl f o) := by
  induction os generalizing o with
  | nil => exact refl _
  | cons a _ ih => exact (each o a).trans (ih _)

theorem add (o : Out) (is : List PhysInstr) : Grows o (o.add is) := fold _ _ _ emit

theorem ports (o : Out) (ps : ValPorts) : Grows o (o.ports ps) :=
  fold (fun t (p : VReg × ValTy PoolRef) => t.bind p.1 (valRep p.2)) ps o (fun _ _ => bind _ _ _)

end Grows
end SeedX86

namespace SeedX86

variable {o b final : Out} {fid l k n : Nat} {ctx : Scope} {c : NarrowCond}

theorem reserve_spec (o : Out) (n : Nat) :
    (o.reserve n).labels.size = o.labels.size + n ∧
    ∀ i < o.labels.size, (o.reserve n).labels[i]? = o.labels[i]? := by
  have aux (ls : Array Nat) (js : List Nat) :
      let ys := js.foldl (fun a _ => a.push 0) ls
      ys.size = ls.size + js.length ∧ ∀ i < ls.size, ys[i]? = ls[i]? := by
    induction js generalizing ls with
    | nil => exact ⟨rfl,fun _ _ => rfl⟩
    | cons j js ih =>
      obtain ⟨eq,h⟩ := ih (ls.push 0)
      rw [Array.size_push] at eq h
      refine ⟨eq.trans ?_,fun i lt => (h i (Nat.lt_succ_of_lt lt)).trans
        ((Array.getElem?_push_lt lt).trans (Array.getElem?_eq_getElem lt).symm)⟩
      rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1]
  have h := aux o.labels (List.range n)
  dsimp only at h
  rw [List.length_range] at h
  exact h

theorem mark_get (lt : l < o.labels.size) :
    (o.mark l).labels[l]? = some o.code.size :=
  Array.getElem?_setIfInBounds_self.trans (ite_eq_left lt)

namespace Grows

theorem reserve (o : Out) (n : Nat) : Grows o (o.reserve n) :=
  ⟨fun _ _ => ⟨_,Span.reserve o n⟩,by rw [(reserve_spec o n).1]; exact Nat.le_add_right _ _,
    (reserve_spec o n).2,rfl,Nat.le_refl _,fun h => ⟨h.dense,h.extra⟩⟩

theorem mark (g : Grows o b) (le : o.labels.size ≤ l) : Grows o (b.mark l) := by
  refine ⟨?_,by unfold Out.mark; rw [Array.size_setIfInBounds]; exact g.labels,
    ?_,g.size,g.next,fun h => ⟨(g.reps h).dense,(g.reps h).extra⟩⟩
  · intro f id
    obtain ⟨_,a⟩ := g.span f id
    exact ⟨_,a.thenDo (Span.mark _ _)⟩
  · intro j lt
    exact (Array.getElem?_setIfInBounds.trans
      (ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le lt le)))).trans (g.keep _ lt)

theorem copy (o : Out) (x d : VReg) : Grows o (o.copy x d) := add _ _

theorem alias (o : Out) (x d : VReg) (r : Rep) : Grows o (o.alias x d r) :=
  (bind o d r).trans (fold (fun t (p : Nat × Nat) => t.copy p.1 p.2) _ _ (fun _ _ => copy _ _ _))

theorem stage (o : Out) (x off : Nat) (write : Bool) (tmp : X86Reg) :
    Grows o (SeedX86.stage o x off write tmp) := by
  unfold SeedX86.stage
  apply (space o _).trans
  apply fold
  intro b e
  cases e
  cases write <;> exact add _ _

theorem metaOnly (code : u.code = o.code) (patch : u.patches = o.patches)
    (labels : u.labels = o.labels) (reps : u.reps = o.reps) (next : u.nextSlot = o.nextSlot) :
    Grows o u := by
  refine ⟨fun _ _ => ⟨[],Span.empty code patch⟩,by rw [labels]; exact Nat.le_refl _,
    fun _ _ => by rw [labels],by rw [reps],Nat.le_of_eq next.symm,?_⟩
  intro h
  constructor
  · rw [reps,next]; exact h.dense
  · unfold Out.rep; rw [reps,next]; exact h.extra

theorem parallel (ok : SeedX86.parallel o args ps = .ok u) : Grows o u := by
  unfold SeedX86.parallel at ok
  dsimp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · cases ok
      generalize h : (args.flatMap o.words).zipIdx = es
      generalize h' : (ps.flatMap fun p => o.words p.1).zipIdx = fs
      have g := fold (fun t (p : Nat × Nat) => t.copy p.1 (o.nextSlot+p.2)) es o
        (fun _ _ => copy _ _ _)
      exact (g.trans (fold (fun t (p : Nat × Nat) => t.copy (o.nextSlot+p.2) p.1) fs _
        (fun _ _ => copy _ _ _))).trans (metaOnly rfl rfl rfl rfl rfl)
    · cases ok
  · cases ok

theorem move (m : Moves) (dir : Direction) (x : VReg) :
    Grows m.out (moveOne dir m x).out := by
  unfold moveOne
  dsimp only
  cases m.out.rep x with
  | erased => exact refl _
  | sse w =>
    cases m.vec with
    | nil => exact refl _
    | cons => cases dir.reading <;> exact (space _ _).trans (add _ _)
  | vec w n =>
    cases m.vec with
    | nil => exact refl _
    | cons =>
      cases dir.reading with
      | false => exact (stage _ _ _ _ _).trans (emit _ _)
      | true => exact (emit _ _).trans (stage _ _ _ _ _)
  | _ => cases m.gp with
    | nil => exact refl _
    | cons => exact emit _ _

theorem marshal {dir : Direction} {cc : CallConv} (ok : SeedX86.marshal o dir cc args = .ok u) :
    Grows o u := by
  have moves (m : Moves) (as : List VReg) : Grows m.out (as.foldl (moveOne dir) m).out := by
    induction as generalizing m with
    | nil => exact refl _
    | cons x _ ih => exact (move m dir x).trans (ih _)
  let m := args.foldl (moveOne dir) (ABI.banks o dir cc)
  have regs : Grows o m.out := moves (ABI.banks o dir cc) args
  cases dir with
  | entry =>
    cases ok
    have g := fold (ABI.stackEmit .entry) m.stack m.out
      (fun b e => (patch b (.incoming e.2 false)).trans (emit _ (.storePrivateSpill e.1 .rax)))
    exact (regs.trans g).trans (metaOnly rfl rfl rfl rfl rfl)
  | call =>
    cases ok
    have g := fold (ABI.stackEmit .call) m.stack m.out (fun b e => by cases e; exact add _ _)
    exact (regs.trans g).trans (metaOnly rfl rfl rfl rfl rfl)
  | tail =>
    change (if m.bytes > o.incomingBytes then Except.error "tail call grows incoming stack area"
      else Except.ok (m.stack.foldl (ABI.stackEmit .tail) m.out)) = .ok u at ok
    split at ok
    · cases ok
    · cases ok; exact regs.trans (fold _ _ _ (fun b e => by cases e; exact (emit _ _).trans (patch _ _)))
  | receive | send =>
    change (if m.stack.isEmpty then Except.ok m.out
      else Except.error "return exceeds ABI register banks") = .ok u at ok
    split at ok
    · cases ok; exact regs
    · cases ok

end Grows
end SeedX86

namespace SeedX86.Grows

variable {o b : Out} {l n k : Nat} {ctx : Scope} {c : NarrowCond}

theorem lane (o : Out) (op : SimdBinOp) (w : IntWidth) : Grows o (laneBin o op w) := by
  unfold laneBin
  split
  all_goals first
    | exact (((reserve o 1).trans (add _ _)).trans (patch _ _)).trans (emit _ _) |>.mark (Nat.le_refl _)
    | exact add _ _
    | exact emit _ _

theorem access (o : Out) (write : Bool) (x off : Nat) (bits : BitsRep) :
    Grows o (SeedX86.access o write x off bits) := by
  unfold SeedX86.access
  cases bits <;> cases write <;> dsimp only
  all_goals try rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true)]
  all_goals first
    | exact add _ _
    | exact (bind _ _ _).trans (add _ _)
    | exact (stage _ _ _ _ _).trans (add _ _)
    | exact ((bind _ _ _).trans (add _ _)).trans (stage _ _ _ _ _)

theorem splitIdx (o : Out) (i len pre one post : Nat) :
    Grows o (splitIndex o i len pre one post) :=
  ((((bind _ _ _).trans (bind _ _ _)).trans (bind _ _ _)).trans (copy _ _ _)).trans (add _ _)

theorem project (o : Out) (ptr d one : Nat) (f : FieldLayout) :
    Grows o (SeedX86.project o ptr d one f) :=
  ((bind _ _ _).trans (bind _ _ _)).trans (add _ _)

theorem foldFrom {α : Type} {f : Out → α → Out} {as : List α}
    (start : Grows o b) (each : ∀ t a, Grows t (f t a)) : Grows o (as.foldl f b) :=
  start.trans (fold _ _ _ each)

private theorem then_emit (g : Grows o b) : Grows o (b.emit ins) :=
  g.trans (emit _ _)

private theorem then_add (g : Grows o b) : Grows o (b.add is) :=
  g.trans (add _ _)

private theorem then_bind (g : Grows o b) : Grows o (b.bind d rep) :=
  g.trans (bind _ _ _)

private theorem then_patch {p : Patch} (g : Grows o b) : Grows o (b.patch p) :=
  g.trans (patch _ _)

private theorem then_copy (g : Grows o b) : Grows o (b.copy x d) :=
  g.trans (copy _ _ _)

private theorem then_alias (g : Grows o b) : Grows o (b.alias x d rep) :=
  g.trans (alias _ _ _ _)

private theorem then_stage (g : Grows o b) : Grows o (SeedX86.stage b x off wr tmp) :=
  g.trans (stage _ _ _ _ _)

private theorem then_lane {op : SimdBinOp} (g : Grows o b) : Grows o (laneBin b op width) :=
  g.trans (lane _ _ _)

private theorem then_space (g : Grows o b) : Grows o (b.space n) :=
  g.trans (space _ _)

private theorem then_reserve (g : Grows o b) : Grows o (b.reserve n) :=
  g.trans (reserve _ _)

private theorem then_splitIdx (g : Grows o b) : Grows o (splitIndex b i' len pre one post) :=
  g.trans (splitIdx _ _ _ _ _ _)

private theorem then_project (g : Grows o b) : Grows o (SeedX86.project b ptr d one f) :=
  g.trans (project _ _ _ _ _)

private theorem then_access (g : Grows o b) : Grows o (SeedX86.access b wr x off bits) :=
  g.trans (access _ _ _ _ _)

private theorem then_ports (g : Grows o b) : Grows o (b.ports ps) :=
  g.trans (ports _ _)

local syntax "grow_out" : tactic
local macro_rules | `(tactic| grow_out) => `(tactic|
  with_reducible repeat first
    | assumption
    | apply Grows.refl
    | apply then_emit
    | apply then_add
    | apply then_bind
    | apply then_patch
    | apply then_copy
    | apply then_alias
    | apply then_stage
    | apply then_lane
    | apply then_space
    | apply then_reserve
    | apply then_splitIdx
    | apply then_project
    | apply then_access
    | apply then_ports
    | (apply Grows.mark; case le => exact Nat.le_refl _)
    | (apply Grows.foldFrom; case each => intro t a; (try dsimp only); grow_out))

theorem simd {op : SimdOp} (ok : SeedX86.simd o op args d = .ok u) : Grows o u := by
  unfold SeedX86.simd at ok
  split at ok
  · cases ok; grow_out
  extract_lets at ok
  split at ok <;> (try dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok)
  all_goals first | (cases ok <;> grow_out) | (split at ok <;> cases ok <;> grow_out)


theorem compute {op : PureOp} (ok : SeedX86.compute o op args d = .ok u) : Grows o u := by
  unfold SeedX86.compute at ok
  split at ok
  all_goals first | exact simd ok | (cases ok <;> grow_out)

theorem ghost (o : Out) (op : GhostOp) : Grows o (SeedX86.ghost o op) := by
  unfold SeedX86.ghost
  split <;> grow_out

theorem transfer {wr : Bool} (ok : SeedX86.transfer prog o wr x args = .ok u) : Grows o u := by
  unfold SeedX86.transfer at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;> cases ok
      apply foldFrom (emit _ _)
      rintro t ⟨v,off,b⟩
      exact access _ _ _ _ _

theorem putTag {tid arm} (ok : SeedX86.putTag prog o tid arm x = .ok u) : Grows o u := by
  unfold SeedX86.putTag at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    all_goals first | (cases ok <;> grow_out) | (split at ok <;> cases ok <;> grow_out)

theorem unpack {pd arm zs} (ok : SeedX86.unpack pd o arm args ds zs = .ok u) : Grows o u := by
  unfold SeedX86.unpack at ok
  split at ok
  · split at ok <;> cases ok
    apply foldFrom
    · apply fold
      rintro t ⟨x,d,ty⟩
      exact alias _ _ _ _
    · exact fun _ _ => bind _ _ _
  · cases ok

theorem makePack {pid arm tag} (ok : SeedX86.makePack prog o pid arm tag ds args = .ok u) :
    Grows o u := by
  unfold SeedX86.makePack at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · split at ok
        all_goals first | cases ok | (split at ok <;> cases ok)
        all_goals
          apply foldFrom
          · apply foldFrom
            · first | exact refl _ | exact add _ _
            · rintro t ⟨x,d⟩; exact alias _ _ _ _
          · exact fun _ _ => add _ _
      · cases ok
    · cases ok


theorem memory {op : MemOp} (ok : SeedX86.memory prog o op = .ok u) : Grows o u := by
  cases op <;> rw [SeedX86.memory] at ok
  case load | take | store | put => exact transfer ok
  case putTag => exact putTag ok
  case mkPack => exact makePack ok
  case openPack =>
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · exact unpack ok
  case pushStack =>
    split at ok <;> cases ok
    refine Grows.trans (b := ((Out.lit _ _ _).patch _).emit _) ?_ (metaOnly rfl rfl rfl rfl rfl)
    unfold Out.lit
    grow_out
  case ptrField =>
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · split at ok <;> cases ok <;> grow_out
      · cases ok
  case staticPtr =>
    split at ok
    · split at ok
      · split at ok <;> cases ok
        unfold Out.lit
        grow_out
      · cases ok
    · cases ok
  all_goals cases ok <;> (try unfold Out.lit) <;> grow_out

theorem effect {op : EffectOp} (ok : SeedX86.effect prog o op = .ok u) : Grows o u := by
  unfold SeedX86.effect at ok
  cases op <;> dsimp only at ok
  case atomicLoad => unfold atomicRead at ok; split at ok <;> cases ok <;> (try unfold pairStart) <;> grow_out
  case atomicStore => unfold atomicWrite at ok; split at ok <;> cases ok <;> (try unfold pairStart) <;> grow_out
  case atomicCas => unfold compareSwap at ok; split at ok <;> cases ok <;> grow_out
  case atomicRmw | atomicWaitEq => split at ok <;> cases ok <;> grow_out
  case fence =>
    split at ok <;> cases ok
    apply foldFrom (emit _ _)
    rintro t ⟨x,d⟩
    exact alias _ _ _ _
  all_goals cases ok <;> grow_out

theorem step (ok : SeedX86.step prog o i = .ok u) : Grows o u := by
  cases i with
  | pure => exact compute ok
  | mem => exact memory ok
  | effect => exact effect ok
  | ghost => cases ok; exact ghost _ _


theorem dispatch (ok : SeedX86.dispatch o l n = .ok u) : Grows o u := by
  unfold SeedX86.dispatch at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok; grow_out
    · split at ok <;> cases ok <;> grow_out

theorem matchTest {tid} (ok : SeedX86.matchTest prog o l n tid x = .ok u) :
    Grows o u := by
  unfold SeedX86.matchTest at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact patch _ _
      · exact (add _ _).trans (dispatch ok)
      · split at ok <;> cases ok; unfold selectTwo; grow_out
    · cases ok

theorem packTest {pid tag} (ok : SeedX86.packTest prog o l n pid tag args = .ok u) :
    Grows o u := by
  unfold SeedX86.packTest at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok; exact patch _ _
      · split at ok
        · exact (emit _ _).trans (dispatch ok)
        · cases ok
      all_goals
        split at ok
        · split at ok <;> cases ok; unfold selectTwo; grow_out
        · cases ok
    · cases ok

theorem alignment {a} (ok : SeedX86.alignment o x a = .ok u) : Grows o u := by
  unfold SeedX86.alignment at ok
  split at ok <;> cases ok
  exact add _ _

theorem divideLen {stride} (ok : SeedX86.divideLen o l x stride d = .ok u) : Grows o u := by
  unfold SeedX86.divideLen at ok
  split at ok <;> cases ok
  grow_out

theorem binaryTest (ok : SeedX86.binaryTest prog o l c = .ok u) : Grows o u := by
  unfold SeedX86.binaryTest at ok
  split at ok
  · split at ok <;> cases ok <;> unfold selectTwo <;> grow_out
  · cases ok; unfold selectTwo; grow_out
  · cases ok; unfold selectTwo; grow_out
  · cases ok; grow_out
  · split at ok <;> cases ok <;> grow_out
  · cases ok; unfold selectTwo; grow_out
  · dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      cases ok
      exact ((bind _ _ _).trans (alignment h)).trans ((patch _ _).trans (patch _ _))
  · exact divideLen ok
  · split at ok
    · split at ok
      · dsimp only [Bind.bind,Except.bind] at ok
        split at ok
        · exact (alias _ _ _ _).trans (divideLen ok)
        split at ok
        · cases ok
        · rename_i h
          exact (((alignment h).trans (patch _ _)).trans (alias _ _ _ _)).trans (divideLen ok)
      · cases ok
    · cases ok
  · split at ok <;> cases ok <;> grow_out
  all_goals cases ok <;> grow_out

theorem test (ok : SeedX86.test prog o l n c = .ok u) : Grows o u := by
  unfold SeedX86.test at ok
  split at ok
  · split at ok
    · exact (emit _ _).trans (dispatch ok)
    · cases ok
  · exact matchTest ok
  · exact packTest ok
  · split at ok <;> cases ok; grow_out
  · split at ok
    · exact binaryTest ok
    · cases ok

theorem armEntry (ok : SeedX86.armEntry prog o c k = .ok u) : Grows o u := by
  unfold SeedX86.armEntry at ok
  split at ok
  · split at ok <;> split at ok <;> cases ok <;> grow_out
  · dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · split at ok
        · split at ok <;> cases ok
          apply fold
          rintro t ⟨⟨d,one⟩,f⟩
          exact project _ _ _ _ _
        · cases ok
      · cases ok
  · split at ok
    · dsimp only [Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      · exact unpack ok
    · cases ok
  · cases ok; exact refl _


theorem invoke {target} (ok : SeedX86.invoke prog o target args ds = .ok u) : Grows o u := by
  unfold SeedX86.invoke at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok
      · rename_i send
        exact ((((marshal send).trans (add _ _)).trans (emit _ _)).trans (ports _ _)).trans (marshal ok)
    · cases ok

end SeedX86.Grows

namespace SeedX86

variable {o b final : Out} {ctx : Scope} {c : NarrowCond} {l k fid : Nat} {arms : List Expr}

-- During arm emission only the labels before the pending arm are frozen.
def ArmsGrow (prog : Prog) (arms : List Expr) :=
  ∀ {ctx : Scope} {o b u : Out} {c : NarrowCond} {l k : Nat},
    Grows o b → o.labels.size ≤ l+k → lowerArms prog ctx b c l k arms = .ok u → Grows o u

theorem Grows.lower (ok : SeedX86.lower prog ctx o e = .ok u) : Grows o u := by
  induction e using Expr.rec (motive_2 := ArmsGrow prog) generalizing o u ctx with
  | step i next ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; exact (Grows.step h).trans (ih ok)
  | call _ _ _ _ _ _ _ _ ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; exact (Grows.invoke h).trans (ih ok)
  | threadJoin | exit => rw [SeedX86.lower] at ok; cases ok; exact Grows.add _ _
  | trap => rw [SeedX86.lower] at ok; cases ok; exact Grows.emit _ _
  | jp j ps _ _ body cont ih ic =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      have g := ((Grows.reserve o 1).trans (Grows.ports _ ps)).trans (ic h)
      exact (g.mark (Nat.le_refl _)).trans (ih ok)
  | loop _ _ _ ps _ _ body ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h
      have g := ((Grows.reserve o 1).trans (Grows.ports _ ps)).trans (Grows.parallel h)
      exact (g.mark (Nat.le_refl _)).trans (ih ok)
  | branch c es ih =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i h
        exact ih ((Grows.reserve o _).trans (Grows.test h)) (Nat.le_refl _) ok
  | jmp | contLoop =>
    rw [SeedX86.lower] at ok
    split at ok
    · dsimp only [Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      · rename_i h; cases ok; exact (Grows.parallel h).trans (Grows.patch _ _)
    · cases ok
  | tailCall =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i h
        cases ok
        exact (((Grows.marshal h).trans (Grows.add _ _)).trans (Grows.patch _ _)).trans (Grows.emit _ _)
  | ret =>
    rw [SeedX86.lower] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i h; cases ok; exact ((Grows.marshal h).trans (Grows.patch _ _)).trans (Grows.emit _ _)
  | nil =>
    intro _ _ _ _ _ _ _ g _ ok
    rw [lowerArms] at ok
    cases ok; exact g
  | cons a rest ih ir =>
    intro ctx o b u c l k g le ok
    rw [lowerArms] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i entry
      split at ok
      · cases ok
      · rename_i body
        exact ir (((g.mark le).trans (Grows.armEntry entry)).trans (ih body))
          (Nat.le_succ_of_le le) ok

theorem Grows.lowerArms (g : Grows o b) (le : o.labels.size ≤ l+k)
    (ok : SeedX86.lowerArms prog ctx b c l k arms = .ok u) : Grows o u := by
  induction arms generalizing b k with
  | nil => rw [SeedX86.lowerArms] at ok; cases ok; exact g
  | cons a rest ih =>
    rw [SeedX86.lowerArms] at ok
    dsimp only [Bind.bind,Except.bind] at ok
    split at ok
    · cases ok
    · rename_i entry
      split at ok
      · cases ok
      · rename_i body
        exact ih (((g.mark le).trans (Grows.armEntry entry)).trans (Grows.lower body))
          (Nat.le_succ_of_le le) ok

end SeedX86

namespace SeedX86

variable {o b final : Out} {ctx : Scope} {f : Func} {fid : Nat}

def initial (f : Func) : Out :=
  { reps := Array.replicate f.numVals (.int .u64), nextSlot := f.numVals, slots := f.numVals }

theorem initial_ok (f : Func) : RepsOk (initial f) := by
  constructor
  · unfold initial; rw [Array.size_replicate]; exact Nat.le_refl _
  intro x w n hit
  unfold Out.rep Array.getD initial at hit
  split at hit
  · rename_i h
    change (Array.replicate f.numVals (Rep.int .u64))[x]'h = _ at hit
    rw [Array.getElem_replicate] at hit; cases hit
  · cases hit

theorem initial_below (f : Func) : Below (initial f) := by
  intro _ h; cases h

structure Compiled (prog : Prog) (f : Func) (fn : PhysFunc) (o final : Out) : Prop where
  entry : marshal (((initial f).patch .enter).ports f.paramVals) .entry f.cc
    (f.paramVals.map Prod.fst) = .ok o
  body : lower prog {cc := f.cc} o f.body = .ok final
  done : finish f final = .ok fn

theorem function_layout (ok : function prog f = .ok fn) :
    ∃ o final, Compiled prog f fn o final := by
  unfold function at ok
  dsimp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i entry
    split at ok
    · cases ok
    · rename_i body
      exact ⟨_,_,entry,body,ok⟩

theorem Compiled.start (c : Compiled prog f fn o final) : Grows (initial f) o :=
  ((Grows.patch _ _).trans (Grows.ports _ _)).trans (Grows.marshal c.entry)

theorem Compiled.grows (c : Compiled prog f fn o final) : Grows (initial f) final :=
  c.start.trans (Grows.lower c.body)

private theorem guard_pair {P : Prop} [Decidable P] {err : String} {x y : PhysFunc}
    (h : (if P then Except.error err else Except.ok x) = .ok y) :
    x = y ∧ ∀ z : PhysFunc, ∃ g, (if P then Except.error err else Except.ok z) = .ok g := by
  split at h
  · cases h
  · rename_i no; cases h; exact ⟨rfl,fun _ => ⟨_,ite_eq_right no⟩⟩

theorem finish_info (ok : finish f final = .ok fn) :
    fn.id = f.id ∧ fn.instrs.length = final.code.size := by
  have size (a : Array PhysInstr) (ps : List (Nat × Patch)) (r : Patch → PhysInstr) :
      (ps.foldl (fun b e => b.setIfInBounds e.1 (r e.2)) a).size = a.size := by
    induction ps generalizing a with
    | nil => rfl
    | cons => rw [List.foldl_cons]; rename_i ih; rw [ih,Array.size_setIfInBounds]
  unfold finish at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  have eq := (guard_pair ok).1
  subst fn
  refine ⟨rfl,?_⟩
  change (final.patches.foldl (fun b e => b.setIfInBounds e.1 (final.resolvePatch f.id e.2))
      final.code).toList.length = _
  rw [Array.length_toList,size]

theorem Prefix.finish_at (pfx : Prefix o final) (fin : finish f final = .ok fn) :
    ∃ g, finish f {final with code := o.code, patches := o.patches} = .ok g ∧
      CodeAt fn 0 g.instrs := by
  let t := {final with code := o.code, patches := o.patches}
  have ok : ∃ g, finish f t = .ok g := by
    unfold finish at fin ⊢
    dsimp only [Bind.bind,Except.bind,pure,Except.pure] at fin ⊢
    exact (guard_pair fin).2 _
  obtain ⟨g,good⟩ := ok
  refine ⟨g,good,?_⟩
  intro j ins get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [(finish_info good).2] at lt
  rw [Nat.zero_add,(finish_code fin).2.2 _ (Nat.lt_of_lt_of_le lt pfx.size)]
  exact (pfx.image (final := final) (fid := f.id) lt).trans
    (((finish_code good).2.2 _ lt).symm.trans get)

end SeedX86

private theorem mapFunctions {α β : Type} (f : α → Except String β) (a : α) (as : List α) :
    (a::as).mapM f = (do let b ← f a; let bs ← as.mapM f; pure (b::bs)) := by
  have aux (xs : List α) (ys : List β) :
      List.mapM.loop f xs ys = (do let bs ← xs.mapM f; pure (ys.reverse ++ bs)) := by
    induction xs generalizing ys with
    | nil => exact congrArg Except.ok (List.append_nil _).symm
    | cons x xs ih =>
      unfold List.mapM
      rw [List.mapM.loop,List.mapM.loop]
      cases f x with
      | error => rfl
      | ok v =>
        dsimp only [Bind.bind,Except.bind]
        rw [ih,ih [v]]
        dsimp only [Bind.bind,Except.bind,pure,Except.pure]
        cases xs.mapM f with
        | error => rfl
        | ok bs => dsimp only; rw [List.reverse_cons,List.append_assoc]; rfl
  change List.mapM.loop f (a::as) [] = _
  rw [List.mapM.loop]
  cases f a with
  | error => rfl
  | ok v => exact aux as [v]

theorem SeedProgram.lookup {f : Func} {fid : FuncId} (program : SeedProgram prog q)
    (get : prog.lookupFunc? fid = some f) :
    ∃ fn, (q.funcs.find? fun g => g.id == fid) = some fn ∧ function prog f = .ok fn := by
  have lo := program.lowered
  clear program
  unfold lowerSeedX86 at lo
  split at lo <;> try contradiction
  split at lo <;> try contradiction
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at lo
  split at lo
  · cases lo
  · rename_i fs eq
    cases lo
    change ∃ fn, (fs.find? fun g => g.id == fid) = some fn ∧ function prog f = .ok fn
    unfold Prog.lookupFunc? at get
    generalize prog.funcs = src at get eq
    induction src generalizing fs with
    | nil => cases get
    | cons a rest ih =>
      rw [mapFunctions] at eq
      dsimp only [Bind.bind,Except.bind,pure,Except.pure] at eq
      split at eq
      · cases eq
      · rename_i fa ha
        split at eq
        · cases eq
        · rename_i tail ht
          cases eq
          obtain ⟨_,_,c⟩ := function_layout ha
          rw [List.find?_cons] at get ⊢
          rw [(finish_info c.done).1]
          split at get
          · cases get; exact ⟨_,rfl,ha⟩
          · exact ih tail get ht


/-- The suffix can still mark enclosing jumps, but cannot change a label
allocated inside this expression. -/
structure VerifiedSite (prog : Prog) (a : SeedSite) (e : Expr) : Prop where
  start : Grows (initial a.src) a.cursor
  region : ∃ stop, lower prog a.ctx a.cursor e = .ok stop ∧ Prefix stop a.layout ∧
    ∀ j, a.cursor.labels.size ≤ j → j < stop.labels.size → a.layout.labels[j]? = stop.labels[j]?

theorem SeedProgram.entry {f : Func} {fid : FuncId} (program : SeedProgram prog q)
    (get : prog.lookupFunc? fid = some f) :
    ∃ a : SeedSite, a.src = f ∧ a.linked prog q fid ∧ VerifiedSite prog a f.body ∧
      Compiled prog f a.fn a.cursor a.layout := by
  obtain ⟨fn,find,funOk⟩ := program.lookup get
  obtain ⟨o,final,c⟩ := function_layout funOk
  have id : f.id = fid := Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == fid) get)
  exact ⟨⟨f,fn,{cc := f.cc},o,final⟩,rfl,⟨get,id,find,funOk,c.done,rfl⟩,
    ⟨c.start,final,c.body,Prefix.refl _,fun _ _ _ => rfl⟩,c⟩

namespace VerifiedSite

theorem below (site : VerifiedSite prog a e) : Below a.cursor :=
  site.start.below (initial_below _)

theorem reps (site : VerifiedSite prog a e) : RepsOk a.cursor :=
  site.start.reps (initial_ok _)

theorem size (site : VerifiedSite prog a e) : a.cursor.reps.size = a.src.numVals :=
  site.start.size.trans Array.size_replicate

theorem here {fid} (site : VerifiedSite prog a e) (linked : a.linked prog q fid) :
    a.atExpr prog a.ctx a.cursor e := by
  obtain ⟨stop,lo,pfx,_⟩ := site.region
  obtain ⟨fn,fin,atFn⟩ := pfx.finish_at linked.2.2.2.2.1
  exact ⟨stop,fn,lo,fin,atFn⟩

theorem splitStep (site : VerifiedSite prog a (.step i next)) :
    ∃ u, step prog a.cursor i = .ok u ∧ VerifiedSite prog (a.withScope a.ctx u) next ∧
      Prefix u a.layout ∧
      ∀ j, a.cursor.labels.size ≤ j → j < u.labels.size → a.layout.labels[j]? = u.labels[j]? := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i u emit
    have g := Grows.step emit
    have tail := Grows.lower lo
    exact ⟨u,emit,⟨site.start.trans g,stop,lo,pfx,fun j le => keep j (Nat.le_trans g.labels le)⟩,
      tail.codePrefix.trans pfx,fun j le lt =>
        (keep j le (Nat.lt_of_lt_of_le lt tail.labels)).trans (tail.keep j lt)⟩

theorem link (site : VerifiedSite prog a (.step i next)) (body : BodyAt z prog q r s a i next)
    (emit : step prog a.cursor i = .ok u) (span : Span a.layout a.src.id a.cursor u xs) :
    StepLink prog q s a i u xs := by
  obtain ⟨_,h,_,pfx,_⟩ := site.splitStep
  rw [emit] at h
  cases h
  exact body.span emit span site.below pfx

theorem stepLink (site : VerifiedSite prog a (.step i next)) (body : BodyAt z prog q r s a i next) :
    ∃ u xs, StepLink prog q s a i u xs ∧ VerifiedSite prog (a.withScope a.ctx u) next := by
  obtain ⟨u,h,after,pfx,_⟩ := site.splitStep
  obtain ⟨xs,span⟩ := (Grows.step h).span a.layout a.src.id
  exact ⟨u,xs,body.span h span site.below pfx,after⟩

end VerifiedSite

namespace VerifiedSite

variable {types : RawProgTypes} {f : Func} {fid : FuncId}

theorem rawSize {index : Verify.Env} (built : RawFuncTypes.build index f = some ft) :
    ft.vs.size = f.numVals := by
  unfold RawFuncTypes.build at built
  obtain ⟨_,_,built⟩ := option_bind_some built
  obtain ⟨_,_,built⟩ := option_bind_some built
  obtain ⟨_,_,built⟩ := option_bind_some built
  obtain ⟨⟨t,y⟩,_,built⟩ := option_bind_some built
  dsimp only [guard,Bind.bind,Option.bind,pure,Pure.pure] at built
  split at built
  · cases built
  · rename_i h
    cases built
    split at h
    · rename_i ok
      exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    · cases h

private def collectType (idx : Verify.Env) (tab : RawProgTypes) (f : Func) :
    Option RawProgTypes := do
  return tab.put f.id (← RawFuncTypes.build idx f)

private theorem untouched {idx tab} {fs : List Func}
    (built : fs.foldlM (collectType idx) tab = some types) (miss : fid ∉ fs.map Func.id) :
    types.get fid = tab.get fid := by
  induction fs generalizing tab with
  | nil => cases built; rfl
  | cons g fs ih =>
    rw [List.map_cons,List.mem_cons,not_or] at miss
    rw [List.foldlM_cons] at built
    obtain ⟨_,hd,tl⟩ := option_bind_some built
    unfold collectType at hd
    obtain ⟨v,_,eq⟩ := option_bind_some hd
    cases eq
    exact (ih tl miss.2).trans (Verify.Table.get_put_ne _ _ miss.1)

theorem rawLookup (built : RawProgTypes.build prog = some types)
    (get : prog.lookupFunc? fid = some f) :
    ∃ idx ft, Verify.index prog = some idx ∧ types.get fid = some ft ∧
      RawFuncTypes.build idx f = some ft := by
  unfold RawProgTypes.build at built
  obtain ⟨idx,index,fold⟩ := option_bind_some built
  refine ⟨idx,?_⟩
  have nd := Verify.Table.make_keys_unique (Verify.index_sound index).funcs
  rw [List.map_map] at nd
  change (prog.funcs.map Func.id).Nodup at nd
  change prog.funcs.foldlM (collectType idx) Verify.Table.nil = some types at fold
  unfold Prog.lookupFunc? at get
  generalize prog.funcs = fs at nd get fold
  generalize (Verify.Table.nil : RawProgTypes) = tab at fold
  induction fs generalizing tab with
  | nil => cases get
  | cons g fs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.foldlM_cons] at fold
    obtain ⟨t,hd,tl⟩ := option_bind_some fold
    rw [List.find?_cons] at get
    split at get
    · rename_i h
      cases get
      have id := Nat.eq_of_beq_eq_true h
      subst fid
      unfold collectType at hd
      obtain ⟨v,hv,eq⟩ := option_bind_some hd
      cases eq
      exact ⟨v,index,(untouched tl nd.1).trans (Verify.Table.get_put_same _ _ _),hv⟩
    · exact ih nd.2 get t tl

theorem bound {ty} (site : VerifiedSite prog a e) (linked : a.linked prog q fid)
    (built : RawProgTypes.build prog = some types) (get : types.get fid = some ft)
    (typed : ft.valTy d = some ty) : d < a.cursor.reps.size := by
  obtain ⟨idx,_,_,found,ok⟩ := rawLookup built linked.1
  rw [get] at found
  cases found
  rw [site.size,← rawSize ok]
  exact (Array.getElem?_eq_some_iff.mp typed).1

end VerifiedSite

namespace SeedX86

variable {o b final : Out} {fid : Nat} {ks : List Nat}

structure SameSlots (o b : Out) : Prop where
  reps : b.reps = o.reps
  next : b.nextSlot = o.nextSlot

theorem SameSlots.words (eq : SameSlots o b) (x : Nat) : b.words x = o.words x := by
  unfold Out.words Out.rep
  rw [eq.reps]

theorem SameSlots.trans (ab : SameSlots o b) (bc : SameSlots b u) : SameSlots o u :=
  ⟨bc.reps.trans ab.reps,bc.next.trans ab.next⟩

theorem SameSlots.add (o : Out) (is : List PhysInstr) : SameSlots o (o.add is) := by
  induction is generalizing o with
  | nil => exact ⟨rfl,rfl⟩
  | cons i _ ih => exact SameSlots.trans (b := o.emit i) ⟨rfl,rfl⟩ (ih _)

theorem SameSlots.stage (o : Out) (x off : Nat) (wr : Bool) (tmp : X86Reg) :
    SameSlots o (SeedX86.stage o x off wr tmp) := by
  unfold SeedX86.stage
  dsimp only
  generalize (o.words x).zipIdx = es
  refine SameSlots.trans (b := o.space (off + 8 * (o.words x).length)) ⟨rfl,rfl⟩ ?_
  generalize o.space _ = t
  induction es generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    rw [List.foldl_cons]
    refine SameSlots.trans ?_ (ih _)
    cases e
    cases wr <;> exact add _ _

theorem SameSlots.update (same : SameSlots b u) (slot : SlotUpdate o b d ks) :
    SlotUpdate o u d ks := by
  refine ⟨(same.words _).trans slot.shape,?_,?_,fun j h => (same.words j).trans (slot.keep j h),
    slot.fresh⟩
  · rw [same.next]; exact slot.bound
  · rw [same.next]; exact slot.grows

theorem RepsOk.bound (ok : RepsOk o) (lt : x < o.reps.size) :
    ∀ j ∈ o.words x, j < o.nextSlot := by
  have hx := Nat.lt_of_lt_of_le lt ok.dense
  unfold Out.words
  cases h : o.rep x with
  | erased => intro _ hit; cases hit
  | vec w n =>
    intro j hit
    rcases List.mem_cons.mp hit with rfl | mem
    · exact hx
    · exact Nat.lt_of_lt_of_le (range_bounds mem).2 (ok.extra _ _ _ h).2
  | _ => intro j hit; cases List.mem_singleton.mp hit; exact hx

theorem RepsOk.update (ok : RepsOk o) (lt : d < o.reps.size) (r : Rep)
    (shape : (o.bind d r).words d = ks) : SlotUpdate o (o.bind d r) d ks := by
  refine ⟨shape,?_,bind_next _ _ _,?_,fun _ ne => ok.fresh lt ne⟩
  · rw [← shape]; exact (ok.bind d r).bound (by rw [bind_size]; exact lt)
  · intro j ne
    unfold Out.words
    rw [bind_other ne]

theorem RepsOk.scalar (ok : RepsOk o) (lt : d < o.reps.size) (r : Rep)
    (word : r ≠ .erased) (small : ∀ w n, r ≠ .vec w n) :
    SlotUpdate o (o.bind d r) d [d] := by
  apply ok.update lt
  unfold Out.words
  rw [bind_rep lt]
  cases r with
  | erased => exact False.elim (word rfl)
  | vec w n => exact False.elim (small w n rfl)
  | _ => rfl

theorem RepsOk.int (ok : RepsOk o) (lt : d < o.reps.size) (w : IntWidth) :
    SlotUpdate o (o.bind d (.int w)) d [d] :=
  ok.scalar lt _ (by intro h; cases h) (by intro _ _ e; cases e)

theorem RepsOk.erased (ok : RepsOk o) (lt : d < o.reps.size) :
    SlotUpdate o (o.bind d .erased) d [] := by
  apply ok.update lt
  unfold Out.words
  rw [bind_rep lt]; rfl

theorem RepsOk.unchanged (ok : RepsOk o) (lt : d < o.reps.size)
    (shape : o.words d = ks) : SlotUpdate o o d ks :=
  ⟨shape,by rw [← shape]; exact ok.bound lt,Nat.le_refl _,fun _ _ => rfl,fun _ ne => ok.fresh lt ne⟩

theorem RepsOk.vector (ok : RepsOk o) (lt : d < o.reps.size)
    (same : SameSlots (o.bind d (.vec sh.width)) u) : VectorSlot o u d sh := by
  have hd := Nat.lt_of_lt_of_le lt ok.dense
  have shape : u.words d = d :: List.range' o.nextSlot (sh.width.byteSize / 8 - 1) := by
    rw [same.words,Out.words,bind_rep lt]; rfl
  refine ⟨same.update (ok.update lt _ (same.words d).symm),?_,?_,?_⟩
  · rw [shape,List.length_cons,List.length_range',SimdShape.byteSize]
    cases sh.width <;> rfl
  · rw [shape,List.nodup_cons]
    exact ⟨fun h => Nat.not_le_of_lt hd (range_bounds h).1,range_distinct _ _⟩
  · intro j ne k mem bound hit
    rw [shape] at hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact ok.fresh lt ne mem
    · exact Nat.not_le_of_lt bound (range_bounds h).1

theorem Span.stage (o : Out) (x off : Nat) (wr : Bool) :
    Span final fid o (SeedX86.stage o x off wr) (stageCode wr o x off) := by
  have aux (ws : List Nat) (i : Nat) (t : Out) :
      Span final fid t ((ws.zipIdx i).foldl (fun u (slot,j) =>
        let delta := Int.ofNat (off+j*8)
        if wr then u.add [.loadPrivateSpill slot .rax,.storeMem .u64 .rsp delta .rax]
        else u.add [.loadMem .u64 .rax .rsp delta,.storePrivateSpill slot .rax]) t)
        (moveCode wr .rsp .u64 (off+i*8) ws) := by
    induction ws generalizing t i with
    | nil => exact Span.empty rfl rfl
    | cons hd tl ih =>
      rw [List.zipIdx_cons,List.foldl_cons,moveCode]
      have h := ih (i+1)
      rw [Nat.succ_mul,← Nat.add_assoc] at h
      cases wr <;> exact (Span.add _ _).thenDo (h _)
  exact (Span.space o _).thenDo (aux _ 0 _)

end SeedX86

namespace SeedX86

variable {o b final : Out} {fid : Nat}

private theorem phaseSpan (o : Out) (ws : List Nat) (base i : Nat) (back : Bool) :
    Span final fid o ((ws.zipIdx i).foldl (fun u x =>
      if back then u.copy (base + x.2) x.1 else u.copy x.1 (base + x.2)) o)
      (let tmp := List.range' (base+i) ws.length
       if back then copies tmp ws else copies ws tmp) := by
  induction ws generalizing i o with
  | nil => cases back <;> exact Span.empty rfl rfl
  | cons x ws ih =>
    rw [List.zipIdx_cons,List.foldl_cons,List.length_cons,List.range'_succ,Nat.add_assoc base i 1]
    cases back <;> exact (Span.add _ _).thenDo (ih _ _)

theorem Span.parallel (ok : SeedX86.parallel o args ps = .ok u) :
    Span final fid o u (Edge.code o args ps) := by
  have len := (parallel_code ok).1
  unfold SeedX86.parallel at ok
  dsimp only [Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · cases ok
      let src := Edge.source o args
      let dst := Edge.dest o ps
      let mid := src.zipIdx.foldl (fun t p => t.copy p.1 (o.nextSlot+p.2)) o
      have a := phaseSpan (final := final) (fid := fid) o src o.nextSlot 0 false
      have b := phaseSpan (final := final) (fid := fid) mid dst o.nextSlot 0 true
      change src.length = dst.length at len
      rw [← len] at b
      rw [← List.append_nil (Edge.code _ _ _)]
      exact (a.thenDo b).thenDo (Span.empty rfl rfl)
    · cases ok
  · cases ok

theorem RepsOk.alias (ok : RepsOk o) (lt : d < o.reps.size) (r : Rep)
    (compatible : (o.words x = [] ∧ r = .erased) ∨
      (o.words x = [x] ∧ r ≠ .erased ∧ ∀ w n, r ≠ .vec w n)) :
    ∃ xs, Span final fid o (o.alias x d r) xs ∧ AliasLayout o (o.alias x d r) x d xs := by
  unfold Out.alias
  dsimp only
  rcases compatible with ⟨eq,rfl⟩ | ⟨eq,word,small⟩
  · rw [eq]
    exact ⟨[],Span.bind o d _,.inl ⟨eq,ok.erased lt,rfl⟩⟩
  · have slot := ok.scalar lt r word small
    rw [eq,slot.shape]
    exact ⟨_,(Span.bind o d r).thenDo (Span.add _ (copyCode x d)),
      .inr ⟨eq,SameSlots.update (b := o.bind d r) ⟨rfl,rfl⟩ slot,rfl⟩⟩

theorem RepsOk.aliasSelf (ok : RepsOk o) (lt : d < o.reps.size)
    (small : ∀ w n, o.rep x ≠ .vec w n) :
    ∃ xs, Span final fid o (o.alias x d (o.rep x)) xs ∧
      AliasLayout o (o.alias x d (o.rep x)) x d xs := by
  apply ok.alias lt
  unfold Out.words
  cases h : o.rep x with
  | erased => exact .inl ⟨rfl,rfl⟩
  | vec w n => exact False.elim (small w n h)
  | _ => exact .inr ⟨rfl,⟨(by intro e; cases e),by intro _ _ e; cases e⟩⟩

end SeedX86

namespace VerifiedSite

variable {c : NarrowCond} {arms : List Expr} {ctx : Scope} {o b stop : Out} {l k j : Nat}

theorem armSuffix (lo : lowerArms prog ctx o c l k arms = .ok stop) :
    Prefix o stop ∧ o.labels.size ≤ stop.labels.size ∧
    ∀ j < o.labels.size, (j < l+k ∨ l+k+arms.length ≤ j) → stop.labels[j]? = o.labels[j]? := by
  induction arms generalizing k o with
  | nil =>
    rw [lowerArms] at lo; cases lo
    exact ⟨Prefix.refl _,Nat.le_refl _,fun _ _ _ => rfl⟩
  | cons a rest ih =>
    rw [lowerArms] at lo
    dsimp only [Bind.bind,Except.bind] at lo
    split at lo
    · cases lo
    · rename_i entry
      split at lo
      · cases lo
      · rename_i body
        have g := (Grows.armEntry entry).trans (Grows.lower body)
        obtain ⟨pfx,size,keep⟩ := ih lo
        have sz : (o.mark (l+k)).labels.size = o.labels.size := Array.size_setIfInBounds
        refine ⟨(Span.mark (final := o) (fid := 0) o (l+k)).extendsCode.trans
          (g.codePrefix.trans pfx),Nat.le_trans (Nat.le_of_eq sz.symm) (Nat.le_trans g.labels size),?_⟩
        intro j lt away
        have lt' : j < (o.mark (l+k)).labels.size := sz.symm ▸ lt
        have ne : l+k ≠ j := by
          rcases away with h | h
          · exact Nat.ne_of_gt h
          · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h)
        have eq : l+(k+1)+rest.length = l+k+(a::rest).length := by
          rw [List.length_cons,← Nat.add_assoc l k,Nat.add_assoc (l+k),Nat.add_comm 1]
        rw [keep j (Nat.lt_of_lt_of_le lt' g.labels) (by
          rw [eq]; exact away.imp Nat.lt_succ_of_lt id),g.keep _ lt']
        exact Array.getElem?_setIfInBounds.trans (ite_eq_right ne)

theorem branch (site : VerifiedSite prog a (.branch c arms)) :
    ∃ b stop, test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok b ∧
      lowerArms prog a.ctx b c a.cursor.labels.size 0 arms = .ok stop ∧ Prefix stop a.layout ∧
      ∀ j, a.cursor.labels.size ≤ j → j < stop.labels.size → a.layout.labels[j]? = stop.labels[j]? := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · split at lo
    · cases lo
    · rename_i h; exact ⟨_,stop,h,lo,pfx,keep⟩

/-- Deterministic replay of `lowerArms` up to arm `j`, yielding the exact
pre-entry and post-entry cursors produced by the compiler for that arm. -/
def armCursor (prog : Prog) (ctx : Scope) (o : Out) (c : NarrowCond) (l k : Nat) :
    List Expr → Nat → Option (Out × Out)
  | [], _ => none
  | _ :: _, 0 =>
    let pre := o.mark (l + k)
    match armEntry prog pre c k with
    | .ok u => some (pre, u)
    | .error _ => none
  | e :: rest, j + 1 =>
    match armEntry prog (o.mark (l + k)) c k with
    | .ok u =>
      match lower prog ctx u e with
      | .ok mid => armCursor prog ctx mid c l (k + 1) rest j
      | .error _ => none
    | .error _ => none

/-- Recover the exact marked label, arm prologue and recursive site of the
selected arm, keeping both surrounding compiler intervals. -/
theorem pickArm (lo : lowerArms prog a.ctx o c l k arms = .ok stop)
    (start : Grows (initial a.src) o) (base : (initial a.src).labels.size ≤ l)
    (room : l+k+arms.length ≤ o.labels.size) (pfx : Prefix stop a.layout)
    (keep : ∀ j, l+k ≤ j → j < stop.labels.size → a.layout.labels[j]? = stop.labels[j]?)
    (pick : listGet arms j = some e) :
    ∃ pre u, armCursor prog a.ctx o c l k arms j = some (pre, u) ∧
      Grows (initial a.src) pre ∧
      a.layout.labels[l+(k+j)]? = some pre.code.size ∧ armEntry prog pre c (k+j) = .ok u ∧
      Prefix u a.layout ∧ VerifiedSite prog (a.withScope a.ctx u) e := by
  induction arms generalizing o k j with
  | nil => cases j <;> cases pick
  | cons first rest ih =>
    rw [lowerArms] at lo
    dsimp only [Bind.bind,Except.bind] at lo
    split at lo
    · cases lo
    · rename_i u entry
      split at lo
      · cases lo
      · rename_i mid body
        let pre := o.mark (l+k)
        have g := Grows.armEntry entry
        have h := Grows.lower body
        have st := start.mark (Nat.le_trans base (Nat.le_add_right l k))
        have sz : pre.labels.size = o.labels.size := Array.size_setIfInBounds
        have room' : l+(k+1)+rest.length ≤ pre.labels.size := by
          rw [sz,← Nat.add_assoc l k,Nat.add_assoc (l+k),Nat.add_comm 1]
          exact room
        obtain ⟨p,size,freeze⟩ := armSuffix lo
        cases j with
        | zero =>
          change some first = some e at pick
          cases pick
          have lt : l+k < o.labels.size := Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (Nat.succ_pos _)) room
          have lt' : l+k < pre.labels.size := by rw [sz]; exact lt
          have lu := Nat.lt_of_lt_of_le lt' g.labels
          have lm := Nat.lt_of_lt_of_le lu h.labels
          refine ⟨pre,u,(by rw [armCursor]; dsimp only; rw [entry]),st,?_,entry,
            h.codePrefix.trans (p.trans pfx),st.trans g,mid,body,p.trans pfx,?_⟩
          · exact (keep _ (Nat.le_refl _) (Nat.lt_of_lt_of_le lm size)).trans
              ((freeze _ lm (.inl (Nat.lt_succ_self _))).trans
                ((h.keep _ lu).trans ((g.keep _ lt').trans (mark_get lt))))
          · intro i le bound
            have hi := Nat.le_trans room' (Nat.le_trans g.labels le)
            exact (keep i (Nat.le_trans (Nat.le_of_lt lu) le)
              (Nat.lt_of_lt_of_le bound size)).trans (freeze _ bound (.inr hi))
        | succ j =>
          rw [show k+j.succ = k+1+j by rw [Nat.add_assoc,Nat.add_comm 1]]
          obtain ⟨pre',u',cur,rest'⟩ := ih lo ((st.trans g).trans h)
            (Nat.le_trans room' (Nat.le_trans g.labels h.labels))
            (fun i le => keep i (Nat.le_of_succ_le le)) pick
          refine ⟨pre',u',?_,rest'⟩
          rw [armCursor,entry]; dsimp only; rw [body]
          exact cur

end VerifiedSite

namespace VerifiedSite

variable {c : NarrowCond} {arms : List Expr} {ctx : Scope} {o b stop : Out} {l k fid : Nat}

theorem atScope (site : VerifiedSite prog (a.withScope ctx u) e) (linked : a.linked prog q fid) :
    a.atExpr prog ctx u e := by
  obtain ⟨stop,lo,pfx,_⟩ := site.region
  obtain ⟨fn,fin,atFn⟩ := Prefix.finish_at (final := a.layout) pfx linked.2.2.2.2.1
  exact ⟨stop,fn,lo,fin,atFn⟩

theorem arm (site : VerifiedSite prog a (.branch c arms)) (linked : a.linked prog q fid)
    (pick : listGet arms k = some e) :
    ∃ pre u xs, armEntry prog pre c k = .ok u ∧
      Branch.Arm a prog arms (fun j => a.layout.target a.src.id (a.cursor.labels.size+j)) k u xs ∧
      VerifiedSite prog (a.withScope a.ctx u) e := by
  obtain ⟨b,stop,test,lo,pfx,keep⟩ := site.branch
  have g := Grows.test test
  have room := g.labels
  rw [(reserve_spec _ _).1] at room
  have start := (site.start.trans (Grows.reserve _ _)).trans g
  obtain ⟨pre,u,_,init,mark,entry,post,body⟩ := pickArm lo start site.start.labels room pfx keep pick
  rw [Nat.zero_add] at entry mark
  obtain ⟨xs,span⟩ := (Grows.armEntry entry).span a.layout a.src.id
  exact ⟨pre,u,xs,entry,Branch.Arm.ofSpan linked (body.atScope linked) pick mark span
    (init.below (initial_below _)) post,body⟩

theorem loop {caps wit outs noms body}
    (site : VerifiedSite prog a (.loop args caps wit ps outs noms body)) :
    let base := (a.cursor.reserve 1).ports ps
    ∃ t, parallel base args ps = .ok t ∧
      a.layout.labels[a.cursor.labels.size]? = some t.code.size ∧
      Span a.layout a.src.id a.cursor (t.mark a.cursor.labels.size) (Edge.code base args ps) ∧
      VerifiedSite prog (a.withScope {a.ctx with head := some (a.cursor.labels.size,ps)}
        (t.mark a.cursor.labels.size)) body := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i t par
    have g := ((Grows.reserve a.cursor 1).trans (Grows.ports _ ps)).trans (Grows.parallel par)
    have h := Grows.lower lo
    have lt : a.cursor.labels.size < t.labels.size := by
      have le := Nat.le_trans (Grows.ports (a.cursor.reserve 1) ps).labels (Grows.parallel par).labels
      rw [(reserve_spec _ _).1] at le
      exact le
    have lt' : a.cursor.labels.size < (t.mark a.cursor.labels.size).labels.size := by
      unfold Out.mark; rw [Array.size_setIfInBounds]; exact lt
    have mark := g.mark (Nat.le_refl _)
    refine ⟨t,par,(keep _ (Nat.le_refl _) (Nat.lt_of_lt_of_le lt' h.labels)).trans
      ((h.keep _ lt').trans (mark_get lt)),?_,site.start.trans mark,stop,lo,pfx,
      fun i le => keep i (Nat.le_trans mark.labels le)⟩
    rw [← List.append_nil (Edge.code _ _ _)]
    exact (((Span.reserve _ 1).thenDo (Span.ports _ ps)).thenDo (Span.parallel par)).thenDo (Span.mark _ _)

theorem jp {j caps noms body cont}
    (site : VerifiedSite prog a (.jp j ps caps noms body cont)) :
    let base := (a.cursor.reserve 1).ports ps
    let ctx := {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins}
    ∃ t : Out, a.layout.labels[a.cursor.labels.size]? = some t.code.size ∧
      VerifiedSite prog (a.withScope a.ctx (t.mark a.cursor.labels.size)) body ∧
      VerifiedSite prog (a.withScope ctx base) cont := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i t run
    have ports := Grows.ports (a.cursor.reserve 1) ps
    have g := Grows.lower run
    have h := Grows.lower lo
    have lt := ports.labels
    rw [(reserve_spec _ _).1] at lt
    have lt' := Nat.le_trans lt g.labels
    have sz : (t.mark a.cursor.labels.size).labels.size = t.labels.size := Array.size_setIfInBounds
    have lt'' : a.cursor.labels.size < (t.mark a.cursor.labels.size).labels.size := by
      rw [sz]; exact lt'
    have start := (Grows.reserve a.cursor 1).trans ports
    have mark := (start.trans g).mark (Nat.le_refl _)
    refine ⟨t,(keep _ (Nat.le_refl _) (Nat.lt_of_lt_of_le lt'' h.labels)).trans
      ((h.keep _ lt'').trans (mark_get lt')),⟨site.start.trans mark,stop,lo,pfx,
      fun i le => keep i (Nat.le_trans mark.labels le)⟩,site.start.trans start,t,run,
      (Span.mark (final := a.layout) (fid := a.src.id) t _).extendsCode.trans
        (h.codePrefix.trans pfx),?_⟩
    intro i le bound
    have li : a.cursor.labels.size < i := Nat.le_trans lt le
    have bi : i < (t.mark a.cursor.labels.size).labels.size := by rw [sz]; exact bound
    exact (keep _ (Nat.le_of_lt li) (Nat.lt_of_lt_of_le bi h.labels)).trans
      ((h.keep i bi).trans (Array.getElem?_setIfInBounds.trans (ite_eq_right (Nat.ne_of_lt li))))

end VerifiedSite

namespace VerifiedSite

/-- Scalar aliases require only the source image, its representation, and a
destination in the dense name space. Ghost-only capability steps emit no code. -/
def GhostInputs (r : RawState) (o : Out) : GhostOp → Prop
  | .castPosVal d _ x _ => d < o.reps.size ∧ (∀ w n, o.rep x ≠ .vec w n) ∧
      ∃ val, r.regs.find? x = some val ∧ ∀ sh lanes, val ≠ .vec sh lanes
  | .castMem _ d x .. | .uncastMem d x _ => d < o.reps.size ∧ o.words x = [x] ∧
      ∃ val, r.regs.find? x = some val ∧ ∀ sh lanes, val ≠ .vec sh lanes
  | .deposit d _ x .. => d < o.reps.size ∧ (∀ w n, o.rep x ≠ .vec w n) ∧
      ∃ l off, r.regs.find? x = some (.ptr l off)
  | .alignWeaken d .. | .alignStep d .. => d < o.reps.size
  | .promoteAtomic .. | .demoteAtomic .. => False
  | _ => True

theorem ghostLayout {op : GhostOp} (site : VerifiedSite prog a (.step (.ghost op) next))
    (input : GhostInputs r a.cursor op) :
    ∃ xs, Span a.layout a.src.id a.cursor (ghost a.cursor op) xs ∧
      GhostLayout r a.cursor (ghost a.cursor op) xs op := by
  have ok := site.reps
  cases op with
  | castPosVal | deposit =>
    obtain ⟨lt,small,src⟩ := input
    obtain ⟨xs,span,layout⟩ := ok.aliasSelf (final := a.layout) (fid := a.src.id) lt small
    exact ⟨xs,span,layout,src⟩
  | castMem ty d x | uncastMem d x =>
    obtain ⟨lt,shape,src⟩ := input
    have ptr (ty : Elem) := ok.alias (final := a.layout) (fid := a.src.id) lt (.ptr ty)
      (Or.inr ⟨shape,(by intro h; cases h),by intro _ _ h; cases h⟩)
    first
      | obtain ⟨xs,span,layout⟩ := ptr (layoutTy ty); exact ⟨xs,span,layout,src⟩
      | obtain ⟨xs,span,layout⟩ := ptr bytesTy; exact ⟨xs,span,layout,src⟩
  | alignWeaken d | alignStep d => exact ⟨[],Span.bind a.cursor d .erased,ok.erased input,rfl⟩
  | promoteAtomic | demoteAtomic => exact False.elim input
  | _ => exact ⟨[],Span.empty rfl rfl,rfl,rfl⟩

theorem runGhost {op : GhostOp} (site : VerifiedSite prog a (.step (.ghost op) next))
    (b : BodyAt z prog q r s a (.ghost op) next) (input : GhostInputs r a.cursor op) :
    RunsOp z prog q mm rt s next (RawMachine.ghost r op) := by
  obtain ⟨_,span,layout⟩ := site.ghostLayout input
  exact sim_ghost b (site.link b rfl span) layout

inductive EffectInputs (r : RawState) (o : Out) : EffectOp → Prop where
  | emit {x v cap} : RawMachine.word r x = some v → EffectInputs r o (.ioEmit x cap)
  | load {x v cap d k} : RawMachine.word r x = some v → d < o.reps.size →
      EffectInputs r o (.mmioLoad d k x cap)
  | store {x y v w cap k} : RawMachine.word r x = some v → RawMachine.word r y = some w →
      EffectInputs r o (.mmioStore k x y cap)

theorem runEffect {op : EffectOp} (site : VerifiedSite prog a (.step (.effect op) next))
    (b : BodyAt z prog q r s a (.effect op) next) (input : EffectInputs r a.cursor op) :
    RunsOp z prog q mm rt s next (RawMachine.effect mm r op) := by
  cases input with
  | emit hx => exact sim_ioEmit hx b (site.link b rfl (Span.add _ _))
  | store hx hy => exact sim_mmioStore hx hy b (site.link b rfl (Span.add _ _))
  | @load x v cap d k hx lt =>
    have slot := site.reps.int lt k
    exact sim_mmioLoad hx b (site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update slot)

end VerifiedSite

namespace VerifiedSite

theorem ptrEq (site : VerifiedSite prog a (.step (.pure .ptrEq [x,y] d) next))
    (b : BodyAt z prog q r s a (.pure .ptrEq [x,y] d) next)
    (hx : RawMachine.addr r x = some v) (hy : RawMachine.addr r y = some w)
    (lt : d < a.cursor.reps.size) (fresh : a.cursor.words d = [d]) :
    RunsOp z prog q mm rt s next ((RawMachine.evalPure .w64 ft r .ptrEq [x,y]).map (RawMachine.put r d)) := by
  let l := a.cursor.labels.size
  let pre := [PhysInstr.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx,
    .movImm .rax 1]
  let t := (((a.cursor.reserve 1).add pre).patch (.cond .eq l)).emit (.movImm .rax 0)
  let u := (t.mark l).emit (.storePrivateSpill d .rax)
  have emit : step prog a.cursor (.pure .ptrEq [x,y] d) = .ok u := rfl
  obtain ⟨_,eq,_,pfx,keep⟩ := site.splitStep
  rw [emit] at eq
  cases eq
  have room : l < t.labels.size := by
    change l < (a.cursor.reserve 1).labels.size
    rw [(reserve_spec _ _).1]
    exact Nat.lt_succ_self _
  have full : l < u.labels.size := by
    change l < (t.labels.setIfInBounds l t.code.size).size
    rw [Array.size_setIfInBounds]
    exact room
  have label : a.layout.labels[l]? = some t.code.size :=
    (keep l (Nat.le_refl _) full).trans (mark_get room)
  have first := (Span.reserve (final := a.layout) (fid := a.src.id) a.cursor 1).thenDo (Span.add _ pre)
  have jump := (first.thenDo (Span.patch _ (.cond .eq l))).thenDo (Span.emit _ (.movImm .rax 0))
  have span := (jump.thenDo (Span.mark _ l)).thenDo (Span.emit _ (.storePrivateSpill d .rax))
  have size : t.code.size = a.cursor.code.size + 6 := jump.size
  have target : a.layout.target a.src.id l = (s.pc.1,s.pc.2+6) := by
    rw [Out.target_marked label,size,b.pc,b.linked.2.1]
  change Span a.layout a.src.id a.cursor u (pre ++ [.jcc .eq (a.layout.target a.src.id l),
    .movImm .rax 0,.storePrivateSpill d .rax]) at span
  rw [target] at span
  exact sim_ptrEq hx hy b (b.span emit span site.below pfx)
    (SameSlots.update (b := a.cursor) ⟨rfl,rfl⟩ (site.reps.unchanged lt fresh))

/-- Source data and representation facts for scalar instructions. The
unbound destinations use the initial one-word representation. -/
inductive ScalarInputs (r : RawState) (ft : RawFuncTypes) (o : Out) (d : VReg) :
    PureOp → List VReg → Prop where
  | const {k v} : ScalarInputs r ft o d (.const k v) []
  | toWord {x : VReg} {v : UInt64} : RawMachine.word r x = some v → o.words d = [d] → ScalarInputs r ft o d .toWord [x]
  | ptrAddr {x : VReg} {v : UInt64} : RawMachine.addr r x = some v → o.words d = [d] → ScalarInputs r ft o d .ptrAddr [x]
  | ptrEq {x y : VReg} {v w : UInt64} : RawMachine.addr r x = some v → RawMachine.addr r y = some w →
      o.words d = [d] → ScalarInputs r ft o d .ptrEq [x,y]
  | unop {x : VReg} {v : UInt64} {op : UnOp} : RawMachine.word r x = some v → ScalarInputs r ft o d (.unop op) [x]
  | select {c x y k v w width} : RawMachine.word r c = some k → RawMachine.word r x = some v →
      RawMachine.word r y = some w → ScalarInputs r ft o d (.select width) [c,x,y]
  | alu {x y : VReg} {v w : UInt64} {op : AluOp} : RawMachine.word r x = some v → RawMachine.word r y = some w →
      ft.valTy x = some (.bits (.int (o.width x))) → ScalarInputs r ft o d (.alu op) [x,y]
  | divNz {x y v w rem sign} : RawMachine.word r x = some v → RawMachine.word r y = some w →
      w.toNat ≠ 0 → o.words d = [d] → ScalarInputs r ft o d (.divNz rem sign) [x,y]

theorem runScalar {op : PureOp} (site : VerifiedSite prog a (.step (.pure op args d) next))
    (b : BodyAt z prog q r s a (.pure op args d) next) (lt : d < a.cursor.reps.size)
    (input : ScalarInputs r ft a.cursor d op args) :
    RunsOp z prog q mm rt s next ((RawMachine.evalPure .w64 ft r op args).map (RawMachine.put r d)) := by
  cases input with
  | const =>
    exact sim_const _ _ b (site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (site.reps.int lt _))
  | toWord hx fresh =>
    exact sim_toWord hx b (site.link b rfl (Span.add _ _))
      ((SameSlots.add _ _).update (site.reps.unchanged lt fresh))
  | ptrAddr hx fresh =>
    exact sim_ptrAddr hx b (site.link b rfl (Span.add _ _))
      ((SameSlots.add _ _).update (site.reps.unchanged lt fresh))
  | ptrEq hx hy fresh => exact site.ptrEq b hx hy lt fresh
  | unop hx =>
    exact sim_unop _ hx b (site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (site.reps.int lt _))
  | select hc hx hy =>
    exact sim_select _ hc hx hy b (site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (site.reps.int lt _))
  | alu hx hy ty =>
    exact sim_alu _ hx hy ty b (site.link b rfl ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (site.reps.int lt _))
  | divNz hx hy nz fresh =>
    exact sim_divNz _ _ hx hy nz b (site.link b rfl (Span.add _ _))
      ((SameSlots.add _ _).update (site.reps.unchanged lt fresh))

end VerifiedSite

namespace Edge

variable {vs : List RawVal} {ws : List UInt64} {dst : Out} {env' : RegEnv}

/-- The register image, factored into the value encoding and the list
of spill reads. This includes zero-width ports and multi-word vectors. -/
def Image (h : RawHeap) (val : RawVal) (ws : List UInt64) : Prop :=
  match val with
  | .zeroSlot => ws = []
  | .word w => ws = [w]
  | .ptr l off => ∃ w, RegAddr h l off w ∧ ws = [w]
  | .vec sh lanes => SimdValWf sh lanes ∧
      ws.flatMap (encodeLE .u64) = lanes.flatMap (encodeLE sh.lane)

def AtSlots (h : RawHeap) (m : PhysMem) (o : Out) (x : VReg) (val : RawVal) :=
  (∀ i ∈ o.words x, i < o.nextSlot) ∧ ∃ ws, Holds m (o.words x) ws ∧ Image h val ws

theorem atSlots {val} (regs : SeedRegs h env m out) (get : env.find? x = some val) :
    AtSlots h m out x val := by
  obtain ⟨le,rep⟩ := regs _ _ get
  refine ⟨le,?_⟩
  cases val with
  | zeroSlot => exact ⟨[],by rw [show out.words x = [] from rep]; exact .nil,rfl⟩
  | word w => exact ⟨[w],rep,rfl⟩
  | ptr l off => obtain ⟨w,addr,rd⟩ := rep; exact ⟨[w],rd,w,addr,rfl⟩
  | vec => obtain ⟨wf,ws,rd,bytes⟩ := rep; exact ⟨ws,rd,wf,bytes⟩

theorem ofSlots (regs : ∀ x val, env.find? x = some val → AtSlots h m out x val) :
    SeedRegs h env m out := by
  intro x val hit
  obtain ⟨le,ws,rd,img⟩ := regs _ _ hit
  refine ⟨le,?_⟩
  cases val with
  | zeroSlot =>
    cases (show ws = [] from img)
    change out.words x = []
    generalize out.words x = slots at rd ⊢
    cases rd; rfl
  | word w => cases (show ws = [w] from img); exact rd
  | ptr => obtain ⟨w,addr,rfl⟩ := img; exact ⟨w,addr,rd⟩
  | vec => exact ⟨img.1,ws,rd,img.2⟩

private theorem joinReads {ds es : List Nat} {xs ys} (a : Holds m ds xs) (b : Holds m es ys) :
    Holds m (ds ++ es) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem splitReads {ds es : List Nat} {xs ys} (rd : Holds m (ds ++ es) (xs ++ ys))
    (len : ds.length = xs.length) : Holds m ds xs ∧ Holds m es ys := by
  induction ds generalizing xs with
  | nil => cases xs <;> cases len; exact ⟨.nil,rd⟩
  | cons d ds ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      cases rd with
      | cons hd tl =>
        obtain ⟨l,r⟩ := ih tl (Nat.succ.inj len)
        exact ⟨.cons hd l,r⟩

/-- Componentwise shape equality is sufficient. No equality of source
and destination register numbers or of their vector bases is used. -/
inductive Shapes (o : Out) : List VReg → ValPorts → Prop where
  | nil : Shapes o [] []
  | cons {x d ty args ps} : (o.words x).length = (o.words d).length → Shapes o args ps →
      Shapes o (x::args) ((d,ty)::ps)

theorem Shapes.transfer (shape : Shapes out args ps) (regs : SeedRegs r.heap r.regs m out)
    (read : RawMachine.values r args = some vs)
    (write : RawMachine.bindVals env (ps.map Prod.fst) vs = some env') :
    (∀ i ∈ source out args, i < out.nextSlot) ∧
    ∃ ws, Holds m (source out args) ws ∧
      ∀ m', Holds m' (dest out ps) ws → ∀ j val, env'.find? j = some val →
        env.find? j = some val ∧ j ∉ ps.map Prod.fst ∨
          j ∈ ps.map Prod.fst ∧ ∃ chunk, Holds m' (out.words j) chunk ∧ Image r.heap val chunk := by
  unfold RawMachine.values at read
  induction shape generalizing env vs with
  | nil =>
    cases read; cases write
    exact ⟨(by intro _ hit; cases hit),[],.nil,fun _ _ _ _ hit => .inl ⟨hit,List.not_mem_nil⟩⟩
  | @cons x d ty args ps len _ ih =>
    rw [Verify.mapM_cons] at read
    obtain ⟨v,hx,tl⟩ := option_bind_some read
    obtain ⟨vs,rest,eq⟩ := option_bind_some tl
    cases eq
    obtain ⟨bound,ws,rd,img⟩ := atSlots regs hx
    obtain ⟨more,tail,reads,transfer⟩ := ih rest write
    have length : (out.words x).length = ws.length := by
      generalize out.words x = es at rd ⊢
      clear img
      induction rd with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    refine ⟨?_,ws ++ tail,joinReads rd reads,?_⟩
    · intro i hit
      exact (List.mem_append.mp hit).elim (bound i) (more i)
    intro m' held j val hit
    obtain ⟨hd,tl⟩ := splitReads (ds := out.words d) (es := dest out ps) held (len.symm.trans length)
    rcases transfer _ tl j val hit with ⟨get,no⟩ | ⟨mem,slot⟩
    · cases Nat.decEq j d with
      | isTrue eq =>
        subst j
        rw [SortedMap.find?_insert_same] at get
        cases get
        exact .inr ⟨.head _,_,hd,img⟩
      | isFalse ne =>
        rw [SortedMap.find?_insert_ne _ _ ne] at get
        exact .inl ⟨get,fun h => (List.mem_cons.mp h).elim ne no⟩
    · exact .inr ⟨.tail _ mem,slot⟩

end Edge

namespace Edge

variable {vs : List RawVal} {dst : Out}

theorem Layout.ofShapes (ok : RepsOk out) (regs : SeedRegs r.heap r.regs m out)
    (emit : parallel out args ps = .ok u) (shape : Shapes out args ps)
    (read : RawMachine.values r args = some vs)
    (write : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some env)
    (nd : (dest out ps).Nodup) (dense : ∀ j ∈ ps.map Prod.fst, j < out.reps.size)
    (agree : ∀ j val, env.find? j = some val → dst.words j = out.words j)
    (bound : ∀ j val, env.find? j = some val → ∀ i ∈ dst.words j, i < dst.nextSlot)
    (away : ∀ j val, r.regs.find? j = some val → j ∉ ps.map Prod.fst →
      ∀ i ∈ out.words j, i ∉ dest out ps) : Layout r m out args ps dst env := by
  obtain ⟨le,ws,rd,transfer⟩ := shape.transfer regs read write
  refine ⟨⟨u,emit⟩,nd,le,?_,vs,ws,read,write,rd,?_⟩
  · clear emit shape read write nd agree bound away le rd transfer
    induction ps with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      intro i hit
      exact (List.mem_append.mp hit).elim (ok.bound (dense p.1 (.head _)) i)
        (ih (fun _ h => dense _ (.tail _ h)) i)
  intro m' held keep
  apply ofSlots
  intro j val hit
  refine ⟨bound _ _ hit,?_⟩
  rw [agree _ _ hit]
  rcases transfer _ held _ _ hit with ⟨old,no⟩ | ⟨_,slot⟩
  · obtain ⟨lo,chunk,reads,img⟩ := atSlots regs old
    refine ⟨chunk,?_,img⟩
    have sep := away j val old no
    generalize out.words j = slots at lo reads sep ⊢
    clear img
    induction reads with
    | nil => exact .nil
    | cons hd _ ih =>
      exact .cons ((keep _ (lo _ (.head _)) (sep _ (.head _))).trans hd)
        (ih (fun _ h => lo _ (.tail _ h)) (fun _ h => sep _ (.tail _ h)))
  · exact slot

end Edge

namespace Lane

variable {o b final : Out} {fid j : Nat} {ys : List PhysInstr}

def Fixed (final o b : Out) :=
  ∀ j, o.labels.size ≤ j → j < b.labels.size → final.labels[j]? = b.labels[j]?

theorem Fixed.left (fixed : Fixed final o u) (g : Grows b u) : Fixed final o b :=
  fun i le lt => (fixed i le (Nat.lt_of_lt_of_le lt g.labels)).trans (g.keep _ lt)

theorem Fixed.right (fixed : Fixed final o u) (g : Grows o b) : Fixed final b u :=
  fun i le => fixed i (Nat.le_trans g.labels le)

structure Piece (fid : Nat) (o u : Out) (xs : List PhysInstr) : Prop where
  grow : Grows o u
  slots : SameSlots o u
  span : ∀ final, Fixed final o u → Span final fid o u xs

theorem Piece.thenDo (a : Piece fid o b xs) (c : Piece fid b u ys) : Piece fid o u (xs ++ ys) :=
  ⟨a.grow.trans c.grow,a.slots.trans c.slots,fun f h =>
    (a.span f (h.left c.grow)).thenDo (c.span f (h.right a.grow))⟩

theorem Piece.add (o : Out) (xs : List PhysInstr) : Piece fid o (o.add xs) xs :=
  ⟨Grows.add _ _,SameSlots.add _ _,fun _ _ => Span.add _ _⟩

theorem Piece.emit (o : Out) (ins : PhysInstr) : Piece fid o (o.emit ins) [ins] :=
  ⟨Grows.emit _ _,⟨rfl,rfl⟩,fun _ _ => Span.emit _ _⟩

theorem Piece.stage (o : Out) (x off : Nat) (wr : Bool) :
    Piece fid o (SeedX86.stage o x off wr) (stageCode wr o x off) :=
  ⟨Grows.stage _ _ _ _ _,SameSlots.stage _ _ _ _ _,fun _ _ => Span.stage _ _ _ _⟩

def selectOut (o : Out) (cmp : AluOp) (w : IntWidth) (cc : CondCode) :=
  let t := (o.reserve 1).add [.movReg .rdx .rax,.alu cmp w .rdx .rcx,.cmpImm .rdx 0]
  ((t.patch (.cond cc o.labels.size)).emit (.movReg .rax .rcx)).mark o.labels.size

theorem selectPiece (o : Out) (cmp : AluOp) (w : IntWidth) (cc : CondCode) :
    Piece fid o (selectOut o cmp w cc) [.movReg .rdx .rax,.alu cmp w .rdx .rcx,.cmpImm .rdx 0,
      .jcc cc (fid,o.code.size+5),.movReg .rax .rcx] := by
  let pre := [PhysInstr.movReg .rdx .rax,.alu cmp w .rdx .rcx,.cmpImm .rdx 0]
  let l := o.labels.size
  let t := (((o.reserve 1).add pre).patch (.cond cc l)).emit (.movReg .rax .rcx)
  have g : Grows o t := (((Grows.reserve o 1).trans (Grows.add _ _)).trans
    (Grows.patch _ _)).trans (Grows.emit _ _)
  refine ⟨g.mark (Nat.le_refl _),⟨rfl,rfl⟩,?_⟩
  intro f fixed
  have room : l < t.labels.size := by
    change l < (o.reserve 1).labels.size
    rw [(reserve_spec _ _).1]; exact Nat.lt_succ_self _
  have lt : l < (t.mark l).labels.size := by unfold Out.mark; rw [Array.size_setIfInBounds]; exact room
  have label : f.labels[l]? = some t.code.size :=
    (fixed _ (Nat.le_refl _) lt).trans (mark_get room)
  have head := (Span.reserve (final := f) (fid := fid) o 1).thenDo (Span.add _ pre)
  have code := (head.thenDo (Span.patch _ (.cond cc l))).thenDo (Span.emit _ (.movReg .rax .rcx))
  have sz : t.code.size = o.code.size + 5 := code.size
  have pc := (Out.target_marked (fid := fid) label).trans (congrArg (Prod.mk fid) sz)
  rw [← pc]
  exact code.thenDo (Span.mark _ _)

theorem kernelPiece (o : Out) (op : SimdBinOp) (w : IntWidth) :
    Piece fid o (laneBin o op w) ((kernel op).code w (fid,o.code.size)) := by
  cases op with
  | umin => exact selectPiece o .lt w .ne
  | umax => exact selectPiece o .lt w .eq
  | smin => exact selectPiece o .slt w .ne
  | smax => exact selectPiece o .slt w .eq
  | eq | lt | slt => unfold laneBin; exact Piece.add _ _
  | _ => unfold laneBin; exact Piece.emit _ _

def Pass.output (p : Pass) (sh : SimdShape) (o : Out) (j : Nat) :=
  let store := PhysInstr.storeMem sh.lane .rsp (.ofNat (offset sh j)) .rax
  match p with
  | .splat _ => o.emit store
  | .shift op _ => o.add [.loadMem sh.lane .rax .rsp (.ofNat (offset sh j)),
      .alu (shiftOp op) sh.lane .rax .rcx,store]
  | .bin op =>
    let t := o.add [.loadMem sh.lane .rax .rsp (.ofNat (offset sh (left op j))),
      .loadMem sh.lane .rcx .rsp (.ofNat (offset sh (right sh op j)))]
    (laneBin t op sh.lane).emit store

theorem passPiece (pass : Pass) (sh : SimdShape) (o : Out) (j : Nat) :
    Piece fid o (pass.output sh o j) (pass.code sh j (fid,o.code.size)) := by
  cases pass with
  | splat => exact Piece.emit _ _
  | shift => exact Piece.add _ _
  | bin op =>
    let load := [PhysInstr.loadMem sh.lane .rax .rsp (.ofNat (offset sh (left op j))),
      .loadMem sh.lane .rcx .rsp (.ofNat (offset sh (right sh op j)))]
    have sz : (o.add load).code.size = o.code.size + 2 :=
      (Span.add (final := o) (fid := fid) o load).size
    have ker := kernelPiece (fid := fid) (o.add load) op sh.lane
    rw [sz] at ker
    exact ((Piece.add o load).thenDo ker).thenDo (Piece.emit _ _)

theorem sweepPiece (pass : Pass) (sh : SimdShape) (o : Out) (n i : Nat) :
    Piece fid o ((List.range' i n).foldl (pass.output sh) o) (sweep pass sh n i (fid,o.code.size)) := by
  induction n generalizing i o with
  | zero => exact ⟨Grows.refl _,⟨rfl,rfl⟩,fun _ _ => Span.empty rfl rfl⟩
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons,sweep]
    have hd := passPiece (fid := fid) pass sh o i
    have tail := ih (pass.output sh o i) (i+1)
    have size := (hd.span (pass.output sh o i) (fun _ _ _ => rfl)).size
    rw [size] at tail
    exact hd.thenDo tail

end Lane

namespace Lane
variable {o b final : Out} {fid : Nat} {pre : List PhysInstr}

def resultOut (o : Out) (d : VReg) (sh : SimdShape) :=
  stage (o.bind d (.vec sh.width)) d 0 false

theorem sameBind (eq : SameSlots o b) (d : VReg) (rep : Rep) :
    SameSlots (o.bind d rep) (b.bind d rep) := by
  cases rep <;> constructor <;> unfold Out.bind <;> dsimp only <;>
    first | rw [eq.reps,eq.next] | rw [eq.next] | rw [eq.reps]

theorem Piece.vector (piece : Piece fid o b pre) (ok : RepsOk o) (lt : d < o.reps.size)
    (fixed : Fixed final o (resultOut b d sh)) :
    Span final fid o (resultOut b d sh) (pre ++ stageCode false (resultOut b d sh) d 0) ∧
    VectorSlot o (resultOut b d sh) d sh := by
  let t := b.bind d (.vec sh.width)
  have st := SameSlots.stage t d 0 false .rax
  have g : Grows b (resultOut b d sh) := (Grows.bind b d (.vec sh.width)).trans (Grows.stage _ _ _ _ _)
  have start := piece.span final (fixed.left g)
  have hd := Span.bind (final := final) (fid := fid) b d (.vec sh.width)
  refine ⟨?_,ok.vector lt ((sameBind piece.slots d _).trans st)⟩
  have eq : stageCode false (resultOut b d sh) d 0 = stageCode false t d 0 := by
    unfold stageCode
    rw [show (resultOut b d sh).words d = t.words d from st.words d]
  rw [eq]
  exact start.thenDo (hd.thenDo (Span.stage t d 0 false))

def sweepOut (p : Pass) (sh : SimdShape) (b : Out) (d : Nat) :=
  resultOut ((List.range sh.laneCount).foldl (p.output sh) b) d sh

theorem Piece.sweep (p : Pass) (piece : Piece fid o b pre) (ok : RepsOk o) (lt : d < o.reps.size)
    (fixed : Fixed final o (sweepOut p sh b d)) :
    Span final fid o (sweepOut p sh b d) (sweepCode p sh pre (fid,o.code.size) (sweepOut p sh b d) d) ∧
    VectorSlot o (sweepOut p sh b d) d sh := by
  have sw := sweepPiece (fid := fid) p sh b sh.laneCount 0
  rw [← List.range_eq_range'] at sw
  have size := (piece.span b (fun _ _ _ => rfl)).size
  have run := (piece.thenDo sw).vector ok lt fixed
  rw [size] at run
  exact run

theorem Piece.int (piece : Piece fid o b pre) (ok : RepsOk o) (lt : d < o.reps.size)
    (w : IntWidth) : SlotUpdate o (b.bind d (.int w)) d [d] := by
  have other := sameBind piece.slots d (.int w)
  exact other.update (ok.int lt w)

theorem Piece.stageAfter (piece : Piece fid o b pre) (x off : Nat) :
    Piece fid o (SeedX86.stage b x off true) (pre ++ stageCode true o x off) := by
  have h := piece.thenDo (Piece.stage b x off true)
  unfold stageCode at h
  rw [piece.slots.words] at h
  exact h

theorem sumPiece (sh : SimdShape) (o : Out) (n i : Nat) :
    let t := (List.range' i n).foldl (fun u j =>
      u.add [.loadMem sh.lane .rcx .rsp (.ofNat (offset sh j)),.alu .add sh.lane .rax .rcx]) o
    Span final fid o ((t.bind d (.int sh.lane)).emit (.storePrivateSpill d .rax)) (sumCode sh d n i) ∧
    SameSlots o t := by
  induction n generalizing i o with
  | zero => exact ⟨(Span.bind o _ _).thenDo (Span.emit _ _),rfl,rfl⟩
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons]
    let code := [PhysInstr.loadMem sh.lane .rcx .rsp (.ofNat (offset sh i)),.alu .add sh.lane .rax .rcx]
    obtain ⟨span,same⟩ := ih (o.add code) (i+1)
    exact ⟨(Span.add o code).thenDo span,(SameSlots.add o code).trans same⟩

end Lane

namespace VerifiedSite
open Lane

inductive SimdInputs (r : RawState) (s : PhysState) : SimdOp → List VReg → Prop where
  | bin {x y : VReg} {sh : SimdShape} {op as result} {bs : List UInt64} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.vec sh bs) →
      simdBinOp op sh as bs = some result → Scratch r.heap s (sh.byteSize+sh.byteSize) →
      SimdInputs r s (.bin op sh) [x,y]
  | shift {x y : VReg} {sh : SimdShape} {op as amt result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word amt) →
      simdShift op sh as amt = some result → Scratch r.heap s sh.byteSize →
      SimdInputs r s (.shift op sh) [x,y]
  | splat {x : VReg} {sh : SimdShape} {v : UInt64} :
      r.regs.find? x = some (.word v) → sh.lane.trunc64 v = v → Scratch r.heap s sh.byteSize →
      SimdInputs r s (.splat sh) [x]
  | extract {x : VReg} {sh : SimdShape} {as j result} :
      r.regs.find? x = some (.vec sh as) → simdExtractLane sh as j = some result →
      Scratch r.heap s sh.byteSize → SimdInputs r s (.extract sh j) [x]
  | insert {x y : VReg} {sh : SimdShape} {v : UInt64} {as j result} :
      r.regs.find? x = some (.vec sh as) → r.regs.find? y = some (.word v) →
      sh.lane.trunc64 v = v → simdInsertLane sh as j v = some result →
      Scratch r.heap s sh.byteSize → SimdInputs r s (.insert sh j) [x,y]
  | hsum {x : VReg} {sh : SimdShape} {as result} :
      r.regs.find? x = some (.vec sh as) → simdHsum sh as = some result →
      Scratch r.heap s sh.byteSize → SimdInputs r s (.hsum sh) [x]

theorem fixed (site : VerifiedSite prog a (.step i next)) (emit : step prog a.cursor i = .ok u) :
    Fixed a.layout a.cursor u := by
  obtain ⟨_,h,_,_,keep⟩ := site.splitStep
  rw [emit] at h; cases h
  exact keep

theorem simdSweep {op feat} (site : VerifiedSite prog a (.step (.pure (.simd op feat) args d) next))
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (lt : d < a.cursor.reps.size) (pass : Pass) (piece : Piece a.src.id a.cursor u xs)
    (emit : step prog a.cursor (.pure (.simd op feat) args d) = .ok (sweepOut pass sh u d))
    (layout : ∀ t, VectorSlot a.cursor t d sh →
      SimdLayout r s a.cursor t d op args (sweepCode pass sh xs s.pc t d)) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.simd op feat) args).map (RawMachine.put r d)) := by
  obtain ⟨span,slot⟩ := piece.sweep pass site.reps lt (site.fixed emit)
  have pc : (a.src.id,a.cursor.code.size) = s.pc := by rw [b.pc,b.linked.2.1]
  rw [pc] at span
  exact sim_simd b (site.link b emit span) (layout _ slot)

private theorem saveSlot (slot : SlotUpdate out u d [d]) :
    SlotUpdate out (u.emit (.storePrivateSpill d .rax)) d [d] :=
  SameSlots.update (b := u) ⟨rfl,rfl⟩ slot

theorem runSimd {op feat} (site : VerifiedSite prog a (.step (.pure (.simd op feat) args d) next))
    (b : BodyAt z prog q r s a (.pure (.simd op feat) args d) next)
    (lt : d < a.cursor.reps.size) (input : SimdInputs r s op args) :
    RunsOp z prog q mm rt s next
      ((RawMachine.evalPure .w64 ft r (.simd op feat) args).map (RawMachine.put r d)) := by
  cases input with
  | @splat x sh v hx norm room =>
    have piece : Piece a.src.id a.cursor (a.cursor.space sh.byteSize) [] :=
      ⟨Grows.space _ _,⟨rfl,rfl⟩,fun _ _ => Span.space _ _⟩
    exact site.simdSweep (sh := sh) b lt (.splat v)
      (piece.thenDo (Piece.emit _ (.loadPrivateSpill x .rax))) rfl
      (fun _ slot => .splat hx norm slot room)
  | @shift x y sh op vs amt result hx hy eval room =>
    refine site.simdSweep (sh := sh) b lt (.shift op amt)
      ((Piece.stage _ x 0 true).thenDo (Piece.emit _ (.loadPrivateSpill y .rcx))) ?_
      (fun _ slot => .shift hx hy eval slot room)
    cases op <;> rfl
  | @bin x y sh op vs result ws hx hy eval room =>
    refine site.simdSweep (sh := sh) b lt (.bin op)
      ((Piece.stage _ x 0 true).stageAfter y sh.byteSize) ?_
      (fun _ slot => .bin hx hy eval slot room)
    cases op <;> rfl
  | @insert x y sh v vs j result hx hy norm eval room =>
    let pre := [PhysInstr.loadPrivateSpill y .rax,.storeMem sh.lane .rsp (.ofNat (offset sh j)) .rax]
    let t := (stage a.cursor x 0 true).add pre
    have piece := (Piece.stage (fid := a.src.id) a.cursor x 0 true).thenDo (Piece.add _ pre)
    obtain ⟨u,h,_,_,keep⟩ := site.splitStep
    have eq : u = resultOut t d sh := by
      unfold step compute simd at h
      simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h; rfl
    subst u
    obtain ⟨span,slot⟩ := piece.vector site.reps lt (show Fixed a.layout a.cursor (resultOut t d sh) from keep)
    exact sim_simd b (site.link b h span) (.insert hx hy norm eval slot room)
  | @extract x sh vs j result hx eval room =>
    let post := [PhysInstr.loadMem sh.lane .rax .rsp (.ofNat (offset sh j)),.storePrivateSpill d .rax]
    have piece := Piece.stage (fid := a.src.id) a.cursor x 0 true
    obtain ⟨u,h,_,_,_⟩ := site.splitStep
    have eq : u = ((stage a.cursor x 0 true).bind d (.int sh.lane)).add post := by
      unfold step compute simd at h
      simp only [spillOp, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h; rfl
    subst u
    have span := (Span.stage a.cursor x 0 true (final := a.layout) (fid := a.src.id)).thenDo
      ((Span.bind _ d (.int sh.lane)).thenDo (Span.add _ post))
    exact sim_simd b (site.link b h span)
      (.extract hx eval ((SameSlots.add _ post).update (piece.int site.reps lt _)) room)
  | @hsum x sh vs result hx eval room =>
    let t := (stage a.cursor x 0 true).emit (.movImm .rax 0)
    have piece := (Piece.stage (fid := a.src.id) a.cursor x 0 true).thenDo
      (Piece.emit _ (.movImm .rax 0))
    have sum := sumPiece (final := a.layout) (fid := a.src.id) (d := d) sh t sh.laneCount 0
    rw [← List.range_eq_range'] at sum
    obtain ⟨span,same⟩ := sum
    have hd := Span.stage (final := a.layout) (fid := a.src.id) a.cursor x 0 true
    have code := hd.thenDo ((Span.emit _ (.movImm .rax 0)).thenDo span)
    have slot := (sameBind (piece.slots.trans same) d (.int sh.lane)).update (site.reps.int lt sh.lane)
    exact sim_simd b (site.link b rfl code) (.hsum hx eval
      (saveSlot slot) room)

end VerifiedSite

namespace VerifiedSite

/-- Memory inputs separate heap facts from code placement. For transfers,
packs and projections the local layout describes the unlinked fragment. -/
def MemoryInputs (prog : Prog) (q : PhysProg) (ft : RawFuncTypes) (lim : Nat)
    (choice : RawChoice) (ext : RawExternOracle) (z : StackRegion) (r : RawState)
    (s : PhysState) (a : SeedSite) (u : Out) : MemOp → Prop
  | .load x _ _ _ _ ds _ | .take x _ _ _ _ _ ds _ =>
    ∃ xs, Span a.layout a.src.id a.cursor u xs ∧ LoadSite r s ft a.cursor u x ds xs
  | .store x _ _ _ _ src | .put x _ _ _ _ _ src _ =>
    ∃ xs, Span a.layout a.src.id a.cursor u xs ∧ StoreSite r s ft a.cursor u x src xs
  | .oneLen d _ | .zeroLen d .. => d < a.cursor.reps.size
  | .lenJoin d x y => d < a.cursor.reps.size ∧ ∃ v w,
    RawMachine.word r x = some v ∧ RawMachine.word r y = some w
  | .lenBytes d _ x => d < a.cursor.reps.size ∧ ∃ v, RawMachine.word r x = some v
  | .ptrJoin d x _ => d < a.cursor.reps.size ∧ (∀ w n, a.cursor.rep x ≠ .vec w n) ∧
    ∃ l off, r.regs.find? x = some (.ptr l off)
  | .mkClosure d _ _ x .. => d < a.cursor.reps.size ∧ a.cursor.words x = [x] ∧
    ∃ l off, r.regs.find? x = some (.ptr l off)
  | .mkFnPtr d fid _ => d < a.cursor.reps.size ∧ ∃ addr, r.heap.codeAddrs.lookup fid = some addr
  | .splitCut lo hi _ x y => lo < a.cursor.reps.size ∧ hi < a.cursor.reps.size ∧
    x ≠ lo ∧ y ≠ lo ∧ ∃ v w, RawMachine.word r x = some v ∧ RawMachine.word r y = some w ∧
      v.toNat ≤ w.toNat
  | .splitIdxPos lo one hi _ _ x y => x ≠ lo ∧ y ≠ lo ∧
    lo < a.cursor.reps.size ∧ one < a.cursor.reps.size ∧ hi < a.cursor.reps.size ∧ lo ≠ one ∧
    ∃ v w, RawMachine.word r x = some v ∧ RawMachine.word r y = some w ∧ v.toNat < w.toNat
  | .ptrSplit lo hi _ x y _ => x ≠ lo ∧ y ≠ lo ∧ lo < a.cursor.reps.size ∧ hi < a.cursor.reps.size ∧
    (∃ ty, a.cursor.rep x = .ptr ty) ∧ ∃ l off block v, RawMachine.ptr r x = some (l,off) ∧
      r.heap.getBlock l = some block ∧ RawMachine.word r y = some v
  | .ptrField d one tid arm idx x _ => d < a.cursor.reps.size ∧ one < a.cursor.reps.size ∧
    ∃ l off block cl ar f, RawMachine.ptr r x = some (l,off) ∧ r.heap.getBlock l = some block ∧
      prog.schema.lookup? tid = some cl ∧ listGet cl.arms arm = some ar ∧ listGet ar.fields idx = some f
  | .popStack x .. => ∃ l block g charge rest, RawMachine.ptr r x = some (l,0) ∧
    r.heap.getBlock l = some block ∧ (!block.isStatic && block.isStack == true) = true ∧
    r.heap.freeBlock l = some g ∧ r.hwStack = (l,charge)::rest
  | .freeCell x .. => s.sp % ArchId.x86_64.stackAlign = 0 ∧ RuntimeDecl q 1 "rt_free_cell" ∧
    ∃ l block g, RawMachine.ptr r x = some (l,0) ∧ r.heap.getBlock l = some block ∧
      (!block.isStatic && block.isStack == false) = true ∧ r.heap.freeBlock l = some g ∧
      r.heap.ptrWord .w64 l 0 = some (UInt64.ofNat (block.baseAddr + 0))
  | .pushStack _ _ _ _ _ _ len ptr proof .. =>
    SufficientBudget prog ext lim choice r s a z ∧ len < a.cursor.reps.size ∧
    ptr < a.cursor.reps.size ∧ proof < a.cursor.reps.size ∧ len ≠ ptr ∧ len ≠ proof ∧ ptr ≠ proof
  | .staticPtr x len _ _ id => x < a.cursor.reps.size ∧ len < a.cursor.reps.size ∧ len ≠ x ∧
    ∃ st l stride, prog.lookupStatic? id = some st ∧ r.heap.staticLocs.lookup id = some l ∧
      st.elemTy.byteSize? .w64 prog.schema = some stride ∧ stride > 0
  | .putTag tid arm x .. => ∃ cl xs, prog.schema.lookup? tid = some cl ∧
    Span a.layout a.src.id a.cursor u xs ∧ TagLayout x arm cl.disc xs ∧ SameSlots a.cursor u ∧
    ∀ j n, Verify.discRange .w64 cl.disc arm = (j,n) → n ≠ 0 →
      ∃ l off block g, RawMachine.ptr r x = some (l,off) ∧ r.heap.getBlock l = some block ∧
        r.heap.writeBytes l (off+j) (encodeBytesNat n arm) = some g ∧ ClearOf s.callers (block.baseAddr+(off+j)) n
  | .openPack _ _ _ _ src _ ds zs _ => ∃ vs aux, RawMachine.values r (src.take ds.length) = some vs ∧
    (∀ v ∈ vs, v ≠ .zeroSlot ∧ ∀ sh lanes, v ≠ .vec sh lanes) ∧ ds.length ≤ src.length ∧
    (∀ d ∈ ds, d ∉ src.take ds.length) ∧ Span a.layout a.src.id a.cursor u (copies (src.take ds.length) ds) ∧
    WordSlots a.cursor ds aux ∧ WitnessSlots aux zs u
  | .mkPack pid _ arm _ _ tag ds _ src .. => ∃ pd vs env start aux, prog.packs.lookup? pid = some pd ∧
    ds.length = pd.slotCount ∧ src.length ≤ ds.length ∧ RawMachine.values r src = some vs ∧
    RawMachine.bindVals r.regs ds (vs ++ List.replicate (ds.length-vs.length) (.word 0)) = some env ∧
    (∀ v ∈ vs, v ≠ .zeroSlot ∧ ∀ sh lanes, v ≠ .vec sh lanes) ∧ (∀ d ∈ ds.take src.length, d ∉ src) ∧
    Span a.layout a.src.id a.cursor u (packCode tag arm src ds) ∧ TagSlot a.cursor start src ds tag ∧
    WordSlots start (ds.take src.length) aux ∧ WordSlots aux (ds.drop src.length) u

end VerifiedSite

namespace VerifiedSite

private theorem lenSlot (ok : RepsOk out) (lt : d < out.reps.size) :
    SlotUpdate out (out.bind d .len) d [d] :=
  ok.scalar lt _ (by intro h; cases h) (by intro _ _ h; cases h)

private theorem ptrSlot (ok : RepsOk out) (lt : d < out.reps.size) (ty : Elem) :
    SlotUpdate out (out.bind d (.ptr ty)) d [d] :=
  ok.scalar lt _ (by intro h; cases h) (by intro _ _ h; cases h)

private theorem commute (out : Out) (ne : x ≠ y) (a b : Rep)
    (sa : ∀ w n, a ≠ .vec w n) (sb : ∀ w n, b ≠ .vec w n) :
    (out.bind x a).bind y b = (out.bind y b).bind x a := by
  have eq (o : Out) (x : VReg) (r : Rep) (h : ∀ w n, r ≠ .vec w n) :
      o.bind x r = {o with reps := o.reps.setIfInBounds x r} := by
    cases r with
    | vec w n => exact False.elim (h w n rfl)
    | _ => rfl
  rw [eq _ _ _ sa,eq _ _ _ sb,eq _ _ _ sb,eq _ _ _ sa]
  dsimp only
  rw [Array.setIfInBounds_comm _ _ ne]

private theorem atIndex {α : Type} (ls : List α) (j : Nat) : listGet ls j = ls[j]? := by
  induction ls generalizing j with
  | nil => cases j <;> rfl
  | cons _ _ ih => cases j with
    | zero => rfl
    | succ j => exact ih j

variable {ext : RawExternOracle}

theorem runMemory {op : MemOp} (site : VerifiedSite prog a (.step (.mem op) next))
    (b : BodyAt rt.zone prog q r s a (.mem op) next)
    (emit : step prog a.cursor (.mem op) = .ok u)
    (input : MemoryInputs prog q ft lim choice ext rt.zone r s a u op) :
    RunsOp rt.zone prog q mm rt s next (RawMachine.memory prog ft lim choice r op) := by
  have ok := site.reps
  have link := fun {xs} (span : Span a.layout a.src.id a.cursor u xs) => site.link b emit span
  change memory prog a.cursor op = .ok u at emit
  cases op <;> dsimp only [MemoryInputs] at input
  case load => obtain ⟨_,span,h⟩ := input; exact sim_load b (link span) h
  case take => obtain ⟨_,span,h⟩ := input; exact sim_take b (link span) h
  case store => obtain ⟨_,span,h⟩ := input; exact sim_store b (link span) h
  case put => obtain ⟨_,span,h⟩ := input; exact sim_put b (link span) h
  case putTag =>
    obtain ⟨_,_,get,span,layout,same,target⟩ := input
    exact sim_putTag get b (link span) layout same.words (Nat.le_of_eq same.next.symm) target
  case openPack =>
    obtain ⟨_,_,vals,flat,arity,fresh,span,slots,zero⟩ := input
    exact sim_openPack vals flat arity fresh b (link span) slots zero
  case mkPack =>
    obtain ⟨_,_,_,_,_,get,size,arity,vals,binds,flat,fresh,span,tagged,slots,pad⟩ := input
    exact sim_mkPack get size arity vals binds flat fresh b (link span) tagged slots pad
  case popStack =>
    obtain ⟨_,_,_,_,_,ptr,get,kind,free,stack⟩ := input
    exact sim_popStack ptr get kind free stack b
  case freeCell =>
    obtain ⟨al,decl,_,_,_,ptr,get,kind,free,word⟩ := input
    rw [memory,runtime_closed b.sim.program.closed] at emit
    cases emit
    exact sim_freeCell ptr get kind free word al decl b (link (Span.add _ _))
  case ptrJoin =>
    obtain ⟨lt,small,_,_,get⟩ := input
    obtain ⟨_,span,slots⟩ := ok.aliasSelf (final := a.layout) (fid := a.src.id) lt small
    cases emit
    exact sim_ptrJoin get b (link span) slots
  case mkClosure d sid _ _ _ _ _ =>
    obtain ⟨lt,shape,_,_,get⟩ := input
    obtain ⟨_,span,slots⟩ := ok.alias (final := a.layout) (fid := a.src.id) lt (.fn sid)
      (.inr ⟨shape,(by intro h; cases h),by intro _ _ h; cases h⟩)
    cases emit
    exact sim_mkClosure get b (link span) slots
  case mkFnPtr d fid sid =>
    obtain ⟨lt,_,get⟩ := input
    cases emit
    have slots := ok.scalar lt (.fn sid) (by intro h; cases h) (by intro _ _ h; cases h)
    exact sim_mkFnPtr get b (link ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update slots)
  case lenJoin =>
    obtain ⟨lt,_,_,hx,hy⟩ := input
    cases emit
    exact sim_lenJoin hx hy b (link ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (lenSlot ok lt))
  case lenBytes =>
    obtain ⟨lt,_,hx⟩ := input
    cases emit
    exact sim_lenBytes hx b (link ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (lenSlot ok lt))
  case oneLen =>
    cases emit
    exact sim_oneLen b (link ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (lenSlot ok input))
  case zeroLen =>
    cases emit
    exact sim_zeroLen b (link ((Span.bind _ _ _).thenDo (Span.add _ _)))
      ((SameSlots.add _ _).update (lenSlot ok input))
  case splitCut lo hi _ x y =>
    obtain ⟨a1,a2,nx,ny,_,_,hx,hy,le⟩ := input
    cases emit
    have slot := lenSlot (ok.bind lo .len) (d := hi) (by rw [bind_size]; exact a2)
    exact sim_splitCut hx hy le nx ny b
      (link ((Span.bind _ lo .len).thenDo ((Span.bind _ hi .len).thenDo
        ((Span.add _ (copyCode x lo)).thenDo (Span.add _ (diffCode x y hi false))))))
      (lenSlot ok a1) (SameSlots.update (b := (a.cursor.bind lo .len).bind hi .len) ⟨rfl,rfl⟩ slot)

  case splitIdxPos lo one hi _ _ x y =>
    obtain ⟨nx,ny,a1,a2,a3,ne,_,_,hx,hy,lt⟩ := input
    rw [memory,splitIndex,commute a.cursor (Ne.symm ne) .erased .len
      (by intro _ _ h; cases h) (by intro _ _ h; cases h)] at emit
    cases emit
    have mid := ok.bind lo .len
    have last := mid.bind one .erased
    let t := ((a.cursor.bind lo .len).bind one .erased).bind hi .len
    have slot := lenSlot last (d := hi) (by rw [bind_size,bind_size]; exact a3)
    exact sim_splitIdxPos hx hy lt nx ny b
      (link ((Span.bind _ lo .len).thenDo ((Span.bind _ one .erased).thenDo
        ((Span.bind _ hi .len).thenDo ((Span.add _ (copyCode x lo)).thenDo
          (Span.add _ (diffCode x y hi true)))))))
      (lenSlot ok a1) (mid.erased (by rw [bind_size]; exact a2))
      (SameSlots.update (b := t) ⟨rfl,rfl⟩ slot)
  case ptrSplit lo hi k x y _ =>
    obtain ⟨nx,ny,a1,a2,⟨ty,rep⟩,_,_,_,_,hx,hb,hy⟩ := input
    have shape : a.cursor.words x = [x] := by rw [Out.words,rep]
    have first := ptrSlot ok a1 ty
    have second := ptrSlot (ok.bind lo (.ptr ty)) (d := hi) (by rw [bind_size]; exact a2) ty
    rw [memory,rep] at emit
    dsimp only at emit
    rw [Out.alias] at emit
    dsimp only at emit
    rw [shape,first.shape] at emit
    cases emit
    let mid := a.cursor.bind lo (.ptr ty)
    exact sim_ptrSplit hx hb hy nx ny b (link
      ((Span.bind _ lo (.ptr ty)).thenDo ((Span.add _ (copyCode x lo)).thenDo
        ((Span.bind _ hi (.ptr ty)).thenDo (Span.add _ (offsetCode x y k hi))))))
      first (SameSlots.update (b := mid.bind hi (.ptr ty)) ⟨rfl,rfl⟩ second)
  case ptrField d one tid arm idx x _ =>
    obtain ⟨a1,a2,_,_,_,cl,ar,f,hx,hb,hc,ha,hf⟩ := input
    have ga := ha
    have gf := hf
    rw [atIndex] at ga gf
    rw [memory,layout,hc] at emit
    dsimp only [Bind.bind,Except.bind] at emit
    rw [ga] at emit
    dsimp only at emit
    rw [gf] at emit
    cases emit
    let ty := layoutTy f.ty
    let t := a.cursor.bind d (.ptr ty)
    have slot := (ok.bind d (.ptr ty)).erased (d := one) (by rw [bind_size]; exact a2)
    exact sim_ptrField hx hb hc ha hf b (link ((Span.bind _ d (.ptr ty)).thenDo
      ((Span.bind _ one .erased).thenDo (Span.add _ (fieldCode x d f.off)))))
      (ptrSlot ok a1 ty) (SameSlots.update (b := t.bind one .erased) ⟨rfl,rfl⟩ slot)
  case staticPtr x len _ _ id =>
    obtain ⟨a1,a2,ne,st,l,stride,get,loc,size,pos⟩ := input
    rw [memory,get] at emit
    dsimp only at emit
    rw [size] at emit
    dsimp only at emit
    let ty := layoutTy st.elemTy
    rw [commute a.cursor (Ne.symm ne) (.ptr ty) .len
      (by intro _ _ h; cases h) (by intro _ _ h; cases h)] at emit
    split at emit <;> cases emit
    have slot := ptrSlot (ok.bind len .len) (d := x) (by rw [bind_size]; exact a1) ty
    exact sim_staticPtr get loc size pos ne b (link ((Span.bind _ len .len).thenDo
      ((Span.bind _ x (.ptr ty)).thenDo (Span.add _
        (addressCode len (st.bytes.length / stride) x (.leaRipStatic .rax id 0))))))
      (lenSlot ok a2) (SameSlots.update (b := (a.cursor.bind len .len).bind x (.ptr ty)) ⟨rfl,rfl⟩ slot)
  case pushStack n al _ _ _ _ len ptr proof _ _ _ _ =>
    obtain ⟨budget,a1,a2,a3,n12,n13,n23⟩ := input
    rw [memory] at emit
    split at emit
    · dsimp only at emit
      rw [commute _ (Ne.symm n12) (.ptr bytesTy) .len
          (by intro _ _ h; cases h) (by intro _ _ h; cases h),
        commute _ (Ne.symm n13) .erased .len
          (by intro _ _ h; cases h) (by intro _ _ h; cases h),
        commute _ (Ne.symm n23) .erased (.ptr bytesTy)
          (by intro _ _ h; cases h) (by intro _ _ h; cases h)] at emit
      cases emit
      let t := ((a.cursor.bind len .len).bind ptr (.ptr bytesTy)).bind proof .erased
      have mid := ok.bind len .len
      have slot := (mid.bind ptr (.ptr bytesTy)).erased (d := proof) (by rw [bind_size,bind_size]; exact a3)
      have hd := ((Span.bind (final := a.layout) (fid := a.src.id) a.cursor len .len).thenDo
        (Span.bind _ ptr (.ptr bytesTy))).thenDo (Span.bind _ proof .erased)
      have code := hd.thenDo (Span.cell (len := len) (ptr := ptr) (n := n) (off := alignUp a.cursor.cells al))
      exact sim_pushStack b budget (link (code.thenDo (Span.empty rfl rfl))) (lenSlot ok a1)
        (ptrSlot mid (by rw [bind_size]; exact a2) _) (SameSlots.update (b := t) ⟨rfl,rfl⟩ slot)
    · cases emit

end VerifiedSite

namespace VerifiedSite

/-- Site-specific hypotheses for the four instruction families. The type
table supplies destination bounds for pure instructions. -/
def Inputs (prog : Prog) (q : PhysProg) (ft : RawFuncTypes) (lim : Nat) (choice : RawChoice)
    (ext : RawExternOracle) (z : StackRegion) (r : RawState) (s : PhysState) (a : SeedSite) :
    Instr → Prop
  | .pure op args d => (∃ ty, ft.valTy d = some ty) ∧
    (ScalarInputs r ft a.cursor d op args ∨
      ∃ simd feat, op = .simd simd feat ∧ SimdInputs r s simd args)
  | .effect op => EffectInputs r a.cursor op
  | .ghost op => GhostInputs r a.cursor op
  | .mem op => ∀ u, step prog a.cursor (.mem op) = .ok u →
      MemoryInputs prog q ft lim choice ext z r s a u op

def rawOp (prog : Prog) (ft : RawFuncTypes) (mm : RawMmioOracle) (lim : Nat)
    (choice : RawChoice) (r : RawState) : Instr → Option RawState
  | .pure op args d => (RawMachine.evalPure .w64 ft r op args).map (RawMachine.put r d)
  | .effect op => RawMachine.effect mm r op
  | .ghost op => RawMachine.ghost r op
  | .mem op => RawMachine.memory prog ft lim choice r op

theorem dispatch {types : RawProgTypes} {ext}
    (built : RawProgTypes.build prog = some types) (get : types.get r.funcId = some ft)
    (site : VerifiedSite prog a (.step i next)) (b : BodyAt rt.zone prog q r s a i next)
    (input : Inputs prog q ft lim choice ext rt.zone r s a i) :
    RunsOp rt.zone prog q mm rt s next (rawOp prog ft mm lim choice r i) := by
  cases i with
  | pure op args d =>
    obtain ⟨⟨ty,typed⟩,data⟩ := input
    have lt := site.bound b.linked built get typed
    rcases data with scalar | ⟨op,feat,rfl,simd⟩
    · exact site.runScalar b lt scalar
    · exact site.runSimd b lt simd
  | ghost => exact site.runGhost b input
  | effect => exact site.runEffect b input
  | mem =>
    obtain ⟨u,emit,_⟩ := site.splitStep
    exact site.runMemory b emit (input u emit)

end VerifiedSite

/-- One ANF instruction, including the continuation update in the raw
transition. Control expressions use the separate edge/branch/ABI rules. -/
theorem seedX86_step_instr {types : RawProgTypes} {ext}
    (built : RawProgTypes.build prog = some types) (get : types.get r.funcId = some ft)
    (site : VerifiedSite prog a (.step i next)) (b : BodyAt rt.zone prog q r s a i next)
    (input : VerifiedSite.Inputs prog q ft lim choice ext rt.zone r s a i) :
    Edge.Result rt.zone prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨y,run,t,exec,sim,_⟩ := site.dispatch (mm := mm) built get b input
  refine ⟨{y with expr := next},?_,t,exec,sim⟩
  rw [RawMachine.transition,get,b.expr]
  cases i <;> rw [VerifiedSite.rawOp] at run <;> dsimp only [Bind.bind,Option.bind] <;> try rw [b.sim.program.width]
  all_goals rw [run] <;> rfl

namespace VerifiedSite

variable {target : CallTarget} {ctx : Scope} {fid l : Nat}

theorem terminalCode (site : VerifiedSite prog a e) (b : ControlAt z prog q r s a e)
    (lo : lower prog a.ctx a.cursor e = .ok u)
    (span : Span a.layout a.src.id a.cursor u xs) : AtCode q s xs := by
  obtain ⟨_,h,pfx,_⟩ := site.region
  rw [lo] at h; cases h
  exact b.span span site.below pfx

theorem jumpCode (site : VerifiedSite prog a e) (b : ControlAt z prog q r s a e)
    (par : parallel a.cursor args ps = .ok u)
    (lo : lower prog a.ctx a.cursor e = .ok (u.patch (.jump l)))
    (label : a.layout.labels[l]? = some out.code.size) :
    AtCode q s (Edge.code a.cursor args ps ++ [.jmp (r.funcId,out.code.size)]) := by
  have span := (Span.parallel (final := a.layout) (fid := a.src.id) par).thenDo (Span.patch _ (.jump l))
  change Span _ _ _ _ (_ ++ [PhysInstr.jmp (a.layout.target a.src.id l)]) at span
  have eq := (Out.target_marked (fid := a.src.id) label).trans
    (congrArg (fun id => (id,out.code.size)) b.linked.2.1)
  rw [eq] at span
  exact site.terminalCode b lo span

theorem retCode {caps wit} (site : VerifiedSite prog a (.ret args caps wit))
    (b : ControlAt z prog q r s a (.ret args caps wit)) :
    ∃ post, marshal a.cursor .send a.ctx.cc args = .ok post ∧
      AtCode q s (ABI.marshalCode a.layout a.cursor .send a.ctx.cc args ++ [leaveFrame a.fn,.ret]) := by
  obtain ⟨stop,lo,pfx,_⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i h; cases lo
    exact ⟨_,h,b.span (ABI.retSpan b.linked.2.2.2.2.1 h) site.below pfx⟩

theorem tailCode {caps sub wit} (site : VerifiedSite prog a (.tailCall target args caps sub wit))
    (b : ControlAt z prog q r s a (.tailCall target args caps sub wit)) :
    ∃ callee post, resolve prog a.cursor target args true = .ok callee ∧
      marshal a.cursor .tail callee.cc callee.args = .ok post ∧
      AtCode q s ((ABI.marshalCode a.layout a.cursor .tail callee.cc callee.args ++ callee.setup) ++
        [leaveFrame a.fn,callee.jump]) := by
  obtain ⟨stop,lo,pfx,_⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i callee res
    split at lo
    · cases lo
    · rename_i h; cases lo
      exact ⟨callee,_,res,h,b.span (ABI.tailSpan (callee := callee) b.linked.2.2.2.2.1 h) site.below pfx⟩

theorem callCode {caps outs sub fresh}
    (site : VerifiedSite prog a (.call target args caps ds outs sub fresh next))
    (b : ControlAt z prog q r s a (.call target args caps ds outs sub fresh next)) :
    ∃ callee pre post, resolve prog a.cursor target args false = .ok callee ∧
      marshal a.cursor .call callee.cc callee.args = .ok pre ∧
      invoke prog a.cursor target args ds = .ok post ∧
      VerifiedSite prog (a.withScope a.ctx post) next ∧
      let code := ABI.marshalCode a.layout a.cursor .call callee.cc callee.args ++ callee.setup
      (pre.add callee.setup).code.size = a.cursor.code.size + code.length ∧
      AtCode q s (code ++ [callee.jump]) := by
  obtain ⟨stop,lo,pfx,keep⟩ := site.region
  rw [lower] at lo
  dsimp only [Bind.bind,Except.bind] at lo
  split at lo
  · cases lo
  · rename_i post inv
    have g := Grows.invoke inv
    have nextSite : VerifiedSite prog (a.withScope a.ctx post) next :=
      ⟨site.start.trans g,stop,lo,pfx,fun i le => keep i (Nat.le_trans g.labels le)⟩
    have eq := inv
    unfold invoke at inv
    dsimp only [Bind.bind,Except.bind] at inv
    split at inv
    · cases inv
    · rename_i callee res
      split at inv
      · split at inv
        · cases inv
        · rename_i pre send
          have hd := (ABI.marshalSpan (final := a.layout) (fid := a.src.id) send).thenDo
            (Span.add _ callee.setup)
          have suffix := ((Grows.ports _ (ds.zip callee.returns)).trans (Grows.marshal inv)).codePrefix
          exact ⟨callee,pre,post,res,send,eq,nextSite,hd.size,
            b.span (hd.thenDo (Span.emit _ callee.jump)) site.below
              (suffix.trans ((Grows.lower lo).codePrefix.trans pfx))⟩
      · cases inv

end VerifiedSite

theorem SeedProgram.entrySite {f : Func} (program : SeedProgram prog q)
    (get : prog.lookupFunc? r.funcId = some f) (empty : f.paramVals = []) (expr : r.expr = f.body) :
    ∃ a, EntrySite prog q r a ∧ VerifiedSite prog a r.expr ∧ Compiled prog f a.fn a.cursor a.layout := by
  obtain ⟨fn,find,funOk⟩ := program.lookup get
  obtain ⟨o,final,c⟩ := function_layout funOk
  let a : SeedSite := ⟨f,fn,{cc := f.cc},o,final⟩
  have id : f.id = r.funcId :=
    Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == r.funcId) get)
  have link : a.linked prog q r.funcId := ⟨get,id,find,funOk,c.done,rfl⟩
  have site : VerifiedSite prog a r.expr := by
    rw [expr]
    exact ⟨c.start,final,c.body,Prefix.refl _,fun _ _ _ => rfl⟩
  have entry := ABI.entrySpan c.done c.entry
  rw [empty] at entry
  have code := (entry.located (initial_below _) (Grows.lower c.body).codePrefix).codeAt c.done
  exact ⟨a,⟨link,code 0 _ rfl,entry.size,site.here link,rfl⟩,site,c⟩

namespace SeedX86

/-- SSA names outside the binder list retain their exact representation,
including any extra vector base. -/
theorem ports_other (o : Out) (miss : x ∉ ps.map Prod.fst) : (o.ports ps).rep x = o.rep x := by
  induction ps generalizing o with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.mem_cons,not_or] at miss
    exact (ih (o.bind p.1 (valRep p.2)) miss.2).trans (bind_other miss.1 _ _)

theorem port_rep {o : Out} {ty} (nd : (ps.map Prod.fst).Nodup)
    (bound : x < o.reps.size) (mem : (x,ty) ∈ ps) :
    ∃ start, (o.ports ps).rep x = placed start (valRep ty) ∧ Grows o start := by
  induction ps generalizing o with
  | nil => cases mem
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      exact ⟨o,(ports_other _ nd.1).trans (bind_rep bound _),Grows.refl _⟩
    · obtain ⟨start,rep,g⟩ := ih (o := o.bind p.1 (valRep p.2)) nd.2
        (by rw [bind_size]; exact bound) tail
      exact ⟨start,rep,(Grows.bind _ _ _).trans g⟩

theorem ports_words (o : Out) (miss : x ∉ ps.map Prod.fst) :
    (o.ports ps).words x = o.words x := by
  unfold Out.words; rw [ports_other o miss]

end SeedX86

namespace VerifiedSite

variable {types : RawProgTypes} {ext : RawExternOracle}

theorem runLoop {caps wit outs noms body}
    (site : VerifiedSite prog a (.loop args caps wit ps outs noms body))
    (b : ControlAt z prog q r s a (.loop args caps wit ps outs noms body))
    (get : types.get r.funcId = some ft)
    (layout : ∀ t, parallel ((a.cursor.reserve 1).ports ps) args ps = .ok t →
      ∃ env, Edge.Layout r s.mem ((a.cursor.reserve 1).ports ps) args ps
        (t.mark a.cursor.labels.size) env) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨t,par,label,span,bodySite⟩ := site.loop
  obtain ⟨env,edge⟩ := layout t par
  obtain ⟨_,lo,pfx,_⟩ := bodySite.region
  have suffix := (Grows.lower lo).codePrefix.trans pfx
  rw [RawMachine.transition,get,b.expr]
  exact sim_loop b rfl (bodySite.atScope b.linked) label edge span.size (b.span span site.below suffix)

theorem runJoin {j caps noms body cont}
    (site : VerifiedSite prog a (.jp j ps caps noms body cont))
    (b : ControlAt z prog q r s a (.jp j ps caps noms body cont))
    (get : types.get r.funcId = some ft)
    (fresh : ∀ x val, r.regs.find? x = some val → x ∉ ps.map Prod.fst)
    (head : a.headOk prog {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins} r.loopTarget) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨t,label,bodySite,contSite⟩ := site.jp
  have grow := (Grows.reserve a.cursor 1).trans (Grows.ports _ ps)
  have sz := ((Span.reserve (final := a.layout) (fid := a.src.id) a.cursor 1).thenDo (Span.ports _ ps)).size
  rw [RawMachine.transition,get,b.expr]
  exact ⟨_,rfl,sim_jp (start := t.mark a.cursor.labels.size) b rfl sz (fun x val hit => ports_words (a.cursor.reserve 1) (fresh x val hit))
    grow.next head label (bodySite.atScope b.linked) (contSite.atScope b.linked)⟩

end VerifiedSite

namespace VerifiedSite

variable {types : RawProgTypes} {ext : RawExternOracle} {l : Nat} {ctx : Scope}

theorem runJump {j caps wit head body}
    (site : VerifiedSite prog a (.jmp j args caps wit))
    (b : ControlAt z prog q r s a (.jmp j args caps wit)) (get : types.get r.funcId = some ft)
    (join : r.joins.find? j = some (ps.map Prod.fst,body)) (saved : r.joinLoops.find? j = some head)
    (target : a.ctx.joins.lookup j = some (l,ps)) (cc : ctx.cc = a.ctx.cc)
    (label : a.layout.labels[l]? = some u.code.size)
    (dest : VerifiedSite prog (a.withScope ctx u) body)
    (labels : (a.withScope ctx u).labels prog r.joins r.joinLoops head)
    (layout : Edge.Layout r s.mem a.cursor args ps u env) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨mid,par⟩ := layout.emitted
  have lowerOK : lower prog a.ctx a.cursor (.jmp j args caps wit) = .ok (mid.patch (.jump l)) := by
    rw [lower,target]; dsimp only; rw [par]; rfl
  rw [RawMachine.transition,get,b.expr]
  exact sim_jmp b join saved cc (dest.atScope b.linked) labels layout
    (site.jumpCode (out := u) b par lowerOK label)

theorem runCont {caps wit body}
    (site : VerifiedSite prog a (.contLoop args caps wit))
    (b : ControlAt z prog q r s a (.contLoop args caps wit)) (get : types.get r.funcId = some ft)
    (head : r.loopTarget = some (ps.map Prod.fst,body)) (target : a.ctx.head = some (l,ps))
    (label : a.layout.labels[l]? = some u.code.size)
    (dest : VerifiedSite prog (a.withScope a.ctx u) body)
    (layout : Edge.Layout r s.mem a.cursor args ps u env) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨mid,par⟩ := layout.emitted
  have lowerOK : lower prog a.ctx a.cursor (.contLoop args caps wit) = .ok (mid.patch (.jump l)) := by
    rw [lower,target]; dsimp only; rw [par]; rfl
  rw [RawMachine.transition,get,b.expr]
  exact sim_contLoop b head (dest.atScope b.linked) layout (site.jumpCode (out := u) b par lowerOK label)

theorem testCode {arms c} (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt z prog q r s a (.branch c arms))
    (testOK : test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok u)
    (span : Span a.layout a.src.id (a.cursor.reserve arms.length) u xs) : AtCode q s xs := by
  obtain ⟨_,_,test',armsOK,pfx,_⟩ := site.branch
  rw [testOK] at test'
  cases test'
  exact b.span ((Span.reserve _ _).thenDo span) site.below ((armSuffix armsOK).1.trans pfx)

theorem runExit {cap} (site : VerifiedSite prog a (.exit x cap))
    (b : ControlAt z prog q r s a (.exit x cap)) (get : types.get r.funcId = some ft)
    (word : RawMachine.word r x = some v) (decl : RuntimeDecl q 3 "rt_exit")
    (al : s.sp % ArchId.x86_64.stackAlign = 0) :
    RawMachine.transition prog types mm ext lim choice r = some {r with status := .exited v} ∧
    ∃ t, PhysExec q mm rt s (.exited v t) ∧ SameLog r t := by
  have code := site.terminalCode b (by rw [lower])
    (Span.add a.cursor [.loadPrivateSpill x .rdi,runtime prog 3 "rt_exit"])
  rw [runtime_closed b.sim.program.closed] at code
  refine ⟨?_,sim_exit b word decl al code⟩
  rw [RawMachine.transition,get,b.expr]
  dsimp only [Bind.bind,Option.bind]
  rw [word]; rfl

theorem runTrap {cap} (site : VerifiedSite prog a (.trap cap))
    (b : ControlAt z prog q r s a (.trap cap)) (get : types.get r.funcId = some ft) :
    RawMachine.transition prog types mm ext lim choice r = some {r with status := .trapped} ∧
    PhysExec q mm rt s (.trapped s) ∧ SameLog r s := by
  refine ⟨?_,sim_trap b (site.terminalCode b (by rw [lower]) (Span.emit _ _))⟩
  rw [RawMachine.transition,get,b.expr]; rfl

end VerifiedSite

namespace SeedX86

variable {o b : Out}

/-- Representation agreement for an explicitly tracked SSA domain. A
non-member still has the initial representation. The domain need not be
a prefix of the names, since join continuations are emitted first. -/
structure SSA (ft : RawFuncTypes) (o : Out) (bound : List VReg) : Prop where
  ok : RepsOk o
  size : o.reps.size = ft.vs.size
  known : ∀ x ∈ bound, ∃ ty start, ft.valTy x = some ty ∧ o.rep x = placed start (valRep ty)
  fresh : ∀ x ∉ bound, o.rep x = .int .u64

namespace SSA

variable {names : List VReg} {ty : ValTy PoolRef}

theorem init {f : Func} {idx} (built : RawFuncTypes.build idx f = some ft) :
    SSA ft (initial f) [] := by
  refine ⟨initial_ok _,Array.size_replicate.trans (VerifiedSite.rawSize built).symm,
    (by intro x mem; cases mem),?_⟩
  intro x _
  unfold Out.rep Array.getD initial
  split
  · rename_i h
    exact Array.getElem_replicate (n := f.numVals) (i := x) (v := Rep.int .u64) (h := h)
  · rfl

theorem same (inv : SSA ft o names) (eq : SameSlots o b) : SSA ft b names := by
  refine ⟨⟨?_,?_⟩,by rw [eq.reps,inv.size],?_,?_⟩
  · rw [eq.reps,eq.next]; exact inv.ok.dense
  · unfold Out.rep; rw [eq.reps,eq.next]; exact inv.ok.extra
  · unfold Out.rep; rw [eq.reps]; exact inv.known
  · unfold Out.rep; rw [eq.reps]; exact inv.fresh

theorem lt (inv : SSA ft o names) (typed : ft.valTy x = some ty) : x < o.reps.size := by
  rw [inv.size]
  exact (Array.getElem?_eq_some_iff.mp typed).1

theorem bind (inv : SSA ft o names) (typed : ft.valTy d = some ty) :
    SSA ft (o.bind d (valRep ty)) (d::names) := by
  refine ⟨inv.ok.bind _ _,(bind_size _ _ _).trans inv.size,?_,?_⟩
  · intro j hit
    cases Nat.decEq j d with
    | isTrue eq =>
      subst j
      exact ⟨ty,o,typed,bind_rep (inv.lt typed) _⟩
    | isFalse ne =>
      obtain ⟨t,start,h,rep⟩ := inv.known j ((List.mem_cons.mp hit).resolve_left ne)
      exact ⟨t,start,h,(bind_other ne _ _).trans rep⟩
  · intro j miss
    rw [List.mem_cons,not_or] at miss
    exact (bind_other miss.1 _ _).trans (inv.fresh _ miss.2)

theorem ports (inv : SSA ft o names) (typed : ∀ p ∈ ps, ft.valTy p.1 = some p.2) :
    SSA ft (o.ports ps) ((ps.map Prod.fst).reverse ++ names) := by
  induction ps generalizing o names with
  | nil => exact inv
  | cons p ps ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc]
    exact ih (inv.bind (typed _ (.head _))) (fun _ h => typed _ (.tail _ h))

theorem rep (inv : SSA ft o names) (known : x ∈ names) (typed : ft.valTy x = some ty) :
    ∃ start, o.rep x = placed start (valRep ty) := by
  obtain ⟨_,start,h,rep⟩ := inv.known _ known
  rw [typed] at h; cases h
  exact ⟨start,rep⟩

theorem intWidth {w : IntWidth} (inv : SSA ft o names) (known : x ∈ names)
    (typed : ft.valTy x = some (.bits (.int w))) : ft.valTy x = some (.bits (.int (o.width x))) := by
  obtain ⟨_,eq⟩ := inv.rep known typed
  rw [Out.width,eq]
  exact typed

theorem vector {sh : SimdShape} (inv : SSA ft o names) (known : x ∈ names)
    (typed : ft.valTy x = some (.bits (.vec sh))) :
    ∃ n, o.words x = x :: List.range' n (sh.width.byteSize / 8 - 1) ∧
      o.reps.size ≤ n ∧ n + (sh.width.byteSize / 8 - 1) ≤ o.nextSlot := by
  obtain ⟨start,eq⟩ := inv.rep known typed
  refine ⟨start.nextSlot,?_,inv.ok.extra x sh.width start.nextSlot eq⟩
  rw [Out.words,eq]; rfl

theorem unbound (inv : SSA ft o names) (fresh : d ∉ names) (typed : ft.valTy d = some ty) :
    SlotUpdate o o d [d] := by
  apply inv.ok.unchanged (inv.lt typed)
  rw [Out.words,inv.fresh _ fresh]

end SSA
end SeedX86

namespace SeedX86.SameSlots

variable {o : Out} {dir : Direction} {cc : CallConv}

theorem move (m : Moves) (dir : Direction) (x : VReg) :
    SameSlots m.out (moveOne dir m x).out := by
  unfold moveOne
  dsimp only
  cases m.out.rep x with
  | erased => exact ⟨rfl,rfl⟩
  | sse w => cases m.vec <;> cases dir.reading <;> exact ⟨rfl,rfl⟩
  | vec w n =>
    cases m.vec with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs =>
      cases dir.reading with
      | false =>
        have h := stage m.out x 0 true .r10
        exact ⟨h.reps,h.next⟩
      | true =>
        have h := stage (m.out.emit (.storeVec w .rsp 0 r)) x 0 false .r10
        exact ⟨h.reps,h.next⟩
  | _ => cases m.gp <;> exact ⟨rfl,rfl⟩

theorem marshal (ok : SeedX86.marshal o dir cc args = .ok u) : SameSlots o u := by
  have moves (m : Moves) (as : List VReg) : SameSlots m.out (as.foldl (moveOne dir) m).out := by
    induction as generalizing m with
    | nil => exact ⟨rfl,rfl⟩
    | cons x _ ih => exact (move m dir x).trans (ih _)
  have stack (o : Out) (es : List (VReg × Nat)) :
      SameSlots o (es.foldl (ABI.stackEmit dir) o) := by
    induction es generalizing o with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ ih =>
      rw [List.foldl_cons]
      refine SameSlots.trans ?_ (ih _)
      cases dir <;> cases e <;> exact ⟨rfl,rfl⟩
  let m := args.foldl (moveOne dir) (ABI.banks o dir cc)
  have regs : SameSlots o m.out := moves (ABI.banks o dir cc) args
  have full := regs.trans (stack m.out m.stack)
  cases dir with
  | entry | call => cases ok; exact ⟨full.reps,full.next⟩
  | tail =>
    change (if m.bytes > o.incomingBytes then Except.error "tail call grows incoming stack area"
      else Except.ok (m.stack.foldl (ABI.stackEmit .tail) m.out)) = .ok u at ok
    split at ok
    · cases ok
    · cases ok; exact full
  | receive | send =>
    change (if m.stack.isEmpty then Except.ok m.out
      else Except.error "return exceeds ABI register banks") = .ok u at ok
    split at ok
    · cases ok; exact regs
    · cases ok

end SeedX86.SameSlots

theorem SeedX86.Compiled.ssa {idx f final}
    (c : Compiled prog f fn out final) (built : RawFuncTypes.build idx f = some ft)
    (params : ∀ p ∈ f.paramVals, ft.valTy p.1 = some p.2) :
    SSA ft out (f.paramVals.map Prod.fst).reverse := by
  have patch : SameSlots (initial f) ((initial f).patch .enter) := ⟨rfl,rfl⟩
  have inv := (((SSA.init built).same patch).ports params).same (SameSlots.marshal c.entry)
  rw [List.append_nil] at inv
  exact inv

namespace VerifiedSite
open ABI

variable {types : RawProgTypes} {ext : RawExternOracle} {fid : FuncId} {target : CallTarget}
  {callee : Callee} {argv vs : List RawVal} {endState : PhysState} {ys : List PhysInstr}

theorem runCall {caps outs sub fresh rip entrySite start finishState tailOp}
    (site : VerifiedSite prog a (.call target args caps ds outs sub fresh next))
    (b : ControlAt z prog q r s a (.call target args caps ds outs sub fresh next))
    (get : types.get r.funcId = some ft) (budget : r.stackUsed+rawCallFrameOverhead .w64 ≤ lim)
    (vals : RawMachine.values r args = some vs)
    (res : resolve prog a.cursor target args false = .ok callee)
    (send : Transfer r.heap s (marshalCode a.layout a.cursor .call callee.cc callee.args) t)
    (saved : t.mem.privateSpills = s.mem.privateSpills)
    (jump : Target (suspend r ds next) t vs target fid argv callee.setup endState callee.jump tailOp)
    (room : CallRoom r.heap endState rip)
    (entry : Entry prog q r.heap fid argv (called endState fid rip) entrySite start finishState ys) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨_,_,_,resolved,mar,inv,_,size,code⟩ := site.callCode b
  rw [res] at resolved; cases resolved
  rw [RawMachine.transition,get,b.expr]
  exact sim_call b budget vals res mar inv send saved jump size code room entry

theorem runTail {caps sub wit entrySite start finishState left callOp}
    (site : VerifiedSite prog a (.tailCall target args caps sub wit))
    (b : ControlAt z prog q r s a (.tailCall target args caps sub wit))
    (get : types.get r.funcId = some ft) (empty : r.hwStack = [])
    (vals : RawMachine.values r args = some vs)
    (res : resolve prog a.cursor target args true = .ok callee)
    (send : Transfer r.heap s (marshalCode a.layout a.cursor .tail callee.cc callee.args) t)
    (saved : t.mem.privateSpills = s.mem.privateSpills)
    (jump : Target r t vs target fid argv callee.setup endState callOp callee.jump)
    (space : endState.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some left)
    (entry : Entry prog q r.heap fid argv (jumped left.advance fid) entrySite start finishState ys) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨_,_,resolved,mar,code⟩ := site.tailCode b
  rw [res] at resolved; cases resolved
  rw [RawMachine.transition,get,b.expr]
  exact sim_tailCall b empty vals res mar send saved jump code space entry

theorem runReturn {caps wit f fs c cs} (site : VerifiedSite prog a (.ret args caps wit))
    (b : ControlAt z prog q r s a (.ret args caps wit)) (get : types.get r.funcId = some ft)
    (empty : r.hwStack = []) (raw : r.callStack = f::fs)
    (send : Send a r s t endState args vs (marshalCode a.layout a.cursor .send a.ctx.cc args))
    (stack : s.callers = c::cs) (base : endState.sp = c.sp) (bound : c.sp+8 < 2^64)
    (recv : Returned r.heap (restore endState c cs) a.ctx.cc vs →
      ResumeLayout prog q r.heap f c (restore endState c cs) vs) :
    Edge.Result z prog q mm rt s (RawMachine.transition prog types mm ext lim choice r) := by
  obtain ⟨_,_,code⟩ := site.retCode b
  rw [RawMachine.transition,get,b.expr,b.sim.program.width]
  exact sim_ret b empty raw send code stack base bound recv

theorem runMainReturn {caps wit} (site : VerifiedSite prog a (.ret args caps wit))
    (b : ControlAt z prog q r s a (.ret args caps wit)) (get : types.get r.funcId = some ft)
    (empty : r.hwStack = []) (main : r.callStack = [])
    (send : Send a r s t endState args vs (marshalCode a.layout a.cursor .send a.ctx.cc args)) :
    RawMachine.transition prog types mm ext lim choice r = some {r with status := .halted vs} ∧
    PhysExec q mm rt s (.halted endState) ∧ SameLog r endState ∧ Returned r.heap endState a.ctx.cc vs := by
  obtain ⟨_,_,code⟩ := site.retCode b
  obtain ⟨eq,run⟩ := sim_ret_main (mm := mm) (rt := rt) b empty main send code
  refine ⟨?_,run⟩
  rw [RawMachine.transition,get,b.expr,b.sim.program.width]
  rw [b.expr] at eq
  exact eq

end VerifiedSite

/-- A nullary main has no parameter typing obligations. Both the verifier
replay and the executable image select the same function at this site. -/
theorem seedX86_main_site {types : RawProgTypes} {f : Func}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (built : RawProgTypes.build prog = some types) (get : prog.lookupFunc? r.funcId = some f)
    (empty : f.paramVals = []) (expr : r.expr = f.body) :
    SeedProgram prog q ∧ ∃ a ft, EntrySite prog q r a ∧ VerifiedSite prog a r.expr ∧
      types.get r.funcId = some ft ∧ SSA ft a.cursor [] := by
  have program : SeedProgram prog q := ⟨verified,solo,closed,lowered⟩
  obtain ⟨_,ft,_,found,typed⟩ := VerifiedSite.rawLookup built get
  obtain ⟨a,entry,site,c⟩ := program.entrySite get empty expr
  have inv := c.ssa typed (by rw [empty]; intro _ hit; cases hit)
  rw [empty] at inv
  exact ⟨program,a,ft,entry,site,found,inv⟩

end LambekBackend

namespace LambekBackend
open LambekSpec SeedX86

variable {prog : Prog} {q : PhysProg} {types : RawProgTypes} {ft : RawFuncTypes}
  {mm : RawMmioOracle} {rt : SoloRuntimeContract} {lim : Nat} {choice : RawChoice}
  {r y : RawState} {s t : PhysState} {a : SeedSite} {e : Expr} {o : RawOutcome}

/-- Observation at a terminal boundary. Halt additionally exposes the ABI
image of the raw result tuple, including pointer and vector results. -/
inductive SeedOutcome (heap : RawHeap) : RawOutcome → PhysOutcome → Prop where
  | halted {vs io log s cc} : ABI.Returned heap s cc vs →
      s.traceRev.reverse.filterMap PhysEvent.io? = io →
      s.traceRev.reverse.filterMap PhysEvent.mmio? = log →
      SeedOutcome heap (.halted vs io log) (.halted s)
  | trapped {io log s} : s.traceRev.reverse.filterMap PhysEvent.io? = io →
      s.traceRev.reverse.filterMap PhysEvent.mmio? = log →
      SeedOutcome heap (.trapped io log) (.trapped s)
  | exited {code io log s} : s.traceRev.reverse.filterMap PhysEvent.io? = io →
      s.traceRev.reverse.filterMap PhysEvent.mmio? = log →
      SeedOutcome heap (.exited code io log) (.exited code s)

inductive SeedBoundary (z : StackRegion) (prog : Prog) (q : PhysProg) (y : RawState) :
    PhysOutcome → Prop where
  | running {t : PhysState} : SeedSim z prog q y t → SeedBoundary z prog q y (.running t)
  | done {o : RawOutcome} {out} : y.outcome? = some o → SeedOutcome y.heap o out →
      SeedBoundary z prog q y out

namespace VerifiedSite

def Progress (prog : Prog) (q : PhysProg) (mm : RawMmioOracle) (rt : SoloRuntimeContract)
    (s : PhysState) (raw : Option RawState) :=
  ∃ y out, raw = some y ∧ PhysExec q mm rt s out ∧ SeedBoundary rt.zone prog q y out

theorem progress {raw : Option RawState} (run : Edge.Result rt.zone prog q mm rt s raw) :
    Progress prog q mm rt s raw := by
  obtain ⟨y,eq,t,steps,sim⟩ := run
  exact ⟨y,_,eq,steps,.running sim⟩

theorem callRoom {target args caps ds outs sub fresh next} (hw : prog.wordWidth = .w64)
    (budget : SufficientBudget prog noRawExtern lim choice r s a rt.zone)
    (expr : r.expr = .call target args caps ds outs sub fresh next) :
    r.stackUsed + rawCallFrameOverhead .w64 ≤ lim := by
  obtain ⟨_,_,_,_,call,live,_⟩ := budget.call _ _ _ _ _ _ _ _ expr
  apply Nat.le_of_not_gt
  intro over
  unfold RawMachine.call at call
  dsimp only at call
  rw [hw,ite_eq_left over] at call
  cases call
  cases live

end VerifiedSite

/-- Body of a verified function at the current emitter cursor. -/
structure VerifiedSeedSim (z : StackRegion) (prog : Prog) (q : PhysProg)
    (types : RawProgTypes) (r : RawState) (s : PhysState) (a : SeedSite) (ft : RawFuncTypes) : Prop where
  control : ControlAt z prog q r s a r.expr
  site : VerifiedSite prog a r.expr
  built : RawProgTypes.build prog = some types
  get : types.get r.funcId = some ft

def seedStart (r : RawState) (m : PhysMem) (rsp : UInt64) : PhysState :=
  { pc := (r.funcId,0), mem := m, gprs := { rsp } }

theorem initFrames {code start} (init : initRawState prog [] code start = some r) :
    ∃ f, prog.lookupFunc? r.funcId = some f ∧ f.paramVals = [] ∧ r.expr = f.body ∧
      r.regs = .empty ∧ r.joins = .empty ∧ r.loopTarget = none ∧ r.hwStack = [] ∧ r.callStack = [] := by
  unfold initRawState at init
  dsimp only [guard,bind,Option.bind,pure,Pure.pure] at init
  split at init
  · cases init
  · split at init
    · cases init
    · rename_i f get
      dsimp only at init
      split at init
      · cases init
      · dsimp only at init
        cases hp : f.paramVals with
        | cons => rw [hp] at init; cases init
        | nil =>
          rw [hp] at init
          cases init
          have id : f.id = prog.main :=
            Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == prog.main) get)
          exact ⟨f,show prog.lookupFunc? f.id = some f by rw [id,get],hp,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem seedX86_enter {code start m rsp}
    (program : SeedProgram prog q) (built : RawProgTypes.build prog = some types)
    (init : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (room : ∀ a, EntrySite prog q r a → EntryBudget rt.zone (seedStart r m rsp) a.fn) :
    ∃ t a ft, PhysExec q mm rt (seedStart r m rsp) (.running t) ∧
      VerifiedSeedSim rt.zone prog q types r t a ft ∧ SSA ft a.cursor [] := by
  have sim := seedSim_init program init addresses image rsp
  obtain ⟨f,get,empty,expr,regs,joins,head,cells,stack⟩ := initFrames init
  obtain ⟨_,a,ft,entry,site,found,ssa⟩ := seedX86_main_site program.verified program.solo
    program.closed program.lowered built get empty expr
  obtain ⟨t,run,rel,pos⟩ := sim_entry (mm := mm) (rt := rt) sim entry rfl regs joins cells head
    stack rfl initial (room _ entry)
  refine ⟨t,a,ft,run,⟨⟨rel,rfl,entry.linked,by rw [entry.cursor,pos],entry.body,?_,?_,?_⟩,
    site,built,found⟩,ssa⟩
  · rw [head,joins]
    refine ⟨entry.head,?_⟩
    intro j vs e hit
    rw [SortedMap.find?_empty] at hit
    contradiction
  · rw [regs]
    intro x v hit
    rw [SortedMap.find?_empty] at hit
    contradiction
  · rw [cells]
    exact fun _ _ h => nomatch h

namespace VerifiedSite
open Branch

variable {arms : List Expr} {c : NarrowCond} {k : Nat} {xs : List PhysInstr}
  {P : Out → Prop} {u : Out}

def targets (a : SeedSite) (k : Nat) := a.layout.target a.src.id (a.cursor.labels.size+k)

theorem projectSpan (o : Out) (x : VReg) (fs : List Projection) :
    Span a.layout a.src.id o (fs.foldl (fun u ((d,one),f) => project u x d one f) o)
      (projects x fs) := by
  induction fs generalizing o with
  | nil => exact Span.empty rfl rfl
  | cons p fs ih =>
    obtain ⟨⟨d,one⟩,f⟩ := p
    exact (Span.bind o d (.ptr (layoutTy f.ty))).thenDo ((Span.bind _ one .erased).thenDo
      ((Span.add _ (fieldCode x d f.off)).thenDo (ih _)))

/-- Each pair in the unpacking zip occupies one physical word. -/
inductive WordPairs : Out → List VReg → List VReg → List (ValTy PackPool) → Prop where
  | nil {o src} : WordPairs o src [] []
  | cons {o : Out} {x d ty src ds ts} : o.words x = [x] →
      (o.bind d (valRep ty)).words d = [d] →
      WordPairs (o.alias x d (valRep ty)) src ds ts →
      WordPairs o (x::src) (d::ds) (ty::ts)

theorem WordPairs.span {o src ds ts} (pairs : WordPairs o src ds ts) (zs : List VReg) :
    let t := (src.zip (ds.zip ts)).foldl (fun u (x,d,ty) => u.alias x d (valRep ty)) o
    Span a.layout a.src.id o (zs.foldl (fun u z => u.bind z .erased) t)
      (copies (src.take ds.length) ds) := by
  induction pairs with
  | @nil o src =>
    have zero (t : Out) : Span a.layout a.src.id t (zs.foldl (fun u z => u.bind z .erased) t) [] := by
      induction zs generalizing t with
      | nil => exact Span.empty rfl rfl
      | cons z zs ih => exact (Span.bind t z .erased).thenDo (ih _)
    cases src <;> exact zero o
  | @cons o x d ty src ds ts hx hd _ ih =>
    have alias : Span a.layout a.src.id o (o.alias x d (valRep ty)) (copyCode x d) := by
      rw [Out.alias,hx]
      dsimp only
      rw [hd]
      exact (Span.bind o d (valRep ty)).thenDo (Span.add _ _)
    exact alias.thenDo ih

def ArmCode (prog : Prog) (o : Out) (k : Nat) (xs : List PhysInstr) : NarrowCond → Prop
  | .brMatch tid x _ _ (.pool arms) => ∃ cl ar ds, prog.schema.lookup? tid = some cl ∧
      cl.arms[k]? = some ar ∧ arms[k]? = some ds ∧ xs = projects x (ds.zip ar.fields)
  | .brOpenPack pid _ _ _ src _ specs => ∃ pd spec arm, prog.packs.lookup? pid = some pd ∧
      specs[k]? = some spec ∧ pd.arms[k]? = some arm ∧
      WordPairs o src spec.valDsts arm.valTypes ∧ xs = copies (src.take spec.valDsts.length) spec.valDsts
  | .brLtIdx x y len _ _ pre _ post rem =>
    let ij := if k == 2 then (y,x) else (x,y)
    xs = idxArm ij.1 ij.2 len pre post rem (k != 1)
  | _ => xs = []

theorem armCodeSpan {o : Out} (entry : armEntry prog o c k = .ok u)
    (code : ArmCode prog o k xs c) : Span a.layout a.src.id o u xs := by
  cases c with
  | brMatch tid x one cap specs =>
    cases specs with
    | cell =>
      change xs = [] at code
      subst xs
      cases entry
      exact Span.empty rfl rfl
    | pool =>
      obtain ⟨_,ar,ds,get,hit,binders,rfl⟩ := code
      rw [armEntry,layout,get] at entry
      dsimp only [Bind.bind,Except.bind] at entry
      rw [hit] at entry
      dsimp only at entry
      rw [binders] at entry
      dsimp only at entry
      split at entry <;> cases entry
      exact projectSpan _ x (ds.zip ar.fields)
  | brOpenPack =>
    obtain ⟨_,spec,_,get,hit,pick,pairs,rfl⟩ := code
    rw [armEntry,hit] at entry
    dsimp only [pack,Bind.bind,Except.bind] at entry
    rw [get] at entry
    dsimp only at entry
    rw [unpack,pick] at entry
    dsimp only at entry
    split at entry <;> cases entry
    exact pairs.span spec.zeroWitDsts
  | brLtIdx x y len _ _ pre one post rem =>
    rw [ArmCode] at code
    rw [code]
    have start (i j : Nat) (extra : Bool) :
        Span a.layout a.src.id o
          (let t := splitIndex o i len pre one post
           if extra then t.add (diffCode i j rem true) else t)
          (idxArm i j len pre post rem extra) := by
      have hd := (Span.bind (final := a.layout) (fid := a.src.id) o one .erased).thenDo
        ((Span.bind _ pre .len).thenDo ((Span.bind _ post .len).thenDo
          ((Span.add _ (copyCode i pre)).thenDo (Span.add _ (diffCode i len post true)))))
      rw [idxArm,← List.append_assoc]
      cases extra with
      | false => exact hd
      | true => exact hd.thenDo (Span.add _ _)
    rw [armEntry] at entry
    generalize (if k == 2 then (y,x) else (x,y)) = ij at entry ⊢
    obtain ⟨i,j⟩ := ij
    dsimp only at entry ⊢
    unfold bne
    generalize (k == 1) = omitRem at entry ⊢
    cases omitRem <;> cases entry
    · exact start i j true
    · exact start i j false
  | _ =>
    change xs = [] at code
    subst xs
    dsimp only [armEntry] at entry
    cases entry
    exact Span.empty rfl rfl

/-- Restrict a slot calculation to the marked cursor of the chosen arm,
pinned to the actual compiler cursors produced by `test` and `lowerArms`. -/
def ArmData (prog : Prog) (a : SeedSite) (arms : List Expr) (c : NarrowCond)
    (k : Nat) (xs : List PhysInstr) (P : Out → Prop) :=
  (∃ e, listGet arms k = some e) ∧
  ∀ o pre u : Out,
    test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok o →
    armCursor prog a.ctx o c a.cursor.labels.size 0 arms k = some (pre, u) →
    Grows (initial a.src) pre →
    a.layout.labels[a.cursor.labels.size+k]? = some pre.code.size →
    armEntry prog pre c k = .ok u → Prefix u a.layout →
    ArmCode prog pre k xs c ∧ P u

theorem selected (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt rt.zone prog q r s a (.branch c arms))
    (data : ArmData prog a arms c k xs P) :
    ∃ u, Arm a prog arms (targets a) k u xs ∧ P u := by
  obtain ⟨⟨e,pick⟩,data⟩ := data
  obtain ⟨o,stop,test,lo,pfx,keep⟩ := site.branch
  have g := Grows.test test
  have room := g.labels
  rw [(reserve_spec _ _).1] at room
  have start := (site.start.trans (Grows.reserve _ _)).trans g
  obtain ⟨pre,u,cur,init,mark,entry,post,body⟩ := pickArm lo start site.start.labels room pfx keep pick
  rw [Nat.zero_add] at entry mark
  obtain ⟨code,h⟩ := data _ _ _ test cur init mark entry post
  have span := armCodeSpan (a := a) entry code
  exact ⟨u,Arm.ofSpan b.linked (body.atScope b.linked) pick mark span
    (init.below (initial_below _)) post,h⟩

def TestSpan (prog : Prog) (a : SeedSite) (arms : List Expr) (c : NarrowCond)
    (xs : List PhysInstr) :=
  ∀ u, test prog (a.cursor.reserve arms.length) a.cursor.labels.size arms.length c = .ok u →
    Span a.layout a.src.id (a.cursor.reserve arms.length) u xs

theorem tested (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt rt.zone prog q r s a (.branch c arms))
    (span : TestSpan prog a arms c xs) : AtCode q s xs := by
  obtain ⟨_,_,test,_⟩ := site.branch
  exact site.testCode b test (span _ test)

theorem featSpan {f d} :
    TestSpan prog a arms (.brHasFeat f d) [.jmp (targets a 1)] := by
  intro u h
  dsimp only [test] at h
  split at h <;> cases h
  exact Span.patch _ (.jump (a.cursor.labels.size+1))

theorem switchSpan {x k} :
    TestSpan prog a arms (.brSwitch x k) (.loadPrivateSpill x .rax :: switchCode (targets a) k) := by
  intro u h
  rw [test] at h
  dsimp only at h
  split at h
  · rename_i len
    have eq := Nat.eq_of_beq_eq_true len
    rw [eq] at h ⊢
    exact (Span.emit _ _).thenDo (Span.dispatch h)
  · cases h

theorem divSpan {o final : Out} {l x stride d fid}
    (h : divideLen o l x stride d = .ok u) :
    Span final fid o u (divCode (fun j => final.target fid (l+j)) x stride d) := by
  unfold divideLen at h
  split at h
  · cases h
  · cases h
    exact (Span.bind o d .len).thenDo ((Span.add _ [.loadPrivateSpill x .rax,
      .movImm .rcx (UInt64.ofNat stride),.divNz true false .rdx .rax .rcx,.cmpImm .rdx 0]).thenDo
      ((Span.patch _ (.cond .ne (l+1))).thenDo ((Span.add _ [.divNz false false .rax .rax .rcx,
        .storePrivateSpill d .rax]).thenDo (Span.patch _ (.jump l)))))

theorem alignSpan {o final : Out} {x al fid} (h : alignment o x al = .ok u) :
    Span final fid o u (alignCode x al) := by
  unfold alignment at h
  split at h <;> cases h
  exact Span.add _ _

theorem takeSpan {x k mid one tail} :
    TestSpan prog a arms (.brTakeBytes x k mid one tail) (takeCode (targets a) x k tail) := by
  intro u h
  dsimp only [test] at h
  split at h
  · dsimp only [binaryTest] at h
    let l := a.cursor.labels.size
    have hd := (Span.bind (final := a.layout) (fid := a.src.id)
      (a.cursor.reserve arms.length) one .erased).thenDo (Span.bind _ tail .len)
    rw [takeCode]
    split at h
    · rename_i big
      rw [ite_eq_left big]
      cases h
      exact hd.thenDo (Span.patch _ (.jump (l+1)))
    · rename_i small
      rw [ite_eq_right small]
      cases h
      exact hd.thenDo ((Span.add _ (.loadPrivateSpill x .rax :: takeCompare k)).thenDo
        ((Span.patch _ (.cond .lt (l+1))).thenDo
          ((Span.add _ (takeSubtract k tail)).thenDo (Span.patch _ (.jump l)))))
  · cases h

theorem allocSpan {x y minA cell lo hi len ptr proof mem base} (closed : prog.externs = []) :
    TestSpan prog a arms (.brAllocCell x y minA cell lo hi len ptr proof mem base)
      (allocCode (targets a) x y minA ptr len) := by
  intro u h
  dsimp only [test] at h
  split at h
  · dsimp only [binaryTest] at h
    let l := a.cursor.labels.size
    have hd := (Span.bind (final := a.layout) (fid := a.src.id)
      (a.cursor.reserve arms.length) proof .erased).thenDo
      ((Span.bind _ ptr (.ptr bytesTy)).thenDo (Span.bind _ len .len))
    rw [allocCode]
    split at h
    · rename_i big
      rw [ite_eq_left big]
      cases h
      exact hd.thenDo (Span.patch _ (.jump (l+1)))
    · rename_i small
      rw [ite_eq_right small]
      rw [runtime_closed closed] at h
      cases h
      exact hd.thenDo ((Span.add _ [.loadPrivateSpill x .rdi,.loadPrivateSpill y .rsi,
        .movImm .rdx (UInt64.ofNat minA),.cmpReg .rsi .rdx]).thenDo
        ((Span.patch _ (.cond .lt (l+1))).thenDo ((Span.add _ [.callExtern 0 "rt_alloc_aligned",
          .cmpImm .rax 0]).thenDo ((Span.patch _ (.cond .eq (l+1))).thenDo
          ((Span.emit _ (.storePrivateSpill ptr .rax)).thenDo
            ((Span.add _ (copyCode x len)).thenDo (Span.patch _ (.jump l))))))))
  · cases h

theorem nzSpan {x d} :
    TestSpan prog a arms (.brNz x d)
      (nzCode (targets a) x (match a.cursor.rep x with | .len => none | _ => some d)) := by
  intro u h
  dsimp only [test] at h
  split at h
  · rw [binaryTest] at h
    change (match a.cursor.rep x with
      | .len => _
      | _ => _) = _ at h
    generalize a.cursor.rep x = rep at h ⊢
    cases rep <;> cases h
    all_goals first
      | exact (Span.add _ [.loadPrivateSpill x .rax,.storePrivateSpill d .rax,.cmpImm .rax 0]).thenDo
          (Span.selectTwo (l := a.cursor.labels.size) (cc := .ne))
      | exact (Span.bind _ d .erased).thenDo ((Span.add _ [.loadPrivateSpill x .rax,.cmpImm .rax 0]).thenDo
          (Span.selectTwo (l := a.cursor.labels.size) (cc := .ne)))
  · cases h

theorem castSpan {ty x y d len al stride}
    (size : ty.byteSize? .w64 prog.schema = some stride) (alignmentOK : ty.align? .w64 prog.schema = some al)
    (shape : a.cursor.words x = [x]) (bound : d < a.cursor.reps.size) :
    TestSpan prog a arms (.brPoolCastPod ty x y d len)
      (castCode (targets a) x y d len al stride) := by
  intro u h
  dsimp only [test] at h
  split at h
  · rw [binaryTest,alignmentOK] at h
    dsimp only at h
    rw [size] at h
    dsimp only [Bind.bind,Except.bind] at h
    unfold castCode
    dsimp only
    split at h
    · rename_i one
      rw [ite_eq_left one]
      let t := a.cursor.reserve arms.length
      have dest : (t.bind d (.ptr (layoutTy ty))).words d = [d] := by
        rw [Out.words,bind_rep (show d < t.reps.size from bound)]; rfl
      rw [Out.alias,show t.words x = [x] from shape] at h
      dsimp only at h
      rw [dest] at h
      exact (Span.bind _ d (.ptr (layoutTy ty))).thenDo ((Span.add _ (copyCode x d)).thenDo (divSpan h))
    rename_i large
    rw [ite_eq_right large]
    split at h
    · cases h
    · rename_i mid align
      have same : SameSlots a.cursor (mid.patch (.cond .ne (a.cursor.labels.size+1))) := by
        unfold alignment at align
        split at align <;> cases align
        exact ⟨rfl,rfl⟩
      let t := mid.patch (.cond .ne (a.cursor.labels.size+1))
      have one : t.words x = [x] := by unfold Out.words Out.rep; rw [same.reps]; exact shape
      have dest : (t.bind d (.ptr (layoutTy ty))).words d = [d] := by
        rw [Out.words,bind_rep (show d < t.reps.size by rw [same.reps]; exact bound)]; rfl
      rw [Out.alias,one] at h
      dsimp only at h
      rw [dest] at h
      exact (alignSpan align).thenDo ((Span.patch _ (.cond .ne (a.cursor.labels.size+1))).thenDo
        ((Span.bind _ d (.ptr (layoutTy ty))).thenDo ((Span.add _ (copyCode x d)).thenDo (divSpan h))))
  · cases h

theorem matchSpan {tid x one cap specs cl n} (get : prog.schema.lookup? tid = some cl)
    (len : arms.length = n+1) :
    TestSpan prog a arms (.brMatch tid x one cap specs) (discCode (targets a) x n cl.disc) := by
  intro u h
  rw [test,matchTest,layout,get] at h
  dsimp only [Bind.bind,Except.bind] at h
  split at h
  · generalize cl.disc = disc at h ⊢
    cases disc with
    | unit =>
      cases h
      exact Span.patch _ (.jump a.cursor.labels.size)
    | tag off w =>
      rw [len] at h ⊢
      exact (Span.add _ [.loadPrivateSpill x .r10,.loadMem w .rax .r10 (Int.ofNat off)]).thenDo
        (Span.dispatch h)
    | nicheZero off =>
      dsimp only at h
      split at h <;> cases h
      exact (Span.add _ [.loadPrivateSpill x .r10,.loadMem .u64 .rax .r10 (Int.ofNat off),
        .cmpImm .rax 0]).thenDo (Span.selectTwo (l := a.cursor.labels.size) (cc := .eq))
  · cases h

theorem packSpan {pid pools pv tag src tok specs pd}
    (get : prog.packs.lookup? pid = some pd) (data : PackTest r (targets a) src tag pd.disc xs k)
    (arity : ∀ x n, pd.disc = .tag → xs = .loadPrivateSpill x .rax :: switchCode (targets a) n →
      arms.length = n+1) :
    TestSpan prog a arms (.brOpenPack pid pools pv tag src tok specs) xs := by
  intro u h
  rw [test] at h
  unfold packTest pack at h
  rw [get] at h
  dsimp only [Bind.bind,Except.bind] at h
  split at h
  · generalize pd.disc = disc at data arity h
    cases data with
    | unit =>
      cases h
      exact Span.patch _ (.jump a.cursor.labels.size)
    | @tag x v n get le bound =>
      dsimp only at h
      rw [arity x n rfl rfl] at h ⊢
      exact (Span.emit _ _).thenDo (Span.dispatch h)
    | zero slot _ | null slot _ _ | ptr slot _ _ _ =>
      dsimp only at h
      split at h
      · rw [atIndex] at slot
        rw [slot] at h
        cases h
        exact (Span.add _ [.loadPrivateSpill _ .rax,.cmpImm .rax 0]).thenDo
          (Span.selectTwo (l := a.cursor.labels.size) (cc := .eq))
      · cases h
  · cases h

def NarrowInputs (prog : Prog) (q : PhysProg) (ft : RawFuncTypes) (r : RawState)
    (a : SeedSite) (arms : List Expr) (c : NarrowCond) : Prop :=
  let arm := ArmData prog a arms c
  let binary := fun (ok : Bool) d slots writes =>
    arm (choose ok) [] fun u => (ok = true → SlotUpdate a.cursor u d slots) ∧
      (ok = false → Retains r.regs a.cursor u writes)
  match c with
  | .brHasFeat f _ => r.caps f = false ∧ arm 1 [] (fun u => Retains r.regs a.cursor u)
  | .brSwitch x k => ∃ v, RawMachine.word r x = some v ∧ k < 2^64 ∧
      arm (min v.toNat k) [] (fun u => Retains r.regs a.cursor u)
  | .brNz x d => ∃ v, RawMachine.word r x = some v ∧
      ((∃ width, ft.valTy x = some (.bits (.int width)) ∧ a.cursor.rep x = .int width ∧
        binary (v.toNat != 0) d [d] [d]) ∨
       (∃ stride lo hi, ft.valTy x = some (.len stride lo hi) ∧ a.cursor.rep x = .len ∧
        binary (v.toNat != 0) d [] []))
  | .brLt x y d => ∃ v w, RawMachine.word r x = some v ∧ RawMachine.word r y = some w ∧
      y ≠ d ∧ binary (decide (v.toNat < w.toNat)) d [d] [d]
  | .brLe x y d => ∃ v w, RawMachine.word r x = some v ∧ RawMachine.word r y = some w ∧
      y ≠ d ∧ binary (decide (v.toNat ≤ w.toNat)) d [d] [d]
  | .brTakeBytes x k _ one tail => ∃ v, RawMachine.word r x = some v ∧
      (k ≤ v.toNat → arm 0 [] (fun u => ∃ start o, Retains r.regs a.cursor start ∧
        SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail])) ∧
      (v.toNat < k → arm 1 [] (fun u => Retains r.regs a.cursor u))
  | .brUnconsLen x _ eq one tail => ∃ v, RawMachine.word r x = some v ∧
      (v.toNat = 0 → arm 0 [] (fun u => ∃ start, Retains r.regs a.cursor start ∧ SlotUpdate start u eq [])) ∧
      (0 < v.toNat → arm 1 [] (fun u => ∃ start o, Retains r.regs a.cursor start ∧ SlotUpdate start o one [] ∧ SlotUpdate o u tail [tail]))
  | .brAdj x len y d => ∃ l i j v block, RawMachine.ptr r x = some (l,i) ∧
      RawMachine.ptr r y = some (l,j) ∧ RawMachine.word r len = some v ∧
      r.heap.getBlock l = some block ∧ block.baseAddr+i+v.toNat < 2^64 ∧ block.baseAddr+j < 2^64 ∧
      binary (i+v.toNat == j) d [] []
  | .brAligned x al d => ∃ n, ∃ k : Nat, RawMachine.addrNat r x = some n ∧ n < 2^64 ∧
      al = 2^k ∧ al < 2^64 ∧ binary (n%al == 0) d [] []
  | .brDivLen x stride d => ∃ v, RawMachine.word r x = some v ∧ 0 < stride ∧ stride < 2^64 ∧
      binary (v.toNat%stride == 0) d [d] []
  | .brPoolCastPod ty x y d len => ∃ al stride, ∃ k : Nat, ∃ n val v,
      ty.byteSize? .w64 prog.schema = some stride ∧ ty.align? .w64 prog.schema = some al ∧
      al = 2^k ∧ al < 2^64 ∧ 0 < stride ∧ stride < 2^64 ∧
      RawMachine.addrNat r x = some n ∧ n < 2^64 ∧ r.regs.find? x = some val ∧
      WordImage r.heap val (UInt64.ofNat n) ∧ RawMachine.word r y = some v ∧ y ≠ d ∧
      a.cursor.words x = [x] ∧ d < a.cursor.reps.size ∧
      (n%al = 0 → v.toNat%stride = 0 → arm 0 [] (fun u =>
        ∃ o, SlotUpdate a.cursor o d [d] ∧ SlotUpdate o u len [len])) ∧
      (n%al ≠ 0 ∨ v.toNat%stride ≠ 0 → arm 1 [] (fun u => Retains r.regs a.cursor u [d]))
  | .brLtIdx x y len _ _ pre one post rem => ∃ v w size, RawMachine.word r x = some v ∧
      RawMachine.word r y = some w ∧ RawMachine.word r len = some size ∧
      v.toNat < size.toNat ∧ w.toNat < size.toNat ∧
      ∀ i j k extra, (i = x ∧ j = y ∧ k = 0 ∧ extra = true) ∨
        (i = x ∧ j = y ∧ k = 1 ∧ extra = false) ∨ (i = y ∧ j = x ∧ k = 2 ∧ extra = true) →
        arm k (idxArm i j len pre post rem extra) (fun u => ∃ start, Retains r.regs a.cursor start ∧
          IndexLayout start u i j len pre one post rem extra)
  | .brAllocCell x y minA _ _ _ len ptr proof .. => ∃ v w,
      RawMachine.word r x = some v ∧ RawMachine.word r y = some w ∧
      (minA < 2^64 → RuntimeDecl q 0 "rt_alloc_aligned") ∧ x ≠ ptr ∧ ptr ≠ len ∧
      arm 0 [] (fun u => ∃ o t, SlotUpdate a.cursor o ptr [ptr] ∧
        SlotUpdate o t len [len] ∧ SlotUpdate t u proof []) ∧
      arm 1 [] (fun u => Retains r.regs a.cursor u)
  | .brMatch tid x _ _ specs => ∃ pools owner lo hi cl l off block bs k n ar fs,
      ft.valTy x = some (.ptr (.data tid pools) owner lo hi) ∧ prog.schema.lookup? tid = some cl ∧
      RawMachine.ptr r x = some (l,off) ∧ r.heap.getBlock l = some block ∧
      r.heap.readBytes l (off+(Verify.discRange .w64 cl.disc 0).1) (Verify.discRange .w64 cl.disc 0).2 = some bs ∧
      bs.length = (Verify.discRange .w64 cl.disc 0).2 ∧ Conc.discArm .w64 cl.disc bs = some k ∧
      k ≤ n ∧ n < 2^64 ∧ listGet cl.arms k = some ar ∧
      arms.length = n+1 ∧
      arm k (projects x fs) (fun u => ∃ start, Retains r.regs a.cursor start ∧
        MatchSlots start u x k ar owner specs fs)
  | .brOpenPack pid _ _ tag src _ specs => ∃ pd spec xs k vs,
      prog.packs.lookup? pid = some pd ∧ PackTest r (targets a) src tag pd.disc xs k ∧
      (∀ x n, pd.disc = .tag → xs = .loadPrivateSpill x .rax :: switchCode (targets a) n →
        arms.length = n+1) ∧ listGet specs k = some spec ∧
      RawMachine.values r (src.take spec.valDsts.length) = some vs ∧
      (∀ a ∈ vs, a ≠ .zeroSlot ∧ ∀ sh lanes, a ≠ .vec sh lanes) ∧
      spec.valDsts.length ≤ src.length ∧ (∀ d ∈ spec.valDsts, d ∉ src.take spec.valDsts.length) ∧
      arm k (copies (src.take spec.valDsts.length) spec.valDsts) (fun u =>
        ∃ start aux, Retains r.regs a.cursor start ∧ WordSlots start spec.valDsts aux ∧ WitnessSlots aux spec.zeroWitDsts u)
  | .brSpawn .. => False

theorem runBranch (site : VerifiedSite prog a (.branch c arms))
    (b : ControlAt rt.zone prog q r s a (.branch c arms))
    (budget : SufficientBudget prog noRawExtern lim choice r s a rt.zone)
    (input : NarrowInputs prog q ft r a arms c) :
    Branch.Result rt.zone prog q mm rt s arms (RawMachine.narrow prog ft choice r c) := by
  let l := a.cursor.labels.size
  cases c with
  | brHasFeat =>
    obtain ⟨off,data⟩ := input
    obtain ⟨_,arm,keep⟩ := site.selected b data
    rw [RawMachine.narrow,off]
    exact Branch.simple (ps := s.mem.privateSpills) b Branch.jump
      (site.tested b featSpan) arm (keep.same b.regs)
  | brSpawn => exact False.elim input
  | brSwitch =>
    obtain ⟨_,get,bound,data⟩ := input
    obtain ⟨_,arm,keep⟩ := site.selected b data
    exact sim_brSwitch b get bound (site.tested b switchSpan) arm (keep.same b.regs)
  | brNz =>
    obtain ⟨_,get,which⟩ := input
    have code := site.tested b nzSpan
    rcases which with ⟨_,ty,rep,data⟩ | ⟨_,_,_,ty,rep,data⟩
    · obtain ⟨_,arm,yes,no⟩ := site.selected b data
      rw [rep] at code
      exact sim_brNz_word b get ty code arm yes no
    · obtain ⟨_,arm,yes,no⟩ := site.selected b data
      rw [rep] at code
      exact sim_brNz_len b get ty code arm yes no
  | brLt x y d | brLe x y d =>
    obtain ⟨_,_,hx,hy,ne,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := site.selected b data
    first
      | refine sim_brLt b hx hy ne (site.tested b ?_) arm yes no
      | refine sim_brLe b hx hy ne (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.add _ [.loadPrivateSpill x .rax,.storePrivateSpill d .rax,
      .loadPrivateSpill y .rcx,.cmpReg .rax .rcx]).thenDo (Span.selectTwo (l := l))
  | brTakeBytes =>
    obtain ⟨_,get,yes,no⟩ := input
    refine sim_brTakeBytes b get (site.tested b takeSpan) ?_ (fun h => site.selected b (no h))
    intro enough
    obtain ⟨_,arm,_,_,slots⟩ := site.selected b (yes enough)
    exact ⟨_,_,_,arm,slots⟩
  | brUnconsLen x _ eq one tail =>
    obtain ⟨_,get,empty,more⟩ := input
    refine sim_brUnconsLen b get (site.tested b ?_) (fun h => site.selected b (empty h)) ?_
    · intro u h
      dsimp only [test] at h
      split at h <;> cases h
      exact (Span.bind _ eq .erased).thenDo ((Span.bind _ one .erased).thenDo
        ((Span.bind _ tail .len).thenDo ((Span.add _ [.loadPrivateSpill x .rax,.cmpImm .rax 0]).thenDo
          ((Span.patch _ (.cond .eq l)).thenDo ((Span.add _
            [.leaDisp .rax .rax (-1),.storePrivateSpill tail .rax]).thenDo (Span.patch _ (.jump (l+1))))))))
    · intro gt
      obtain ⟨_,arm,_,_,slots⟩ := site.selected b (more gt)
      exact ⟨_,_,_,arm,slots⟩
  | brAdj x len y d =>
    obtain ⟨_,_,_,_,_,hx,hy,hn,get,left,right,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := site.selected b data
    refine sim_brAdj b hx hy hn get left right (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.bind _ d .erased).thenDo ((Span.add _ [.loadPrivateSpill x .rax,
      .loadPrivateSpill len .rcx,.alu .add .u64 .rax .rcx,.loadPrivateSpill y .rcx,
      .cmpReg .rax .rcx]).thenDo (Span.selectTwo (l := l) (cc := .eq)))
  | brAligned _ _ d =>
    obtain ⟨_,_,get,small,power,bound,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := site.selected b data
    refine sim_brAligned b get small power bound (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h
    · dsimp only [binaryTest,Bind.bind,Except.bind] at h
      split at h
      · cases h
      · rename_i align
        cases h
        exact (Span.bind _ d .erased).thenDo
          ((alignSpan align).thenDo (Span.selectTwo (l := l) (cc := .eq)))
    · cases h
  | brDivLen =>
    obtain ⟨_,get,pos,bound,data⟩ := input
    obtain ⟨_,arm,yes,no⟩ := site.selected b data
    refine sim_brDivLen b get pos bound (site.tested b ?_) arm yes no
    intro u h
    dsimp only [test] at h
    split at h
    · dsimp only [binaryTest] at h
      exact divSpan h
    · cases h
  | brPoolCastPod =>
    obtain ⟨_,_,_,_,_,_,sz,al,power,bound,pos,fits,get,small,hx,img,hy,ne,shape,lt,yes,no⟩ := input
    refine sim_brPoolCastPod b sz al power bound pos fits get small hx img hy ne
      (site.tested b (castSpan sz al shape lt)) ?_ (fun h => site.selected b (no h))
    intro ha hs
    obtain ⟨_,arm,_,slots⟩ := site.selected b (yes ha hs)
    exact ⟨_,_,arm,slots⟩
  | brLtIdx x y _ _ _ _ _ _ _ =>
    obtain ⟨_,_,_,hx,hy,hn,lx,ly,arms⟩ := input
    refine sim_brLtIdx b hx hy hn lx ly (site.tested b ?_)
      (fun i j k extra h => site.selected b (arms i j k extra h))
    intro u h
    dsimp only [test] at h
    split at h <;> cases h
    exact (Span.add _ [.loadPrivateSpill x .rax,.loadPrivateSpill y .rcx,.cmpReg .rax .rcx]).thenDo
      ((Span.patch _ (.cond .lt l)).thenDo
        ((Span.patch _ (.cond .eq (l+1))).thenDo (Span.patch _ (.jump (l+2)))))
  | brAllocCell =>
    obtain ⟨_,_,hx,hy,decl,ne,diff,yes,no⟩ := input
    obtain ⟨_,arm,_,_,slots⟩ := site.selected b yes
    exact sim_brAllocCell b budget hx hy decl ne diff
      (site.tested b (allocSpan b.sim.program.closed)) ⟨_,_,_,arm,slots⟩ (site.selected b no)
  | brMatch =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ty,schema,ptr,get,bytes,len,pick,le,bound,hit,count,data⟩ := input
    obtain ⟨_,arm,_,keep,slots⟩ := site.selected b data
    exact sim_brMatch b ty schema ptr get bytes len pick le bound hit keep slots (site.tested b (matchSpan schema count)) arm
  | brOpenPack =>
    obtain ⟨_,_,_,_,_,get,test,count,hit,vals,flat,arity,fresh,data⟩ := input
    obtain ⟨_,arm,_,_,keep,slots,zero⟩ := site.selected b data
    exact sim_brOpenPack b get test (site.tested b (packSpan get test count)) hit vals
      flat arity fresh keep slots zero arm

end VerifiedSite

namespace VerifiedSite
open ABI

variable {args : List VReg} {ps : ValPorts} {out dst u : Out} {m : PhysMem}

/-- Facts about the two SSA domains on an edge. In particular a loop
back-edge can forget names local to the loop body. -/
def Ports (r : RawState) (out : Out) (args : List VReg) (ps : ValPorts) (dst : Out) :=
  Edge.Shapes out args ps ∧ (Edge.dest out ps).Nodup ∧
  (∀ j ∈ ps.map Prod.fst, j < out.reps.size) ∧
  (∀ j val, r.regs.find? j = some val → j ∉ ps.map Prod.fst →
    ∀ i ∈ out.words j, i ∉ Edge.dest out ps) ∧
  ∃ vs env, RawMachine.values r args = some vs ∧
    RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some env ∧
    ∀ j val, env.find? j = some val → dst.words j = out.words j ∧ j < dst.reps.size

theorem Ports.layout (data : Ports r out args ps dst) (ok : RepsOk out) (target : RepsOk dst)
    (regs : SeedRegs r.heap r.regs m out) (emit : parallel out args ps = .ok u) :
    ∃ env, Edge.Layout r m out args ps dst env := by
  obtain ⟨shape,nd,dense,away,_,env,read,write,same⟩ := data
  exact ⟨env,Edge.Layout.ofShapes ok regs emit shape read write nd dense
    (fun j v hit => (same j v hit).1) (fun j v hit => target.bound (same j v hit).2) away⟩

theorem loopPorts {caps wit outs noms body}
    (site : VerifiedSite prog a (.loop args caps wit ps outs noms body))
    (b : ControlAt rt.zone prog q r s a (.loop args caps wit ps outs noms body))
    (fresh : ∀ x val, r.regs.find? x = some val → x ∉ ps.map Prod.fst)
    (data : let base := (a.cursor.reserve 1).ports ps
            ∀ t, parallel base args ps = .ok t → Ports r base args ps (t.mark a.cursor.labels.size)) :
    let base := (a.cursor.reserve 1).ports ps
    ∀ t, parallel base args ps = .ok t →
      ∃ env, Edge.Layout r s.mem base args ps (t.mark a.cursor.labels.size) env := by
  intro base t par
  have grow := (Grows.reserve a.cursor 1).trans (Grows.ports _ ps)
  have ok := grow.reps site.reps
  have keep : Branch.Retains r.regs a.cursor base :=
    ⟨fun x v hit => ports_words (a.cursor.reserve 1) (fresh x v hit),grow.next,
     fun _ _ _ _ _ => List.not_mem_nil⟩
  have last := (Grows.parallel par).reps ok
  have dst : RepsOk (t.mark a.cursor.labels.size) := ⟨last.dense,last.extra⟩
  exact (data t par).layout ok dst (keep.same b.regs) par

/-- The caller supplies the argument images and storage for the prologue.
The compiled function determines both the code and the body cursor. -/
def Incoming (prog : Prog) (h : RawHeap) (fid : FuncId) (argv : List RawVal) (s : PhysState) :=
  ∃ f, prog.lookupFunc? fid = some f ∧
  ∀ fn o final, Compiled prog f fn o final →
    (16 < fn.maxAlign → PushRoom h s) ∧ ∃ t u,
    s.advance.enterFrame fn.frameBytes fn.maxAlign = some t ∧
    Transfer h t (marshalCode final (((initial f).patch .enter).ports f.paramVals)
      .entry f.cc (f.paramVals.map Prod.fst)) u ∧ Bindings h u.mem o (f.paramVals.map Prod.fst) argv

theorem Incoming.entry {h fid argv} (data : Incoming prog h fid argv s) (program : SeedProgram prog q) :
    ∃ a t u xs, Entry prog q h fid argv s a t u xs := by
  obtain ⟨f,get,data⟩ := data
  obtain ⟨fn,find,funOK⟩ := program.lookup get
  obtain ⟨o,final,compiled⟩ := function_layout funOK
  obtain ⟨room,t,u,space,moves,params⟩ := data _ _ _ compiled
  let a : SeedSite := ⟨f,fn,{cc := f.cc},o,final⟩
  have id : f.id = fid := Nat.eq_of_beq_eq_true (List.find?_some (p := fun g : Func => g.id == fid) get)
  have link : a.linked prog q fid := ⟨get,id,find,funOK,compiled.done,rfl⟩
  have site : VerifiedSite prog a f.body :=
    ⟨compiled.start,final,compiled.body,Prefix.refl _,fun _ _ _ => rfl⟩
  have span := entrySpan compiled.done compiled.entry
  have code := (span.located (initial_below _) (Grows.lower compiled.body).codePrefix).codeAt compiled.done
  have size := span.size
  rw [List.length_cons,show (initial f).code.size = 0 from rfl,Nat.zero_add] at size
  refine ⟨a,t,u,_,link,code,?_,site.here link,rfl,room,space,moves,params⟩
  rw [Nat.add_comm 1]
  exact size

def CallInputs (prog : Prog) (r : RawState) (s : PhysState) (a : SeedSite)
    (target : CallTarget) (args ds : List VReg) (next : Expr) :=
  ∀ callee, resolve prog a.cursor target args false = .ok callee →
    ∃ vs t fid argv u tailOp rip, RawMachine.values r args = some vs ∧
      Transfer r.heap s (marshalCode a.layout a.cursor .call callee.cc callee.args) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧
      Target (suspend r ds next) t vs target fid argv callee.setup u callee.jump tailOp ∧
      CallRoom r.heap u rip ∧ Incoming prog r.heap fid argv (called u fid rip)

def TailInputs (prog : Prog) (r : RawState) (s : PhysState) (a : SeedSite)
    (target : CallTarget) (args : List VReg) :=
  r.hwStack = [] ∧ ∀ callee, resolve prog a.cursor target args true = .ok callee →
    ∃ vs t fid argv u callOp left, RawMachine.values r args = some vs ∧
      Transfer r.heap s (marshalCode a.layout a.cursor .tail callee.cc callee.args) t ∧
      t.mem.privateSpills = s.mem.privateSpills ∧
      Target r t vs target fid argv callee.setup u callOp callee.jump ∧
      u.advance.leaveFrame a.fn.frameBytes a.fn.maxAlign = some left ∧
      Incoming prog r.heap fid argv (jumped left.advance fid)

def ReturnInputs (prog : Prog) (q : PhysProg) (r : RawState) (s : PhysState)
    (a : SeedSite) (args : List VReg) :=
  r.hwStack = [] ∧ ∃ t u vs,
    Send a r s t u args vs (marshalCode a.layout a.cursor .send a.ctx.cc args) ∧
    ∀ f fs c cs, r.callStack = f::fs → s.callers = c::cs → SeedCaller prog q r.heap s.mem f c →
      u.sp = c.sp ∧ c.sp+8 < 2^64 ∧
      (Returned r.heap (restore u c cs) a.ctx.cc vs →
        ResumeLayout prog q r.heap f c (restore u c cs) vs)

theorem returns {caps wit}
    (site : VerifiedSite prog a (.ret args caps wit))
    (b : ControlAt rt.zone prog q r s a (.ret args caps wit)) (get : types.get r.funcId = some ft)
    (input : ReturnInputs prog q r s a args) :
    Progress prog q mm rt s (RawMachine.transition prog types mm noRawExtern lim choice r) := by
  obtain ⟨empty,_,_,vs,send,recv⟩ := input
  cases raw : r.callStack with
  | nil =>
    obtain ⟨eq,run,logs,res⟩ := site.runMainReturn (mm := mm) (rt := rt) (lim := lim)
      (choice := choice) (ext := noRawExtern) b get empty raw send
    exact ⟨_,_,eq,run,.done rfl (.halted res logs.1 logs.2)⟩
  | cons f fs =>
    have stack := b.sim.stack
    rw [raw] at stack
    cases callers : s.callers with
    | nil => rw [callers] at stack; cases stack
    | cons c cs =>
      rw [callers] at stack
      cases stack with
      | cons frame _ =>
        obtain ⟨base,bound,resume⟩ := recv _ _ _ _ raw callers frame
        exact progress (site.runReturn b get empty raw send callers base bound resume)

end VerifiedSite

namespace VerifiedSite

/-- Per-expression operand, liveness and ABI invariants. These are local
facts about the two states and the cursor, independent of the MMIO oracle.
No case asserts a simulation or quantifies over executions. -/
def SiteInputs (prog : Prog) (q : PhysProg) (ft : RawFuncTypes) (lim : Nat) (choice : RawChoice)
    (z : StackRegion) (r : RawState) (s : PhysState) (a : SeedSite) : Expr → Prop
  | .step i _ => Inputs prog q ft lim choice noRawExtern z r s a i
  | .call target args _ ds _ _ _ next => CallInputs prog r s a target args ds next
  | .threadJoin .. => False
  | .jp j ps .. => (∀ x val, r.regs.find? x = some val → x ∉ ps.map Prod.fst) ∧
      a.headOk prog {a.ctx with joins := (j,a.cursor.labels.size,ps)::a.ctx.joins} r.loopTarget
  | .loop args _ _ ps .. => (∀ x val, r.regs.find? x = some val → x ∉ ps.map Prod.fst) ∧
      let base := (a.cursor.reserve 1).ports ps
      ∀ t, parallel base args ps = .ok t → Ports r base args ps (t.mark a.cursor.labels.size)
  | .branch c arms => NarrowInputs prog q ft r a arms c
  | .jmp j args .. => ∃ ps body head l ctx u,
      r.joins.find? j = some (ps.map Prod.fst,body) ∧ r.joinLoops.find? j = some head ∧
      a.ctx.joins.lookup j = some (l,ps) ∧ ctx.cc = a.ctx.cc ∧
      a.layout.labels[l]? = some u.code.size ∧ VerifiedSite prog (a.withScope ctx u) body ∧
      (a.withScope ctx u).labels prog r.joins r.joinLoops head ∧ Ports r a.cursor args ps u
  | .contLoop args .. => ∃ ps body l u,
      r.loopTarget = some (ps.map Prod.fst,body) ∧ a.ctx.head = some (l,ps) ∧
      a.layout.labels[l]? = some u.code.size ∧ VerifiedSite prog (a.withScope a.ctx u) body ∧
      Ports r a.cursor args ps u
  | .tailCall target args .. => TailInputs prog r s a target args
  | .ret args .. => ReturnInputs prog q r s a args
  | .exit x _ => (∃ v, RawMachine.word r x = some v) ∧ RuntimeDecl q 3 "rt_exit"
  | .trap _ => True

theorem advance (site : VerifiedSite prog a e) (b : ControlAt rt.zone prog q r s a e)
    (built : RawProgTypes.build prog = some types) (get : types.get r.funcId = some ft)
    (input : SiteInputs prog q ft lim choice rt.zone r s a e)
    (budget : SufficientBudget prog noRawExtern lim choice r s a rt.zone) :
    Progress prog q mm rt s (RawMachine.transition prog types mm noRawExtern lim choice r) := by
  cases e with
  | step =>
    exact progress (seedX86_step_instr built get site
      ⟨b.sim,b.expr,b.linked,b.pc,b.here,b.labels,b.regs,b.cells⟩ input)
  | threadJoin => exact False.elim input
  | branch =>
    exact progress ((site.runBranch b budget input).transition b get)
  | jp => exact progress (site.runJoin b get input.1 input.2)
  | loop => exact progress (site.runLoop b get (site.loopPorts b input.1 input.2))
  | jmp =>
    obtain ⟨_,_,_,_,_,_,join,saved,target,cc,label,dest,labels,ports⟩ := input
    obtain ⟨_,lo,_⟩ := site.region
    rw [lower,target] at lo
    dsimp only [Bind.bind,Except.bind] at lo
    split at lo
    · cases lo
    · rename_i par
      obtain ⟨_,layout⟩ := ports.layout site.reps dest.reps b.regs par
      exact progress (site.runJump b get join saved target cc label dest labels layout)
  | contLoop =>
    obtain ⟨_,_,_,_,head,target,label,dest,ports⟩ := input
    obtain ⟨_,lo,_⟩ := site.region
    rw [lower,target] at lo
    dsimp only [Bind.bind,Except.bind] at lo
    split at lo
    · cases lo
    · rename_i par
      obtain ⟨_,layout⟩ := ports.layout site.reps dest.reps b.regs par
      exact progress (site.runCont b get head target label dest layout)
  | call =>
    obtain ⟨_,_,_,res,_⟩ := site.callCode b
    obtain ⟨_,_,_,_,_,_,_,vals,send,saved,jump,room,data⟩ := input _ res
    obtain ⟨_,_,_,_,entry⟩ := data.entry b.sim.program
    exact progress (site.runCall b get (callRoom b.sim.program.width budget b.expr) vals res send saved jump room entry)
  | tailCall =>
    obtain ⟨_,_,res,_⟩ := site.tailCode b
    obtain ⟨empty,input⟩ := input
    obtain ⟨_,_,_,_,_,_,_,vals,send,saved,jump,space,data⟩ := input _ res
    obtain ⟨_,_,_,_,entry⟩ := data.entry b.sim.program
    exact progress (site.runTail b get empty vals res send saved jump space entry)
  | ret => exact site.returns b get input
  | trap =>
    obtain ⟨eq,run,logs⟩ := site.runTrap (mm := mm) (rt := rt) (lim := lim)
      (choice := choice) (ext := noRawExtern) b get
    exact ⟨_,_,eq,run,.done rfl (.trapped logs.1 logs.2)⟩
  | exit =>
    obtain ⟨⟨_,word⟩,decl⟩ := input
    obtain ⟨eq,_,run,logs⟩ := site.runExit (mm := mm) (rt := rt) (lim := lim)
      (choice := choice) (ext := noRawExtern) b get word decl budget.aligned
    exact ⟨_,_,eq,run,.done rfl (.exited logs.1 logs.2)⟩

end VerifiedSite

/-- A raw step from a verified body boundary makes progress. The target
may stutter for an erased instruction. A terminal step determines the
physical status, both event streams and any returned ABI values. -/
theorem seedX86_step_sim (mm : RawMmioOracle)
    (sim : VerifiedSeedSim rt.zone prog q types r s a ft)
    (input : VerifiedSite.SiteInputs prog q ft lim choice rt.zone r s a r.expr)
    (budget : SufficientBudget prog noRawExtern lim choice r s a rt.zone) :
    ∃ y out, stepRaw prog types mm noRawExtern lim choice r = .ok y ∧
      PhysExec q mm rt s out ∧ SeedBoundary rt.zone prog q y out := by
  obtain ⟨y,out,eq,steps,rel⟩ := sim.site.advance (mm := mm) sim.control sim.built sim.get input budget
  refine ⟨y,out,?_,steps,rel⟩
  rw [stepRaw,sim.control.sim.running,eq]

variable {cs : List RawChoice} {m : PhysMem} {rsp : UInt64}
  {code : List (FuncId × PhysAddr)} {start : PhysAddr}

/-- Check only running boundaries. The continuation is universal over
matching physical prefixes, so this predicate supplies no execution. -/
def AlongSeedRun (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat)
    (P : RawChoice → RawState → PhysState → Prop) :
    List RawChoice → RawState → PhysState → Prop
  | [], _, _ => True
  | c::cs, r, s => P c r s ∧
    ∀ y t, stepRaw prog types mm noRawExtern lim c r = .ok y →
      PhysExec q mm rt s (.running t) → SeedSim rt.zone prog q y t →
      AlongSeedRun prog q types mm rt lim P cs y t

/-- Availability of a verified compiler cursor and the operand and ABI
facts at that cursor. The initial cursor is obtained from the compiler. -/
def SeedRunSites (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat)
    (cs : List RawChoice) (r : RawState) (s : PhysState) :=
  ∀ t a ft, PhysExec q mm rt s (.running t) →
    VerifiedSeedSim rt.zone prog q types r t a ft → SSA ft a.cursor [] →
    AlongSeedRun prog q types mm rt lim (fun c y u =>
      ∃ b ty, VerifiedSeedSim rt.zone prog q types y u b ty ∧
        VerifiedSite.SiteInputs prog q ty lim c rt.zone y u b y.expr) cs r t

/-- Space, alignment, allocation and stack limits along the raw run. -/
structure SeedRunBudget (prog : Prog) (q : PhysProg) (types : RawProgTypes)
    (mm : RawMmioOracle) (rt : SoloRuntimeContract) (lim : Nat)
    (cs : List RawChoice) (r : RawState) (s : PhysState) : Prop where
  entry : ∀ a, EntrySite prog q r a → EntryBudget rt.zone s a.fn
  body : ∀ t a ft, PhysExec q mm rt s (.running t) →
    VerifiedSeedSim rt.zone prog q types r t a ft → SSA ft a.cursor [] →
    AlongSeedRun prog q types mm rt lim (fun c y u =>
      ∀ b ty, VerifiedSeedSim rt.zone prog q types y u b ty →
        SufficientBudget prog noRawExtern lim c y u b rt.zone) cs r t

theorem terminal_run (done : y.outcome? = some o) :
    runRaw prog types mm noRawExtern lim cs y = y := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [runRaw]
    cases h : y.status with
    | running => rw [RawState.outcome?,h] at done; cases done
    | _ => rfl

theorem seedX86_run (sim : SeedSim rt.zone prog q r s)
    (sites : AlongSeedRun prog q types mm rt lim (fun c y u =>
      ∃ b ty, VerifiedSeedSim rt.zone prog q types y u b ty ∧
        VerifiedSite.SiteInputs prog q ty lim c rt.zone y u b y.expr) cs r s)
    (space : AlongSeedRun prog q types mm rt lim (fun c y u =>
      ∀ b ty, VerifiedSeedSim rt.zone prog q types y u b ty →
        SufficientBudget prog noRawExtern lim c y u b rt.zone) cs r s)
    (done : (runRaw prog types mm noRawExtern lim cs r).outcome? = some o) :
    ∃ out, PhysExec q mm rt s out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  induction cs generalizing r s with
  | nil =>
    rw [runRaw,RawState.outcome?,sim.running] at done
    cases done
  | cons c cs ih =>
    obtain ⟨⟨_,_,site,input⟩,later⟩ := sites
    obtain ⟨budget,tail⟩ := space
    obtain ⟨y,out,step,run,boundary⟩ := seedX86_step_sim mm site input (budget _ _ site)
    have eq : runRaw prog types mm noRawExtern lim (c::cs) r =
        runRaw prog types mm noRawExtern lim cs y := by
      rw [runRaw,sim.running,step]
    rw [eq] at done ⊢
    cases boundary with
    | running rel =>
      obtain ⟨_,rest,result⟩ := ih rel (later _ _ step run rel) (tail _ _ step run rel) done
      exact ⟨_,run.trans rest,result⟩
    | done status result =>
      rw [terminal_run status] at done ⊢
      rw [status] at done
      cases done
      exact ⟨_,run,result⟩

/-- Soundness from the linked nullary main, including frame entry and
every raw choice through the first observable outcome. -/
theorem seedX86_solo_sound
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (built : RawProgTypes.build prog = some types)
    (init : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (sites : SeedRunSites prog q types mm rt lim cs r (seedStart r m rsp))
    (budget : SeedRunBudget prog q types mm rt lim cs r (seedStart r m rsp))
    (done : (runRaw prog types mm noRawExtern lim cs r).outcome? = some o) :
    ∃ out, PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  obtain ⟨_,_,_,enter,sim,ssa⟩ := seedX86_enter (mm := mm) ⟨verified,solo,closed,lowered⟩
    built init addresses image initial budget.entry
  obtain ⟨_,run,result⟩ := seedX86_run sim.control.sim (sites _ _ _ enter sim ssa)
    (budget.body _ _ _ enter sim ssa) done
  exact ⟨_,enter.trans run,result⟩

variable {ct : ProgTypes} {initC : ConcState}

/-- The schedule-specific form only needs room for the allocation choices
made by this thread. -/
theorem seedX86_schedule_sound {schedule : List SchedChoice}
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some initC)
    (ir : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (sites : SeedRunSites prog q types mm rt lim (schedule.map SchedChoice.toRaw) r (seedStart r m rsp))
    (budget : SeedRunBudget prog q types mm rt lim (schedule.map SchedChoice.toRaw) r (seedStart r m rsp))
    (zero : ∀ c ∈ schedule, c.tid = 0)
    (done : (runSteps prog ct mm noExtern lim initC schedule).outcome = some o.toConc) :
    ∃ out, PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim (schedule.map SchedChoice.toRaw) r).heap o out := by
  obtain ⟨inv,proj⟩ := init_solo_sim solo ic ir
  have rel := runSteps_solo_sim (collectRawProgTypes_agree collect built) inv proj mm lim schedule zero
  exact seedX86_solo_sound verified solo closed lowered built ir addresses image initial sites budget
    ((rel.outcome_iff o).mp done)

/-- Composition with the existential one-thread collapse. Since collapse
forgets the schedule, the budget covers the raw witnesses of this outcome. -/
theorem seedX86_conc_solo_sound
    (verified : verifyProg prog = .ok ()) (solo : Solo.Program prog)
    (closed : prog.externs = []) (lowered : lowerSeedX86 prog = .ok q)
    (collect : collectProgTypes prog = some ct) (built : RawProgTypes.build prog = some types)
    (ic : initConcState prog [] code start = some initC)
    (ir : initRawState prog [] code start = some r)
    (addresses : CodeAddrsOk prog r.heap.codeAddrs) (image : SeedHeap r.heap m rt.zone)
    (initial : ∀ l b, r.heap.getBlock l = some b → b.isStack = false)
    (sites : ∀ cs, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o →
      SeedRunSites prog q types mm rt lim cs r (seedStart r m rsp))
    (budget : ∀ cs, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o →
      SeedRunBudget prog q types mm rt lim cs r (seedStart r m rsp))
    (done : ∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps prog ct mm noExtern lim initC cs).outcome = some o.toConc) :
    ∃ cs out, (runRaw prog types mm noRawExtern lim cs r).outcome? = some o ∧
      PhysExec q mm rt (seedStart r m rsp) out ∧
      SeedOutcome (runRaw prog types mm noRawExtern lim cs r).heap o out := by
  obtain ⟨cs,raw⟩ := (conc_solo_collapse solo collect built ic ir mm lim o).mp done
  obtain ⟨out,run,result⟩ := seedX86_solo_sound verified solo closed lowered built ir addresses
    image initial (sites cs raw) (budget cs raw) raw
  exact ⟨cs,out,raw,run,result⟩

end LambekBackend
