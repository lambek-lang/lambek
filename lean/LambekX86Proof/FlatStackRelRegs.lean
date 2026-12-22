import LambekX86Proof.FlatStackRelHeap
import LambekBackend.Native.V3V4
import LambekBackend.Native.Lower

namespace LambekX86Proof
open X86 X86.User X86.User.Linux LambekSpec LambekBackend LambekBackend.RegAlloc RuntimeWP

def toX86Gpr (r : X86Reg) : Gpr := .ofNumber r.encoding

theorem toX86Gpr_injective {r s : X86Reg} (eq : toX86Gpr r = toX86Gpr s) : r = s := by
  have num (g) : (toX86Gpr g).number = g.encoding := by cases g <;> rfl
  exact X86Reg.encoding_injective ((num r).symm.trans ((congrArg Gpr.number eq).trans (num s)))

def x86Moves : Copies.Moves NativeReg → IntRegs → Option IntRegs
  | [], a => some a
  | (.x86Gpr s, .x86Gpr d)::ms, a =>
    x86Moves ms (a.set (toX86Gpr d) (a.gpr.get (toX86Gpr s)))
  | _, _ => none

variable {a b : IntRegs} {v y : V} {f : Footprint} {p : MSSAProg} {fn : MSSAFunc}
  {pt : Point} {fr : NativeLower.Frame} {s : MSSACore} {sp : Nat}

def gprValue (a : IntRegs) : NativeReg → U64
  | .x86Gpr g => a.gpr.get (toX86Gpr g)
  | _ => 0#64

/-- The scheduler stays in the GPR bank, including when it breaks a cycle. -/
theorem parCopy_runs (ms : Copies.Moves NativeReg) (tmp : X86Reg) (a : IntRegs)
    (scalar : ∀ m ∈ ms, ∃ s d, m = (.x86Gpr s,.x86Gpr d)) :
    ∃ b, x86Moves (parCopy ms (.x86Gpr tmp)) a = some b := by
  unfold parCopy
  generalize ms.length = n
  induction n generalizing ms a with
  | zero => exact ⟨a,rfl⟩
  | succ n ih =>
    cases ms with
    | nil => exact ⟨a,rfl⟩
    | cons m ms =>
      obtain ⟨src,dst,rfl⟩ := scalar m (.head _)
      have rest := fun e (he : e ∈ ms) => scalar e (.tail _ he)
      rw [Copies.schedule]
      split
      · rename_i edge found
        obtain ⟨r,d,rfl⟩ := scalar edge (List.mem_of_find?_eq_some found)
        rw [x86Moves]
        exact ih _ _ fun e he => scalar e (List.mem_of_mem_erase he)
      · split
        · exact ih _ _ rest
        · rw [x86Moves, x86Moves]
          apply ih
          intro e he
          obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp he
          obtain ⟨r,d,rfl⟩ := rest pair hp
          unfold Copies.redirect
          split <;> exact ⟨_,_,rfl⟩

private theorem runMoves {ms} (run : x86Moves ms a = some b) :
    Copies.run ms (gprValue a) = gprValue b := by
  induction ms generalizing a with
  | nil => cases run; rfl
  | cons m ms ih =>
    obtain ⟨src,dst⟩ := m
    cases src <;> cases dst <;> try contradiction
    rename_i r d
    rw [Copies.run]
    have eq : Copies.write (.x86Gpr r) (.x86Gpr d) (gprValue a) =
        gprValue (a.set (toX86Gpr d) (a.gpr.get (toX86Gpr r))) := by
      funext g
      cases g <;> try rfl
      rename_i x
      by_cases ne : x = d
      · subst x; simp [Copies.write, gprValue, IntRegs.set, Table.get_set']
      simp [Copies.write, gprValue, IntRegs.set, Table.get_set', ne, mt toX86Gpr_injective ne]
    rw [eq]
    exact ih run

/-- Only decoded scalar moves can give a successful run. -/
theorem parCopy_x86 (ms : Copies.Moves NativeReg) (tmp : X86Reg)
    (nd : (ms.map Prod.snd).Nodup) (fresh : NativeReg.x86Gpr tmp ∉ ms.map Prod.snd)
    (run : x86Moves (parCopy ms (.x86Gpr tmp)) a = some b) :
    (∀ m ∈ ms, gprValue b m.2 = gprValue a m.1) ∧
    ∀ r, r ≠ tmp → NativeReg.x86Gpr r ∉ ms.map Prod.snd →
      b.gpr.get (toX86Gpr r) = a.gpr.get (toX86Gpr r) := by
  have ok := parCopy_sound ms (.x86Gpr tmp) (gprValue a) nd fresh
  rw [runMoves run] at ok
  exact ⟨ok.1, fun r ne => ok.2 (.x86Gpr r) (fun eq => ne (NativeReg.x86Gpr.inj eq))⟩

def recipe (s : MSSACore) : RematRecipe → Option UInt64
  | .imm w => some w
  | .fnAddr fid => (s.heap.codeAddrs.lookup fid).map UInt64.ofNat
  | .staticAddr i d => evalAddr s (.ripStatic i d)
  | .roLoad w addr => (evalAddr s addr).bind (s.load w)
  | .roLoadVec .. => none

def HomeRel (f : Footprint) (v : V) (a : IntRegs) (s : MSSACore)
    (fr : NativeLower.Frame) (sp : Nat) (w : U64) : AllocLoc → Prop
  | .reg (.x86Gpr r) => a.gpr.get (toX86Gpr r) = w
  | .spill k .gpr _ => ∃ off, fr.spills[k]? = some off ∧
    PointsTo v.kernel.space f v.mem .read (sp+off) w.toBytes
  | .remat q => (recipe s q).map UInt64.toBitVec = some w
  | _ => False

/-- The array is the backend's fold over fn.alloc. Dead names have no
representation obligation at this program point. -/
def RegsRel (f : Footprint) (v : V) (a : IntRegs) (s : MSSACore) (fn : MSSAFunc)
    (fr : NativeLower.Frame) (sp : Nat) (live : List MVReg) : Prop :=
  ∀ x ∈ live, ∃ val w loc, s.regs.find? x = some val ∧ ValRel s.heap val w ∧
    (homes fn)[x]?.join = some loc ∧ HomeRel f v a s fr sp w loc

def SpillLayout (fr : NativeLower.Frame) : Prop :=
  ∀ i j x y : Nat, fr.spills[i]? = some x → fr.spills[j]? = some y → i ≠ j →
    x+8 ≤ y ∨ y+8 ≤ x

/-- Effect on the observable homes of one destination write. -/
def WriteHome (v : V) (a b : IntRegs) (y : V) (fr : NativeLower.Frame) (sp : Nat)
    (w : U64) : AllocLoc → Prop
  | .reg (.x86Gpr r) => b = a.set (toX86Gpr r) w ∧ y = v
  | .spill k .gpr _ => b = a ∧ ∃ off, fr.spills[k]? = some off ∧
    y = {v with mem := v.kernel.space.store v.mem (sp+off) w.toBytes}
  | .remat _ => b = a ∧ y = v
  | _ => False

theorem alloc_write_preserves (ok : checkAlloc p = true) (hf : fn ∈ p.funcs)
    (hp : pt ∈ liveness p.arch fn) {xs : List MVReg} (clique : xs ∈ V4.cliques pt)
    {d val dst w} (hd : d ∈ xs) (home : (homes fn)[d]?.join = some dst)
    (apart : v.kernel.space.Apart) (layout : SpillLayout fr)
    (regs : RegsRel f v a s fn fr sp (xs.filter (· != d)))
    (write : WriteHome v a b y fr sp w dst)
    (stable : ∀ x ∈ xs, x ≠ d → ∀ q, (homes fn)[x]?.join = some (.remat q) →
      recipe (s.put d val) q = recipe s q)
    (value : ValRel s.heap val w) (stored : HomeRel f y b (s.put d val) fr sp w dst) :
    RegsRel f y b (s.put d val) fn fr sp xs := by
  intro x hx
  by_cases ne : x = d
  · subst x
    exact ⟨val, w, dst, SortedMap.find?_insert_same .., value, home, stored⟩
  obtain ⟨z, u, loc, get, bits, atLoc, held⟩ := regs x (List.mem_filter.mpr ⟨hx, by simp [ne]⟩)
  refine ⟨z, u, loc, (SortedMap.find?_insert_ne _ _ ne).trans get, bits, atLoc, ?_⟩
  have sep := checkAlloc_no_interference ok hf hp clique hx hd ne
  rw [V4.separate, atLoc, home] at sep
  cases loc with
  | remat q => rw [HomeRel, stable x hx ne q atLoc]; exact held
  | reg r =>
    cases r <;> try contradiction
    rename_i r
    cases dst with
    | reg t =>
      cases t <;> try contradiction
      rename_i t
      obtain ⟨rfl, rfl⟩ := write
      have diff : r ≠ t := by intro eq; subst r; simp at sep
      rw [HomeRel, IntRegs.set]
      simp only [Table.get_set', ite_eq_right (mt toX86Gpr_injective diff)]
      exact held
    | spill _ bank _ =>
      cases bank <;> try contradiction
      rw [write.1]; exact held
    | remat _ => rw [write.1]; exact held
  | spill i bank _ =>
    cases bank <;> try contradiction
    obtain ⟨off, atOff, read⟩ := held
    refine ⟨off, atOff, ?_⟩
    cases dst with
    | reg t =>
      cases t <;> try contradiction
      rw [write.2]; exact read
    | remat _ => rw [write.2]; exact read
    | spill j bank _ =>
      cases bank <;> try contradiction
      obtain ⟨_, start, found, rfl⟩ := write
      have diff : i ≠ j := by simpa using sep
      have := layout i j _ _ atOff found diff
      exact read.store_outside apart (by rw [toBytes8, toBytes8]; omega)

theorem alloc_call_abi (ok : checkAlloc p = true) (arch : p.arch = .x86_64)
    (hf : fn ∈ p.funcs) (hp : pt ∈ liveness p.arch fn) (cross : pt.cross = true)
    (regs : RegsRel f v a s fn fr sp pt.through) (keep : PreservesCallee a b)
    (spill : ∀ i off : Nat, fr.spills[i]? = some off → ∀ w : U64,
      PointsTo v.kernel.space f v.mem .read (sp+off) w.toBytes →
      PointsTo y.kernel.space f y.mem .read (sp+off) w.toBytes) :
    RegsRel f y b s fn fr sp pt.through := by
  intro x hx
  obtain ⟨z, u, loc, get, bits, atLoc, held⟩ := regs x hx
  refine ⟨z, u, loc, get, bits, atLoc, ?_⟩
  cases loc with
  | remat q => exact held
  | spill i bank _ =>
    cases bank <;> try contradiction
    obtain ⟨off, atOff, read⟩ := held
    exact ⟨off, atOff, spill i off atOff u read⟩
  | reg r =>
    cases r <;> try contradiction
    rename_i r
    have saved := (checkAlloc_respects_abi ok hf).2 pt hp cross x hx (.x86Gpr r)
      (by rw [regAt, atLoc])
    rw [arch] at saved
    have callee : CalleeSaved (toX86Gpr r) := by
      change NativeReg.x86Gpr r ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List X86Reg).map
        NativeReg.x86Gpr at saved
      simp only [List.map_cons, List.map_nil, List.mem_cons, NativeReg.x86Gpr.injEq,
        List.not_mem_nil, or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [CalleeSaved, toX86Gpr, X86Reg.encoding,
        Gpr.ofNumber, Gpr.ofBits]
    exact (keep _ callee).trans held

/-- At each point a callee-save value is in its reserved word or
remains in the register. -/
def SavedRel (f : Footprint) (v : V) (fr : NativeLower.Frame) (sp : Nat)
    (entry a : IntRegs) (saved : List NativeReg) : Prop :=
  ∀ r, CalleeSaved (toX86Gpr r) →
    if NativeReg.x86Gpr r ∈ saved then
      ∃ off, fr.saved.lookup (.x86Gpr r) = some off ∧
        PointsTo v.kernel.space f v.mem .read (sp+off) (entry.gpr.get (toX86Gpr r)).toBytes
    else a.gpr.get (toX86Gpr r) = entry.gpr.get (toX86Gpr r)

/-- Every protected write has a saved word. Thus arbitrary updates
to the written registers leave the save invariant valid. -/
theorem SavedRel.written {entry : IntRegs} (ok : verifySW p = true)
    (hf : fn ∈ p.funcs) (hp : pt ∈ liveness p.arch fn)
    (saved : SavedRel f v fr sp entry a (SW.savedAt fn.shrinkWrap pt))
    (other : ∀ r, CalleeSaved (toX86Gpr r) →
      NativeReg.x86Gpr r ∉ writes (targetABI p.arch fn.cc) fn.classes (homes fn) pt →
      b.gpr.get (toX86Gpr r) = a.gpr.get (toX86Gpr r)) :
    SavedRel f v fr sp entry b (SW.savedAt fn.shrinkWrap pt) := by
  intro r hr
  specialize saved r hr
  split <;> rename_i cond
  · rw [ite_eq_left cond] at saved; exact saved
  · rw [ite_eq_right cond] at saved
    exact (other r hr fun hw => cond ((verifySW_balanced ok hf hp).1 _ hw)).trans saved

def RestoreSlots (f : Footprint) (v : V) (fr : NativeLower.Frame) (sp : Nat)
    (a b : IntRegs) (rs : List NativeReg) : Prop :=
  ∀ r, if NativeReg.x86Gpr r ∈ rs then
    ∀ off, fr.saved.lookup (.x86Gpr r) = some off → ∀ w : U64,
      PointsTo v.kernel.space f v.mem .read (sp+off) w.toBytes → b.gpr.get (toX86Gpr r) = w
  else b.gpr.get (toX86Gpr r) = a.gpr.get (toX86Gpr r)

theorem shrinkWrap_callee_preserved {entry : IntRegs} (ok : verifySW p = true)
    (hf : fn ∈ p.funcs) (hp : pt ∈ liveness p.arch fn) (exit : pt.terminal = true)
    (saved : SavedRel f v fr sp entry a (SW.savedAt fn.shrinkWrap pt))
    (restore : RestoreSlots f v fr sp a b (SW.restoredAt fn.shrinkWrap pt)) :
    PreservesCallee entry b := by
  obtain ⟨_, eq⟩ := verifySW_balanced ok hf hp
  rw [eq, exit, ite_eq_left rfl] at restore
  have kept (r : X86Reg) (h : CalleeSaved (toX86Gpr r)) :
      b.gpr.get (toX86Gpr r) = entry.gpr.get (toX86Gpr r) := by
    specialize saved r h
    specialize restore r
    simp only [List.mem_reverse] at restore
    split at saved <;> rename_i cond
    · rw [ite_eq_left cond] at restore
      obtain ⟨off, found, read⟩ := saved
      exact restore off found _ read
    · rw [ite_eq_right cond] at restore
      exact restore.trans saved
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact kept .rbx (.inl rfl)
  · exact kept .rbp (.inr (.inl rfl))
  · exact kept .r12 (.inr (.inr (.inl rfl)))
  · exact kept .r13 (.inr (.inr (.inr (.inl rfl))))
  · exact kept .r14 (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact kept .r15 (.inr (.inr (.inr (.inr (.inr rfl)))))

end LambekX86Proof
