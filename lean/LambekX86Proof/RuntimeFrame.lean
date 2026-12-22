import LambekX86Proof.RuntimeStubs
import LambekX86Proof.RuntimeStart

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {top : Nat} {saved : U64}

/-- Only allocation notices can precede the write loop. -/
def Silent (v : V) := soloTraceOk v.trace = true ∧ output 1#64 v.trace = []

theorem Silent.refused {call : Sysno} (silent : Silent v)
    (which : call = .mmap ∨ call = .munmap) (err : Refused 0 call v y base) : Silent y := by
  unfold Silent
  rcases err.2.2 with eq | ⟨m, r, n, eq⟩
  · rw [eq]; exact silent
  rw [eq]
  refine ⟨soloTraceOk_append silent.1 ?_, ?_⟩
  · rcases which with rfl | rfl <;> rfl
  · rw [output, List.flatMap_append]
    change output 1#64 v.trace ++ [] = []
    rw [silent.2]; rfl

structure MainFrame (view : ElfView) (imgBase : Nat) (f : Footprint)
    (v : V) (top : Nat) (saved : U64) : Prop extends StackRoom view imgBase f v top where
  retSlot : ReturnSlot f v (stackAt top 8) (pc view imgBase 63)
  rbx : PointsTo v.kernel.space f v.mem .read (stackAt top 16).toNat saved.toBytes
  silent : Silent v

theorem MainFrame.push (m : MainFrame view imgBase f v top saved)
    (d : Nat) (range : 16 ≤ d ∧ d+8 ≤ 56) (word : U64) :
    MainFrame view imgBase f (storeAt v (stackAt top (d+8)) word) top saved := by
  refine ⟨m.store _ word (m.above _ range.2), {m.retSlot with held := m.aboveStore d range.2 word ?_ m.retSlot.held},
    m.aboveStore d range.2 word ?_ m.rbx, m.silent⟩
  all_goals rw [m.addr, m.addr]; omega

theorem MainFrame.move (m : MainFrame view imgBase f v top saved)
    (code : Code view imgBase f y) (apart : y.kernel.space.Apart) (silent : Silent y)
    (keep : ∀ {kind la bs}, top-56 ≤ la → la + List.length bs ≤ top →
      PointsTo v.kernel.space f v.mem kind la bs → PointsTo y.kernel.space f y.mem kind la bs) :
    MainFrame view imgBase f y top saved := by
  have := m.below
  refine ⟨{m.toStackRoom with code, apart, room := ?_},
    {m.retSlot with held := keep ?_ ?_ m.retSlot.held}, keep ?_ ?_ m.rbx, silent⟩
  · intro j lo hi
    obtain ⟨_, r, w⟩ := m.room _ lo hi
    exact ⟨_, keep lo hi r, keep lo hi w⟩
  all_goals simp only [m.addr, toBytes8]; omega

structure Separate (view : ElfView) (imgBase top : Nat) (base len : U64) : Prop where
  text : Outside base len (imgBase + view.baseVaddr) view.textBytes.length
  stack : Outside base len (top-56) 56

theorem Separate.slice (sep : Separate view imgBase top base len) {la n}
    (l : top-56 ≤ la) (r : la+n ≤ top) : Outside base len la n := by
  intro j hj
  have eq : la+j = top-56 + (la+j-(top-56)) := by omega
  rw [eq]
  exact sep.stack _ (by omega)

private theorem unmapApart {result : U64} (apart : v.kernel.space.Apart)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result) : y.kernel.space.Apart := by
  have keep {kind la loc} (found : y.kernel.space.lookup kind la = some loc) :
      v.kernel.space.lookup kind la = some loc := by
    obtain ⟨_, present, _⟩ := lookupPage (v := y) found
    have same : y.kernel.pages.get (la/pageBytes) = v.kernel.pages.get (la/pageBytes) := by
      rcases out with ok|err
      · rw [ok.2.2] at present ⊢
        split at present <;> first | contradiction | exact ite_eq_right (by assumption)
      rw [err.2.1]
    have eq : y.kernel.space.get (la/pageBytes) = v.kernel.space.get (la/pageBytes) :=
      congrArg (Option.map UserPage.promised) same
    unfold AddressSpace.lookup at found
    rw [eq] at found
    exact found
  exact fun _ _ _ _ _ left right => apart _ _ _ _ _ (keep left) (keep right)

theorem MainFrame.unmap (m : MainFrame view imgBase f v top saved)
    (sep : Separate view imgBase top base len) {result : U64} (post : MemoryPost 0 v y)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result) :
    MainFrame view imgBase f y top saved := by
  refine m.move ⟨unmapFrame post out m.code.text sep.text, m.code.low⟩
    (unmapApart m.apart out) ?_ (fun lo hi held => unmapFrame post out held (sep.slice lo hi))
  rcases out with ok|err
  · unfold Silent; rw [ok.2.1]; exact m.silent
  exact m.silent.refused (.inr rfl) err

theorem MainFrame.failed (m : MainFrame view imgBase f v top saved)
    (post : MemoryPost 0 v y) (err : Refused 0 .mmap v y base) :
    MainFrame view imgBase f y top saved := by
  refine m.move ⟨mapFrame (len := 0#64) post (.inr err) m.code.text, m.code.low⟩ ?_
    (m.silent.refused (.inl rfl) err) (fun _ _ held => mapFrame (len := 0#64) post (.inr err) held)
  have same : y.kernel.space = v.kernel.space := congrArg PageMap.space err.2.1
  rw [same]; exact m.apart

theorem MainFrame.mapped (m : MainFrame view imgBase f v top saved) {size align}
    (alloc : Allocation f v y ptr base len size align) :
    MainFrame view imgBase f y top saved ∧ Separate view imgBase top base len := by
  have := m.below
  obtain ⟨bs, lenEq, r, _⟩ := m.room.slotBytes (j := top-56) 56 (Nat.le_refl _) (by omega)
  obtain ⟨apart, text⟩ := alloc.frame m.code.text
  refine ⟨m.move ⟨text, m.code.low⟩ alloc.apart ?_ (fun _ _ held => (alloc.frame held).2),
    apart, lenEq ▸ (alloc.frame r).1⟩
  unfold Silent; rw [alloc.silent]; exact m.silent

end LambekX86Proof.RuntimeWP
