import LambekX86Proof.ValFlatBodyImage

/-! A direct frameless entry needs only the return word, including when
the transient push area extends into a page awaiting its first store. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t s : MSSAState} {a b d : IntRegs} {v y : V} {fn : MSSAFunc}
  {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point} {fr : NativeLower.Frame}

theorem Main.leaf (main : r.Main fn t) (noData : m.statics = [])
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (leaf : linked f.native = false) (sp : d.gpr.get .rsp = b.gpr.get .rsp)
    (plan : NativeLower.frame m.arch fn (requirements m fn) = .ok fr)
    (unlinked : fr.link = false) (zero : fr.spec.bytes = 0)
    (saves : fr.saved = []) (spills : fr.spills = #[])
    (point : pt ∈ liveness m.arch fn) (noneSaved : SW.savedAt fn.shrinkWrap pt = [])
    (func : s.funcId = t.funcId) (slots : s.stackSlots = t.stackSlots)
    (stack : s.callStack = t.callStack) (used : s.stackUsed = t.stackUsed)
    (heap : s.heap = t.heap) (trace : TraceRel y s.ioLog)
    (regs : RegsRel r.fp y d s.toMSSACore fn fr (d.gpr.get .rsp).toNat pt.liveIn) :
    r.Physical fn pt fr ⟨textOffsets m l,[]⟩ (pc view r.base 63) (fun _ => none) s d y := by
  obtain ⟨raw,image,empty,rel⟩ := main.emptyData (v := y) noData
  rw [← heap] at image empty rel
  rw [main.root] at stack
  rw [main.slots] at slots
  rw [main.stackUsed] at used
  have loaded := here.2.2.2.1
  have rsp : d.gpr.get .rsp = stackAt r.x.rsp 8 := by
    rw [sp,here.1]
    simp only [entered,show (entryFrame (r.context f mem).fn.native).link = false from leaf,
      Bool.false_eq_true,↓reduceIte]
    exact entry.2.1
  have size := r.small f mem
  have top := loaded.above
  have low := loaded.before
  have al := loaded.aligned
  have room : 16 ≤ r.x.rsp := by omega
  have current : r.CurrentFrame fn pt fr s d y d (pc view r.base 63) := by
    refine ⟨List.mem_of_find?_eq_some main.found,point,plan,?_,?_,?_,fun _ => ⟨zero,rfl,rfl⟩,
      ?_,?_,?_,?_,?_,?_⟩
    · rw [rsp]; exact here.2.2.2.2.2.2.1
    · rw [rsp,loaded.addr]; omega
    · intro on; cases unlinked.symm.trans on
    · rw [rsp,loaded.addr]; omega
    · rw [noneSaved]
      intro reg _
      simp [IntRegs.set,Table.get_set']
      intro eq; rw [eq]
    · simp [saves]
    · simp [SpillLayout,spills]
    · simp [spills]
    · simp [slots]
  refine ⟨loaded.code,image,raw,rfl,loaded.heap,loaded.spare,rel,
    (func.trans main.func).symm,⟨d,_,current,?_⟩,?_,fun i b h => (empty i b h).elim,regs,
    trace,?_,?_,?_,fun i b h => (empty i b h).elim⟩
  · rw [stack]
    exact .nil (.inl ⟨rfl,by rw [rsp,loaded.up 0 (by decide)]⟩)
  · simp [used,slots,stack]
  · rw [rsp,loaded.addr]; omega
  · obtain ⟨offset,_,above⟩ := here.slotBelow entry size (d := headroom) (by decide)
    rw [sp]
    exact Nat.le_trans (Nat.add_le_add_right above _) (Nat.le_of_eq offset)
  · rw [sp]
    exact here.reserve entry size

end LambekX86Proof.Flat.Stitch.Run
