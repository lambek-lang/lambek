import LambekX86Proof.ValFlatAnchoredWrite

/-! Address formation may be empty. The store itself supplies the first
attempt in either case, including a retry after stack expansion. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base first i j cursor top : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
  {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x y : UInt64}
  {xs : NativeLower.Code} {r : X86Reg} {w : IntWidth} {m : HeapMap}
  {limit d loc off : Nat} {info : AccessInfo} {g : RawHeap}

private theorem prefixAttempt {cfg : UserConfig}
    (steps : Block cfg fp W goal (fun b z =>
      LinuxAttempt cfg fp W goal b z (LinuxBlock cfg fp W goal Q)) a v) :
    LinuxAttempt cfg fp W goal a v (LinuxBlock cfg fp W goal Q) := by
  cases steps with
  | done endp => exact endp
  | step head more =>
    exact (LinuxAdvance.ofStep head).thenBlock fun b z h =>
      (LinuxBlock.ofBlock (more b z h)).seq fun _ _ tail => .step tail fun _ _ k => k

theorem PendingHeapRel.storeAny (ready : ReadyHost e h .any launch W)
    (code : Code view base fp v) (rip : a.rip = pc view base i)
    (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c true mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : PendingHeapRel fp v cursor top s.heap m) (index : Indexed s.heap)
    (res : Reservation fp v first top cursor) (guarded : StackGuard v)
    (heapReady : HeapReady v) (dies : goal.post v.trace (.killed SIGSEGV))
    (address : evalAddr s mode = some x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (ptr : resolvePtr s.heap x = some (.ptr loc off)) (val : s.word d = some y)
    (rd : a.gpr.get (reg r) = y.toBitVec) (safe : reg r ≠ .r10 ∧ reg r ≠ .r11)
    (ok : s.heap.writeBytes loc off (encodeWidth w y) = some g)
    (k : ∀ (t : IntRegs) (z : V), t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.store w mode d info) = some ({s with heap := g},[]) →
      WriteResult fp v first top cursor g m w x y t t z →
      LinuxBlock h.config fp W goal Q t z) :
    LinuxAttempt h.config fp W goal a v (LinuxBlock h.config fp W goal Q) := by
  refine prefixAttempt (Mem.access ready code rip arch (src.operand address) lower win ?_)
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine .done ((heap.write index res guarded heapReady ready code here ins ea low
    ((keep _ safe.1 safe.2).trans rd) ptr ok dies).thenBlock ?_)
  rintro _ z ⟨rfl,post⟩
  refine k _ z rfl (fun _ => keep _) ?_ ⟨rfl,post⟩
  simp only [stepMSSAInstr,address,ptr,val,ok,bind,Option.bind_some,pure]

end LambekX86Proof.Flat.Stitch
