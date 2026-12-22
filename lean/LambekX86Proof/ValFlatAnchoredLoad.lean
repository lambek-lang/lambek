import LambekX86Proof.ValFlatAnchoredHeap
import LambekX86Proof.ValFlatTemplatesMemLoadStore

/-! A successful virtual load witnesses initialization of its whole range.
Other bytes of the same block can still be in the guard page. -/
namespace LambekX86Proof.Flat.Stitch.PendingHeapRel
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j cursor top : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
  {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x y : UInt64}
  {xs : NativeLower.Code} {r : X86Reg} {w : IntWidth} {m : HeapMap}
  {limit d : Nat} {ro dep : Bool} {info : AccessInfo}

theorem loadBytes (heap : PendingHeapRel fp v cursor top s.heap m) (index : Indexed s.heap)
    (ok : s.load w x = some y) :
    PointsTo v.kernel.space fp v.mem .read x.toNat
      (Bits.toBytes (y.toBitVec.setWidth (width w).bits)) ∧
    (y.toBitVec.setWidth (width w).bits).setWidth 64 = y.toBitVec := by
  obtain ⟨val,ptr,more⟩ := Option.bind_eq_some_iff.mp ok
  cases val <;> try contradiction
  obtain ⟨ws,read,dec⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b,live,held⟩ := heap.readBytes read
  refine ⟨?_,decoded dec⟩
  rw [resolved index ptr live, ← encodeWidth_decodeWidth dec, Mem.bytes] at held
  exact held

theorem loadAny (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
    (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c false mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : PendingHeapRel fp v cursor top s.heap m) (index : Indexed s.heap)
    (address : evalAddr s mode = some x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (ok : s.load w x = some y)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.load w mode d ro dep info) = some (s.put d (.word y),[]) →
      Block h.config fp W goal Q (t.set (reg r) y.toBitVec) v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨held,word⟩ := heap.loadBytes index ok
  refine Mem.access ready code rip arch (src.operand address) lower win ?_
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine readAny ready code here ins ea low (y := y.toBitVec) held word
    (k {t with rip := _} rfl (fun _ => keep _) ?_)
  simp only [stepMSSAInstr,address,ok,bind,Option.bind_some,pure]

end LambekX86Proof.Flat.Stitch.PendingHeapRel
