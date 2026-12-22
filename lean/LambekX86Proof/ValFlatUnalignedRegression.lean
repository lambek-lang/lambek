import LambekX86Proof.ValFlatTemplatesMemLoadStore

/-! A u64 one byte into a stack slot at offset zero. With word-aligned
RSP the old alignment premise is provably false at this address. -/
namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j id limit d : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
  {c : NativeLower.Ctx} {s : MSSACore} {x y : UInt64} {xs : NativeLower.Code}
  {r : X86Reg} {m : HeapMap} {info : AccessInfo}
  (src : Sources view l base s a c (.stackSlot id 1)) (slot : c.stackOff id = .ok 0)
  (address : evalAddr s (.stackSlot id 1) = some x)
  (room : (a.gpr.get .rsp).toNat + 9 ≤ 2^47) (stack : (a.gpr.get .rsp).toNat % 8 = 0)
include src slot address room stack

include f in
theorem rspPlusOne : x.toNat + (width .u64).bytes ≤ 2^47 ∧ ¬ Legal .u64 x.toBitVec := by
  have eaAt {u} (op : Operand view l f base a c (.stackSlot id 1) u) :
      u = a.gpr.get .rsp + 1#64 := by
    cases op with
    | stack hit => rw [slot] at hit; cases hit; rfl
  have ea := eaAt (src.operand address)
  have pos : x.toNat = (a.gpr.get .rsp).toNat + 1 := by
    change x.toBitVec.toNat = _
    rw [ea]
    exact toNat_add (k := 1) (by omega)
  constructor
  · change x.toNat + 8 ≤ _
    omega
  intro legal
  have bad : x.toNat % 8 = 0 := legal.aligned
  omega

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i) (arch : c.arch = .x86_64)
    (win : Window view p l f i j xs) (heap : HeapRel fp v s.heap m) (index : Indexed s.heap)
include ready code rip arch win heap index

theorem loadRspPlusOne {ro dep}
    (lower : NativeLower.access c false (.stackSlot id 1) (.x86Gpr r) .u64 = .ok xs)
    (ok : s.load .u64 x = some y)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.load .u64 (.stackSlot id 1) d ro dep info) =
        some (s.put d (.word y),[]) →
      Block h.config fp W goal Q (t.set (reg r) y.toBitVec) v) :
    ¬ Legal .u64 x.toBitVec ∧ Block h.config fp W goal Q a v := by
  obtain ⟨low,bad⟩ := rspPlusOne (f := f) src slot address room stack
  exact ⟨bad,loadAny ready code rip arch src lower win heap index address low ok k⟩

theorem storeRspPlusOne {loc off g}
    (lower : NativeLower.access c true (.stackSlot id 1) (.x86Gpr r) .u64 = .ok xs)
    (apart : v.kernel.space.Apart)
    (ptr : resolvePtr s.heap x = some (.ptr loc off)) (val : s.word d = some y)
    (rd : a.gpr.get (reg r) = y.toBitVec) (safe : reg r ≠ .r10 ∧ reg r ≠ .r11)
    (ok : s.heap.writeBytes loc off (encodeWidth .u64 y) = some g)
    (k : ∀ (t : IntRegs) (z : V), t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.store .u64 (.stackSlot id 1) d info) =
        some ({s with heap := g},[]) →
      z = written v .u64 x.toBitVec y.toBitVec → HeapRel fp z g m →
      Block h.config fp W goal Q t z) :
    ¬ Legal .u64 x.toBitVec ∧ Block h.config fp W goal Q a v := by
  obtain ⟨low,bad⟩ := rspPlusOne (f := f) src slot address room stack
  exact ⟨bad,storeAny ready code rip arch src lower win heap index apart address low
    ptr val rd safe ok k⟩

end LambekX86Proof.Flat.Mem
