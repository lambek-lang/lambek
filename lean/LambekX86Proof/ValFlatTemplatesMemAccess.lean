import LambekX86Proof.ValFlatTemplatesMemWindow
import LambekX86Proof.ValFlatUnalignedStore

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {w : IntWidth} {r b : X86Reg} {idx : LambekBackend.X86.Index}
  {d x y : U64} {write : Bool} {off : Int}

def op (write : Bool) (w : IntWidth) (r b : X86Reg) (idx : LambekBackend.X86.Index)
    (d : U64) : Instr :=
  let loc := memory b idx d
  if write then .move (.mov (width w) (.mem loc (.reg (.low (reg r)))))
  else match w with
  | .u8 | .u16 => ext .unsigned w (reg r) (.inr loc)
  | .u32 | .u64 => .move (.mov (width w) (.reg (.low (reg r)) (.mem loc)))

def addr (a : IntRegs) (b : X86Reg) (idx : LambekBackend.X86.Index) (d : U64) :=
  WpEnv.scalarAddr a (memory b idx d).origin d

theorem plainOp (win : Window view p l f i j
    [.x (if write then .storeMem w b off r else .loadMem w r b off)]) :
    ∃ n, At view i n (op write w r b none (Bits.ofInt 64 off)) ∧ i+n = j := by
  cases write
  · apply win.plain (z := LambekBackend.X86.load w r b off) rfl
    cases w <;> rfl
  · exact win.plain (z := .mem .store w r b off) rfl rfl

theorem sibOp {z sc} {u : UInt32} {ne : z ≠ X86Reg.rsp}
    (win : Window view p l f i j [.xv (if write then
      .storeMemSib w b z sc u r ne else .loadMemSib w r b z sc u ne)]) :
    ∃ n, At view i n (op write w r b (some (z,sc)) (u.toBitVec.signExtend 64)) ∧ i+n = j := by
  apply win.extraOp
  cases write <;> cases w <;> rfl

structure Legal (w : IntWidth) (x : U64) : Prop where
  low : x.toNat < 2^47
  aligned : x.toNat % (width w).bytes = 0

def written (v : V) (w : IntWidth) (x y : U64) : V :=
  {v with mem := v.kernel.space.store v.mem x.toNat (Bits.toBytes (y.setWidth (width w).bits))}

private theorem flat (b idx d) : (memory b idx d).seg = .ds ∨ (memory b idx d).seg = .ss := by
  simp only [memory]
  split <;> simp

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem read (ins : At view i n (op false w r b idx d))
    (eq : addr a b idx d = x) (legal : Legal w x)
    (held : PointsTo v.kernel.space fp v.mem .read x.toNat
      (Bits.toBytes (y.setWidth (width w).bits)))
    (exactWord : (y.setWidth (width w).bits).setWidth 64 = y)
    (k : Block h.config fp W goal Q {a.set (reg r) y with rip := pc view base (i+n)} v) :
    Block h.config fp W goal Q a v := by
  have ea : WpEnv.scalarAddr {a with rip := pc view base (i+n)} (memory b idx d).origin d = x := eq
  cases w
  · refine .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadExtend pl rs (flat b idx d) ea legal.low .unsigned .b32 .b8
        legal.aligned held ?_
    have h : ((y.setWidth 8).setWidth 32).setWidth 64 = y :=
      (BitVec.setWidth_setWidth (by decide)).trans exactWord
    rw [← h] at k
    exact k
  · refine .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadExtend pl rs (flat b idx d) ea legal.low .unsigned .b32 .b16
        legal.aligned held ?_
    have h : ((y.setWidth 16).setWidth 32).setWidth 64 = y :=
      (BitVec.setWidth_setWidth (by decide)).trans exactWord
    rw [← h] at k
    exact k
  · rw [← exactWord] at k
    exact .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadMem pl rs (flat b idx d) ea legal.low .b32 legal.aligned held k
  · rw [← exactWord] at k
    exact .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadMem pl rs (flat b idx d) ea legal.low .b64 legal.aligned held k

theorem writeMem (ins : At view i n (op true w r b idx d))
    (eq : addr a b idx d = x) (legal : Legal w x)
    (held : ∃ old, List.length old = (width w).bytes ∧
      PointsTo v.kernel.space fp v.mem .write x.toNat old)
    (src : a.gpr.get (reg r) = y)
    (k : Block h.config fp W goal Q {a with rip := pc view base (i+n)} (written v w x y)) :
    Block h.config fp W goal Q a v := by
  subst y
  obtain ⟨old,len,held⟩ := held
  have ea : WpEnv.scalarAddr {a with rip := pc view base (i+n)} (memory b idx d).origin d = x := eq
  exact .compute (ins.fetch code rip ready (by cases w <;> rfl)) fun _ _ _ pl rs =>
    .storeMem pl rs (flat b idx d) ea legal.low (width w) (.reg (.low (reg r)))
      legal.aligned held len k

theorem readAny (ins : At view i n (op false w r b idx d))
    (eq : addr a b idx d = x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (held : PointsTo v.kernel.space fp v.mem .read x.toNat
      (Bits.toBytes (y.setWidth (width w).bits)))
    (exactWord : (y.setWidth (width w).bits).setWidth 64 = y)
    (k : Block h.config fp W goal Q {a.set (reg r) y with rip := pc view base (i+n)} v) :
    Block h.config fp W goal Q a v := by
  have ea : WpEnv.scalarAddr {a with rip := pc view base (i+n)} (memory b idx d).origin d = x := eq
  cases w
  · refine .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadExtendAny pl rs (flat b idx d) ea .unsigned .b32 .b8
        low held ?_
    have h : ((y.setWidth 8).setWidth 32).setWidth 64 = y :=
      (BitVec.setWidth_setWidth (by decide)).trans exactWord
    rw [← h] at k
    exact k
  · refine .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadExtendAny pl rs (flat b idx d) ea .unsigned .b32 .b16
        low held ?_
    have h : ((y.setWidth 16).setWidth 32).setWidth 64 = y :=
      (BitVec.setWidth_setWidth (by decide)).trans exactWord
    rw [← h] at k
    exact k
  · rw [← exactWord] at k
    exact .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadMemAny pl rs (flat b idx d) ea .b32 low held k
  · rw [← exactWord] at k
    exact .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
      .loadMemAny pl rs (flat b idx d) ea .b64 low held k

theorem writeMemAny (ins : At view i n (op true w r b idx d))
    (eq : addr a b idx d = x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (apart : v.kernel.space.Apart)
    (held : ∃ old, List.length old = (width w).bytes ∧
      PointsTo v.kernel.space fp v.mem .write x.toNat old)
    (src : a.gpr.get (reg r) = y)
    (k : Block h.config fp W goal Q {a with rip := pc view base (i+n)} (written v w x y)) :
    Block h.config fp W goal Q a v := by
  subst y
  obtain ⟨old,len,held⟩ := held
  have ea : WpEnv.scalarAddr {a with rip := pc view base (i+n)} (memory b idx d).origin d = x := eq
  exact .compute (ins.fetch code rip ready (by cases w <;> rfl)) fun _ _ _ pl rs =>
    .storeMemAny pl rs (flat b idx d) ea (width w) (.reg (.low (reg r)))
      low apart held len k

end LambekX86Proof.Flat.Mem
