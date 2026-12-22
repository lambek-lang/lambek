import LambekX86Proof.ValFlatTemplatesMemMove

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x : UInt64}
  {xs : NativeLower.Code} {r b z : X86Reg} {off : Int}

def Input (c : NativeLower.Ctx) (u : MVReg) (b : X86Reg) : Prop :=
  c.reg u = .ok (.x86Gpr b) ∧ reg b ≠ .r11 ∧ reg b ≠ .rsp

/-- After reloading operands, the effective address of each form.
Relocations are measured before adding the load bias. -/
inductive Operand (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (a : IntRegs) (c : NativeLower.Ctx) : AddrMode → U64 → Prop
  | baseDisp {u b} (src : Input c u b) (d : Int) :
      Operand view l f base a c (.baseDisp u d) (a.gpr.get (reg b) + Bits.ofInt 64 d)
  | sib {u t b z k} (left : Input c u b) (right : Input c t z)
      (scaleOK : [1,2,4,8].contains k = true) (d : Int) :
      Operand view l f base a c (.sib u t k d)
        (a.gpr.get (reg b) + a.gpr.get (reg z) * BitVec.ofNat 64 k + Bits.ofInt 64 d)
  | stack {id n} (slot : c.stackOff id = .ok n) (d : Int) :
      Operand view l f base a c (.stackSlot id d)
        (a.gpr.get .rsp + Bits.ofInt 64 (Int.ofNat n + d))
  | rip {id d target} (hit : ∀ i, address view l f i (.static id d) = some target) :
      Operand view l f base a c (.ripStatic id d) (BitVec.ofNat 64 base + Bits.ofInt 64 target)

structure Sources (view : ElfView) (l : FlatLayout) (base : Nat) (s : MSSACore)
    (a : IntRegs) (c : NativeLower.Ctx) (mode : AddrMode) : Prop where
  regs : ∀ u ∈ mode.regs, ∃ b w, Input c u b ∧ s.word u = some w ∧ a.gpr.get (reg b) = w.toBitVec
  stack : ∀ id d loc sz, mode = .stackSlot id d → s.stackSlots.lookup id = some (loc,sz) →
    ∃ n b, c.stackOff id = .ok n ∧ Live s.heap loc b ∧ b.baseAddr = (a.gpr.get .rsp).toNat + n
  static : ∀ id d loc, mode = .ripStatic id d → s.heap.staticLocs.lookup id = some loc →
    ∃ b t q, Live s.heap loc b ∧ l.heap.staticLocs.lookup id = some q ∧
      l.heap.getBlock q = some t ∧ b.baseAddr = base + t.baseAddr

theorem Sources.operand (src : Sources view l base s a c mode)
    (eq : evalAddr s mode = some x) : Operand view l f base a c mode x.toBitVec := by
  cases mode with
  | baseDisp u d =>
    obtain ⟨b,w,regU,get,val⟩ := src.regs u (.head _)
    rw [evalAddr_baseDisp get] at eq
    cases eq
    rw [UInt64.toBitVec_add,← val,bitDisp]
    exact .baseDisp regU d
  | sib u t k d =>
    obtain ⟨b,w,regU,get,val⟩ := src.regs u (.head _)
    obtain ⟨z,y,regT,read,vz⟩ := src.regs t (.tail _ (.head _))
    have valid : [1,2,4,8].contains k = true := by
      cases hk : [1,2,4,8].contains k with
      | true => rfl
      | false => rw [evalAddr,hk] at eq; contradiction
    rw [evalAddr_sib get read valid] at eq
    cases eq
    rw [UInt64.toBitVec_add,UInt64.toBitVec_add,UInt64.toBitVec_mul,← val,← vz,
      UInt64.toBitVec_ofNat',bitDisp]
    exact .sib regU regT valid d
  | stackSlot id d =>
    rw [evalAddr] at eq
    obtain ⟨⟨loc,sz⟩,get,more⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨n,b,slot,live,bp⟩ := src.stack id d loc sz rfl get
    simp only [mssaBits,live.1,bind,Option.bind_some,Nat.zero_le,guard,↓reduceIte,pure,
      Nat.add_zero,Option.some.injEq] at more
    subst x
    rw [bp,UInt64.toBitVec_add,bitDisp,UInt64.toBitVec_ofNat',BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
    simpa only [Bits.ofInt,BitVec.ofInt_add,Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
      using Operand.stack (view := view) (l := l) (f := f) (base := base) (a := a) slot d
  | ripStatic id d =>
    rw [evalAddr] at eq
    obtain ⟨loc,get,more⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨b,t,q,live,find,hit,bp⟩ := src.static id d loc rfl get
    simp only [mssaBits,live.1,bind,Option.bind_some,Nat.zero_le,guard,↓reduceIte,pure,
      Nat.add_zero,Option.some.injEq] at more
    subst x
    have target (i) : address view l f i (.static id d) = some (Int.ofNat t.baseAddr + d) := by
      simp only [address,find,hit,bind,Option.bind_some,pure]
    rw [bp,UInt64.toBitVec_add,bitDisp,UInt64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
    simpa only [Bits.ofInt,BitVec.ofInt_add,Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
      using Operand.rip (base := base) (a := a) (c := c) target

def Kept (a b : IntRegs) := ∀ g, g ≠ Gpr.r10 → g ≠ Gpr.r11 → b.gpr.get g = a.gpr.get g

theorem disp (off : Int) : Bits.ofNat 64 (NativeLower.disp .x86_64 off) = Bits.ofInt 64 off :=
  bitDisp off

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

private theorem large {u : U64} (ne : reg b ≠ .r11) (val : a.gpr.get (reg b) = u)
    (win : Window view p l f i j (NativeLower.literal (.x86Gpr .r11) (NativeLower.disp .x86_64 off)
      ++ [.x (.leaSib .r10 b .r11 1 0)]))
    (k : ∀ t : IntRegs, t.rip = pc view base j → t.gpr.get .r10 = u + Bits.ofInt 64 off →
      Kept a t → Block h.config fp W goal Q t v) : Block h.config fp W goal Q a v := by
  obtain ⟨_,lit,add⟩ := win.split
  refine literal ready code rip lit fun flags =>
    leaSib ready code (a := {a.set .r11 (Bits.ofNat 64 (NativeLower.disp .x86_64 off))
      with flags, rip := _}) rfl (by decide) add (k _ rfl ?_ ?_)
  · change ((a.gpr.set .r11 _).set .r10 _).get .r10 = _
    rw [Table.get_set_self]
    change (a.gpr.set .r11 _).get (reg b) + (a.gpr.set .r11 _).get .r11 * 1#64 + 0#64 = _
    simp [Table.get_set',ne,val,disp]
  · intro g h₁ h₂
    change ((a.gpr.set .r11 _).set .r10 _).get g = _
    simp only [Table.get_set',ite_eq_right h₁,ite_eq_right h₂]


omit ready code rip in
private theorem keepSet (a : IntRegs) (val target : U64) :
    Kept a {a.set .r10 val with rip := target} := by
  intro g h _
  exact (Table.get_set' ..).trans (ite_eq_right h)

theorem form {u : U64} (arch : c.arch = .x86_64)
    (oper : Operand view l f base a c mode u)
    (lower : NativeLower.addr c mode (.x86Gpr .r10) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ t : IntRegs, t.rip = pc view base j → t.gpr.get .r10 = u →
      Kept a t → Block h.config fp W goal Q t v) : Block h.config fp W goal Q a v := by
  cases oper with
  | rip hit =>
    cases lower
    exact leaRip ready code rip win (r := .r10) rfl (hit i)
      (k _ rfl (Table.get_set_self ..) (keepSet _ _ _))
  | @stack id n slot d =>
    rw [NativeLower.addr,slot,arch] at lower
    cases lower
    have same : Bits.ofInt 64 (Int.ofNat (NativeLower.disp .x86_64 (Int.ofNat n + d))) =
        Bits.ofInt 64 (Int.ofNat n + d) := by
      rw [Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
      exact disp _
    refine leaBase ready code rip win (k _ rfl ?_ (keepSet _ _ _))
    exact (Table.get_set_self ..).trans (congrArg (a.gpr.get .rsp + ·) same)
  | @baseDisp u b src d =>
    simp only [NativeLower.addr,src.1,arch,bind,Except.bind,pure] at lower
    split at lower
    · rename_i zero
      subst d
      refine mov ready code rip lower win (k _ rfl ?_ (keepSet _ _ _))
      rw [show Bits.ofInt 64 0 = 0#64 by rfl,BitVec.add_zero]
      exact Table.get_set_self ..
    split at lower
    · cases lower
      exact leaBase ready code rip win (k _ rfl (Table.get_set_self ..) (keepSet _ _ _))
    cases lower
    exact large ready code rip src.2.1 rfl win k
  | @sib u t b z scale left right valid d =>
    have ne : (scale == 16) = false := by
      simp at valid
      rcases valid with rfl|rfl|rfl|rfl <;> rfl
    simp only [NativeLower.addr,left.1,right.1,arch,bind,Except.bind,pure,ne,
      Bool.false_eq_true,↓reduceIte] at lower
    split at lower
    · cases lower
      exact leaSib ready code rip valid win (k _ rfl (Table.get_set_self ..) (keepSet _ _ _))
    cases lower
    rw [List.append_assoc] at win
    obtain ⟨mid,pre,tail⟩ := win.split
    refine leaSib ready code rip valid pre ?_
    let val := a.gpr.get (reg b) + a.gpr.get (reg z) * BitVec.ofNat 64 scale
    let a' := {a.set .r10 (val + 0#64) with rip := pc view base mid}
    have hv : a'.gpr.get (reg .r10) = val := by
      change (a.gpr.set .r10 (val + 0#64)).get .r10 = _
      rw [Table.get_set_self,BitVec.add_zero]
    refine large ready code (a := a') rfl (by decide) hv tail fun t next got kept =>
      k t next got fun g hg hg' => (kept g hg hg').trans (keepSet _ _ _ g hg hg')

end LambekX86Proof.Flat.Mem
