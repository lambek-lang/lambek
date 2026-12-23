import LambekX86Proof.ValFlatStep
import LambekX86Proof.RuntimeStart

namespace LambekX86Proof.Flat
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {base off n dest : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {p : MSSAProg} {site : FlatSite} {ω : Type} {W : World interface ω}
  {e h launch} {goal : TraceSpec interface} {Q : Post} {sp target delta : U64}

theorem cond_inverse (c : CondCode) (flags : _root_.X86.Flags) :
    (cond (NativeLower.inverse c)).holds flags = (!(cond c).holds flags) := by
  cases c <;> simp only [NativeLower.inverse, cond, Insn.Cond.holds, Bool.not_not] <;>
    cases flags.sf <;> cases flags.of <;> cases flags.zf <;> rfl

/-- Relative displacements cancel the load bias even for backward branches. -/
theorem relocated (view : ElfView) (base next dest : Nat) :
    pc view base next + Bits.ofInt 64 (Int.ofNat (origin view + dest) -
      Int.ofNat (origin view + next)) = pc view base dest := by
  have eq (k : Nat) : pc view base k =
      BitVec.ofNat 64 base + BitVec.ofNat 64 (origin view + k) := by
    simp only [pc, origin, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
  rw [eq, eq, Bits.ofInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (origin view + next)),
    ← BitVec.sub_eq_add_neg, BitVec.sub_add_cancel]

theorem tableDisplacement (table addr : Nat)
    (fits : LambekBackend.X86.fits32 (Int.ofNat addr - Int.ofNat table) = true) :
    (Bits.ofInt 32 (Int.ofNat addr - Int.ofNat table)).signExtend 64 =
      Bits.ofInt 64 (Int.ofNat addr - Int.ofNat table) := by
  have range := of_decide_eq_true fits
  unfold Bits.ofInt
  unfold BitVec.signExtend
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

theorem siteLow {i : Instr} (c : SiteAt view p base a site i) (code : Code view base fp v) :
    (pc view base (site.off + site.len)).toNat < 2^47 := by
  obtain ⟨len, _, _⟩ := c.ins
  have pos : site.len ≠ 0 := by
    obtain ⟨l,f,eq,hf,hs,_⟩ := c.checked
    obtain ⟨_,_,_,decode⟩ := checkFlatX86_site c.valid eq hf hs
    intro zero
    rw [zero, List.take_zero] at decode
    contradiction
  rw [List.length_take, List.length_drop] at len
  have bound := code.low
  unfold pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
include ready code

theorem padding (bytes : checkScript view off (List.replicate n (1,.move .nop)) = true)
    (rip : a.rip = pc view base off)
    (k : Block h.config fp W goal Q {a with rip := pc view base (off+n)} v) :
    Block h.config fp W goal Q a v := by
  induction n generalizing off a with
  | zero => rw [Nat.add_zero, ← rip] at k; exact k
  | succ n ih =>
    rw [List.replicate_succ] at bytes
    obtain ⟨ins, tail⟩ := checkScript_cons.mp bytes
    refine .compute (ins.fetch code rip ready rfl) fun _ _ _ _ _ => .nop (ih tail rfl ?_)
    rw [show off+1+n = off+n.succ by omega]
    exact k

theorem jump (c : SiteAt view p base a site (.branch (.jmp .b64 delta)))
    (link : pc view base (site.off+site.len) + delta = target) (low : target.toNat < 2^47)
    (k : Block h.config fp W goal Q {a with rip := target} v) :
    Block h.config fp W goal Q a v := by
  subst target
  exact .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ _ _ => .jmp low k

theorem branch {cc : CondCode} {test inv : Bool}
    (c : SiteAt view p base a site
      (.branch (.jcc (cond (if inv then NativeLower.inverse cc else cc)) .b64 delta)))
    (flags : (cond cc).holds a.flags = test)
    (link : pc view base (site.off+site.len) + delta = target) (low : target.toNat < 2^47)
    (taken : test ≠ inv → Block h.config fp W goal Q {a with rip := target} v)
    (skip : test = inv →
      Block h.config fp W goal Q {a with rip := pc view base (site.off+site.len)} v) :
    Block h.config fp W goal Q a v := by
  subst target
  have eq : (cond (if inv then NativeLower.inverse cc else cc)).holds a.flags = (test != inv) := by
    cases inv <;> simp [cond_inverse, flags]
  exact .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ _ _ =>
    .jccOf eq low (fun h => taken (bne_iff_ne.mp h)) (fun h => skip (by simpa using h))

theorem indirectJump {g : Gpr} (c : SiteAt view p base a site
      (.branch (.jmpIndirect .tracked .b64 (.reg (.low g)))))
    (link : a.gpr.get g = target) (low : target.toNat < 2^47)
    (k : Block h.config fp W goal Q {a with rip := target} v) :
    Block h.config fp W goal Q a v := by
  subst target
  exact .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ _ _ => .jmpIndirect low k

theorem invoke {old} (c : SiteAt view p base a site (.branch (.call .b64 delta)))
    (link : pc view base (site.off+site.len) + delta = target) (low : target.toNat < 2^47)
    (slot : Slot fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : let ret := pc view base (site.off+site.len)
         let y := storeAt v sp ret
         ReturnSlot fp y sp ret →
           Block h.config fp W goal Q {a.set .rsp sp with rip := target} y) :
    Block h.config fp W goal Q a v := by
  subst target
  exact .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ pl rs =>
    .call pl rs slot.aligned slot.low rsp slot.write slot.size low
      (k ⟨slot.aligned,slot.low,slot.saved apart _,siteLow c code⟩)

theorem invokeIndirect {old} {g : Gpr} (c : SiteAt view p base a site
      (.branch (.callIndirect .tracked .b64 (.reg (.low g)))))
    (link : a.gpr.get g = target) (low : target.toNat < 2^47)
    (slot : Slot fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : let ret := pc view base (site.off+site.len)
         let y := storeAt v sp ret
         ReturnSlot fp y sp ret →
           Block h.config fp W goal Q {a.set .rsp sp with rip := target} y) :
    Block h.config fp W goal Q a v := by
  subst target
  exact .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ pl rs =>
    .callIndirect pl rs slot.aligned slot.low rsp slot.write slot.size low
      (k ⟨slot.aligned,slot.low,slot.saved apart _,siteLow c code⟩)

theorem returnTo (c : SiteAt view p base a site ret.2)
    (rsp : a.gpr.get .rsp = sp) (slot : ReturnSlot fp v sp target)
    (k : Block h.config fp W goal Q {a.set .rsp (sp+8#64) with rip := target} v) :
    Block h.config fp W goal Q a v :=
  .compute (c.ins.fetch code c.here ready rfl) fun _ _ _ pl rs =>
    .ret pl rs slot.aligned slot.low rsp slot.held slot.valid k

theorem saveBase {old} (ins : At view off n (.stack (.push .b64 (.reg (.low .rbp)))))
    (rip : a.rip = pc view base off) (slot : Slot fp v sp old)
    (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : let y := storeAt v sp (a.gpr.get .rbp)
         PointsTo y.kernel.space fp y.mem .read sp.toNat (a.gpr.get .rbp).toBytes →
           Block h.config fp W goal Q {a.set .rsp sp with rip := pc view base (off+n)} y) :
    Block h.config fp W goal Q a v :=
  .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
    .push pl rs slot.aligned slot.low rsp slot.write slot.size (k (slot.saved apart _))

theorem epilogue {m : Nat} {saved : U64}
    (bytes : checkScript view off
      [(m, movR .b64 .rsp .rbp), (n, .stack (.pop .b64 (.reg (.low .rbp)))), ret] = true)
    (rip : a.rip = pc view base off) (bp : a.gpr.get .rbp = sp)
    (held : PointsTo v.kernel.space fp v.mem .read sp.toNat saved.toBytes)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (slot : ReturnSlot fp v (sp+8#64) target)
    (k : ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = sp + 8#64 + 8#64 →
      b.gpr.get .rbp = saved → b.gpr.get .rax = a.gpr.get .rax → Q b v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨mov, more⟩ := checkScript_cons.mp bytes
  obtain ⟨pop, more⟩ := checkScript_cons.mp more
  obtain ⟨leave, _⟩ := checkScript_cons.mp more
  exact .compute (mov.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rsp (.reg (.low .rbp))
      (.compute (pop.fetch code rfl ready rfl) fun _ _ _ pl rs =>
        .pop pl rs aligned low bp held (doRet ready leave code rfl rfl slot (k _ rfl rfl rfl rfl)))

/-- The wrapper reads the result word from its own frame, before releasing it. -/
theorem sretLoad {disp result : U64}
    (ins : At view off n (getWord .rax (addr .rsp disp)))
    (rip : a.rip = pc view base off) (resultAddr : a.gpr.get .rsp + disp = sp)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (held : PointsTo v.kernel.space fp v.mem .read sp.toNat result.toBytes)
    (k : Block h.config fp W goal Q {a.set .rax result with rip := pc view base (off+n)} v) :
    Block h.config fp W goal Q a v := by
  refine .compute (ins.fetch code rip ready rfl) fun _ _ _ pl rs =>
    .loadMem pl rs (.inr rfl) ?_ low .b64 aligned held k
  rw [WpEnv.scalarAddr_base]
  exact resultAddr

omit ready code in
theorem frameRoundDown {x align : U64}
    (power : align.toNat.IsPowerOfTwo) (multiple : 16 ∣ align.toNat)
    (aligned : x.toNat % 16 = 0) :
    (x &&& -align).toNat % align.toNat = 0 ∧
      ∃ pad, pad ≤ align.toNat - 16 ∧ (x &&& -align).toNat + pad = x.toNat := by
  have split := roundDown x align power
  have div := Nat.mod_add_div x.toNat align.toNat
  have eq : (x &&& -align).toNat = align.toNat * (x.toNat / align.toNat) := by omega
  have lt := Nat.mod_lt x.toNat (Nat.pos_of_isPowerOfTwo power)
  have rem := (Nat.mod_mod_of_dvd x.toNat multiple).trans aligned
  exact ⟨by rw [eq, Nat.mul_mod_right], _, by omega, split⟩

theorem alignFrame {align : U64}
    (ins : At view off n (opI .and .b64 .rsp (-align)))
    (rip : a.rip = pc view base off)
    (power : align.toNat.IsPowerOfTwo) (multiple : 16 ∣ align.toNat)
    (aligned : (a.gpr.get .rsp).toNat % 16 = 0)
    (k : ∀ b : IntRegs, b.rip = pc view base (off+n) →
      (b.gpr.get .rsp).toNat % align.toNat = 0 →
      (∃ pad, pad ≤ align.toNat - 16 ∧ (b.gpr.get .rsp).toNat + pad = (a.gpr.get .rsp).toNat) →
      (∀ r, r ≠ .rsp → b.gpr.get r = a.gpr.get r) → Block h.config fp W goal Q b v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨al, pad⟩ := frameRoundDown power multiple aligned
  refine .sets (ins.fetch code rip ready rfl) (.aluScalar .and .b64 .rsp (.imm (-align)))
    fun _ => k _ rfl al pad ?_
  intro r ne
  simp [IntRegs.set, Table.get_set', ne]

omit ready code in
theorem transientSlot {heap map top depth}
    (room : LambekX86Proof.StackRoom fp v heap map top) (aligned : top % 8 = 0)
    (bound : depth + 8 ≤ headroom) (multiple : depth % 8 = 0) :
    let ptr := stackAt top (depth+8)
    (∃ old, Slot fp v ptr old) ∧ ptr + 8#64 = stackAt top depth ∧
    ∀ l b, Live heap l b → ∀ j, HeapMap.holds b (map l) j → j < ptr.toNat ∨ ptr.toNat + 8 ≤ j := by
  have low := room.low
  unfold taskSize pageBytes at low
  have enough := room.headroom
  unfold headroom at bound
  have address : (stackAt top (depth+8)).toNat = top-(depth+8) := Nat.mod_eq_of_lt (by omega)
  obtain ⟨bs,len,rd,wr⟩ := room.pushes.slotBytes (j := top-(depth+8)) 8 (by omega) (by omega)
  refine ⟨⟨bs,?_⟩,?_,?_⟩
  · constructor <;> first | exact len | rw [address]; assumption | rw [address]; omega
  · change BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = BitVec.ofNat 64 _
    rw [← BitVec.ofNat_add, show top-(depth+8)+8 = top-depth by omega]
  · intro l b live j held
    have := room.separate l b live j held
    rw [address]
    omega

end LambekX86Proof.Flat
