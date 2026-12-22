import LambekX86Proof.ValFlatTemplatesMemWP

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {src dst : NativeLower.Base}
  {m x : Nat} {y : U64} {old : List Byte} {s : MSSACore} {loc : AllocLoc}

def baseReg : NativeLower.Base → X86Reg
  | .ptr (.x86Gpr r) => r
  | .incoming => .rbp
  | _ => .rsp

def offset (b : NativeLower.Base) (n : Nat) :=
  if b == .incoming then n + 16 else n

def slotAddr (a : IntRegs) (b : NativeLower.Base) (n : Nat) :=
  plus a (baseReg b) (offset b n)

def readSlot (r : X86Reg) (b : NativeLower.Base) (n : Nat) : NativeLower.Code :=
  [.x (.loadMem .u64 r (baseReg b) ↑(offset b n))]

def writeSlot (r : X86Reg) (b : NativeLower.Base) (n : Nat) : NativeLower.Code :=
  [.x (.storeMem .u64 (baseReg b) ↑(offset b n) r)]

theorem memCopyCode (lower : NativeLower.memCopy .x86_64 src m dst n 8 = .ok xs) :
    xs = readSlot .r11 src m ++ writeSlot .r11 dst n := by
  cases lower
  rfl

theorem slotStable (safe : reg (baseReg dst) ≠ .r11) :
    slotAddr (a.set .r11 y) dst n = slotAddr a dst n := by
  simp only [slotAddr,plus,IntRegs.set,Table.get_set',ite_eq_right safe]

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip


theorem memCopy (lower : NativeLower.memCopy .x86_64 src m dst n 8 = .ok xs)
    (win : Window view p l f i j xs)
    (legal : Legal .u64 (slotAddr a src m))
    (held : PointsTo v.kernel.space fp v.mem .read (slotAddr a src m).toNat y.toBytes)
    (safe : reg (baseReg dst) ≠ .r11)
    (slot : Slot fp v (slotAddr a dst n) old) (apart : v.kernel.space.Apart)
    (k : PointsTo v.kernel.space fp (storeAt v (slotAddr a dst n) y).mem .read
        (slotAddr a dst n).toNat y.toBytes →
      Block h.config fp W goal Q {a.set .r11 y with rip := pc view base j}
        (storeAt v (slotAddr a dst n) y)) : Block h.config fp W goal Q a v := by
  rw [memCopyCode lower] at win
  obtain ⟨mid,hd,tl⟩ := win.split
  refine loadWord ready code rip (r := .r11) (b := baseReg src) (off := offset src m)
    hd legal (y := y) held ?_
  have eq := slotStable (a := a) (n := n) (y := y) safe
  refine saveWord ready code rfl (r := .r11) (b := baseReg dst) (off := offset dst n)
    tl (old := old) (show Slot fp v (slotAddr (a.set .r11 y) dst n) old from eq.symm ▸ slot) ?_
  change Block _ _ _ _ _ _ (storeAt v (slotAddr (a.set .r11 y) dst n)
    ((a.set .r11 y).gpr.get .r11))
  rw [eq,show (a.set .r11 y).gpr.get .r11 = y from Table.get_set_self ..]
  exact k (slot.saved apart y)

omit ready code rip in
theorem toMemCode (arch : c.arch = .x86_64) (home : c.h[x]?.join = some loc)
    (scalar : (∃ r, loc = .reg (.x86Gpr r)) ∨ (∃ k w, loc = .spill k .gpr w) ∨
      (∃ q, loc = .remat q ∧ immutableRemat q = true))
    (lower : NativeLower.toMem c x dst n .gpr = .ok xs) :
    (∃ r, loc = .reg (.x86Gpr r) ∧ xs = writeSlot r dst n) ∨
    (∃ pre, NativeLower.reloadCode c x (.x86Gpr .r11) = .ok pre ∧
      xs = pre ++ writeSlot .r11 dst n) := by
  rw [NativeLower.toMem,regAt,home,arch] at lower
  rcases scalar with ⟨r,rfl⟩|⟨k,w,rfl⟩|⟨q,rfl,good⟩
  · cases lower; exact .inl ⟨r,rfl,rfl⟩
  · right
    obtain ⟨off,hit,done⟩ := bindOk lower
    rw [NativeLower.copyValue,arch] at done
    cases done
    refine ⟨readSlot .r11 .sp off,?_,rfl⟩
    rw [NativeLower.reloadCode,home]
    simp only [hit,bindPure,pure]
    rfl
  · right
    cases q <;> try contradiction
    all_goals
      obtain ⟨pre,hit,done⟩ := bindOk lower
      cases done
      exact ⟨pre,hit,rfl⟩

theorem toMem (arch : c.arch = .x86_64) (home : c.h[x]?.join = some loc)
    (source : HomeRel fp v a s c.fr (a.gpr.get .rsp).toNat y loc)
    (imm : ∀ q, loc = .remat q → immutableRemat q = true)
    (syms : Symbols view l f base s) (slots : Spills fp v a c.fr)
    (lower : NativeLower.toMem c x dst n .gpr = .ok xs)
    (win : Window view p l f i j xs) (safe : reg (baseReg dst) ≠ .r11)
    (slot : Slot fp v (slotAddr a dst n) old) (apart : v.kernel.space.Apart)
    (k : ∀ t : IntRegs, t.rip = pc view base j →
      (∀ r, r ≠ .r11 → t.gpr.get r = a.gpr.get r) →
      PointsTo v.kernel.space fp (storeAt v (slotAddr a dst n) y).mem .read
        (slotAddr a dst n).toNat y.toBytes →
      Block h.config fp W goal Q t (storeAt v (slotAddr a dst n) y)) :
    Block h.config fp W goal Q a v := by
  have scalar : (∃ r, loc = .reg (.x86Gpr r)) ∨ (∃ k w, loc = .spill k .gpr w) ∨
      (∃ q, loc = .remat q ∧ immutableRemat q = true) := by
    cases loc with
    | reg r => cases r <;> try contradiction
               exact .inl ⟨_,rfl⟩
    | spill k b w => cases b <;> try contradiction
                     exact .inr (.inl ⟨_,_,rfl⟩)
    | remat q => exact .inr (.inr ⟨q,rfl,imm q rfl⟩)
  rcases toMemCode arch home scalar lower with ⟨r,rfl,rfl⟩|⟨pre,first,rfl⟩
  · change a.gpr.get (reg r) = y at source
    subst y
    exact saveWord ready code rip (r := r) (b := baseReg dst) (off := offset dst n) win slot
      (k _ rfl (fun _ _ => rfl) (slot.saved apart _))
  obtain ⟨_,hd,tl⟩ := win.split
  refine reloadCode ready code rip home source imm syms slots first hd fun flags => ?_
  have eq := slotStable (a := a) (n := n) (y := y) safe
  refine saveWord ready code rfl (r := .r11) (b := baseReg dst) (off := offset dst n)
    tl (old := old) (show Slot fp v (slotAddr (a.set .r11 y) dst n) old from eq.symm ▸ slot) ?_
  change Block _ _ _ _ _ _ (storeAt v (slotAddr (a.set .r11 y) dst n)
    ((a.set .r11 y).gpr.get .r11))
  rw [eq,show (a.set .r11 y).gpr.get .r11 = y from Table.get_set_self ..]
  exact k _ rfl (fun _ ne => (Table.get_set' ..).trans (ite_eq_right ne)) (slot.saved apart _)

end LambekX86Proof.Flat.Mem
