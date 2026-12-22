import LambekX86Proof.ValFlatTemplatesMemCopy

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {sp x y : U64} {size captures : Nat} {b : IntRegs} {out : V}
  {c : NativeLower.Ctx} {xs : NativeLower.Code}

/-- A physical scalar home. Stack addresses are relative to one fixed SP. -/
inductive Cell where
  | cpu (r : X86Reg)
  | stack (off : Nat)

def physical (stage captures : Nat) : NativeLower.HomeSlot → Option Cell
  | .reg (.x86Gpr r) => some (.cpu r)
  | .mem n => some (.stack n)
  | .capture n => some (.stack (captures+n))
  | .temp => some (.stack stage)
  | _ => none

def cellAddr (sp : U64) (n : Nat) := sp + Bits.ofInt 64 (↑n)

def Contains (fp : Footprint) (sp : U64) (a : IntRegs) (v : V) (x : U64) : Cell → Prop
  | .cpu r => a.gpr.get (reg r) = x
  | .stack n => PointsTo v.kernel.space fp v.mem .read (cellAddr sp n).toNat x.toBytes

def Fits (size : Nat) : Cell → Prop
  | .cpu r => reg r ≠ .rsp
  | .stack n => n%8 = 0 ∧ n+8 ≤ size

def Distinct : Cell → Cell → Prop
  | .cpu r,.cpu t => reg r ≠ reg t
  | .stack n,.stack m => n ≠ m
  | _,_ => True

def Clear (s d u : Cell) :=
  Distinct u d ∧ ∀ i j, s = .stack i → d = .stack j → Distinct u (.cpu .r11)

structure Arena (view : ElfView) (base : Nat) (fp : Footprint) (sp : U64) (size : Nat)
    (a : IntRegs) (v : V) : Prop where
  text : Code view base fp v
  apart : v.kernel.space.Apart
  fixed : a.gpr.get .rsp = sp
  aligned : sp.toNat % 8 = 0
  low : sp.toNat + size ≤ 2^47
  below : base + view.baseVaddr + view.textBytes.length ≤ sp.toNat
  room : Scratch fp v sp.toNat (sp.toNat + size)

variable {s d u : Cell} {r : X86Reg} {m : Nat}

theorem cellNat (low : sp.toNat + size ≤ 2^47) (ok : Fits size (.stack n)) :
    (cellAddr sp n).toNat = sp.toNat + n := by
  rw [cellAddr,Bits.toNat,Bits.ofInt,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (sp.toNat + n%2^64)%2^64 = _
  unfold Fits at ok
  omega

theorem Arena.slot (ar : Arena view base fp sp size a v) (ok : Fits size (.stack n)) :
    ∃ old, Slot fp v (cellAddr sp n) old := by
  have eq := cellNat ar.low ok
  have := ar.low
  have := ar.aligned
  unfold Fits at ok
  obtain ⟨bs,len,rd,wr⟩ := ar.room.slotBytes (j := sp.toNat+n) 8 (by omega) (by omega)
  exact ⟨bs,by constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega⟩

theorem Arena.set (ar : Arena view base fp sp size a v) (safe : reg r ≠ .rsp)
    {pc' : U64} : Arena view base fp sp size {a.set (reg r) y with rip := pc'} v :=
  {ar with fixed := ((Table.get_set' ..).trans (ite_eq_right (Ne.symm safe))).trans ar.fixed}

theorem Arena.write (ar : Arena view base fp sp size a v) (ok : Fits size (.stack n))
    {pc' : U64} : Arena view base fp sp size {a with rip := pc'}
      (storeAt v (cellAddr sp n) y) := by
  have sep := Nat.le_trans ar.below (Nat.le_add_right sp.toNat n)
  rw [← cellNat ar.low ok] at sep
  exact {ar with room := ar.room.changeMem _, text :=
    ⟨ar.text.text.store_outside ar.apart (.inl sep),ar.text.low⟩}

theorem Contains.set (val : Contains fp sp a v x u) (ne : Distinct u (.cpu r))
    {pc' : U64} : Contains fp sp {a.set (reg r) y with rip := pc'} v x u := by
  cases u with
  | cpu t => exact ((Table.get_set' ..).trans (ite_eq_right ne)).trans val
  | stack => exact val

theorem Contains.write (val : Contains fp sp a v x u) (ar : Arena view base fp sp size a v)
    (src : Fits size u) (dst : Fits size (.stack n)) (ne : Distinct u (.stack n))
    {pc' : U64} : Contains fp sp {a with rip := pc'} (storeAt v (cellAddr sp n) y) x u := by
  cases u with
  | cpu => exact val
  | stack m =>
    unfold Contains at val ⊢
    refine val.store_outside ar.apart ?_
    rw [toBytes8,toBytes8,cellNat ar.low src,cellNat ar.low dst]
    unfold Fits at src dst
    unfold Distinct at ne
    omega

def operation : Cell → Cell → NativeLower.Result NativeLower.Code
  | .cpu r,.cpu t => NativeLower.mov (.x86Gpr t) (.x86Gpr r)
  | .stack n,.cpu t => .ok (readSlot t .sp n)
  | .cpu r,.stack n => .ok (writeSlot r .sp n)
  | .stack m,.stack n => NativeLower.memCopy .x86_64 .sp m .sp n 8

theorem emitHomeCode {fromHome toHome : NativeLower.HomeSlot} (arch : c.arch = .x86_64)
    (src : physical c.fr.stage captures fromHome = some s)
    (dst : physical c.fr.stage captures toHome = some d) :
    NativeLower.emitHome c captures (fromHome,toHome,.gpr) = operation s d := by
  cases fromHome
  all_goals first | cases src | (rename_i t; cases t <;> cases src)
  all_goals cases toHome
  all_goals first | cases dst | (rename_i t; cases t <;> cases dst)
  all_goals simp only [NativeLower.emitHome,arch,NativeLower.copyValue] <;> rfl

end LambekX86Proof.Flat.Mem
