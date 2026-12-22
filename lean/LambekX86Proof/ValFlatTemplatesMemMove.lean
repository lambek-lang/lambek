import LambekX86Proof.ValFlatTemplatesMemAccess

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {r b z : X86Reg} {off : Int} {xs : NativeLower.Code}

theorem bitDisp (d : Int) :
    (mssaImm d).toBitVec = Bits.ofInt 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, mssaImm, UInt64.toNat_ofNat', Bits.ofInt, BitVec.toNat_ofInt]
  apply Nat.mod_eq_of_lt
  change (d % (2^64 : Nat)).toNat < 2^64
  omega

theorem shift (x : U64) (sc : LambekBackend.X86.Scale) :
    x <<< (scale sc).shift = x * BitVec.ofNat 64 (2^(scale sc).shift) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^(scale sc).shift < 2^64 by cases sc <;> decide)]

def sc : Nat → LambekBackend.X86.Scale
  | 2 => .two | 4 => .four | 8 => .eight | _ => .one

theorem scales {s : Nat} (valid : [1,2,4,8].contains s = true) :
    2 ^ (scale (sc s)).shift = s := by
  simp at valid
  rcases valid with rfl|rfl|rfl|rfl <;> rfl

theorem Window.relative {q : RelocTarget} {k : LambekBackend.X86.RelOp} {ins : PhysInstr}
    (win : Window view p l f i j [.x ins])
    (lower : LambekBackend.X86.lower none ins = .scalar (.rel k q [] [])) :
    ∃ n, FlatSite.mk i n (.rel k q) ∈ f.sites ∧ i+n = j := by
  obtain ⟨t,eq,sl,stop⟩ := win.singleton
  rw [template,lower] at eq
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  let len := k.bytes.length+4
  change Slice _ _ _ [(len,.rel k q)] at sl
  exact ⟨_,sl [] len _ [] rfl,stop⟩

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem mov {sz} (lower : NativeLower.mov (.x86Gpr r) (.x86Gpr b) sz = .ok xs)
    (win : Window view p l f i j xs)
    (k : Block h.config fp W goal Q
      {a.set (reg r) (a.gpr.get (reg b)) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  unfold NativeLower.mov at lower
  split at lower
  · rename_i eq
    cases NativeReg.x86Gpr.inj (eq_of_beq eq)
    cases lower
    rw [← win.empty,← rip] at k
    simpa [IntRegs.set,Table.set_get] using k
  cases lower
  obtain ⟨_,ins,rfl⟩ := win.plain (z := .rr .mov .u64 r b) rfl rfl
    (ins := movR .b64 (reg r) (reg b))
  exact .compute (ins.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 (reg r) (.reg (.low (reg b))) k

theorem literal (win : Window view p l f i j (NativeLower.literal (.x86Gpr r) n))
    (k : ∀ flags, Block h.config fp W goal Q
      {a.set (reg r) (Bits.ofNat 64 n) with rip := pc view base j, flags} v) :
    Block h.config fp W goal Q a v := by
  simp only [NativeLower.literal,NativeLower.xv,List.map_cons,List.map_nil] at win
  split at win
  · rename_i eq
    cases eq_of_beq eq
    obtain ⟨_,ins,rfl⟩ := win.extraOp (ins := clear (reg r)) rfl
    exact .sets (ins.fetch code rip ready rfl) .xor32 k
  split at win
  · rename_i bound
    obtain ⟨_,ins,rfl⟩ := win.extraOp (ins := imm (reg r) (UInt32.ofNat n).toBitVec) rfl
    have val : Bits.zext 64 (UInt32.ofNat n).toBitVec = Bits.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      simp only [Bits.zext,BitVec.toNat_setWidth,UInt32.toNat_toBitVec,
        UInt32.toNat_ofNat',Nat.mod_eq_of_lt bound,Bits.ofNat,BitVec.toNat_ofNat]
    rw [← val] at k
    exact .sets (ins.fetch code rip ready rfl) .movImm32 k
  obtain ⟨_,ins,rfl⟩ := win.plain (z := .movabs r (UInt64.ofNat n)) rfl
    (ins := .move (.mov .b64 (.reg (.low (reg r)) (.imm (UInt64.ofNat n).toBitVec)))) rfl
  exact .sets (ins.fetch code rip ready rfl) .movImm k

theorem leaBase (win : Window view p l f i j [.x (.leaDisp r b off)])
    (k : Block h.config fp W goal Q
      {a.set (reg r) (a.gpr.get (reg b) + Bits.ofInt 64 off) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,ins,rfl⟩ := win.plain (z := .mem .lea .u64 r b off) rfl
    (ins := .move (.lea .b64 (reg r) (memory b none (Bits.ofInt 64 off)))) rfl
  exact .compute (ins.fetch code rip ready rfl) fun _ _ _ _ _ => .leaBase k

theorem leaSib {s} (valid : [1,2,4,8].contains s = true)
    (win : Window view p l f i j [.x (.leaSib r b z s off)])
    (k : Block h.config fp W goal Q
      {a.set (reg r) (a.gpr.get (reg b) + a.gpr.get (reg z) * BitVec.ofNat 64 s +
        Bits.ofInt 64 off) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,ins,rfl⟩ := win.plain (z := .mem .lea .u64 r b off (some (z,sc s))) rfl
    (ins := .move (.lea .b64 (reg r) (memory b (some (z,sc s)) (Bits.ofInt 64 off)))) rfl
  have eq := shift (a.gpr.get (reg z)) (sc s)
  rw [scales valid] at eq
  rw [← eq] at k
  exact .compute (ins.fetch code rip ready rfl) fun _ _ _ _ _ => .leaSib k

theorem leaRip {q : RelocTarget} {ins : PhysInstr} {dst : Int}
    (win : Window view p l f i j [.x ins])
    (lower : LambekBackend.X86.lower none ins = .scalar (.rel (.lea r) q [] []))
    (target : address view l f i q = some dst)
    (k : Block h.config fp W goal Q
      {a.set (reg r) (BitVec.ofNat 64 base + Bits.ofInt 64 dst) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨n,hs,rfl⟩ := win.relative lower
  obtain ⟨inst,eq,insAt,_⟩ := checkFlatX86_site win.ok win.layout win.member hs
  simp only [resolve,target,bind,pure,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,_,rfl⟩ := eq
  have link : pc view base (i+n) + Bits.ofInt 64 (dst - Int.ofNat (origin view + (i+n))) =
      BitVec.ofNat 64 base + Bits.ofInt 64 dst := by
    have pcEq : pc view base (i+n) = BitVec.ofNat 64 base + BitVec.ofNat 64 (origin view + (i+n)) := by
      simp only [pc,origin,Bits.ofNat,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pcEq,Bits.ofInt,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,
      Int.ofNat_eq_natCast,BitVec.ofInt_natCast,BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (origin view + (i+n))),
      ← BitVec.sub_eq_add_neg,BitVec.sub_add_cancel]
    rfl
  rw [← link] at k
  exact .compute (insAt.fetch code rip ready rfl) fun _ _ _ _ _ => .leaRip k

end LambekX86Proof.Flat.Mem
