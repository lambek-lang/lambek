import LambekX86Proof.ValFlatTemplatesMemArgs

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}


def minimum (n : Nat) : NativeLower.Code :=
  if n ≥ NativeLower.maxA .x86_64 then NativeLower.literal (.x86Gpr .rsi) 0 else
    [.x (.cmpImm .rsi n),.xv (.movImm32 .r10 0),.xv (.cmov .u64 .lt .rsi .r10)]

def requested (al : U64) (n : Nat) : U64 := if al.toNat < n then 0#64 else al

private theorem cmpWide (win : Window view p l f i j [.x (.cmpImm .rsi n)])
    (fit : LambekBackend.X86.fits32 (↑n) = false) :
    ∃ m k, At view i m (.move (.mov .b64 (.reg (.low .r11) (.imm (BitVec.ofNat 64 n))))) ∧
      At view (i+m) k (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .r11))))) ∧
      i+m+k = j := by
  obtain ⟨t,eq,sl,stop⟩ := win.singleton
  rw [template,LambekBackend.X86.lower,fit] at eq
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  let z := LambekBackend.X86.Atom.movabs .r11 (UInt64.ofNat n)
  let r := LambekBackend.X86.Atom.rr .cmp .u64 .rsi .r11
  have same : t = [(z.bytes.length,.fixed (.move (.mov .b64 (.reg (.low .r11)
      (.imm (BitVec.ofNat 64 n)))))),(r.bytes.length,.fixed
      (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .r11))))))] := by
    change atoms [.movabs .r11 (addDisp 0 (↑n)),r] = some t at last
    change atoms [.movabs .r11 (UInt64.ofNat (0+n)),r] = some t at last
    rw [Nat.zero_add] at last
    exact (Option.some.inj last).symm
  subst t
  obtain ⟨first,tail⟩ := sl.fixed win.ok win.layout win.member
  exact ⟨_,_,first,(tail.fixed win.ok win.layout win.member).1,
    by simpa only [startOf,place,List.foldl_cons,List.foldl_nil,siteLen] using stop⟩

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

private theorem compare (win : Window view p l f i j [.x (.cmpImm .rsi n)])
    (small : n < 2^64)
    (k : ∀ b : IntRegs, b.rip = pc view base j → b.gpr.get .rsp = a.gpr.get .rsp →
      PreservesCallee a b → b.gpr.get .rdi = a.gpr.get .rdi → b.gpr.get .rsi = a.gpr.get .rsi →
      b.flags.cf = decide ((a.gpr.get .rsi).toNat < n) → Block h.config fp W goal Q b v) :
    Block h.config fp W goal Q a v := by
  have cf : (Insn.compareFlags (a.gpr.get .rsi) (BitVec.ofNat 64 n) a.flags).cf =
      decide ((a.gpr.get .rsi).toNat < n) := by
    rw [WpEnv.cmp_cf,BitVec.ult_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  cases fit : LambekBackend.X86.fits32 (↑n) with
  | true =>
    have lower : LambekBackend.X86.lower none (.cmpImm .rsi n) =
        LambekBackend.X86.plain [.imm .cmp .rsi n] := by
      rw [LambekBackend.X86.lower,fit]; rfl
    obtain ⟨_,ins,rfl⟩ := win.plain lower (ins := cmpI .b64 .rsi (Bits.ofInt 64 (↑n))) rfl
    rw [Bits.ofInt,BitVec.ofInt_natCast] at ins
    exact .compute (ins.fetch code rip ready rfl) fun _ _ _ _ _ =>
      .cmp .b64 .rsi (.imm _) (k _ rfl rfl (fun _ _ => rfl) rfl rfl cf)
  | false =>
    obtain ⟨_,_,first,second,rfl⟩ := cmpWide win fit
    exact .compute (first.fetch code rip ready rfl) fun _ _ _ _ _ =>
      .movScalar .b64 .r11 (.imm _) (.compute (second.fetch code rfl ready rfl) fun _ _ _ _ _ =>
      .cmp .b64 .rsi (.reg (.low .r11)) (k _ rfl rfl
        (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) rfl rfl cf))

theorem minA (win : Window view p l f i j (minimum n))
    (k : ∀ b : IntRegs, b.rip = pc view base j → b.gpr.get .rsp = a.gpr.get .rsp →
      PreservesCallee a b → b.gpr.get .rdi = a.gpr.get .rdi →
      b.gpr.get .rsi = requested (a.gpr.get .rsi) n → Block h.config fp W goal Q b v) :
    Block h.config fp W goal Q a v := by
  unfold minimum at win
  split at win
  · rename_i large
    have below : (a.gpr.get .rsi).toNat < n := Nat.lt_of_lt_of_le (a.gpr.get .rsi).isLt large
    rw [requested,ite_eq_left below] at k
    exact literal ready code rip win fun _ => k _ rfl rfl
      (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) rfl rfl
  rename_i small
  obtain ⟨mid,cmp,tail⟩ := Window.split (xs := [.x (.cmpImm .rsi n)])
    (ys := [.xv (.movImm32 .r10 0),.xv (.cmov .u64 .lt .rsi .r10)]) win
  obtain ⟨_,zero,cond⟩ := Window.split (xs := [.xv (.movImm32 .r10 0)])
    (ys := [.xv (.cmov .u64 .lt .rsi .r10)]) tail
  obtain ⟨_,zeroAt,rfl⟩ := zero.extraOp (ins := imm .r10 0#32) rfl
  obtain ⟨_,condAt,rfl⟩ := cond.extraOp
    (ins := .move (.cmovcc .below .b64 (.inPlace .rsi) (.reg (.low .r10)))) rfl
  refine compare ready code rip cmp (Nat.lt_of_not_ge small) fun b next sp keep di si cf =>
    .compute (zeroAt.fetch code next ready rfl) fun _ _ _ _ _ =>
    .movScalar .b32 .r10 (.imm 0#32) (.compute (condAt.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .cmovcc .below .b64 (k _ rfl sp (keep.trans ?_) di ?_))
  · rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
  · change (b.gpr.set .r10 0#64).get (if b.flags.cf then .r10 else .rsi) = _
    rw [cf,requested]
    by_cases small : (a.gpr.get .rsi).toNat < n <;> simp [small,si,Table.get_set']

end LambekX86Proof.Flat.Mem
