import LambekX86Proof.ValMachStep

/-! Conditional fusion. Evaluate the expected predicate in the SSA
valuation, even if its register was removed. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def condition (v : Values) : MachCond → Option Nat
  | .cmpReg op x y w neg => MachCond.compareArm op w (v x) (v y) neg
  | .cmpImm op x n w neg => MachCond.compareArm op w (v x) (UInt64.ofNat n) neg
  | .atLeast x n => some (MachCond.arm ((v x).toNat ≥ n))
  | .testBit x k => if k < 64 then some (MachCond.arm (!(v x).toNat.testBit k)) else none
  | .testMask x m => some (MachCond.arm ((v x).toNat &&& m == 0))
  | .compare3 x y => some (if (v x).toNat < (v y).toNat then 0
      else if (v x).toNat == (v y).toNat then 1 else 2)
  | .testNz x | .hasFeat _ x => some (MachCond.arm ((v x).toNat != 0))
  | .switch x last => some (min (v x).toNat last)
  | .aligned x n | .divisible x n => some (MachCond.arm ((v x).toNat % n == 0))
  | .pod p len a n => some (MachCond.arm ((v p).toNat % a == 0 && (v len).toNat % n == 0))
  | .always => some 0

variable {c : Ctx} {v : Values} {q : MachCond} {r : Nat} {w : IntWidth}

theorem condition_eq {s : MSSACore} (input : Inputs v s q.uses) :
    evalMachCond s q = condition v q := by
  cases q <;> rw [evalMachCond,condition] <;> try rfl
  all_goals
    simp only [Inputs,MachCond.uses,List.mem_cons,List.not_mem_nil,or_false] at input
    first
    | rw [input _ (.inl rfl),input _ (.inr rfl)]; rfl
    | rw [input _ rfl]; rfl
    | rw [input _ rfl]; split <;> simp_all [guard]

theorem testBit (a k : Nat) : (a &&& 2^k == 0) = !a.testBit k := by
  have eq : a &&& 2^k = if a.testBit k then 2^k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : k = i
    · subst i
      cases a.testBit k <;> simp
    · split <;> simp [h]
  rw [eq]
  cases a.testBit k <;> simp

private theorem width (w : IntWidth) : 256^w.byteWidth = 2^w.bitWidth := by cases w <;> decide

private theorem cmpZero (w : IntWidth) (x : UInt64) :
    MachCond.compareArm .eq w x 0 false =
      some (MachCond.arm (x.toNat % 2^w.bitWidth == 0)) := by
  simp only [MachCond.compareArm,evalAluOp,width,UInt64.toNat_zero,Nat.zero_mod]
  cases (x.toNat % 2^w.bitWidth == 0) <;> cases w <;> rfl

private theorem andZero (x y : UInt64) (w : IntWidth) :
    (evalAluOp .and w x y).toNat % 2^w.bitWidth = x.toNat &&& (y.toNat % 2^w.bitWidth) := by
  have lo : x.toNat &&& y.toNat % 2^w.bitWidth < 2^w.bitWidth := by
    apply Nat.lt_of_le_of_lt (Nat.and_le_right ..)
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have lim : 2^w.bitWidth ≤ 2^64 := by cases w <;> decide
  have mask : x.toNat % 2^w.bitWidth &&& y.toNat % 2^w.bitWidth =
      x.toNat &&& y.toNat % 2^w.bitWidth := by
    have eq := Nat.and_mod_two_pow (a := x.toNat) (b := y.toNat % 2^w.bitWidth) (n := w.bitWidth)
    rw [Nat.mod_mod,Nat.mod_eq_of_lt lo] at eq
    exact eq.symm
  simp only [evalAluOp,width,mask,Nat.mod_eq_of_lt lo,
    uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lo lim)]

private theorem masked (facts : Facts c v) {a b d x m}
    (get : c.facts.get r = some (.alu .and w a b d))
    (ok : (x = a ∧ (c.literal b).any (fun n => n.toNat % 2^w.bitWidth == m) = true) ∨
          (x = b ∧ (c.literal a).any (fun n => n.toNat % 2^w.bitWidth == m) = true)) :
    (v r).toNat % 2^w.bitWidth = (v x).toNat &&& m := by
  rw [facts.alu get]
  rcases ok with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨_,lit,eq⟩ := anySome h
    rw [andZero,facts.literal lit,beq_iff_eq.mp eq]
  · obtain ⟨_,lit,eq⟩ := anySome h
    rw [aluComm (op := .and) rfl,andZero,facts.literal lit,beq_iff_eq.mp eq]

theorem Facts.mask (facts : Facts c v) (ok : c.mask r w q = true) :
    condition v q = some (MachCond.arm ((v r).toNat % 2^w.bitWidth == 0)) := by
  unfold Ctx.mask at ok
  simp only [Id.run,bind,pure] at ok
  split at ok
  · rename_i width a b d get
    cases q <;> simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok <;> try contradiction
    case testMask =>
      obtain ⟨rfl,h⟩ := ok
      rw [condition,masked facts get h]
    case testBit =>
      split at ok <;> try contradiction
      rename_i lt
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,h⟩ := ok
      rw [condition,ite_eq_left lt,masked facts get h,testBit]
  contradiction

def flipArm (swap : Bool) (n : Nat) := if swap then 1-n else n

def branchIndex (swap : Bool) (x : UInt64) :=
  if swap then min x.toNat 1 else MachCond.arm (x.toNat != 0)

private theorem compareIndex {op w x y swap neg} (ok : MachCond.isComparison op = true) :
    MachCond.compareArm op w x y neg =
      some (flipArm (swap != neg) (branchIndex swap (evalAluOp op w x y))) := by
  let z := evalAluOp op w x y
  rw [MachCond.compareArm,ok]
  change some (MachCond.arm ((z.toNat != 0) != neg)) = some (flipArm _ (branchIndex swap z))
  unfold branchIndex
  cases z.toNat <;> cases swap <;> cases neg <;>
    simp [flipArm,MachCond.arm]

private theorem eqIndex (w : IntWidth) (x : UInt64) (swap : Bool) :
    MachCond.arm (x.toNat % 2^w.bitWidth == 0) =
      flipArm swap (branchIndex swap (evalAluOp .eq w x 0)) := by
  simp only [evalAluOp,width,UInt64.toNat_zero,Nat.zero_mod]
  cases (x.toNat % 2^w.bitWidth == 0) <;> cases w <;> cases swap <;> decide

private theorem cmp (facts : Facts c v) {op a b d} {swap : Bool}
    (get : c.facts.get r = some (.alu op w a b d))
    (ok : MachCond.isComparison op = true)
    (test : (match q with
      | .cmpReg o x y u neg => do
        guard (op == o && w == u && a == x && b == y)
        pure (swap != neg)
      | .cmpImm o x n u neg => do
        guard (op == o && w == u && c.immediate op a b x n)
        pure (swap != neg)
      | _ => do
        guard (op == .eq && ((c.literal b == some 0 && c.mask a w q) ||
          (c.literal a == some 0 && c.mask b w q)))
        pure swap : Option Bool) = some rev) :
    condition v q = some (flipArm rev (branchIndex swap (v r))) := by
  rw [facts.alu get]
  split at test
  · obtain ⟨_,h,t⟩ := option_bind_some test
    have eq := guarded h
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := eq
    cases t
    rw [condition,compareIndex ok]
  · obtain ⟨_,h,t⟩ := option_bind_some test
    have eq := guarded h
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨rfl,rfl⟩,imm⟩ := eq
    cases t
    rw [condition,compareIndex ok,facts.imm imm]
  · obtain ⟨_,h,t⟩ := option_bind_some test
    have eq := guarded h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at eq
    cases t
    rcases eq with ⟨rfl,⟨lit,mask⟩|⟨lit,mask⟩⟩
    · rw [facts.mask mask,facts.literal lit,eqIndex]
    · rw [facts.mask mask,aluComm (op := .eq) rfl,facts.literal lit,eqIndex]

private theorem fused (facts : Facts c v) {swap rev : Bool} {i d}
    (get : c.facts.get r = some i) (defs : i.defs = [d])
    (test : (do
      if c.boolean r && q == (if swap then MachCond.switch d 1 else .testNz d) then return false
      let .alu op width a b _ := i | none
      guard (MachCond.isComparison op)
      match q with
      | .cmpReg o x y u neg =>
        guard (op == o && width == u && a == x && b == y)
        return swap != neg
      | .cmpImm o x n u neg =>
        guard (op == o && width == u && c.immediate op a b x n)
        return swap != neg
      | _ =>
        guard (op == .eq && ((c.literal b == some 0 && c.mask a width q) ||
          (c.literal a == some 0 && c.mask b width q)))
        return swap : Option Bool) = some rev) :
    condition v q = some (flipArm rev (branchIndex swap (v r))) := by
  generalize he : (if swap then MachCond.switch d 1 else .testNz d) = target at test
  split at test
  · rename_i ok
    cases test
    obtain ⟨_,eq⟩ := (Bool.and_eq_true ..).mp ok
    rw [beq_iff_eq.mp eq,← he,facts.copy get defs]
    cases swap <;> rfl
  split at test
  · obtain ⟨_,t,h⟩ := option_bind_some test
    apply cmp (swap := swap) facts get (guarded t)
    cases q <;> exact h
  contradiction

theorem Facts.permutation (facts : Facts c v) {s : MSSACore} (regs : Available c v s)
    {expected rev} (chk : c.permutation expected q = some rev) :
    evalMachCond s q = (condition v expected).map (flipArm rev) := by
  unfold Ctx.permutation at chk
  obtain ⟨_,ok,chk⟩ := option_bind_some chk
  rw [condition_eq (regs.read (guarded ok))]
  split at chk
  · rename_i same
    cases chk
    rw [beq_iff_eq.mp same]
    cases condition v expected <;> rfl
  dsimp only at chk
  split at chk
  · rename_i x
    obtain ⟨_,pick,more⟩ := option_bind_some chk
    cases pick
    obtain ⟨_,get,test⟩ := option_bind_some more
    split at test <;> try contradiction
    rename_i d defs
    exact fused (swap := false) facts get defs test
  · rename_i x
    obtain ⟨_,pick,more⟩ := option_bind_some chk
    cases pick
    obtain ⟨_,get,test⟩ := option_bind_some more
    split at test <;> try contradiction
    rename_i d defs
    exact fused (swap := true) facts get defs test
  · obtain ⟨_,ok,eq⟩ := option_bind_some chk
    cases eq
    rw [facts.mask (guarded ok),condition,show UInt64.ofNat 0 = 0 from rfl,cmpZero]
    rfl
  contradiction

end LambekX86Proof.ValMach
