import LambekX86Proof.ValMachIdentity

/-! The integer comparison used in a binary refinement has the same
orientation as RawMachine.binary. A subsequent fusion may reverse it. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {j d k : Nat} {q : NarrowCond} {p : Prog} {types : RawProgTypes}
  {c : Ctx} {r y : RawState} {u : Cursor}

private theorem cmpLT (x y : UInt64) :
    MachCond.compareArm .lt .u64 x y false = some (MachCond.arm (x.toNat < y.toNat)) := by
  have eq : evalAluOp .lt .u64 x y = if x.toNat < y.toNat then 1 else 0 := by
    change UInt64.ofNat ((if x.toNat % 2^64 < y.toNat % 2^64 then 1 else 0) % 2^64) = _
    rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
    split <;> rfl
  rw [MachCond.compareArm,eq]
  split <;> rename_i h <;> simp [guard,MachCond.isComparison,h]

private theorem cmpLE (x y : UInt64) :
    MachCond.compareArm .le .u64 x y false = some (MachCond.arm (x.toNat ≤ y.toNat)) := by
  have eq : evalAluOp .le .u64 x y = if x.toNat ≤ y.toNat then 1 else 0 := by
    change UInt64.ofNat ((if x.toNat % 2^64 ≤ y.toNat % 2^64 then 1 else 0) % 2^64) = _
    rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
    split <;> rfl
  rw [MachCond.compareArm,eq]
  split <;> rename_i h <;> simp [guard,MachCond.isComparison,h]

def Taken (c : Ctx) (r : RawState) (j d k : Nat) (y : RawState) :=
  (k = 0 ∧ ∃ w, RawMachine.word r j = some w ∧ y = refined c r d w) ∨ (k = 1 ∧ y = r)

theorem binaryTaken {ok w val} (read : RawMachine.word r j = some w)
    (repr : val = if c.runtime d then .word w else .zeroSlot)
    (run : RawMachine.binary r ok d val = some (k,y)) :
    Taken c r j d k y ∧ MachCond.arm ok = k := by
  cases ok <;> cases run
  · exact ⟨.inr ⟨rfl,rfl⟩,rfl⟩
  subst val
  exact ⟨.inl ⟨rfl,w,read,rfl⟩,rfl⟩

theorem Refine.predicate {es choice} (sh : Refine q j d)
    (safe : Safe p types r) (table : types.get r.funcId = some c.ft)
    (live : r.status = .running) (pc : r.expr = .branch q es)
    (test : RawMachine.narrow p c.ft choice r q = some (k,y)) :
    Taken c r j d k y ∧ ∃ cond, (∀ u n, c.test u q n = some (c,u,cond)) ∧
      ∀ v, Reads c v r → condition v cond = some k := by
  obtain ⟨src,ty,rt⟩ := sh.runtime safe table live pc
  cases sh with
  | nz =>
    rw [RawMachine.narrow,ty] at test
    obtain ⟨w,read,test⟩ := option_bind_some test
    dsimp only [Option.bind_eq_bind,Option.bind_some] at test
    split at test <;> try contradiction
    all_goals
      obtain ⟨taken,eq⟩ := binaryTaken (c := c) read (by rw [rt]; rfl) test
      refine ⟨taken,.testNz (c.reg j),fun _ _ => rfl,?_⟩
      intro v reads
      rw [condition,reads.word read,eq]
  | lt =>
    rename_i n
    rw [RawMachine.narrow] at test
    obtain ⟨w,read,test⟩ := option_bind_some test
    obtain ⟨b,right,test⟩ := option_bind_some test
    obtain ⟨taken,eq⟩ := binaryTaken (c := c) read (by rw [rt]; rfl) test
    refine ⟨taken,.cmpReg .lt (c.reg j) (c.reg n),fun _ _ => rfl,?_⟩
    intro v reads
    rw [condition,reads.word read,reads.word right,cmpLT,eq]
  | le =>
    rename_i n
    rw [RawMachine.narrow] at test
    obtain ⟨w,read,test⟩ := option_bind_some test
    obtain ⟨b,right,test⟩ := option_bind_some test
    obtain ⟨taken,eq⟩ := binaryTaken (c := c) read (by rw [rt]; rfl) test
    refine ⟨taken,.cmpReg .le (c.reg j) (c.reg n),fun _ _ => rfl,?_⟩
    intro v reads
    rw [condition,reads.word read,reads.word right,cmpLE,eq]

def nzTest : NarrowCond → Bool
  | .brNz .. => true
  | _ => false

def branchCtx (c : Ctx) (q : NarrowCond) (j d k : Nat) :=
  if k == 0 then c.identity j d (nzTest q) else c

theorem Refine.entry {erased t v} (h : Refine q j d)
    (entry : c.entry u q k erased = some (t,v)) :
    t = branchCtx c q j d k ∧ v = u := by
  cases erased <;> cases h <;> simp [Ctx.entry,branchCtx,nzTest,guard] at entry ⊢
  all_goals
    first | exact entry | (split at entry <;> simp_all <;> cases entry)

theorem sameBranch (c : Ctx) (q : NarrowCond) (j d k : Nat) :
    SameSite c (branchCtx c q j d k) := by
  unfold branchCtx
  split
  · exact sameIdentity ..
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end LambekX86Proof.ValMach
