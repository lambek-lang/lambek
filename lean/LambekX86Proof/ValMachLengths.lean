import LambekX86Proof.ValMachCode
import LambekX86Proof.ValMachSlot

/-! Memory-language instructions whose entire runtime action is a
single register equation. Natural lengths are projected modulo 2^64. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

inductive Single : MemOp → VReg → Prop where
  | code {d fn sig} : Single (.mkFnPtr d fn sig) d
  | join {d i j} : Single (.lenJoin d i j) d
  | bytes {d stride i} : Single (.lenBytes d stride i) d
  | one {d i} : Single (.oneLen d i) d
  | zero {d n i hi} : Single (.zeroLen d n i hi) d
  | ptr {d i j} : Single (.ptrJoin d i j) d
  | closure {d sid idx i one cap xs} : Single (.mkClosure d sid idx i one cap xs) d

variable {p : Prog} {types : RawProgTypes} {r out : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c t : Ctx} {u z : Cursor} {d : VReg}
  {op : MemOp} {v : Values}

theorem Arithmetic.imm {op width n i}
    (eq : v d = evalAluOp op width (v i) (width.trunc64 (mssaImm n))) :
    Arithmetic v (.aluImm op width n i d) := by
  refine ⟨?_,eq,fun _ _ => ⟨eq,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  intro _ h; cases h; rfl

theorem addWord (a b : UInt64) :
    UInt64.ofNat (a.toNat + b.toNat) = evalAluOp .add .u64 a b := by
  change _ = UInt64.ofNat ((a.toNat % 2^64 + b.toNat % 2^64) % 2^64)
  rw [Nat.mod_eq_of_lt a.toNat_lt,Nat.mod_eq_of_lt b.toNat_lt]
  exact (UInt64.ofNat_toNat (x := UInt64.ofNat (a.toNat+b.toNat))).symm

theorem Single.bind (sh : Single op d) (act : Verify.memory env x op = some y) :
    ∃ ty, x.bindV d ty = some y := by
  cases sh with
  | code =>
    iterate 2 obtain ⟨_,_,act⟩ := option_bind_some act
    exact ⟨_,act⟩
  | join | ptr =>
    obtain ⟨t,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    exact ⟨_,act⟩
  | bytes =>
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    exact ⟨_,act⟩
  | one =>
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    exact ⟨_,act⟩
  | zero =>
    iterate 2 obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> first | contradiction | exact ⟨_,act⟩
  | closure =>
    rw [Verify.memory,Verify.closure] at act
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    iterate 5 obtain ⟨_,_,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,_,act⟩ := option_bind_some act
    exact ⟨_,act⟩

theorem Single.grows (sh : Single op d) (act : Verify.memory env x op = some y) :
    x.vs.size ≤ y.vs.size := by
  obtain ⟨_,bind⟩ := sh.bind act
  rw [Verify.Ctx.bindV_size bind]
  exact Nat.le_succ _

theorem Single.eq {f} {a : MSSAMachine} (heap : Extends s.heap r.heap) (trace : Traced env f c x r.expr) (sh : Single op d) (act : Verify.memory env x op = some y)
    (words : WordEnv r v) (aliases : Aliases c r) (bound : Bound c x)
    {limit choice} (run : RawMachine.memory p c.ft limit choice r op = some out)
    (select : c.step u (.mem op) = some (t,z)) :
    ∃ val w i, out = RawMachine.put r d val ∧ mssaBits r.heap val = some w ∧
      t = c.add i ∧ z = u ∧ ForPut x c r d val i ∧ ∀ v, Scoped r x v → v d = w → LocalOp a s c r v i := by
  cases sh with
  | code =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    cases run
    cases select
    rw [heap.code] at get
    exact ⟨_,_,_,rfl,rfl,rfl,rfl,.word rfl,fun _ _ dst => .code heap.code get dst⟩
  | join =>
    obtain ⟨_,left,run⟩ := option_bind_some run
    obtain ⟨_,right,run⟩ := option_bind_some run
    cases run
    cases select
    obtain ⟨_,a,act⟩ := option_bind_some act
    split at act <;> try contradiction
    obtain ⟨_,b,_⟩ := option_bind_some act
    refine ⟨_,_,_,rfl,rfl,rfl,rfl,.word rfl,fun _ sc dst => (Arithmetic.alu ?_).localOp⟩
    rw [sc.word aliases bound left (valBound a),sc.word aliases bound right (valBound b),dst,addWord]
  | bytes =>
    obtain ⟨_,read,run⟩ := option_bind_some run
    cases run
    cases select
    obtain ⟨_,ty,_⟩ := option_bind_some act
    refine ⟨_,_,_,rfl,rfl,rfl,rfl,.word rfl,fun _ sc dst => (Arithmetic.imm ?_).localOp⟩
    rw [sc.word aliases bound read (valBound ty),dst,IntWidth.trunc64_u64,immNat,mulWord,
      UInt64.ofNat_mul,UInt64.ofNat_toNat]
  | one | zero =>
    cases run
    cases select
    exact ⟨_,_,_,rfl,rfl,rfl,rfl,.word rfl,fun _ _ dst => (Arithmetic.literal dst).localOp⟩
  | @ptr _ i _ | @closure _ _ _ i _ _ _ =>
    obtain ⟨a,hit,run⟩ := option_bind_some run
    cases run
    cases select
    have info : ∃ ty, x.val i = some ty ∧ ty.isZeroSlot = false := by
      first
      | obtain ⟨_,get,rest⟩ := option_bind_some act
        split at rest <;> try contradiction
        exact ⟨_,get,rfl⟩
      | obtain ⟨_,addr,_⟩ := option_bind_some act
        obtain ⟨_,get,rest⟩ := option_bind_some addr
        split at rest <;> try contradiction
        exact ⟨_,get,rfl⟩
    obtain ⟨ty,get,nz⟩ := info
    rcases words _ _ hit with bits|zero
    · exact ⟨_,_,_,rfl,bits,rfl,rfl,.copy hit (valBound get),fun _ sc dst =>
        (Arithmetic.mov (dst.trans (sc.bits aliases bound hit bits (valBound get)).symm)).localOp⟩
    subst a
    have no := aliases.proof _ hit
    simp [Ctx.runtime,trace.values get,nz] at no

end LambekX86Proof.ValMach
