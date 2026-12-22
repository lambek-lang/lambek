import LambekX86Proof.ValMachAdjType
import LambekX86Proof.ValMachWitness
import LambekX86Proof.ValMachField

/-! A byte length reaches the end of the left span without modular
wrap. Both addresses use the same block base, which cancels. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {types : RawProgTypes} {x last : Verify.Ctx}
  {env : Verify.Env} {f : Func} {es : List Expr}
  {a b d n k : Nat} {r : RawState} {c : Ctx}

theorem cmpEqual (x y : UInt64) :
    MachCond.compareArm .eq .u64 x y false = some (MachCond.arm (x.toNat == y.toNat)) := by
  have eq : evalAluOp .eq .u64 x y = if x.toNat == y.toNat then 1 else 0 := by
    change UInt64.ofNat ((if x.toNat % 2^64 == y.toNat % 2^64 then 1 else 0) % 2^64) = _
    rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
    split <;> rfl
  rw [MachCond.compareArm,eq]
  cases (x.toNat == y.toNat) <;> rfl

theorem pointerHit {l o} (read : RawMachine.ptr r a = some (l,o)) :
    r.regs.find? a = some (.ptr l o) := by
  obtain ⟨val,get,e⟩ := option_bind_some read
  cases val <;> cases e
  exact get

theorem adjTest {l i o w blk}
    (heap : r.heap.wellFormed .w64 = true)
    (left : r.regs.find? a = some (.ptr l i)) (right : r.regs.find? b = some (.ptr l o))
    (len : RawMachine.word r n = some w) (get : r.heap.getBlock l = some blk)
    (endA : i+w.toNat ≤ blk.size) (endB : o ≤ blk.size)
    (ha : a < x.vs.size) (hb : b < x.vs.size) (hn : n < x.vs.size) :
    TestInfo p c x r (.brAdj a n b d) k (MachCond.arm (i+w.toNat == o)) := by
  obtain ⟨_,_,hi,_⟩ := Verify.block_geometry heap get
  have first : blk.baseAddr + i < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hi
  have last : blk.baseAddr + (i+w.toNat) < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left endA _) hi
  have rhs : blk.baseAddr + o < 2^64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left endB _) hi
  apply scratchTest (op := .alu .add .u64 (c.reg a) (c.reg n))
    (pred := fun j => .cmpReg .eq j (c.reg b)) (word := .ofNat (blk.baseAddr + (i+w.toNat)))
    (fun _ => rfl)
  · intro j v sc al bd dst
    have read := sc.bits al bd right (ptrAt (off := 0) get endB).1 hb
    rw [condition,dst,read,cmpEqual,uint64_toNat_ofNat_lt last,uint64_toNat_ofNat_lt rhs]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp
  · rintro _ _ _ (eq|eq|⟨_,eq⟩) <;> cases eq
  intro types m s low high h v sc dst _
  apply Arithmetic.localOp
  apply Arithmetic.alu
  rw [dst,sc.word h.aliases h.bound len hn,sc.bits h.aliases h.bound left (ptrAt get endA).1 ha,
    ← addWord,uint64_toNat_ofNat_lt first,Nat.add_assoc]

theorem adjInfo (safe : Safe p types r) (table : types.get r.funcId = some c.ft)
    (live : r.status = .running) (pc : r.expr = .branch (.brAdj a n b d) es)
    (heap : r.heap.wellFormed .w64 = true) (trace : Traced env f c x r.expr)
    (valid : Verify.verifyExpr env f x r.expr = some last)
    (shape : ∀ e ∈ es, ScalarTree e) :
    BranchInfo p c env f x last r (.brAdj a n b d) es := by
  rw [pc] at trace valid
  have ok := valid
  rw [Verify.verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some ok
  obtain ⟨_,_,_,_,_,_,_,ta,tb,tn,rfl,rfl⟩ := adjType nar
  apply witnessInfo valid trace shape nar rfl
  · intro t u k erased j step
    cases erased
    · cases step; rfl
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    rfl
  intro k y run
  rw [RawMachine.narrow] at run
  obtain ⟨⟨l,i⟩,one,run⟩ := option_bind_some run
  obtain ⟨⟨j,o⟩,two,run⟩ := option_bind_some run
  obtain ⟨w,read,run⟩ := option_bind_some run
  obtain ⟨_,_,_,ty⟩ := safe.typed live table
  obtain ⟨rfl,_,get,stop,le⟩ := ty.adjacent pc (pointerHit one) (pointerHit two) read
  simp only [beq_self_eq_true,Bool.true_and] at run
  exact ⟨_,run,adjTest heap (pointerHit one) (pointerHit two) read get stop le
    (valBound ta) (valBound tb) (valBound tn)⟩

end LambekX86Proof.ValMach
