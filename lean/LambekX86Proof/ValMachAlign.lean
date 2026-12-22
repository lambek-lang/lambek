import LambekX86Proof.ValMachAlignType
import LambekX86Proof.ValMachWitness

/-! Recover byte addresses without truncation. A stack allocation
equation can discharge an alignment test even after a chain of copies. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {x last : Verify.Ctx} {env : Verify.Env} {f : Func}
  {es : List Expr} {j a d k z : Nat} {r : RawState} {c : Ctx} {v : Values}

theorem Reads.address (h : Reads c v r) (wf : r.heap.wellFormed .w64 = true)
    (addr : RawMachine.addrNat r j = some z) : (v (c.reg j)).toNat = z := by
  have eq := h.addr (i := j) (a := UInt64.ofNat z) (by rw [RawMachine.addr,addr]; rfl)
  obtain ⟨⟨l,o⟩,_,act⟩ := option_bind_some addr
  obtain ⟨b,get,act⟩ := option_bind_some act
  obtain ⟨_,gd,act⟩ := option_bind_some act
  cases act
  obtain ⟨_,_,hi,_⟩ := Verify.block_geometry wf get
  have le : o ≤ b.size := guarded gd
  rw [eq,uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) hi)]

theorem Tracks.aligned (tr : Tracks c v r) (ok : c.aligned j a = true) :
    (v (c.reg j)).toNat % a = 0 := by
  rcases Bool.or_eq_true_iff.mp ok with one|fact
  · rw [eq_of_beq one,Nat.mod_one]
  have get := (Bool.and_eq_true_iff.mp fact).2
  split at get <;> try contradiction
  rename_i hit
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (eq_of_beq get))
    (Nat.dvd_of_mod_eq_zero ((tr.shape hit).stack rfl)))

theorem alignInfo (heap : r.heap.wellFormed .w64 = true)
    (trace : Traced env f c x (.branch (.brAligned j a d) es))
    (valid : Verify.verifyExpr env f x (.branch (.brAligned j a d) es) = some last)
    (shape : ∀ e ∈ es, ScalarTree e) :
    BranchInfo p c env f x last r (.brAligned j a d) es := by
  have ok := valid
  rw [Verify.verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some ok
  obtain ⟨_,_,rfl,rfl⟩ := alignType nar
  apply witnessInfo valid trace shape nar rfl
  · intro t u k erased b step
    cases erased
    · cases step; rfl
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    rfl
  intro k y run
  obtain ⟨z,read,run⟩ := option_bind_some run
  refine ⟨z % a == 0,run,?_⟩
  intro types mach s low u h
  obtain ⟨v,hv,real⟩ := h.model
  have addr := (hv.reads h.aliases).address heap read
  refine ⟨c,u,if c.aligned j a then .always else .aligned (c.reg j) a,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,.refl ..,rfl,h,v,real,?_⟩
  split
  · rename_i ok
    rw [← addr,real.tracked.aligned ok]
    rfl
  rw [condition,addr]

end LambekX86Proof.ValMach
