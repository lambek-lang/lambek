import LambekX86Proof.ValMachMeasureReplay
import LambekX86Proof.ValMachCall

/-! A niche may be a zero word or a pointer. Heap geometry bounds even
a one-past pointer strictly below the address modulus. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c : Ctx} {k pid : Nat} {tag : Option Nat} {xs : List Nat}
  {pd : PackDecl} {v : Values}

theorem WordEnv.positive {i l off} (words : WordEnv r v)
    (wf : r.heap.wellFormed .w64 = true)
    (get : r.regs.find? i = some (.ptr l off)) : 0 < (v i).toNat := by
  rcases words i _ get with bits|no
  · obtain ⟨blk,hit,bits⟩ := option_bind_some bits
    obtain ⟨_,gd,bits⟩ := option_bind_some bits
    obtain ⟨_,pos,hi,_⟩ := Verify.block_geometry wf hit
    have le : off ≤ blk.size := by
      by_cases ok : off ≤ blk.size
      · exact ok
      simp [guard,ok] at gd
    have lt : blk.baseAddr + off < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) hi
    rw [← Option.some.inj bits,uint64_toNat_ofNat_lt lt]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_right ..)
  cases no

theorem packTest {ps pv tok specs n}
    (heap : r.heap.wellFormed .w64 = true) (aliases : Aliases c r)
    (decl : c.p.packs.lookup? pid = some pd)
    (pick : RawMachine.packArm r tag xs pd.disc = some k) (lt : k < n) :
    ∃ cond, (∀ u, c.test u (.brOpenPack pid ps pv tag xs tok specs) (n-1) = some (c,u,cond)) ∧
      ∀ v, WordEnv r v → Reads c v r → condition v cond = some k := by
  unfold Ctx.test
  simp only [decl,Option.bind_eq_bind,Option.bind_some]
  cases disc : pd.disc <;> rw [disc,RawMachine.packArm] at pick
  case unit =>
    cases pick
    exact ⟨.always,fun _ => rfl,fun _ _ _ => rfl⟩
  case tag =>
    obtain ⟨j,get,pick⟩ := option_bind_some pick
    obtain ⟨w,read,pick⟩ := option_bind_some pick
    cases pick
    refine ⟨.switch (c.reg j) (n-1),by rw [get]; intro; rfl,?_⟩
    intro v _ hv
    rw [condition,hv.word read,Nat.min_eq_left (by omega)]
  case nicheZero j =>
    obtain ⟨i,get,pick⟩ := option_bind_some pick
    obtain ⟨w,read,pick⟩ := option_bind_some pick
    cases pick
    rw [Verify.listGet_eq] at get
    refine ⟨.cmpImm .eq (c.reg i) 0,by dsimp only; rw [get]; intro; rfl,?_⟩
    intro v _ hv
    rw [condition,hv.word read,measureZero]
    rfl
  case nicheNull j =>
    obtain ⟨i,get,pick⟩ := option_bind_some pick
    obtain ⟨z,read,pick⟩ := option_bind_some pick
    rw [Verify.listGet_eq] at get
    refine ⟨.cmpImm .eq (c.reg i) 0,by dsimp only; rw [get]; intro; rfl,?_⟩
    intro v words hv
    rw [condition,measureZero,words.alias aliases]
    cases z with
    | ptr =>
      cases pick
      have pos := words.positive heap read
      rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos)]
      rfl
    | word =>
      obtain ⟨_,gd,pick⟩ := option_bind_some pick
      cases pick
      rw [words.read read,guarded gd]
      rfl
    | _ => contradiction

end LambekX86Proof.ValMach
