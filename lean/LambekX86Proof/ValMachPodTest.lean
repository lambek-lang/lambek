import LambekX86Proof.ValMachAlign

/-! The two independent parts of the pool cast test can be discharged
by unit alignment and by a literal byte count, respectively. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {x : Verify.Ctx} {t : Verify.E} {w : UInt64}
  {j n d dl a k z stride : Nat} {r : RawState} {c : Ctx}

def podCond (c : Ctx) (j n a stride : Nat) : MachCond :=
  let ok := stride == 1 || (c.literal (c.reg n)).any (·.toNat % stride == 0)
  if a == 1 then (if ok then .always else .divisible (c.reg n) stride)
  else if ok then .aligned (c.reg j) a else .pod (c.reg j) (c.reg n) a stride

theorem podTest (img : c.p = p)
    (heap : r.heap.wellFormed .w64 = true)
    (size : t.byteSize? .w64 p.schema = some stride)
    (align : t.align? .w64 p.schema = some a)
    (read : RawMachine.word r n = some w)
    (addr : a = 1 ∨ RawMachine.addrNat r j = some z) :
    TestInfo p c x r (.brPoolCastPod t j n d dl) k
      (MachCond.arm (z % a == 0 && w.toNat % stride == 0)) := by
  intro types mach s low u h
  obtain ⟨v,hv,real⟩ := h.model
  have reads := hv.reads h.aliases
  refine ⟨c,u,podCond c j n a stride,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,.refl ..,rfl,h,v,real,?_⟩
  · simp only [Ctx.test,img,align,size,Option.bind_eq_bind,Option.bind_some]; rfl
  have divides (ok : (stride == 1 || (c.literal (c.reg n)).any (·.toNat % stride == 0)) = true) :
      w.toNat % stride = 0 := by
    obtain ⟨_,block⟩ := real.equations
    rcases Bool.or_eq_true_iff.mp ok with one|lit
    · rw [eq_of_beq one,Nat.mod_one]
    cases get : c.literal (c.reg n) <;> rw [get] at lit <;> try contradiction
    rw [← reads.word read,block.facts.literal get]
    exact eq_of_beq (by exact lit)
  unfold podCond
  dsimp only
  split
  · rename_i one
    rw [eq_of_beq one,Nat.mod_one,beq_self_eq_true,Bool.true_and]
    split
    · rename_i ok
      rw [divides ok]
      rfl
    rw [condition,reads.word read]
  rename_i ne
  have hit := addr.resolve_left (by simpa using ne)
  split
  · rename_i ok
    rw [condition,reads.address heap hit,divides ok,beq_self_eq_true,Bool.and_true]
  rw [condition,reads.address heap hit,reads.word read]

theorem podRun {out : RawState} (width : p.wordWidth = .w64)
    (run : RawMachine.narrow p c.ft {} r (.brPoolCastPod t j n d dl) = some (k,out)) :
    ∃ stride a w z, t.byteSize? .w64 p.schema = some stride ∧ t.align? .w64 p.schema = some a ∧
      RawMachine.word r n = some w ∧ (a = 1 ∨ RawMachine.addrNat r j = some z) ∧
      k = MachCond.arm (z % a == 0 && w.toNat % stride == 0) ∧
      ((k = 1 ∧ out = r) ∨ ∃ val, k = 0 ∧ r.regs.find? j = some val ∧
        out = RawMachine.put (RawMachine.put r d val) dl (RawMachine.num (w.toNat / stride))) := by
  rw [RawMachine.narrow,width] at run
  obtain ⟨s,size,run⟩ := option_bind_some run
  obtain ⟨a,align,run⟩ := option_bind_some run
  obtain ⟨w,read,run⟩ := option_bind_some run
  split at run
  · rename_i one
    have eq := eq_of_beq one
    obtain ⟨val,get,run⟩ := option_bind_some run
    refine ⟨_,_,_,0,size,align,read,.inl eq,?_⟩
    rw [eq,Nat.mod_one,beq_self_eq_true,Bool.true_and]
    split at run
    · rename_i yes
      rw [yes]
      cases run
      exact ⟨rfl,.inr ⟨_,rfl,get,rfl⟩⟩
    rename_i no
    rw [Bool.eq_false_iff.mpr no]
    cases run
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨z,addr,run⟩ := option_bind_some run
  refine ⟨_,_,_,_,size,align,read,.inr addr,?_⟩
  cases left : (z % a == 0) <;> cases right : (w.toNat % s == 0) <;>
    simp only [bne,left,right,Bool.not_false,Bool.not_true,Bool.true_or,Bool.or_true,
      Bool.false_or,Bool.false_eq_true,↓reduceIte] at run
  all_goals try (cases run; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨val,get,run⟩ := option_bind_some run
  cases run
  exact ⟨rfl,.inr ⟨_,rfl,get,rfl⟩⟩

end LambekX86Proof.ValMach
