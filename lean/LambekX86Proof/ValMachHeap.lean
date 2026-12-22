import LambekX86Proof.ValMachBlock

/-! Block identities keep their addresses and bounds even when released.
Reading a register can therefore project a one-past or stale pointer
without asserting that the pointer is dereferenceable. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

structure Extends (h g : RawHeap) : Prop where
  blocks : ∀ l b, h.getBlock l = some b →
    ∃ c, g.getBlock l = some c ∧ c.baseAddr = b.baseAddr ∧ c.size = b.size
  statics : g.staticLocs = h.staticLocs
  code : g.codeAddrs = h.codeAddrs

variable {h g u : RawHeap} {l : Loc} {v : RawVal} {w : UInt64}

theorem Extends.refl (h) : Extends h h := ⟨fun _ b hit => ⟨b,hit,rfl,rfl⟩,rfl,rfl⟩

theorem Extends.trans (a : Extends h g) (b : Extends g u) : Extends h u := by
  refine ⟨?_,b.statics.trans a.statics,b.code.trans a.code⟩
  intro l block hit
  obtain ⟨_,mid,addr,size⟩ := a.blocks _ _ hit
  obtain ⟨c,last,addr',size'⟩ := b.blocks _ _ mid
  exact ⟨c,last,addr'.trans addr,size'.trans size⟩

theorem Extends.alloc {ww addr n a stack} (ok : h.allocBlock ww addr n a stack = some (l,g)) :
    Extends h g := by
  refine ⟨fun _ b hit => ⟨b,RawHeap.alloc_preserves ok hit,rfl,rfl⟩,?_,?_⟩ <;>
    unfold RawHeap.allocBlock at ok <;> split at ok <;> cases ok <;> rfl

theorem Extends.edit {b : AllocBlock} (hit : h.getBlock l = some b) (c : AllocBlock)
    (id : c.loc = l) (addr : c.baseAddr = b.baseAddr) (size : c.size = b.size) :
    Extends h {h with blocks := RawHeap.replace c h.blocks} := by
  refine ⟨?_,rfl,rfl⟩
  intro k d get
  by_cases eq : c.loc = k
  · have kl := eq.symm.trans id
    clear eq
    subst k
    rw [hit] at get
    cases get
    exact ⟨c,RawHeap.find_replace hit c id,addr,size⟩
  exact ⟨d,(RawHeap.find_other eq h.blocks).trans get,rfl,rfl⟩

theorem Extends.write {off bytes} (ok : h.writeBytes l off bytes = some g) : Extends h g := by
  unfold RawHeap.writeBytes at ok
  split at ok
  · contradiction
  rename_i b hit
  split at ok <;> cases ok
  exact edit hit _ (RawHeap.loc_of_find (a := b) hit) rfl rfl

theorem Extends.free (ok : h.freeBlock l = some g) : Extends h g := by
  unfold RawHeap.freeBlock at ok
  split at ok
  · rename_i b hit
    split at ok <;> cases ok
    exact edit hit _ (RawHeap.loc_of_find (a := b) hit) rfl rfl
  contradiction

theorem Extends.bits (h' : Extends h g) (ok : mssaBits h v = some w) : mssaBits g v = some w := by
  cases v with
  | word => exact ok
  | ptr l off =>
    rw [mssaBits] at ok ⊢
    obtain ⟨b,hit,addr⟩ := option_bind_some ok
    obtain ⟨_,get,base,size⟩ := h'.blocks _ _ hit
    rw [get]
    simp only [Option.bind_eq_bind,Option.bind_some,base,size]
    exact addr
  | _ => contradiction

theorem Extends.word {s t : MSSACore} {i} (h' : Extends s.heap t.heap)
    (regs : t.regs = s.regs) (hit : s.word i = some w) : t.word i = some w := by
  obtain ⟨_,get,bits⟩ := option_bind_some hit
  rw [MSSACore.word,regs,get]
  exact h'.bits bits

theorem readAddr {r : RawState} {i} (addr : RawMachine.addr r i = some w) :
    ∃ l off, r.regs.find? i = some (.ptr l off) ∧ mssaBits r.heap (.ptr l off) = some w := by
  obtain ⟨_,natAddr,rfl⟩ := Option.map_eq_some_iff.mp addr
  obtain ⟨⟨l,off⟩,ptr,act⟩ := option_bind_some natAddr
  obtain ⟨val,get,eq⟩ := option_bind_some ptr
  cases val <;> try contradiction
  cases eq
  obtain ⟨_,hit,getAddr⟩ := option_bind_some act
  obtain ⟨_,ok,res⟩ := option_bind_some getAddr
  cases res
  refine ⟨l,off,get,?_⟩
  rw [mssaBits,hit]
  simp only [Option.bind_eq_bind,Option.bind_some,ok]
  rfl

end LambekX86Proof.ValMach
