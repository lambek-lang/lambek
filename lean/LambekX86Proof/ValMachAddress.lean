import LambekX86Proof.ValMachStep

/-! Address folding, including slot reuse and byte offsets. Only dereferences
require strict bounds. Forming a LEA can preserve a one-past pointer. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

theorem immAdd (a b : Int) : mssaImm (a+b) = mssaImm a + mssaImm b := by
  let m := (2^64 : Int)
  have pos : 0 < m := by decide
  have ha := Int.emod_nonneg a (Int.ne_of_gt pos)
  have hb := Int.emod_nonneg b (Int.ne_of_gt pos)
  change UInt64.ofNat ((a+b)%m).toNat = UInt64.ofNat (a%m).toNat + UInt64.ofNat (b%m).toNat
  rw [Int.add_emod,Int.toNat_emod (Int.add_nonneg ha hb) (Int.le_of_lt pos),
    Int.toNat_add ha hb,← UInt64.ofNat_add]
  exact UInt64.ofNat_toNat (x := UInt64.ofNat ((a%m).toNat+(b%m).toNat))

structure Addresses (c : Ctx) (v : Values) (s : MSSACore) : Prop where
  stack : ∀ {r k n a root}, c.facts.get r = some (.stackAlloc k n a root) →
    c.frames[k]? = some root → ∃ l size, s.stackSlots.lookup k = some (l,size) ∧
      mssaBits s.heap (.ptr l 0) = some (v r)
  base : ∀ {r x d dst}, c.facts.get r = some (.leaAddr (.baseDisp x d) dst) →
    v r = v x + mssaImm d
  sib : ∀ {r x y k d dst}, c.facts.get r = some (.leaAddr (.sib x y k d) dst) →
    [1,2,4,8].contains k = true ∧ v r = v x + v y * UInt64.ofNat k + mssaImm d
  rip : ∀ {r id d dst}, c.facts.get r = some (.leaAddr (.ripStatic id d) dst) →
    ∃ l x, s.heap.staticLocs.lookup id = some l ∧ mssaBits s.heap (.ptr l 0) = some x ∧
      v r = x + mssaImm d

variable {c : Ctx} {v : Values} {s : MSSACore}

theorem Addresses.baseAddr (h : Addresses c v s) {r d}
    (read : Inputs v s (c.base r d).regs) :
    evalAddr s (c.base r d) = some (v r + mssaImm d) := by
  unfold Ctx.base at read ⊢
  split
  · rename_i k n a root get
    rw [get] at read
    split
    · rename_i live
      obtain ⟨l,size,slot,bits⟩ := h.stack get (beq_iff_eq.mp live)
      rw [evalAddr,slot]
      simp only [Option.bind_eq_bind,Option.bind_some,bits]
      rfl
    · rename_i miss
      simp only [miss] at read
      exact evalAddr_baseDisp (read r (List.mem_singleton_self _)) _
  · split at read
    · grind
    · exact evalAddr_baseDisp (read r (List.mem_singleton_self _)) _

theorem Addresses.addr (h : Addresses c v s) {p off}
    (read : Inputs v s (c.addr p off).regs) :
    evalAddr s (c.addr p off) = some (v (c.reg p) + UInt64.ofNat off) := by
  rw [← immNat]
  unfold Ctx.addr at read ⊢
  dsimp only at read ⊢
  split
  · rename_i dep
    rw [ite_eq_left dep] at read
    exact evalAddr_baseDisp (read _ (List.mem_singleton_self _)) _
  · rename_i dep
    rw [ite_eq_right dep] at read
    split
    · rename_i a dst get
      rw [get] at read
      cases a with
      | baseDisp x d =>
        rw [h.base get,UInt64.add_assoc,← immAdd]
        exact h.baseAddr read
      | sib x y k d =>
        obtain ⟨valid,eq⟩ := h.sib get
        change Inputs v s [x,y] at read
        rw [eq,UInt64.add_assoc _ (mssaImm d),← immAdd]
        exact evalAddr_sib (read x (by simp)) (read y (by simp)) valid _
      | ripStatic id d =>
        obtain ⟨l,x,loc,bits,eq⟩ := h.rip get
        simp only [evalAddr,loc,Option.bind_eq_bind,Option.bind_some,bits,eq,
          immAdd,UInt64.add_assoc]
        rfl
      | stackSlot =>
        exact evalAddr_baseDisp (read _ (List.mem_singleton_self _)) _
    · split at read
      · grind
      · exact h.baseAddr read

theorem bitsOfPtrWord {heap : RawHeap} {l off x}
    (word : heap.ptrWord .w64 l off = some x) :
    mssaBits heap (.ptr l off) = some x := by
  unfold RawHeap.ptrWord at word
  obtain ⟨b,get,rest⟩ := option_bind_some word
  obtain ⟨_,ok,eq⟩ := option_bind_some rest
  have good := guarded ok
  simp only [Bool.and_eq_true,decide_eq_true_iff] at good
  rw [mssaBits,get]
  cases eq
  simp [guard,Nat.le_of_lt good.1.1]

theorem resolveBits {heap : RawHeap} {l off x n bs} (wf : heap.wellFormed .w64 = true)
    (read : heap.readBytes l off n = some bs) (pos : 0 < n)
    (bits : mssaBits heap (.ptr l off) = some x) : resolvePtr heap x = some (.ptr l off) := by
  unfold RawHeap.readBytes at read
  split at read <;> try contradiction
  rename_i b get
  split at read <;> try contradiction
  rename_i good
  obtain ⟨w,word⟩ := Verify.ptrWord_of_geom (off := off) wf get
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) good.2.1)
  have eq := Option.some.inj (bits.symm.trans (bitsOfPtrWord word))
  rw [eq]
  exact resolvePtr_ptrWord wf (fun _ found => by cases found.symm.trans get; exact good.1) word

theorem load {l off x bs y} {w : IntWidth} (wf : s.heap.wellFormed .w64 = true)
    (read : s.heap.readBytes l off w.byteWidth = some bs)
    (bits : mssaBits s.heap (.ptr l off) = some x)
    (decode : decodeWidth w bs = some y) : s.load w x = some y := by
  have resolved := resolveBits wf read (by cases w <;> decide) bits
  simp only [MSSACore.load,resolved,Option.bind_eq_bind,Option.bind_some,read,decode]

theorem store {l off x bs heap} (wf : s.heap.wellFormed .w64 = true)
    (write : s.heap.writeBytes l off bs = some heap) (pos : 0 < bs.length)
    (bits : mssaBits s.heap (.ptr l off) = some x) : resolvePtr s.heap x = some (.ptr l off) := by
  unfold RawHeap.writeBytes at write
  split at write <;> try contradiction
  rename_i b get
  split at write <;> try contradiction
  rename_i good
  obtain ⟨w,word⟩ := Verify.ptrWord_of_geom (off := off) wf get
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) good.2.2.1)
  have eq := Option.some.inj (bits.symm.trans (bitsOfPtrWord word))
  rw [eq]
  exact resolvePtr_ptrWord wf (fun _ found => by cases found.symm.trans get; exact good.1) word

end LambekX86Proof.ValMach
