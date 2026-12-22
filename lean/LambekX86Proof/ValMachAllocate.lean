import LambekX86Proof.ValMachStack
import LambekX86Proof.ValMachHeap
import LambekX86Proof.ValMachBirth

/-! The allocation attempt is shared between the two machines. In
particular, alignment rejection, host refusal and collisions each consume
one choice and expose zero to the machine test. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {p : Prog} {ft : RawFuncTypes} {r : RawState} {s : MSSACore}
  {depth size align minA cell lo hi len ptr al mem base : Nat} {n a : UInt64}

theorem allocationAddress {h g : RawHeap} {l addr bytes alignment : Nat} {stack : Bool}
    (ok : h.allocBlock .w64 addr bytes alignment stack = some (l,g)) :
    mssaBits g (.ptr l 0) = some (.ofNat addr) ∧ (UInt64.ofNat addr).toNat ≠ 0 := by
  obtain ⟨_,_,_,get⟩ := RawHeap.alloc_fresh ok
  constructor
  · simp [mssaBits,get,guard]
  unfold RawHeap.allocBlock at ok
  split at ok
  · rename_i fits
    have pos := fits.2.1
    have lim : addr + bytes < 2 ^ 64 := fits.2.2.2.2.1
    change addr % 2 ^ 64 ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.ne_of_gt pos
  cases ok

structure Attempt (depth : Nat) (r : RawState) (s : MSSACore)
    (len ptr al k : Nat) (n : UInt64) (y : RawState) (t : MSSACore) : Prop where
  storage : Storage depth y t
  heap : Extends r.heap y.heap
  next : t.attempts = s.attempts + 1
  test : evalMachCond t (.testNz ptr) = some k
  other : ∀ i, i ≠ ptr → t.regs.find? i = s.regs.find? i
  log : y.ioLog = r.ioLog
  control : y.funcId = r.funcId
  raw : {y with regs := r.regs,heap := r.heap,nextAddr := r.nextAddr} = r
  mach : {t with expr := s.expr,regs := s.regs,heap := s.heap,nextAddr := s.nextAddr,attempts := s.attempts} = s
  result : (k = 1 ∧ y = r) ∨ (k = 0 ∧ ∃ l w, y.regs = (born r len ptr al l n).regs ∧
    mssaBits y.heap (.ptr l 0) = some w ∧ t.regs.find? ptr = some (.ptr l 0))

private theorem refused (st : Storage depth r s) (ptr) :
    Attempt depth r s len ptr al 1 n r ({s with heap := r.heap, nextAddr := r.nextAddr, attempts := s.attempts+1}.put ptr (.word 0)) := by
  refine ⟨{st with heap := rfl, next := rfl},.refl _,rfl,?_,fun i ne => SortedMap.find?_insert_ne _ _ ne,rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  simp only [evalMachCond,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same]
  rfl

theorem Storage.allocate (st : Storage depth r s)
    (width : p.wordWidth = .w64) (readN : RawMachine.word r size = some n)
    (readA : RawMachine.word r align = some a) (minA cell lo hi len ptr al mem base : Nat) :
    ∃ k y, RawMachine.narrow p ft s.choice r
        (.brAllocCell size align minA cell lo hi len ptr al mem base) = some (k,y) ∧
      Attempt depth r s len ptr al k n y (s.alloc n.toNat a.toNat minA ptr) := by
  rw [RawMachine.narrow,readA,width,MSSACore.alloc,st.next,st.heap]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Id.run,bind,pure]
  by_cases accept : (s.choice.allocSuccess && Verify.pow2 a.toNat && decide (a.toNat ≥ minA)) = true
  · have ok := accept
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨yes,pow⟩,le⟩ := ok
    simp only [yes,pow,Bool.not_true,Bool.false_or,decide_eq_false (Nat.not_lt_of_ge le),
      decide_eq_true le,Bool.and_self,Bool.false_eq_true,↓reduceIte,readN,Option.bind_eq_bind,
      Option.bind_some,RawMachine.allocate]
    cases alloc : r.heap.allocBlock .w64
        (s.choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr a.toNat)) n.toNat a.toNat false with
    | none => exact ⟨1,r,rfl,refused st ptr⟩
    | some pair =>
      obtain ⟨l,g⟩ := pair
      obtain ⟨bits,nz⟩ := allocationAddress alloc
      refine ⟨0,_,rfl,⟨⟨rfl,rfl,st.used,st.levels,st.slots,st.status⟩,.alloc alloc,rfl,?_,
        fun _ ne => SortedMap.find?_insert_ne _ _ ne,rfl,rfl,rfl,rfl,
        .inr ⟨rfl,l,_,?_,bits,SortedMap.find?_insert_same ..⟩⟩⟩
      · simp only [evalMachCond,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,bits,
        Option.bind_eq_bind,Option.bind_some,bne_iff_ne.mpr nz]
        rfl
      change (born r len ptr al l (.ofNat n.toNat)).regs = _
      rw [UInt64.ofNat_toNat]
  · have no : (!s.choice.allocSuccess || !Verify.pow2 a.toNat || decide (a.toNat < minA)) = true := by
      simp [Bool.and_eq_true] at accept
      simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_true_eq]
      cases y : s.choice.allocSuccess <;> cases u : Verify.pow2 a.toNat <;> simp [y,u] at accept ⊢
      exact accept
    rw [ite_eq_left no,ite_eq_right accept]
    exact ⟨1,r,rfl,refused st ptr⟩

end LambekX86Proof.ValMach
