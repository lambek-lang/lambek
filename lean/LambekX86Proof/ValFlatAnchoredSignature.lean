import LambekX86Proof.ValFlatAnchoredPorts

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}

structure Signature (abi : CallABI) : Prop where
  args : Slots abi.stackBytes abi.args
  result :
    (abi.returnABI = .direct ∧ Registers abi.rets ∧ Slots 0 abi.rets) ∨
    (abi.returnABI = .bare ∧ Memory abi.rets ∧ Slots abi.stackBytes abi.rets) ∨
    (abi.returnABI = .sret (.x86Gpr .r10) ∧ Memory abi.rets ∧ Slots abi.sretBytes abi.rets ∧
      abi.sretBytes = 8*abi.rets.length ∧ 0 < abi.sretBytes)

theorem pools (cc : CallConv) :
    let a := targetABI .x86_64 cc
    (∀ g ∈ a.argGprs, Volatile g) ∧ (∀ g ∈ a.retGprs, Volatile g) := by
  have one : ∀ g ∈ ([.x86Gpr .rax,.x86Gpr .rdx,.x86Gpr .rcx,.x86Gpr .rsi,
      .x86Gpr .rdi,.x86Gpr .r8,.x86Gpr .r9] : List NativeReg), Volatile g := by
    intro g hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨_,rfl,by unfold Alu.Usable; decide,by unfold CalleeSaved; decide⟩
  cases cc <;> constructor <;> intro g h <;> apply one <;>
    simp [targetABI,x86ArgGprs,x86RetGprs] at h ⊢ <;> grind

private def fields (p : Layout) (cc : CallConv) (hidden : Bool)
    (ps rs : List VClass) (floor : Nat) : CallABI :=
  let a := targetABI .x86_64 cc
  let args := p a.argGprs a.argVecs 0 ps
  let results := p (if hidden then [] else a.retGprs) (if hidden then [] else a.retVecs) 0 rs
  let raw := if cc = .bare then max args.2 results.2 else max args.2 floor
  { args := args.1, rets := results.1
    returnABI := if hidden then .sret a.sretReg else if cc = .bare then .bare else .direct
    stackBytes := raw + (16 - raw % 16) % 16
    sretBytes := if hidden then results.2 else 0 }

private theorem describe {p : Layout} {hidden : Bool} {floor : Nat}
    (eq : abi = fields p cc hidden ps rs floor)
    (layout : Places p)
    (args : ∀ v ∈ ps, v = .gpr) (rets : ∀ v ∈ rs, v = .gpr)
    (ind : hidden = true → 0 < rs.length)
    (direct : hidden = false → cc ≠ .bare → rs.length ≤ (targetABI .x86_64 cc).retGprs.length)
    (a : abi.args.Pairwise (CallSlot.Separate .w64)) (b : abi.rets.Pairwise (CallSlot.Separate .w64)) :
    Signature abi ∧ abi.args.length = ps.length ∧ abi.rets.length = rs.length := by
  subst abi
  let t := targetABI .x86_64 cc
  let slots := p t.argGprs t.argVecs 0 ps
  let returns := p (if hidden then [] else t.retGprs) (if hidden then [] else t.retVecs) 0 rs
  have ins : Arranged t.argGprs 0 ps slots := layout.arranged args (pools cc).1 rfl
  have outs : Arranged (if hidden then [] else t.retGprs) 0 rs returns :=
    layout.arranged rets (by split; exact fun _ h => nomatch h; exact (pools cc).2) rfl
  refine ⟨⟨(Slots.mk ins.valid a).widen ?_,?_⟩,ins.count,outs.count⟩
  · unfold fields
    dsimp only
    apply Nat.le_trans _ (Nat.le_add_right ..)
    split <;> exact Nat.le_max_left ..
  let res := Slots.mk outs.valid b
  by_cases h : hidden = true
  · have size : returns.2 = 8*returns.1.length := by
      rw [outs.count,outs.size,h]; simp
    right; right
    refine ⟨by simp [fields,h,targetABI],outs.mem (by simp [h]),?_,?_,?_⟩
    · simpa only [fields,returns,h,↓reduceIte] using res
    · simpa only [fields,returns,h,↓reduceIte] using size
    have := ind h
    have pos : 0 < returns.2 := by rw [size,outs.count]; omega
    simpa only [fields,returns,h,↓reduceIte] using pos
  · have h : hidden = false := Bool.eq_false_iff.mpr h
    by_cases bare : cc = .bare
    · right; left
      refine ⟨by simp [fields,h,bare],outs.mem (by simp [h,t,bare,targetABI,x86RetGprs]),?_⟩
      apply res.widen
      subst cc
      simp only [fields,↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_right ..)
    have small : rs.length ≤ (if hidden then [] else t.retGprs).length := by
      simpa only [h,Bool.false_eq_true,↓reduceIte] using direct h bare
    exact .inl ⟨by simp [fields,h,bare],outs.regs small,
      res.widen (by rw [outs.size,Nat.sub_eq_zero_of_le small]; decide)⟩

theorem signature (cc : CallConv) (args : ∀ v ∈ ps, v = .gpr) (rets : ∀ v ∈ rs, v = .gpr) :
    let a := callABI .x86_64 cc ps rs
    Signature a ∧ a.args.length = ps.length ∧ a.rets.length = rs.length := by
  obtain ⟨left,right,_⟩ := callABI_nonoverlap .x86_64 cc ps rs
  refine describe (cc := cc) (abi := callABI .x86_64 cc ps rs) rfl ?_ args rets ?_ ?_ left right
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro test
    cases rs with
    | nil => cases cc <;> contradiction
    | cons => exact Nat.zero_lt_succ _
  intro test notBare
  cases cc with
  | bare => contradiction
  | sysv =>
    change rs.length ≤ 2
    change (true && decide (rs.length > 2)) = false at test
    simpa using test
  | fast =>
    change rs.length ≤ 7
    have count : rs.countP (fun c => c.bank == .gpr) = rs.length := by
      exact List.countP_eq_length.mpr (fun x hx => by rw [rets x hx]; rfl)
    change (true && (decide (rs.countP (fun c => c.bank == .gpr) > 7) ||
        decide (rs.countP (fun c => c.bank == .vec) > 4))) = false at test
    simp [count] at test
    exact test.1

end LambekX86Proof.Flat.Stitch.Abi
