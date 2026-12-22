import LambekX86Proof.ValFlatTemplatesCtrlLayout

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

private theorem place_le {text : Array Byte} {rev : List FlatSite} {off} {xs : Template} :
    off ≤ (place text off rev xs).1 := by
  induction xs generalizing off rev with
  | nil => exact Nat.le_refl _
  | cons hd tail ih =>
    exact Nat.le_trans (Nat.le_add_right off _) (ih (rev := _::_))

theorem label_limits {text start fn g}
    (layout : layoutFunc text start fn = some g) :
    start < g.stop ∧ ∀ id off, g.labels.lookup id = some off → off < g.stop := by
  unfold layoutFunc at layout
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
  obtain ⟨_,_,⟨labels,rev,stop⟩,_,_,guarded,rfl⟩ := layout
  have le : stop ≤ (place text stop rev (pad (Phys.pad16 (stop-start)))).1 := place_le
  simp [guard] at guarded
  refine ⟨Nat.lt_of_lt_of_le guarded.1 le,?_⟩
  intro id off hit
  change labels.reverse.lookup id = some off at hit
  have mem : (id,off) ∈ labels := by
    apply List.mem_reverse.mp
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]; simp
  exact Nat.lt_of_lt_of_le (guarded.2.2 id off mem) le

private theorem covers {view layout fn off data ss}
    (checked : checkSites view layout fn off data ss = true) : fn.stop ≤ off + data.length := by
  induction ss generalizing off data with
  | nil =>
    simp [checkSites] at checked
    rw [checked]; omega
  | cons site ss ih =>
    simp only [checkSites,Bool.and_eq_true,beq_iff_eq,List.length_take] at checked
    have := ih checked.2
    rw [List.length_drop] at this
    have := checked.1.1.2
    omega

theorem label_low {id off} (code : Code c.view c.base c.fp v)
    (label : c.fn.labels.lookup id = some off) : (c.pcAt off).toNat < 2^47 := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  obtain ⟨lt,all⟩ := label_limits (placed.lookup c.member).2
  have upper := all _ _ label
  have ok := (checkFlatX86_checked c.valid c.placed).2.2 _ c.member
  have bound := covers (Bool.and_eq_true_iff.mp ok).2
  rw [List.length_drop] at bound
  have := code.low
  unfold Context.pcAt pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt] <;> omega

theorem forwarded_labels {bs tail : List NativeBlock} {ls : List Nat}
    (code : Code c.view c.base c.fp v)
    (closed : ∀ i j x, NativeBlock.mk i [x] ∈ bs → Flow.localJump c.fn.native.id x = some j →
      j ∈ bs.map NativeBlock.id)
    (targets : ls ⊆ bs.map NativeBlock.id)
    (out : c.fn.native.blocks = NativeLower.forwardJumps c.fn.native.id bs) :
    AllLabels c (planFor c.fn.native.id bs tail) ls := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  intro id mem
  obtain ⟨_,_,off,hit,_⟩ := forwardJumps_target closed (targets mem) out (placed.lookup c.member).2
  exact ⟨off,hit,label_low code hit⟩

theorem conditional_block {s : MSSAState} {limit q yes no test inv cc id}
    (run : s.status = .running) (expr : s.expr = .branch q [yes,no])
    (eval : evalMachCond s.toMSSACore q = some (MachCond.arm test))
    (span : AtCode c i j [.x (.jcc (if inv then NativeLower.inverse cc else cc)
      (c.fn.native.id,id))])
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (target : Target c id dest) (flags : (cond cc).holds a.flags = test)
    (k : MSSAStep ⟨c.prog,limit⟩ s {s with expr := if test then yes else no} →
      c.wp Q {a with rip := if test = inv then c.pcAt j else c.pcAt dest} v) : c.wp Q a v := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jcc (if inv then NativeLower.inverse cc else cc))
    (target := .pc (c.fn.native.id,id)) (n := 6) span ip
  simp only [resolve,address,FlatFunc.target,target.1,beq_self_eq_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,guard,↓reduceIte] at res
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := res
  exact conditional run c.ready code expr eval (inv := inv) site flags (relocated ..) target.2 k

end Ctrl
end LambekX86Proof.Flat
