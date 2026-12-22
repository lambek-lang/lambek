import LambekX86Proof.ValFlatAnchoredFilter
import LambekX86Proof.ValFlatAnchoredResident
import LambekX86Proof.ValFlatAnchoredPartition
import LambekX86Proof.ValFlatAnchoredDispatch
import LambekX86Proof.ValFlatAnchoredRemat

/-! Memory at a body point. A reservation, not the current Linux
mapping, fixes the lower bound on usable stack addresses. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {s : MSSAState} {map : HeapMap} {v y : V}
  {sp lo hi start base stop : Nat} {f : FlatFunc} {mem : f ∈ l.funcs}

structure Current (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp : Nat) (map : HeapMap) (s : MSSAState) (v : V) : Prop where
  area : Area m fn fr sp (sp-headroom) r.x.rsp r.fp v map s
  vacant : Vacant s.heap map (sp-headroom) sp
  aligned : sp % 8 = 0
  floor : r.base+view.bssVaddr+32+headroom ≤ sp
  code : Code view r.base r.fp v
  image : AddressRel view r.base (Statics.image m l) s.heap
  below : ImageBelow (r.base+view.bssVaddr+32) v
  ambient : Ambient r.fp r.x.frames r.x.rsp (sp-headroom) s.ioLog v
  guard : StackGuard v
  part : Partition s.heap map sp r.x.rsp v
  filter : (v.kernel.task 0).seccomp = r.launch.seccomp
  resident : Resident r v s.heap map

namespace Current
variable (cur : Current r fn fr sp map s v)
include cur

theorem text : r.base+view.baseVaddr+view.textBytes.length ≤ sp-headroom := by
  have := cur.floor
  have := r.image.parsed.afterText
  rw [r.image.parsed.size]
  omega

theorem privateStores (bounds : Spill.Bounds fn fr start base stop)
    (writes : Stores r.fp r.x.frames r.x.rsp (sp-headroom) lo hi v y)
    (left : sp-headroom ≤ lo) (right : hi ≤ sp+stop) : Current r fn fr sp map s y := by
  obtain ⟨ambient,guard⟩ := writes.ambient cur.ambient cur.guard
  refine {cur with
    area := cur.area.privateStores bounds writes ?_ right
    code := writes.code cur.code (Nat.le_trans cur.text left)
    below := writes.image cur.below (by omega)
    part := cur.part.sweep cur.area.heap writes.sweep
    filter := writes.filter.trans cur.filter
    resident := cur.resident.below (by have := cur.floor; omega) writes.keepBelow
    ambient,guard}
  intro i b live j hit
  have := cur.vacant i b live j hit
  omega

abbrev site (r : Run view l m) (s : MSSAState) (sp : Nat) (f : FlatFunc) (mem : f ∈ l.funcs) :
    ScratchAlu.Site := ⟨view,l,m,r,s,f,mem,sp-headroom⟩

theorem setup {ctx : NativeLower.Ctx} {t : Alu.FileRegs}
    (path : Reached view l m r.base s) (arch : ctx.arch = .x86_64)
    (func : ctx.f = fn) (frame : ctx.fr = fr) (rsp : (t.get .rsp).toNat = sp) :
    ScratchAlu.Setup (site r s sp f mem) v t ctx s.toMSSACore := by
  refine ⟨arch,?_,⟨_,Statics.raw r,cur.image⟩,func.symm ▸ cur.area.member,?_,path.located.caps⟩
  · unfold ScratchAlu.Site.space
    rw [rsp]
    exact ⟨path,cur.code,cur.ambient.reservation,cur.ambient.trace,cur.aligned,
      Nat.le_of_eq (Nat.sub_add_cancel (by have := cur.floor; omega)),
      Nat.le_trans (Nat.le_add_right ..) cur.area.hi,cur.text⟩
  rw [rsp,frame,func]
  exact cur.area.locals

theorem mask {op : MSSAInstr} {n : MSSAExpr} {t : Alu.FileRegs}
    (inside : Inside (.step op n) fn.body) (rsp : (t.get .rsp).toNat = sp)
    (yes : Alu.needsTemp op = true) :
    ScratchAlu.Temp (site r s sp f mem) t fr.temp := by
  have plan := cur.area.plan
  have arch := (checkFlatX86_iff.mp r.valid).1
  unfold requirements at plan
  rw [arch] at plan
  obtain ⟨bound,pad,_⟩ := Alu.frame_temp (Alu.needs_temp _ _ yes inside _ _) plan
  refine ⟨?_,pad⟩
  change _ ≤ r.x.rsp
  have := cur.area.hi
  omega

theorem privateALU {op : MSSAInstr} {n : MSSAExpr} (inside : Inside (.step op n) fn.body)
    (bounds : Spill.Bounds fn fr start base stop)
    (front : Spill.Front (requirements m fn) (requirements m fn).outgoing
      fr.target fr.temp fr.hidden start)
    (dirty : ScratchAlu.dirty (site r s sp f mem) sp fr.temp (Alu.needsTemp op) v y) :
    Current r fn fr sp map s y ∧
      Above r.fp v y (sp+start) ∧ Above r.fp v y (sp+fr.hidden) := by
  unfold ScratchAlu.dirty at dirty
  have le := Nat.le_trans bounds.saves.bank.le bounds.bank.le
  split at dirty
  · rename_i yes
    have sz : 8 ≤ (requirements m fn).temp := by
      unfold requirements
      rw [(checkFlatX86_iff.mp r.valid).1]
      exact Alu.needs_temp _ _ yes inside _ _
    obtain ⟨_,h,k⟩ := front.temp sz
    exact ⟨cur.privateStores bounds dirty (by omega) (by omega),
      fun lb => dirty.above (by omega),fun lb => dirty.above (by omega)⟩
  exact ⟨cur.privateStores bounds dirty (Nat.le_refl _) (by omega),
    fun lb => dirty.above (by omega),fun lb => dirty.above (by omega)⟩

end Current
end LambekX86Proof.Flat.Stitch
