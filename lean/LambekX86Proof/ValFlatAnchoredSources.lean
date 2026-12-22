import LambekX86Proof.ValFlatAnchoredInputs
import LambekX86Proof.ValFlatAnchoredImage
import LambekX86Proof.ValFlatAnchoredArea
import LambekX86Proof.ValFlatTemplatesMemAddress

/-! Address provenance for replaying a memory operand or a reload. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fp : Footprint} {v : V} {s : MSSAState} {a b : IntRegs}
  {c : NativeLower.Ctx} {pt : Point} {f : FlatFunc}

namespace Statics
theorem codeBias (xs : List (FuncId × Nat)) (id base origin : Nat) :
    (xs.map (fun p => (p.1,base + (origin + p.2)))).lookup id =
      ((xs.map (fun p => (p.1,origin + p.2))).lookup id).map (base + ·) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.lookup_cons]
    split <;> first | rfl | exact ih

theorem dataBlock (r : Run view l m) (id n : Nat)
    (find : (image m l).data.lookup id = some n) :
    ∃ q t, l.heap.staticLocs.lookup id = some q ∧
      l.heap.getBlock q = some t ∧ t.baseAddr = l.roAddr + n := by
  obtain ⟨q,get⟩ := Option.isSome_iff_exists.mp ((raw r).complete _ _ find)
  obtain ⟨b,j,_,_,_,hit,ro,live,_,eq,_⟩ := (raw r).statics _ _ get
  cases Option.some.inj (hit.symm.trans find)
  rw [(checkFlatX86_data r.valid r.layout).2.2,FlatLayout.roRange] at ro
  split at ro <;> try contradiction
  cases ro
  exact ⟨q,b,get,live.1,by simpa using eq⟩

theorem symbols (img : AddressRel view r.base (image m l) s.heap) :
    Mem.Symbols view l f r.base s.toMSSACore := by
  refine Mem.symbols img (checkFlatX86_data r.valid r.layout).2.2 (dataBlock r) ?_
  intro id n hit
  have bias : s.heap.codeAddrs.lookup id =
      (l.heap.codeAddrs.lookup id).map (r.base + ·) := by
    rw [(raw r).code,img.code]
    simpa only [origin,Nat.zero_add,Nat.add_assoc] using
      codeBias (image m l).text id r.base (origin view)
  rw [bias] at hit
  obtain ⟨off,lookup,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨_,lookup,rfl⟩
end Statics

theorem lookupMember {α : Type} {xs : List (Nat × α)} {k : Nat} {y : α}
    (hit : xs.lookup k = some y) : (k,y) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rw [List.lookup_cons] at hit
    split at hit
    · rename_i h
      cases beq_iff_eq.mp h
      cases hit
      exact .head _
    · exact .tail _ (ih hit)

namespace Hint.Assignments
variable (asgn : Assignments c pt)
  (regs : RegsRel fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn)
  (loaded : Mem.Loaded s.toMSSACore c.ins a b)
include asgn loaded

theorem preservedSP : b.gpr.get .rsp = a.gpr.get .rsp := by
  apply loaded.2
  intro u x hit eq
  obtain ⟨r,h,ok,_⟩ := (asgn.inputs.assigned _ _ hit).2.2.1
  cases h
  exact ok.1 (toX86Gpr_injective (s := .rsp) eq.symm)

include regs
theorem operand {u : Nat} (hit : u ∈ pt.uses) :
    ∃ z w, Mem.Input c u z ∧ s.word u = some w ∧ b.gpr.get (reg z) = w.toBitVec := by
  obtain ⟨z,rd,free,w,src,phys⟩ := asgn.read regs loaded hit
  exact ⟨z,w,⟨rd,fun eq => free.2.1 (toX86Gpr_injective (s := .r11) eq),
    fun eq => free.2.2 (toX86Gpr_injective (s := .rsp) eq)⟩,src,phys⟩

theorem sources {mode : AddrMode} {cursor top : Nat} {map : HeapMap}
    (area : Area m c.f c.fr (a.gpr.get .rsp).toNat cursor top fp v map s)
    (img : AddressRel view r.base (Statics.image m l) s.heap)
    (uses : ∀ u ∈ mode.regs, u ∈ pt.uses) :
    Mem.Sources view l r.base s.toMSSACore b c mode := by
  refine ⟨fun _ h => asgn.operand regs loaded (uses _ h),?_,?_⟩
  · intro k d loc sz _ get
    obtain ⟨off,blk,slot,live,_,base,_⟩ := area.locals.slot _ _ _ (lookupMember get)
    refine ⟨off,blk,?_,live,?_⟩
    · rw [NativeLower.Ctx.stackOff,slot]; rfl
    · rw [asgn.preservedSP loaded]; exact base
  intro id d loc _ hit
  obtain ⟨blk,n,_,_,_,find,ro,live,_,base,_⟩ := img.statics _ _ hit
  obtain ⟨q,t,get,raw,addr⟩ := Statics.dataBlock r id n find
  rw [(checkFlatX86_data r.valid r.layout).2.2,FlatLayout.roRange] at ro
  split at ro <;> try contradiction
  cases ro
  exact ⟨blk,t,q,live,get,raw,by rw [base,addr,Nat.add_assoc]⟩
end Hint.Assignments
end LambekX86Proof.Flat.Stitch
