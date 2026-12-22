import LambekX86Proof.ValFlatAnchoredMapped
import LambekX86Proof.ValFlatPreserveWrapper
import LambekX86Proof.ValFlatTemplatesMemCall

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v y : V} {a : IntRegs}
  {sp i j n : Nat} {map : HeapMap} {p : U64} {f : FlatFunc} {name : String} {Q : Post}

structure Stub (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (s : MSSAState) (map : HeapMap) (sp j : Nat) (v y : V) (p : U64) : Prop where
  current : Current r fn fr sp map s y
  addr : p.toNat + 8 = sp
  slot : ReturnSlot r.fp y p (pc view r.base j)
  write : StackWrite r.fp v y r.x.frames r.x.rsp (sp-headroom) p (pc view r.base j)

theorem Stub.heap (stub : Stub r fn fr s map sp j v y p) :
    HeapRel r.fp y s.heap map :=
  stub.current.part.full stub.current.area.heap stub.current.ambient.reservation.pages
    (Nat.le_trans stub.write.accessed (by have := stub.addr; omega))

theorem Current.slot (cur : Current r fn fr sp map s v) (rsp : (a.gpr.get .rsp).toNat = sp) :
    ∃ p : U64, a.gpr.get .rsp = p + 8#64 ∧ p.toNat+8 = sp ∧
      sp-headroom ≤ p.toNat ∧ p.toNat + 8 ≤ r.x.rsp ∧ p.toNat % 8 = 0 := by
  let p := a.gpr.get .rsp - 8#64
  have floor := cur.floor
  have enough : 8 ≤ sp := by unfold headroom at floor; omega
  have eq : p.toNat = sp-8 := by
    change BitVec.toNat (a.gpr.get .rsp - 8#64) = _
    rw [BitVec.toNat_sub_of_not_usubOverflow]
    · rw [← rsp]; rfl
    simpa [BitVec.usubOverflow] using (rsp.symm ▸ enough : 8 ≤ (a.gpr.get .rsp).toNat)
  have := cur.area.hi
  have := cur.aligned
  refine ⟨p,(BitVec.sub_add_cancel ..).symm,?_⟩
  unfold headroom
  omega

theorem Current.invoke (cur : Current r fn fr sp map s v)
    (path : Reached view l m r.base s)
    (rsp : (a.gpr.get .rsp).toNat = sp)
    (win : Mem.Window view m l f i j [.x (.callExtern 0 name)])
    (hit : stub name = some n) (rip : a.rip = pc view r.base i)
    (low : (pc view r.base n).toNat < 2^47)
    (k : ∀ p y, Stub r fn fr s map sp j v y p →
      r.block Q {a.set .rsp p with rip := pc view r.base n} y) : r.block Q a v := by
  obtain ⟨p,add,eq,lo,hi,al⟩ := cur.slot rsp
  have reserve := cur.ambient.reservation
  have probe := reserve.probe lo hi al
  obtain ⟨len,delta,site,rfl,link⟩ := Mem.callSite win hit rip
  refine .step (callSite (c := r.context f win.member) (dest := n) site link low cur.code
    reserve.pages probe (Nat.le_trans cur.text lo) add (path.abort cur.ambient.trace) ?_)
    (fun _ _ h => h)
  intro z done
  have write := done.write a reserve lo hi
  have seq : Stores r.fp r.x.frames r.x.rsp (sp-headroom) (sp-headroom) sp v z :=
    .cons lo (Nat.le_of_eq eq) write .refl
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid cur.area.member cur.area.plan
  exact k p z ⟨cur.privateStores bounds seq (Nat.le_refl _) (Nat.le_add_right ..),
    eq,done.slot,write⟩

end LambekX86Proof.Flat.Stitch
