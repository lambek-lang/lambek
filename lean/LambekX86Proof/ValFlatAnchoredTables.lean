import LambekX86Proof.ValFlatAnchoredRoute
import LambekX86Proof.ValFlatAnchoredCurrent
import LambekX86Proof.ValFlatTemplatesCtrlKeys

namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {s : MSSAState} {map : HeapMap} {v y : V}
  {sp : Nat} {f : FlatFunc} {mem : f ∈ l.funcs} {t : Alu.FileRegs}

theorem Current.tables (cur : Current r fn fr sp map s v) (rsp : (t.get .rsp).toNat = sp)
    (writes : Branch.Writes (site r s sp f mem) t v y) :
    Branch.Tables (site r s sp f mem) y := by
  have bias : r.base % 4 = 0 := by
    have := r.image.aligned
    unfold pageBytes at this
    omega
  have floor := cur.floor
  have stable := cur.resident.below (lo := (t.get .rsp).toNat-headroom) (by omega) writes.keepBelow
  have ro : l.roAddr+l.roBytes.length ≤ view.bssVaddr ∧
      PointsTo y.kernel.space r.fp y.mem .read (r.base+l.roAddr) l.roBytes := by
    by_cases empty : l.roBytes = []
    · rw [empty,List.length_nil,Nat.add_zero]
      exact ⟨Statics.roStart r,.nil⟩
    have range : view.roRange = some (l.roOff,l.roAddr,l.roBytes) := by
      rw [checkFlatX86_rodata r.valid r.layout]
      simp [FlatLayout.roRange,empty]
    obtain ⟨endp,_,pt⟩ := stable.ro _ _ _ range
    exact ⟨endp,pt⟩
  have low : r.base+l.roAddr+l.roBytes.length < 2^47 := by
    have := r.image.bssLow
    omega
  exact fun _ _ _ => Link.mapped (Link.unique_keys (r.context f mem)) bias low ro.2

end LambekX86Proof.Flat.Stitch
