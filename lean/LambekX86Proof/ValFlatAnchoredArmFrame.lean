import LambekX86Proof.ValFlatAnchoredTravel
import LambekX86Proof.ValFlatAnchoredAfterHeap

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a b d : IntRegs} {map : HeapMap} {v y : V}
  {sp : Nat} {f : FlatFunc} {mem : f ∈ l.funcs} {xs : List Nat}

theorem Hint.PointOK.armFrame (ok : Hint.PointOK m c pt)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (loaded : Mem.Loaded s.toMSSACore c.ins a b) (same : Keeps b.gpr d.gpr)
    (writes : Branch.Writes (Current.site r s sp f mem) b.gpr v y)
    (defs : pt.defs = []) (e : MSSAExpr) (sub : xs ⊆ pt.liveOut) :
    AtPoint r c pt sp entry map xs {s with expr := e} d y ∧
    Above r.fp v y (sp+c.fr.spec.bytes) := by
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid ok.member old.current.area.plan
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  unfold Branch.Writes at writes
  rw [rsp] at writes
  have cur := old.current.privateStores bounds writes (Nat.le_refl _) (Nat.le_add_right ..)
  refine ⟨⟨{cur with area := {cur.area with}},old.abi,?_,?_,?_,?_⟩,
    fun h => writes.above (Nat.le_trans (Nat.le_add_right ..) h)⟩
  · rw [same .rsp (by decide) (by decide),rsp]
  · intro g cs
    have saved := old.saved g cs
    split at saved
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨n,get,pt⟩ := saved
      exact ⟨n,get,writes.above (Nat.le_add_right ..) pt⟩
    rename_i h
    rw [ite_eq_right h,same _ (by simp [CalleeSaved] at cs; grind)
      (by simp [CalleeSaved] at cs; grind)]
    refine (Hint.reloadFrame loaded ?_).trans saved
    intro hit
    obtain ⟨⟨x,g⟩,mem,eq⟩ := List.mem_map.mp hit
    cases eq
    exact h (ok.protectedReg cs (Hint.inputsWritten mem pt))
  · exact fun eq => writes.above (Nat.le_add_right ..) (old.hidden eq)
  rw [← throughAll defs] at sub
  intro x hit
  refine PointThrough ok old.regs (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ h => sameRecipe rfl h) ?_ (fun _ _ _ _ => writes.above (Nat.le_add_right ..)) x (sub hit)
  intro x live u home
  have usable := Hint.usable (ok.physical _ _ home)
  exact (same _ (fun h => usable.2.1 (toX86Gpr_injective (s := .r10) h))
    (fun h => usable.2.2 (toX86Gpr_injective (s := .r11) h))).trans
      (ok.preserved loaded live home)

end LambekX86Proof.Flat.Stitch
