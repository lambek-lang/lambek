import LambekX86Proof.ValFlatAnchoredStraight
import LambekX86Proof.ValFlatAnchoredHidden

/-! No entry stores are lost when branches are redirected. Tie the
prefix to the first block, including a zero-length prefix. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

namespace Listing

variable {fr : NativeLower.Frame} {fn : MSSAFunc} {xs : NativeLower.Code}
  {rs : List NativeReg} {c : Alu.Context} {i j k : Nat}

theorem Straight.store (r : X86Reg) (n : Nat) :
    Straight (NativeLower.slot true (.x86Gpr r) n) := by
  intro x mem
  cases mem with
  | head => exact ⟨trivial,fun _ _ _ => rfl,fun _ => rfl,fun h => h⟩
  | tail _ h => contradiction

theorem Straight.saves (cal : Callees rs) (ok : Ctrl.sequence fr true rs = .ok xs) :
    Straight xs := by
  induction rs generalizing xs with
  | nil => cases Except.ok.inj ok; exact fun _ h => nomatch h
  | cons x rs ih =>
    obtain ⟨r,n,rest,rfl,_,_,tail,rfl⟩ := head_slot cal ok
    exact (store r n).append (ih (fun s m => cal s (.tail _ m)) tail)

theorem Straight.hidden (abi : Run.ScalarResult fn) :
    Straight (hiddenSlot fn fr) := by
  rcases abi with a|a|⟨a,_⟩ <;> simp only [hiddenSlot,a]
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  exact store _ _

theorem Straight.prologue (fr : NativeLower.Frame) :
    Straight (NativeLower.prologue .x86_64 fr) := by
  intro x mem
  unfold NativeLower.prologue at mem
  dsimp only at mem
  split at mem <;> try contradiction
  split at mem
  · cases List.mem_singleton.mp mem
    exact ⟨trivial,fun _ _ _ => rfl,fun _ => rfl,fun h => h⟩
  split at mem <;> simp [NativeLower.intel] at mem
  all_goals
    first | (rcases mem with rfl|rfl|rfl) | (rcases mem with rfl|rfl)
    all_goals exact ⟨trivial,fun _ _ _ => rfl,fun _ => rfl,fun h => h⟩

theorem uniqueEnd (a : AtCode c i j xs) (b : AtCode c i k xs) : j = k := by
  obtain ⟨_,eq,_,rfl⟩ := a
  obtain ⟨_,hit,_,rfl⟩ := b
  cases Option.some.inj (eq.symm.trans hit)
  rfl

theorem linkOfPrologue {rest : NativeLower.Code} {tail : List NativeBlock}
    (spec : c.fn.native.frame = fr.spec)
    (blocks : c.fn.native.blocks = ⟨0,NativeLower.prologue .x86_64 fr ++ rest⟩::tail)
    (on : fr.link = true) : linked c.fn.native = true := by
  have pow := (checkedAlignment c).2.1
  have mult := (checkedAlignment c).2.2
  rw [spec] at pow mult
  obtain ⟨k,power⟩ := pow
  have le := Nat.le_of_dvd (show 0 < fr.spec.align by rw [power]; exact Nat.pow_pos (by decide)) mult
  simp only [linked,blocks,List.head?_cons,Option.map_some,spec,NativeLower.prologue,on,
    Bool.not_true,Bool.false_eq_true,↓reduceIte]
  by_cases small : fr.spec.align > 16
  · simp [small]
  have eq : fr.spec.align = 16 := by omega
  by_cases z : fr.spec.bytes = 0 <;> simp [NativeLower.intel,eq,z]

end Listing

namespace Run
open Listing
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {fn : MSSAFunc} {fr : NativeLower.Frame}
  {saves : NativeLower.Code} {out : NativeLower.Out}

theorem Main.firstBlock (main : r.Main fn t) (abi : ScalarResult fn)
    (save : NativeLower.protect (initialCtx m fn fr) 0 true = .ok saves)
    (script : NativeLower.expr (initialCtx m fn fr) {} (firstOut fr fn saves) t.expr = .ok out)
    (blocks : f.native.blocks = NativeLower.forwardJumps fn.id (completed out)) :
    ∃ rest tail, f.native.blocks =
      ⟨0,NativeLower.prologue .x86_64 fr ++ (saves ++ hiddenSlot fn fr) ++ rest⟩::tail := by
  have member := List.mem_of_find?_eq_some main.found
  have valid := (scalarFunc r.valid member).2.2.2
  rw [← main.expr] at valid
  have cal := Shrink.atSite (checkFlatX86_sw r.valid) (checkFlatX86_iff.mp r.valid).1 member 0
  have h := (Straight.prologue fr).append ((Straight.saves cal
    (fr := fr) (xs := saves) save).append (Straight.hidden (fr := fr) abi))
  obtain ⟨rest,tail,eq⟩ := (Listing.Keeps.expression valid script).printed
    (bs := completed out) (.inl rfl) h.intel (by simp [firstOut,List.append_assoc])
  rw [blocks,eq]
  exact h.first (bs := tail) fn.id rest

end Run
end LambekX86Proof.Flat.Stitch
