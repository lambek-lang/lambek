import LambekX86Proof.ValFlatAnchoredCount
import LambekX86Proof.ValFlatAnchoredStepSpan
import LambekX86Proof.ValFlatAnchoredLast

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower LambekSpec

variable {m : MSSAProg} {c : Ctx} {env : Scope} {s t : Out} {es : List MSSAExpr}
  {e : MSSAExpr} {ls : List Nat} {n id : Nat} {bs : List NativeBlock}

theorem exactLast (done : Committed t bs) (last : Ends n t.rev.reverse) :
    ∃ tail, bs = t.blocks.toList ++ ⟨t.label,t.rev.reverse⟩ :: tail := by
  rcases done with rfl|⟨l,rest,eq⟩
  · exact ⟨[],by simp [completed]⟩
  obtain ⟨pre,i,last,intel,_⟩ := last
  have rev := congrArg List.reverse last
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_singleton,
    List.singleton_append] at rev
  have block : (t.start l).blocks = t.blocks.push ⟨t.label,t.rev.reverse⟩ := by
    simp only [Out.start,rev]
    split <;> first | rfl | rename_i he; cases he; exact False.elim intel
  exact ⟨rest,by rw [← eq,block,Array.toList_push,List.append_assoc]; rfl⟩

theorem Script.label (script : Script bs c env s e) (valid : checkScalarExpr m e = true) :
    s.label ∈ bs.map NativeBlock.id := by
  obtain ⟨out,h,done⟩ := script
  obtain ⟨rest,tail,eq⟩ := (Keeps.expression valid h).printed (xs := []) done (by simp) (by simp)
  rw [eq,List.map_append,List.map_cons]
  exact List.mem_append_right _ (.head _)

theorem labels (valid : checkScalarArms m es = true) (len : ls.length = es.length)
    (ok : NativeLower.arms c env s ls es = .ok t) (done : Committed t bs) :
    ls ⊆ bs.map NativeBlock.id := by
  induction es generalizing ls s with
  | nil => simp at len; rw [len]; simp
  | cons head es ih =>
    cases ls with
    | nil => simp at len
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨u,first,rest⟩ := bindResult ok
      obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp valid
      have script : Script bs c env (s.start l) head := ⟨_,first,done.arms rest⟩
      exact List.cons_subset.mpr ⟨script.label yes,ih more (Nat.succ.inj len) rest⟩

theorem armScript (valid : checkScalarArms m es = true)
    (ok : NativeLower.arms c env s ls es = .ok t) (done : Committed t bs)
    (pick : ls[n]? = some id) (chosen : listGet es n = some e) :
    e ∈ es ∧ ∃ x : Out, x.site = s.site + Live.counts (es.take n) ∧ x.label = id ∧
      x.rev = [] ∧ Script bs c env x e := by
  induction es generalizing ls s n with
  | nil => cases chosen
  | cons head es ih =>
    cases ls with
    | nil => simp at pick
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨u,first,rest⟩ := bindResult ok
      obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp valid
      cases n with
      | zero =>
        cases Option.some.inj pick
        cases Option.some.inj chosen
        exact ⟨.head _,s.start id,rfl,rfl,rfl,_,first,done.arms rest⟩
      | succ n =>
        obtain ⟨hit,x,site,more⟩ := ih (n := n) more rest (by simpa using pick) chosen
        rw [Live.emitted yes first,Nat.add_assoc] at site
        exact ⟨.tail _ hit,x,site,more⟩

end LambekX86Proof.Flat.Stitch.Listing
