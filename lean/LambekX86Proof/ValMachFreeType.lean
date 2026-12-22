import LambekX86Proof.ValMachTyped
import LambekX86Proof.ValMachFrame

/-! The base capability gives a positive byte range even for a release
whose operands do not include a length. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekSpec.Verify

theorem freeFrame {env : Env} {x y : Ctx} {j base mem}
    (ok : memory env x (.freeCell j base mem) = some y) : Frame x y := by
  obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some ok
  cases cap <;> try contradiction
  obtain ⟨_,_,use⟩ := option_bind_some run
  exact (Frame.take take).trans (.use use)

theorem Safe.freePositive {p : Prog} {types : RawProgTypes} {r : RawState} {j base mem e l b}
    (safe : Safe p types r) (run : r.status = .running)
    (pc : r.expr = .step (.mem (.freeCell j base mem)) e)
    (reg : r.regs.find? j = some (.ptr l 0)) (block : r.heap.getBlock l = some b) :
    0 < b.size := by
  obtain ⟨ct,s,agree,ss,proj,wf⟩ := safe
  have running : s.status = .running := by
    rw [proj.status] at run
    cases h : s.status <;> rw [h] at run <;> first | rfl | cases run
  obtain ⟨t,get,live,_⟩ := ss.thread
  obtain ⟨env,g,idx,valid⟩ := wf.model running
  have rel := valid.threads _ (packLogExt_refl _) 0
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases ghost : g.threads.find? 0 <;> rw [ghost] at rel
  · cases rel
  cases rel with
  | some pair =>
    rename_i tg
    have body := pair.2.2.1.body
    unfold ThreadBodyWf at body
    rw [(live.ready running).1] at body
    obtain ⟨_,act,⟨ft',get',trace,verified⟩,_⟩ := body
    unfold RawEquiv projectRawState at proj
    rw [get] at proj
    cases proj
    change t.expr = _ at pc
    obtain ⟨_,ok⟩ := verified
    rw [pc,verifyExpr] at ok
    obtain ⟨_,edge,_⟩ := option_bind_some ok
    rw [Verify.step] at edge
    obtain ⟨⟨cap,_⟩,take,rest⟩ := option_bind_some edge
    cases cap <;> try contradiction
    rename_i cell lo hi
    obtain ⟨_,gd,_⟩ := option_bind_some rest
    have ptr := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
    rw [SoundnessMemPack.takeVal take] at ptr
    obtain ⟨_,_,vis,_,_⟩ := SoundnessMemPack.extractCap take act.resources
    cases vis with
    | flat den sat _ _ =>
      obtain ⟨⟨k,start,stop⟩,b',range,hit,_,_,_,pos,_⟩ := sat
      obtain ⟨_,hv,sv,_⟩ := act.regsSat _ _ ptr
      change t.regs.find? j = _ at reg
      rw [reg] at hv
      cases hv
      obtain ⟨blk,_,_,_,found,owner,_⟩ := sv
      have loc := (byteRange_inv range).1
      change tg.inst.evalNom .cell cell = some blk.loc at owner
      dsimp only at loc hit
      rw [show blk.loc = l from RawHeap.loc_of_find found] at owner
      cases Option.some.inj (owner.symm.trans loc)
      cases Option.some.inj (block.symm.trans hit)
      exact pos

end LambekX86Proof.ValMach
