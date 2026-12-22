import LambekX86Proof.ValMachMatchPool
import LambekX86Proof.ValMachMatchTest
import LambekX86Proof.ValMachAdj
import LambekX86Proof.ValMachCall

/-! Inline matches transfer permissions on cells or project field
addresses on pools. The discriminant is read before entering either. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekSpec.Verify

variable {p : Prog} {types : RawProgTypes} {r out : RawState} {c : LambekBackend.ValMach.Ctx}
  {env : Env} {x y : Ctx} {f : Func} {es : List Expr}
  {tid ptr one cap k : Nat} {ss : MatchArmSpecs}

theorem matchRun (width : p.wordWidth = .w64)
    (nar : RawMachine.narrow p c.ft {} r (.brMatch tid ptr one cap ss) = some (k,out)) :
    ∃ cl l o bs arm, p.schema.lookup? tid = some cl ∧ r.regs.find? ptr = some (.ptr l o) ∧
      r.heap.readBytes l (o+(discRange .w64 cl.disc 0).1) (discRange .w64 cl.disc 0).2 = some bs ∧
      Conc.discArm .w64 cl.disc bs = some k ∧ listGet cl.arms k = some arm ∧
      ((∃ ds, ss = .cell ds ∧ out = r) ∨ ∃ ds row, ss = .pool ds ∧
        listGet ds k = some row ∧ out = rawFields r l o (row.zip arm.fields)) := by
  rw [RawMachine.narrow,RawMachine.matchArm,width] at nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  split at nar <;> try contradiction
  rename_i id owner lo hi _
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  obtain ⟨cl,get,nar⟩ := option_bind_some nar
  obtain ⟨⟨l,o⟩,atPtr,nar⟩ := option_bind_some nar
  obtain ⟨bs,read,nar⟩ := option_bind_some nar
  obtain ⟨i,pick,nar⟩ := option_bind_some nar
  obtain ⟨arm,sel,nar⟩ := option_bind_some nar
  cases owner <;> cases ss <;> try contradiction
  · obtain ⟨_,_,nar⟩ := option_bind_some nar
    cases nar
    exact ⟨_,_,_,_,_,get,pointerHit atPtr,read,pick,sel,.inl ⟨_,rfl,rfl⟩⟩
  obtain ⟨row,atD,nar⟩ := option_bind_some nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  exact ⟨_,_,_,_,_,get,pointerHit atPtr,read,pick,sel,.inr ⟨_,_,rfl,atD,rfl⟩⟩

theorem matchInfo (img : c.p = p) (idx : index p = some env)
    (width : p.wordWidth = .w64) (safe : Safe p types r)
    (live : r.status = .running) (table : types.get r.funcId = some c.ft)
    (pc : r.expr = .branch (.brMatch tid ptr one cap ss) es)
    (trace : Traced env f c x r.expr) (valid : verifyExpr env f x r.expr = some y)
    (shape : ∀ a ∈ es, ScalarTree a) :
    BranchInfo p c env f x y r (.brMatch tid ptr one cap ss) es := by
  intro k out e get nar
  rw [pc] at trace valid
  rw [verifyExpr] at valid
  obtain ⟨⟨mid,arms⟩,test,valid⟩ := option_bind_some valid
  obtain ⟨last,fold,valid⟩ := option_bind_some valid
  obtain ⟨frame,_,_,_,_,cl,addr,layout,nu,rows⟩ := matchType test
  obtain ⟨_,l,o,bs,arm,found,raw,read,disc,atArm,result⟩ := matchRun width nar
  cases Option.some.inj (found.symm.trans ((index_layouts idx tid).symm.trans layout))
  obtain ⟨mem,ctx,b,lim,upper,body,loop,tr⟩ := (armsSize valid (fun e m => (shape e m).grows)).2 _ e get
  have heap := safe.geometry
  rw [width] at heap
  have lt := valBound (SoundnessMemPack.addressInv addr).1
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans get)
  have cond : TestInfo p c x r (.brMatch tid ptr one cap ss) (es.length-1) k :=
    matchTest ⟨lt,raw,heap⟩ (img.symm ▸ found) nu (by omega) read disc
  have unchanged : {out with regs := r.regs} = r := by
    rcases result with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> rw [eq]
    exact rawFields_change
  refine ⟨mem,ctx,b,upper,body,loop.trans ((reserveLoop fold).trans frame.control),
    fun ft h => tr ft (branchTrace test fold h),(by have h := congrArg RawState.funcId unchanged; exact h),
    (by have h := congrArg RawState.ioLog unchanged; exact h),?_,cond⟩
  intro t u z dst drop site _ base entry
  rcases result with ⟨ds,rfl,rfl⟩|⟨ds,row,rfl,atD,rfl⟩
  · have grow : x.vs.size ≤ ctx.vs.size := by
      rw [← frame.vs]
      exact Nat.le_trans (reserveSize fold) lim
    cases drop <;> cases entry <;> exact ⟨rfl,Batch.grow _ _ grow⟩
  obtain ⟨_,_,_,ty⟩ := safe.typed live table
  obtain ⟨_,block,le⟩ := ty.matchBlock pc raw found
  exact poolEntry trace shape test frame fold get lim found
    (Static.layout_of_get idx (safe.schema idx) layout) (rows _ rfl) atArm atD lt raw block le
    base (site.image.trans img) site entry

end LambekX86Proof.ValMach
