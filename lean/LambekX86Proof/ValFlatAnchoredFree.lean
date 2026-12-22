import LambekX86Proof.ValFlatAnchoredUnmapped

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j x : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}

private theorem releaseInfo {core : MSSACore} {log : List UInt64} {word : UInt64}
    (heap : HeapRel r.fp v s.heap map) (index : Mem.Indexed s.heap)
    (arg : s.word x = some word)
    (step : stepMSSAInstr (machine m) s.toMSSACore (.freeCell x) = some (core,log)) :
    ∃ loc base len g, BlockRelease s.heap g loc map base len ∧
      core = {s.toMSSACore with heap := g} ∧ log = [] ∧ word.toBitVec ≠ 0#64 ∧
      Header r.fp v word.toBitVec base len := by
  simp only [stepMSSAInstr,MSSACore.free,bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,⟨raw,get,ptr,hit,h⟩,rfl,rfl⟩ := step
  cases ptr with
  | ptr loc off =>
    cases off with
    | succ => contradiction
    | zero =>
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨b,found,_,ok,g,free,rfl⟩ := h
      have stack : b.isStack = false := by simpa [guard] using ok
      have dyn : b.alive = true ∧ b.isStatic = false := by
        have h := free
        simp only [RawHeap.freeBlock,found] at h
        split at h <;> first | assumption | contradiction
      have live : Live s.heap loc b := ⟨found,dyn.1⟩
      have dynMap := (heap.cell _ _ live).dynamic
      rw [stack,dyn.2] at dynMap
      obtain ⟨⟨base,len⟩,ent⟩ := Option.isSome_iff_exists.mp dynMap
      obtain ⟨q,bp,hdr,lo,_⟩ := (heap.cell _ _ live).header base len ent
      have eq : q = word.toBitVec := by
        cases raw with
        | word w =>
          simp only [MSSACore.word,bind,get,Option.bind_some,mssaBits,Option.some.injEq] at arg
          subst w
          exact BitVec.eq_of_toNat_eq (bp.symm.trans (Mem.resolved index hit live))
        | ptr k off =>
          cases Option.some.inj hit
          simp only [MSSACore.word,bind,get,Option.bind_some,mssaBits,live.1,bp,Nat.add_zero] at arg
          change some (UInt64.ofNat q.toNat) = some word at arg
          rw [← Option.some.inj arg,UInt64.toBitVec_ofNat',BitVec.ofNat_toNat,BitVec.setWidth_eq]
        | _ => cases Option.some.inj hit
      subst q
      refine ⟨loc,base,len,g,⟨free,ent,b,live,stack,dyn.2⟩,rfl,rfl,?_,hdr⟩
      intro z; rw [z] at lo; change _ ≤ 0 at lo; omega
  | _ => contradiction

theorem Ordinary.free (ok : Ordinary m c pt (.freeCell x))
    (cross : pt.cross = true) (upper : NativeLower.upper c = [])
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.freeCell x) n)
    (scope : Defs.Scope c.f env (.step (.freeCell x) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (text : TextSafe r s.heap map) (bss : BssSafe (r.base+view.bssVaddr+32) s.heap map)
    (print : Print c (.freeCell x) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ loc base len g, let t := after s {s.toMSSACore with heap := g} n []
      BlockRelease s.heap g loc map base len → Edge m t s →
      ∀ e z, AtPoint r c pt sp entry (map.put loc none) pt.liveOut t e z →
      e.rip = pc view r.base j → Interval r.fp v z sp r.x.rsp → r.block Q e z) : r.block Q a v := by
  obtain ⟨_,_,pre,lower,rfl⟩ := print.noOutput ok scope (fun h => h) rfl
  obtain ⟨_,loads,work⟩ := cut span
  refine ok.reloads old pre loads ip ?_
  intro b start loaded
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  obtain ⟨src,rd,_,word,get,read⟩ := ok.toAssignments.read regs loaded
    (x := x) (by rw [ok.uses]; exact .head _)
  obtain ⟨_,_,step,edge⟩ := path.ordinary r.safe live expr (fun h => h)
  obtain ⟨_,args,rfl⟩ := Mem.simpleFree ok.target upper rd lower
  have bytes := (Mem.stubs (window work)).2.1
  have low := At.low (n := 2) (checkScript_cons.mp bytes).1 old.current.code
  refine old.current.unary path rsp ok.target args (window work) (dest := 426) rfl start low ?_
  intro p y stub t rip here keep di
  have cur := stub.current
  obtain ⟨loc,base,len,g,release,rfl,rfl,ne,hdr⟩ :=
    releaseInfo (r := r) stub.heap cur.area.index.indexed get step
  have size := stub.addr
  have bound : p.toNat+8 ≤ r.x.rsp := by have := cur.area.hi; omega
  refine (LinuxBlock.ofBlock (Memory.rt_free_cell r.ready bytes cur.code rip here stub.slot
    (di.trans read) cur.ambient.ready cur.filter
    (fun _ _ _ => soloTraceOk_append cur.ambient.trace.1 rfl)
    (fun _ => ⟨hdr,release.apart text,by
      rw [toBytes8]; exact release.stack cur.part stub.write.accessed bound⟩)
    (fun _ eq => (ne eq).elim) (Q := r.block Q) ?_)).seq fun _ _ h => h
  intro d z result back restored _ callee post pending heap out
  obtain ⟨current,frame⟩ := stub.unmap (n := n) release text bss post pending heap out
  have rspOut : (d.gpr.get .rsp).toNat = sp := by
    rw [restored,Bits.toNat,BitVec.toNat_add]
    change (p.toNat+8)%2^64 = sp
    rw [size,Nat.mod_eq_of_lt (by rw [← old.rsp]; exact BitVec.isLt _)]
  have done := ok.across (d := d) cross old loaded (keep.trans callee) rspOut
    ⟨by simp [MSSAInstr.defs],fun _ _ _ => rfl⟩ current (fun _ _ => rfl)
    (Replacement.free release.free).bits (.free release.free) frame
  rw [throughAll ok.defs] at done
  exact next _ _ _ _ release edge _ _ done back frame

end LambekX86Proof.Flat.Stitch
