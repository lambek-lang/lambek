import LambekX86Proof.ValFlatAnchoredRestore
import LambekX86Proof.ValFlatAnchoredLocation

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {map : HeapMap} {v : V}
  {sp i j k off x : Nat} {f : FlatFunc} {mem : f ∈ l.funcs} {active : MSSAState → Post}
  {loads args restores : NativeLower.Code} {src : X86Reg}

theorem Hint.PointOK.exit (ok : Hint.PointOK m c pt) (arch : c.arch = .x86_64)
    (uses : pt.uses = [x]) (last : pt.terminal = true)
    (path : Reached view l m r.base s) (live : s.status = .running) (expr : s.expr = .exit x)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (regAt : c.reg x = .ok (.x86Gpr src)) (move : NativeLower.runtimeArgs c [.x86Gpr src] = .ok args)
    (reload : NativeLower.reloads c = .ok loads)
    (restore : sequence c.fr false (SW.restoredAt c.f.shrinkWrap pt) = .ok restores)
    (span : AtCode (r.context f mem) i j (loads ++ args ++ restores ++
      (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64)))
    (ip : a.rip = pc view r.base i) : r.Fragment active s a v := by
  obtain ⟨_,before,endAt⟩ := cut span
  obtain ⟨_,first,lastAt⟩ := cut before
  obtain ⟨_,front,moves⟩ := cut first
  refine Run.Fragment.seq (P := r.Exiting s) (ok.reloads old reload front ip ?_)
    (fun _ _ h => h.fragment path)
  intro b start loaded
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  obtain ⟨z,found,_,word,get,val⟩ := ok.toAssignments.read regs loaded
    (x := x) (by rw [uses]; exact .head _)
  cases Except.ok.inj (found.symm.trans regAt)
  have cur := old.current
  apply LinuxBlock.ofBlock
  refine Mem.argsOne r.ready cur.code start arch move (window moves) ?_
  intro u here stack _ arg
  have top : (u.gpr.get .rsp).toNat = sp := by rw [stack,ok.preservedSP loaded,old.rsp]
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid ok.member cur.area.plan
  obtain ⟨cal,eq⟩ := Shrink.restore ok.sw ok.arch ok.member ok.site last
  have saved := old.saved
  rw [← top] at saved
  refine restoreList (top := u.gpr.get .rsp) cur.code
    (by rw [top]; exact cur.aligned) (by rw [top]; exact Nat.le_trans cur.area.hi cur.area.topLow)
    bounds.saves cal (by rw [eq]; exact fun _ h => List.mem_reverse.mp h) saved restore lastAt
    here rfl ?_
  intro d done rsp kept
  obtain ⟨p,up,_,lo,hi,al⟩ := cur.slot (a := d) (by rw [rsp]; exact top)
  refine .done ⟨live,cur.ambient.trace,f,mem,_,_,p,x,_,expr,?_,endAt,cur.code,done,
    cur.ambient.reservation,lo,hi,al,Nat.le_trans cur.text lo,up⟩
  intro w hit
  cases Option.some.inj (get.symm.trans hit)
  exact (kept.1 .rdi (by simp [CalleeSaved])).trans (arg.trans val)

end LambekX86Proof.Flat.Stitch
