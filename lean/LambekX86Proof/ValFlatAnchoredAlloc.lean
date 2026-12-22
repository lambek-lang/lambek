import LambekX86Proof.ValFlatAnchoredRequest
import LambekX86Proof.ValFlatTemplatesMemRuntime

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j x z d minA : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}

theorem Ordinary.allocCell (ok : Ordinary m c pt (.allocCell x z minA d))
    (cross : pt.cross = true) (upper : NativeLower.upper c = []) (aligned : sp % 16 = 0)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.allocCell x z minA d) n)
    (scope : Defs.Scope c.f env (.step (.allocCell x z minA d) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c (.allocCell x z minA d) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ core updated, let t := after s core n []
      Edge m t s → Unchanged s.toMSSACore core → Extension r.fp s.heap map core.heap updated →
      ∀ e y, AtPoint r c pt sp entry updated pt.liveOut t e y →
      e.rip = pc view r.base j → Above r.fp v y (sp+c.fr.spec.bytes) →
      r.block Q e y) : r.block Q a v := by
  obtain ⟨_,_,_,pre,lower,save,rfl⟩ := print.normal ok scope (fun h => h)
  obtain ⟨mid,front,spill⟩ := cut span
  obtain ⟨_,loads,work⟩ := cut front
  refine ok.reloads old pre loads ip ?_
  intro b start loaded
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  obtain ⟨rx,hx,_,size,readN,valN⟩ := ok.toAssignments.read regs loaded
    (x := x) (by rw [ok.uses]; exact .head _)
  obtain ⟨rz,hz,_,al,readA,valA⟩ := ok.toAssignments.read regs loaded
    (x := z) (by rw [ok.uses]; exact .tail _ (.head _))
  obtain ⟨dst,rd,_⟩ := ok.output (x := d) (by rw [ok.defs]; exact .head _)
  obtain ⟨_,_,args,out,rfl⟩ := Mem.allocCode ok.target upper hx hz rd lower
  have bytes := (Mem.stubs (window work)).1
  have cur := old.current
  have low := At.low (n := 2) (checkScript_cons.mp bytes).1 cur.code
  obtain ⟨ret,body,last⟩ := (window work).split
  obtain ⟨_,init,rt⟩ := body.split
  obtain ⟨_,copies,test⟩ := init.split
  refine (LinuxBlock.ofBlock (Mem.argsTwo r.ready cur.code start ok.target args copies
    (Q := r.block Q) ?_)).seq fun _ _ h => h
  intro u here stack keep di si
  refine Mem.minA r.ready cur.code here test ?_
  intro t atCall top more sizeAt alAt
  refine .done (cur.invoke path (by rw [top,stack,rsp]) rt (n := 327) rfl atCall low ?_)
  intro p y stub
  let src : IntRegs := {t.set .rsp p with rip := pc view r.base 327}
  have before : PreservesCallee b src :=
    (keep.trans more).trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)
  rw [si,valA] at alAt
  refine stub.request (t := src) live expr aligned bytes rfl rfl
    (sizeAt.trans (di.trans valN)) alAt readN readA ?_
  intro e w core updated back restored kept edge result
  let dest : IntRegs := {e.set (reg dst) (e.gpr.get .rax) with rip := pc view r.base mid}
  refine (LinuxBlock.ofBlock (Mem.mov r.ready result.current.code back out last
    (Q := r.block Q) ?_)).seq fun _ _ h => h
  refine .done ?_
  have assigned : Alu.Assigned c (.allocCell x z minA d) core e.gpr dest.gpr := by
    constructor
    · intro u h
      cases List.mem_singleton.mp h
      obtain ⟨value,word,eq⟩ := result.word
      exact ⟨dst,value,rd,word,(Table.get_set_self ..).trans eq⟩
    intro g _ other
    exact (Table.get_set' ..).trans (ite_eq_right (other d (.head _) dst rd))
  have done := ok.across (d := dest) cross old loaded (before.trans kept) restored
    assigned result.current (fun i hit => result.same i (by
      simpa [ok.defs,MSSAInstr.defs] using (List.mem_filter.mp hit).2))
    result.extension.bits result.extension.image (fun lo _ => result.frame lo)
  refine commitValue (path.step edge) ok.toPointOK ok.defs ⟨d,rfl⟩ ?_ done assigned.1 save
    spill rfl ?_
  · intro u hit q home
    exact ((Defs.stepped scope).1.impossible hit home).elim
  intro a' v' afterFrame rip above
  exact next _ _ edge result.control result.extension _ _ afterFrame rip
    (fun left held => above left (result.frame (Nat.le_trans (Nat.le_add_right ..) left) held))

end LambekX86Proof.Flat.Stitch
