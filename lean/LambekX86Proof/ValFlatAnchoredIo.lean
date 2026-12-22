import LambekX86Proof.ValFlatAnchoredAfterOutput
import LambekX86Proof.ValFlatAnchoredAcross

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j x dest : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {name : String} {src : X86Reg}

theorem Current.unary (cur : Current r c.f c.fr sp map s v)
    (path : Reached view l m r.base s)
    (rsp : (a.gpr.get .rsp).toNat = sp)
    (arch : c.arch = .x86_64)
    (lower : NativeLower.runtimeArgs c [.x86Gpr src] = .ok xs)
    (win : Mem.Window view m l f i j (xs ++ [.x (.callExtern 0 name)]))
    (hit : stub name = some dest) (rip : a.rip = pc view r.base i)
    (low : (pc view r.base dest).toNat < 2^47)
    (k : ∀ p y, Stub r c.f c.fr s map sp j v y p →
      ∀ b : IntRegs, b.rip = pc view r.base dest → b.gpr.get .rsp = p →
      PreservesCallee a b → b.gpr.get .rdi = a.gpr.get (reg src) →
      r.block Q b y) : r.block Q a v := by
  obtain ⟨_,args,call⟩ := win.split
  refine (LinuxBlock.ofBlock (Mem.argsOne r.ready cur.code rip arch lower args
    (Q := r.block Q) ?_)).seq fun _ _ h => h
  intro b start same keep di
  refine .done (cur.invoke path (by rw [same,rsp]) call hit start low ?_)
  intro p y stub
  exact k p y stub _ rfl rfl (keep.trans (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) di

theorem Ordinary.io (ok : Ordinary m c pt (.ioEmit x))
    (cross : pt.cross = true) (upper : NativeLower.upper c = [])
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.ioEmit x) n)
    (scope : Defs.Scope c.f env (.step (.ioEmit x) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c (.ioEmit x) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ word, let t := after s s.toMSSACore n [word]
      Edge m t s → ∀ e z, AtPoint r c pt sp entry map pt.liveOut t e z →
      e.rip = pc view r.base j → Above r.fp v z sp → r.block Q e z) : r.block Q a v := by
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
  rw [stepMSSAInstr,get] at step
  cases step
  obtain ⟨_,args,rfl⟩ := Mem.simpleIo ok.target upper rd lower
  have bytes := (Mem.stubs (window work)).2.2
  have low := At.low (n := 3) (checkScript_cons.mp bytes).1 old.current.code
  refine old.current.unary path rsp ok.target args (window work) (dest := 447) rfl start low ?_
  intro p y stub t rip here keep di
  have cur := stub.current
  have trace := cur.ambient.trace
  have size := stub.addr
  have bound : p.toNat ≤ r.x.rsp := by have := cur.area.hi; omega
  refine Output.emit r.ready bytes cur.code rip here stub.slot word (di.trans read) bound
    stub.bounds.1 cur.ambient.reservation.pages stub.write.accessed cur.guard
    (path.abort trace) stub.bounds.2 (fun _ valid => soloTraceOk_append trace.1 valid) ?_
  rintro d z back restored code above callee ⟨u,writes,send,mem,res,mapped⟩ tr out
  have current := stub.afterOutput (n := n) code writes send mem res mapped tr out
  have high : Above r.fp v z sp := fun le held =>
    above (by omega) (stub.write.above (by omega) held)
  have rspOut : (d.gpr.get .rsp).toNat = sp := by
    rw [restored,Bits.toNat,BitVec.toNat_add]
    change (p.toNat+8)%2^64 = sp
    rw [size,Nat.mod_eq_of_lt (by rw [← old.rsp]; exact BitVec.isLt _)]
  have done := ok.across (d := d) cross old loaded (keep.trans callee) rspOut
    ⟨by simp [MSSAInstr.defs],fun _ _ _ => rfl⟩ current (fun _ _ => rfl)
    (fun _ b h => ⟨b,h,rfl,rfl⟩) (.refl _) (fun lo _ => high lo)
  rw [throughAll ok.defs] at done
  exact next word edge _ _ done back high

end LambekX86Proof.Flat.Stitch
