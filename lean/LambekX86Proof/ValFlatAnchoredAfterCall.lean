import LambekX86Proof.ValFlatAnchoredFlight

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}
variable {calleeFn : MSSAFunc} {kind : MCallTarget} {ctx : NativeLower.Ctx}
  {ds : List Nat} {scope : NativeLower.Scope} {dest : Nat}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}



open Listing NativeLower

theorem Live.Here.call (pos : Live.Here seed m fn env (.call kind args ds abi e) prior i) :
    ∃ (pt : Point) (next : Live.Seed), (liveness m.arch fn)[i]? = some pt ∧
      pt.uses = targetRegs kind ++ args ∧ pt.defs = ds ∧ pt.cross = true ∧
      pt.liveIn ⊆ seed.input (analyze env (.call kind args ds abi e)) ∧
      pt.liveOut = next.input (analyze env e) ∧
      (verifySW m = true → fn ∈ m.funcs → SW.savedAt fn.shrinkWrap pt =
        Live.saved fn prior ++ (fn.shrinkWrap.saves.lookup i).getD []) ∧
      next.caps = seed.caps ∧ next.locked = seed.locked ∧ next.regions = seed.regions ∧
      pt.regions = seed.regions ∧ Live.Here next m fn env e pt.regions (i+1) := by
  have loc := pos.toAt
  rw [analyze.eq_def] at loc ⊢
  have after := loc.child rfl rfl
  refine ⟨_,_,loc.get,rfl,rfl,rfl,loc.input,?_,loc.saves,?_,?_,?_,rfl,
    after,pos.arch,pos.cold,pos.bound⟩
  all_goals rfl

theorem following {out : Out} {c : Ctx} {new : Live.Seed}
    (loc : Location r fn fr f mem bs env labels seed prior (.call kind args pt.defs abi e) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (expr : s.expr = .call kind args pt.defs abi e)
    (member : fn ∈ m.funcs)
    (ctxOk : ContextOK m fn fr ctx)
    (after : pt.liveOut = new.input (analyze env e))
    (caps : new.caps = seed.caps) (lock : new.locked = seed.locked)
    (regs : new.regions = seed.regions) (priorEq : pt.regions = seed.regions)
    (pos : Live.Here new m fn env e pt.regions out.site)
    (cursor : Cursor (r.context f mem) bs out off j rank hops)
    (newCtx : ContextOK m fn fr c) (tail : Script bs c labels (out.emit xs) e) :
    Following r f mem ctx pt sp caller entry target s e j xs := by
  intro plain
  have sub := descend loc.inside (.call .here)
  obtain ⟨k,span,whereAt⟩ := Script.advance cursor (scalarInside r.valid member sub) tail plain.straight
  refine ⟨k,span,?_⟩
  intro t regs' updated b y run frame ip
  have fresh : Fresh env e := by
    have old := lex.fresh
    rw [expr] at old
    intro x h
    apply old
    rw [joinIds]
    exact h
  have nextLex := lex.next (child := new) (t := awaken s pt.defs e t regs')
    fresh caps lock (fun h => ⟨regs,lock.trans h⟩) rfl rfl
  have nextLoc : Location r fn fr f mem bs env labels new pt.regions e k rank hops :=
    ⟨sub,loc.budget.call.1,(Defs.called loc.scope).2,loc.id,loc.spec,
      c,out.emit xs,off,newCtx,pos,tail,whereAt⟩
  have saved : SW.savedAt fn.shrinkWrap pt = Live.saved fn pt.regions := rfl
  unfold AtPoint at frame
  rw [ctxOk.func,ctxOk.frame,after,saved,priorEq] at frame
  rw [ctxOk.func,ctxOk.frame] at run
  rw [priorEq] at nextLoc
  exact ⟨_,_,_,mem,_,_,_,_,_,_,_,_,_,_,_,_,_,run,nextLoc,nextLex,frame,ip⟩

end LambekX86Proof.Flat.Stitch
