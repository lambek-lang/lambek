import LambekX86Proof.ValFlatAnchoredAfterCall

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

theorem Location.call
    (loc : Location r fn fr f mem bs env labels seed prior (.call kind args ds abi e) i rank hops)
    (enters : Enters r) (path : Reached view l m r.base s)
    (live : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (expr : s.expr = .call kind args ds abi e)
    (old : AtBody r fn fr sp entry map env seed prior (.call kind args ds abi e) s a v)
    (ip : a.rip = pc view r.base i) : r.Fragment (activeAt r) s a v := by
  have member := old.current.area.member
  have arch := (checkFlatX86_iff.mp r.valid).1
  obtain ⟨c,out,off,ctx,pos,⟨t,run,done⟩,cursor⟩ := loc.source
  obtain ⟨pt,new,hit,uses,rfl,cross,incl,after,save,caps,lock,regs,priorEq,whereAt⟩ := pos.call
  have site := List.mem_of_getElem? hit
  obtain ⟨dst,src,edge⟩ := path.callEdge r.safe live.live expr (old.current.area.usage arch)
  have ok := (enter_target (c := r.context f mem) src).1
  have internal : ∀ id, kind ≠ .extern id := by rintro _ rfl; contradiction
  have callee : Ctrl.callee s.toMSSACore kind = some dst.funcId := by
    cases kind <;> exact ok
  obtain ⟨sig,len,_⟩ := Abi.call r.valid member loc.inside
  rw [NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,entered,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨code,send,run⟩ := bindResult run
  obtain ⟨recv,take,run⟩ := bindResult run
  obtain ⟨jump,go,run⟩ := bindResult run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter hit entered
  have cold := checkFlatX86_noAvx2 r.valid r.layout mem
  rw [loc.spec] at cold
  have upper : NativeLower.upper d abi.args = [] := by simp [NativeLower.upper,dok.frame,cold]
  rw [upper,List.append_nil,← emitTwice] at run
  let mid : Out := {out.emit ys with site := out.site+1}
  have more := Keeps.expression (scalarInside r.valid member (descend loc.inside (.call .here))) run
  have last := (Keeps.emit (mid.emit (code ++ jump)) recv).trans more
  have sw := checkFlatX86_sw r.valid
  obtain ⟨j,pre,here⟩ := Cursor.advance (t := mid) cursor
    (Straight.saves (Shrink.atSite sw arch member out.site) saves) rfl rfl rfl
    ((Keeps.emit mid (code ++ jump)).trans last) done
  apply Run.Fragment.seq (P := r.Fragment (activeAt r) s) _ (fun _ _ h => h)
  refine old.protect path site incl (save sw member) saves pre ip ?_
  intro b y frame rip keep
  have atUse : FrameAt r fn fr sp entry map (SW.savedAt fn.shrinkWrap pt)
      (targetRegs kind ++ args) s b y :=
    {frame with regs := fun x hit => frame.regs x (Live.memInput.mpr (.inl (uses.symm ▸ hit)))}
  obtain ⟨vals,values⟩ := readValues (core := s.toMSSACore) (xs := args)
    (fun x h => atUse.regs x (List.mem_append_right _ h))
  have moved := live.above keep
  have budget := loc.budget
  have sub := loc.inside
  have defs := (Defs.called loc.scope).1
  have home := dok.homes
  rw [← dok.func,← dok.frame] at atUse moved frame
  rw [← dok.func] at home budget site sub defs
  obtain ⟨_,outgoing,_,ind⟩ := budget.call
  obtain ⟨_,_,_,_,layout⟩ := Spill.stage r.valid atUse.current.area.member atUse.current.area.plan
  obtain ⟨linear,plan⟩ := Abi.callSetup (f := f) atUse dok.arch home layout sig callee
    ind outgoing values len send
  have plain := linear.straight.append (callLinear dok.arch internal go).straight
  obtain ⟨k,span,afterCall⟩ := Cursor.advance (t := mid.emit (code ++ jump)) here plain
    rfl rfl rfl last done
  obtain ⟨_,first,second⟩ := cut span
  have later : Following r f mem d pt sp caller entry target s e k recv :=
    following loc lex expr member dok after caps lock regs priorEq whereAt afterCall
      (ctx.wide _) ⟨t,run,done⟩
  refine plan path first rip ?_
  intro d z here ready
  obtain ⟨cur,above,ready⟩ := ready
  exact .done (ready.fly enters path moved frame cur above layout sub budget src edge values
    site cross dok.arch home defs go second here take later)

end LambekX86Proof.Flat.Stitch
