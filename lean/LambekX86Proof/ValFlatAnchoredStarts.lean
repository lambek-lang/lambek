import LambekX86Proof.ValFlatAnchoredLeafClean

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



open NativeLower Listing
variable {saves recv : NativeLower.Code} {out : Out}

theorem Dock.frameLinkage (dock : Dock r fn f mem map target s a v bp d y)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (spec : f.native.frame = fr.spec)
    (ok : ContextOK m fn fr ctx)
    (save : NativeLower.protect (initialCtx m fn fr) 0 true = .ok saves)
    (receive : NativeLower.receive ctx (fn.params.map Prod.fst) fn.abi.args .incoming = .ok recv)
    (lower : NativeLower.expr (initialCtx m fn fr) {} ((firstOut fr fn saves).emit recv)
      fn.body = .ok out)
    (blocks : f.native.blocks = forwardJumps fn.id (completed out)) :
    linked f.native = fr.link := by
  cases on : fr.link with
  | true =>
    have more := Keeps.expression (scalarFunc r.valid dock.member).2.2.2 lower
    have plain := Straight.prologue fr
    obtain ⟨rest,tail,eq⟩ := more.printed (bs := completed out) (.inl rfl) plain.intel
      (by simp [firstOut,Out.emit,List.reverseAux_eq,List.append_assoc])
    change completed out = ⟨0,NativeLower.prologue .x86_64 fr ++ rest⟩::tail at eq
    obtain ⟨_,_,printed⟩ := plain.first (bs := tail) fn.id rest
    rw [eq,printed] at blocks
    exact linkOfPrologue (c := r.context f mem) spec blocks on
  | false =>
    have cold := checkFlatX86_noAvx2 r.valid r.layout mem
    rw [spec] at cold
    have small := leaf r.valid dock.member plan on cold
    have nil := small.noSave (i := 0) r.valid save
    have hidden : hiddenSlot fn fr = [] := by
      rcases (Abi.function r.valid dock.member).1.result with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
      · simp [hiddenSlot,eq]
      · simp [hiddenSlot,eq]
      exact (small.noHidden r.valid eq).elim
    have first : Virgin (firstOut fr fn saves) := by
      refine ⟨rfl,rfl,?_⟩
      simp [firstOut,nil,hidden,NativeLower.prologue,on,Frameless]
    have arch := (checkFlatX86_iff.mp r.valid).1
    have path : FirstPath m fn fr (completed out) fn.body :=
      ⟨.here,_,_,_,_,_,_,.initial arch,Live.beginBody r.valid dock.member,.start arch _,
        (Defs.initial r.valid dock.member).2,.initial,
        first.emit (small.recv dock ok receive).frameless,out,lower,.inl rfl⟩
    obtain ⟨xs,tail,eq,free⟩ := small.clean dock.name path r mem
    rw [eq] at blocks
    exact free.unlinked blocks

theorem starts (r : Run view l m) : Starts r := by
  intro fn f mem map target s a v bp d y path dock
  obtain ⟨fr,c,st,recv,out,plan,spec,entered,receive,lower,_,_,_,blocks⟩ :=
    scalarLower r.valid r.layout dock.member mem dock.name
  have arch := (checkFlatX86_iff.mp r.valid).1
  obtain ⟨pt,saves,get,_,_,save,rfl⟩ := enterPoint entered
  change (liveness m.arch fn).toArray[0]? = some pt at get
  rw [List.getElem?_toArray] at get
  have init : ContextOK m fn fr (initialCtx m fn fr) := .initial arch
  have ctx := (init.enter (s := Out.emit {} (NativeLower.prologue .x86_64 fr)) get entered).1
  have body : NativeLower.expr (initialCtx m fn fr) {} ((firstOut fr fn saves).emit recv)
      fn.body = .ok out := by
    simpa only [firstOut,Out.emit,List.reverseAux_eq,List.reverse_append,
      List.append_nil,List.append_assoc] using lower
  have link := dock.frameLinkage plan spec ctx save receive body blocks
  exact dock.execute path plan spec link ctx save receive body blocks

end LambekX86Proof.Flat.Stitch
