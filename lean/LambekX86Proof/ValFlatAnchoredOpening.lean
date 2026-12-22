import LambekX86Proof.ValFlatAnchoredDepth
import LambekX86Proof.ValFlatAnchoredClosedInput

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
variable {out st : Out}

theorem opening (src : fn ∈ m.funcs) (id : f.native.id = fn.id)
    (start : st.blocks = #[] ∧ st.label = 0 ∧ st.fresh = 1)
    (lower : NativeLower.expr (initialCtx m fn fr) {} st fn.body = .ok out)
    (blocks : f.native.blocks = forwardJumps fn.id (completed out)) :
    ∃ rank, Cursor (r.context f mem) (completed out) ({} : Out) f.start f.start rank 0 := by
  have arch := (checkFlatX86_iff.mp r.valid).1
  have scalar := (scalarFunc r.valid src).2.2.2
  rw [← id] at blocks
  have book := Book.ofLower (c := r.context f mem) arch scalar start lower blocks
  obtain ⟨rest,tail,eq⟩ := (Listing.Keeps.expression scalar lower).printed
    (bs := completed out) (xs := []) (.inl rfl) (by simp) List.nil_prefix
  rw [start.1,start.2.1,Array.toList_empty,List.nil_append,List.nil_append] at eq
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed r.layout
  have label := (entryLabel (placed.lookup mem).2).2
  have trail : Trail (r.context f mem) (completed out) 0 f.start tail.length 0 :=
    .here (pre := []) (b := ⟨0,rest⟩) eq (noZero ..) label
  exact ⟨_,trail.atLabel book⟩

theorem closedThrough (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (hit : i ∈ (Shrink.binder m.arch fn).through) : False := by
  obtain ⟨live,ne⟩ := Live.memThrough.mp hit
  exact ne (Live.parameters ok member live)

theorem beginActive (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (expr : s.expr = fn.body) (back : s.loopTarget = none)
    (id : f.native.id = fn.id) (spec : f.native.frame = fr.spec)
    (site : st.site = 1)
    (lower : NativeLower.expr (initialCtx m fn fr) {} st fn.body = .ok out)
    (here : Cursor (r.context f mem) (completed out) st f.start i rank 0)
    (frame : FrameAt r fn fr sp entry map (Live.saved fn [0])
      (Shrink.binder m.arch fn).liveOut s a v)
    (ip : a.rip = pc view r.base i) : activeAt r s a v := by
  have member := frame.current.area.member
  have arch := (checkFlatX86_iff.mp r.valid).1
  have loc : Location r fn fr f mem (completed out) (envFor m.arch fn) {} (Live.first m fn)
      [0] fn.body i rank 0 :=
    ⟨.here,Budget.start arch _,(Defs.initial r.valid member).2,id,spec,_,st,_,.initial arch,
      site.symm ▸ Live.beginBody r.valid member,⟨out,lower,.inl rfl⟩,here⟩
  have lex : Lexical r fn fr f mem (completed out) (envFor m.arch fn) {} (Live.first m fn) [0] s := by
    refine ⟨fun _ _ => Live.nilGet _,fun _ => rfl,?_⟩
    intro rs _
    rw [back]
    exact .start ⟨rfl,rfl⟩
  unfold activeAt AtDepth
  rw [expr]
  exact ⟨_,_,_,mem,_,_,_,_,_,_,_,_,_,_,_,_,_,run,loc,lex,frame,ip⟩

end LambekX86Proof.Flat.Stitch
