import LambekX86Proof.ValFlatAnchoredCrossing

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

variable {child : IntRegs} {start stop : Nat} {base : V}


/-- The caller's outgoing arguments, private saves and spills, and possible
indirect result are disjoint, in that order. Bare results reuse arguments. -/
structure Placement (fr : NativeLower.Frame) (sp start stop limit : Nat)
    (child : IntRegs) (abi : CallABI) : Prop where
  rsp : (child.gpr.get .rsp).toNat+8 = sp
  args : afterArgs child abi ≤ sp+min start fr.hidden
  upper : Abi.endOf child abi ≤ sp+limit
  split : sp+stop ≤ Abi.startOf child abi ∨ Abi.endOf child abi ≤ sp+min start fr.hidden
  ptr : abi.returnABI = .sret (.x86Gpr .r10) → (child.gpr.get .r10).toNat = sp+fr.result

theorem placement (cur : Current r fn fr sp map s v)
    (rsp : (a.gpr.get .rsp).toNat = sp)
    (layout : Spill.Stage fn fr (requirements m fn) start low stop limit)
    (sig : Abi.Signature abi) (out : abi.stackBytes ≤ (requirements m fn).outgoing)
    (size : abi.sretBytes ≤ (requirements m fn).results)
    (eq : (child.gpr.get .rsp).toNat+8 = sp)
    (ptr : abi.returnABI = .sret (.x86Gpr .r10) → child.gpr.get .r10 = Mem.plus a .rsp fr.result) :
    Placement fr sp start stop limit child abi ∧ Abi.Buffer r.x.rsp child abi := by
  have before := layout.front.before
  have bound : abi.stackBytes ≤ min start fr.hidden :=
    Nat.le_trans out (Nat.le_min.mpr ⟨before.2.2,before.2.1⟩)
  have := layout.full.hi
  have := layout.spill.saves.bank.le
  have := layout.spill.bank.le
  have := layout.order
  have := cur.area.hi
  have := cur.area.topLow
  have := cur.aligned
  have args : afterArgs child abi ≤ sp+min start fr.hidden := by
    unfold afterArgs; omega
  rcases sig.result with ⟨kind,_⟩|⟨kind,_⟩|⟨kind,_,_,len,pos⟩
  · have no : abi.returnABI ≠ .sret (.x86Gpr .r10) := by simp [kind]
    refine ⟨⟨eq,args,?_,.inr ?_,fun h => (no h).elim⟩,⟨?_,?_,?_⟩⟩ <;>
      simp only [Abi.endOf,Abi.startOf,Abi.resultSize,kind] <;> omega
  · have no : abi.returnABI ≠ .sret (.x86Gpr .r10) := by simp [kind]
    refine ⟨⟨eq,args,?_,.inr ?_,fun h => (no h).elim⟩,⟨?_,?_,?_⟩⟩ <;>
      simp only [Abi.endOf,Abi.startOf,Abi.resultSize,kind] <;> omega
  have := layout.room (by omega)
  have := layout.same
  have := layout.aligned
  have := layout.separate
  have addr : (child.gpr.get .r10).toNat = sp + fr.result := by
    rw [ptr kind]
    exact Abi.AtBase.plus (addr := .sp) (a := a) (n := fr.result) ⟨rsp⟩ (by omega)
  refine ⟨⟨eq,args,?_,.inl ?_,fun _ => addr⟩,⟨?_,?_,?_⟩⟩ <;>
    simp only [Abi.endOf,Abi.startOf,Abi.resultSize,kind] <;> omega

theorem Placement.frames (place : Placement fr sp start stop limit child abi)
    (layout : Spill.Stage fn fr (requirements m fn) start low stop limit)
    (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (cur : Current r fn fr sp map s v)
    (send : Above r.fp v base (sp+min start fr.hidden))
    (keep : Preserved r.fp (afterArgs child abi) r.x.rsp s.heap base t.heap z)
    (done : Abi.Returned r t updated child abi returnAddr ws z d y) :
    Interval r.fp v y (sp+min start fr.hidden) (sp+stop) ∧
    Preserved r.fp (sp+fr.spec.bytes) r.x.rsp s.heap v t.heap y := by
  have := layout.full.hi
  have := layout.spill.saves.bank.le
  have := layout.spill.bank.le
  have := layout.order
  have := cur.area.hi
  have := run.act.geom.hi
  have := place.upper
  have := place.rsp
  have before := (Preserved.above send).trans (keep.raise place.args)
  constructor
  · have across : Interval r.fp v z (sp+min start fr.hidden) (sp+stop) := before.interval (Nat.le_refl _) (by omega)
      (run.cover.privateRange cur.area.locals layout.spill.locals (by omega))
    intro kind la bs lo hi held
    have saved := across lo hi held
    rcases place.split with left|right
    · exact done.link (by omega) (by omega) saved
    exact done.outer (by omega) saved
  exact (before.raise (by omega)).trans ((Preserved.above done.outer).raise (by omega))

end LambekX86Proof.Flat.Stitch
