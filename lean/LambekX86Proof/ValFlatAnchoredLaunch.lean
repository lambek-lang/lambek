import LambekX86Proof.ValFlatAnchoredDock
import LambekX86Proof.ValFlatAnchoredRootStart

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



theorem Run.LaunchPath.filter (launch : r.LaunchPath s fn f mem a v bp d y) :
    (v.kernel.task 0).seccomp = r.launch.seccomp := by
  rcases launch with ⟨entry,_⟩|⟨_,call,_⟩
  · exact entry.2.2.2.1.filter
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,here,_,done⟩ := call
  have stack := here.2.2.2.1
  obtain ⟨z,path,rfl⟩ := done.written
  rcases path with rfl|grew
  · exact stack.filter
  exact (growthFilter grew).trans stack.filter

theorem Run.LaunchPath.dock (main : r.Main fn s) (launch : r.LaunchPath s fn f mem a v bp d y)
    (id : f.native.id = fn.id)
    (prol : Prologue (r.context f mem) a v bp d y) (anchor : Anchored (r.context f mem) d)
    (guarded : StackGuard y) (trace : TraceRel y s.ioLog) :
    ∃ target, Dock r fn f mem (fun _ => none) target s a v bp d y := by
  have orig := (launch.origin main).1
  obtain ⟨now,_,_⟩ := orig.prologue prol guarded
  obtain ⟨zero,buf,target,slot,root⟩ := launch.root main
  have bound := now.bound
  have filter : (y.kernel.task 0).seccomp = r.launch.seccomp := by
    rw [prol.store]; unfold pushed; split <;> exact launch.filter
  have no (lo hi) : PrivateRange s.heap lo hi := by
    intro i b live stack
    have := ((Statics.state main).2.1.2.2 _ (BlockIndex.member live.1)).2.1
    rw [stack] at this
    contradiction
  have room : afterArgs a fn.abi ≤ r.x.rsp := by
    rw [afterArgs,zero,Nat.add_zero]; exact bound
  have before : afterArgs a fn.abi ≤ Abi.endOf a fn.abi := by
    rw [afterArgs,zero,Nat.add_zero]
    exact Nat.le_trans buf.lower (Nat.le_add_right ..)
  have link : Link r (continuation r s.callStack) a fn.abi target s.heap v := by
    rw [main.root,continuation]
    exact ⟨⟨_,_,_,_,⟨root,before,no _ _⟩,.refl _ _,.refl _ _,.refl _ _ _ _ _⟩,
      slot,buf,room,no _ _⟩
  obtain ⟨_,above⟩ := prol.preserve orig.pages.apart
  rw [prol.addr] at above
  refine ⟨target,main.running,main.func,main.expr,main.slots,(Statics.state main).2.2.2.2.2,
    ?_,?_,List.mem_of_find?_eq_some main.found,id,orig,prol,anchor,
    ⟨Statics.initialHeap main (fun _ _ _ eq => (now.ro _ _ _ eq).2),Partition.initial main now.below,
      Statics.indexed main,Statics.cursor main,prol.code,Statics.loaded main,now.below,
      ⟨.mapped now.pages now.mapped,now.ready,now.spare,trace⟩,guarded,filter,
      Resident.initial main now,now.mapped,bound⟩,link.above above,[],[],?_,.nil,?_⟩
  · rw [main.root,main.stackUsed]; rfl
  · rw [main.root,show savedCost [] = 0 from rfl]; omega
  · rw [main.params,main.regs]; rfl
  rw [main.noArgs]
  exact .nil

end LambekX86Proof.Flat.Stitch
