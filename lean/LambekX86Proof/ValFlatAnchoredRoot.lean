import LambekX86Proof.ValFlatAnchoredRetSite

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

open Abi

variable {abi : CallABI} {ws : List U64} {vals : List RawVal} {args : List Nat}

def Root (r : Run view l m) (caller : IntRegs) (abi : CallABI) (target : U64) (v : V) :=
  (target = pc view r.base 63 ∧ caller.gpr.get .rsp + 8#64 = stackAt r.x.rsp 0 ∧
    ∃ rest, abi.rets = .reg (.x86Gpr .rax) .gpr :: rest) ∨
  (∃ (w : FlatFunc) (mw : w ∈ l.funcs), ∃ g off saved rest,
    target = pc view r.base off ∧ ReturnCode (r.context w mw) g r.x.rsp off saved ∧
    abi.rets = .mem 0 .gpr :: rest ∧ caller.gpr.get .rbp = stackAt r.x.rsp 16 ∧
    caller.gpr.get .rsp + 8#64 = reserved g (stackAt r.x.rsp 16) ∧
    Abi.startOf caller abi = (resultPtr g (stackAt r.x.rsp 16)).toNat ∧
    Abi.startOf caller abi % 8 = 0 ∧ Abi.startOf caller abi < 2^47 ∧
    Abi.endOf caller abi ≤ (stackAt r.x.rsp 16).toNat ∧
    (stackAt r.x.rsp 16).toNat + 8 = (stackAt r.x.rsp 16 + 8#64).toNat ∧
    (stackAt r.x.rsp 16).toNat + 16 ≤ r.x.rsp ∧
    Word r.fp v (stackAt r.x.rsp 16).toNat saved ∧
    ReturnSlot r.fp v (stackAt r.x.rsp 16 + 8#64) (pc view r.base 63))

theorem Root.preserve (root : Root r caller abi target v)
    (keep : Interval r.fp v y (Abi.endOf caller abi) r.x.rsp) : Root r caller abi target y := by
  rcases root with direct|⟨w,mw,g,k,saved,rest,eq,back,first,base,stack,start,pad,small,
    bound,addr,room,held,ret⟩
  · exact .inl direct
  exact .inr ⟨w,mw,g,k,saved,rest,eq,back,first,base,stack,start,pad,small,bound,addr,room,
    keep bound (by rw [toBytes8]; omega) held,
    {ret with held := keep (by omega) (by rw [toBytes8]; omega) ret.held}⟩

theorem firstWord {slot : CallSlot} {rest : List CallSlot}
    (values : s.values args = some vals) (words : Words s.heap vals ws)
    (packet : Packet fp v a sp (slot::rest) ws) :
    ∃ x xs w, args = x :: xs ∧ s.word x = some w ∧ Holds fp v a sp w.toBitVec slot := by
  cases packet with
  | cons head _ =>
    cases words with
    | cons rel _ =>
      obtain ⟨w,read,rfl⟩ := Option.map_eq_some_iff.mp rel
      cases args with
      | nil => simp [MSSACore.values] at values
      | cons x xs =>
        simp only [MSSACore.values,List.mapM_cons,bind,pure,Option.bind_eq_some_iff,
          Option.some.injEq,List.cons.injEq] at values
        obtain ⟨_,get,_,_,rfl,rfl⟩ := values
        exact ⟨x,xs,w,rfl,by rw [MSSACore.word,get]; exact read,head⟩

theorem Root.returning (root : Root r caller abi target v)
    (live : s.status = .running) (stack : s.callStack = [])
    (expr : s.expr = .ret args fn.abi)
    (values : s.values args = some vals) (words : Words s.heap vals ws)
    (done : Returned r s map caller abi target ws v a y)
    (span : AtCode (r.context f mem) i j [.x .ret]) (ip : a.rip = pc view r.base i) :
    r.Returning s a y := by
  have pkt := done.packet
  have trace := done.boundary.ambient.trace
  have code := done.boundary.code
  rcases root.preserve (fun lo _ => done.outer lo) with ⟨rfl,up,rest,rets⟩|
    ⟨w,mw,g,k,saved,rest,rfl,back,rets,base,spEq,start,pad,small,_,_,_,held,ret⟩
  · rw [rets] at pkt
    obtain ⟨x,xs,u,rfl,read,rax⟩ := firstWord values words pkt
    exact ⟨live,stack,trace,f,mem,i,j,_,x,xs,_,u,expr,read,span,code,ip,done.stack,
      .inl ⟨rax,up,done.slot⟩⟩
  rw [rets] at pkt
  obtain ⟨x,xs,u,rfl,read,result⟩ := firstWord values words pkt
  rw [start] at pad small result
  have bpEq := (done.preserve .rbp (.inr (.inl rfl))).trans base
  exact ⟨live,stack,trace,f,mem,i,j,_,x,xs,_,u,expr,read,span,code,ip,done.stack,
    .inr ⟨w,mw,g,k,saved,done.slot,back,code,rfl,bpEq,spEq,pad,small,result,held,ret⟩⟩

end LambekX86Proof.Flat.Stitch
