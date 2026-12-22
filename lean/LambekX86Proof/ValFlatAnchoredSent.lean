import LambekX86Proof.ValFlatAnchoredSendPlan

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor lo hi base n x : Nat}
  {a b : IntRegs} {v y : V} {src : X86Reg} {word : U64} {Q : Post}
  {c : NativeLower.Ctx} {addr : NativeLower.Base} {code : NativeLower.Code}
  {fp : Footprint} {first top : Nat}
variable {h : RawHeap} {vals : List RawVal} {ws : List U64} {s : CallSlot} {w : U64}
  {core : MSSACore} {start low stop : Nat} {d : X86Reg} {z : V} {u : IntRegs}
variable {pre post mid : NativeLower.Code} {ms : Mem.Moves}
  {p q : X86Reg} {j' : Nat}

variable {xs ds : List Nat} {sp : Nat} {val : RawVal} {loc : AllocLoc}
open NativeLower
variable {before after : Array NativeLower.Code} {moves : Mem.Moves}

variable {out : SBatch}

theorem Sending.collect (ctx : Sending r f c core a v lo hi sp)
    (regs : RegsRel r.fp v a core c.f c.fr sp xs)
    (values : core.values xs = some vals) (len : ss.length = xs.length)
    (slots : Slots limit ss) (targets : Destinations r addr a v lo hi base ss)
    (run : forIn xs (#[],before,moves,after,c.fr.stage,ss) (sending c addr) = .ok out) :
    ∃ ws pre ms post, Words core.heap vals ws ∧ Scatter r f a v lo hi base ss ws pre ms post ∧
      Emitted out before moves after pre ms post := by
  induction xs generalizing before moves after vals ss with
  | nil =>
    cases ss <;> try contradiction
    rw [List.forIn_nil] at run
    cases run
    cases values
    exact ⟨_,_,_,_,.nil,.nil,rfl,(List.append_nil _).symm,rfl,(List.append_nil _).symm⟩
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨val,w,loc,get,bits,hw,read⟩ := regs x (.head _)
      rw [MSSACore.values,List.mapM_cons,get] at values
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at values
      obtain ⟨_,rfl,tail,vals',rfl⟩ := values
      have valid := slots.valid _ (.head _)
      have next := fun {before moves after} h => ih (before := before) (moves := moves) (after := after) (fun _ hit => regs _ (.tail _ hit)) vals'
        (Nat.succ.inj len) slots.tail ⟨fun _ h => targets.words _ (.tail _ h)⟩ h
      rw [List.forIn_cons] at run
      obtain ⟨st,step,rest⟩ := Mem.bindOk run
      rw [sending] at step
      simp only [show Std.Stream.next? (s::ss) = some (s,ss) from rfl] at step
      cases s with
      | reg g cl =>
        cases cl <;> try contradiction
        obtain ⟨d,rfl,good⟩ := (show Volatile g from valid)
        have allowed := Volatile.allowed valid
        cases ctx.source hw read with
        | reg get safe reg =>
          rw [get] at step
          cases step
          obtain ⟨_,_,_,_,words,plan,h,left,perm,right⟩ := next rest
          exact ⟨_,_,_,_,.cons bits words,.perm safe reg allowed plan,h,left,by simpa [VClass.width] using perm,right⟩
        | load get direct reload store =>
          simp only [get,direct,Bool.false_eq_true,↓reduceIte] at step
          obtain ⟨code,lower,done⟩ := Mem.bindOk step
          cases done
          obtain ⟨_,_,_,_,words,plan,h,left,perm,right⟩ := next rest
          exact ⟨_,_,_,_,.cons bits words,.late allowed (reload _ _ lower) plan,h,left,perm,
            by simpa using right⟩
      | mem n cl =>
        cases cl <;> try contradiction
        have dst := targets.words n (.head _)
        cases ctx.source hw read with
        | reg get safe reg =>
          rw [get] at step
          obtain ⟨code,lower,done⟩ := Mem.bindOk step
          rw [ctx.arch] at lower
          cases lower
          cases done
          obtain ⟨_,_,_,_,words,plan,h,left,perm,right⟩ := next rest
          refine ⟨_,_,_,_,.cons bits words,.early dst (.register safe reg) plan,h,?_,perm,right⟩
          simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
            List.append_nil,List.append_assoc,List.nil_append] using! left
        | load get direct reload store =>
          simp only [get,direct,Bool.false_eq_true,↓reduceIte] at step
          obtain ⟨code,lower,done⟩ := Mem.bindOk step
          obtain ⟨pre,ld,rfl⟩ := store _ _ _ lower
          cases done
          obtain ⟨_,_,_,_,words,plan,h,left,perm,right⟩ := next rest
          exact ⟨_,_,_,_,.cons bits words,.early dst (.load (reload _ _ ld)) plan,h,
            by simpa using left,perm,right⟩

theorem Sending.plan (ctx : Sending r f c core a v lo hi sp)
    (regs : RegsRel r.fp v a core c.f c.fr sp xs)
    (values : core.values xs = some vals) (len : ss.length = xs.length)
    (slots : Slots limit ss) (targets : Destinations r addr a v lo hi base ss)
    (lower : sendValues c xs ss addr false = .ok code) :
    ∃ ws, Words core.heap vals ws ∧ Schedule r f a v lo hi base ss ws code := by
  obtain ⟨pre,ms,post,mid,run,shuffle,rfl⟩ := Mem.sendParts lower
  obtain ⟨out,scan,rfl,rfl,rfl⟩ := sent run
  obtain ⟨ws,pre,ms,post,words,plan,h,left,perm,right⟩ :=
    ctx.collect regs values len slots targets scan
  rw [ctx.arch,perm,List.append_nil] at shuffle
  exact ⟨_,words,slots.disjoint,pre,ms,post,mid,_,plan,shuffle,by rw [h,left,right]; rfl⟩

end LambekX86Proof.Flat.Stitch.Abi
