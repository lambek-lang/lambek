import LambekX86Proof.ValFlatAnchoredIndirectResult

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
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}
variable {out : SretBatch} {pos endp : Nat}

def replaySlot (c : Ctx) (n : Nat) :=
  indirect c ++ (Mem.readSlot .r11 .sp c.fr.stage ++ Mem.writeSlot .r11 Sret n)

inductive Fields (r : Run view l m) (f : FlatFunc) (c : Ctx) (a : IntRegs) (v : V)
    (lo hi : Nat) : List CallSlot → List U64 → NativeLower.Code → Prop
  | nil : Fields r f c a v lo hi [] [] []
  | direct {w src pre ss ws post n : _}
      (supply : Supply r f a v lo hi w src pre)
      (tail : Fields r f c a v lo hi ss ws post) :
      Fields r f c a v lo hi (.mem n .gpr::ss) (w::ws)
        ((pre ++ Mem.writeSlot src Sret n) ++ post)
  | staged {w src pre ss ws post n : _}
      (room : 8 ≤ (requirements m c.f).stage)
      (supply : Supply r f a v lo hi w src pre)
      (tail : Fields r f c a v lo hi ss ws post) :
      Fields r f c a v lo hi (.mem n .gpr::ss) (w::ws)
        ((pre ++ Mem.writeSlot src .sp c.fr.stage) ++ (replaySlot c n ++ post))

theorem Fields.linear (plan : Fields r f c a v lo hi ss ws code) :
    Listing.Linear (indirect c ++ code) := by
  apply Listing.Linear.append (show Listing.Linear (indirect c) from rfl)
  induction plan with
  | nil => rfl
  | @direct _ src _ _ _ _ n supply _ ih =>
    exact (supply.linear.append (show Listing.Linear (Mem.writeSlot src Sret n) from rfl)).append ih
  | @staged _ src _ _ _ _ n _ supply _ ih =>
    exact (supply.linear.append (show Listing.Linear (Mem.writeSlot src .sp c.fr.stage) from rfl)).append
      ((show Listing.Linear (replaySlot c n) from rfl).append ih)

theorem Sending.fields (ctx : Sending r f c core a v lo hi sp)
    (regs : RegsRel r.fp v a core c.f c.fr sp xs)
    (values : core.values xs = some vals) (len : ss.length = xs.length)
    (slots : Slots limit ss) (targets : Memory ss) (room : Staged (m := m) c xs)
    (run : forIn xs (before,ss) (field c) = .ok out) :
    ∃ ws code, Words core.heap vals ws ∧ Fields r f c a v lo hi ss ws code ∧
      out.1.toList.flatten = before.toList.flatten ++ code := by
  induction xs generalizing before vals ss with
  | nil =>
    cases ss <;> try contradiction
    rw [List.forIn_nil] at run
    cases run
    cases values
    exact ⟨_,_,.nil,.nil,(List.append_nil _).symm⟩
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨val,w,loc,get,bits,hw,read⟩ := regs x (.head _)
      rw [MSSACore.values,List.mapM_cons,get] at values
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at values
      obtain ⟨_,rfl,tail,vals',rfl⟩ := values
      obtain ⟨n,rfl⟩ := targets _ (.head _)
      have next := fun {before} h => ih (before := before)
        (fun _ hit => regs _ (.tail _ hit)) vals' (Nat.succ.inj len) slots.tail
        (fun _ h => targets _ (.tail _ h)) (fun _ h => room _ (.tail _ h)) h
      rw [List.forIn_cons] at run
      obtain ⟨st,step,rest⟩ := Mem.bindOk run
      rw [field] at step
      simp only [show Std.Stream.next? (CallSlot.mem n .gpr::ss) =
        some (CallSlot.mem n .gpr,ss) from rfl] at step
      split at step
      · rename_i q hit
        obtain ⟨_,save,part⟩ := Mem.bindOk step
        obtain ⟨_,copy,last⟩ := Mem.bindOk part
        obtain ⟨_,_,supply,rfl⟩ := ctx.toMemory hw read save
        rw [copyValue,ctx.arch] at copy
        cases copy
        cases last
        obtain ⟨_,_,words,plan,eq⟩ := next rest
        refine ⟨_,_,.cons bits words,.staged (room _ (.head _) q hit) supply plan,?_⟩
        simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
          List.append_nil,List.append_assoc,List.nil_append] using! eq
      obtain ⟨_,save,last⟩ := Mem.bindOk step
      obtain ⟨_,_,supply,rfl⟩ := ctx.toMemory hw read save
      cases last
      obtain ⟨_,_,words,plan,eq⟩ := next rest
      exact ⟨_,_,.cons bits words,.direct supply plan,by simpa using eq⟩

end LambekX86Proof.Flat.Stitch.Abi
