import LambekX86Proof.ValFlatAnchoredIncoming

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

variable {out : RBatch}
theorem Receiving.collect (ctx : Receiving r c a v sp low stop)
    (defs : Defs.Bound c.f ds []) (len : ss.length = ds.length)
    (slots : Slots limit ss) (sources : Incoming a addr (sp+low) (sp+stop) base ss)
    (packet : Packet r.fp v a base ss ws)
    (run : forIn ds (before,moves,after,ss) (receiving c addr) = .ok out) :
    InPlan r f c a v sp low stop ds ws out before moves after := by
  induction ds generalizing before moves after ss ws with
  | nil =>
    cases ss <;> try contradiction
    cases packet
    rw [List.forIn_nil] at run
    cases run
    exact ⟨_,_,_,_,.nil,.nil,(List.append_nil _).symm,rfl,(List.append_nil _).symm⟩
  | cons x ds ih =>
    cases packet with
    | nil => contradiction
    | @cons s ss w ws hd tl =>
      have valid := slots.valid _ (.head _)
      have bound : Defs.Bound c.f ds [] :=
        ⟨(List.nodup_cons.mp defs.unique).2,fun _ h => defs.remat _ (.tail _ h)⟩
      have next := fun {before moves after} h =>
        ih (before := before) (moves := moves) (after := after) bound
          (Nat.succ.inj len) slots.tail (fun _ h => sources _ (.tail _ h)) tl h
      rw [List.forIn_cons] at run
      obtain ⟨st,step,rest⟩ := Mem.bindOk run
      rw [receiving] at step
      simp only [show Std.Stream.next? (s::ss) = some (s,ss) from rfl] at step
      cases hw : c.h[x]?.join with
      | none =>
        rw [hw] at step
        cases s <;> try contradiction
        obtain ⟨_,save,_⟩ := Mem.bindOk step
        rw [saveCode,hw] at save
        contradiction
      | some loc =>
        have home : (homes c.f)[x]?.join = some loc := by rw [← ctx.cfg.home]; exact hw
        rw [hw] at step
        cases loc with
        | remat q => exact False.elim (nomatch defs.remat _ (.head _) _ home)
        | reg g =>
          obtain ⟨q,rfl,good⟩ := Hint.located (x := x) (g := g)
            ctx.ok ctx.member (by simp [regAt,home])
          have allowed : Hint.Allowed (.x86Gpr q) := ⟨_,rfl,good⟩
          have dst : Copy.Home c.f c.fr x (Copy.slot (.reg (.x86Gpr q) .gpr)) := .reg home
          cases s with
          | reg g cl =>
            cases cl <;> try contradiction
            obtain ⟨g,rfl,good,_⟩ := (show Volatile g from valid)
            cases step
            obtain ⟨_,_,_,_,ts,plan,left,perm,right⟩ := next rest
            exact ⟨_,_,_,_,.cons rfl dst ts,.perm good.2.2 hd allowed plan,left,
              by simpa [VClass.width] using perm,right⟩
          | mem n cl =>
            cases cl <;> try contradiction
            obtain ⟨which,here,pad,hi,free⟩ := sources _ (.head _)
            obtain ⟨code,lower,done⟩ := Mem.bindOk step
            rw [ctx.arch] at lower
            cases lower
            cases done
            obtain ⟨_,_,_,_,ts,plan,left,perm,right⟩ := next rest
            refine ⟨_,_,_,_,.cons rfl dst ts,
              .late allowed (.read which here pad hi free hd) plan,left,perm,?_⟩
            simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
              List.append_nil,List.append_assoc,List.nil_append] using! right
        | spill k bank width =>
          cases ctx.cfg.bank _ _ _ _ hw
          cases s with
          | reg g cl =>
            cases cl <;> try contradiction
            obtain ⟨g,rfl,good,_⟩ := (show Volatile g from valid)
            obtain ⟨_,save,done⟩ := Mem.bindOk step
            rw [saveCode,hw] at save
            obtain ⟨off,get,last⟩ := Mem.bindOk save
            cases last
            cases done
            have slot := Copy.spill get
            have dst : Copy.Home c.f c.fr x (Copy.slot (.mem off .gpr)) := .mem home slot
            obtain ⟨_,_,_,_,ts,plan,left,perm,right⟩ := next rest
            refine ⟨_,_,_,_,.cons rfl dst ts,
              .early (ctx.destination slot) (.register good.2.2 hd) plan,?_,perm,right⟩
            simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
              List.append_nil,List.append_assoc,List.nil_append] using! left
          | mem n cl =>
            cases cl <;> try contradiction
            obtain ⟨which,here,pad,hi,free⟩ := sources _ (.head _)
            obtain ⟨off,get,copy⟩ := Mem.bindOk step
            obtain ⟨code,lower,done⟩ := Mem.bindOk copy
            rw [copyValue,ctx.arch] at lower
            cases lower
            cases done
            have slot := Copy.spill get
            have dst : Copy.Home c.f c.fr x (Copy.slot (.mem off .gpr)) := .mem home slot
            obtain ⟨_,_,_,_,ts,plan,left,perm,right⟩ := next rest
            refine ⟨_,_,_,_,.cons rfl dst ts,
              .early (ctx.destination slot) (.load (.read which here pad hi free hd)) plan,?_,perm,right⟩
            simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
              List.append_nil,List.append_assoc,List.nil_append] using! left

variable {pt : Point}
theorem Receiving.plan (ctx : Receiving r c a v sp low stop)
    (defs : Defs.Bound c.f ds []) (len : ss.length = ds.length)
    (slots : Slots limit ss) (sources : Incoming a addr (sp+low) (sp+stop) base ss)
    (packet : Packet r.fp v a base ss ws) (outputs : Copy.Outputs c low stop ds)
    (lower : receive c ds ss addr = .ok code) :
    ∃ ts, Targets c ds ts ∧ Schedule r f a v (sp+low) (sp+stop) sp ts ws code := by
  obtain ⟨pre,ms,post,mid,run,shuffle,rfl⟩ := Mem.receiveParts lower
  obtain ⟨out,scan,rfl,rfl,rfl⟩ := received run
  obtain ⟨ts,pre,ms,post,targets,plan,left,perm,right⟩ :=
    ctx.collect (f := f) defs len slots sources packet scan
  rw [ctx.arch,perm,List.append_nil] at shuffle
  exact ⟨ts,targets,targets.apart outputs,pre,ms,post,mid,_,plan,shuffle,by rw [left,right]; rfl⟩

theorem Receiving.execute (ctx : Receiving r c a v ptr.toNat low stop)
    (defs : Defs.Bound c.f ds []) (len : ss.length = ds.length)
    (slots : Slots limit ss) (sources : Incoming a addr (ptr.toNat+low) (ptr.toNat+stop) base ss)
    (packet : Packet r.fp v a base ss ws) (outputs : Copy.Outputs c low stop ds)
    (lower : receive c ds ss addr = .ok code)
    (bound : RawMachine.bindVals initial ds vals = some core.regs)
    (words : Words core.heap vals ws)
    (path : Reached view l m r.base state)
    (room : Region r state cursor (ptr.toNat+low) (ptr.toNat+stop) v)
    (high : ptr.toNat+stop ≤ 2^47)
    (span : AtCode (r.context f mem) i j code) (ip : a.rip = pc view r.base i)
    (k : ∀ b y, b.rip = pc view r.base j →
      RegsRel r.fp y b core c.f c.fr ptr.toNat ds → Stable a b →
      Copy.Bypass c r.fp ptr a b v y low stop ds →
      Stores r.fp r.x.frames r.x.rsp cursor (ptr.toNat+low) (ptr.toNat+stop) v y →
      r.block Q b y) : r.block Q a v := by
  obtain ⟨ts,targets,plan⟩ := ctx.plan (f := f) defs len slots sources packet outputs lower
  refine plan.execute path room span ip ?_
  intro b y rip data stable out writes keep
  exact k b y rip (targets.regs defs.unique bound words data) stable
    (targets.bypass outputs stable out high keep) writes

end LambekX86Proof.Flat.Stitch.Abi
