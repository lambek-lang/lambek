import LambekX86Proof.ValFlatAnchoredDeliver
import LambekX86Proof.ValFlatAnchoredAllocation

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp w : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {b : IntRegs} {u : V}
  {Q : Post} {src : X86Reg} {rs : RegEnv}
variable {ρ σ : Values} {vals : List RawVal} {initial : RegEnv}

def Program (c : Ctx) (core : MSSACore) (ρ : Values) (low stop limit : Nat)
    (xs : List Nat) (ps : MPorts) (out : Code) :=
  ∃ ms code tail σ, Commands c xs ps ms tail ∧
    Inputs c core ρ low stop xs ∧ Outputs c low stop (ps.map Prod.fst) ∧
    Ready low stop ms ρ ∧ Trace low stop ρ .temp False (scheduleHomes ms) σ ∧
    Copies.Correct .temp (Mem.pairs ms) ρ σ ∧ Budgeted c.fr.stage limit (scheduleHomes ms) ∧
    NativeLower.concat (scheduleHomes ms) (emitHome c (Mem.captureStart c ms)) = .ok code ∧
    out = code ++ tail

theorem program {budget : Needs}
    (cfg : Setup c)
    (args : Inputs c core ρ low stop xs)
    (dests : Outputs c low stop (ps.map Prod.fst))
    (classes : xs.map (fun _ => VClass.gpr) = ps.map Prod.snd)
    (bounds : Spill.Stage c.f c.fr (requirements m c.f) start low stop limit)
    (fit : (budget.transfer .w64 c.f.classes (homes c.f) xs ps).stage ≤ (requirements m c.f).stage)
    (lower : edgeMoves c xs ps = .ok out) :
    Program c core ρ low stop limit xs ps out := by
  obtain ⟨ms,code,tail,cmd,emit,rfl⟩ := splitEdge cfg classes lower
  have ready := cmd.ready args dests
  obtain ⟨σ,trace,correct⟩ := ready.route
  exact ⟨ms,code,tail,σ,cmd,args,dests,ready,trace,correct,
    trace.budget bounds (cmd.fits cfg bounds.spill.bank fit),emit,rfl⟩

theorem Program.linear (prog : Program c core ρ low stop limit xs ps out)
    (arch : c.arch = .x86_64) : Listing.Linear out := by
  obtain ⟨_,_,_,_,cmd,args,dests,_,trace,_,_,emit,rfl⟩ := prog
  exact (trace.linear arch emit).append (commandLinear cmd args dests arch)

theorem Program.execute (prog : Program c core ρ low stop limit xs ps out)
    (file : File r.fp sp a v low stop c.fr.stage ρ)
    (matchesArgs : Correspond core rs xs (ps.map Prod.fst))
    (arch : c.arch = .x86_64)
    (path : Reached view l m r.base state) (room : Space r state a v sp cursor low limit)
    (syms : Mem.Symbols view l f r.base core)
    (bounds : Spill.Stage c.f c.fr (requirements m c.f) start low stop limit)
    (hi : sp.toNat+c.fr.spec.bytes ≤ 2^47)
    (span : AtCode (r.context f mem) i j out)
    (ip : a.rip = pc view r.base i)
    (member : c.f ∈ m.funcs)
    (finish : ∀ b y, b.rip = pc view r.base j → b.gpr.get .rsp = sp →
      b.gpr.get .rbp = a.gpr.get .rbp →
      Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      RegsRel r.fp y b {core with regs := rs} c.f c.fr sp.toNat (ps.map Prod.fst) →
      (∀ s, Normal low stop s → Avoids c (ps.map Prod.fst) s → ∀ z,
        ρ s z → original r.fp sp b y c.fr.stage s z) →
      r.block Q b y) : r.block Q a v := by
  obtain ⟨ms,code,tail,σ,cmd,args,dests,ready,trace,correct,budget,emit,rfl⟩ := prog
  obtain ⟨mid,hd,tl⟩ := cut span
  have range : Range low stop c.fr.stage limit :=
    ⟨bounds.spill.bank.le,bounds.separate,bounds.aligned,bounds.order⟩
  refine trace.execute path room range budget arch ⟨file,fun h => False.elim h⟩ emit hd ip ?_
  intro b y back fixed rbp writes held
  refine cmd.deliver args dests matchesArgs (assigned ready correct held)
    arch path (room.next fixed writes) syms bounds.full range hi tl back ?_
  intro d u rip eq bp more filled keep
  have frame := bounds.spill.hi
  refine finish d u rip eq (bp.trans rbp) (writes.trans more)
    (filled.regs r.valid member bounds.spill.bank (by omega)) ?_
  intro s norm avoid z hit
  apply keep _ norm avoid z
  exact held s norm z (by rw [correct.2 _ norm.ne (cmd.targets avoid)]; exact hit)

end LambekX86Proof.Flat.Stitch.Copy
