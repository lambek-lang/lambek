import LambekX86Proof.ValFlatAnchoredLate
import LambekX86Proof.ValFlatAnchoredParallel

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

variable {ρ : Values}

def original (fp : Footprint) (sp : U64) (a : IntRegs) (v : V) (stage : Nat) : Values :=
  fun home word => Mem.Contains fp sp a v word (cell stage home)

structure Inputs (c : Ctx) (core : MSSACore) (ρ : Values) (low stop : Nat) (xs : List Nat) : Prop where
  read : ∀ x ∈ xs, ∃ val w, core.regs.find? x = some val ∧ ValRel core.heap val w ∧
    (∀ s, Home c.f c.fr x s → Normal low stop s ∧ ρ s w) ∧
    (∀ q, c.h[x]?.join = some (.remat q) → Recipe c core x w)

structure Outputs (c : Ctx) (low stop : Nat) (ys : List Nat) : Prop where
  nd : ys.Nodup
  norm : ∀ x ∈ ys, ∀ s, Home c.f c.fr x s → Normal low stop s
  apart : ∀ x ∈ ys, ∀ y ∈ ys, x ≠ y →
    ∀ s d, Home c.f c.fr x s → Home c.f c.fr y d → s ≠ d

theorem inputs (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (cfg : Setup c) (bank : Spill.Bank low stop c.fr.spills) (hi : sp.toNat+stop ≤ 2^47)
    (regs : RegsRel fp v a core c.f c.fr sp.toNat xs) :
    Inputs c core (original fp sp a v c.fr.stage) low stop xs := by
  constructor
  intro x hit
  obtain ⟨val,w,loc,get,bits,hw,read⟩ := regs x hit
  refine ⟨_,_,get,bits,?_,?_⟩
  · intro s home
    exact ⟨home.normal ok member bank,(home.relate ok member bank hi hw).mp read⟩
  intro q h
  rw [cfg.home] at h
  cases Option.some.inj (hw.symm.trans h)
  exact ⟨q,cfg.home ▸ h,scalarHome ok member h,read⟩

theorem outputs (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (bank : Spill.Bank low stop c.fr.spills) (site : pt ∈ liveness m.arch c.f)
    (nd : pt.defs.Nodup) : Outputs c low stop pt.defs := by
  refine ⟨nd,fun _ _ _ h => h.normal ok member bank,?_⟩
  intro x hx y hy diff s d src dst
  exact src.diff dst bank.separate (checkAlloc_no_interference (checkFlatX86_alloc ok) member site
    (xs := pt.defs ++ pt.through) (by simp [V4.cliques])
    (List.mem_append_left _ hx) (List.mem_append_left _ hy) diff)

theorem Inputs.tail (h : Inputs c core ρ low stop (x::xs)) : Inputs c core ρ low stop xs :=
  ⟨fun _ hit => h.read _ (.tail _ hit)⟩

theorem Outputs.tail (h : Outputs c low stop (y::ys)) : Outputs c low stop ys :=
  ⟨(List.nodup_cons.mp h.nd).2,fun _ hit => h.norm _ (.tail _ hit),
    fun _ hx _ hy => h.apart _ (.tail _ hx) _ (.tail _ hy)⟩

def Avoids (c : Ctx) (ys : List Nat) (d : HomeSlot) :=
  ∀ y ∈ ys, ∀ s, Home c.f c.fr y s → d ≠ s

theorem Outputs.first (h : Outputs c low stop (y::ys)) (home : Home c.f c.fr y d) :
    Avoids c ys d :=
  fun _ hit _ other => h.apart y (.head _) _ (.tail _ hit)
    (fun e => (List.nodup_cons.mp h.nd).1 (e.symm ▸ hit)) d _ home other

theorem Commands.targets (cmd : Commands c xs ps ms out)
    (avoid : Avoids c (ps.map Prod.fst) d) : d ∉ (Mem.pairs ms).map Prod.snd := by
  induction cmd with
  | nil => exact List.not_mem_nil
  | move _ dst _ ih =>
    exact fun hit => (List.mem_cons.mp hit).elim (avoid _ (.head _) _ dst)
      (ih (fun _ hit => avoid _ (.tail _ hit)))
  | late _ _ _ _ ih => exact ih (fun _ hit => avoid _ (.tail _ hit))

theorem Commands.ready (cmd : Commands c xs ps ms out)
    (args : Inputs c core ρ low stop xs)
    (dests : Outputs c low stop (ps.map Prod.fst)) : Ready low stop ms ρ := by
  induction cmd with
  | nil =>
    exact ⟨(fun _ h => nomatch h),(fun _ h => nomatch h),.nil,(fun _ h => nomatch h)⟩
  | late _ _ _ _ ih => exact ih args.tail dests.tail
  | move src dst rest ih =>
    have tail := ih args.tail dests.tail
    refine ⟨?_,?_,List.nodup_cons.mpr ⟨rest.targets (dests.first dst),tail.nd⟩,?_⟩
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · obtain ⟨_,w,_,_,get,_⟩ := args.read _ (.head _)
        have h := get _ src
        exact ⟨h.1,w,h.2⟩
      exact tail.src _ later
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact dests.norm _ (.head _) _ dst
      exact tail.dst _ later
    intro x hit
    rcases List.mem_cons.mp hit with rfl|later
    · rfl
    exact tail.scalar _ later

end LambekX86Proof.Flat.Stitch.Copy
