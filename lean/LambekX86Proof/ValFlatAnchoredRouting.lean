import LambekX86Proof.ValFlatAnchoredProgram
import LambekX86Proof.ValFlatAnchoredBypass
import LambekX86Proof.ValFlatAnchoredSiteSave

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

structure Routing (m : MSSAProg) (c : Ctx) (pt : Point) (xs : List Nat)
    (ps : MPorts) (out : Code) : Prop where
  ctx : Listing.ContextOK m c.f c.fr c
  site : pt ∈ liveness m.arch c.f
  defs : pt.defs = ps.map Prod.fst
  nd : pt.defs.Nodup
  classes : xs.map (cls c.f.classes) = ps.map Prod.snd
  fit : ∃ a : Needs, (a.transfer .w64 c.f.classes (homes c.f) xs ps).stage ≤ (requirements m c.f).stage
  code : edgeMoves c xs ps = .ok out

variable {map : HeapMap} {entry : IntRegs} {target : MSSAExpr} {back : MSSALoop}

def jumpState (state : MSSAState) (rs : RegEnv) (target : MSSAExpr) (back : MSSALoop) :=
  {state with regs := rs,expr := target,loopTarget := back}

theorem Routing.prepare (route : Routing m c pt xs ps out)
    (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (bounds : Spill.Stage c.f c.fr (requirements m c.f) start low stop limit)
    (hi : sp.toNat+c.fr.spec.bytes ≤ 2^47)
    (old : RegsRel fp v a core c.f c.fr sp.toNat xs) :
    Program c core (original fp sp a v c.fr.stage) low stop limit xs ps out := by
  have cfg := setup ok member route.ctx.homes
  have bank := bounds.spill.bank
  have high := bounds.spill.hi
  have args := inputs ok member cfg bank (by omega) old
  have dests := outputs (c := c) ok member bank route.site route.nd
  rw [route.defs] at dests
  obtain ⟨_,fit⟩ := route.fit
  refine program cfg args dests ?_ bounds fit route.code
  rw [← route.classes]
  exact List.map_congr_left fun x _ => (scalarClass ok member x).symm

theorem Routing.execute (route : Routing m c pt xs ps out)
    (path : Reached view l m r.base state)
    (old : FrameAt r c.f c.fr n entry map (SW.savedAt c.f.shrinkWrap pt) ys state a v)
    (use : xs ⊆ ys) (keep : pt.through ⊆ ys)
    (values : state.values xs = some vals)
    (bound : RawMachine.bindVals state.regs (ps.map Prod.fst) vals = some rs)
    (span : AtCode (r.context f mem) i j out)
    (ip : a.rip = pc view r.base i)
    (finish : ∀ b y, b.rip = pc view r.base j → Above r.fp v y (n+c.fr.spec.bytes) →
      FrameAt r c.f c.fr n entry map (SW.savedAt c.f.shrinkWrap pt) pt.liveOut
        (jumpState state rs target back) b y → r.block Q b y) : r.block Q a v := by
  have eq := old.rsp
  subst n
  let cur := old.current
  have member := cur.area.member
  obtain ⟨start,low,stop,limit,bounds⟩ := Spill.stage r.valid member cur.area.plan
  have top := cur.area.hi
  have hi := Nat.le_trans top cur.area.topLow
  have prog := route.prepare r.valid member bounds hi (fun x hx => old.regs x (use hx))
  have room : Space r state a v (a.gpr.get .rsp) ((a.gpr.get .rsp).toNat-headroom) low limit :=
    ⟨cur.ambient,cur.code,rfl,cur.aligned,by omega,Nat.le_trans cur.text (by omega),
      Nat.le_trans (Nat.add_le_add_left bounds.full.hi _) top⟩
  have nd := route.nd
  rw [route.defs] at nd
  refine prog.execute (fun _ _ _ h => h) (correspond values bound nd) route.ctx.arch path room
    (Statics.symbols (r := r) (s := state) cur.image) bounds hi span ip member ?_
  intro b y rip fixed bp writes defs preserve
  have through : Bypass c r.fp (a.gpr.get .rsp) a b v y low stop pt.defs :=
    ⟨bp,by rw [route.defs]; exact preserve⟩
  have next := cur.privateStores bounds.full writes (by omega) (Nat.le_refl _)
  have last := bounds.full.hi
  have first := bounds.full.saves.bank.le
  refine finish b y rip (fun le => writes.above (Nat.le_trans (Nat.add_le_add_left last _) le))
    ⟨{next with area := {next.area with }},old.abi,by rw [fixed],
      through.saved r.valid member route.site
        (savedBelow old.saved bounds.full.saves writes.keepBelow),
      hiddenBelow old.abi old.hidden bounds.full.saves
        (fun h => writes.keepBelow (Nat.le_trans h (Nat.add_le_add_left first _))),?_⟩
  intro x hit
  by_cases defn : x ∈ pt.defs
  · rw [route.defs] at defn
    obtain ⟨val,w,loc,get,rel,hw,read⟩ := defs x defn
    refine ⟨_,_,_,get,rel,hw,?_⟩
    cases loc with
    | reg g => cases g <;> exact read
    | spill k cl => cases cl <;> exact read
    | remat q =>
      rw [HomeRel,sameRecipe (w := (jumpState state rs target back).toMSSACore) (u := {state.toMSSACore with regs := rs}) rfl
        (scalarHome r.valid member hw)]
      exact read
  have le := bounds.spill.hi
  refine through.through (dst := (jumpState state rs target back).toMSSACore) (core := state.toMSSACore) r.valid member route.site bounds.spill.bank
    (by omega) (fun u h => old.regs u (keep h)) ?_ rfl x
      (List.mem_filter.mpr ⟨hit,by simp [defn]⟩)
  intro u h
  apply untouched bound
  rw [← route.defs]
  simpa using (List.mem_filter.mp h).2

end LambekX86Proof.Flat.Stitch.Copy
