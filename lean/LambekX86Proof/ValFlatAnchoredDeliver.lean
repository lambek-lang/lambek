import LambekX86Proof.ValFlatAnchoredFill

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

theorem Commands.deliver (cmd : Commands c xs ps ms out)
    (args : Inputs c core ρ low stop xs)
    (dests : Outputs c low stop (ps.map Prod.fst))
    (matchesArgs : Correspond core rs xs (ps.map Prod.fst))
    (done : Assigned ms ρ (original r.fp sp a v c.fr.stage))
    (arch : c.arch = .x86_64)
    (path : Reached view l m r.base state) (room : Space r state a v sp cursor low limit)
    (syms : Mem.Symbols view l f r.base core)
    (bounds : Spill.Bounds c.f c.fr start low limit)
    (range : Range low stop c.fr.stage limit)
    (hi : sp.toNat+c.fr.spec.bytes ≤ 2^47)
    (span : AtCode (r.context f mem) i j out)
    (ip : a.rip = pc view r.base i)
    (finish : ∀ b y, b.rip = pc view r.base j → b.gpr.get .rsp = sp →
      b.gpr.get .rbp = a.gpr.get .rbp →
      Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      Filled c {core with regs := rs} (original r.fp sp b y c.fr.stage) (ps.map Prod.fst) →
      (∀ s, Normal low stop s → Avoids c (ps.map Prod.fst) s → ∀ z,
        original r.fp sp a v c.fr.stage s z → original r.fp sp b y c.fr.stage s z) →
      r.block Q b y) : r.block Q a v := by
  induction cmd generalizing a v i with
  | nil =>
    exact finish a v (by rw [span.empty]; exact ip) room.fixed rfl .refl
      (fun _ hit => nomatch hit) (fun _ _ _ _ h => h)
  | @move x y xs ps s d ms out src dst rest ih =>
    cases matchesArgs with
    | cons same tail =>
      obtain ⟨val,w,get,bits,read,_⟩ := args.read _ (.head _)
      have norm := dests.norm _ (.head _) _ dst
      have head := done (s,d) (.head _) w (read _ src).2
      refine ih args.tail dests.tail tail (fun p hit => done _ (.tail _ hit)) room span ip ?_
      intro b u rip eq bp writes filled keep
      refine finish b u rip eq bp writes ?_ (fun h hn avoid =>
        keep h hn fun _ hit => avoid _ (.tail _ hit))
      intro z hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨val,w,d,same.trans get,bits,dst,keep _ norm (dests.first dst) w head⟩
      exact filled _ later
  | @late x y xs ps q d ms out pre src dst write rest ih =>
    cases matchesArgs with
    | cons same tail =>
      obtain ⟨val,w,get,bits,_,read⟩ := args.read _ (.head _)
      have norm := dests.norm _ (.head _) _ dst
      obtain ⟨mid,hd,tl⟩ := cut span
      refine write.execute norm (read _ src) arch path room syms bounds range hi hd ip ?_
      intro b u rip eq bp writes held keep
      have after : Assigned ms ρ (original r.fp sp b u c.fr.stage) := by
        intro p hit z got
        have ready := rest.ready args.tail dests.tail
        have avoid := rest.targets (dests.first dst)
        have ne : p.2 ≠ d := fun h => avoid (List.mem_map.mpr ⟨p,hit,h⟩)
        exact keep _ (ready.dst _ hit) ne z (done p hit z got)
      refine ih args.tail dests.tail tail after (room.next eq writes) tl rip ?_
      intro b' u' rip' eq' bp' writes' filled preserve
      refine finish b' u' rip' eq' (bp'.trans bp) (writes.trans writes') ?_ ?_
      · intro z hit
        rcases List.mem_cons.mp hit with rfl|later
        · exact ⟨val,w,d,same.trans get,bits,dst,preserve _ norm (dests.first dst) w held⟩
        exact filled _ later
      intro h hn avoid z old
      exact preserve h hn (fun _ hit => avoid _ (.tail _ hit)) z
        (keep h hn (avoid _ (.head _) _ dst) z old)

end LambekX86Proof.Flat.Stitch.Copy
