import LambekX86Proof.ValFlatAnchoredLeafSend
import LambekX86Proof.ValFlatAnchoredRouting

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


variable {ms : List HomeMove}

/-- The schedule depends only on the locations. For linearity it suffices
to instantiate the routing theorem with all words allowed at each source. -/
theorem Leaf.moves (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (home : c.h = homes c.f) (bank : Spill.Bank low stop c.fr.spills)
    (hi : stop ≤ c.fr.spec.bytes) (cmd : Copy.Commands c args ps ms xs)
    (outputs : Copy.Outputs c low stop (ps.map Prod.fst)) :
    Copy.Ready low stop ms (fun _ _ => True) ∧ Linear xs := by
  induction cmd with
  | nil =>
    exact ⟨⟨(fun _ hit => nomatch hit),(fun _ hit => nomatch hit),.nil,(fun _ hit => nomatch hit)⟩,rfl⟩
  | late _ dst delayed _ ih =>
    obtain ⟨ready,tail⟩ := ih outputs.tail
    refine ⟨ready,Linear.append ?_ tail⟩
    cases dst with
    | reg get =>
      obtain ⟨_,rfl,_⟩ := Hint.located ok h.member (by rw [regAt,get])
      cases delayed with
      | reg code => exact h.source ok home code
    | mem _ slot =>
      have := (bank.word _ _ slot).2.2
      have := h.zero
      omega
  | move src dst rest ih =>
    obtain ⟨tail,line⟩ := ih outputs.tail
    refine ⟨⟨?_,?_,List.nodup_cons.mpr ⟨rest.targets (outputs.first dst),tail.nd⟩,?_⟩,line⟩
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨src.normal ok h.member bank,0,trivial⟩
      exact tail.src _ later
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact outputs.norm _ (.head _) _ dst
      exact tail.dst _ later
    intro x hit
    rcases List.mem_cons.mp hit with rfl|later
    · rfl
    exact tail.scalar _ later

theorem Leaf.edge (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (ctx : ContextOK m fn fr c) (site : pt ∈ liveness m.arch fn)
    (defs : pt.defs = ps.map Prod.fst) (nd : (ps.map Prod.fst).Nodup)
    (eq : args.map (cls fn.classes) = ps.map Prod.snd)
    (lower : NativeLower.edgeMoves c args ps = .ok xs) : Linear xs := by
  cases ctx.func
  cases ctx.frame
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked ok h.member h.plan
  have cfg := Copy.setup (c := c) ok h.member ctx.homes
  have classes : args.map (fun _ => VClass.gpr) = ps.map Prod.snd :=
    (List.map_congr_left (fun x _ => (scalarClass ok h.member x).symm)).trans eq
  obtain ⟨_,_,_,cmd,emit,rfl⟩ := Copy.splitEdge cfg classes lower
  have outputs := Copy.outputs (c := c) ok h.member bounds.bank site (defs.symm ▸ nd)
  rw [defs] at outputs
  obtain ⟨ready,tail⟩ := h.moves ok ctx.homes bounds.bank bounds.hi cmd outputs
  obtain ⟨_,trace,_⟩ := ready.route
  exact (trace.linear ctx.arch emit).append tail

theorem Leaf.ret (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (lower : NativeLower.returns c args c.f.abi = .ok xs) : Linear xs := by
  rw [NativeLower.returns] at lower
  rcases (Abi.function ok h.member).1.result with ⟨kind,_,slots⟩|⟨kind,_,slots⟩|⟨kind,_⟩
  · rw [kind] at lower; exact h.send ok arch home slots lower
  · rw [kind] at lower
    rw [h.args] at slots
    exact h.send ok arch home slots lower
  exact (h.noHidden ok kind).elim

theorem Leaf.setup (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (inside : Inside (.tailCall kind args abi) c.f.body)
    (budget : Budget m c.f labels (.tailCall kind args abi))
    (lower : NativeLower.setupCall c kind args abi true = .ok xs) : Linear xs := by
  obtain ⟨sig,_,kindEq,_,size⟩ := Abi.tail ok h.member inside
  have slots := sig.args.widen (Nat.le_trans size (Nat.le_of_eq h.args))
  have no := h.noIndirect ok budget
  rw [NativeLower.setupCall] at lower
  dsimp only at lower
  rw [no] at lower
  obtain ⟨_,first,lower⟩ := bindResult lower
  cases first
  obtain ⟨_,send,lower⟩ := bindResult lower
  have args := h.send ok arch home slots send
  rw [kindEq] at lower
  cases kind <;> try contradiction
  all_goals
    rcases (Abi.function ok h.member).1.result with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
    · rw [eq] at lower; cases lower; simpa
    · rw [eq] at lower; cases lower; simpa
    exact (h.noHidden ok eq).elim

end LambekX86Proof.Flat.Stitch.Listing
