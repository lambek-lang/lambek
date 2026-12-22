import LambekX86Proof.ValFlatAnchoredPrologSite
import LambekX86Proof.ValFlatAnchoredTailSite

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


structure Leaf (m : MSSAProg) (fn : MSSAFunc) (fr : Frame) : Prop where
  plan : frame m.arch fn (requirements m fn) = .ok fr
  member : fn ∈ m.funcs
  zero : fr.spec.bytes = 0
  args : fn.abi.stackBytes = 0
  off : fr.link = false
  cold : fr.spec.usesAvx2 = false

theorem leaf (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (off : fr.link = false) (cold : fr.spec.usesAvx2 = false) : Leaf m fn fr := by
  refine ⟨plan,member,?_,?_,off,cold⟩
  all_goals
    rw [(checkFlatX86_iff.mp ok).1] at plan
    rw [frameLink plan] at off
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at off
    omega

theorem Leaf.noHidden (h : Leaf m fn fr) (ok : checkFlatX86 view m = true) :
    fn.abi.returnABI ≠ .sret (.x86Gpr .r10) := by
  intro eq
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked ok h.member h.plan
  have pos : 0 < fn.abi.sretBytes := by
    rcases (Abi.function ok h.member).1.result with a|a|a
    · rw [a.1] at eq; contradiction
    · rw [a.1] at eq; contradiction
    exact a.2.2.2.2
  have := bounds.saves.bank.le
  have := bounds.saves.hi
  have := (bounds.saves.hidden pos).2
  have := h.zero
  omega

theorem Leaf.noSlot (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (save : Bool) (cal : Callees rs) (code : sequence fr save rs = .ok xs) : xs = [] := by
  cases rs with
  | nil => cases Except.ok.inj code; rfl
  | cons g rs =>
    obtain ⟨_,_,_,_,_,loc,_⟩ := head_slot cal code
    obtain ⟨_,_,_,bounds,_⟩ := Spill.checked ok h.member h.plan
    have := (bounds.saves.bank.word _ _ loc).2.2
    have := bounds.saves.hi
    have := h.zero
    omega

theorem Leaf.noSave (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (code : sequence fr true ((fn.shrinkWrap.saves.lookup i).getD []) = .ok xs) : xs = [] :=
  h.noSlot ok true (Shrink.atSite (checkFlatX86_sw ok) (checkFlatX86_iff.mp ok).1 h.member i) code

theorem Leaf.noLeave (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (arch : c.arch = .x86_64)
    (site : pt ∈ liveness m.arch c.f) (last : pt.terminal = true) (idx : pt.site = s.site-1)
    (code : NativeLower.leave c s = .ok xs) : xs = [] := by
  rw [NativeLower.leave] at code
  obtain ⟨_,part,res⟩ := bindResult code
  cases Except.ok.inj res
  have cal := (Shrink.restore (checkFlatX86_sw ok) (checkFlatX86_iff.mp ok).1 h.member site last).1
  unfold SW.restoredAt at cal
  rw [idx] at cal
  rw [h.noSlot ok false cal part,arch]
  simp [NativeLower.epilogue,h.off]

theorem Leaf.noIndirect (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (budget : Budget m fn labels (.tailCall kind args abi)) :
    targetRegs kind = [] := by
  cases eq : targetRegs kind with
  | nil => rfl
  | cons =>
    have ind := Abi.tailBudget budget (by rw [eq]; simp)
    obtain ⟨_,_,_,_,layout⟩ := Spill.stage ok h.member h.plan
    have := (layout.front.target ind).2.2
    have := layout.spill.saves.bank.le
    have := layout.spill.saves.hi
    have := h.zero
    omega

theorem Leaf.recv {map : HeapMap} {target bp} {state a v b y}
    (h : Leaf m fn fr) (dock : Dock r fn f mem map target state a v bp b y)
    (ctx : ContextOK m fn fr c)
    (receive : NativeLower.receive c (fn.params.map Prod.fst) fn.abi.args .incoming = .ok xs) :
    Linear xs := by
  cases ctx.func
  cases ctx.frame
  obtain ⟨_,low,stop,bounds,_⟩ := Spill.checked r.valid h.member h.plan
  obtain ⟨vals,ws,_,_,packet⟩ := dock.args
  obtain ⟨sig,len⟩ := Abi.function r.valid h.member
  have act := (dock.origin.prologue dock.prologue dock.boundary.guard).2.1
  have receiving : Abi.Receiving r c b y (b.gpr.get .rsp).toNat low stop :=
    ⟨r.valid,h.member,Copy.setup r.valid h.member ctx.homes,ctx.arch,rfl,act.aligned,bounds.bank⟩
  have defs := (Defs.initial r.valid h.member).1
  have outputs := Copy.outputs (c := c) r.valid h.member bounds.bank
    (Shrink.binder_mem m.arch c.f) defs.unique
  obtain ⟨_,_,plan⟩ := receiving.plan (f := f) defs (by rw [len,List.length_map])
    sig.args (by
      intro n hit
      have := (sig.args.stack hit).2
      have := h.args
      omega) packet outputs receive
  exact plan.linear

end LambekX86Proof.Flat.Stitch.Listing
