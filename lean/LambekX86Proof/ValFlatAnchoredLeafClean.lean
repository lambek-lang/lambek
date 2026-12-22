import LambekX86Proof.ValFlatAnchoredLeafPath

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


theorem Leaf.clean (h : Leaf m fn fr) (owner : f.native.id = fn.id)
    (path : FirstPath m fn fr bs e) (run : Run view l m) (member : f ∈ l.funcs) : Clean bs := by
  induction fuel : sizeOf e using Nat.strongRecOn generalizing e with
  | ind fuel ih =>
    subst fuel
    have ok := run.valid
    have arch := (checkFlatX86_iff.mp ok).1
    let ac := run.context f member
    cases e
    case step op n =>
      exact ih _ (by simp; omega) (path.step h ac rfl) rfl
    case jp j ps b n =>
      exact ih _ (by simp; omega) (path.join h ok) rfl
    all_goals
      obtain ⟨sub,c,env,labels,seed,prior,s,ctx,pos,budget,scope,bound,start,script⟩ := path
    case call | exit =>
      have on := callLink arch h.plan sub rfl
      rw [h.off] at on
      contradiction
    case spawn | join => cases scalarInside ok h.member sub
    case ret => exact h.returnBlock ok ctx pos sub start script
    case tailCall => exact h.tailBlock ok ctx pos sub budget start script
    case trap => exact h.trapBlock ok ctx pos start script
    case branch =>
      have here := pos.toAt
      rw [analyze.eq_def] at here
      exact h.branch ctx here.get rfl rfl start script ac rfl
    case contLoop =>
      have here := pos.toAt
      rw [analyze.eq_def,bound.back] at here
      cases here.bounds.1.valid
    case jmp j args =>
      have here := pos.toAt
      simp only [analyze.eq_def] at here
      cases get : env.joins.get j with
      | none =>
        rw [get] at here
        cases here.bounds.1.valid
      | some dst =>
        rw [get] at here
        obtain ⟨id,pt,lab,site,defs,nd⟩ := bound.jumps get
        have code := Script.edge (ctx := ac) ctx owner h.cold here.get (.inl ⟨j,rfl,lab⟩) script
        refine h.cleanEdge (r := run) (mem := member) ok start site defs nd ?_ code
        rw [← bound.classes]
        exact eq_of_beq here.bounds.1.valid
    case loop args ps b =>
      obtain ⟨here,_,_⟩ := pos.loop
      have valid := scalarInside ok h.member (descend sub (.loop .here))
      have code := (Script.loop (ctx := ac) ctx owner here.get valid script).1
      refine h.cleanEdge (r := run) (mem := member) ok start (List.mem_of_getElem? here.get)
        rfl (Defs.looped scope).1.unique ?_ code
      rw [← bound.classes]
      exact eq_of_beq here.bounds.1.valid

end LambekX86Proof.Flat.Stitch.Listing
