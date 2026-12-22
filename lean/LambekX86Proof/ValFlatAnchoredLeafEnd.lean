import LambekX86Proof.ValFlatAnchoredLeafBlock

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


theorem Virgin.next (start : Virgin s) (save : Frameless ys) :
    Virgin {s.emit ys with site := s.site+1} :=
  ⟨start.empty,start.label,(start.emit save).free⟩

theorem Leaf.leaveEmpty (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (ctx : ContextOK m fn fr d) (get : (liveness m.arch fn)[s.site]? = some pt)
    (last : pt.terminal = true) (index : pt.site = s.site)
    (lower : NativeLower.leave d {s.emit ys with site := s.site+1} = .ok xs) : xs = [] := by
  cases ctx.func
  cases ctx.frame
  exact h.noLeave ok ctx.arch (List.mem_of_getElem? get) last
    (by change pt.site = s.site+1-1; rw [Nat.add_sub_cancel,index]) lower

theorem Leaf.returnBlock (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (ctx : ContextOK m fn fr c) (pos : Live.Here seed m fn env (.ret args abi) prior s.site)
    (sub : Inside (.ret args abi) fn.body) (start : Virgin s)
    (script : Script bs c labels s (.ret args abi)) : Clean bs := by
  obtain ⟨rfl,_⟩ := scalarReturn ok h.member sub
  obtain ⟨out,run,done⟩ := script
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  rw [NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,entered,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter atPt.get entered
  obtain ⟨code,send,run⟩ := bindResult run
  obtain ⟨leave,lower,endEq⟩ := bindResult run
  have mid := start.next (ys := ys) (by rw [h.noSave ok saves]; rfl)
  cases Except.ok.inj endEq
  have nil := h.leaveEmpty ok dok atPt.get rfl atPt.index lower
  have clear : NativeLower.upper d fn.abi.rets = [] := by simp [NativeLower.upper,dok.frame,h.cold]
  rw [nil,clear,List.append_nil,List.append_nil,dok.arch] at done
  cases dok.func
  cases dok.frame
  exact (mid.emit ((h.ret ok dok.arch dok.homes send).frameless.append (ys := retCode .x86_64) rfl)).clean done

theorem Leaf.tailBlock (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (ctx : ContextOK m fn fr c)
    (pos : Live.Here seed m fn env (.tailCall kind args abi) prior s.site)
    (sub : Inside (.tailCall kind args abi) fn.body)
    (budget : Budget m fn labels (.tailCall kind args abi)) (start : Virgin s)
    (script : Script bs c labels s (.tailCall kind args abi)) : Clean bs := by
  have internal : ∀ id, kind ≠ .extern id := by
    rintro id rfl
    cases scalarInside ok h.member sub
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  obtain ⟨out,run,done⟩ := script
  obtain ⟨d,u,code,leave,jump,entered,send,lower,go,rfl⟩ := tailParts internal run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter atPt.get entered
  have mid := start.next (ys := ys) (by rw [h.noSave ok saves]; rfl)
  have nil := h.leaveEmpty ok dok atPt.get rfl atPt.index lower
  have clear : NativeLower.upper d abi.args = [] := by simp [NativeLower.upper,dok.frame,h.cold]
  rw [nil,clear,List.append_nil,List.append_nil] at done
  cases dok.func
  cases dok.frame
  have pre := h.setup ok dok.arch dok.homes sub budget send
  exact (mid.emit (pre.append (callLinear dok.arch internal go)).frameless).clean done

theorem Leaf.trapBlock (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (ctx : ContextOK m fn fr c) (pos : Live.Here seed m fn env .trap prior s.site)
    (start : Virgin s) (script : Script bs c labels s .trap) : Clean bs := by
  obtain ⟨out,run,done⟩ := script
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  rw [NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,entered,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter atPt.get entered
  obtain ⟨leave,lower,endEq⟩ := bindResult run
  have mid := start.next (ys := ys) (by rw [h.noSave ok saves]; rfl)
  cases Except.ok.inj endEq
  have nil := h.leaveEmpty ok dok atPt.get rfl atPt.index lower
  rw [nil,dok.arch] at done
  apply Virgin.clean _ done
  exact mid.emit rfl

end LambekX86Proof.Flat.Stitch.Listing
