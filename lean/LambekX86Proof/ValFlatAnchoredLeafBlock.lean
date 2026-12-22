import LambekX86Proof.ValFlatAnchoredLeafTest
import LambekX86Proof.ValFlatAnchoredLoopScript

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


/-- Before the first label, the reversed instruction buffer contains the
entire entry path. Once flushed, only the first block matters for linkage. -/
structure Virgin (s : Out) : Prop where
  empty : s.blocks = #[]
  label : s.label = 0
  free : Frameless s.rev.reverse

def Clean (bs : List NativeBlock) :=
  ∃ xs tail, bs = ⟨0,xs⟩ :: tail ∧ Frameless xs

theorem Virgin.emit (start : Virgin s) (plain : Frameless xs) : Virgin (s.emit xs) := by
  refine ⟨start.empty,start.label,?_⟩
  simp only [Out.emit,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
  exact start.free.append plain

theorem Virgin.clean (start : Virgin s) (done : Committed s bs) : Clean bs := by
  rcases done with rfl|⟨l,rest,eq⟩
  · exact ⟨_,[],by simp [completed,start.empty,start.label],start.free⟩
  have tail {xs : Code} {i} (rev : s.rev = i :: xs) : Frameless xs.reverse := by
    have h := start.free
    rw [rev,List.reverse_cons,Frameless,List.all_append] at h
    exact (Bool.and_eq_true_iff.mp h).1
  rw [← eq,Out.start]
  split <;> try split
  all_goals
    simp only [start.empty,start.label,Array.toList_push,List.nil_append,
      List.cons_append]
    first | exact ⟨_,_,rfl,start.free⟩ | exact ⟨_,_,rfl,tail (by assumption)⟩

theorem Leaf.cleanEdge (h : Leaf m fn fr) (ok : checkFlatX86 view m = true)
    (start : Virgin s) (site : pt ∈ liveness m.arch fn)
    (defs : pt.defs = ps.map Prod.fst) (nd : (ps.map Prod.fst).Nodup)
    (eq : args.map (cls fn.classes) = ps.map Prod.snd)
    (code : EdgeCode (r.context f mem) fn fr bs s i args ps) : Clean bs := by
  obtain ⟨d,save,moves,tail,ctx,saved,edge,rfl⟩ := code
  rw [start.empty,start.label,h.noSave ok saved,List.nil_append]
  refine ⟨_,tail,rfl,Frameless.append ?_ rfl⟩
  exact start.free.append (h.edge ok ctx site defs nd eq edge).frameless

theorem Leaf.branch {q : MachCond} {es : List MSSAExpr}
    (h : Leaf m fn fr) (ctx : ContextOK m fn fr c)
    (get : (liveness m.arch fn)[s.site]? = some pt) (ordinary : pt.ordinary = true)
    (uses : pt.uses = q.uses) (start : Virgin s)
    (script : Script bs c labels s (.branch q es)) (ac : Alu.Context) (prog : ac.prog = m) :
    Clean bs := by
  subst m
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dh,_,temps,ys,save,rfl⟩ := ctx.enter get atSite
  obtain ⟨xs,lower,run⟩ := bindResult run
  obtain ⟨loads,reload,run⟩ := bindResult run
  have asgn := (dh.ordinary h.member (List.mem_of_getElem? get) ordinary temps).toAssignments
  have free := Frameless.condition dh.arch (fun _ hit => operandX asgn (uses.symm ▸ hit)) lower
  have ready := start.emit (xs := ys) (by rw [h.noSave ac.valid save]; rfl)
  have last := ready.emit ((Linear.loads asgn reload).frameless.append free)
  have endBlock := done.arms run
  apply Virgin.clean _ endBlock
  exact ⟨last.empty,last.label,last.free⟩

end LambekX86Proof.Flat.Stitch.Listing
