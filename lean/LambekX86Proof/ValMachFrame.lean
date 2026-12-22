import LambekX86Proof.ValMachFlow

/-! Framing value registers and control labels across capability edits.
A change to the nominal scope does not itself allocate an SSA register. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekSpec.Verify

structure Frame (x y : Ctx) : Prop where
  vs : y.vs = x.vs
  control : ValMach.targets y = ValMach.targets x

namespace Frame
variable {x y z : Ctx} {p : Env}

theorem refl (x) : Frame x x := ⟨rfl,rfl⟩

theorem trans (h : Frame x y) (g : Frame y z) : Frame x z :=
  ⟨g.vs.trans h.vs,g.control.trans h.control⟩

theorem take {i c} (run : x.take i = some (c,y)) : Frame x y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact ⟨rfl,rfl⟩

theorem use {i c} (run : x.useC i c = some y) : Frame x y := take (Ctx.useC_iff.mp run)

theorem bind {i c} (run : x.bindC i c = some y) : Frame x y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> (repeat obtain ⟨_,_,run⟩ := option_bind_some run) <;> cases run <;> exact ⟨rfl,rfl⟩

theorem many {ps : CapPorts} (run : ps.foldlM (fun t p => t.bindC p.1 p.2) x = some y) :
    Frame x y := by
  induction ps generalizing x with
  | nil => cases run; exact refl _
  | cons i ps ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact (bind b).trans (ih run)

theorem binds {is ts} (run : x.bindCs is ts = some y) : Frame x y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact many run

theorem consume {is ts} (run : x.consume is ts = some y) : Frame x y := by
  obtain ⟨_,_,rest⟩ := option_bind_some run
  clear run
  generalize is.zip ts = cs at rest
  induction cs generalizing x with
  | nil => cases rest; exact refl _
  | cons a cs ih =>
    rw [List.foldlM_cons] at rest
    obtain ⟨_,b,more⟩ := option_bind_some rest
    exact (use b).trans (ih more)

theorem fresh {q} (run : x.fresh q = some y) : Frame x y := by
  rw [(Ctx.fresh_inv run).2.2]
  exact ⟨rfl,rfl⟩

theorem divide {ticket i a b u v} (run : Verify.divide p x ticket i a b u v = some y) :
    Frame x y := by
  obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,lo,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact (take tk).trans ((bind lo).trans (bind run))

theorem appendMem {ticket i j k} (run : Verify.appendMem p x ticket i j k = some y) :
    Frame x y := by
  obtain ⟨⟨_,_⟩,a,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,b,run⟩ := option_bind_some run
  iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
  exact (take a).trans ((take b).trans (bind run))

theorem splitFields {src one fs ds tag}
    (run : Verify.splitFields p x src one fs ds tag = some y) : Frame x y := by
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  exact (take tk).trans (binds run)

theorem joinFields {t c m fs ds one dst ps tag}
    (run : Verify.joinFields p x t c m fs ds one dst ps tag = some y) : Frame x y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,con,run⟩ := option_bind_some run
  exact (consume con).trans (bind run)

theorem phase {promote ptr one i target j}
    (run : Verify.phase p x promote ptr one i target j = some y) : Frame x y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  split at run
  all_goals
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,useCap,run⟩ := option_bind_some run
    exact (use useCap).trans (bind run)

end Frame

structure Defines (x y : Ctx) (d : VReg) (ty : V) : Prop where
  fresh : d = x.vs.size
  size : y.vs.size = d + 1
  get : y.val d = some ty
  control : ValMach.targets y = ValMach.targets x

variable {x y z : Ctx} {d : VReg} {ty : V}

theorem Defines.bind (ok : x.bindV d ty = some y) : Defines x y d ty := by
  have fresh := (Ctx.bindV_inv ok).1
  refine ⟨fresh,by rw [fresh,Ctx.bindV_size ok],Ctx.bindV_val_same ok,?_⟩
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  rfl

theorem Defines.before (h : Defines y z d ty) (g : Frame x y) : Defines x z d ty :=
  ⟨h.fresh.trans (congrArg Array.size g.vs),h.size,h.get,h.control.trans g.control⟩

theorem Defines.after (h : Defines x y d ty) (g : Frame y z) : Defines x z d ty :=
  ⟨h.fresh,(congrArg Array.size g.vs).trans h.size,by rw [Ctx.val,g.vs]; exact h.get,
    g.control.trans h.control⟩

theorem Defines.grow (h : Defines x y d ty) : x.vs.size ≤ y.vs.size := by
  rw [h.size,h.fresh]; exact Nat.le_succ _

end LambekX86Proof.ValMach
