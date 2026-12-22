import LambekX86Proof.ValMachBoundary

/-! Follow source occurrences through instructions and branch selection.
Scheduling can reorder operations without changing the source cursor. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)
open LambekProof (ErasedMachine subtree Reached EntryCaps)

structure Labels where
  callers : List LambekProof.Cursor := []
  loop : Option BranchPath := none
  joins : SortedMap JoinId (BranchPath × Option BranchPath) := .empty

def targets (x : Verify.Ctx) := (x.loop,x.joins)

structure SameSite (c d : Ctx) : Prop where
  ft : d.ft = c.ft
  fid : d.fid = c.fid
  path : d.path = c.path
  plan : d.plan = c.plan
  image : d.p = c.p

variable {p : Prog} {types : RawProgTypes} {limit : Nat} {plan : CertLivePlan}
  {c d : Ctx} {z : ErasedMachine} {r y : RawState} {k : Nat} {lp : Labels}

theorem sameAdd (c : Ctx) (i : MSSAInstr) : SameSite c (c.add i) := by
  unfold Ctx.add
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ => split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | [_] => dsimp only; split <;> split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sameSchedule {W} {m : Model W} {v w b t e} (sc : Schedule m v c w b d t e) :
    SameSite c d := by
  induction sc with
  | stop => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | step _ _ _ ih => exact ⟨ih.ft,ih.fid,ih.path,ih.plan,ih.image⟩

theorem subtreeAppend {path : List Nat} {e b n : Expr} (hit : subtree path e = some b)
    (next : subtree [k] b = some n) : subtree (path ++ [k]) e = some n := by
  induction path generalizing e with
  | nil => cases hit; exact next
  | cons i path ih =>
    rw [List.cons_append]
    match i with
    | 0 | 1 | _+2 =>
      cases e <;> rw [subtree] at hit ⊢ <;> try contradiction
      all_goals first | exact ih hit |
        (obtain ⟨_,chosen,hit⟩ := option_bind_some hit; simp only [chosen,Option.bind_eq_bind,
          Option.bind_some]; exact ih hit)

def Located (p : Prog) (types : RawProgTypes) (limit : Nat) (plan : CertLivePlan)
    (r : RawState) (c : Ctx) (lp : Labels) : Prop :=
  ∃ path, Site p types limit plan ⟨r,⟨path,lp.loop,lp.joins⟩,lp.callers⟩ c

theorem childImage (c : Ctx) (k) : (c.child k).p = c.p := by
  rcases child c k with same|same <;> rw [same] <;> rfl

theorem Site.move (h : Site p types limit plan z c) (same : SameSite c d)
    (reach : Reached (source p types limit) (EntryCaps (source p types limit))
      ⟨y,z.pc.child k,z.callers⟩)
    (id : y.funcId = z.raw.funcId) (next : subtree [k] z.raw.expr = some y.expr) :
    Located p types limit plan y (d.child k) ⟨z.callers,z.pc.loop,z.pc.joins⟩ := by
  obtain ⟨f,found,hit⟩ := h.lookup
  have lookup := subtreeAppend hit next
  have sites : d.plan = plan.filter (·.1 == d.fid) := by rw [same.plan,same.fid,h.sites]
  have fid := same.fid.trans (h.fid.trans id.symm)
  have get : types.get y.funcId = some d.ft := by rw [id,same.ft,h.ft]
  refine ⟨z.pc.path ++ [k],reach,?_,?_,?_,⟨f,id.symm ▸ found,lookup⟩,?_,(childImage d k).trans (same.image.trans h.image)⟩
  · rcases child d k with eq|eq <;> rw [eq] <;> exact fid
  · rcases child d k with eq|eq <;> rw [eq] <;> exact sites
  · unfold Ctx.child
    split
    · rename_i empty
      exact fun ne => False.elim (ne (List.isEmpty_iff.mp empty))
    intro ne
    change d.plan ≠ [] at ne
    change (k::d.path).reverse = z.pc.path ++ [k]
    rw [List.reverse_cons,same.path,h.path (same.plan ▸ ne)]
  · rcases child d k with eq|eq <;> rw [eq] <;> exact get

theorem Located.step {i e choice} (h : Located p types limit plan r c lp)
    (same : SameSite c d) (adv : Advance (source p types limit) r y choice)
    (pc : r.expr = .step i e) (id : y.funcId = r.funcId) (expr : y.expr = e) :
    Located p types limit plan y d.child lp := by
  obtain ⟨path,h⟩ := h
  have go := adv.go
  change RawMachine.transition p types zeroMmio noRawExtern limit choice r = some y at go
  have reach := h.reached.step choice
  simp only [LambekProof.stepErased,adv.live,LambekProof.transitionErased,pc,
    source,go,Option.map_some,Option.getD_some,LambekProof.follow] at reach
  apply h.move same reach id
  change subtree [0] r.expr = _
  rw [pc,expr]
  rfl

theorem Located.branch {q es choice e} (h : Located p types limit plan r c lp)
    (same : SameSite c d) (live : r.status = .running) (pc : r.expr = .branch q es)
    (narrow : RawMachine.narrow p c.ft choice r q = some (k,y))
    (pick : listGet es k = some e) (id : y.funcId = r.funcId) :
    Located p types limit plan {y with expr := e} (d.child k) lp := by
  obtain ⟨path,h⟩ := h
  have ty : types.get r.funcId = some c.ft := h.ft
  have reach := h.reached.step choice
  simp only [LambekProof.stepErased,live,LambekProof.transitionErased,pc,
    source,ty,Option.bind_eq_bind,Option.bind_some,LambekProof.selectArm,List.find?,
    narrow,pick,Option.pure_def,Option.getD_some] at reach
  apply h.move same reach id
  change subtree [k] r.expr = some e
  rw [pc,subtree]
  simp [pick,subtree]

end LambekX86Proof.ValMach
