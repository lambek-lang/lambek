import LambekX86Proof.ValMachHeader

/-! Single-entry loops become ordinary pending moves. The equality of
the two projected vectors justifies all moves at once, before scheduling. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {c t : Ctx} {r out : RawState} {x y : Verify.Ctx} {ps : ValPorts} {vs : List RawVal}
  {v : Values} {xs ds : List Nat} {s m : MSSAState} {a : MSSAMachine}

theorem Parameters.scoped (params : Parameters c x ps y)
    (heap : out.heap = r.heap)
    (bound : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some out.regs)
    (hv : Scoped out y v) : Scoped r x v := by
  have keep := params.keep bound rfl (by rw [heap]; exact .refl _)
  intro i lt w hit
  rw [← heap]
  apply hv i (Nat.lt_of_lt_of_le lt keep.grows)
  rw [keep.regs i lt,hit]

theorem Parameters.project (params : Parameters c x ps y)
    (heap : out.heap = r.heap)
    (bound : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some out.regs)
    (fit : Fits ps vs) (hv : Scoped out y v) :
    (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some (((ports ps).map Prod.fst).map v) := by
  induction ps generalizing r x vs with
  | nil => cases vs <;> first | contradiction | rfl
  | cons p ps ih =>
    obtain ⟨j,ty⟩ := p
    obtain ⟨i,b,_,right,fold,all⟩ := params
    rw [List.foldlM_cons] at fold
    obtain ⟨x',put,fold⟩ := option_bind_some fold
    have tail : Parameters c x' ps y := ⟨_,_,rfl,right,fold,fun i t m => all i t (.tail _ m)⟩
    cases vs with
    | nil => contradiction
    | cons val vs =>
      obtain ⟨head,more⟩ := fit
      have headVal := tail.scoped (r := RawMachine.put r j val) (vs := vs) heap bound hv
      have rest := ih (r := RawMachine.put r j val) tail heap bound more
      change (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = _ at rest
      change (if ty.isZeroSlot then _ else _) at head
      by_cases zero : ty.isZeroSlot = true
      · rw [ite_eq_left zero] at head
        subst val
        rw [List.filter_cons_of_neg (by decide)]
        simpa [ports,zero] using rest
      rw [ite_eq_right zero] at head
      have lt : j < x'.vs.size := by
        rw [show j = i.vs.size from (Verify.Ctx.bindV_inv put).1,Verify.Ctx.bindV_size put]; exact Nat.lt_succ_self _
      have value : mssaBits r.heap val = some (v j) :=
        (headVal j lt val (SortedMap.find?_insert_same ..)).resolve_right head
      rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr head),List.mapM_cons,rest,value]
      simp [ports,zero]

theorem Scoped.represents (hv : Scoped r x v) (al : Aliases c r) (bd : Bound c x)
    (live : LiveArgs c r xs) (below : ∀ i ∈ xs, i < x.vs.size) : Represents c v r xs := by
  intro j mem b get
  rcases hv j (below j mem) b get with bits|rfl
  · have nz : b ≠ .zeroSlot := by intro eq; rw [eq] at bits; cases bits
    simp [LambekX86Proof.ValMach.represents,live j mem _ get nz,bits,
      hv.bits al bd get bits (below j mem)]
  simp [LambekX86Proof.ValMach.represents,al.proof j get]

def copies (c t : Ctx) (xs ds : List Nat) :=
  (xs.zip ds).foldl (fun u p => u.add (.movReg (c.reg p.1) p.2)) t

theorem Block.moves (h : Block (model a v) v (Within s) ⟨s,0⟩ (finish m t) t)
    (eq : (xs.map c.reg).map v = ds.map v) :
    Block (model a v) v (Within s) ⟨s,0⟩ (finish m (copies c t xs ds)) (copies c t xs ds) := by
  induction xs generalizing ds t with
  | nil => exact h
  | cons i xs ih =>
    cases ds with
    | nil => contradiction
    | cons j ds =>
      have hit := List.cons.inj eq
      exact ih (h.add (Arithmetic.mov hit.1.symm).obligation) hit.2

theorem Tracks.moves (h : Tracks t v r) (facts : Facts t v)
    (eq : (xs.map c.reg).map v = ds.map v) :
    Tracks (copies c t xs ds) v r := by
  induction xs generalizing ds t with
  | nil => exact h
  | cons i xs ih =>
    cases ds with
    | nil => contradiction
    | cons j ds =>
      have hit := List.cons.inj eq
      have op := Arithmetic.mov (v := v) (d := j) (x := c.reg i) hit.1.symm
      exact ih (h.regular facts op.equation op.regular (by intro _ _ _ _ he; cases he)) (facts.add op.fact op.equation) hit.2

theorem moveStable (c t : Ctx) (xs ds : List Nat) :
    let d := copies c t xs ds
    SameSite t d ∧ d.aliases = t.aliases ∧ d.ready = t.ready := by
  induction xs generalizing ds t with
  | nil => exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  | cons i xs ih =>
    cases ds with
    | nil => exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    | cons j ds =>
      let op := MSSAInstr.movReg (c.reg i) j
      obtain ⟨site,al,ready⟩ := ih (t.add op) ds
      obtain ⟨alias,_,regs,_⟩ := stable t op
      have same := sameAdd t op
      exact ⟨⟨site.ft.trans same.ft,site.fid.trans same.fid,site.path.trans same.path,
        site.plan.trans same.plan,site.image.trans same.image⟩,al.trans alias,ready.trans regs⟩

theorem moveFrames (c t : Ctx) (xs ds : List Nat) :
    (copies c t xs ds).frames = t.frames := by
  induction xs generalizing ds t with
  | nil => rfl
  | cons i xs ih =>
    cases ds with
    | nil => rfl
    | cons j ds => exact (ih (t.add (.movReg (c.reg i) j)) ds).trans (addFrames ..)

theorem moveMarks (c t : Ctx) (xs ds : List Nat) :
    marks (copies c t xs ds) = marks t := by
  induction xs generalizing ds t with
  | nil => rfl
  | cons i xs ih =>
    cases ds with
    | nil => rfl
    | cons j ds => exact (ih (t.add (.movReg (c.reg i) j)) ds).trans (addTag ..)

end LambekX86Proof.ValMach
