import LambekX86Proof.ValMachStore

/-! The address source and the input values are unchanged by a store.
In particular, stores to adjacent slots may alias the pointer's origin. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend RawMachine
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {c t : Ctx} {x : Verify.Ctx} {p k l o i : Nat}
  {ds : List Nat} {ws : List IntWidth} {vs : List RawVal} {g : RawHeap}

def stores (c : Ctx) (p i : Nat) (ds : List Nat) (ws : List IntWidth) :=
  ((ds.zip ws).zipIdx i).foldl (fun u ((j,w),idx) =>
    u.add (.store w (c.addr p (8*idx)) (c.reg j) (c.info p (8*idx)))) c

theorem storesCons (c p i j w ds ws) :
    stores c p i (j::ds) (w::ws) = stores (storeAt c p (8*i) j w) p (i+1) ds ws := by
  rw [stores,List.zip_cons_cons,List.zipIdx_cons,List.foldl_cons,stores]
  unfold storeAt
  have eq : ∀ a b, (c.add (.store w (c.addr p (8*i)) (c.reg j) (c.info p (8*i)))).addr a b =
      c.addr a b := by
    intro a b
    unfold Ctx.add
    dsimp only [MSSAInstr.defs]
    split <;> rfl
  have info : ∀ a b, (c.add (.store w (c.addr p (8*i)) (c.reg j) (c.info p (8*i)))).info a b =
      c.info a b := by
    intro a b
    unfold Ctx.add
    dsimp only [MSSAInstr.defs]
    split <;> rfl
  simp only [eq,info]
  simp only [Ctx.reg,(stable ..).1]

theorem Base.stores (b : Base r x c p l o)
    (rs : WordWrites r.heap l (o+8*i) ws vs g)
    (live : ∀ j ∈ ds, j < x.vs.size) (get : RawMachine.values r ds = some vs) :
    Stores r x c (ValMach.stores c p i ds ws) g := by
  induction ds generalizing r c i vs ws with
  | nil => cases get; cases rs
  | cons j ds ih =>
    rw [RawMachine.values,List.mapM_cons] at get
    obtain ⟨_,hit,get⟩ := option_bind_some get
    obtain ⟨_,tail,eq⟩ := option_bind_some get
    cases eq
    cases rs with
    | last bits put =>
      rw [storesCons,ValMach.stores,List.zip_nil_right]
      exact (b.store (live _ (.head _)) hit bits put).1
    | @cons _ _ _ _ _ _ _ f _ bits put rest =>
      rw [storesCons]
      obtain ⟨first,next⟩ := b.store (live _ (.head _)) hit bits put
      apply first.trans
      rw [show o+8*i+8 = o+8*(i+1) by omega] at rest
      exact ih next rest (fun j m => live j (.tail _ m)) tail

theorem writeTransfer (live : p < x.vs.size)
    (wf : r.heap.wellFormed .w64 = true)
    (names : ∀ j ∈ ds, j < x.vs.size)
    (act : access .w64 c.ft r p ds true = some out)
    (ok : c.transfer true p k ds = some t) :
    out = {r with heap := out.heap} ∧ Stores r x c t out.heap := by
  obtain ⟨ty,table,act⟩ := option_bind_some act
  cases ty <;> try contradiction
  case ptr ty a lo hi =>
    rw [Ctx.transfer,table] at ok
    dsimp only [Option.bind_eq_bind,Option.bind_some] at ok act
    obtain ⟨⟨l,o⟩,ptr,act⟩ := option_bind_some act
    have base : Base r x c p l o := by
      obtain ⟨val,get,eq⟩ := option_bind_some ptr
      cases val <;> cases eq
      exact ⟨live,get,wf⟩
    obtain ⟨vs,vals,act⟩ := option_bind_some act
    obtain ⟨bs,enc,act⟩ := option_bind_some act
    obtain ⟨_,guard,act⟩ := option_bind_some act
    obtain ⟨_,put,eq⟩ := option_bind_some act
    cases eq
    refine ⟨rfl,?_⟩
    cases ty with
    | data => contradiction
    | bits rep _ =>
      cases rep with
      | vec | float => contradiction
      | int w =>
        obtain ⟨_,_,eq⟩ := option_bind_some ok
        cases eq
        apply base.stores (i := 0) (ws := [w]) _ names vals
        cases vs with
        | nil => cases enc
        | cons a vs =>
          cases a <;> cases vs <;> cases enc
          exact .last rfl put
    | pack _ _ reps =>
      obtain ⟨_,_,eq⟩ := option_bind_some ok
      cases eq
      exact base.stores (i := 0) (ws := List.replicate reps.length .u64)
        (writeSlots enc (guarded guard) put) names vals

end LambekX86Proof.ValMach
