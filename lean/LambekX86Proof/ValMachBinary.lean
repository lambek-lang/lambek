import LambekX86Proof.ValMachPrefix

/-! Binding rules for a binary scalar refinement. The successful arm
reserves one name. Its representation is determined by the operand type. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

inductive Refine : NarrowCond → VReg → VReg → Prop where
  | nz {j d} : Refine (.brNz j d) j d
  | lt {j n d} : Refine (.brLt j n d) j d
  | le {j n d} : Refine (.brLe j n d) j d

open Verify
variable {env : Env} {x y : Ctx} {j d n : Nat} {q : NarrowCond} {arms : List Arm}
  {p : Prog} {types : RawProgTypes} {r : RawState} {c : LambekBackend.ValMach.Ctx}

def keeps (q : NarrowCond) (ty : V) : Bool :=
  match q,ty with
  | .brNz .., .len .. => false
  | _,_ => true

def specs (d : VReg) (v : V) : List Arm := [{vs := [(d,v)]},{}]

theorem Refine.binders (shape : Refine q j d) (ok : narrow env x n q = some (y,arms)) :
    ∃ src dst, x = y ∧ x.val j = some src ∧ arms = specs d dst ∧
      (!dst.isZeroSlot) = keeps q src := by
  cases shape with
  | nz =>
    rw [narrow] at ok
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    · obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok
      exact ⟨_,.nz,rfl,get,rfl,rfl⟩
    · rename_i s lo hi
      cases ok
      exact ⟨_,.ltPos lo hi,rfl,get,rfl,rfl⟩
  | lt | le =>
    rw [narrow] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    rename_i s lo hi _
    obtain ⟨_,test,ok⟩ := option_bind_some ok
    cases ok
    first
    | exact ⟨env.word,.idx s lo hi,rfl,of_decide_eq_true (guarded test),rfl,rfl⟩
    | exact ⟨env.word,.cut s lo hi,rfl,of_decide_eq_true (guarded test),rfl,rfl⟩

theorem specsReserve {dst} (fold : (specs d dst).foldlM reserve x = some y) :
    d = x.vs.size ∧ y.vs.size = d+1 := by
  rw [specs,List.foldlM_cons] at fold
  obtain ⟨_,one,fold⟩ := option_bind_some fold
  rw [List.foldlM_cons] at fold
  obtain ⟨_,two,fold⟩ := option_bind_some fold
  cases fold
  have a := (reserve_inv one).2.2.2
  have b := (reserve_inv two).2.2.2
  rcases a with ⟨h,_⟩|⟨_,size,_⟩
  · contradiction
  rcases b with ⟨h,_⟩|⟨_,size',_⟩
  · contradiction
  rw [reserve] at one
  dsimp only [Bool.false_eq_true,↓reduceIte] at one
  obtain ⟨_,_,one⟩ := option_bind_some one
  obtain ⟨_,vs,_⟩ := option_bind_some one
  rw [List.foldlM_cons] at vs
  obtain ⟨_,act,_⟩ := option_bind_some vs
  obtain ⟨_,test,_⟩ := option_bind_some act
  have eq : x.vs.size = d := beq_iff_eq.mp (guarded test)
  rw [size',size,eq]
  exact ⟨rfl,rfl⟩

private theorem specsType {dst} (lt : d < x.vs.size)
    (act : activate x {vs := [(d,dst)]} = some y) : y.val d = some dst := by
  obtain ⟨z,_,moves,vs,_⟩ := activate_inv act
  have same : x.vs = z.vs := by
    change some {x with names := z.names, stackPos := [] ++ x.stackPos, undo := []} = some z at moves
    have replaced := congrArg Ctx.vs (Option.some.inj moves)
    exact replaced
  rw [Ctx.val,vs,List.foldl_cons,List.foldl_nil,installPort,← same]
  simp [Array.getD,lt]

theorem Refine.runtime {es} (shape : Refine q j d) (safe : Safe p types r)
    (table : types.get r.funcId = some c.ft) (run : r.status = .running)
    (pc : r.expr = .branch q es) :
    ∃ src, c.ft.valTy j = some src ∧ c.runtime d = keeps q src := by
  obtain ⟨_,_,_,typed⟩ := safe.typed run table
  obtain ⟨ft,eq,trace⟩ := typed.trace
  rw [pc] at trace
  obtain ⟨_,_,_,test,_,fold,_,traces⟩ := trace.branch_inv
  obtain ⟨src,dst,rfl,hit,rfl,rt⟩ := shape.binders test
  obtain ⟨_,size⟩ := specsReserve fold
  cases traces with
  | cons _ act body _ _ =>
    have get := body.agrees.values _ _ (specsType (by rw [size]; exact Nat.lt_succ_self _) act)
    refine ⟨_,typed.values _ _ hit,?_⟩
    rw [LambekBackend.ValMach.Ctx.runtime,← eq,FuncTypes.toRaw_valTy,get]
    exact rt

end LambekX86Proof.ValMach
