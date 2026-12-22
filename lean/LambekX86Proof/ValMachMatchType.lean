import LambekX86Proof.ValMachFieldTypes

/-! Inverting the two owner cases of an inline discriminant test. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekSpec.Verify
open LambekSpec.SoundnessBranch.Match (ports Dest)

variable {p : Prog} {r : RawState} {c : LambekBackend.ValMach.Ctx}
  {env : Env} {x y : Ctx} {f : Func} {es : List Expr} {arms : List Arm}
  {tid ptr one cap l o i : Nat} {ss : MatchArmSpecs}

def poolArms (env : Env) (ps : List PoolRef) (owner : Owner PoolRef) (lo : PosExpr)
    (pair : List (Nat × Nat) × ArmLayout) : Option Arm := do
  let (ds,b) := pair
  guard (ds.length == b.fields.length)
  let rows ← (ds.zip b.fields).mapM (ports env ps owner lo)
  return {vs := rows.flatten}

theorem matchType (ok : narrow env x i (.brMatch tid ptr one cap ss) = some (y,arms)) :
    Frame x y ∧ ∃ ps owner lo hi cl, address env x ptr one = some ⟨.data tid ps,owner,lo,hi⟩ ∧
      env.layouts.get tid = some cl ∧ cl.disc ≠ .unit ∧
      ∀ ds, ss = .pool ds → (ds.zip cl.arms).mapM (poolArms env ps owner lo) = some arms := by
  obtain ⟨_,adr,run⟩ := option_bind_some ok
  split at run <;> try contradiction
  rename_i id ps owner lo hi
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,after⟩ := option_bind_some run
  obtain ⟨eq,nu⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  cases eq_of_beq eq
  have non : cl.disc ≠ .unit := fun e => by rw [e] at nu; cases nu
  cases owner <;> cases ss <;> dsimp only at after <;> try contradiction
  · obtain ⟨v,_,rest⟩ := option_bind_some after
    cases v <;> try cases rest
    obtain ⟨_,take,run⟩ := option_bind_some rest
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    exact ⟨.use take,_,_,_,_,_,adr,get,non,by intros; contradiction⟩
  obtain ⟨_,_,run⟩ := option_bind_some after
  obtain ⟨_,map,eq⟩ := option_bind_some run
  cases eq
  refine ⟨.refl _,_,_,_,_,_,adr,get,non,?_⟩
  intro ds eq
  cases eq
  exact map

theorem poolFull {ps owner lo} {ds : List (List (Nat × Nat) × ArmLayout)}
    (ok : ds.mapM (poolArms env ps owner lo) = some arms) :
    ∀ a ∈ arms, a.shared = false := by
  induction ds generalizing arms with
  | nil => cases ok; simp
  | cons pair ds ih =>
    rw [mapM_cons] at ok
    obtain ⟨_,head,ok⟩ := option_bind_some ok
    obtain ⟨_,tail,ok⟩ := option_bind_some ok
    cases ok
    obtain ⟨_,_,head⟩ := option_bind_some head
    obtain ⟨_,_,head⟩ := option_bind_some head
    cases head
    intro a mem
    rcases List.mem_cons.mp mem with rfl|m
    · rfl
    exact ih tail a m

theorem Typed.matchBlock (ty : Typed p r c env f x)
    (pc : r.expr = .branch (.brMatch tid ptr one cap ss) es)
    (raw : r.regs.find? ptr = some (.ptr l o))
    {cl} (layout : p.schema.lookup? tid = some cl) :
    ∃ b, r.heap.getBlock l = some b ∧ o + cl.byteSize ≤ b.size := by
  obtain ⟨_,ok⟩ := ty.checked
  rw [pc,verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some ok
  obtain ⟨_,_,_,_,_,_,addr,get,_⟩ := matchType nar
  have found := get
  rw [index_layouts ty.index,layout] at found
  cases found
  obtain ⟨hv,_,size,hw⟩ := SoundnessMemPack.addressInv addr
  rw [Env.sizeOfElem,get] at size
  cases size
  obtain ⟨_,_,inst,sat⟩ := ty.sat
  obtain ⟨_,hit,ptrSat⟩ := sat _ _ hv
  rw [raw] at hit
  cases hit
  obtain ⟨block,stop,_,_,read,_,start,last,_,limit,_⟩ := ptrSat
  obtain ⟨a,_,oneSat⟩ := sat _ _ hw
  cases a <;> try contradiction
  obtain ⟨_,beginEq,endEq,_,_⟩ := oneSat
  rw [start] at beginEq
  cases beginEq
  rw [last,Nat.mul_one] at endEq
  cases endEq
  exact ⟨_,read,by omega⟩

end LambekX86Proof.ValMach
