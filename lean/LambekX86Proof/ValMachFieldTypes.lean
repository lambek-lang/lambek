import LambekX86Proof.ValMachPackTypes
import LambekX86Proof.ValMachTransfer

/-! Field offsets are within the source block even for a field that
will be used only as a pointer, with no subsequent dereference. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekSpec.SoundnessMemPack (projectInv fieldGeometry addressInv bindTwo)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {c : LambekBackend.ValMach.Ctx}
  {env : Env} {x y : Ctx} {f : Func} {e : Expr}
  {d u k i j ptr one l o : Nat}

theorem Safe.schema (h : Safe p types r) (idx : index p = some env) :
    schemaOK env = true := by
  obtain ⟨_,_,_,_,_,wf⟩ := h
  have ok := wf.verified
  rw [verifyProg,idx] at ok
  dsimp only at ok
  cases sc : schemaOK env <;> first | rfl | rw [sc] at ok; cases ok

theorem fieldTypes (ok : memory env x (.ptrField d u k i j ptr one) = some y) :
    Segment x y [d,u] ∧ ptr < x.vs.size ∧ ∃ n lo hi, y.val u = some (.isOne n lo hi) := by
  obtain ⟨_,project,bind⟩ := option_bind_some ok
  obtain ⟨_,_,_,_,_,_,_,addr,_,_,_,_,vals⟩ := projectInv project
  have hit := (addressInv addr).1
  obtain ⟨_,_,out⟩ := option_bind_some vals
  cases out
  obtain ⟨_,_,last,_⟩ := bindTwo bind
  exact ⟨Segment.bind bind,valBound hit,_,_,_,Ctx.bindV_val_same last⟩

theorem Typed.field (ty : Typed p r c env f x) (sc : schemaOK env = true)
    (pc : r.expr = .step (.mem (.ptrField d u k i j ptr one)) e)
    (raw : r.regs.find? ptr = some (.ptr l o))
    {cl arm fld} (layout : p.schema.lookup? k = some cl) (atArm : listGet cl.arms i = some arm)
    (atField : listGet arm.fields j = some fld) :
    ∃ b, r.heap.getBlock l = some b ∧ o+fld.off ≤ b.size := by
  obtain ⟨_,ok⟩ := ty.checked
  rw [pc,verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  rw [Verify.step,memory] at act
  obtain ⟨_,project,_⟩ := option_bind_some act
  obtain ⟨ps,owner,lo,hi,_,_,_,addr,get,_,_,_,_⟩ := projectInv project
  have found := get
  rw [index_layouts ty.index,layout] at found
  cases found
  obtain ⟨n,_,_,le⟩ := fieldGeometry (layout_arm (Static.layout_of_get ty.index sc get) atArm).1 atField
  obtain ⟨hv,_,size,hw⟩ := addressInv addr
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
