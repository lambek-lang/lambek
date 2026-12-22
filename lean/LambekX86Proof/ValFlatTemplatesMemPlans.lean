import LambekX86Proof.ValFlatTemplatesMemSchedule

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


/- Expose the three compiler accumulators at the boundary of the
parallel copy. The factorization lemmas below check them against Lower. -/
open NativeLower in
def receivePlan (c : Ctx) (ds : List Nat) (slots : List CallSlot) (base : Base) : NativeLower.Result (NativeLower.Code × Moves × NativeLower.Code) := do
  let mut before := #[]
  let mut moves := []
  let mut after := #[]
  for d in ds, s in slots do
    match s, c.h[d]?.join with
    | .reg r cl,some (.reg z) => moves := (r,z,cl.width)::moves
    | .reg r _,_ => before := before.push (← NativeLower.saveCode c d r)
    | .mem n cl,some (.reg z) => after := after.push (← NativeLower.memory false z base n (wordW c.arch) (vecWidth cl))
    | .mem n cl,some (.spill k ..) =>
      before := before.push (← copyValue c base n .sp (← c.spill k) cl)
    | _,_ => throw "invalid incoming slot"
  return (before.toList.flatten,moves,after.toList.flatten)

open NativeLower in
def sendPlan (c : Ctx) (xs : List Nat) (slots : List CallSlot) (base : Base) : NativeLower.Result (NativeLower.Code × Moves × NativeLower.Code) := do
  let mut pre := #[]
  let mut before := #[]
  let mut moves := []
  let mut after := #[]
  let mut pos := c.fr.stage
  for x in xs, s in slots do
    match s, regAt c.h x with
    | .reg d cl,some r => moves := (r,d,cl.width)::moves
    | .mem n cl,some r => before := before.push (← NativeLower.memory true r base n (wordW c.arch) (vecWidth cl))
    | _,none =>
      if stages c.h x then
        pre := pre.push (← NativeLower.toMem c x .sp pos s.cls)
        match s with
        | .reg d cl => after := after.push (← NativeLower.memory false d .sp pos (wordW c.arch) (vecWidth cl))
        | .mem n cl => before := before.push (← copyValue c .sp pos base n cl)
        pos := pos + s.cls.abiBytes c.arch.wordWidth
      else
        match s with
        | .reg d _ => after := after.push (← NativeLower.reloadCode c x d)
        | .mem n cl => before := before.push (← NativeLower.toMem c x base n cl)
  return (pre.toList.flatten ++ before.toList.flatten,moves,after.toList.flatten)

open NativeLower in
def edgePlan (c : Ctx) (xs : List Nat) (slots : List CallSlot) : NativeLower.Result (List (Nat × Nat × VClass) × List HomeMove × NativeLower.Code) := do
  let mut pre := #[]
  let mut moves := []
  let mut after := #[]
  let mut pos := 0
  for x in xs, slot in slots do
    let d := match slot with
      | .reg r _ => HomeSlot.reg r
      | .mem n _ => .mem n
    let cl := slot.cls
    match c.h[x]?.join with
    | some (.reg r) => moves := (.reg r,d,cl)::moves
    | some (.spill k ..) => moves := (.mem (← c.spill k),d,cl)::moves
    | some (.remat q) =>
      if q.bases.isEmpty then
        match slot with
        | .reg r _ => after := after.push (← NativeLower.reloadCode c x r)
        | .mem n _ => after := after.push (← NativeLower.toMem c x .sp n cl)
      else
        pre := pre.push (x,pos,cl)
        moves := (.capture pos,d,cl)::moves
        pos := pos + (cl.abiBytes c.arch.wordWidth)
    | none => throw s!"unallocated edge source {x}"
  return (pre.toList,moves.reverse,after.toList.flatten)

variable {c : NativeLower.Ctx} {vs : List Nat} {slots : List CallSlot}
  {b : NativeLower.Base} {xs : NativeLower.Code}

theorem receiveParts (lower : NativeLower.receive c vs slots b = .ok xs) :
    ∃ before moves after code, receivePlan c vs slots b = .ok (before,moves,after) ∧
      NativeLower.shuffle c.arch c.fr.vecTemp moves = .ok code ∧ xs = before ++ code ++ after := by
  rw [NativeLower.receive] at lower
  dsimp only at lower
  have parts := bindOk lower
  obtain ⟨acc,scan,rest⟩ := parts
  obtain ⟨code,shuf,done⟩ := bindOk rest
  cases done
  refine ⟨_,_,_,code,?_,shuf,rfl⟩
  rw [receivePlan]; dsimp only; erw [scan]; rfl

theorem sendParts (lower : NativeLower.sendValues c vs slots b false = .ok xs) :
    ∃ before moves after code, sendPlan c vs slots b = .ok (before,moves,after) ∧
      NativeLower.shuffle c.arch c.fr.vecTemp moves = .ok code ∧ xs = before ++ code ++ after := by
  rw [NativeLower.sendValues,ite_eq_right (by decide : ¬ false = true)] at lower
  dsimp only at lower
  have parts := bindOk lower
  obtain ⟨acc,scan,rest⟩ := parts
  obtain ⟨code,shuf,done⟩ := bindOk rest
  cases done
  refine ⟨_,_,_,code,?_,shuf,rfl⟩
  rw [sendPlan]; dsimp only; erw [scan]; rfl

def capture (c : NativeLower.Ctx) (ms : List NativeLower.HomeMove)
    (arg : Nat × Nat × VClass) : NativeLower.Result NativeLower.Code :=
  let (x,n,cl) := arg
  NativeLower.toMem c x .sp (captureStart c ms + n) cl

theorem edgeParts (lower : NativeLower.sendEdge c vs slots = .ok xs) :
    ∃ pre ms after save code, edgePlan c vs slots = .ok (pre,ms,after) ∧
      NativeLower.concat pre (capture c ms) = .ok save ∧
      NativeLower.concat (NativeLower.scheduleHomes ms)
        (NativeLower.emitHome c (captureStart c ms)) = .ok code ∧
      xs = save ++ code ++ after := by
  rw [NativeLower.sendEdge] at lower
  dsimp only at lower
  have parts := bindOk lower
  obtain ⟨acc,scan,rest⟩ := parts
  obtain ⟨save,first,tail⟩ := bindOk rest
  obtain ⟨code,sched,done⟩ := bindOk tail
  cases done
  refine ⟨acc.1.toList,acc.2.1.reverse,_,save,code,?_,first,sched,rfl⟩
  rw [edgePlan]; dsimp only; erw [scan]; rfl

end LambekX86Proof.Flat.Mem
