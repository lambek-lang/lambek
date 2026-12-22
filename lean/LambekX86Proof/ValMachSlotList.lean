import LambekX86Proof.ValMachBatch

/-! A pack is a sequence of physical copies followed by zero padding.
All sources precede the destination interval, so executing the copies in
order implements a simultaneous raw binding. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {x y : Verify.Ctx} {c : Ctx} {xs ds : List Nat}
  {vs : List RawVal} {rs : RegEnv} {d : Nat} {a : RawVal} {v : Values}

inductive Sources (r : RawState) (x : Verify.Ctx) : List VReg → List RawVal → Prop where
  | nil : Sources r x [] []
  | cons {j a w xs vs} : j < x.vs.size → r.regs.find? j = some a →
      mssaBits r.heap a = some w → Sources r x xs vs → Sources r x (j::xs) (a::vs)

theorem Sources.ofValues (env : WordEnv r v) (aliases : Aliases c r)
    (live : ∀ i ∈ xs, i < x.vs.size ∧ c.runtime i = true)
    (get : RawMachine.values r xs = some vs) : Sources r x xs vs := by
  induction xs generalizing vs with
  | nil => cases get; exact .nil
  | cons i xs ih =>
    rw [RawMachine.values,List.mapM_cons] at get
    obtain ⟨a,hit,get⟩ := option_bind_some get
    obtain ⟨tail,rest,out⟩ := option_bind_some get
    cases out
    obtain ⟨lt,rt⟩ := live i (.head _)
    rcases env i a hit with bits|rfl
    · exact .cons lt hit bits (ih (fun j m => live j (.tail _ m)) rest)
    rw [aliases.proof _ hit] at rt
    contradiction

theorem Sources.weaken (h : Sources r x xs vs) (fresh : x.vs.size ≤ d) (le : d < y.vs.size) :
    Sources (RawMachine.put r d a) y xs vs := by
  induction h with
  | nil => exact .nil
  | @cons i b w xs vs lt hit bits _ ih =>
    have below := Nat.lt_of_lt_of_le lt fresh
    refine .cons (Nat.lt_trans below le) ?_ bits ih
    rw [RawMachine.put,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt below),hit]

def packed (c : Ctx) (xs ds : List VReg) :=
  (ds.drop xs.length).foldl (fun u i => u.add (.movImm 0 i)) (c.moves xs ds)

private theorem packedCons (c : Ctx) (j d : VReg) (xs ds : List VReg) :
    packed c (j::xs) (d::ds) = packed (c.add (.movReg (c.reg j) d)) xs ds := by
  have eq : (c.add (.movReg (c.reg j) d)).reg = c.reg := by
    funext i
    rw [Ctx.reg,(stable ..).1]
    rfl
  unfold packed Ctx.moves
  simp only [List.length_cons,List.drop_succ_cons,List.zip_cons_cons,List.foldl_cons,eq]

theorem Batch.pack (src : Sources r x xs vs)
    (names : ds = List.range' x.vs.size ds.length)
    (size : x.vs.size + ds.length ≤ y.vs.size)
    (fits : xs.length ≤ ds.length)
    (bind : RawMachine.bindVals r.regs ds
      (vs ++ List.replicate (ds.length-vs.length) (.word 0)) = some rs) :
    Batch x c r y (packed c xs ds) {r with regs := rs} := by
  induction ds generalizing r x c xs vs with
  | nil =>
    cases src with
    | nil =>
      cases bind
      exact .grow _ _ size
    | cons => cases fits
  | cons d ds ih =>
    rw [List.length_cons,List.range'_succ,List.cons.injEq] at names
    obtain ⟨fresh,ids⟩ := names
    let u := frontier (d+1)
    have sz : u.vs.size = d+1 := frontier_size _
    have lt : d < u.vs.size := by rw [sz]; exact Nat.lt_succ_self _
    have first : x.vs.size ≤ d := Nat.le_of_eq fresh.symm
    rw [List.length_cons] at size
    have more : u.vs.size + ds.length ≤ y.vs.size := by rw [sz,fresh]; omega
    rw [← fresh,← sz] at ids
    cases src with
    | nil =>
      apply (Batch.slot (i := .movImm 0 d) (val := .word 0) first lt (w := 0)
          rfl (.word rfl) (fun _ _ _ _ eq => .literal eq)).trans
      exact ih (r := RawMachine.put r d (.word 0)) .nil ids more (Nat.zero_le _) bind
    | @cons j a w xs vs small hit bits rest =>
      rw [packedCons]
      apply (Batch.slot (i := .movReg (c.reg j) d) first lt bits (.copy hit small)
        (fun _ hv al bd eq => .mov (eq.trans (hv.bits al bd hit bits small).symm))).trans
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append] at bind
      exact ih (rest.weaken first lt) ids more (Nat.le_of_succ_le_succ fits) bind

theorem bindBefore {regs : RegEnv} (bind : RawMachine.bindVals regs ds vs = some rs)
    (free : d ∉ ds) :
    RawMachine.bindVals (regs.insert d a) ds vs = some (rs.insert d a) := by
  induction ds generalizing regs vs with
  | nil => cases vs <;> cases bind; rfl
  | cons i ds ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [List.mem_cons,not_or] at free
      rw [RawMachine.bindVals,SortedMap.insert_insert_comm _ free.1]
      exact ih bind free.2

end LambekX86Proof.ValMach
