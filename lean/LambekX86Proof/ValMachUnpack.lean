import LambekX86Proof.ValMachJump
import LambekX86Proof.ValMachMakePack
import LambekX86Proof.ValMachOpenTypes

/-! Binding payload slots and erased witnesses at a pack opening.
The target takes only the required prefix of a padded payload. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {x y z : Verify.Ctx} {c : Ctx} {xs ds zs : List Nat}
  {vs : List RawVal} {rs ss : RegEnv} {v : Values}

theorem bindLength (run : RawMachine.bindVals rs ds vs = some ss) :
    ds.length = vs.length := by
  induction ds generalizing rs vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons i ds ih =>
    cases vs with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih run)

theorem splitBind {ws : List RawVal} (len : ds.length = vs.length)
    (run : RawMachine.bindVals rs (ds ++ zs) (vs ++ ws) = some ss) :
    ∃ reg, RawMachine.bindVals rs ds vs = some reg ∧ RawMachine.bindVals reg zs ws = some ss := by
  induction ds generalizing rs vs with
  | nil => cases vs <;> cases len; exact ⟨_,rfl,run⟩
  | cons i ds ih =>
    cases vs with
    | nil => contradiction
    | cons a vs => exact ih (rs := rs.insert i a) (Nat.succ.inj len) run

theorem Batch.zeros (names : zs = List.range' x.vs.size zs.length)
    (size : y.vs.size = x.vs.size + zs.length)
    (zero : ∀ i ∈ zs, c.runtime i = false)
    (bind : RawMachine.bindVals r.regs zs (List.replicate zs.length .zeroSlot) = some rs) :
    Batch x c r y c {r with regs := rs} := by
  induction zs generalizing r x with
  | nil =>
    cases bind
    exact .grow _ _ (Nat.le_of_eq size.symm)
  | cons i zs ih =>
    rw [List.length_cons,List.range'_succ,List.cons.injEq] at names
    obtain ⟨fresh,ids⟩ := names
    let u := frontier (i+1)
    have sz : u.vs.size = i+1 := frontier_size _
    have lt : i < u.vs.size := by rw [sz]; exact Nat.lt_succ_self _
    apply (Batch.proof (Nat.le_of_eq fresh.symm) lt (zero i (.head _))).trans
    rw [← fresh,← sz] at ids
    apply ih (r := RawMachine.put r i .zeroSlot) ids _ (fun j m => zero j (.tail _ m)) bind
    rw [size,List.length_cons,sz,fresh]
    omega

private theorem truncateZip (xs ds : List Nat) : (xs.take ds.length).zip ds = xs.zip ds := by
  induction ds generalizing xs with
  | nil => simp
  | cons i ds ih =>
    cases xs with
    | nil => rfl
    | cons j xs => rw [List.length_cons,List.take_succ_cons,List.zip_cons_cons,List.zip_cons_cons,ih]

theorem Batch.unpack (slots : Segment x z ds) (proofs : Segment z y zs)
    (words : WordEnv r v) (aliases : Aliases c r)
    (live : ∀ i ∈ xs, i < x.vs.size ∧ c.runtime i = true)
    (zero : ∀ i ∈ zs, c.runtime i = false)
    (run : RawMachine.unpack r xs ds zs = some out) :
    Batch x c r y (c.moves xs ds) out := by
  obtain ⟨values,read,run⟩ := option_bind_some run
  obtain ⟨regs,set,last⟩ := option_bind_some run
  cases last
  have len := bindLength set
  rw [List.length_append,List.length_append,List.length_replicate] at len
  have n := Nat.add_right_cancel len
  obtain ⟨mid,bind,tail⟩ := splitBind n set
  have src := Sources.ofValues (x := x) words aliases
    (fun i m => live i (List.mem_of_mem_take m)) (xs := xs.take ds.length) read
  have first : Batch x c r z (packed c (xs.take ds.length) ds) {r with regs := mid} := by
    refine .pack src slots.names (Nat.le_of_eq slots.size.symm) ?_ ?_
    · rw [List.length_take]; exact Nat.min_le_left ..
    rw [n,Nat.sub_self,List.replicate_zero,List.append_nil]
    exact bind
  have count : (xs.take ds.length).length = ds.length := by
    exact (mappedLength (as := xs.take ds.length) read).trans n.symm
  have same : packed c (xs.take ds.length) ds = c.moves xs ds := by
    unfold packed Ctx.moves
    rw [count,List.drop_length,truncateZip]
    rfl
  rw [same] at first
  apply first.trans
  refine Batch.zeros proofs.names proofs.size ?_ tail
  intro i m
  rw [Ctx.runtime,first.same.ft]
  exact zero i m

end LambekX86Proof.ValMach
