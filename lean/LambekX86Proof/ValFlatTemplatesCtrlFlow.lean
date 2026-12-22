import LambekX86Proof.ValFlatTemplatesLayout

namespace LambekX86Proof.Flat
open LambekBackend NativeLower LambekSpec

namespace Flow

abbrev Links := Verify.Table BlockId

/-! Give the four private helpers of forwardJumps typed local names.
Each body is just the original constant, checked by definitional equality. -/
open Lean Elab Tactic in
def follow : Links → Nat → BlockId → BlockId := by
  run_tac closeMainGoal `follow (mkConst (mkPrivateNameCore
    `LambekBackend.Native.Lower `LambekBackend.NativeLower.follow))

open Lean Elab Tactic in
def localJump : FuncId → NativeInstr → Option BlockId := by
  run_tac closeMainGoal `localJump (mkConst (mkPrivateNameCore
    `LambekBackend.Native.Lower `LambekBackend.NativeLower.localJump))

open Lean Elab Tactic in
def redirect : FuncId → Links → Nat → NativeInstr → NativeInstr := by
  run_tac closeMainGoal `redirect (mkConst (mkPrivateNameCore
    `LambekBackend.Native.Lower `LambekBackend.NativeLower.redirect))

open Lean Elab Tactic in
def fallthrough : FuncId → BlockId → Code → Code := by
  run_tac closeMainGoal `fallthrough (mkConst (mkPrivateNameCore
    `LambekBackend.Native.Lower `LambekBackend.NativeLower.fallthrough))

theorem follow_succ (t : Links) (n k : Nat) :
    follow t (n+1) k = match t.get k with
      | none => k
      | some j => follow t n j := by rfl

def link (fn : FuncId) (fuel : Nat) (b : NativeBlock) (t : Links) :=
  match b.code with
  | [i] =>
    match localJump fn i with
    | some k =>
      let dst := follow t fuel k
      if b.id == 0 || dst == b.id then t else t.put b.id dst
    | none => t
  | _ => t

def links (fn : FuncId) (bs : List NativeBlock) :=
  bs.foldr (link fn bs.length) (Verify.Table.nil : Links)

def emit (fn : FuncId) (t : Links) (fuel : Nat) (b : NativeBlock)
    (out : List NativeBlock) :=
  if (t.get b.id).isSome then out else
  let code := b.code.map (redirect fn t fuel)
  let code := match out.head? with
    | some next => fallthrough fn next.id code
    | none => code
  { b with code } :: out

theorem replay (fn : FuncId) (bs : List NativeBlock) :
    forwardJumps fn bs = bs.foldr (emit fn (links fn bs) bs.length) [] := by rfl

variable {fn : FuncId} {bs : List NativeBlock} {t : Links} {n fuel k j : Nat}

theorem follow_stop (h : t.get k = none) (n) : follow t n k = k := by
  cases n with
  | zero => rfl
  | succ => rw [follow_succ,h]

private theorem extend (endAt : t.get j = none) (ne : j ≠ k)
    (x : Nat) (stop : t.get (follow t n x) = none) :
    (t.put k j).get (follow (t.put k j) (n+1) x) = none := by
  induction n generalizing x with
  | _ =>
    by_cases same : x = k
    · subst x
      have h := (Verify.Table.get_put_ne t j ne).trans endAt
      rw [follow_succ, Verify.Table.get_put_same]
      exact (congrArg (t.put k j).get (follow_stop h _)).trans h
    rw [follow_succ, Verify.Table.get_put_ne t j same]
    cases edge : t.get x with
    | none => exact (Verify.Table.get_put_ne t j same).trans edge
    | some y =>
      first
      | change t.get x = none at stop; rw [edge] at stop; contradiction
      | rw [follow_succ,edge] at stop; rename_i ih; exact ih y stop

/-- A path in the input CFG, with every skipped block a singleton jump. -/
inductive Chain (fn : FuncId) (bs : List NativeBlock) : BlockId → BlockId → Prop
  | refl (k : Nat) : Chain fn bs k k
  | step {k j z : Nat} {i : NativeInstr} (mem : NativeBlock.mk k [i] ∈ bs) (edge : localJump fn i = some j)
      (tail : Chain fn bs j z) : Chain fn bs k z

theorem Chain.trans {z} (a : Chain fn bs k j) (b : Chain fn bs j z) : Chain fn bs k z := by
  induction a with
  | refl => exact b
  | step h e _ ih => exact .step h e (ih b)

private theorem follows (edges : ∀ x y, t.get x = some y → Chain fn bs x y) (n k) :
    Chain fn bs k (follow t n k) := by
  induction n generalizing k with
  | zero => exact .refl k
  | succ n ih =>
    rw [follow_succ]
    cases h : t.get k with
    | none => exact .refl k
    | some j => exact (edges _ _ h).trans (ih _)

private theorem invariant {xs : List NativeBlock} (sub : xs ⊆ bs) (size : xs.length ≤ fuel) :
    let u := xs.foldr (link fn fuel) (Verify.Table.nil : Links)
    (∀ x y, u.get x = some y → Chain fn bs x y) ∧
    ∀ n, xs.length ≤ n → ∀ x, u.get (follow u n x) = none := by
  induction xs with
  | nil =>
    have empty (x : Nat) : (Verify.Table.nil : Links).get x = none := by
      unfold Verify.Table.get
      cases (x+1).log2 <;> rfl
    exact ⟨fun x _ h => by rw [List.foldr_nil, empty x] at h; contradiction, fun _ _ _ => empty _⟩
  | cons b xs ih =>
    rw [List.length_cons] at size
    let u := xs.foldr (link fn fuel) (Verify.Table.nil : Links)
    obtain ⟨edges,stop⟩ := ih (fun _ h => sub (.tail _ h)) (by omega)
    rw [List.foldr_cons,List.length_cons]
    have unchanged : (∀ x y, u.get x = some y → Chain fn bs x y) ∧
        ∀ n, xs.length + 1 ≤ n → ∀ x, u.get (follow u n x) = none :=
      ⟨edges,fun n h => stop n (by omega)⟩
    unfold link
    split
    · split
      · rename_i i code _ z jump
        dsimp only
        split
        · exact unchanged
        · rename_i no
          have ne : follow u fuel z ≠ b.id := by
            intro eq
            exact no (Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr eq)))
          constructor
          · intro x y h
            by_cases hx : x = b.id
            · subst x
              rw [Verify.Table.get_put_same] at h
              cases h
              exact .step (by rw [← code]; exact sub (.head _)) jump (follows edges _ _)
            · rw [Verify.Table.get_put_ne _ _ hx] at h
              exact edges x y h
          · rintro (_|n) hn x
            · omega
            exact extend (stop fuel (by omega) z) ne x (stop n (by omega) x)
      · exact unchanged
    · exact unchanged

theorem normal (fn : FuncId) (bs : List NativeBlock) (k) :
    let t := links fn bs
    Chain fn bs k (follow t bs.length k) ∧ t.get (follow t bs.length k) = none := by
  obtain ⟨edges,stop⟩ := invariant (fn := fn) (List.Subset.refl bs) (Nat.le_refl _)
  exact ⟨follows edges _ _, stop _ (Nat.le_refl _) k⟩

theorem retained (mem : k ∈ bs.map NativeBlock.id) (stop : t.get k = none) :
    k ∈ (bs.foldr (emit fn t fuel) []).map NativeBlock.id := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.foldr_cons,emit]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [stop]; exact .head _
    · split
      · exact ih later
      · exact .tail _ (ih later)

theorem jump_to (fn t n k) :
    redirect fn t n (.x (.jmp (fn,k))) = .x (.jmp (fn,follow t n k)) := by
  change NativeInstr.x (.jmp (if fn == fn then _ else _)) = _
  rw [beq_self_eq_true]; rfl

theorem branch_to (fn t n c k) :
    redirect fn t n (.x (.jcc c (fn,k))) = .x (.jcc c (fn,follow t n k)) := by
  change NativeInstr.x (.jcc c (if fn == fn then _ else _)) = _
  rw [beq_self_eq_true]; rfl

theorem table_to (fn t n r) (ks : List Nat) :
    redirect fn t n (.x (.jmpTable r (ks.map fun k => (fn,k)))) =
      .x (.jmpTable r (ks.map fun k => (fn,follow t n k))) := by
  change NativeInstr.x (.jmpTable r (List.map (fun p : PC =>
    if p.1 == fn then (fn,follow t n p.2) else p) _)) = _
  simp [Function.comp_def]

private theorem lastJump (fn k : Nat) (pre : Code) :
    ((pre ++ [NativeInstr.x (.jmp (fn,k))]).getLast? >>= localJump fn) = some k := by
  rw [List.getLast?_append]
  change (if fn == fn then some k else none) = some k
  simp

theorem fall_eq (fn next : Nat) (code : Code) :
    fallthrough fn next code =
    match code.getLast? >>= localJump fn with
    | none => code
    | some t =>
      if t == next then code.dropLast else
      match code.reverse with
      | .x (.jmp _) :: .x (.jcc c (f,k)) :: rest =>
        if f == fn && k == next then rest.reverseAux [.x (.jcc (inverse c) (fn,t))] else code
      | .a (.symBranch ..) :: .a (.symCond c (.label k)) :: rest =>
        if k == next && c != .al && c != .nv then
          rest.reverseAux [.a (.symCond (Phys.invert c) (.label t))]
        else code
      | .a (.symBranch ..) :: .a (.symCbz w nz r (.label k)) :: rest =>
        if k == next then rest.reverseAux [.a (.symCbz w (!nz) r (.label t))] else code
      | _ => code := by rfl

theorem drop_jump (fn k : Nat) (pre : Code) :
    fallthrough fn k (pre ++ [NativeInstr.x (.jmp (fn,k))]) = pre := by
  rw [fall_eq,lastJump]
  simp

theorem fall_branch (fn k y z : Nat) (pre : Code) (c : CondCode) :
    fallthrough fn k (pre ++ [NativeInstr.x (.jcc c (fn,y)),.x (.jmp (fn,z))]) =
      if z = k then pre ++ [NativeInstr.x (.jcc c (fn,y))]
      else if y = k then pre ++ [NativeInstr.x (.jcc (inverse c) (fn,z))]
      else pre ++ [NativeInstr.x (.jcc c (fn,y)),.x (.jmp (fn,z))] := by
  rw [show pre ++ [NativeInstr.x (.jcc c (fn,y)),.x (.jmp (fn,z))] =
    (pre ++ [NativeInstr.x (.jcc c (fn,y))]) ++ [.x (.jmp (fn,z))] by simp,
    fall_eq,lastJump]
  simp [List.reverseAux_eq]

end Flow

open Flow in
theorem forwardJumps_target {fn : FuncId} {bs : List NativeBlock} {k : BlockId}
    {f : FlatFunc} {text}
    (closed : ∀ i j x, NativeBlock.mk i [x] ∈ bs → localJump fn x = some j →
      j ∈ bs.map NativeBlock.id)
    (mem : k ∈ bs.map NativeBlock.id) (out : f.native.blocks = forwardJumps fn bs)
    (layout : layoutFunc text f.start f.native = some f) :
    let t := links fn bs
    let dest := follow t bs.length k
    Chain fn bs k dest ∧ t.get dest = none ∧
      ∃ off, f.labels.lookup dest = some off ∧
        ∀ other, f.labels.lookup dest = some other → other = off := by
  obtain ⟨path,stop⟩ := normal fn bs k
  have within {i j} (h : Chain fn bs i j) (hi : i ∈ bs.map NativeBlock.id) :
      j ∈ bs.map NativeBlock.id := by
    induction h with
    | refl => exact hi
    | step m e _ ih => exact ih (closed _ _ _ m e)
  have kept : follow (links fn bs) bs.length k ∈ f.native.blocks.map NativeBlock.id := by
    rw [out,replay]
    exact retained (within path mem) stop
  obtain ⟨b,hb,hid⟩ := List.mem_map.mp kept
  obtain ⟨off,n,_,_,label,_⟩ := layoutBlock layout hb
  refine ⟨path,stop,?_⟩
  rw [← hid]
  cases h : f.labels.lookup b.id with
  | none => exact False.elim ((bne_iff_ne.mp (List.lookup_eq_none_iff.mp h _ label)) rfl)
  | some addr => exact ⟨addr,rfl,fun _ e => (Option.some.inj e).symm⟩

end LambekX86Proof.Flat
