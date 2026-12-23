import LambekX86Proof.ValFlatAnchoredLinear

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec

variable {xs ys : Code} {c : Ctx} {pt : Point} {d x y z : X86Reg} {w : IntWidth}
  {n : Nat} {op : AluOp} {a : AddrMode} {store : Bool}

theorem Linear.addr (ok : NativeLower.addr c a (.x86Gpr d) = .ok xs) : Linear xs := by
  cases a <;> rw [NativeLower.addr] at ok
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,h,ok⟩ := bindResult ok
      | split at ok
  all_goals
    first
    | exact Linear.mov ok
    | cases ok
      repeat' first | apply Linear.append | apply Linear.literal | rfl

theorem Linear.memory {b : Base} {v : Option SimdWidth}
    (ok : NativeLower.memory store (.x86Gpr x) b n w v = .ok xs) : Linear xs := by
  cases store <;> cases ok <;> rfl

theorem Linear.indexed {k : Nat}
    (ok : NativeLower.indexed store (.x86Gpr d) (.x86Gpr x) (.x86Gpr y) k n w none false =
      some xs) : Linear xs := by
  unfold NativeLower.indexed at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  all_goals
    simp only [bind,pure,Option.bind_none,Option.bind_some] at ok
    first
    | cases ok
    | split at ok <;> cases ok <;> rfl

theorem Linear.access (arch : c.arch = .x86_64) (asgn : Hint.Assignments c pt)
    (ok : NativeLower.access c store a (.x86Gpr d) w = .ok xs) : Linear xs := by
  have fall : ∀ b : AddrMode, (do
      let p ← NativeLower.addr c b (.x86Gpr .r10)
      let q ← NativeLower.memory store (.x86Gpr d) (.ptr (.x86Gpr .r10)) 0 w
      pure (p ++ q)) = .ok xs → Linear xs := by
    intro b hit
    obtain ⟨_,left,hit⟩ := bindResult hit
    obtain ⟨_,right,hit⟩ := bindResult hit
    cases Except.ok.inj hit
    exact (Linear.addr left).append (Linear.memory right)
  unfold NativeLower.access at ok
  rw [arch] at ok
  split at ok
  · obtain ⟨_,h,ok⟩ := bindResult ok
    obtain ⟨_,rfl⟩ := regX asgn h
    obtain ⟨_,h,ok⟩ := bindResult ok
    obtain ⟨_,rfl⟩ := regX asgn h
    split at ok
    · rename_i h
      cases Except.ok.inj ok
      exact Linear.indexed h
    exact fall _ ok
  · split at ok
    · obtain ⟨_,_,ok⟩ := bindResult ok
      exact Linear.memory ok
    exact fall _ ok
  · obtain ⟨_,_,ok⟩ := bindResult ok
    exact Linear.memory ok
  exact fall _ ok

theorem Linear.reload (asgn : Hint.Assignments c pt)
    (ok : reloadCode c n (.x86Gpr x) = .ok xs) : Linear xs := by
  rw [reloadCode] at ok
  split at ok
  · rename_i r h
    obtain ⟨_,rfl,_⟩ := asgn.physical n r (by simp [regAt,h])
    exact Linear.mov ok
  · obtain ⟨_,_,ok⟩ := bindResult ok
    cases ok; rfl
  · rename_i q h
    have imm := asgn.immutable _ _ h
    cases q <;> try contradiction
    · cases ok; exact Linear.literal ..
    · cases ok; rfl
    exact Linear.addr ok
  contradiction

theorem Linear.save (asgn : Hint.Assignments c pt)
    (ok : saveCode c n (.x86Gpr x) = .ok xs) : Linear xs := by
  rw [saveCode] at ok
  split at ok
  · rename_i r h
    obtain ⟨_,rfl,_⟩ := asgn.physical n r (by simp [regAt,h])
    exact Linear.mov ok
  · obtain ⟨_,_,ok⟩ := bindResult ok
    cases ok; rfl
  · cases ok; rfl
  contradiction

theorem Linear.loads (asgn : Hint.Assignments c pt) (ok : reloads c = .ok xs) :
    Linear xs := by
  refine Linear.concat ?_ ok
  rintro ⟨u,g⟩ mem zs run
  obtain ⟨_,rfl,_⟩ := (asgn.inputs.assigned _ _ mem).2.2.1
  exact Linear.reload asgn run

theorem Linear.saves (asgn : Hint.Assignments c pt) (ok : Hint.saves c = .ok xs) :
    Linear xs := by
  refine Linear.concat ?_ ok
  rintro ⟨u,g⟩ mem zs run
  obtain ⟨_,rfl,_⟩ := (asgn.outputs.assigned _ _ mem).2.2.1
  exact Linear.save asgn run

end LambekX86Proof.Flat.Stitch.Listing
