import LambekX86Proof.ValFlatAnchoredLinear

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec

variable {xs ys : Code} {c : Ctx} {pt : Point} {d x y z : X86Reg} {w : IntWidth}
  {n : Nat} {op : AluOp} {a : AddrMode} {store : Bool}

theorem Linear.xalu (op : AluOp) (w : IntWidth) (d x y : X86Reg) :
    Linear (NativeLower.xalu op w d x y) := by
  unfold NativeLower.xalu
  repeat' first | rfl | apply Linear.ite

theorem Linear.choose (ok : NativeLower.choose w (.x86Gpr d) (.x86Gpr z)
    (.x86Gpr x) (.x86Gpr y) = .ok xs) : Linear xs := by
  rw [NativeLower.choose] at ok
  dsimp only at ok
  split at ok
  · cases ok
    apply Linear.append
    · rfl
    apply Linear.ite <;> rfl
  obtain ⟨_,move,last⟩ := bindResult ok
  cases last
  exact (((Linear.append (by rfl) (Linear.mov move)).append (by rfl))).append
    (Linear.ite (by rfl) (by rfl))

theorem Linear.magic {off : Nat} {b m k : UInt64} {r s : Bool}
    (ok : magicDiv off b m k r s (.x86Gpr d) (.x86Gpr x) = .ok xs) : Linear xs := by
  rw [Alu.magicLower] at ok
  cases ok
  simp only [Alu.signedCode,Alu.unsignedCode,Alu.powerCode,Alu.prepare,Alu.saveMask,
    Alu.loadMask,Alu.qcode,Alu.remCode,Alu.signPost,Alu.adjust,Alu.invert,Alu.finishCode,Alu.move]
  repeat' first | apply Linear.append | apply Linear.ite | apply Linear.literal | rfl

private theorem guardEq {p : Prop} [Decidable p] {x : Code}
    (eq : (do guard p; pure x : Option Code) = some xs) : x = xs := by
  by_cases h : p <;> simp [guard,h] at eq
  exact eq
  contradiction

theorem Linear.imm (ok : xaluImm op w d x n = some xs) : Linear xs := by
  unfold xaluImm at ok
  rw [show (if d == x then [] else intel [.movReg d x]) = Alu.move d x by rfl,
    show (if w == .u64 then [] else intel [.unop (.trunc w) d d]) = Alu.post w d by rfl] at ok
  have pre : Linear (Alu.move d x) := Linear.ite rfl rfl
  have post : Linear (Alu.post w d) := Linear.ite rfl rfl
  split at ok
  · cases Option.some.inj ok
    exact pre.append post
  split at ok
  · split at ok
    · cases Option.some.inj ok
      exact pre.append post
    split at ok
    · split at ok <;> cases Option.some.inj ok
      · exact pre.append rfl
      apply Linear.append
      · exact pre.append rfl
      exact .ite rfl post
    split at ok
    · cases Option.some.inj ok; rfl
    cases guardEq ok
    exact Linear.append rfl post
  split at ok
  · cases Option.some.inj ok
    exact pre.append rfl
  cases op <;> simp only [bind,pure,Option.bind_none,Option.bind_some] at ok <;> try contradiction
  case shl | shr | sar | rol | ror =>
    split at ok <;> try contradiction
    split at ok <;> cases Option.some.inj ok
    · exact pre.append post
    exact pre.append rfl
  all_goals
    simp only [beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,reduceCtorEq,
      or_true,true_or,or_self,and_true,and_false,↓reduceIte] at ok
    repeat split at ok
  all_goals
    first
    | cases guardEq ok; apply Linear.append; exact pre.append rfl; exact post
    | cases Option.some.inj ok; rfl

end LambekX86Proof.Flat.Stitch.Listing
