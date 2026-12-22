import LambekX86Proof.ValFlatAnchoredLineMemory
import LambekX86Proof.ValFlatAnchoredLineArith
import LambekX86Proof.ValFlatAnchoredLineArgs

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec

variable {xs ys : Code} {c : Ctx} {pt : Point} {d x y z : X86Reg} {w : IntWidth}
  {n : Nat} {op : AluOp} {a : AddrMode} {store : Bool}

theorem Linear.immediate {u v : Nat} {k : Int} (arch : c.arch = .x86_64)
    (asgn : Hint.Assignments c pt)
    (ok : simple c (.aluImm op w k u v) = .ok xs) : Linear xs := by
  rw [simple] at ok
  obtain ⟨_,h,ok⟩ := bindResult ok
  obtain ⟨_,rfl⟩ := regX asgn h
  obtain ⟨_,h,ok⟩ := bindResult ok
  obtain ⟨_,rfl⟩ := regX asgn h
  split at ok
  · exact Linear.mov ok
  split at ok
  · exact Linear.mov ok
  dsimp only at ok
  split at ok
  · rename_i eq
    cases Except.ok.inj ok
    exact Linear.imm eq
  rw [arch] at ok
  obtain ⟨_,alu,ok⟩ := bindResult ok
  cases Except.ok.inj ok
  cases alu
  exact (Linear.literal .r10 _ _).append (Linear.xalu ..)

theorem Linear.feature {u : Nat} {f : IsaFeat} (asgn : Hint.Assignments c pt)
    (ok : simple c (.hasFeat f u) = .ok xs) : Linear xs := by
  rw [simple] at ok
  obtain ⟨_,h,ok⟩ := bindResult ok
  obtain ⟨_,rfl⟩ := regX asgn h
  dsimp only at ok
  split at ok
  · cases ok; rfl
  cases ok
  split <;> rfl

theorem Linear.simple {i : MSSAInstr} (arch : c.arch = .x86_64) (asgn : Hint.Assignments c pt)
    (valid : checkScalarInstr i = true) (ok : NativeLower.simple c i = .ok xs) : Linear xs := by
  cases i <;> try contradiction
  case aluImm => exact Linear.immediate arch asgn ok
  case hasFeat => exact Linear.feature asgn ok
  case allocCell => exact Linear.alloc arch asgn ok
  case stackFree | depPreserve => cases ok; rfl
  all_goals
    rw [NativeLower.simple] at ok
    repeat
      obtain ⟨_,h,ok⟩ := bindResult ok
      obtain ⟨_,rfl⟩ := regX asgn h
  case movImm => cases ok; exact Linear.literal ..
  case movReg | slotCast => exact Linear.mov ok
  case leaAddr => exact Linear.addr ok
  case alu | ptrEq => cases ok; exact Linear.xalu ..
  case divConst => exact Linear.magic ok
  case select => exact Linear.choose ok
  case load | store => exact Linear.access arch asgn ok
  case unop | divNz | fnAddr => cases ok; rfl
  case stackAlloc => obtain ⟨_,_,ok⟩ := bindResult ok; cases ok; rfl
  case freeCell | ioEmit =>
    obtain ⟨_,args,ok⟩ := bindResult ok
    cases Except.ok.inj ok
    exact (Linear.one arch args).append (Linear.runtime arch _)

theorem line {m : MSSAProg} {i : MSSAInstr} (site : Ordinary m c pt i)
    (valid : checkScalarInstr i = true) (lower : Print c i xs) : Linear xs := by
  cases lower with
  | copy => rfl
  | ordinary pre body save =>
    apply Linear.append
    · apply Linear.append
      · unfold Listing.pre at pre
        split at pre
        · cases pre; rfl
        exact Linear.loads site.toAssignments pre
      cases body with
      | erased => rfl
      | normal code => exact Linear.simple site.target site.toAssignments valid code
    exact Linear.saves site.toAssignments save

end LambekX86Proof.Flat.Stitch.Listing
