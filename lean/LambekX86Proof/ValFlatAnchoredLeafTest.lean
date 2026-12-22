import LambekX86Proof.ValFlatAnchoredFrameless

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


theorem operandX (asgn : Hint.Assignments c pt) (hit : i ∈ pt.uses) :
    ∃ r, c.reg i = .ok (.x86Gpr r) := by
  cases eq : regAt c.h i with
  | none =>
    obtain ⟨g,found,mem⟩ := asgn.inputs.lookup (List.mem_eraseDups.mpr hit) eq
    obtain ⟨r,rfl,_⟩ := (asgn.inputs.assigned _ _ mem).2.2.1
    exact ⟨r,by simp [Ctx.reg,eq,found,pure,Except.pure]⟩
  | some g =>
    obtain ⟨r,rfl,_⟩ := asgn.physical _ _ eq
    exact ⟨r,by rw [Ctx.reg,eq]; rfl⟩

theorem Frameless.mult (x : X86Reg) (n : Nat) : Frameless (multCode x n) := by
  unfold multCode
  repeat' first | rfl | apply Frameless.append | apply Linear.frameless (Linear.literal ..) | exact (Linear.xalu ..).frameless | split

theorem Frameless.conv (op w x d) : Frameless (Ctrl.conv op w x d) := by
  unfold Ctrl.conv
  split <;> rfl

theorem Frameless.switch (arch : c.arch = .x86_64)
    (read : c.reg i = .ok (.x86Gpr reg'))
    (lower : NativeLower.dispatch c (.switch i n) (j::args) = .ok xs) :
    Frameless xs := by
  let p : Ctrl.Plan := ⟨c.f.id,.nil,0,none⟩
  have owner : c.f.id = p.fn := rfl
  have ne : (MachCond.switch i n == .always) = false := rfl
  simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,read,bind,Except.bind] at lower
  cases hd : (j::args)[n]?
  · rw [hd] at lower; contradiction
  simp only [hd,branchN_eq arch owner,jump_eq arch owner,pure] at lower
  split at lower
  · cases lower; rfl
  obtain ⟨tests,scan,last⟩ := bindResult lower
  cases last
  refine Frameless.append ?_ rfl
  clear lower
  generalize (List.take n (j::args)).zipIdx = es at scan
  induction es generalizing tests with
  | nil => cases scan; rfl
  | cons hd tl ih =>
    obtain ⟨_,_,test,tail,rfl⟩ := Mem.concatCons scan
    obtain ⟨id,k⟩ := hd
    cases test
    exact Frameless.append rfl (ih _ tail)

variable {q : MachCond}

theorem Frameless.condition (arch : c.arch = .x86_64)
    (reads : ∀ i ∈ q.uses, ∃ r, c.reg i = .ok (.x86Gpr r))
    (lower : NativeLower.dispatch c q args = .ok xs) : Frameless xs := by
  cases args with
  | nil => contradiction
  | cons l ls =>
    let p : Ctrl.Plan := ⟨c.f.id,.nil,0,none⟩
    have owner : c.f.id = p.fn := rfl
    match q, ls with
    | .always, _ =>
      simp only [NativeLower.dispatch,jump_eq arch owner] at lower
      cases lower; rfl
    | .switch x last, _ =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      exact Frameless.switch arch rx lower
    | .testNz x, m::rest | .hasFeat _ x, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      simp only [NativeLower.dispatch,rx,br_eq arch owner,jump_eq arch owner] at lower
      cases lower; rfl
    | .aligned x n, m::rest | .divisible x n, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      simp only [NativeLower.dispatch,multiple_eq arch rx,br_eq arch owner,jump_eq arch owner] at lower
      cases lower
      exact (Frameless.mult ..).append rfl
    | .pod x y al n, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      obtain ⟨_,ry⟩ := reads y (.tail _ (.head _))
      simp only [NativeLower.dispatch,multiple_eq arch rx,multiple_eq arch ry,
        br_eq arch owner,jump_eq arch owner] at lower
      cases ha : al == 1 <;> cases hn : n == 1 <;>
        simp only [ha,hn,↓reduceIte,Bool.false_eq_true] at lower <;>
        cases Except.ok.inj lower
      all_goals repeat' first | rfl | apply Frameless.append | exact Frameless.mult ..
    | .cmpReg op x y w neg, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      obtain ⟨_,ry⟩ := reads y (.tail _ (.head _))
      have ne : (MachCond.cmpReg op x y w neg == .always) = false := rfl
      simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,ry,arch,
        show NativeLower.aux .x86_64 = .x86Gpr .r10 by rfl,
        show NativeLower.scratch .x86_64 = .x86Gpr .r11 by rfl,operand,bind,Except.bind,
        br_eq arch owner,jump_eq arch owner] at lower
      cases Except.ok.inj lower
      repeat' first | rfl | apply Frameless.append | exact Frameless.conv ..
    | .cmpImm op x n w neg, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      have ne : (MachCond.cmpImm op x n w neg == .always) = false := rfl
      simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,arch,
        show NativeLower.aux .x86_64 = .x86Gpr .r10 by rfl,operand,bind,Except.bind,
        branchN_eq arch owner,jump_eq arch owner] at lower
      cases Except.ok.inj lower
      repeat' first | rfl | apply Frameless.append | exact Frameless.conv ..
    | .compare3 x y, m::ls =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      obtain ⟨_,ry⟩ := reads y (.tail _ (.head _))
      cases ls with
      | nil => contradiction
      | cons h ls =>
        simp only [NativeLower.dispatch,rx,ry,br_eq arch owner,jump_eq arch owner] at lower
        cases Except.ok.inj lower; rfl
    | .atLeast x n, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      have ne : (MachCond.atLeast x n == .always) = false := rfl
      simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
        branchN_eq arch owner,jump_eq arch owner] at lower
      split at lower <;> cases Except.ok.inj lower <;> rfl
    | .testMask x n, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      have ne : (MachCond.testMask x n == .always) = false := rfl
      simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
        maskFlags,guard,br_eq arch owner,jump_eq arch owner] at lower
      by_cases bound : n < 2^32
      · rw [ite_eq_left bound] at lower
        cases Except.ok.inj lower
        rfl
      rw [ite_eq_right bound] at lower
      contradiction
    | .testBit x n, m::rest =>
      obtain ⟨_,rx⟩ := reads x (.head _)
      have ne : (MachCond.testBit x n == .always) = false := rfl
      simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
        br_eq arch owner,jump_eq arch owner] at lower
      split at lower <;> first | contradiction | cases Except.ok.inj lower; rfl
    | .cmpImm .., [] | .cmpReg .., [] | .compare3 .., [] | .testBit .., []
    | .testMask .., [] | .atLeast .., [] | .testNz .., [] | .hasFeat .., []
    | .aligned .., [] | .divisible .., [] | .pod .., [] => contradiction

end LambekX86Proof.Flat.Stitch.Listing
