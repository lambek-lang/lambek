import LambekX86Proof.ValFlatAnchoredCmpChoice

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {ls : List Nat} {arm l m h : Nat} {ctx : NativeLower.Ctx}
  {x y : MVReg} {xs : NativeLower.Code} {s : MSSACore} {op : AluOp}
  {w : IntWidth} {neg : Bool} {q : MachCond}

theorem bitChoice (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (ok : AllLabels c.ctx p (l::m::ls))
    (eval : evalMachCond s (.testBit x n) = some arm)
    (lower : NativeLower.dispatch ctx (.testBit x n) (l::m::ls) = .ok xs) :
    Chosen c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,_,a,ax,va⟩ := read
  simp only [evalMachCond,ax,bind,Option.bind_some,guard] at eval
  split at eval
  · rename_i bound
    cases Option.some.inj eval
    have small : (UInt8.ofNat n).toNat < 64 := by change n%256 < _; omega
    have ne : (MachCond.testBit x n == .always) = false := rfl
    simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
      small,br_eq arch owner,jump_eq arch owner] at lower
    cases Except.ok.inj lower
    apply selectTwo (cc := .lt) ok
    apply (bitTest p t r n bound small).imp
    intro g eq
    rw [va] at eq
    rw [Bool.not_not]
    exact eq
  · contradiction

theorem maskChoice (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (ok : AllLabels c.ctx p (l::m::ls))
    (eval : evalMachCond s (.testMask x n) = some arm)
    (lower : NativeLower.dispatch ctx (.testMask x n) (l::m::ls) = .ok xs) :
    Chosen c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,_,a,ax,va⟩ := read
  simp only [evalMachCond,ax,bind,Option.bind_some] at eval
  cases Option.some.inj eval
  have ne : (MachCond.testMask x n == .always) = false := rfl
  simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
    NativeLower.maskFlags,guard,br_eq arch owner,jump_eq arch owner] at lower
  by_cases bound : n < 2^32
  · rw [ite_eq_left bound] at lower
    cases Except.ok.inj lower
    apply selectTwo (cc := .ne) ok
    apply (maskTest p t r n bound).imp
    intro g eq
    rw [va] at eq
    exact congrArg (!·) eq
  rw [ite_eq_right bound] at lower
  contradiction

theorem geChoice (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (ok : AllLabels c.ctx p (l::m::ls))
    (eval : evalMachCond s (.atLeast x n) = some arm)
    (lower : NativeLower.dispatch ctx (.atLeast x n) (l::m::ls) = .ok xs) :
    Chosen c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,hr,a,ax,va⟩ := read
  simp only [evalMachCond,ax,bind,Option.bind_some] at eval
  cases Option.some.inj eval
  have ne : (MachCond.atLeast x n == .always) = false := rfl
  simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind,
    arch,show NativeLower.maxA .x86_64 = 2^64 by rfl,
    branchN_eq arch owner,jump_eq arch owner] at lower
  split at lower
  · cases Except.ok.inj lower
    have small : a.toNat < 2^64 := a.toBitVec.isLt
    have miss : ¬ a.toNat ≥ n := by omega
    simp only [miss,decide_false]
    exact direct ok rfl
  · cases Except.ok.inj lower
    have sel := atLeastChoice (t := t) ok hr (n := n) (by omega)
    rw [va] at sel
    exact sel

theorem choosePod {al : Nat} (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (read : Read ctx s t x) (read' : Read ctx s t y) (ok : AllLabels c.ctx p (l::m::ls))
    (eval : evalMachCond s (.pod x y al n) = some arm)
    (lower : NativeLower.dispatch ctx (.pod x y al n) (l::m::ls) = .ok xs) :
    Chosen c p xs t (l::m::ls) arm := by
  obtain ⟨r,rx,hr,a,ax,va⟩ := read
  obtain ⟨z,ry,hz,b,ay,vb⟩ := read'
  simp only [evalMachCond,ax,ay,bind,Option.bind_some] at eval
  cases Option.some.inj eval
  have sel := podChoice (t := t) ok hr hz al n
  rw [va,vb] at sel
  simp only [NativeLower.dispatch,multiple_eq arch rx,multiple_eq arch ry,
    br_eq arch owner,jump_eq arch owner] at lower
  cases ha : al == 1 <;> cases hn : n == 1 <;>
    simp only [ha,hn,↓reduceIte,Bool.false_eq_true] at lower sel <;>
    cases Except.ok.inj lower <;> exact sel

theorem dispatchChoice (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (reads : Reads ctx s t q) (ok : AllLabels c.ctx p ls)
    (eval : evalMachCond s q = some arm) (lower : NativeLower.dispatch ctx q ls = .ok xs) :
    Chosen c p xs t ls arm := by
  cases ls with
  | nil => contradiction
  | cons l ls =>
    match q, ls with
    | .always, _ =>
      cases Option.some.inj eval
      simp only [NativeLower.dispatch,jump_eq arch owner] at lower
      cases Except.ok.inj lower
      exact direct ok rfl
    | .switch x last, _ =>
      obtain ⟨r,rx,hr,a,ax,va⟩ := reads x (.head _)
      simp only [evalMachCond,ax,bind,Option.bind_some] at eval
      cases Option.some.inj eval
      have sel := switchChoice (t := t) arch owner rx hr ok lower
      rw [va] at sel
      exact sel
    | .testNz x, m::rest | .hasFeat _ x, m::rest =>
      obtain ⟨r,rx,_,a,ax,va⟩ := reads x (.head _)
      simp only [evalMachCond,ax,bind,Option.bind_some] at eval
      cases Option.some.inj eval
      simp only [NativeLower.dispatch,rx,br_eq arch owner,jump_eq arch owner] at lower
      cases Except.ok.inj lower
      have sel := nzChoice (t := t) ok r
      rw [va] at sel
      exact sel
    | .aligned x n, m::rest | .divisible x n, m::rest =>
      obtain ⟨r,rx,hr,a,ax,va⟩ := reads x (.head _)
      simp only [evalMachCond,ax,bind,Option.bind_some] at eval
      cases Option.some.inj eval
      simp only [NativeLower.dispatch,multiple_eq arch rx,br_eq arch owner,jump_eq arch owner] at lower
      cases Except.ok.inj lower
      have sel := modChoice (t := t) ok hr n
      rw [va] at sel
      exact sel
    | .testBit .., _::_ => exact bitChoice arch owner (reads _ (.head _)) ok eval lower
    | .testMask .., _::_ => exact maskChoice arch owner (reads _ (.head _)) ok eval lower
    | .atLeast .., _::_ => exact geChoice arch owner (reads _ (.head _)) ok eval lower
    | .cmpImm .., _::_ => exact cmpImmChoice arch owner (reads _ (.head _)) ok eval lower
    | .cmpReg .., _::_ =>
      exact cmpRegChoice arch owner (reads _ (.head _)) (reads _ (.tail _ (.head _))) ok eval lower
    | .compare3 .., _::_ =>
      exact threeChoice arch owner (reads _ (.head _)) (reads _ (.tail _ (.head _))) ok eval lower
    | .pod .., _::_ =>
      exact choosePod arch owner (reads _ (.head _)) (reads _ (.tail _ (.head _))) ok eval lower
    | .cmpImm .., [] | .cmpReg .., [] | .compare3 .., [] | .testBit .., []
    | .testMask .., [] | .atLeast .., [] | .testNz .., [] | .hasFeat .., []
    | .aligned .., [] | .divisible .., [] | .pod .., [] => contradiction

end LambekX86Proof.Flat.Stitch.Branch
