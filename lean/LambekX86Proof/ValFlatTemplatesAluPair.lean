import LambekX86Proof.ValFlatTemplatesAluStack

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (push pop)

def Framed (t u : FileRegs) (allowed : List Gpr) :=
  ∀ r, r ∉ allowed → u.get r = t.get r

variable {xs : LambekBackend.X86.Code} {t u : FileRegs} {n : Nat}

def protect (d r : X86Reg) (xs : LambekBackend.X86.Code) :=
  if d = r then xs else [push r] ++ xs ++ [pop r]

def restored (d r : X86Reg) (t u : FileRegs) :=
  if d = r then u else u.set (reg r) (t.get (reg r))

/-- The arithmetic core is parametric in the current stack address.
This lets the two optional saves be discharged independently. -/
theorem protect_one (d r : X86Reg) (nr : r ≠ .rsp)
    (body : ∀ p : U64, Saves n (atoms xs) (t.set .rsp p) (u.set .rsp p)) (p : U64) :
    Saves (n+8) (atoms (protect d r xs)) (t.set .rsp p) ((restored d r t u).set .rsp p) := by
  have ns : reg r ≠ Gpr.rsp := mt (reg_inj (y := .rsp)).mp nr
  unfold protect restored
  split
  · exact (body p).weaken (by omega)
  apply Saves.wrap
  · rw [Table.get_set_self,Table.get_set_self]
  · simp [Table.get_set',ns]
  intro q
  rw [set_twice]
  refine ⟨_,body q,Table.get_set_self ..,?_⟩
  intro g h ne
  simp [Table.get_set',h,ne]

def pairCode (d : X86Reg) (xs : LambekBackend.X86.Code) :=
  ((if d = .rax then [] else [push .rax]) ++ (if d = .rdx then [] else [push .rdx])) ++
    xs ++ (if d = .rdx then [] else [pop .rdx]) ++ (if d = .rax then [] else [pop .rax])

theorem pair_protected (d : X86Reg) (xs : LambekBackend.X86.Code) :
    pairCode d xs = protect d .rax (protect d .rdx xs) := by
  unfold pairCode protect
  split <;> split <;> simp [List.append_assoc]

theorem Saves.pair (d : X86Reg)
    (body : ∀ p : U64, Effect (atoms xs) (t.set .rsp p) (u.set .rsp p))
    (sp : u.get .rsp = t.get .rsp) :
    Saves 16 (atoms (pairCode d xs)) t (restored d .rax t (restored d .rdx t u)) := by
  rw [pair_protected]
  have run := protect_one d .rax (by decide)
    (protect_one d .rdx (by decide) (fun p => (body p).saves (n := 0))) (t.get .rsp)
  have rsp : (restored d .rax t (restored d .rdx t u)).get .rsp = t.get .rsp := by
    unfold restored
    split <;> split <;> simp [Table.get_set',show reg .rax = Gpr.rax by rfl,
      show reg .rdx = Gpr.rdx by rfl,sp]
  rw [set_same,← rsp,set_same] at run
  exact run

theorem restore_pair {d : X86Reg} {target : FileRegs}
    (val : u.get (reg d) = target.get (reg d))
    (keep : ∀ g, g ≠ reg d → g ≠ .rax → g ≠ .rdx → u.get g = target.get g)
    (ax : d ≠ .rax → target.get .rax = t.get .rax)
    (dx : d ≠ .rdx → target.get .rdx = t.get .rdx) :
    restored d .rax t (restored d .rdx t u) = target := by
  apply Table.ext
  intro g
  unfold restored
  by_cases gd : g = reg d
  · subst g
    split <;> split <;> simp_all only [Table.get_set',reg_inj,↓reduceIte]
  by_cases ga : g = .rax
  · subst g
    have ne : d ≠ .rax := by intro h; subst d; exact gd rfl
    simp [ne,Table.get_set',show reg .rax = Gpr.rax by rfl,ax ne]
  by_cases gb : g = .rdx
  · subst g
    have ne : d ≠ .rdx := by intro h; subst d; exact gd rfl
    split <;> simp [Table.get_set',show reg .rax = Gpr.rax by rfl,
      show reg .rdx = Gpr.rdx by rfl,dx ne]
  split <;> split <;> simp [Table.get_set',show reg .rax = Gpr.rax by rfl,
    show reg .rdx = Gpr.rdx by rfl,ga,gb,keep g gd ga gb]

theorem commute {g : Gpr} (h : g ≠ .rsp) (t : FileRegs) (v p : U64) :
    (t.set .rsp p).set g v = (t.set g v).set .rsp p := by
  apply Table.ext; intro j
  by_cases eq : j = g
  · subst j; simp [Table.get_set',h]
  simp [Table.get_set',eq]

end LambekX86Proof.Flat.Alu
