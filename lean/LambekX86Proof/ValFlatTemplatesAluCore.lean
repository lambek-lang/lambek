import LambekX86Proof.ValFlatTemplatesLayout
import LambekX86Proof.ValFlatTemplatesRemat

/-! Composition of checked scalar instruction slices. The native and atom
layers both use the same byte cursor, including zero-length copies. -/
namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

abbrev FileRegs := Table Gpr U64

structure Context where
  view : ElfView
  prog : MSSAProg
  layout : FlatLayout
  fn : FlatFunc
  base : Nat
  fp : Footprint
  ω : Type
  world : World interface ω
  host : Host
  evidence : Evidence
  launch : Launch
  goal : TraceSpec interface
  ready : ReadyHost evidence host .any launch world
  valid : checkFlatX86 view prog = true
  placed : flatLayout view prog = some layout
  member : fn ∈ layout.funcs

def Context.pcAt (c : Context) (n : Nat) := pc c.view c.base n
def Context.text (c : Context) := (c.view.textBytes.drop c.view.entryOff).toArray
abbrev Context.wp (c : Context) := Block c.host.config c.fp c.world c.goal

def Span (c : Context) (xs : Option Template) (i j : Nat) : Prop :=
  ∃ ts, xs = some ts ∧ Slice c.text c.fn.sites i ts ∧ j = startOf c.text i ts

def cat (xs ys : Option Template) : Option Template := do return (← xs) ++ (← ys)

def native (xs : NativeLower.Code) : Option Template := (xs.mapM template).map List.flatten

variable {c : Context} {xs ys : Option Template} {i j n : Nat} {ins : Instr}
  {t u z : FileRegs} {g : Gpr} {val : U64} {f : Flags} {P R : Flags → Prop}

theorem native_append (a b : NativeLower.Code) : native (a ++ b) = cat (native a) (native b) := by
  unfold native cat
  rw [List.mapM_append]
  cases a.mapM template <;> cases b.mapM template <;> simp [List.flatten_append]

theorem atoms_append (a b : LambekBackend.X86.Code) :
    atoms (a ++ b) = cat (atoms a) (atoms b) := List.mapM_append

theorem native_single (a : NativeInstr) : native [a] = template a := by
  unfold native
  rw [List.mapM_cons]
  cases template a <;> simp

theorem Span.cut (h : Span c (cat xs ys) i j) :
    ∃ k, Span c xs i k ∧ Span c ys k j := by
  obtain ⟨ts,eq,sl,rfl⟩ := h
  simp only [cat,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨a,rfl,b,rfl,rfl⟩ := eq
  refine ⟨_,⟨a,rfl,sl.append.1,rfl⟩,b,rfl,sl.append.2,?_⟩
  unfold startOf
  rw [placeAppend]
  suffices ∀ rev : List FlatSite, ∀ off,
      ∀ rev', (place c.text off rev b).1 = (place c.text off rev' b).1 from this _ _ _
  clear sl
  induction b with
  | nil => intros; rfl
  | cons _ _ ih => intros; exact ih _ _ _

theorem Span.empty (h : Span c (some []) i j) : j = i := by
  obtain ⟨_,eq,_,rfl⟩ := h
  cases eq
  rfl

theorem Span.one (h : Span c (some [(n,.fixed ins)]) i j) :
    At c.view i n ins ∧ j = i+n := by
  obtain ⟨_,eq,sl,rfl⟩ := h
  cases eq
  exact ⟨(sl.fixed c.valid c.placed c.member).1,by simp [startOf,place,siteLen]⟩

theorem Span.plain {p : PhysInstr} {a : LambekBackend.X86.Code}
    (h : Span c (native [.x p]) i j)
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain a) :
    Span c (atoms a) i j := by
  obtain ⟨ts,eq,sl,last⟩ := h
  refine ⟨ts,?_,sl,last⟩
  rw [native_single,template,lower] at eq
  simp only [LambekBackend.X86.plain,bind,Option.bind_eq_some_iff] at eq
  obtain ⟨_,_,_,_,eq⟩ := eq
  split at eq <;> first | exact eq | exact (Option.bind_eq_some_iff.mp eq).choose_spec.2

/-- A register-only block. Flags are indexed separately so that MOV
can carry the result of TEST all the way to CMOV. -/
def Run (xs : Option Template) (t u : FileRegs) (f : Flags) (P : Flags → Prop) : Prop :=
  ∀ ⦃c : Context⦄ ⦃i j : Nat⦄ ⦃v : V⦄ ⦃Q : Post⦄, Span c xs i j →
    RuntimeWP.Code c.view c.base c.fp v →
    (∀ flags, P flags → c.wp Q ⟨u,c.pcAt j,flags⟩ v) →
    c.wp Q ⟨t,c.pcAt i,f⟩ v

def Effect (xs : Option Template) (t u : FileRegs) : Prop :=
  ∀ f, Run xs t u f (fun _ => True)

theorem Run.seq (a : Run xs t u f P) (b : ∀ f', P f' → Run ys u z f' R) :
    Run (cat xs ys) t z f R := by
  intro c i j v Q span code k
  obtain ⟨_,left,right⟩ := span.cut
  exact a left code fun flags hf => b flags hf right code k

theorem Run.weaken (a : Run xs t u f P) (imp : ∀ f', P f' → R f') : Run xs t u f R :=
  fun _ _ _ _ _ span code k => a span code fun f' hf => k f' (imp f' hf)

theorem Run.nil (h : P f) : Run (some []) t t f P := by
  intro c i j v Q span _ k
  rw [span.empty] at k
  exact k f h

theorem Run.one (enabled : ∀ b, scalarEnabled b ins = true)
    (step : ∀ {s : WpEnv} {x : InstrState} {ip : U64} {K : IntRegs → Contents → Prop},
      (∀ flags, P flags → K ⟨u,ip,flags⟩ x.mem) → s.Computes ins ⟨t,ip,f⟩ x K) :
    Run (some [(n,.fixed ins)]) t u f P := by
  intro c i j v Q span code k
  obtain ⟨atIns,rfl⟩ := span.one
  exact .compute (atIns.fetch code rfl c.ready (enabled _)) fun _ _ _ _ _ => step k

theorem Run.plain {p : PhysInstr} {a : LambekBackend.X86.Code}
    (run : Run (atoms a) t u f P)
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain a) :
    Run (native [.x p]) t u f P :=
  fun _ _ _ _ _ span => run (span.plain lower)

theorem Effect.nil : Effect (some []) t t := fun _ => .nil trivial

theorem Effect.seq (a : Effect xs t u) (b : Effect ys u z) : Effect (cat xs ys) t z :=
  fun f => (a f).seq fun f' _ => b f'

theorem Effect.append {a b : NativeLower.Code} (x : Effect (native a) t u)
    (y : Effect (native b) u z) : Effect (native (a ++ b)) t z := by
  rw [native_append]; exact x.seq y

theorem Effect.atomsAppend {a b : LambekBackend.X86.Code} (x : Effect (atoms a) t u)
    (y : Effect (atoms b) u z) : Effect (atoms (a ++ b)) t z := by
  rw [atoms_append]; exact x.seq y

theorem Effect.plain {p : PhysInstr} {a : LambekBackend.X86.Code}
    (run : Effect (atoms a) t u)
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain a) :
    Effect (native [.x p]) t u := fun f => (run f).plain lower

theorem Effect.sets {value : FileRegs → U64}
    (enabled : ∀ b, scalarEnabled b ins = true) (sets : WpEnv.Sets ins g value)
    (eq : value t = val) : Effect (some [(n,.fixed ins)]) t (t.set g val) := by
  subst val
  exact fun _ => .one enabled fun k => sets _ _ _ _ fun _ => k _ trivial

theorem Effect.extra {a : VecX86Instr} (eq : Flat.extra a = some ins)
    (run : ∀ n, Effect (some [(n,.fixed ins)]) t u) : Effect (native [.xv a]) t u := by
  rw [native_single,template,eq]; exact run _

theorem Effect.atom {a : Atom} (eq : Flat.atom a = some ins)
    (run : ∀ n, Effect (some [(n,.fixed ins)]) t u) : Effect (atoms [a]) t u := by
  simp only [atoms,List.mapM_cons,eq,List.mapM_nil,bind,pure,Option.bind_some]
  exact run _

theorem set_same (t : FileRegs) (g : Gpr) : t.set g (t.get g) = t := by
  apply Table.ext; intro j
  simp [Table.get_set']
  rintro rfl; rfl

theorem set_twice (t : FileRegs) (g : Gpr) (x y : U64) :
    (t.set g x).set g y = t.set g y := by
  apply Table.ext; intro j
  by_cases h : j = g <;> simp [Table.get_set',h]

end LambekX86Proof.Flat.Alu
