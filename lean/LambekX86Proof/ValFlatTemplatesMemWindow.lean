import LambekX86Proof.ValFlatTemplatesMemBytes

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

/-- Checked, contiguous portion of a function. Both endpoints are entry-relative. -/
structure Window (view : ElfView) (p : MSSAProg) (l : FlatLayout) (f : FlatFunc)
    (i j : Nat) (xs : NativeLower.Code) : Prop where
  ok : checkFlatX86 view p = true
  layout : flatLayout view p = some l
  member : f ∈ l.funcs
  body : ∃ ts, xs.mapM template = some ts ∧
    Slice (view.textBytes.drop view.entryOff).toArray f.sites i ts.flatten ∧
    startOf (view.textBytes.drop view.entryOff).toArray i ts.flatten = j

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

namespace Window
variable {xs ys : NativeLower.Code} {op : NativeInstr} {ins : Instr}

theorem split (w : Window view p l f i j (xs ++ ys)) :
    ∃ k, Window view p l f i k xs ∧ Window view p l f k j ys := by
  obtain ⟨ts,eq,sl,stop⟩ := w.body
  rw [List.mapM_append] at eq
  obtain ⟨us,left,more⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨vs,right,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  rw [List.flatten_append] at sl stop
  refine ⟨_,⟨w.ok,w.layout,w.member,us,left,sl.append.1,rfl⟩,
    ⟨w.ok,w.layout,w.member,vs,right,sl.append.2,?_⟩⟩
  unfold startOf at stop
  rw [placeAppend] at stop
  suffices ∀ rev x t, (place (view.textBytes.drop view.entryOff).toArray x rev t).1 =
      startOf (view.textBytes.drop view.entryOff).toArray x t by
    rwa [this] at stop
  intro rev x t
  suffices ∀ r, (place (view.textBytes.drop view.entryOff).toArray x rev t).1 =
      (place (view.textBytes.drop view.entryOff).toArray x r t).1 from this []
  induction t generalizing x rev with
  | nil => intro; rfl
  | cons _ _ ih => intro; exact ih _ _ _

theorem empty (w : Window view p l f i j []) : i = j := by
  obtain ⟨ts,eq,_,stop⟩ := w.body
  cases eq
  exact stop

theorem singleton (w : Window view p l f i j [op]) :
    ∃ t, template op = some t ∧ Slice (view.textBytes.drop view.entryOff).toArray f.sites i t ∧
      startOf (view.textBytes.drop view.entryOff).toArray i t = j := by
  obtain ⟨ts,eq,sl,stop⟩ := w.body
  simp only [List.mapM_cons,List.mapM_nil,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨t,first,_,rfl,rfl⟩ := eq
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at sl stop
  exact ⟨t,first,sl,stop⟩

theorem fixed (w : Window view p l f i j [op])
    (step : ∀ t, template op = some t → ∃ n, t = [(n,.fixed ins)]) :
    ∃ n, At view i n ins ∧ i+n = j := by
  obtain ⟨t,eq,sl,stop⟩ := w.singleton
  obtain ⟨len,rfl⟩ := step t eq
  exact ⟨len,(sl.fixed w.ok w.layout w.member).1,
    by simpa [startOf,place,siteLen] using stop⟩

theorem extraOp {x : VecX86Instr} (w : Window view p l f i j [.xv x])
    (eq : extra x = some ins) : ∃ n, At view i n ins ∧ i+n = j := by
  apply w.fixed
  intro t found
  rw [template,eq] at found
  cases found
  exact ⟨_,rfl⟩

theorem plain {x : PhysInstr} {z : LambekBackend.X86.Atom}
    (w : Window view p l f i j [.x x])
    (lower : LambekBackend.X86.lower none x = LambekBackend.X86.plain [z])
    (eq : atom z = some ins) : ∃ n, At view i n ins ∧ i+n = j := by
  apply w.fixed
  intro t found
  rw [template,lower] at found
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp more
  have done : atoms [z] = some t := by
    simp only [LambekBackend.X86.plain] at last
    split at last <;> first | exact last | exact (Option.bind_eq_some_iff.mp last).choose_spec.2
  simp only [atoms,List.mapM_cons,List.mapM_nil,eq,bind,Option.bind_some,pure] at done
  cases done
  exact ⟨_,rfl⟩

theorem ofMember {b} (ok : checkFlatX86 view p = true) (eq : flatLayout view p = some l)
    (mem : f ∈ l.funcs) (block : b ∈ f.native.blocks) (hit : op ∈ b.code) :
    ∃ i j, Window view p l f i j [op] := by
  obtain ⟨pos,t,first,sl,_⟩ := checkedTemplate ok eq mem block hit
  refine ⟨pos,_,ok,eq,mem,[t],?_,by simpa using sl,rfl⟩
  rw [List.mapM_cons,first]; rfl

end Window

end LambekX86Proof.Flat.Mem
