import LambekX86Proof.ValFlatTemplatesMemLoadStore

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {xs : NativeLower.Code} {t : IntRegs}

theorem concatCons {α} {ys : List α} {y : α} {fn : α → NativeLower.Result NativeLower.Code}
    (lower : NativeLower.concat (y::ys) fn = .ok xs) :
    ∃ left right, fn y = .ok left ∧ NativeLower.concat ys fn = .ok right ∧ xs = left ++ right := by
  rw [NativeLower.concat,List.mapM_cons] at lower
  obtain ⟨_,mapped,eq⟩ := bindOk lower
  obtain ⟨left,first,more⟩ := bindOk mapped
  obtain ⟨tail,rest,done⟩ := bindOk more
  cases done; cases eq
  refine ⟨left,tail.flatten,first,?_,rfl⟩
  rw [NativeLower.concat,rest]; rfl

abbrev Moves := List (NativeReg × NativeReg × SimdWidth)

def edges (ms : Moves) : Copies.Moves NativeReg :=
  (ms.filter fun (s,d,_) => s != d && s.bank == .gpr).map fun (s,d,_) => (s,d)

def Scalar (ms : Moves) : Prop :=
  ∀ m ∈ ms, ∃ s d w, m = (.x86Gpr s,.x86Gpr d,w)

theorem scalarEdges {ms : Moves} (ok : Scalar ms) :
    ∀ m ∈ edges ms, ∃ s d, m = (.x86Gpr s,.x86Gpr d) := by
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨s,d,_,rfl⟩ := ok e (List.mem_filter.mp he).1
  exact ⟨s,d,rfl⟩

private theorem shuffleCode {ms : Moves} (ok : Scalar ms)
    (lower : NativeLower.shuffle .x86_64 n ms = .ok xs) :
    ∃ fn : NativeReg × NativeReg → NativeLower.Result NativeLower.Code,
      NativeLower.concat (parCopy (edges ms) (.x86Gpr .r11)) fn = .ok xs ∧
      ∀ s d, ∃ w, fn (s,d) = NativeLower.mov d s w := by
  rw [NativeLower.shuffle] at lower
  obtain ⟨left,right,gpr,vec,rfl⟩ := concatCons lower
  obtain ⟨vecs,rest,vs,tail,rfl⟩ := concatCons vec
  have empty : ms.filter (fun (s,d,_) => s != d && s.bank == .vec) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨s,d,w,rfl⟩ := ok x hx
    simp [NativeReg.bank]
  rw [empty] at vs
  cases vs; cases tail
  simp only [List.reverse_nil,List.flatten_nil,List.append_nil]
  refine ⟨_,gpr,?_⟩
  intro s d
  dsimp only
  simp only [show (RegBank.gpr == RegBank.vec) = false by rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl⟩

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem moves {ms : Copies.Moves NativeReg}
    {fn : NativeReg × NativeReg → NativeLower.Result NativeLower.Code}
    (lower : NativeLower.concat ms fn = .ok xs)
    (each : ∀ s d, ∃ w, fn (s,d) = NativeLower.mov d s w)
    (win : Window view p l f i j xs)
    (run : x86Moves ms a = some t)
    (k : Block h.config fp W goal Q {t with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  induction ms generalizing a xs i t with
  | nil =>
    cases lower; cases run
    rw [← win.empty,← rip] at k
    exact k
  | cons m ms ih =>
    obtain ⟨s,d⟩ := m
    cases s <;> cases d <;> try contradiction
    rename_i s d
    obtain ⟨left,right,first,rest,rfl⟩ := concatCons lower
    obtain ⟨mid,hd,tl⟩ := win.split
    obtain ⟨w,eq⟩ := each (.x86Gpr s) (.x86Gpr d)
    rw [eq] at first
    refine mov ready code rip first hd ?_
    have changePC (ys : Copies.Moves NativeReg) (x y : IntRegs) (pc' : U64)
        (hit : x86Moves ys x = some y) :
        x86Moves ys {x with rip := pc'} = some {y with rip := pc'} := by
      induction ys generalizing x with
      | nil => cases hit; rfl
      | cons e _ rec =>
        obtain ⟨u,v⟩ := e
        cases u <;> cases v <;> try contradiction
        rw [x86Moves] at hit ⊢
        exact rec _ hit
    rw [x86Moves] at run
    exact ih (t := {t with rip := pc view base mid}) rfl rest tl (changePC _ _ _ _ run) k

theorem shuffle {ms : Moves} (scalar : Scalar ms)
    (nd : ((edges ms).map Prod.snd).Nodup)
    (fresh : NativeReg.x86Gpr .r11 ∉ (edges ms).map Prod.snd)
    (lower : NativeLower.shuffle .x86_64 n ms = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ t : IntRegs, t.rip = pc view base j →
      (∀ m ∈ edges ms, gprValue t m.2 = gprValue a m.1) →
      (∀ r : X86Reg, r ≠ .r11 → NativeReg.x86Gpr r ∉ (edges ms).map Prod.snd →
        t.gpr.get (reg r) = a.gpr.get (reg r)) → Block h.config fp W goal Q t v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨fn,seq,each⟩ := shuffleCode scalar lower
  obtain ⟨t,run⟩ := parCopy_runs (edges ms) .r11 a (scalarEdges scalar)
  obtain ⟨post,keeps⟩ := parCopy_x86 _ _ nd fresh run
  refine moves ready code rip seq each win run (k _ rfl ?_ keeps)
  intro m hm
  obtain ⟨s,d,rfl⟩ := scalarEdges scalar m hm
  exact post _ hm

end LambekX86Proof.Flat.Mem
