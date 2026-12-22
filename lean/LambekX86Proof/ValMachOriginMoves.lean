import LambekX86Proof.ValMachMoves

/-! A single-entry loop's pending copies have the same location
interpretation as the parallel binding used by the source machine. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {c t : Ctx} {r out : RawState} {x y : Verify.Ctx} {ps : ValPorts} {vs : List RawVal}
  {v : Values} {xs ds : List Nat} {s : MSSACore}

theorem Matching.refl (vs) : Matching vs vs := by
  induction vs with
  | nil => trivial
  | cons _ _ ih => exact ⟨.refl _,ih⟩

theorem rawSlots (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs) :
    (xs.filter c.runtime).map r.regs.find? = (vs.filter (· != .zeroSlot)).map some := by
  unfold RawMachine.values at get
  induction xs generalizing vs with
  | nil => cases get; rfl
  | cons i xs ih =>
    rw [List.mapM_cons] at get
    obtain ⟨a,hit,rest⟩ := option_bind_some get
    obtain ⟨as,tail,out⟩ := option_bind_some rest
    cases out
    have head := rep i (.head _) a hit
    have eq := ih (fun j m => rep j (.tail _ m)) tail
    unfold represents at head
    split at head
    · rename_i live
      have nz : a ≠ .zeroSlot := by intro ok; rw [ok] at head; cases head
      rw [List.filter_cons_of_pos live,List.filter_cons_of_pos (by exact bne_iff_ne.mpr nz),
        List.map_cons,List.map_cons,hit,eq]
    rename_i ghost
    subst a
    rw [List.filter_cons_of_neg ghost,List.filter_cons_of_neg (by decide),eq]

theorem Parameters.rawSlots (params : Parameters c x ps y)
    (heap : out.heap = r.heap)
    (bound : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some out.regs)
    (fit : Fits ps vs) :
    ((ports ps).map Prod.fst).map out.regs.find? = (vs.filter (· != .zeroSlot)).map some := by
  induction ps generalizing r x vs with
  | nil => cases vs <;> first | contradiction | rfl
  | cons p ps ih =>
    obtain ⟨j,ty⟩ := p
    obtain ⟨i,b,_,right,fold,all⟩ := params
    rw [List.foldlM_cons] at fold
    obtain ⟨x',put,fold⟩ := option_bind_some fold
    have tail : Parameters c x' ps y := ⟨_,_,rfl,right,fold,fun i t m => all i t (.tail _ m)⟩
    cases vs with
    | nil => contradiction
    | cons val vs =>
      obtain ⟨head,more⟩ := fit
      have rest := ih (r := RawMachine.put r j val) tail heap bound more
      change (if ty.isZeroSlot then _ else _) at head
      by_cases zero : ty.isZeroSlot = true
      · rw [ite_eq_left zero] at head
        subst val
        rw [List.filter_cons_of_neg (by decide)]
        simpa [ports,zero] using rest
      rw [ite_eq_right zero] at head
      have lt : j < x'.vs.size := by
        rw [show j = i.vs.size from (Verify.Ctx.bindV_inv put).1,Verify.Ctx.bindV_size put]; exact Nat.lt_succ_self _
      have keep := tail.keep (r := RawMachine.put r j val) (out := out) (xs := vs)
        bound rfl (by rw [heap]; exact .refl _)
      have get : out.regs.find? j = some val := (keep.regs _ lt).trans (SortedMap.find?_insert_same ..)
      rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr head)]
      simp [ports,zero,get] at rest ⊢
      exact rest

theorem Routed.moves (h : Routed y t out s) (al : Aliases c r)
    (src : ∀ i ∈ xs, i < x.vs.size) (dst : ∀ d ∈ ds, d < y.vs.size)
    (grow : x.vs.size ≤ y.vs.size) (keep : ∀ i, i < x.vs.size → out.regs.find? i = r.regs.find? i)
    (eq : xs.map r.regs.find? = ds.map out.regs.find?) :
    Routed y (copies c t xs ds) out s := by
  induction xs generalizing ds t with
  | nil => exact h
  | cons i xs ih =>
    cases ds with
    | nil => contradiction
    | cons j ds =>
      have hit := List.cons.inj eq
      have act : CopyRule y out (.movReg (c.reg i) j) := by
        rintro a b (same|same|⟨_,same⟩) <;> cases same
        refine ⟨dst _ (.head _),?_⟩
        intro l o read
        have lt := src _ (.head _)
        have ptr := hit.1.trans read
        rcases al.copy i with old|⟨_,word,_⟩
        · rw [old,keep i lt,ptr]
          exact ⟨Nat.lt_of_lt_of_le lt grow,rfl⟩
        rw [word] at ptr
        cases ptr
      exact ih (h.add act) (fun _ m => src _ (.tail _ m)) (fun _ m => dst _ (.tail _ m)) hit.2

end LambekX86Proof.ValMach
