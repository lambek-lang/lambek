import LambekX86Proof.ValFlatAnchoredExecute
import LambekX86Proof.ValFlatAnchoredStage

/-! Recover assignments to all destinations, including deleted
identities. The postcondition describes only initialized homes. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {low stop stage limit captures : Nat} {s d t u : HomeSlot} {live next : Prop}
  {a b : IntRegs} {v y : V} {sp w z : U64} {ρ σ : Values} {fp : Footprint}
  {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {xs : NativeLower.Code}
  {c : Ctx} {Q : Post} {ms : List HomeMove}

theorem sameOfNodup {α β : Type} {ps : List α} {x y : α} {f : α → β}
    (nd : (ps.map f).Nodup) (hx : x ∈ ps) (hy : y ∈ ps) (eq : f x = f y) : x = y := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|left <;> rcases List.mem_cons.mp hy with rfl|right
    · rfl
    · exact False.elim (miss (List.mem_map.mpr ⟨_,right,eq.symm⟩))
    · exact False.elim (miss (List.mem_map.mpr ⟨_,left,eq⟩))
    exact ih tail left right

structure Ready (low stop : Nat) (ms : List HomeMove) (ρ : Values) : Prop where
  src : ∀ p ∈ pairs ms, Normal low stop p.1 ∧ ∃ w, ρ p.1 w
  dst : ∀ p ∈ pairs ms, Normal low stop p.2
  nd : ((pairs ms).map Prod.snd).Nodup
  scalar : Scalar ms

theorem Ready.route (h : Ready low stop ms ρ) :
    ∃ σ, Trace low stop ρ .temp False (scheduleHomes ms) σ ∧
      Copies.Correct .temp (pairs ms) ρ σ := by
  have sub : ∀ p ∈ homePairs ms, p ∈ pairs ms ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨hit,diff⟩ := List.mem_filter.mp ((pairsPerm ms).mem_iff.mp hp)
    exact ⟨hit,bne_iff_ne.mp diff⟩
  have graph : Graph low stop (homePairs ms) ρ := by
    refine ⟨?_,?_,pairsNodup h.nd,sorted ms⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨norm,read⟩ := h.src p (sub p hp).1
      exact ⟨.inl norm,read⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact h.dst _ (sub p hp).1
  have fresh : .temp ∉ (homePairs ms).map Prod.fst := by
    intro hx
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hx
    exact (h.src p (sub p hp).1).1.ne eq
  have trace := graph.trace _ rfl (t := .temp) (fun h => False.elim (fresh h))
  have ok := Copies.schedule_sound _ .temp ρ graph.unique (fun h => graph.dst .temp h)
  rw [scalarSchedule h.scalar]
  simp only [fresh] at trace
  refine ⟨_,trace,?_,fun x ne miss => ok.2 x ne (fun hit => miss (pairsSubset hit))⟩
  intro p hp
  by_cases same : p.1 = p.2
  · rw [same]
    apply ok.2 _ (h.dst _ hp).ne
    intro hit
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    have both := sub q hq
    cases sameOfNodup h.nd both.1 hp eq
    exact both.2 same
  exact ok.1 _ ((pairsPerm ms).mem_iff.mpr (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr same⟩))

private theorem need {x : HomeMove} (scalar : Scalar ms) (hit : x ∈ ms) (save : x.2.1 = .temp) :
    8 ≤ cycleBytes .w64 ms := by
  unfold cycleBytes
  suffices ∀ n : Nat, 8 ≤ ms.foldl (fun n m => if m.2.1 == .temp then
      max n (m.2.2.abiBytes .w64) else n) n by exact this _
  have ge : ∀ (ps : List HomeMove) (n : Nat), n ≤ ps.foldl (fun n m =>
      if m.2.1 == .temp then max n (m.2.2.abiBytes .w64) else n) n := by
    intro ps
    induction ps with
    | nil => exact fun _ => Nat.le_refl _
    | cons p ps ih =>
      intro n; rw [List.foldl_cons]
      apply Nat.le_trans _ (ih _)
      split <;> first | exact Nat.le_max_left .. | exact Nat.le_refl _
  have width := scalar x hit
  clear scalar
  induction ms with
  | nil => contradiction
  | cons a ms ih =>
    intro n
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hit with rfl|tail
    · simp only [save,width,beq_self_eq_true,↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right n 8) (ge ms _)
    exact ih tail _

theorem Trace.scalar (h : Trace low stop ρ t live ms σ) : Scalar ms := by
  induction h with
  | done => exact fun _ h => nomatch h
  | move _ _ _ _ _ ih | save _ _ _ ih =>
    intro x hit
    rcases List.mem_cons.mp hit with rfl|tail
    · rfl
    exact ih _ tail

theorem Trace.budget {fn fr req start} (h : Trace low stop ρ t live ms σ)
    (bounds : Spill.Stage fn fr req start low stop limit)
    (le : cycleBytes .w64 ms ≤ req.stage) : Budgeted fr.stage limit ms := by
  intro x hit save
  have := need h.scalar hit save
  have := bounds.room (by omega)
  omega

end LambekX86Proof.Flat.Stitch.Copy
