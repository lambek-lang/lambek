import LambekX86Proof.EndToEndCheck
import LambekX86Proof.ValMachSource

/-! Entry resources for the nullary Linux ABI. The IO token belongs to
thread zero. It is disjoint from the initial stack token. -/
namespace LambekX86Proof.Entry
open LambekSpec LambekSpec.Passes

variable {p : Prog} {f : Func} {s₀ : ConcState} {code : List (FuncId × PhysAddr)} {start : PhysAddr}

private theorem disjoint_stack_io :
    ∃ w, PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .io 0) = some w ∧
      ∀ k, k ≠ .stackTop 0 0 → k ≠ .effect .io 0 → w.lookup k = .empty := by
  have ne : Key.stackTop 0 0 ≠ .effect .io 0 := by intro h; cases h
  have hc := WorldPerm.singleton_disjoint ne (Perm.share .one) (Perm.share .one)
  cases op : PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .io 0) with
  | none =>
    unfold PCM.Compat at hc
    change (PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .io 0)).isSome = true at hc
    rw [op] at hc
    cases hc
  | some w =>
    refine ⟨w, rfl, fun k h1 h2 => ?_⟩
    have lk := SortedFinMap.op_lookup op k
    unfold WorldPerm.stackTopPerm WorldPerm.effectPerm at lk
    rw [SortedFinMap.lookup_singleton_ne h1, SortedFinMap.lookup_singleton_ne h2,
        PCM.op_unit_left] at lk
    exact (Option.some.inj lk).symm

private theorem ioEntry {hardware k} (init : initConcState p [] code start hardware = some s₀)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(k, .effect .io)]) :
    ∃ w, InitEntryOk p f [] s₀.heap.raw [] {} (.effectPerm .io 0) w := by
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨h, hs, init⟩ := option_bind_some init
  obtain ⟨_, _, out⟩ := option_bind_some init
  cases out
  have raw : RawHeap.initStaticHeap p code start = some h.raw := ViewHeap.projectRawHeap_initStatic hs
  have stat := (StateWf.initStatics raw).heap
  obtain ⟨w, join, absent⟩ := disjoint_stack_io
  have slot (l o) := absent (.slot l o) (by intro e; cases e) (by intro e; cases e)
  refine ⟨w, ?_, .nil, ?_, ?_, ?_, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun f => absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq)⟩
  · rw [quant]
    refine ⟨?_, (fun _ m => nomatch m), fun _ m => nomatch m⟩
    intro sort v mem
    cases sort <;> cases mem
  · rw [values]; trivial
  · rw [values]; exact fun _ _ m => nomatch m
  · rw [caps]
    exact .cons (.flat rfl trivial trivial trivial) .nil (PCM.op_unit_right _)
  · refine ⟨stat.geometry, stat.statics, fun l o ne => False.elim (ne (slot l o)), ?_, ?_, ?_,
      fun f => .inl (absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq))⟩
    · exact fun l ne => False.elim (ne (absent (.baseOwn l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun l ne => False.elim (ne (absent (.stackFrame l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun r l o ne => False.elim (ne (absent (.reclaim r l o) (by intro e; cases e) (by intro e; cases e)))
  · intro l o rd
    rw [slot] at rd
    cases rd with | inl e => cases e | inr e => cases e
  · rw [caps]
    intro k c mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; trivial
    · cases tail
  · rw [caps]
    intro k c l u d n a prev next mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · rw [caps]
    intro k v fn σ mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · exact fun pid ne => False.elim (ne (absent (.poolCap pid) (by intro e; cases e) (by intro e; cases e)))
  · exact .inl (absent (.poolCap 0) (by intro e; cases e) (by intro e; cases e))
  · exact fun pid => absent (.poolDead pid) (by intro e; cases e) (by intro e; cases e)
  · exact fun pid l off => absent (.reclaim pid l off) (by intro e; cases e) (by intro e; cases e)

structure Ports (f : Func) : Prop where
  quant : f.quant = {}
  vals : f.paramVals = []
  caps : f.paramCaps = [] ∨ ∃ k, f.paramCaps = [(k, .effect .io)]
  word : ∃ w vs, f.retVals = .bits (.int w) :: vs

theorem ports (ok : entryOK p = true) : ∃ f, p.lookupFunc? p.main = some f ∧ Ports f := by
  obtain ⟨fn,hit,h⟩ := ValMach.anySome (show (p.lookupFunc? p.main).any entryPorts = true from (Bool.and_eq_true_iff.mp ok).1)
  simp only [entryPorts,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨q,v⟩,c⟩,r⟩ := h
  refine ⟨fn,hit,q,v,?_,?_⟩
  · rcases c with nil | io
    · exact .inl nil
    right
    cases e : fn.paramCaps with
    | nil => rw [e] at io; cases io
    | cons h t =>
      rw [e,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at io
      exact ⟨h.1,by rw [io.2,← io.1]⟩
  split at r <;> first | contradiction | exact ⟨_,_,by assumption⟩

theorem Ports.init (ports : Ports f) (init : initConcState p [] code start = some s₀) :
    ∃ log i w₀ w, InitEntryOk p f [] s₀.heap.raw log i w₀ w := by
  rcases ports.caps with h | ⟨_,h⟩
  · exact ⟨_,_,_,_,InitEntryOk.nullary init ports.quant ports.vals h⟩
  obtain ⟨_,ok⟩ := ioEntry init ports.quant ports.vals h
  exact ⟨_,_,_,_,ok⟩

theorem liftRaw {r} (solo : Solo.Program p) (raw : initRawState p [] code start = some r) :
    ∃ s, initConcState p [] code start = some s ∧ SoloState p s ∧ RawEquiv s r := by
  have both := Solo.init solo [] code start
  rw [raw] at both
  generalize initConcState p [] code start = x at both ⊢
  cases both with | ok h => exact ⟨_,rfl,h⟩

theorem heapEq {s : ConcState} {r : RawState} (eq : RawEquiv s r) : s.heap.raw = r.heap := by
  unfold RawEquiv projectRawState at eq
  cases h : s.threads.find? 0 <;> rw [h] at eq <;> cases eq
  rfl

theorem initRaw {h} (pos : 0 < start) (main : p.lookupFunc? p.main = some f)
    (ports : Ports f) (stat : RawHeap.initStaticHeap p code start = some h) :
    ∃ r, initRawState p [] code start = some r := by
  unfold initRawState
  rw [main,stat]
  simp [guard,pos,ports.vals,RawMachine.bindVals]

theorem staticHeap {r} (raw : initRawState p [] code start = some r) :
    0 < start ∧ RawHeap.initStaticHeap p code start = some r.heap := by
  unfold initRawState at raw
  obtain ⟨_,pos,raw⟩ := option_bind_some raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,stat,raw⟩ := option_bind_some raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  cases raw
  exact ⟨ValMach.guarded pos,stat⟩

end LambekX86Proof.Entry
