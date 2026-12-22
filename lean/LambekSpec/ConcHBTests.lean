import LambekSpec.ConcHB

namespace LambekSpec.ConcHBTests
open Conc

private def trace : List TraceEvent := [
  ⟨⟨0,.spawn 2⟩,.empty⟩, ⟨⟨0,.spawn 1⟩,.empty⟩, ⟨⟨1,.atomicStore 3 8 4 .release 7⟩,.empty⟩,
  ⟨⟨2,.atomicLoad 3 8 4 .acquire 7⟩,.empty⟩, ⟨⟨2,.ret⟩,.empty⟩, ⟨⟨0,.join 2⟩,.empty⟩,
  ⟨⟨1,.fence .globalExpedited⟩,.empty⟩, ⟨⟨0,.pure⟩,.empty⟩]

theorem acrossThreads : HB trace 0 7 := by
  have po : Order trace 0 0 1 := Order.po (Nat.lt_succ_self _) rfl rfl rfl
  have child : Order trace 0 1 2 := Order.spawn (Nat.lt_succ_self _) rfl rfl rfl
  have sync : Order trace 0 2 3 := Order.relAcq (Nat.lt_succ_self _) rfl rfl
    ⟨⟨3,8,4,7⟩,.acquire,rfl,rfl,.inl ⟨.release,rfl,rfl⟩⟩
  have ret : Order trace 0 3 4 := Order.po (Nat.lt_succ_self _) rfl rfl rfl
  have wait : Order trace 0 4 5 := Order.join (Nat.lt_succ_self _) rfl rfl rfl
  have enter : Order trace 0 5 6 := Order.globalBarrier (Nat.lt_succ_self _) rfl rfl (.inr rfl)
  have leave : Order trace 0 6 7 := Order.globalBarrier (Nat.lt_succ_self _) rfl rfl (.inl rfl)
  exact .inl (po.trans (child.trans (sync.trans (ret.trans (wait.trans (enter.trans leave))))))

theorem noReverse : ¬HB trace 7 0 := fun h => Nat.lt_asymm acrossThreads.lt h.lt

private def fenced : List TraceEvent := [
  ⟨⟨1,.fence (.mem .release .system)⟩,.empty⟩, ⟨⟨1,.atomicStore 3 8 4 .relaxed 9⟩,.empty⟩,
  ⟨⟨2,.atomicLoad 3 8 4 .relaxed 9⟩,.empty⟩, ⟨⟨2,.fence (.mem .acqRel .system)⟩,.empty⟩]

theorem fencedAppend (tail : List TraceEvent) : HB (fenced ++ tail) 0 3 := by
  apply HB.mono_append
  exact .inl (.edge ⟨by decide,_,_,rfl,rfl,.acqFence
    ⟨2,_,⟨3,8,4,9⟩,.relaxed,by decide,by decide,rfl,rfl,rfl,rfl,
      .inr ⟨0,1,_,.relaxed,.inl ⟨rfl,rfl⟩,by decide,by decide,rfl,rfl,rfl⟩⟩ rfl⟩)

private def atoms : List TraceEvent := [
  ⟨⟨0,.promoteAtomic 4 0 8 12 1⟩,.empty⟩, ⟨⟨1,.atomicRmw 4 0 8 .acqRel 1 2⟩,.empty⟩,
  ⟨⟨2,.atomicCas 4 0 8 .acqRel .relaxed true 2 3⟩,.empty⟩,
  ⟨⟨3,.atomicCas 4 0 8 .seqCst .seqCst true 3 4⟩,.empty⟩, ⟨⟨0,.fence (.mem .seqCst .system)⟩,.empty⟩]

theorem atomicChain : HB atoms 0 4 := by
  have a : Order atoms 0 0 1 := Order.relAcq (Nat.lt_succ_self _) rfl rfl
    ⟨⟨4,0,8,1⟩,.acqRel,rfl,rfl,.inl ⟨.release,rfl,rfl⟩⟩
  have b : Order atoms 0 1 2 := Order.relAcq (Nat.lt_succ_self _) rfl rfl
    ⟨⟨4,0,8,2⟩,.acqRel,rfl,rfl,.inl ⟨.acqRel,rfl,rfl⟩⟩
  have c : Order atoms 0 2 3 := Order.relAcq (Nat.lt_succ_self _) rfl rfl
    ⟨⟨4,0,8,3⟩,.seqCst,rfl,rfl,.inl ⟨.acqRel,rfl,rfl⟩⟩
  have d : Order atoms 0 3 4 := Order.sc (Nat.lt_succ_self _) rfl rfl rfl rfl
  exact .inl (a.trans (b.trans (c.trans d)))

theorem failedCas : atomicWrite (.atomicCas 4 0 8 .seqCst .acquire false 9 0) = none ∧
    isSC (.atomicCas 4 0 8 .seqCst .acquire false 9 0) = false ∧
    atomicRead (.atomicCas 4 0 8 .seqCst .acquire false 9 0) = some (⟨4,0,8,9⟩,.acquire) :=
  ⟨rfl,rfl,rfl⟩

-- A timestamp on another range cannot supply a read.
theorem differentRange : ¬RelAcq [] 0 1 ⟨⟨1,.atomicStore 3 8 4 .release 7⟩,.empty⟩
    ⟨⟨2,.atomicLoad 3 9 4 .acquire 7⟩,.empty⟩ := by
  rintro ⟨_,_,r,_,⟨_,w,_⟩ | ⟨_,_,_,_,_,_,_,get,_⟩⟩
  · cases r; cases w
  · cases get

private def send : TraceEvent := ⟨⟨1,.atomicStore 3 8 4 .release 7⟩,.empty⟩
private def receive (ord : SyncOrder) : TraceEvent := ⟨⟨2,.atomicLoad 3 8 4 ord 7⟩,.empty⟩
private def independent : TraceEvent := ⟨⟨2,.ordLoad 2 0 1⟩,.empty⟩
private def dependent : TraceEvent := ⟨⟨2,.ordLoad 2 0 1⟩,.singleton (2,0) 1⟩
private def write : TraceEvent := ⟨⟨1,.ordStore 2 0 1 1⟩,.empty⟩

theorem acquireOrdersIndependent :
    HB [send,receive .acquire,independent] 0 2 := by
  apply Or.inl
  exact .trans (j := 1) (Order.relAcq (by decide) rfl rfl
    ⟨⟨3,8,4,7⟩,.acquire,rfl,rfl,.inl ⟨.release,rfl,rfl⟩⟩) (Order.po (by decide) rfl rfl rfl)

theorem acquireFenceOrdersIndependent :
    HB [send,receive .relaxed,⟨⟨2,.fence (.mem .acquire .system)⟩,.empty⟩,independent] 0 3 := by
  apply Or.inl
  exact .trans (j := 2) (.edge ⟨by decide,_,_,rfl,rfl,.acqFence
    ⟨1,_,⟨3,8,4,7⟩,.relaxed,by decide,by decide,rfl,rfl,rfl,rfl,
      .inl ⟨.release,rfl,rfl⟩⟩ rfl⟩) (Order.po (by decide) rfl rfl rfl)

private def afterRead (dep : View) := [write,send,receive .relaxed,
  ⟨⟨2,.ordLoad 2 0 1⟩,dep⟩,independent]
private def consume := afterRead (.singleton (2,0) 1)

theorem consumeOrdersDependent : HB consume 0 3 := by
  exact .inr ⟨[write,send,receive .relaxed],dependent,[independent],rfl,rfl,
    ⟨1,send,rfl,.inr (Order.po (by decide) rfl rfl rfl),2,receive .relaxed,⟨3,8,4,7⟩,.relaxed,
      by decide,by decide,rfl,rfl,rfl,rfl,.inl ⟨.release,rfl,rfl⟩⟩,
    write,2,0,1,1,0,rfl,rfl,by decide,by decide,by decide,by decide +kernel⟩

private theorem localOnly {dep : View} {o i j} (p : Order (afterRead dep) o i j) (src : i ≤ 1) : j ≤ 1 := by
  induction p with
  | trans _ _ left right => exact right (left src)
  | @edge i j edge =>
    obtain ⟨_,x,y,hx,hy,why⟩ := edge
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hy
    change j < 5 at lt
    by_cases small : j ≤ 1
    · exact small
    have left : x.tid = 1 ∧ (∀ t, x.action ≠ .spawn t) ∧ scPublish x.action = false ∧
        x.action ≠ .fence .globalExpedited := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> cases hx <;> exact ⟨rfl,(by intro t h; cases h),rfl,(by intro h; cases h)⟩
    have right : y.tid = 2 ∧ (∀ t, y.action ≠ .join t) ∧ acquireFence y.action = false ∧
        y.action ≠ .fence .globalExpedited ∧
        (∀ a d, atomicRead y.action = some (a,d) → acquires d = false) := by
      have : j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl <;> cases hy <;>
        exact ⟨rfl,(by intro t h; cases h),rfl,(by intro h; cases h),by intro _ _ h; cases h <;> rfl⟩
    exfalso
    cases why with
    | po h => cases left.1.symm.trans (h.trans right.1)
    | spawn h => exact left.2.1 _ h
    | join h => exact right.2.1 _ h
    | sc h _ => cases h.symm.trans left.2.2.1
    | acqFence _ h => cases h.symm.trans right.2.2.1
    | globalBarrier h => exact h.elim left.2.2.2 right.2.2.2.1
    | relAcq h =>
      obtain ⟨a,d,rd,gain,_⟩ := h
      cases gain.symm.trans (right.2.2.2.2 a d rd)

private theorem noIndependent {dep : View} {i j} (src : i ≤ 1) (dst : 1 < j)
    (empty : ∀ y, (afterRead dep)[j]? = some y → y.dep = .empty) : ¬HB (afterRead dep) i j := by
  rintro (path | ⟨pre,y,rest,eq,rfl,_,_,l,_,_,ts,b,_,_,_,_,pos,seen⟩)
  · exact Nat.not_lt_of_le (localOnly path src) dst
  have get : (afterRead dep)[pre.length]? = some y := by
    rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [empty y get] at seen
  exact Nat.not_lt_of_le seen pos

theorem relaxedNoDirect : ¬HB consume 1 2 :=
  noIndependent (by decide) (by decide) (by intro y h; cases h; rfl)

theorem relaxedNoIndependent : ¬HB (afterRead .empty) 1 3 :=
  noIndependent (by decide) (by decide) (by intro y h; cases h; rfl)

theorem relaxedConflict : ¬TraceDRF (afterRead .empty) := by
  intro drf
  have unordered : ¬HB (afterRead .empty) 0 3 :=
    noIndependent (by decide) (by decide) (by intro y h; cases h; rfl)
  exact unordered (drf 0 3 (by decide) write independent 2 0 rfl rfl
    ⟨.write,.read,⟨rfl,by decide,by decide,rfl⟩,⟨rfl,by decide,by decide,rfl⟩,.inl rfl⟩)

theorem consumeDoesNotCompose : ¬HB consume 0 4 :=
  noIndependent (by decide) (by decide) (by intro y h; cases h; rfl)

private def storeBarrier : TraceEvent := ⟨⟨1,.fence (.mem .storeStore .system)⟩,.empty⟩

private def storeTrace := [write,storeBarrier,⟨⟨1,.atomicStore 3 8 4 .relaxed 7⟩,.empty⟩,
  receive .acquire,independent]

theorem storeBarrierPublishesWrite : HB storeTrace 0 4 := by
  apply Or.inl
  exact .trans (j := 3) (Order.relAcq (by decide) rfl rfl
    ⟨⟨3,8,4,7⟩,.acquire,rfl,rfl,.inr ⟨1,2,_,.relaxed,
      .inr ⟨⟨write,rfl,rfl⟩,rfl,storeBarrier,.system,by decide,rfl,rfl,rfl⟩,
      by decide,by decide,rfl,rfl,rfl⟩⟩) (Order.po (by decide) rfl rfl rfl)

theorem storeBarrierRejectsReadOrigin :
    ¬FenceAt (⟨⟨1,.ordLoad 2 0 1⟩,.empty⟩ :: storeTrace) 0 1 2 write := by
  rintro (⟨eq,_⟩ | ⟨⟨_,get,w⟩,_⟩)
  · cases eq
  cases get
  cases w

theorem storeBarrierOnly :
    releaseFence (.fence (.mem .storeStore .system)) = false ∧
    scPublish (.atomicLoad 1 0 1 .seqCst 1) = false ∧
    scPublish (.atomicCas 1 0 1 .seqCst .seqCst false 1 0) = false := ⟨rfl,rfl,rfl⟩

private def storeEvent : ConcEvent := ⟨1,.ordStore 2 4 4 9⟩
private def loadEvent : ConcEvent := ⟨2,.ordLoad 2 7 2⟩

theorem writeRead : ConflictingOrdinary storeEvent loadEvent 2 7 :=
  ⟨.write,.read,⟨rfl,by decide +kernel,by decide +kernel,rfl⟩,
    ⟨rfl,by decide +kernel,by decide +kernel,rfl⟩,.inl rfl⟩

theorem writeWrite : ConflictingOrdinary storeEvent ⟨2,.ordStore 2 6 8 10⟩ 2 6 :=
  ⟨.write,.write,⟨rfl,by decide +kernel,by decide +kernel,rfl⟩,
    ⟨rfl,by decide +kernel,by decide +kernel,rfl⟩,.inr rfl⟩

theorem freeRead : ConflictingOrdinary ⟨0,.free 2 true⟩ loadEvent 2 8 :=
  ⟨.write,.read,⟨rfl,rfl⟩,⟨rfl,by decide +kernel,by decide +kernel,rfl⟩,.inl rfl⟩

theorem pastEnd : ¬ConflictingOrdinary storeEvent loadEvent 2 8 := by
  rintro ⟨_,_,⟨_,_,hi,_⟩,_,_⟩
  exact Nat.lt_irrefl 8 hi

theorem readRead : ¬ConflictingOrdinary loadEvent loadEvent 2 7 := by
  rintro ⟨_,_,⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩,w⟩
  cases w <;> contradiction

theorem actionFields : Footprint.ofAction storeEvent.action = { writes := [(2,4,4)] } ∧
    Footprint.ofAction (.alloc 5 128 8 false) = { allocs := [5] } ∧
    Footprint.ofAction (.fence .compiler) = { isEffect := true } := by decide +kernel

theorem overlap : ¬IndependentEvents storeEvent loadEvent :=
  fun h => h.2.no_conflict 2 7 writeRead

theorem spawnJoin : ¬IndependentEvents ⟨0,.spawn 2⟩ ⟨1,.join 2⟩ :=
  fun h => h.2.children 2 (.inl (.head _)) (.inr (.head _))

theorem freeEmpty : ¬IndependentEvents ⟨0,.free 2 false⟩ ⟨1,.ordLoad 2 8 0⟩ :=
  fun h => h.2.leftLife 2 (.inl (.head _)) (.inr ⟨8,0,.inl (.head _)⟩)

theorem allocFree : ¬IndependentEvents ⟨0,.alloc 2 128 8 false⟩ ⟨1,.free 2 true⟩ :=
  fun h => h.2.leftLife 2 (.inr (.head _)) (.inl (.inl (.head _)))

theorem barrierEffect : ¬IndependentEvents ⟨0,.pure⟩ ⟨1,.fence .globalExpedited⟩ :=
  fun h => Bool.noConfusion h.2.rightLocal

open Footprint in
theorem adjacent : (ofAction (.ordStore 2 4 4 9)).Disjoint (ofAction (.ordLoad 2 8 3)) :=
  store_load_disjoint 9 (.inr (.inr (Nat.le_refl 8)))

theorem adjacentNoConflict (l b : Nat) :
    ¬ConflictingOrdinary storeEvent ⟨2,.ordLoad 2 8 3⟩ l b :=
  adjacent.no_conflict l b

private def names := (Naming.swapLoc 2 7).comp (Naming.swapTid 4 9)

theorem swapBoth : names.mapVal (.ptr 2 5) = .ptr 7 5 ∧ names.tidIso.fwd 4 = 9 ∧
    names.tidIso.inv (names.tidIso.fwd 9) = 9 ∧ names.mapVal (.word 4) = .word 4 :=
  ⟨rfl,rfl,names.tidIso.left_inv 9,rfl⟩

theorem roundTrip (v : RawVal) : names.symm.mapVal (names.mapVal v) = v := names.mapVal_inv v

theorem swapSelf : (Naming.swapLoc 3 3).mapVal (.ptr 3 2) = .ptr 3 2 := rfl

private def result (l : Loc) : ConcOutcome :=
  .halted [.ptr l 8,.word 2,.zeroSlot] [2,7] [.store .u64 2 7]

theorem renamed : NamingEquiv (result 2) (result 7) := ⟨names,rfl⟩
theorem outcomeRoundTrip : NamingEquiv (result 7) (result 7) := renamed.symm.trans renamed

/-! Each of two threads allocates once. The result is thread zero's
location. The second allocation gets name 1 regardless of schedule, so
the square needs different residual events and a nonidentity naming. -/
namespace Allocators

inductive State where
  | start | first0 | first1 | done (loc : Loc)

def allocEvent (tid l : Nat) : ConcEvent := ⟨tid,.alloc l (8+8*l) 8 false⟩

inductive Step : State → ConcEvent → State → Prop where
  | left : Step .start (allocEvent 0 0) .first0
  | right : Step .start (allocEvent 1 0) .first1
  | thenRight : Step .first0 (allocEvent 1 1) (.done 0)
  | thenLeft : Step .first1 (allocEvent 0 1) (.done 1)

def rename (η : Naming) : State → State
  | .done l => .done (η.locIso.fwd l)
  | s => s

def Sim (η : Naming) (s t : State) := rename η s = t

theorem simulation : Simulation Step Sim where
  refl s := by cases s <;> rfl
  symm := by
    intro η s t h
    change rename η s = t at h
    subst t
    cases s with
    | done l => exact congrArg State.done (η.locIso.left_inv l)
    | _ => rfl
  comp := by
    intro η θ s t u h k
    unfold Sim at h k
    subst u t
    cases s <;> rfl
  transfer := by
    intro η s t c x h step
    unfold Sim at h
    subst t
    refine ⟨c,x,.id,?_,?_⟩
    · cases step <;> constructor
    · cases x <;> rfl

def Independent (a b : ConcEvent) := a.tid ≠ b.tid

theorem coverage : PeakCoverage Step Sim Independent := by
  intro s x y a b first second
  cases first <;> cases second <;> try exact .inl ⟨.id,rfl⟩
  · exact .inr (by intro h; cases h)
  · exact .inr (by intro h; cases h)

theorem diamond : LocalDiamond Step Sim Independent := by
  intro s x y a b first second ind
  cases first <;> cases second <;> try exact False.elim (ind rfl)
  · exact ⟨_,_,_,_,.swapLoc 0 1,.thenRight,.thenLeft,rfl⟩
  · exact ⟨_,_,_,_,.swapLoc 0 1,.thenLeft,.thenRight,rfl⟩

def observe : State → Option ConcOutcome
  | .done l => some (.halted [.ptr l 0] [] [])
  | _ => none

theorem observations : TerminalObservations Step Sim observe where
  terminal := by
    intro s o c t out step
    cases step <;> cases out
  respects := by
    intro η s t a b h left right
    unfold Sim at h
    subst t
    cases s <;> cases left
    cases right
    rfl

theorem twoSchedules :
    NamingEquiv (.halted [.ptr 0 0] [] []) (.halted [.ptr 1 0] [] []) :=
  diamond_confluence simulation coverage diamond observations (simulation.refl .start)
    (.cons .left (.cons .thenRight .nil)) (.cons .right (.cons .thenLeft .nil)) rfl rfl

end Allocators
end LambekSpec.ConcHBTests
