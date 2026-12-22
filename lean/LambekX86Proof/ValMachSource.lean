import LambekX86Proof.ValMachInit
import LambekSpec.Soundness

/-! Source progress at the fixed choices used by the target. The allocation
premise is needed only for an explicitly placed stack block. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {p : Prog} {types : RawProgTypes} {r : RawState}

/-- Retain the typed ghost model via the Solo projection. -/
def Safe (p : Prog) (types : RawProgTypes) (r : RawState) : Prop :=
  ∃ ct s, TypesAgree ct types ∧ SoloState p s ∧ RawEquiv s r ∧ ConcStateWf p ct s

private theorem reserveCode {ww h start ss g}
    (ok : RawHeap.reserve ww h start ss = some g) : g.codeAddrs = h.codeAddrs := by
  induction ss generalizing h start with
  | nil => cases ok; rfl
  | cons s ss ih =>
    rw [RawHeap.reserve] at ok
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    have eq := ih ok
    exact eq

private theorem installCode {ww h ss g}
    (ok : RawHeap.install ww h ss = some g) : g.codeAddrs = h.codeAddrs := by
  induction ss generalizing h with
  | nil => cases ok; rfl
  | cons s ss ih =>
    rw [RawHeap.install] at ok
    iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
    have eq := ih ok
    exact eq

theorem initCode {args code start} (h : initRawState p args code start = some r) :
    r.heap.codeAddrs = code := by
  unfold initRawState at h
  iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,heap,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  unfold RawHeap.initStaticHeap at heap
  split at heap
  · contradiction
  · rename_i result
    split at heap
    · cases heap
      obtain ⟨_,res,ins⟩ := option_bind_some result
      exact (installCode ins).trans (reserveCode res)
    contradiction

theorem Safe.init {args code start f log i w₀ w}
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (build : RawProgTypes.build p = some types) (addr : CodeAddrsOk p code)
    (main : p.lookupFunc? p.main = some f)
    (raw : initRawState p args code start = some r)
    (entry : InitEntryOk p f args r.heap log i w₀ w) (caps : IsaFeat → Bool) :
    Safe p types { r with caps } := by
  obtain ⟨ct,col⟩ := (collectRawProgTypes_iff p).mpr ⟨_,build⟩
  have yes : ∃ s, initConcState p args code start = some s := by
    have sim := Solo.init solo args code start
    rw [raw] at sim
    cases ic : initConcState p args code start with
    | none => rw [ic] at sim; cases sim
    | some s => exact ⟨s,rfl⟩
  obtain ⟨s,ic⟩ := yes
  obtain ⟨ss,proj⟩ := init_solo_sim solo ic raw
  have ic' : initConcState p args code start caps = some {s with caps} := by
    unfold initConcState at ic ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ic ⊢
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := ic
    exact ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩
  obtain ⟨t,get,live,safe⟩ := ss.thread
  have eq := initCode raw
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  refine ⟨ct,{s with caps},collectRawProgTypes_agree col build,
    ⟨solo,t,get,{live with},safe⟩,?_,initConcState_wf ver col ic' ?_ main entry⟩
  · unfold RawEquiv projectRawState
    dsimp only
    rw [get]
    rfl
  · change s.heap.raw.codeAddrs = code at eq
    change CodeAddrsOk p s.heap.raw.codeAddrs
    rw [eq]
    exact addr

def Placement (p : Prog) (r : RawState) (c : RawChoice) : Prop :=
  match r.expr with
  | .step (.mem (.pushStack n a ..)) _ =>
    ∀ addr, c.allocAddr = some addr → (r.heap.allocBlock p.wordWidth addr n a true).isSome = true
  | _ => True

private theorem admissible {s : ConcState} {c : RawChoice} (ss : SoloState p s)
    (proj : RawEquiv s r) (run : r.status = .running) (ok : Placement p r c) :
    AdmissibleChoice p s c.toSolo := by
  have running : s.status = .running := by
    rw [proj.status] at run
    cases h : s.status <;> rw [h] at run <;> first | rfl | cases run
  obtain ⟨t,get,live,safe⟩ := ss.thread
  obtain ⟨done,joined⟩ := live.ready running
  refine ⟨running,t,get,live.tid,done,joined,?_⟩
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  unfold Placement at ok
  change (match t.expr with
    | .step (.mem (.pushStack n a ..)) _ =>
      ∀ addr, c.allocAddr = some addr → (s.heap.raw.allocBlock p.wordWidth addr n a true).isSome = true
    | _ => True) at ok
  split
  · rename_i eq
    rw [eq] at safe
    cases safe.1
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rename_i eq
    rw [eq] at ok
    exact ok
  · trivial

theorem Safe.step (h : Safe p types r) (closed : p.hasExtern = false)
    (run : r.status = .running) (limit : Nat) {c : RawChoice} (ok : Placement p r c) :
    ∃ r', RawMachine.transition p types zeroMmio noRawExtern limit c r = some r' ∧
      Safe p types r' := by
  obtain ⟨ct,s,agree,ss,proj,wf⟩ := h
  have ad := admissible ss proj run ok
  obtain ⟨u,ev,go,wf'⟩ := stepConc_sound (mmio := zeroMmio) (limit := limit) (ext := noExtern)
    wf (ExternContract.closed closed) ad
  have sim := stepRaw_solo_sim agree ss proj ad.1 zeroMmio limit c
  rw [go,stepRaw,run] at sim
  cases act : RawMachine.transition p types zeroMmio noRawExtern limit c r with
  | none => rw [act] at sim; cases sim
  | some y =>
    rw [act] at sim
    cases sim with
    | ok ss' proj' => exact ⟨_,rfl,ct,u,agree,ss',proj',wf'⟩

end LambekX86Proof.ValMach
