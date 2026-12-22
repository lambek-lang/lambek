import LambekX86Proof.ValMachFreeType
import LambekX86Proof.ValMachCall
import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachAddress

/-! Releasing an allocation observes the block identity of a machine
pointer. Only the word case uses live address resolution. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx checkExpr)

variable {c : Ctx} {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {a : MSSAMachine} {j base mem low high : Nat} {rest : MSSAExpr} {e : Expr}
  {x : Verify.Ctx} {g : RawHeap} {l : Loc} {b : AllocBlock}

theorem freeChecked {u z m}
    (chk : checkExpr c u (.step (.mem (.freeCell j base mem)) e) m = some z) :
    ∃ t rest, c.flush m = some (t,.step (.freeCell (t.reg j)) rest) ∧
      t.available [t.reg j] = true ∧ checkExpr t.child u e rest = some z := by
  rw [checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,b⟩,scan,chk⟩ := option_bind_some chk
  cases b <;> try contradiction
  obtain ⟨_,test,next⟩ := option_bind_some chk
  obtain ⟨eq,ready⟩ := Bool.and_eq_true_iff.mp (guarded test)
  rw [eq_of_beq eq] at scan
  exact ⟨_,_,scan,ready,next⟩

theorem Current.freeStep (h : Current p types a r s c x low high)
    (st : Storage c.frames.size r s.toMSSACore) (width : p.wordWidth = .w64)
    (ready : c.available [c.reg j] = true) (pc : r.expr = .step (.mem (.freeCell j base mem)) e)
    (raw : r.regs.find? j = some (.ptr l 0)) (get : r.heap.getBlock l = some b)
    (stack : b.isStack = false) (free : r.heap.freeBlock l = some g)
    (done : s.expr = .step (.freeCell (c.reg j)) rest) :
    MSSAStep a s {s with expr := rest, heap := g} := by
  obtain ⟨v,words,real⟩ := h.model
  have hit := materialized ready _ (.head _)
  obtain ⟨val,mach,bits⟩ := option_bind_some (real.available _ hit)
  have same := h.routed.known.alias h.aliases hit raw mach
  have resolved : (match val with
      | .word w => resolvePtr s.heap w
      | _ => some val) = some (.ptr l 0) := by
    cases val with
    | ptr k i =>
      obtain ⟨rfl,rfl⟩ := same _ _ _ _ rfl rfl
      rfl
    | word w =>
      have live : b.alive = true := by
        unfold RawHeap.freeBlock at free
        simp only [get] at free
        split at free <;> try contradiction
        exact (by assumption : b.alive = true ∧ b.isStatic = false).1
      have wf := h.safe.geometry
      rw [width] at wf
      obtain ⟨z,word⟩ := Verify.ptrWord_of_geom (off := 0) wf get (h.safe.freePositive h.raw pc raw get)
      have eq := Option.some.inj bits
      rw [words.alias h.aliases] at eq
      rcases words j _ raw with addr|bad
      · have valEq := Option.some.inj (addr.symm.trans (bitsOfPtrWord word))
        rw [st.heap,eq,valEq]
        exact resolvePtr_ptrWord wf (fun _ found => by cases found.symm.trans get; exact live) word
      cases bad
    | _ => cases bits
  have released : s.toMSSACore.free (c.reg j) = some {s.toMSSACore with heap := g} := by
    rw [st.heap] at resolved
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_,mach,Option.bind_eq_some_iff.mpr ⟨.ptr l 0,?_,?_⟩⟩
    · rw [st.heap]
      cases val <;> exact resolved
    simp only [Option.bind_eq_bind,Option.bind_some,st.heap,get,stack,
      Bool.not_false,guard,↓reduceIte,free,Option.pure_def]
  simp only [MSSAStep,stepMSSA,h.run,MSSACore.transition,done,stepMSSAInstr,released,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,List.append_nil]

end LambekX86Proof.ValMach
