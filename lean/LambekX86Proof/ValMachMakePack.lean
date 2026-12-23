import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachSlotList
import LambekX86Proof.ValMachPackLive
import LambekX86Proof.ValMachIdentity

/-! The selected instructions install the tag first. Freshness makes
this register independent of all reads and writes of the payload. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {r : RawState} {x y z : Verify.Ctx} {c : Ctx} {xs ds : List Nat}
  {vs : List RawVal} {rs : RegEnv} {tag : Option Nat} {i : Nat}

theorem Captures.child {t : Ctx} {out : RawState} {e : Expr}
    (cap : Captures x c r y t out) (i : Nat) :
    Captures x c r y (t.child i) {out with expr := e} := by
  rcases ValMach.child t i with same|same <;> rw [same] <;> exact {cap with}

theorem Batch.make (tags : Segment x z tag.toList) (names : Segment z y ds)
    (src : Sources r x xs vs)
    (fits : xs.length ≤ ds.length)
    (bind : RawMachine.bindVals r.regs ds
      (vs ++ List.replicate (ds.length-vs.length) (.word 0)) = some rs) :
    let t := tag.toList.foldl (fun u j => u.add (.movImm (UInt64.ofNat i) j)) c
    let dest := {r with regs := rs}
    Batch x c r y (packed t xs ds) (match tag with
      | none => dest
      | some j => RawMachine.put dest j (RawMachine.num i)) := by
  have endSize := Nat.le_of_eq names.size.symm
  cases tag with
  | none =>
    have same := tags.size
    change z.vs.size = x.vs.size at same
    have ids := names.names
    rw [same] at ids endSize
    exact .pack src ids endSize fits bind
  | some d =>
    have fresh : d = x.vs.size := (List.cons.inj tags.names).1
    have lt : d < z.vs.size := by
      rw [tags.size,fresh]
      exact Nat.lt_succ_self _
    have absent : d ∉ ds := by
      rw [names.names]
      intro mem
      obtain ⟨j,_,eq⟩ := List.mem_range'.mp mem
      rw [eq] at lt
      exact Nat.not_lt_of_ge (Nat.le_add_right ..) lt
    have start := Nat.le_of_eq fresh.symm
    apply (Batch.slot (x := x) (c := c) (r := r) (val := .word (.ofNat i))
      (i := .movImm (.ofNat i) d) (w := .ofNat i) start lt rfl (.word rfl)
      (fun _ _ _ _ eq => .literal eq)).trans
    exact Batch.pack (src.weaken start lt) names.names endSize fits (bindBefore bind absent)

variable {p : Prog} {types : RawProgTypes} {s : MSSAState} {env : Verify.Env}
  {a : MSSAMachine} {f : Func} {e : Expr} {u last : Cursor}

variable {low : Nat}

theorem Current.make {k ps pv w tok zs cs}
    (h : Current p types a r s c x low u.tmp) (idx : Verify.index p = some env)
    (closed : p.hasExtern = false) (trace : Traced env f c x r.expr)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.mkPack k ps i pv w tag ds tok xs zs cs)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some last) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some last ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨_,arm,_,_,_,_,get,hit,ty,args,tags,names⟩ := packTypes mem
  have legal := (Verify.Static.pack_valid idx (h.safe.packs idx) get).2 arm (memOfGet hit)
  have live := trace.physicalArgs args (packArgs legal ty)
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  cases select
  have go := step
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,lengths,run⟩ := option_bind_some run
  have sizes := guarded lengths
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at sizes
  have fits := Nat.le_trans sizes.2 (Nat.le_of_eq sizes.1.symm)
  obtain ⟨_,read,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨regs,set,out⟩ := option_bind_some bind
  cases out
  cases run
  cases result
  obtain ⟨_,words⟩ := h.words
  have batch := Batch.make (i := i) (c := c) tags names
    (Sources.ofValues words h.aliases live read) fits set
  cases tag <;>
    refine ⟨_,_,_,rfl,(batch.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,⟨h.raw,step,h.mmio,List.prefix_refl _⟩,
      Nat.le_succ _,tail,next,?_,fun _ _ loc => loc.step batch.same
        (choice := {}) ⟨h.raw,step,h.mmio,List.prefix_refl _⟩ pc rfl rfl⟩
  all_goals
    refine Flow.instr pc rfl rfl act ?_ rfl rfl rfl rfl
      (names.ctrl.trans tags.ctrl) ((childTag _ _).trans batch.tag)
    exact batch.cap.child 0

end LambekX86Proof.ValMach
