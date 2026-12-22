import LambekX86Proof.ValMachFreeStep
import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachRefine

/-! Synchronize a heap release after completing its incoming block. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {low : Nat}
variable {p : Prog} {types : RawProgTypes} {r root : RawState} {s : MSSAState}
  {a : MSSAMachine} {ptr base mem : Nat}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {f : Func} {e : Expr}
  {plan : CertLivePlan} {lp : Labels} {R : RawState → MSSAState → Prop}

theorem Current.free (h : Current p types a r s c x low u.tmp)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (loc : Located p types a.stackLimit plan r c lp)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (pc : r.expr = .step (.mem (.freeCell ptr base mem)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z)
    (next : ∀ {out : RawState} {t : MSSAState} {d l}, Located p types a.stackLimit plan out d lp →
      out.ioLog = t.ioLog → Current p types a out t d l low u.tmp → Retains c s t → Flow env f x c r s l d out t →
      out.expr = e → Verify.verifyExpr env f l out.expr = some y → checkExpr d u out.expr t.expr = some z →
      ∃ k, Replay (source p types a.stackLimit) a R out t k) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨l,act,body⟩ := option_bind_some valid
  have ty := act
  rw [Verify.step] at ty
  have frame := freeFrame ty
  rw [pc] at chk
  obtain ⟨d,rest,check,ready,checked⟩ := freeChecked chk
  obtain ⟨m,path,done,log,site,_,machine,saved,calls,tag,cap,pres,stored,reset⟩ := h.flush check
  have cur : Current p types a r m d x low u.tmp := reset m.expr
  have obs := running h.raw cur.run log h.mmio
  apply trail.zip path.star io cur.run h.raw (k := 0)
  have placement : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  simp only [RawMachine.transition,pc,h.table,RawMachine.memory,Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  cases result
  rw [RawMachine.release] at run
  obtain ⟨⟨k,off⟩,read,run⟩ := option_bind_some run
  cases off <;> try contradiction
  obtain ⟨val,raw,valEq⟩ := option_bind_some read
  cases val <;> try contradiction
  cases valEq
  obtain ⟨b,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have stack := eq_of_beq (Bool.and_eq_true_iff.mp (guarded gd)).2
  obtain ⟨g,free,run⟩ := option_bind_some run
  cases run
  have targetStep := cur.freeStep stored width ready pc raw get stack free done
  have more := Extends.free free
  let out := {r with expr := e,heap := g}
  let target := {m with expr := rest,heap := g}
  have adv : Advance (source p types a.stackLimit) r out {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  have clear : d.pending = .nil ∧ d.effects = [] ∧ d.epoch = 0 := by
    obtain ⟨_,_,real⟩ := h.model
    obtain ⟨_,block⟩ := real.equations
    exact cleared (block.scan check)
  have storage : Storage d.frames.size out target.toMSSACore := {stored with heap := rfl}
  have bank : Bank l d out target.toMSSACore low u.tmp :=
    (cur.toLocal.bank.extendHeap stored.heap more).change frame.vs rfl rfl rfl rfl rfl
  have child : Current p types a out target d l low u.tmp :=
    ⟨bank.localState clear storage log,safe,cur.table,cur.run,cur.mmio,cur.quiet,storage.lag,
      cur.roots,cur.range,cur.caps⟩
  have holds : Retains d m target := by
    intro i hit
    obtain ⟨_,_,real⟩ := cur.model
    have read := real.available i hit
    rw [read]
    obtain ⟨_,get,bits⟩ := option_bind_some read
    have ext : Extends m.heap g := stored.heap.symm ▸ more
    exact Option.bind_eq_some_iff.mpr ⟨_,get,ext.bits bits⟩
  have cursor := loc.step site adv pc rfl rfl
  have flow : Flow env f x c r s l d.child out target := by
    have keep : Captures x d r l d.child out := by
      rcases ValMach.child d 0 with hit|hit <;> rw [hit] <;>
        exact ⟨rfl,by rw [frame.vs]; exact Nat.le_refl _,fun _ _ => rfl,more,fun _ h => h⟩
    refine ⟨cap.trans keep,rfl,rfl,machine,rfl,rfl,saved,frame.control,
      (childTag _ _).trans tag,⟨rfl,calls⟩,?_⟩
    rintro ⟨ft,eq,src⟩
    rw [pc] at src
    obtain ⟨_,get,_,child⟩ := src.step_inv
    rw [act] at get
    cases get
    exact ⟨ft,eq.trans (cap.trans keep).ft.symm,child⟩
  obtain ⟨_,tail⟩ := next (t := target) cursor log (child.descend 0) (pres.trans holds cap.ready)
    flow rfl body checked
  exact .sync obs adv targetStep tail

end LambekX86Proof.ValMach
