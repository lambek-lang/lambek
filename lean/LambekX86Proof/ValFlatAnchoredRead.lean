import LambekX86Proof.ValFlatAnchoredScalar
import LambekX86Proof.ValFlatAnchoredStep

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j d : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {w : IntWidth} {mode : AddrMode} {ro dep : Bool} {info : AccessInfo}

theorem Print.normal (print : Print c op xs) (ok : Ordinary m c pt op)
    (scope : Defs.Scope c.f env (.step op n))
    (no : ¬ Alu.PureInstr op) :
    ∃ loads body saves, NativeLower.reloads c = .ok loads ∧
      NativeLower.simple c op = .ok body ∧ Hint.saves c = .ok saves ∧ xs = loads ++ body ++ saves := by
  cases print with
  | copy same =>
    obtain ⟨_,_,_,copy,_⟩ := same
    rcases copy with rfl|rfl <;> exact (no trivial).elim
  | ordinary pre code save =>
    cases code with
    | erased made home =>
      have hit := (Defs.stepped scope).1.remat _ (Defs.recipeDef made) _ (ok.home ▸ home)
      simp only [made,Option.toList_some,List.mem_singleton,Prod.mk.injEq] at hit
      cases hit.2
      exact (no (Listing.rematShape made (ok.immutable _ _ home)).1).elim
    | normal lower =>
      rw [Listing.loadPre op (by rintro _ _ rfl; exact no trivial)] at pre
      exact ⟨_,_,_,pre,lower,save,rfl⟩

theorem Print.noOutput (print : Print c op xs) (ok : Ordinary m c pt op)
    (scope : Defs.Scope c.f env (.step op n))
    (no : ¬ Alu.PureInstr op) (defs : op.defs = []) :
    ∃ loads body, NativeLower.reloads c = .ok loads ∧
      NativeLower.simple c op = .ok body ∧ xs = loads ++ body := by
  obtain ⟨loads,body,saves,pre,lower,save,rfl⟩ := print.normal ok scope no
  rw [ok.noSave (ok.defs.trans defs) save,List.append_nil]
  exact ⟨_,_,pre,lower,rfl⟩

theorem Ordinary.read (ok : Ordinary m c pt (.load w mode d ro dep info))
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.load w mode d ro dep info) n)
    (inside : Inside (.step (.load w mode d ro dep info) n) c.f.body)
    (scope : Defs.Scope c.f env (.step (.load w mode d ro dep info) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c (.load w mode d ro dep info) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ value, let t := after s (s.put d (.word value)) n []
      Edge m t s → ∀ e z, AtPoint r c pt sp entry map pt.liveOut t e z →
      e.rip = pc view r.base j → Above r.fp v z (sp+c.fr.spec.bytes) →
      r.block Q e z) : r.block Q a v := by
  obtain ⟨_,_,_,pre,lower,save,rfl⟩ := print.normal ok scope (fun h => h)
  obtain ⟨_,front,spill⟩ := cut span
  obtain ⟨_,loads,work⟩ := cut front
  refine ok.reloads old pre loads ip ?_
  intro b start loaded
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  have area := old.current.area
  have src : Mem.Sources view l r.base s.toMSSACore b c mode :=
    ok.sources regs loaded (old.rsp.symm ▸ area) old.current.image
      (fun _ h => by rw [ok.uses]; exact List.mem_append_left _ h)
  obtain ⟨dst,rd,_⟩ := ok.output (x := d) (by rw [ok.defs]; exact .head _)
  refine (LinuxBlock.ofBlock (Run.loadStep path live (rsp.symm ▸ area) old.current.code start
    (window work) expr ok.target src rd lower (Q := r.block Q) ?_)).seq (fun _ _ h => h)
  intro x value addr get _ edge _ t rip kept
  let core := s.put d (.word value)
  let result := t.set (reg dst) value.toBitVec
  have assigned : Alu.Assigned c (.load w mode d ro dep info) core b.gpr result.gpr := by
    constructor
    · intro u h
      cases List.mem_singleton.mp h
      exact ⟨dst,value,rd,by simp [core,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,mssaBits],
        Table.get_set_self ..⟩
    intro g free other
    have ne := other d (.head _) dst rd
    have both : g ≠ .r10 ∧ g ≠ .r11 := by simpa [Alu.scratchRegs] using free
    exact (Table.get_set' ..).trans ((ite_eq_right ne).trans (kept _ both.1 both.2))
  obtain ⟨post,_⟩ := ok.frame (d := result) (mem := mem) old loaded inside
    (.one d (.word value)) rfl assigned Stores.refl
  have step : stepMSSAInstr (machine m) s.toMSSACore (.load w mode d ro dep info) = some (core,[]) := by
    rw [stepMSSAInstr,addr]; simp only [bind,Option.bind_some,get]; rfl
  exact commit (path.step edge) ok.toPointOK scope ok.defs ⟨d,rfl⟩ step post assigned.1 save
    spill rip (next value edge)

end LambekX86Proof.Flat.Stitch
