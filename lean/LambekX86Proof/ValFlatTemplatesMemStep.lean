import LambekX86Proof.ValFlatTemplatesMemSimple
import LambekX86Proof.ValFlatTemplatesMemChecked

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}


variable {c : NativeLower.Ctx} {o t : NativeLower.Out} {pt : Point}
  {inst : MSSAInstr} {xs : NativeLower.Code} {s : MSSACore} {P : Post}

inductive Family : MSSAInstr → Prop where
  | load {w mode d ro dep info} : Family (.load w mode d ro dep info)
  | store {w mode x info} : Family (.store w mode x info)
  | stackAlloc {k n al d} : Family (.stackAlloc k n al d)
  | stackFree {k} : Family (.stackFree k)
  | allocCell {x z min d} : Family (.allocCell x z min d)
  | freeCell {x} : Family (.freeCell x)
  | ioEmit {x} : Family (.ioEmit x)

/-- A read-only load is the only member with a recipe. A scalar
load has a materialized home, since roLoad is excluded by scalarHome. -/
def Materialized (c : NativeLower.Ctx) (inst : MSSAInstr) :=
  ∀ x q, inst.recipe = some (x,q) → ∀ r, c.h[x]?.join ≠ some (.remat r)

theorem instrSimple (kind : Family inst) (used : Materialized c inst) :
    NativeLower.instr c inst n =
      (NativeLower.simple c inst >>= fun pre => pure {pre := pre}) := by
  cases kind <;> try rfl
  rename_i w mode d ro dep info
  cases ro <;> cases dep <;> try rfl
  have ne := used d (.roLoad w mode) rfl
  simp only [NativeLower.instr,MSSAInstr.recipe]

def clean (c : NativeLower.Ctx) := {c with liveVecs := []}

def saves (c : NativeLower.Ctx) :=
  NativeLower.concat c.outs (fun (x,r) => NativeLower.saveCode c x r)

theorem stepParts (kind : Family inst) (used : Materialized (clean c) inst)
    (point : c.points[o.site-1]? = some pt)
    (matchPt : (pt.site+1 != o.site || pt.defs != inst.defs || pt.uses != inst.uses) = false)
    (lower : NativeLower.step c o inst = .ok t) :
    ∃ loads body stores, NativeLower.reloads (clean c) = .ok loads ∧
      NativeLower.simple (clean c) inst = .ok body ∧ saves (clean c) = .ok stores ∧
      t = o.emit (loads ++ body ++ stores) := by
  have plain : NativeLower.step c o inst = (do
      let part ← NativeLower.instr (clean c) inst o.fresh
      let loads ← NativeLower.reloads (clean c)
      let s := o.emit (loads ++ part.pre)
      let s := if part.cycle.isEmpty then s else
        { ((s.emit [NativeLower.jumpTo (clean c) s.fresh]).start s.fresh).emit part.cycle with
          fresh := s.fresh+1 }
      return s.emit (← saves (clean c))) := by
    rw [NativeLower.step,point]
    dsimp only
    rw [matchPt]
    cases kind <;> rfl
  rw [plain,instrSimple kind used] at lower
  obtain ⟨_,partEq,rest⟩ := bindOk lower
  obtain ⟨body,hit,done⟩ := bindOk partEq
  cases done
  obtain ⟨loads,pre,more⟩ := bindOk rest
  obtain ⟨stores,after,eq⟩ := bindOk more
  cases eq
  refine ⟨loads,body,stores,pre,hit,after,?_⟩
  change (o.emit (loads ++ body)).emit stores = _
  simp [NativeLower.Out.emit,List.reverseAux_eq]

/-- Compose a memory instruction with its compiler-generated input
reloads and output saves. The middle rule chooses its own postcondition. -/
theorem stepBlock {loads body stores : NativeLower.Code}
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
    (syms : Symbols view l f base s) (slots : Spills fp v a c.fr)
    (inputs : Inputs fp v a s c c.ins) (nd : (c.ins.map Prod.snd).Nodup)
    (pre : NativeLower.reloads c = .ok loads)
    (middle : NativeLower.simple c inst = .ok body) (post : saves c = .ok stores)
    (win : Window view p l f i j (loads ++ body ++ stores))
    (rule : ∀ (i' j' : Nat) (b : IntRegs), NativeLower.simple c inst = .ok body → Window view p l f i' j' body →
      b.rip = pc view base i' → Loaded s c.ins a b →
      (∀ (t : IntRegs) (y : V), t.rip = pc view base j' → Code view base fp y →
        y.kernel.space.Apart →
        copyWP view l f base fp P stores t y → Block h.config fp W goal Q t y) →
      saves c = .ok stores → Window view p l f j' j stores → Block h.config fp W goal Q b v)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,init,last⟩ := win.split
  obtain ⟨_,first,core⟩ := init.split
  refine reloads ready code rip syms slots inputs nd pre first fun b here loaded =>
    rule _ _ b middle core here loaded ?_ post last
  exact fun _ _ back ok dis wp => copyBlock ready ok dis back last wp k

end LambekX86Proof.Flat.Mem
