import LambekX86Proof.ValFlatAnchoredSiteSave
import LambekX86Proof.ValFlatAnchoredFree

/-! What a suspended continuation can observe across an ordinary site.
User stores may change a caller's locals. Private machine cells are
framed whenever they lie outside the writable blocks. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

inductive Mutation (fp : Footprint) (limit : Nat) (h : RawHeap) (map : HeapMap) :
    RawHeap → HeapMap → Prop
  | same : Mutation fp limit h map h map
  | write {g l off bs} (step : h.writeBytes l off bs = some g) : Mutation fp limit h map g map
  | push {g addr n a} (step : h.allocBlock .w64 addr n a true = some (h.nextLoc,g))
      (bound : addr + max 1 n ≤ limit) : Mutation fp limit h map g map
  | pop {g l b} (step : h.freeBlock l = some g) (live : Live h l b)
      (bound : b.baseAddr + max 1 b.size ≤ limit) : Mutation fp limit h map g map
  | alloc {g updated} (ext : Extension fp h map g updated) : Mutation fp limit h map g updated
  | release {g l base len} (out : BlockRelease h g l map base len) :
      Mutation fp limit h map g (map.put l none)

structure Change (fp : Footprint) (limit top : Nat) (h : RawHeap) (map : HeapMap) (v : V)
    (g : RawHeap) (updated : HeapMap) (y : V) : Prop where
  heap : Mutation fp limit h map g updated
  frame : ∀ {kind la bs}, limit ≤ la → la + List.length bs ≤ top →
    Protected h map la (la + List.length bs) →
    PointsTo v.kernel.space fp v.mem kind la bs → PointsTo y.kernel.space fp y.mem kind la bs

variable {fp : Footprint} {limit top : Nat} {h g : RawHeap} {map updated : HeapMap} {v y z : V}

theorem Change.above (post : Mutation fp limit h map g updated) (keep : Above fp v y limit) :
    Change fp limit top h map v g updated y := ⟨post,fun lo _ _ => keep lo⟩

theorem Change.before (post : Change fp limit top h map y g updated z) (keep : Above fp v y limit) :
    Change fp limit top h map v g updated z :=
  ⟨post.heap,fun lo hi safe held => post.frame lo hi safe (keep lo held)⟩

theorem Mutation.bits (change : Mutation fp limit h map g updated) : KeepsBits h g := by
  cases change with
  | same => exact fun _ b hit => ⟨b,hit,rfl,rfl⟩
  | push step _ => exact .alloc step
  | write step => exact (Replacement.write step).bits
  | pop step _ _ => exact (Replacement.free step).bits
  | alloc ext => exact ext.bits
  | release out => exact (Replacement.free out.free).bits

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs}
  {sp i j : Nat} {n : MSSAExpr} {env : RegAlloc.Env} {op : MSSAInstr}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}

def Resumes (r : Run view l m) (c : NativeLower.Ctx) (pt : Point) (sp j : Nat)
    (entry : IntRegs) (map : HeapMap) (s : MSSAState) (v : V) (n : MSSAExpr) (Q : Post) :=
  ∀ (t : MSSAState) updated b y, Edge m t s → t.expr = n →
    Unchanged s.toMSSACore t.toMSSACore →
    AtPoint r c pt sp entry updated pt.liveOut t b y →
    b.rip = pc view r.base j →
    Change r.fp (sp+c.fr.spec.bytes) r.x.rsp s.heap map v t.heap updated y → r.block Q b y

theorem Ordinary.arithmetic (ok : Ordinary m c pt op)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op n) (inside : Inside (.step op n) c.f.body)
    (family : Alu.PureInstr op) (scope : Defs.Scope c.f env (.step op n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (lower : Print c op xs) (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i) (next : Resumes r c pt sp j entry map s v n Q) :
    r.block Q a v := by
  refine ok.scalar path live expr inside family scope old lower span ip ?_
  intro core effect edge b y frame rip keep
  refine next _ _ b y edge rfl ?_ frame rip (.above ?_ keep)
  · generalize op.defs = ds at effect
    cases effect <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  generalize op.defs = ds at effect
  cases effect <;> exact .same

end LambekX86Proof.Flat.Stitch
