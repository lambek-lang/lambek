import LambekX86Proof.ValFlatAnchoredArmSpan
import LambekX86Proof.ValFlatAnchoredArmFrame
import LambekX86Proof.ValFlatAnchoredChoose

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing Ctrl
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {map : HeapMap} {v : V}
  {sp i j off arm rank hops : Nat} {f : FlatFunc} {mem : f ∈ l.funcs} {active : MSSAState → Post}
  {bs : List NativeBlock} {env : NativeLower.Scope} {out : NativeLower.Out} {q : MachCond}
  {es : List MSSAExpr} {ls regs : List Nat} {xs loads : NativeLower.Code} {e : MSSAExpr}

theorem Hint.PointOK.fork (ok : Hint.PointOK m c pt) (arch : c.arch = .x86_64)
    (fn : c.f.id = f.native.id) (uses : pt.uses = q.uses) (defs : pt.defs = [])
    (path : Reached view l m r.base s) (eval : evalMachCond s.toMSSACore q = some arm)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (reload : NativeLower.reloads c = .ok loads) (span : AtCode (r.context f mem) i j loads)
    (ip : a.rip = pc view r.base i)
    (fork : ForkAt (r.context f mem) bs c env out q es ls xs off j rank hops)
    (sub : regs ⊆ pt.liveOut)
    (next : ∀ id, ls[arm]? = some id → ∀ dest n h, Trail (r.context f mem) bs id dest n h →
      ∀ b y, AtPoint r c pt sp entry map regs {s with expr := e} b y →
      b.rip = pc view r.base dest → Above r.fp v y (sp+c.fr.spec.bytes) →
      r.block (r.resume active s) b y ∧
        (Earlier rank hops n h → r.Fragment active s b y)) : r.Fragment active s a v := by
  obtain ⟨pre,front,tail,here,seq⟩ := fork.here
  let site := Current.site r s sp f mem
  let plan := planFor f.native.id bs tail
  have targets : AllLabels site.ctx plan ls := by
    intro id hit
    obtain ⟨off,_,_,target,_⟩ := here.book.entry old.current.code (fork.members hit)
    exact ⟨off,target⟩
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  apply ok.reloads old reload span ip
  intro b start loaded
  have regsAt : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  have reads := ok.condition regsAt loaded uses
  have chosen := Branch.dispatchChoice arch fn reads targets eval fork.lower
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have room := (old.current.setup (f := f) (mem := mem) (ctx := c) path arch rfl rfl rsp).room
  refine .done (Branch.execute here seq fork.members chosen start room
    (fun _ h => old.current.tables rsp h) ?_ ?_)
  · intro id pick dest n h trail u g y same writes
    obtain ⟨frame,above⟩ := ok.armFrame (d := ⟨u,pc view r.base dest,g⟩)
      old loaded same writes defs e sub
    exact (next _ pick _ _ _ trail _ _ frame rfl above).1
  intro id pick dest n h trail earlier
  obtain ⟨frame,above⟩ := ok.armFrame (f := f) (mem := mem)
    (d := {b with rip := pc view r.base dest}) old loaded (.refl _) .refl defs e sub
  exact (next _ pick _ _ _ trail _ _ frame rfl above).2 earlier

end LambekX86Proof.Flat.Stitch
