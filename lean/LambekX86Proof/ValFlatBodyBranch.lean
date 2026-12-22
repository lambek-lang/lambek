import LambekX86Proof.ValFlatBody
import LambekX86Proof.ValFlatTemplatesCtrl

/-! Reload and dispatch with the selected virtual arm fixed by the
replay edge. The native destination may be a forwarded label. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a : IntRegs} {v : V} {f : FlatFunc} {mem : f ∈ l.funcs}
  {active : MSSAState → Post} {i j : Nat}

theorem Fragment.dispatch {ctx : NativeLower.Ctx} {pt img root map}
    {q : MachCond} {arms : List MSSAExpr} {p : Plan} {ls loads xs}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .branch q arms)
    (state : r.Physical ctx.f pt ctx.fr img root map t a v)
    (pos : Position m.arch ctx.f t.expr pt.site)
    (point : (liveness m.arch ctx.f)[pt.site]? = some pt)
    (mapped : ¬Pending v ((a.gpr.get .rsp).toNat-headroom))
    (image : Ctrl.Mapped (r.context f mem) (a.gpr.get .rsp) v)
    (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (assignment : q.uses ⊆ pt.liveIn → Assignments ctx pt q)
    (syms : Mem.Symbols view l f r.base t.toMSSACore)
    (labels : AllLabels (r.context f mem) p ls)
    (reloads : NativeLower.reloads ctx = .ok loads)
    (lower : NativeLower.dispatch ctx q ls = .ok xs)
    (layout : Layout (r.context f mem) p j)
    (span : AtCode (r.context f mem) i j (loads ++ p.finish xs))
    (ip : a.rip = pc view r.base i)
    (tail : ∀ arm body, evalMachCond t.toMSSACore q = some arm →
      LambekSpec.listGet arms arm = some body →
      Reached view l m r.base {t with expr := body} →
      (∃ site, Position m.arch ctx.f body site) →
      ∀ regs id off u flags y, Reads ctx t.toMSSACore regs q → ls[arm]? = some id →
      Ctrl.Target (r.context f mem) (p.dest id) off → Keeps regs u →
      Ctrl.Changes (a.gpr.get .rsp) v y →
      Ambient r.fp r.x.frames r.x.rsp ((a.gpr.get .rsp).toNat-headroom) t.ioLog y →
      r.Fragment active {t with expr := body} ⟨u,pc view r.base off,flags⟩ y) :
    r.Fragment active t a v := by
  rw [expr] at pos
  have operands : q.uses ⊆ pt.liveIn := by
    intro x h
    apply List.mem_append_left
    apply List.mem_eraseDups.mpr
    rw [(pos.branch point).1]
    exact h
  refine Fragment.branch path live expr ?_
  intro arm body eval chosen reach
  refine .ofBlock (dispatch_reloaded (state.classify.resolve_right mapped) image arch owner
    (assignment operands) syms labels eval reloads lower layout span ip ?_)
  intro regs id off u flags y reads select target keep changes
  exact .done (tail arm body eval chosen reach (pos.arm chosen) regs id off u flags y
    reads select target keep changes (state.ambient.branch changes))

/-- Installing the lexical join does not consume any physical bytes.
The continuation supplies the first physical attempt. -/
theorem Fragment.jp {fn : MSSAFunc} {key ps body next site}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .jp key ps body next) (src : fn ∈ m.funcs)
    (sub : Inside t.expr fn.body) (pos : Position m.arch fn t.expr site)
    (f : FlatFunc) (mem : f ∈ l.funcs) (env : NativeLower.Scope) (id : Nat)
    (tail : let out := Ctrl.install t key ps body next
      Reached view l m r.base out → Position m.arch fn next (site+1) →
      out.joins.find? key = some ((ps.map Prod.fst,body),t.loopTarget) →
      (env.joins.put key (id,ps)).get key = some (id,ps) →
      (∀ j ∈ joinIds body ++ joinIds next, out.joins.find? j = t.joins.find? j ∧
        (env.joins.put key (id,ps)).get j = env.joins.get j) →
      r.Fragment active out a v) : r.Fragment active t a v := by
  rw [expr] at pos sub
  obtain ⟨step,put,link,keep⟩ := jp_step (c := r.context f mem) src sub live expr env id
    (machine m).stackLimit
  have edge : Edge m (Ctrl.install t key ps body next) t := Edge.ordinary step (by
    rintro ⟨_,_,eq,_⟩
    rw [expr] at eq
    contradiction)
  exact Fragment.prepend (.single edge) (tail (path.step edge) pos.jp put link keep)

end LambekX86Proof.Flat.Stitch.Run
