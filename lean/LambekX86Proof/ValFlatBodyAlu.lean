import LambekX86Proof.ValFlatBody
import LambekX86Proof.ValFlatTemplatesAlu

/-! Composition for a pure scalar site after source reloads. Derive
input liveness from the numbered tree and pass the next site to the
continuation. Register-only literals can also run on a pending page. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a : IntRegs} {v : V} {f : FlatFunc} {mem : f ∈ l.funcs}
  {active : MSSAState → Post} {i j : Nat}

theorem Fragment.pureSite {ctx : NativeLower.Ctx} {pt img root map}
    {op : MSSAInstr} {next : MSSAExpr} {xs : NativeLower.Code}
    {regs : FileRegs} {flags : _root_.X86.Flags}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .step op next) (family : PureInstr op)
    (p : r.Physical ctx.f pt ctx.fr img root map t a v)
    (pos : Position m.arch ctx.f t.expr pt.site)
    (point : (liveness m.arch ctx.f)[pt.site]? = some pt)
    (sub : Inside t.expr ctx.f.body)
    (mapped : ¬Pending v ((a.gpr.get .rsp).toNat-headroom))
    (arch : ctx.arch = .x86_64) (sp : regs.get .rsp = a.gpr.get .rsp)
    (placed : ∀ x ∈ args op, ∀ loc w, (homes ctx.f)[x]?.join = some loc →
      HomeRel r.fp v a t.toMSSACore ctx.fr (a.gpr.get .rsp).toNat w loc →
      ∃ z, ctx.reg x = .ok (.x86Gpr z) ∧ Usable z ∧ regs.get (reg z) = w)
    (output : Outputs ctx op)
    (sep : needsTemp op = true → ∀ loc b, Live t.heap loc b → ∀ n,
      HeapMap.holds b (map loc) n →
      n < (regs.get .rsp).toNat + ctx.fr.temp ∨ (regs.get .rsp).toNat + ctx.fr.temp + 8 ≤ n)
    (lower : NativeLower.simple ctx op = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (tail : ∀ core, stepMSSAInstr (machine m) t.toMSSACore op = some (core,[]) →
      Reached view l m r.base (after t core next []) → Position m.arch ctx.f next (pt.site+1) →
      ∀ u y flags, PurePost (r.context f mem) ctx op t.toMSSACore core [] map regs u v y →
        Ambient r.fp r.x.frames r.x.rsp ((u.get .rsp).toNat-headroom) t.ioLog y →
        r.Fragment active (after t core next []) ⟨u,pc view r.base j,flags⟩ y) :
    r.Fragment active t ⟨regs,pc view r.base i,flags⟩ v := by
  rw [expr] at pos sub
  obtain ⟨uses,_,_,child⟩ := pos.step point
  have operands : ∀ x ∈ args op, x ∈ pt.liveIn := by
    intro x h
    apply List.mem_append_left
    apply List.mem_eraseDups.mpr
    rw [uses]
    unfold args at h
    split at h
    · contradiction
    exact h
  have ordinary : ¬Replay.UsesChoice op := by
    cases op <;> first | contradiction | exact fun h => h.elim
  refine Fragment.instr path live expr ordinary ?_
  intro core log step reach
  refine .ofBlock (stepPureInstr_flat (c := r.context f mem)
    (p.classify.resolve_right mapped) p.raw arch path.located.caps sp
    (by rw [sp]; exact p.aligned) (by rw [sp]; exact p.below)
    family sub operands placed output sep lower span step ?_)
  intro u y fl post
  cases post.silent
  refine .done (tail core step reach child u y fl post ?_)
  rw [post.rsp,sp]
  have dirty := post.writes
  rw [sp] at dirty
  exact p.ambient.dirty dirty

theorem Fragment.literalReturn {word : UInt64} {x : MVReg} {xs abi}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .step (.movImm word x) (.ret (x :: xs) abi))
    (root : t.callStack = []) (trace : TraceRel v t.ioLog)
    (span : AtCode (r.context f mem) i j
      (NativeLower.literal (.x86Gpr .rax) word.toNat ++ NativeLower.retCode .x86_64))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (up : a.gpr.get .rsp + 8#64 = stackAt r.x.rsp 0)
    (slot : ReturnSlot r.fp v (a.gpr.get .rsp) (pc view r.base 63)) :
    r.Fragment active t a v := by
  let next := after t (t.put x (.word word)) (.ret (x :: xs) abi) []
  have step : Edge m next t := Edge.instr live expr rfl (fun h => h.elim)
  have read : next.word x = some word := by
    change ((t.regs.insert x (.word word)).find? x >>= mssaBits t.heap) = some word
    rw [LambekSpec.SortedMap.find?_insert_same]
    rfl
  obtain ⟨mid,mov,last⟩ := cut span
  obtain ⟨regs,rip,flags⟩ := a
  dsimp only at ip
  subst rip
  have work := Effect.literal regs .rax word.toNat
  rw [show BitVec.ofNat 64 word.toNat = word.toBitVec from
    (BitVec.ofNat_toNat 64 word.toBitVec).trans (BitVec.setWidth_eq _)] at work
  refine Fragment.prepend (.single step) (Fragment.seq
    (P := r.Fragment active next) (.ofBlock ?_) (fun _ _ h => h))
  refine work flags mov code (fun _ _ => .done ?_)
  exact Fragment.root (path.step step) live (x := x) (xs := xs) (ports := abi) rfl root
    (by simpa only [next,after,List.append_nil] using trace) read (Table.get_set_self ..)
    last code rfl rfl up slot

end LambekX86Proof.Flat.Stitch.Run
