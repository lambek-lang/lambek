import LambekX86Proof.ValFlatAnchoredUnwind

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}

variable {dest : Destination}

theorem Running.gap (run : Running r dest fn fr sp caller entry target s v)
    (cur : Current r fn fr sp map s v) :
    PrivateRange s.heap (sp+fr.spec.bytes) ((caller.gpr.get .rsp).toNat+8) := by
  intro i b live stack j left right
  rcases run.cover i b live stack with hi|⟨k,cost,hit⟩
  · exact .inr (Nat.le_trans hi left)
  obtain ⟨off,b',get,h,_,base,_,cover,pow⟩ := cur.area.locals.slot _ _ _ hit
  cases Option.some.inj (h.1.symm.trans live.1)
  have room := (LocalLayout.fromFrame (checkFlatX86_iff.mp r.valid).1 cur.area.plan).1
  obtain ⟨_,find,_,bound,_⟩ := room.slot cover pow
  cases Option.some.inj (get.symm.trans find)
  left; rw [base,Nat.add_assoc] at right
  exact Nat.lt_of_lt_of_le right (Nat.add_le_add_left (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_max_right ..) _) bound) sp)

theorem Running.mapped (run : Running r dest fn fr sp caller entry target s v)
    (cur : Current r fn fr sp map s v) :
    v.kernel.stack.low * pageBytes ≤ (caller.gpr.get .rsp).toNat :=
  cur.ambient.reservation.word cur.guard (by have := run.act.geom.hi; omega) run.link.slot

theorem Running.preserved (run : Running r dest fn fr sp caller entry target s v)
    (cur : Current r fn fr sp map s v)
    (post : Change r.fp (sp+fr.spec.bytes) r.x.rsp s.heap map v g updated y) :
    Activation r.fp r.x.rsp fr sp caller entry y ∧
    Link r dest caller fn.abi target g y := by
  have mapped := run.mapped cur
  have before := run.act.geom.hi
  refine ⟨{run.act with linked := ?_},run.link.move (post.preserved cur.part before mapped)⟩
  intro on
  obtain ⟨addr,hi,read⟩ := run.act.linked on
  have pad := run.act.aligned
  have room := run.act.bound
  have near : v.kernel.stack.low * pageBytes ≤ (entry.gpr.get .rbp).toNat := by
    unfold pageBytes at *
    omega
  have keep := post.preserved cur.part hi near
  exact ⟨addr,hi,keep.frame (Nat.le_refl _) (by rw [toBytes8]; omega)
    ((run.gap cur).sub hi (by rw [toBytes8]; omega)) read⟩

theorem Running.step (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (cur : Current r fn fr sp map s v) (expr : s.expr = .step op e)
    (edge : Edge m t s) (eq : Unchanged s.toMSSACore t.toMSSACore)
    (post : Change r.fp (sp+fr.spec.bytes) r.x.rsp s.heap map v t.heap updated y) :
    Running r (continuation r t.callStack) fn fr sp caller entry target t y := by
  obtain ⟨act,link⟩ := run.preserved cur post
  rw [← eq.stack] at link
  exact ⟨eq.live.trans run.live,eq.fn.trans run.id,act,link,edge.coverage run.live expr run.cover,
    by rw [eq.stack]; exact run.outer⟩

theorem Running.above (run : Running r dest fn fr sp caller entry target s v)
    (keep : Above r.fp v y (sp+fr.spec.bytes)) :
    Running r dest fn fr sp caller entry target s y :=
  {run with act := run.act.above keep
            link := run.link.above (fun lo => keep (Nat.le_trans run.act.geom.hi lo))}

theorem Running.control (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (keep : Above r.fp v y (sp+fr.spec.bytes))
    (status : t.status = s.status) (id : t.funcId = s.funcId)
    (stack : t.callStack = s.callStack) (slots : t.stackSlots = s.stackSlots)
    (heap : t.heap = s.heap) :
    Running r (continuation r t.callStack) fn fr sp caller entry target t y := by
  have after := run.above keep
  refine ⟨status.trans run.live,id.trans run.id,after.act,?_,?_,?_⟩
  · rw [stack,heap]; exact after.link
  · rw [slots,heap]; exact run.cover
  rw [stack]; exact run.outer

end LambekX86Proof.Flat.Stitch
