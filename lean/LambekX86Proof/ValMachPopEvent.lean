import LambekX86Proof.ValMachPrefix

/-! Freeing a stack colour is a scheduling barrier. It changes no
registers, including pointers whose blocks have just been released. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {s : MSSAState} {a : MSSAMachine} {c : Ctx} {v : Values}

theorem Scoped.prior {y : RawState} {x z : Verify.Ctx} (after : Scoped y z v)
    (env : ∃ w, WordEnv r w) (heap : Extends r.heap y.heap)
    (le : x.vs.size ≤ z.vs.size)
    (regs : ∀ i, i < x.vs.size → y.regs.find? i = r.regs.find? i) :
    Scoped r x v := by
  obtain ⟨_,env⟩ := env
  intro i lt val get
  rcases env i val get with bits|zero
  · rcases after i (Nat.lt_of_lt_of_le lt le) val ((regs i lt).trans get) with next|zero
    · exact .inl (bits.trans ((heap.bits bits).symm.trans next))
    exact .inr zero
  exact .inr zero

def popped (r : RawState) (g : RawHeap) (rest : List (Loc × Nat)) (n : Nat) :=
  {r with heap := g,hwStack := rest,stackUsed := r.stackUsed-n}

def popCtx (c : Ctx) : Ctx :=
  {c.add (.stackFree (c.frames.size-1)) with frames := c.frames.pop}

theorem popEvent {rest l n block heap} (levels : c.frames.size = r.hwStack.length)
    (slots : r.hwStack = (l,n)::rest) (get : r.heap.getBlock l = some block)
    (stack : block.isStack = true) (free : r.heap.freeBlock l = some heap) (num) :
    Obligation (model a v) v (Within s) c (finish (shadow s r num) c)
      (.stackFree (c.frames.size-1))
      (finish (shadow s (popped r heap rest n) num) (popCtx c)) := by
  have more := Extends.free free
  refine ⟨by intros; contradiction,trivial,by intro h; contradiction,?_⟩
  intro _
  refine ⟨finish (shadow s (popped r heap rest n) num) (popCtx c),
    ⟨⟨?_,by intro h; contradiction,rfl⟩,(fun h => ⟨more.code.trans h.1,h.2⟩),?_⟩,rfl⟩
  case refine_2 =>
    intro he
    change c.epoch + 1 = c.epoch at he
    omega
  change Emits _ _ _ _ _
  intro t same _
  have mem : t.heap = r.heap := congrArg (fun z : MSSAState => z.heap) same
  have pos : t.stackSlots = colours r.hwStack := congrArg (fun z : MSSAState => z.stackSlots) same
  let dst := {t.toMSSACore with heap,stackSlots := colours rest,stackUsed := t.stackUsed-n}
  refine ⟨dst,[],?_,?_,⟨(fun _ h => nomatch h),?_⟩,rfl⟩
  · rw [stepMSSAInstr,MSSACore.pop,levels,pos,slots,mem]
    simp only [colours,List.length_cons,Nat.add_sub_cancel,beq_self_eq_true,get,
      Option.bind_eq_bind,Option.bind_some,stack,Bool.and_self,guard,↓reduceIte,free,Option.pure_def]
    rfl
  · rw [List.append_nil]
    have eq := congrArg (fun z : MSSAState =>
      {z with heap,stackSlots := colours rest,stackUsed := z.stackUsed-n}) same
    exact eq
  intro i _ old
  rw [← mem] at more
  exact Extends.word (s := t.toMSSACore) (t := dst) more rfl old

end LambekX86Proof.ValMach
