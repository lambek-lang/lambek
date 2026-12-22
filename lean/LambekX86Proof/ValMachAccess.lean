import LambekX86Proof.ValMachAddress
import LambekX86Proof.ValMachOutput

/-! A checked scalar access is a required operation even if its result
is dead. The machine may form the address using a folded LEA or slot. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {s t b : MSSAState} {c : Ctx} {v : Values} {a : MSSAMachine}
  {p k off x d l j : Nat} {w : IntWidth} {g : RawHeap} {bs : List UInt8}
  {i : MSSAInstr}

theorem Addresses.transport {u : World} (addr : Addresses c v u.state.toMSSACore)
    (same : At u t) : Addresses c v t.toMSSACore := by
  have heap : t.heap = u.state.heap := by
    have eq := congrArg (fun z : MSSAState => z.heap) same
    exact eq
  have slots : t.stackSlots = u.state.stackSlots := by
    have eq := congrArg (fun z : MSSAState => z.stackSlots) same
    exact eq
  exact ⟨by rw [heap,slots]; exact addr.stack,addr.base,addr.sib,by rw [heap]; exact addr.rip⟩

theorem storeView (put : s.heap.writeBytes l j bs = some g) :
    (finish {s with heap := g} c).view = (finish s c).view := by
  obtain ⟨old,new,ed⟩ := ViewHeap.written put
  have ext := Extends.write put
  have bases : (fun k => mssaBits g (.ptr k 0)) = (fun k => mssaBits s.heap (.ptr k 0)) := by
    funext k
    rw [mssaBits,mssaBits]
    by_cases id : k = l
    · subst k
      obtain ⟨_,same,base,size⟩ := ext.blocks _ _ ed.get
      rw [ed.edit.atKey] at same
      cases same
      rw [ed.edit.atKey,ed.get]
      simp only [Option.bind_eq_bind,Option.bind_some,base,size]
    rw [ed.edit.other _ id]
  exact Prod.ext rfl (Prod.ext ext.statics bases)

theorem requiredAccess (eq : Equation v false (fun _ => True) i)
    (fact : ∀ d, i.defs = [d] → Fact v d i) (required : i.pureRemovable = false)
    (event : Event (model a v) v false (finish s c) i (finish t c))
    (keep : Within b (finish s c) → Within b (finish t c))
    (view : (finish t c).view = (finish s c).view) :
    Obligation (model a v) v (Within b) c (finish s c) i (finish t (c.add i)) := by
  have quiet : (Ctx.barrier i).toNat = 0 := by
    have h : c.epoch = c.epoch + (Ctx.barrier i).toNat := event.2.2
    exact Nat.add_left_cancel (h.symm.trans (Nat.add_zero _).symm)
  refine ⟨fact,eq,by simp [delay,required],fun _ => ⟨_,⟨event,keep,fun _ => view⟩,?_⟩⟩
  rw [finish,finish,quietEpoch c i quiet]
  split
  · rename_i yes
    rw [yes]
    exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩
  · rename_i no
    rw [Bool.eq_false_iff.mpr no]
    rfl

theorem Addresses.read (addr : Addresses c v s.toMSSACore)
    (wf : s.heap.wellFormed .w64 = true)
    (get : s.heap.readBytes l j w.byteWidth = some bs)
    (bits : mssaBits s.heap (.ptr l j) = some (v (c.reg p) + UInt64.ofNat off))
    (decode : decodeWidth w bs = some (v d)) (k : Nat) :
    Obligation (model a v) v (Within b) c (finish s c)
      (.load w (c.addr p off) d (c.readOnly p k) (c.dep p || c.dep d) (c.info p off))
      (finish s (c.load p k off d w)) := by
  refine requiredAccess trivial ?_ rfl ⟨?_,fun _ => rfl,rfl⟩ (fun h => h) rfl
  · intro j hd
    cases hd
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro _ h; cases h; rfl
  apply emitsWord (d := d) rfl
  intro t same inp
  have access := addr.transport (u := finish s c) same
  have regs : Inputs v t.toMSSACore (c.addr p off).regs := by
    intro i mem
    exact inp i (List.mem_append_left _ mem)
  have heap : t.heap = s.heap := by
    have eq := congrArg (fun z : MSSAState => z.heap) same
    exact eq
  rw [← heap] at wf get bits
  rw [stepMSSAInstr,access.addr regs]
  simp only [Option.bind_eq_bind,Option.bind_some,load wf get bits decode]
  rfl

theorem Addresses.write {dst : Ctx} (addr : Addresses c v s.toMSSACore)
    (wf : s.heap.wellFormed .w64 = true)
    (put : s.heap.writeBytes l j (encodeWidth w (v x)) = some g)
    (bits : mssaBits s.heap (.ptr l j) = some (v (c.reg p) + UInt64.ofNat off)) :
    let i := MSSAInstr.store w (c.addr p off) x (c.info p off)
    Obligation (model a v) v (Within b) dst (finish s dst) i (finish {s with heap := g} (dst.add i)) := by
  dsimp only
  have more := Extends.write put
  refine requiredAccess trivial (by intros; contradiction) rfl
    ⟨?_,by intro h; contradiction,rfl⟩ (fun h => ⟨more.code.trans h.1,h.2⟩) (storeView put)
  change Emits _ _ _ _ _
  intro t same inp
  have access := addr.transport (u := finish s dst) same
  have heap : t.heap = s.heap := by
    have eq := congrArg (fun z : MSSAState => z.heap) same
    exact eq
  rw [← heap] at wf put bits more
  have pos : 0 < (encodeWidth w (v x)).length := by cases w <;> exact Nat.zero_lt_succ _
  have resolved := store (s := t.toMSSACore) wf put pos bits
  change Inputs v _ ((c.addr p off).regs ++ [x]) at inp
  have regs : Inputs v t.toMSSACore (c.addr p off).regs :=
    fun i mem => inp i (List.mem_append_left _ mem)
  refine ⟨{t.toMSSACore with heap := g},[],?_,?_,⟨(fun _ h => nomatch h),?_⟩,rfl⟩
  · simp only [stepMSSAInstr,access.addr regs,resolved,inp x (List.mem_append_right _ (.head _)),
      Option.bind_eq_bind,Option.bind_some,put]
    rfl
  · rw [List.append_nil]
    have eq := congrArg (fun z : MSSAState => {z with heap := g}) same
    exact eq
  intro i _ old
  exact Extends.word (s := t.toMSSACore) (t := {t.toMSSACore with heap := g}) more rfl old

end LambekX86Proof.ValMach
