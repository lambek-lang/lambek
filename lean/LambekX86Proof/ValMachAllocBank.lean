import LambekX86Proof.ValMachOriginBirth
import LambekX86Proof.ValMachAllocInfo
import LambekX86Proof.ValMachCurrent

/-! A refused allocation clobbers a fresh physical register. On success
the same register becomes available to the continuation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {s : MSSAState} {t : MSSACore}
  {c : Ctx} {x y : Verify.Ctx} {low high len ptr al k j : Nat} {n : UInt64}
  {v : Values} {a : MSSAMachine}

theorem Attempt.preserve (tryAlloc : Attempt c.frames.size r s.toMSSACore len ptr al k n out t)
    (st : Storage c.frames.size r s.toMSSACore) (fresh : c.ready.get ptr = none)
    (old : Available c v s.toMSSACore) : Available c v t := by
  intro i hit
  have ne : i ≠ ptr := by intro eq; subst i; rw [fresh] at hit; contradiction
  obtain ⟨_,get,bits⟩ := option_bind_some (old _ hit)
  rw [MSSACore.word,tryAlloc.other i ne,get,tryAlloc.storage.heap]
  rw [st.heap] at bits
  exact tryAlloc.heap.bits bits

theorem Attempt.declined (tryAlloc : Attempt c.frames.size r s.toMSSACore len ptr al k n r t)
    (st : Storage c.frames.size r s.toMSSACore) (fresh : c.ready.get ptr = none)
    (old : Bank x c r s.toMSSACore low high)
    (grow : x.vs.size ≤ y.vs.size) (bound : y.vs.size ≤ low) :
    Bank y c r t low high := by
  refine ⟨old.aliases,old.bound.change rfl grow,old.words,bound,old.room,?_,?_⟩
  · intro j hit val get
    rw [tryAlloc.other j (by intro eq; subst j; rw [fresh] at hit; cases hit)] at get
    exact (old.origin j hit val get).transport grow (fun _ _ => rfl)
  intro v hv
  obtain ⟨w,fill,tr,facts,av⟩ := old.known v (hv.before grow)
  exact ⟨w,fill,tr,facts,tryAlloc.preserve st fresh av⟩

def granted (c : Ctx) (j len ptr : Nat) :=
  (c.bind [ptr]).add (.movReg (c.reg j) len)

theorem Attempt.granted {z : Verify.Ctx} {l addr}
    (tr : Attempt c.frames.size r s.toMSSACore len ptr al k n out t)
    (st : Storage c.frames.size r s.toMSSACore) (fresh : c.ready.get ptr = none)
    (old : Bank x c r s.toMSSACore low high)
    (bound : y.vs.size ≤ low) (seg : Segment x z [len,ptr,al]) (lt : z.vs.size ≤ y.vs.size)
    (zero : c.runtime al = false) (log : out.ioLog = s.ioLog)
    (clean : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (read : RawMachine.word r j = some n) (live : j < x.vs.size)
    (regs : out.regs = (born r len ptr al l n).regs)
    (bits : mssaBits out.heap (.ptr l 0) = some addr)
    (hit : t.regs.find? ptr = some (.ptr l 0))
    (range : RawRange r low) :
    let d := ValMach.granted c j len ptr
    Local a out ⟨t,s.ioLog,s.mmioLog⟩ d y low high ∧ Captures x c r y d out ∧ RawRange out low := by
  let m : MSSAState := ⟨t,s.ioLog,s.mmioLog⟩
  let u := c.bind [ptr]
  let op := MSSAInstr.movReg (c.reg j) len
  have made := birth seg zero old.aliases old.bound old.words tr.heap bits regs
  have ids := seg.names
  have sz := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids sz
  have ll : len < low := by omega
  have pl : ptr < low := by omega
  obtain ⟨aliases,ft,ready,_⟩ := stable u op
  have grow := Nat.le_trans seg.grow lt
  have origin : Known y u out t := old.origin.born seg lt regs hit tr.other
  have routed : Routed y u out t := .reset origin clean
  refine ⟨⟨made.aliases.change aliases ft rfl,made.bound.change aliases lt,made.words,
    routed.add (allocatedLength seg lt regs),bound,old.room,?_⟩,⟨ft,grow,made.captures.regs,tr.heap,?_⟩,?_⟩
  · intro v hv
    obtain ⟨prev,le,pe⟩ := made.before v (hv.before lt)
    obtain ⟨w,fill,tracks,facts,av⟩ := old.known v prev
    have length := (fill.source len ll).trans le
    have address := (fill.source ptr pl).trans pe
    have src := (fill.scoped old.fits prev).word old.aliases old.bound read live
    have act : Arithmetic w op := .mov (length.trans src.symm)
    have root : Tracks u w out :=
      tracks.replace rfl rfl (by have eq := congrArg RawState.hwStack tr.raw; exact eq) tr.heap
    have facts : Facts u w := {facts with}
    have base : Block (model a w) w (Within m) ⟨m,0⟩ (finish m u) u := by
      have ep : u.epoch = 0 := clean.2.2
      rw [finish,ep]
      exact Block.empty facts rfl ⟨rfl,rfl⟩ clean.1 clean.2.1 ep
    refine ⟨w,fill,root.regular facts act.equation act.regular (act.nostack a m),⟨t.attempts,?_⟩,?_⟩
    · have eq := Storage.shadow (s := m) tr.storage log
      rw [show (⟨t,s.ioLog,s.mmioLog⟩ : MSSAState) = m from rfl,eq]
      exact base.add act.obligation
    intro i get
    by_cases id : i = ptr
    · subst i
      change t.word ptr = _
      rw [MSSACore.word,hit,tr.storage.heap,address]
      exact bits
    rw [show (ValMach.granted c j len ptr).ready = c.ready.put ptr () from ready,
      Verify.Table.get_put_ne _ _ id] at get
    exact tr.preserve st fresh av i get
  · intro i get
    rw [show (ValMach.granted c j len ptr).ready = u.ready from ready]
    exact readyBind c [ptr] i get
  intro i val h
  rw [regs] at h
  exact (((range.put ll).put pl).put (d := al) (by omega)) i val h

end LambekX86Proof.ValMach
