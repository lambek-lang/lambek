import LambekX86Proof.ValFlatAnchoredInvoke

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v u y z : V}
  {sp j : Nat} {map : HeapMap} {p : U64} {word : UInt64} {n : MSSAExpr}
theorem Output.Writes.keepsLow (w : Output.Writes r.fp r.x.frames p y u) :
    Below r.fp y u (p.toNat-32) := by
  induction w with
  | refl => exact fun _ h => h
  | grow _ step ih => exact fun le h => step.keep (ih le h)
  | put _ lo _ apart _ ih =>
    exact fun le h => (ih le h).store_outside apart (.inl (Nat.le_trans le lo))

private theorem nearSub {x y n : Nat} (le : x ≤ y) (small : n ≤ pageBytes) :
    x ≤ y-n+pageBytes := by omega


theorem Stub.bounds (stub : Stub r fn fr s map sp j v y p) :
    32 ≤ p.toNat ∧ r.base+view.baseVaddr+view.textBytes.length ≤ p.toNat-32 := by
  have cur := stub.current
  have := cur.below.gap cur.guard (by omega)
  have := stub.write.accessed
  have := r.image.parsed.afterText
  rw [r.image.parsed.size]
  unfold pageBytes at *
  omega

theorem Stub.afterOutput (stub : Stub r fn fr s map sp j v y p)
    (code : Code view r.base r.fp z)
    (writes : Output.Writes r.fp r.x.frames p y u) (send : Output.Sent r.fp u z)
    (mem : z.mem = u.mem) (res : Reservation r.fp u r.x.frames r.x.rsp (p.toNat-32))
    (mapped : u.kernel.stack.low * pageBytes ≤ p.toNat)
    (trace : ∃ tr, soloTraceOk tr = true ∧ z.trace = y.trace ++ tr)
    (out : output 1#64 z.trace = output 1#64 y.trace ++ formatU64Decimal word) :
    Current r fn fr sp map (after s s.toMSSACore n [word]) z := by
  have cur := stub.current
  have area := cur.area
  have bound : sp ≤ r.x.rsp := Nat.le_trans (Nat.le_add_right ..) area.hi
  have empty := cur.part.vacant (lo := p.toNat-32) area.heap cur.guard
    (nearSub stub.write.accessed (by decide)) bound
  have addr := stub.addr
  have sep : Vacant s.heap map (p.toNat-32) p.toNat := by
    intro i b live j held
    have := empty i b live j held
    omega
  have mid := writes.heap area.heap sep
  have part := cur.part.sweep area.heap writes.sweep
  have full := part.full mid res.pages (Nat.le_trans mapped (by omega))
  obtain ⟨ready,spare,guarded⟩ :=
    writes.kernel cur.ambient.ready cur.ambient.spare cur.guard
  have low : z.kernel.stack.low * pageBytes ≤ p.toNat := by rw [send.stack]; exact mapped
  have pages := send.stackPages res.pages
  have reserve : Reservation r.fp z r.x.frames r.x.rsp (sp-headroom) := by
    by_cases ok : z.kernel.stack.low * pageBytes ≤ sp-headroom
    · exact .mapped pages ok
    exact ⟨pages,.inr ⟨Nat.lt_of_not_ge ok,nearSub (Nat.le_trans low (by omega)) (by decide),
      (send.guard guarded).guardPage⟩⟩
  have post : TraceRel z (s.ioLog ++ [word]) := by
    obtain ⟨_,good,eq⟩ := trace
    exact ⟨by rw [eq]; exact soloTraceOk_append cur.ambient.trace.1 good, by
      rw [out,cur.ambient.trace.2,formatIoLog_append]
      simp [formatIoLog]⟩
  exact {cur with
    area := {area with heap := .ofHeap (send.fullHeap mem full)}
    code
    part := part.sweep mid send.sweep
    resident := cur.resident.move (by
      intro la bs bound _ held
      rw [send.space,mem]
      have := cur.below.gap cur.guard (by omega)
      have := stub.write.accessed
      exact writes.keepsLow (r := r) (by unfold pageBytes at *; omega) held)
    filter := send.filter.trans (writes.filter.trans cur.filter)
    below := send.belowImage (writes.image cur.below (by omega))
    ambient := ⟨reserve,send.heap ready,send.spare spare,post⟩
    guard := send.guard guarded}

end LambekX86Proof.Flat.Stitch
