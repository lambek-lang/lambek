import LambekX86Proof.ValFlatAnchoredPatch

/-! A scalar store advances the physical state once, or faults and retries
on the extended stack. The virtual write is committed once in either case. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault Mem

variable {view : ElfView} {base first top cursor i n loc off : Nat} {fp : Footprint}
  {a : IntRegs} {v y : V} {ω : Type} {W : World interface ω} {e h launch}
  {goal : TraceSpec interface} {heap g : RawHeap} {map : HeapMap} {w : IntWidth}
  {x z : UInt64} {r b : X86Reg} {idx : LambekBackend.X86.Index} {d : U64}

theorem Reservation.bytes (res : Reservation fp v first top cursor) (addr : Nat)
    (bs : List Byte) :
    Reservation fp {v with mem := v.kernel.space.store v.mem addr bs} first top cursor := by
  have pages := res.pages
  refine ⟨⟨pages.low,pages.mapped.changeMem _,pages.apart,pages.reserve.store _ _,pages.empty⟩,?_⟩
  rcases res.state with ⟨lo,room⟩ | wait
  · exact .inl ⟨lo,room.changeMem _⟩
  exact .inr ⟨wait.missing,wait.near,fun p lo adj => {wait.guardPage p lo adj with }⟩

theorem Reservation.grown {page} (res : Reservation fp v first top cursor)
    (growth : Growth fp v y first page) : Reservation fp y first top cursor := by
  apply Reservation.mapped (res.pages.grow growth)
  rw [growth.same.2.2.2]
  have near : v.kernel.stack.low * pageBytes ≤ cursor + pageBytes := by
    rcases res.state with ok | wait
    · exact Nat.le_trans ok.1 (Nat.le_add_right ..)
    exact wait.near
  apply Nat.le_of_add_le_add_right
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ growth.below) near

private theorem writeStep {Q : Post}
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i) (ins : At view i n (op true w r b idx d))
    (eq : Mem.addr a b idx d = x.toBitVec) (low : x.toNat + (width w).bytes ≤ 2^47)
    (apart : v.kernel.space.Apart)
    (held : ∃ old, List.length old = (width w).bytes ∧
      PointsTo v.kernel.space fp v.mem .write x.toNat old)
    (src : a.gpr.get (reg r) = z.toBitVec)
    (k : Q {a with rip := pc view base (i+n)} (written v w x.toBitVec z.toBitVec)) :
    Step h.config fp W goal a v Q := by
  obtain ⟨old,len,held⟩ := held
  have ea : WpEnv.scalarAddr {a with rip := pc view base (i+n)}
      (memory b idx d).origin d = x.toBitVec := eq
  have flat : (memory b idx d).seg = .ds ∨ (memory b idx d).seg = .ss := by
    simp only [memory]
    split <;> simp
  refine .compute (ins.fetch code rip ready (by cases w <;> rfl)) fun _ _ _ pl rs =>
    .storeMemAny pl rs flat ea (width w) (.reg (.low (reg r))) low apart held len ?_
  unfold written at k
  rw [← src] at k
  exact k

def WriteResult (fp : Footprint) (v : V) (first top cursor : Nat) (g : RawHeap)
    (map : HeapMap) (w : IntWidth) (x z : UInt64) (dest : IntRegs) : Post := fun a y =>
  a = dest ∧ PendingHeapRel fp y cursor top g map ∧
  Reservation fp y first top cursor ∧ StackGuard y ∧
  ∃ u, (u = v ∨ Growth fp v u first (pageOf x.toBitVec)) ∧ y = written u w x.toBitVec z.toBitVec

private theorem within (step : heap.writeBytes loc off (encodeWidth w z) = some g)
    {a} (live : Live heap loc a) : off + (width w).bytes ≤ a.size := by
  simp only [RawHeap.writeBytes,live.1] at step
  split at step <;> try contradiction
  rename_i ok
  have bound := ok.2.2.1
  rw [encodeWidth_length, show w.byteWidth = (width w).bytes by cases w <;> rfl] at bound
  exact bound

theorem PendingHeapRel.write {s : MSSACore} (rel : PendingHeapRel fp v cursor top s.heap map)
    (index : Indexed s.heap) (res : Reservation fp v first top cursor)
    (guarded : StackGuard v) (heapReady : HeapReady v)
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i) (ins : At view i n (op true w r b idx d))
    (eq : Mem.addr a b idx d = x.toBitVec) (low : x.toNat + (width w).bytes ≤ 2^47)
    (src : a.gpr.get (reg r) = z.toBitVec)
    (ptr : resolvePtr s.heap x = some (.ptr loc off))
    (step : s.heap.writeBytes loc off (encodeWidth w z) = some g)
    (dies : goal.post v.trace (.killed SIGSEGV)) :
    LinuxAdvance h.config fp W goal a v (WriteResult fp v first top cursor g map w x z
      {a with rip := pc view base (i+n)}) := by
  by_cases miss : ∃ c, Live s.heap loc c ∧ PendingStack fp v cursor top c ∧
      x.toNat < v.kernel.stack.low * pageBytes
  · obtain ⟨c,live,sc,missing⟩ := miss
    have addr := resolved index ptr live
    have lower : cursor ≤ x.toNat := addr ▸ Nat.le_trans sc.lower (Nat.le_add_right _ _)
    have upper : x.toNat + (width w).bytes ≤ top := by
      rw [← addr,Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (within step live) _) sc.upper
    have flat : (memory b idx d).seg = .ds ∨ (memory b idx d).seg = .ss := by
      simp only [memory]
      split <;> simp
    refine FirstWrite.advance (sp := x.toBitVec) (w := width w) res lower upper missing dies
      (ins.fetch code rip ready (by cases w <;> rfl)) flat eq ?_
    intro u grew
    have pages := res.grown grew
    obtain ⟨held,post⟩ := storeBytes (s := s)
      (rel.touched res grew) index pages.pages.apart ptr step
    exact writeStep ready (grew.code code) rip ins eq low pages.pages.apart held src
      ⟨rfl,ofHeap post,pages.bytes _ _,(guarded.grow heapReady grew).kernel rfl,u,.inr grew,rfl⟩
  obtain ⟨c,live,⟨old,len,held⟩,post⟩ := rel.writeBytes res.pages.apart step (by
    intro c live sc j lo hi
    have mapped : v.kernel.stack.low * pageBytes ≤ x.toNat :=
      Nat.le_of_not_gt fun lt => miss ⟨c,live,sc,lt⟩
    rw [← resolved index ptr live] at mapped
    apply res.pages.mapped j (Nat.le_trans mapped lo)
    rw [encodeWidth_length, show w.byteWidth = (width w).bytes by cases w <;> rfl,
      Nat.add_assoc] at hi
    exact Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.add_le_add_left (within step live) _) sc.upper))
  rw [resolved index ptr live] at held post
  rw [Mem.bytes] at post
  rw [encodeWidth_length, show w.byteWidth = (width w).bytes by cases w <;> rfl] at len
  exact .ofStep (writeStep ready code rip ins eq low res.pages.apart ⟨old,len,held⟩ src
    ⟨rfl,post,res.bytes _ _,guarded.kernel rfl,v,.inl rfl,rfl⟩)

end LambekX86Proof.Flat.Stitch
