import LambekX86Proof.ValFlatAnchoredMapState

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v y : V} {t : IntRegs}
  {sp j d x z minA : Nat} {map : HeapMap} {p : U64} {size al : UInt64} {n : MSSAExpr} {Q : Post}

inductive Extension (fp : Footprint) (h : RawHeap) (map : HeapMap) :
    RawHeap → HeapMap → Prop
  | same : Extension fp h map h map
  | fresh {v y g p base len size al} (add : BlockAlloc fp v y h g p base len size al) :
      Extension fp h map g (map.put h.nextLoc (some (base,len)))

theorem Extension.bits {fp h updated g} (e : Extension fp h map g updated) : KeepsBits h g := by
  cases e with
  | same => exact fun _ b hit => ⟨b,hit,rfl,rfl⟩
  | fresh add => exact .alloc add.step

theorem Extension.image {fp h updated g} (e : Extension fp h map g updated) : KeepsImage h g := by
  cases e with
  | same => exact .refl _
  | fresh add => exact .alloc add.step

structure Unchanged (s t : MSSACore) : Prop where
  live : t.status = s.status
  fn : t.funcId = s.funcId
  joins : t.joins = s.joins
  loop : t.loopTarget = s.loopTarget
  stack : t.callStack = s.callStack

structure CellResult (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp : Nat) (s : MSSAState) (map : HeapMap) (d : Nat) (n : MSSAExpr)
    (v : V) (core : MSSACore) (updated : HeapMap) (t : IntRegs) (y : V) : Prop where
  current : Current r fn fr sp updated (after s core n []) y
  control : Unchanged s.toMSSACore core
  extension : Extension r.fp s.heap map core.heap updated
  same : ∀ i, i ≠ d → core.regs.find? i = s.regs.find? i
  word : ∃ w, core.word d = some w ∧ t.gpr.get .rax = w.toBitVec
  frame : Above r.fp v y sp

theorem Stub.request (stub : Stub r fn fr s map sp j v y p)
    (live : s.status = .running) (expr : s.expr = .step (.allocCell x z minA d) n)
    (aligned : sp % 16 = 0)
    (bytes : checkScript view 327 allocAligned = true)
    (rip : t.rip = pc view r.base 327) (rsp : t.gpr.get .rsp = p)
    (di : t.gpr.get .rdi = size.toBitVec) (si : t.gpr.get .rsi = Mem.requested al.toBitVec minA)
    (readN : s.word x = some size) (readA : s.word z = some al)
    (k : ∀ b u core updated, b.rip = pc view r.base j → (b.gpr.get .rsp).toNat = sp →
      PreservesCallee t b → Edge m (after s core n []) s →
      CellResult r fn fr sp s map d n v core updated b u → r.block Q b u) : r.block Q t y := by
  obtain ⟨tmp,_,slot,room,below⟩ := stub.temp aligned
  have cur := stub.current
  have pages := cur.ambient.reservation.pages
  have addr := stub.addr
  have low : y.kernel.stack.low * pageBytes < sp := by have := stub.write.accessed; omega
  have restored {b : IntRegs} (eq : b.gpr.get .rsp = p + 8#64) :
      (b.gpr.get .rsp).toNat = sp := by
    rw [eq,Bits.toNat,BitVec.toNat_add]
    change (p.toNat+8)%2^64 = sp
    have := cur.area.hi
    have := cur.area.topLow
    rw [addr,Nat.mod_eq_of_lt (by omega)]
  have failed {b : IntRegs} {u : V} (here : b.rip = pc view r.base j)
      (rs : b.gpr.get .rsp = p + 8#64) (zero : b.gpr.get .rax = 0#64)
      (keep : PreservesCallee t b)
      (current : Current r fn fr sp map (after s (Mem.refused s.toMSSACore d) n []) u)
      (frame : Above r.fp v u sp) : r.block Q b u := by
    refine k _ _ _ _ here (restored rs) keep (Edge.allocation live expr
      {allocSuccess := false} (Mem.allocFailure readN readA) trivial live)
      ⟨current,⟨rfl,rfl,rfl,rfl,rfl⟩,.same,fun i ne => SortedMap.find?_insert_ne _ _ ne,⟨0,?_,zero⟩,frame⟩
    simp [Mem.refused,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,mssaBits]
  obtain ⟨pushed,frame⟩ := stub.pushTemp room (Mem.requested al.toBitVec minA)
  refine (LinuxBlock.ofBlock (Memory.rt_alloc_aligned r.ready bytes cur.code rip rsp di si
    stub.slot slot room below cur.ambient.ready pages.apart cur.ambient.spare cur.filter
    (fun _ _ _ => soloTraceOk_append cur.ambient.trace.1 rfl)
    (Q := r.block Q) ?_ ?_ ?_)).seq fun _ _ h => h
  · intro b here rs zero _ keep
    exact failed here rs zero keep cur.refused (fun le held => stub.write.above (by omega) held)
  · intro b u result here rs zero post pending err keep _ _ _
    exact failed here rs zero keep (pushed.denied low post pending err)
      (fun left held => mapFrame (len := 0#64) post (.inr err) (frame left held))
  intro b u ptr base here rs val alloc keep _ good pending mapped
  have le : minA ≤ al.toNat := by
    by_cases small : al.toNat < minA
    · have power := good.2.1
      change al.toBitVec.toNat < minA at small
      rw [Mem.requested,ite_eq_left small] at power
      exact False.elim ((Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr power).1 rfl)
    exact Nat.le_of_not_gt small
  have same : Mem.requested al.toBitVec minA = al.toBitVec := ite_eq_right (Nat.not_lt.mpr le)
  rw [same] at good alloc mapped pushed frame
  have index := cur.area.index
  have full := pushed.part.full pushed.area.heap pushed.ambient.reservation.pages (Nat.le_of_lt low)
  obtain ⟨g,step⟩ := Mem.freshPayload (core := s.toMSSACore) full index.indexed index.fresh
    (pushed.part.empty pushed.ambient.reservation.pages (Nat.le_of_lt low)) good alloc mapped
  obtain ⟨run,bits⟩ := Mem.allocSuccess (p := m) (limit := WordWidth.w64.maxAddr) (d := d)
    readN readA good.2.1 le step
  have add : BlockAlloc r.fp _ _ s.heap g _ _ _ _ _ :=
    ⟨step,Nat.pos_of_ne_zero (fun e => good.1 (BitVec.eq_of_toNat_eq e)),alloc,mapped⟩
  obtain ⟨w,word,eq⟩ := Option.map_eq_some_iff.mp bits
  refine k _ _ _ _ here (restored rs) keep
    (Edge.allocation live expr {allocSuccess := true,allocAddr := some ptr.toNat} run trivial live)
    ⟨pushed.added low add pending,⟨rfl,rfl,rfl,rfl,rfl⟩,.fresh add,fun i ne => SortedMap.find?_insert_ne _ _ ne,
      ⟨w,?_,val.trans eq.symm⟩,fun left held => (alloc.frame (frame left held)).2⟩
  simp only [Mem.allocated,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same]
  exact word

end LambekX86Proof.Flat.Stitch
