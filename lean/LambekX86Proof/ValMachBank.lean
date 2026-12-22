import LambekX86Proof.ValMachOriginPort
import LambekX86Proof.ValMachScratch
import LambekX86Proof.ValMachTransfer

/-! Binding fresh source ports preserves all assignments to earlier
temporaries. The destination bound follows from the parameter table. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

structure Bank (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSACore) (low high : Nat) : Prop where
  aliases : Aliases c r
  bound : Bound c x
  words : ∃ v, WordEnv r v
  fits : x.vs.size ≤ low
  room : low ≤ high
  origin : Known x c r s
  known : ∀ v, Scoped r x v → ∃ w, Fills low high v w ∧ Tracks c w r ∧ Facts c w ∧ Available c w s

variable {low high : Nat}
variable {x y : Verify.Ctx} {c : Ctx} {r : RawState} {s : MSSACore}
  {d : VReg} {ty : Verify.V} {w : UInt64} {a : RawVal} {ps : ValPorts}

theorem Bank.change {u : RawState} {t : MSSACore} (h : Bank x c r s low high)
    (vs : y.vs = x.vs) (raw : u.regs = r.regs) (regs : t.regs = s.regs)
    (heap : t.heap = s.heap) (same : u.heap = r.heap) (stack : u.hwStack = r.hwStack) : Bank y c u t low high := by
  refine ⟨h.aliases.change rfl rfl raw,h.bound.change rfl (by rw [vs]; exact Nat.le_refl _),?_,
    by rw [vs]; exact h.fits,h.room,h.origin.change (by rw [vs]; exact Nat.le_refl _) (by rw [raw]; exact fun _ _ => rfl) rfl regs,?_⟩
  · unfold WordEnv
    rw [raw,same]
    exact h.words
  intro v hv
  unfold Scoped at hv
  rw [raw,vs,same] at hv
  obtain ⟨w,fill,tr,facts,av⟩ := h.known v hv
  refine ⟨w,fill,tr.replace rfl rfl stack (by rw [same]; exact .refl _),facts,?_⟩
  intro i hit
  rw [MSSACore.word,regs,heap]
  exact av i hit

theorem Bank.slot {val} (h : Bank x c r s low high) (bind : x.bindV d ty = some y) (lim : y.vs.size ≤ low)
    (raw : mssaBits r.heap val = some w) (bits : mssaBits s.heap a = some w)
    (same : Compatible val a) :
    Bank y (c.bind [d]) (RawMachine.put r d val) (s.put d a) low high := by
  have fresh := (Verify.Ctx.bindV_inv bind).1
  have le : d < y.vs.size := by rw [fresh,Verify.Ctx.bindV_size bind]; exact Nat.lt_succ_self _
  have grow : x.vs.size ≤ y.vs.size := by rw [← fresh]; exact Nat.le_of_lt le
  have old := h.bound.new (i := d) (by rw [fresh]; exact Nat.le_refl _)
  have nz : val ≠ .zeroSlot := by intro eq; rw [eq] at raw; cases raw
  refine ⟨h.aliases.install h.bound fresh (a := val) rfl rfl (fun _ _ => rfl)
    (.inl old) (fun eq => False.elim (nz eq)),h.bound.change rfl grow,?_,lim,h.room,h.origin.install (Nat.le_of_eq fresh.symm) le same rfl,?_⟩
  · obtain ⟨v,hv⟩ := h.words
    refine ⟨fun i => if i = d then w else v i,?_⟩
    intro i b hit
    change (r.regs.insert d val).find? i = some b at hit
    by_cases eq : i = d
    · subst i
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact .inl (by simpa only [RawMachine.put,↓reduceIte] using raw)
    rw [SortedMap.find?_insert_ne _ _ eq] at hit
    simpa only [RawMachine.put,eq,↓reduceIte] using hv i b hit
  intro v hv
  obtain ⟨old,dest⟩ := Scoped.put (r := r) (val := val) fresh le hv
  obtain ⟨u,fill,tr,facts,avail⟩ := h.known v old
  have eq := fill.source d (Nat.lt_of_lt_of_le le lim)
  refine ⟨u,fill,tr.replace rfl rfl rfl (.refl _),{facts with},avail.bind (updatePut ?_)⟩
  rw [eq]
  exact bits.trans (raw.symm.trans (dest.resolve_right nz))

theorem Bank.proof (h : Bank x c r s low high) (bind : x.bindV d ty = some y) (lim : y.vs.size ≤ low)
    (zero : c.runtime d = false) : Bank y c (RawMachine.put r d .zeroSlot) s low high := by
  have fresh := (Verify.Ctx.bindV_inv bind).1
  have grow : x.vs.size ≤ y.vs.size := by rw [Verify.Ctx.bindV_size bind]; exact Nat.le_succ _
  have old := h.bound.new (i := d) (by rw [fresh]; exact Nat.le_refl _)
  refine ⟨h.aliases.install h.bound fresh (a := .zeroSlot) rfl rfl (fun _ _ => rfl)
    (.inl old) (fun _ => zero),h.bound.change rfl grow,?_,lim,h.room,
    h.origin.change grow (fun j lt => by
      rw [RawMachine.put,SortedMap.find?_insert_ne _ _ (by rw [fresh]; exact Nat.ne_of_lt lt)]) rfl rfl,?_⟩
  · obtain ⟨v,hv⟩ := h.words
    refine ⟨v,?_⟩
    intro i a hit
    change (r.regs.insert d .zeroSlot).find? i = some a at hit
    by_cases eq : i = d
    · subst i
      rw [SortedMap.find?_insert_same] at hit
      exact .inr (Option.some.inj hit.symm)
    rw [SortedMap.find?_insert_ne _ _ eq] at hit
    exact hv i a hit
  intro v hv
  have le : d < y.vs.size := by rw [fresh,Verify.Ctx.bindV_size bind]; exact Nat.lt_succ_self _
  obtain ⟨old,_⟩ := Scoped.put (r := r) (val := .zeroSlot) fresh le hv
  obtain ⟨u,fill,tr,facts,avail⟩ := h.known v old
  exact ⟨u,fill,tr.replace rfl rfl rfl (.refl _),facts,avail⟩

def Parameters (c : Ctx) (x : Verify.Ctx) (ps : ValPorts) (y : Verify.Ctx) :=
  ∃ a b : Verify.Ctx, a.vs = x.vs ∧ b.vs = y.vs ∧
    ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b ∧
    ∀ j ty, (j,ty) ∈ ps → c.ft.valTy j = some ty

theorem bindOld {j} {a b : Verify.Ctx} (hit : a.val j = some ty)
    (fold : ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b) : b.val j = some ty := by
  induction ps generalizing a with
  | nil => cases fold; exact hit
  | cons p ps ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨_,put,tail⟩ := option_bind_some fold
    have ne : j ≠ p.1 := by rw [(Verify.Ctx.bindV_inv put).1]; exact Nat.ne_of_lt (valBound hit)
    exact ih ((Verify.Ctx.bindV_val_ne put ne).trans hit) tail

theorem Parameters.of_bind {env cs q tc tp f e}
    (bind : Verify.bindPorts env x ps cs q tc tp = some y)
    (trace : Traced env f c y e) : Parameters c x ps y := by
  obtain ⟨_,fresh,bind⟩ := option_bind_some bind
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨b,vs,cs⟩ := option_bind_some bind
  have start := (Verify.Ctx.fresh_inv fresh).2.2
  have same := capSize cs
  refine ⟨_,b,?_,same.symm,vs,?_⟩
  · have eq := congrArg Verify.Ctx.vs start
    exact eq
  intro j ty mem
  apply trace.values
  rw [Verify.Ctx.val,same]
  suffices ∀ {a b : Verify.Ctx} {ps : ValPorts},
      ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b →
      (j,ty) ∈ ps → b.val j = some ty from this vs mem
  intro a b ps run
  induction ps generalizing a with
  | nil => intro m; cases m
  | cons p ps ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨t,put,rest⟩ := option_bind_some run
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · exact bindOld (Verify.Ctx.bindV_val_same put) rest
    exact ih rest m

theorem Parameters.bounds (h : Parameters c x ps y) :
    x.vs.size ≤ y.vs.size ∧ ∀ j ∈ ps.map Prod.fst, x.vs.size ≤ j := by
  obtain ⟨a,b,left,right,fold,all⟩ := h
  rw [← left,← right]
  refine ⟨(portBounds fold).1,?_⟩
  clear left right all
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨u,put,tail⟩ := option_bind_some fold
    intro j mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_of_eq (Verify.Ctx.bindV_inv put).1.symm
    have le := ih u tail j m
    rw [Verify.Ctx.bindV_size put] at le
    exact Nat.le_of_succ_le le

theorem Bank.bind {vs ws rs ts} {bitsList : List UInt64} (h : Bank x c r s low high) (params : Parameters c x ps y) (lim : y.vs.size ≤ low)
    (fits : Fits ps vs) (pair : Matching (vs.filter (· != .zeroSlot)) ws)
    (bits : List.mapM (mssaBits s.heap) ws = some bitsList)
    (bits' : (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bitsList)
    (raw : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some rs)
    (mach : RawMachine.bindVals s.regs ((ports ps).map Prod.fst) ws = some ts) :
    Bank y (c.bind ((ports ps).map Prod.fst)) {r with regs := rs} {s with regs := ts} low high := by
  induction ps generalizing x c r s vs ws bitsList with
  | nil =>
    obtain ⟨_,_,left,right,fold,_⟩ := params
    cases fold
    cases vs <;> cases raw
    cases ws <;> cases mach
    exact h.change (right.symm.trans left) rfl rfl rfl rfl rfl
  | cons p ps ih =>
    obtain ⟨j,ty⟩ := p
    obtain ⟨a,b,left,right,fold,all⟩ := params
    rw [List.foldlM_cons] at fold
    obtain ⟨x',put,fold⟩ := option_bind_some fold
    have start : Bank a c r s low high := h.change left rfl rfl rfl rfl rfl
    have tail : Parameters c x' ps y := ⟨_,_,rfl,right,fold,fun i t m => all i t (.tail _ m)⟩
    have bound := Nat.le_trans tail.bounds.1 lim
    cases vs with
    | nil => contradiction
    | cons val vs =>
      obtain ⟨head,more⟩ := fits
      by_cases zero : ty.isZeroSlot = true
      · change (if ty.isZeroSlot then _ else _) at head
        rw [ite_eq_left zero] at head
        subst val
        have rt : c.runtime j = false := by simp [Ctx.runtime,all j ty (.head _),zero]
        rw [List.filter_cons_of_neg (by decide)] at bits' pair
        simp only [ports,List.filterMap_cons,zero,↓reduceIte] at mach ⊢
        exact ih (r := RawMachine.put r j .zeroSlot) (start.proof put bound rt) tail more pair bits bits' raw mach
      · change (if ty.isZeroSlot then _ else _) at head
        rw [ite_eq_right zero] at head
        simp [ports,zero] at mach ⊢
        cases ws with
        | nil => contradiction
        | cons a ws =>
          rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr head)] at pair
          obtain ⟨compat,paired⟩ := pair
          rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr head),List.mapM_cons] at bits'
          obtain ⟨_,head,get⟩ := option_bind_some bits'
          obtain ⟨_,vals,eq⟩ := option_bind_some get
          cases eq
          rw [List.mapM_cons] at bits
          obtain ⟨_,one,bits⟩ := option_bind_some bits
          obtain ⟨_,rest,eq⟩ := option_bind_some bits
          cases eq
          have tail' : Parameters (c.bind [j]) x' ps y := tail
          exact ih (r := RawMachine.put r j val) (s := s.put j a) (start.slot put bound head one compat) tail' more paired rest vals raw mach

end LambekX86Proof.ValMach
