import LambekSpec.SoundnessEffect
import LambekSpec.SoundnessPureGhost

namespace LambekSpec.SoundnessMemPack
open Verify SoundnessEffect

variable {ww : WordWidth}
variable {p : Prog} {types : ProgTypes} {env : Env} {ft : FuncTypes}
  {g : ConcGhost} {s : ConcState} {t u : ThreadState} {a : Activation}
  {w : WorldPerm} {x y : Ctx} {i : Inst} {d r stride : Nat} {lo hi : PosExpr}

/-- A register-only memory instruction preserves all three views and the frame world. -/
def Registers (p : Prog) (ft : FuncTypes) (g : ConcGhost) (s : ConcState)
    (t : ThreadState) (a : Activation) (y : Ctx) (op : MemOp) : Prop :=
  ∃ u i, (∀ limit c, Conc.memory p ft limit c s t op = some (s,u,.pure)) ∧
    Local p g s.heap t a u y i ∧ u.curView = t.curView ∧ u.acqView = t.acqView ∧
    u.relView = t.relView

private theorem guarded {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
  cases b <;> first | rfl | cases h

structure Interval (ww : WordWidth) (i : Inst) (stride : Nat) (lo hi : PosExpr) (n : Nat) : Prop where
  range : ∃ start, i.evalPos lo = some start ∧ i.evalPos hi = some (start + stride*n) ∧
    0 < stride ∧ start + stride*n < ww.maxAddr

theorem Interval.bound {n} (h : Interval ww i stride lo hi n) : n < UInt64.size := by
  obtain ⟨start,_,_,pos,lt⟩ := h.range
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n pos)
    (Nat.le_add_left _ start)) (Nat.lt_of_lt_of_le lt ww.maxAddr_le_u64)

theorem bindLength {n} (l : Local p g s.heap t a u x i)
    (bind : x.bindV d (.len stride lo hi) = some y)
    (closed : (ValTy.len stride lo hi).closedIn x.names = true)
    (ok : Interval p.wordWidth i stride lo hi n) : Local p g s.heap t a (u.number d n) y i := by
  refine l.set bind closed ?_ trivial
  have eq : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt ok.bound
  have good : Interval p.wordWidth i stride lo hi (UInt64.ofNat n).toNat := eq.symm ▸ ok
  exact good.range

theorem readLength (ctx : Context p types env ft g s t a w)
    (get : a.ctx.val r = some (.len stride lo hi)) :
    ∃ n, t.nat r = some n ∧ Interval p.wordWidth a.inst stride lo hi n := by
  obtain ⟨z,h,sat,_⟩ := ctx.act.regsSat _ _ get
  cases z <;> try contradiction
  exact ⟨_,by rw [ThreadState.nat,ThreadState.word,h]; rfl,⟨sat⟩⟩

theorem oneLen (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.oneLen d r) = some y) :
    Registers p ft g s t a y (.oneLen d r) := by
  obtain ⟨v,hv,bind⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨z,_,sat,_⟩ := ctx.act.regsSat _ _ hv
  cases z <;> try contradiction
  have closed := ctx.act.valsClosed _ _ hv
  exact ⟨_,_,fun _ _ => rfl,bindLength (Local.start ctx.act) bind
    closed (n := 1) ⟨sat⟩,rfl,rfl,rfl⟩

private theorem closedLen {Γ : NomScope} :
    (ValTy.len stride lo hi).closedIn Γ = true ↔
      Γ.closedPosExpr lo = true ∧ Γ.closedPosExpr hi = true :=
  Bool.and_eq_true_iff

theorem lenJoin {j} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.lenJoin d r j) = some y) :
    Registers p ft g s t a y (.lenJoin d r j) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨v,hu,rest⟩ := option_bind_some rest
  cases v <;> try contradiction
  obtain ⟨_,guardEq,bind⟩ := option_bind_some rest
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true (guarded guardEq)
  obtain ⟨m,hm,⟨b,hb,mid,pos,_⟩⟩ := readLength ctx hv
  obtain ⟨n,hn,⟨c,hc,last,_,lt⟩⟩ := readLength ctx hu
  cases Option.some.inj (hc.symm.trans mid)
  rw [Nat.add_assoc,← Nat.mul_add] at last lt
  have cl := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have cr := closedLen.mp (ctx.act.valsClosed _ _ hu)
  refine ⟨_,_,?_,bindLength (Local.start ctx.act) bind
    (closedLen.mpr ⟨cl.1,cr.2⟩) (n := m+n) ⟨b,hb,last,pos,lt⟩,rfl,rfl,rfl⟩
  intro limit choice
  rw [Conc.memory,hm,hn]; rfl

theorem lenBytes (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.lenBytes d stride r) = some y) :
    Registers p ft g s t a y (.lenBytes d stride r) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨_,check,bind⟩ := option_bind_some rest
  cases Nat.beq_eq.mp (guarded check)
  obtain ⟨n,hn,⟨b,hb,last,_,lt⟩⟩ := readLength ctx hv
  have cl := ctx.act.valsClosed _ _ hv
  refine ⟨_,_,?_,bindLength (Local.start ctx.act) bind cl (n := stride*n)
    ⟨b,hb,by rw [Nat.one_mul]; exact last,Nat.zero_lt_one,by rw [Nat.one_mul]; exact lt⟩,rfl,rfl,rfl⟩
  intro limit choice
  rw [Conc.memory,hn]; rfl

private theorem lookupMember {xs : List (Nat × Nat)} {k n} (get : xs.lookup k = some n) :
    (k,n) ∈ xs := by
  induction xs with
  | nil => cases get
  | cons pair xs ih =>
    obtain ⟨j,v⟩ := pair
    rw [List.lookup_cons] at get
    cases e : k == j <;> rw [e] at get
    · exact .tail _ (ih get)
    · cases get; cases Nat.beq_eq.mp e; exact .head _

theorem mkFnPtr {fn sid} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.mkFnPtr d fn sid) = some y) :
    Registers p ft g s t a y (.mkFnPtr d fn sid) := by
  obtain ⟨f,get,rest⟩ := option_bind_some edge
  obtain ⟨_,check,bind⟩ := option_bind_some rest
  obtain ⟨fast,sg⟩ := Bool.and_eq_true_iff.mp (guarded check)
  rw [index_functions ctx.index] at get
  have key := List.find?_some get
  have fid : f.id = fn := Nat.beq_eq.mp key
  subst fn
  obtain ⟨addr,ha⟩ := ctx.heap.code.covers f (List.mem_of_find?_eq_some get)
  have mem : (f.id,addr) ∈ s.heap.raw.codeAddrs := lookupMember ha
  have bound : (UInt64.ofNat addr).toNat = addr :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (ctx.heap.code.bounds _ mem).2 p.wordWidth.maxAddr_le_u64)
  have sig := of_decide_eq_true sg
  rw [index_sigs ctx.index] at sig
  refine ⟨_,_,?_,Local.set (Local.start ctx.act) (w := .word (UInt64.ofNat addr)) bind rfl
    ⟨f,get,of_decide_eq_true fast,by rw [bound]; exact ha,sig⟩ trivial,rfl,rfl,rfl⟩
  intro limit choice
  rw [Conc.memory,ha]; rfl

theorem blockInfo {raw : RawHeap} {l b} (wf : raw.wellFormed ww = true)
    (get : raw.getBlock l = some b) :
    b.loc = l ∧ b.size < ww.maxAddr ∧ b.baseAddr % b.align = 0 ∧
    (b.isStatic = true → b.alive = true ∧ b.isStack = false) := by
  obtain ⟨xs,k,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    split at get
    · cases get
      rename_i eq
      have pre := (Bool.and_eq_true_iff.mp first).1
      have part := Bool.and_eq_true_iff.mp pre
      have bounds := Bool.and_eq_true_iff.mp part.1
      refine ⟨eq,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (of_decide_eq_true bounds.2),
        Nat.beq_eq.mp (Bool.and_eq_true_iff.mp bounds.1).2,?_⟩
      intro yes
      have live := part.2
      rw [yes] at live
      exact ⟨(Bool.and_eq_true_iff.mp live).1,Bool.not_eq_true' _ |>.mp
        (Bool.and_eq_true_iff.mp live).2⟩
    · exact ih good get

private def Endpoint (ww : WordWidth) (a : Activation) (e : PosExpr) : Prop :=
  a.ctx.names.closedPosExpr e = true ∧ ∃ n, a.inst.evalPos e = some n ∧ n < ww.maxAddr

private theorem endpoints {n}
    (cl : (ValTy.len stride lo hi).closedIn a.ctx.names = true)
    (ok : Interval ww a.inst stride lo hi n) : Endpoint ww a lo ∧ Endpoint ww a hi := by
  obtain ⟨start,first,last,_,lt⟩ := ok.range
  obtain ⟨left,right⟩ := closedLen.mp cl
  exact ⟨⟨left,_,first,Nat.lt_of_le_of_lt (Nat.le_add_right ..) lt⟩,right,_,last,lt⟩

private theorem zeroAt {op : MemOp} {e : PosExpr} (ctx : Context p types env ft g s t a w)
    (eval : ∀ limit c, Conc.memory p ft limit c s t op = some (s,t.number d 0,.pure))
    (pos : 0 < stride) (ok : Endpoint p.wordWidth a e) (bind : a.ctx.bindV d (.len stride e e) = some y) :
    Registers p ft g s t a y op := by
  obtain ⟨closed,b,hb,lt⟩ := ok
  exact ⟨_,_,eval,bindLength (Local.start ctx.act) bind
    (closedLen.mpr ⟨closed,closed⟩) (n := 0) ⟨b,hb,hb,pos,lt⟩,rfl,rfl,rfl⟩

theorem zeroLen {useHi} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.zeroLen d stride r useHi) = some y) :
    Registers p ft g s t a y (.zeroLen d stride r useHi) := by
  obtain ⟨_,check,rest⟩ := option_bind_some edge
  have pos : 0 < stride := by
    by_cases h : stride > 0
    · exact h
    rw [guard,ite_eq_right h] at check; cases check
  obtain ⟨v,hv,bind⟩ := option_bind_some rest
  have cl := ctx.act.valsClosed _ _ hv
  obtain ⟨z,reg,sat,vis⟩ := ctx.act.regsSat _ _ hv
  cases v <;> try contradiction
  all_goals
    refine zeroAt ctx (fun _ _ => rfl) pos ?_ bind
    cases z <;> try contradiction
  case ptr.ptr =>
    obtain ⟨b,stop,_,_,get,_,first,last,le,sz,_⟩ := sat
    have lt := Nat.lt_of_le_of_lt sz (blockInfo ctx.heap.heap.geometry get).2.1
    have ends := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).2
    split
    · exact ⟨ends.2,_,last,lt⟩
    · exact ⟨ends.1,_,first,Nat.lt_of_le_of_lt le lt⟩
  case cut.word | idx.word =>
    obtain ⟨n,ok,cmp⟩ := sat
    rename_i stride' lo' hi' _
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := n) ⟨ok⟩
    split <;> first | exact ends.2 | exact ends.1
  case len.word =>
    rename_i stride' lo' hi' n
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := n.toNat) ⟨sat⟩
    split <;> first | exact ends.2 | exact ends.1
  case isOne.zeroSlot =>
    rename_i stride' lo' hi'
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := 1) ⟨sat⟩
    split <;> first | exact ends.2 | exact ends.1

section Fresh
variable {Γ : NomScope} {cells pos : SortedMap Nat Nat} {tid frame : Nat}
  {h : ViewHeap} {cur eff : View} {c : Nat} {v : V} {z : RawVal}

/-- Only the cell and position maps change when cutting a span or pushing a frame. -/
def update (i : Inst) (cells pos : SortedMap Nat Nat) : Inst :=
  { i with noms := {i.noms with cell := cells}, pos }

abbrev Stable (Γ : NomScope) (i : Inst) (cells pos : SortedMap Nat Nat) :=
  InstStable Γ i (update i cells pos)

private theorem allTrue {α} {xs : List α} {f : α → Bool} :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hd,tl⟩ _ m
      cases m with
      | head => exact hd
      | tail _ m => exact tl _ m
    · exact fun ok => ⟨ok _ (.head _),fun _ m => ok _ (.tail _ m)⟩

def rebind (i : Inst) (cells pos packs : SortedMap Nat Nat) : Inst :=
  { i with noms := {i.noms with cell := cells,pack := packs}, pos }

private theorem updateShare (i : Inst) (cells pos packs : SortedMap Nat Nat) (e : ShareExpr) :
    (rebind i cells pos packs).evalShare e = i.evalShare e := by
  let scope : NomScope := { shares := e.terms.map Prod.fst }
  have st : InstStable scope (rebind i cells pos packs) i := by
    refine ⟨?_,fun _ m => (nomatch m),fun _ _ => rfl⟩
    intro sort n m; cases sort <;> cases m
  apply st.evalShare
  apply allTrue.mpr
  intro x mem
  change (e.terms.map Prod.fst).any _ = true
  generalize e.terms = terms at *
  induction terms with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.map_cons,List.any_cons,Bool.or_eq_true]
    cases mem with
    | head => exact .inl (decide_eq_true rfl)
    | tail _ m => exact .inr (ih m)

private theorem updateRead (i : Inst) (cells pos packs : SortedMap Nat Nat) (m) :
    (rebind i cells pos packs).readMode m = i.readMode m := by
  cases m with
  | imm => rfl
  | share q => rw [Inst.readMode,updateShare]; rfl

private theorem updateFlat (i : Inst) (cells pos packs : SortedMap Nat Nat) (m) :
    (rebind i cells pos packs).flatMode m = i.flatMode m := by
  cases m with
  | uninit => rfl
  | read q => exact updateRead i cells pos packs q

private def Closed (Γ : NomScope) (c : Nat) (l u : PosExpr) :=
  Γ.memNom .cell c && (Γ.closedPosExpr l && Γ.closedPosExpr u)

variable {packs : SortedMap Nat Nat}

structure Preserves (Γ : NomScope) (i : Inst) (cells pos packs : SortedMap Nat Nat) : Prop where
  pack : ∀ {k v}, Γ.memNom .pack k = true → i.evalNom .pack k = some v → packs.find? k = some v
  cell : ∀ {k v}, Γ.memNom .cell k = true → i.evalNom .cell k = some v → cells.find? k = some v
  eval : ∀ {e v}, Γ.closedPosExpr e = true → i.evalPos e = some v →
    (rebind i cells pos packs).evalPos e = some v

theorem preserves (st : Stable Γ i cells pos) : Preserves Γ i cells pos i.noms.pack :=
  ⟨fun _ hit => hit,fun cl hit => (st.noms _ _ cl).symm.trans hit,fun cl hit => (st.evalPos cl).symm.trans hit⟩

private theorem updateRange {b} (st : Preserves Γ i cells pos packs) (ok : Closed Γ c lo hi = true)
    (br : i.byteRange c lo hi = some b) : (rebind i cells pos packs).byteRange c lo hi = some b := by
  obtain ⟨cell,ends⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
  obtain ⟨_,id,more⟩ := option_bind_some br
  obtain ⟨_,l,more⟩ := option_bind_some more
  obtain ⟨_,u,more⟩ := option_bind_some more
  rw [Inst.byteRange,show (rebind i cells pos packs).evalNom .cell c = _ from st.cell cell id,
    st.eval left l,st.eval right u]
  exact more

private theorem updateSpan {ty b et} (st : Preserves Γ i cells pos packs) (ok : Closed Γ c lo hi = true)
    (sp : Span p h.raw i ty c lo hi b et) :
    Span p h.raw (rebind i cells pos packs) ty c lo hi b et :=
  ⟨updateRange st ok sp.1,sp.2⟩

theorem updateValues (st : Preserves Γ i cells pos packs) (ok : v.closedIn Γ = true)
    (sat : ConcValSat p h.raw g.pools g.log i v z)
    (vis : ValVisible p h g.pools g.atoms g.log i cur eff v z) :
    ConcValSat p h.raw g.pools g.log (rebind i cells pos packs) v z ∧
    ValVisible p h g.pools g.atoms g.log (rebind i cells pos packs) cur eff v z := by
  cases v <;> try exact ⟨sat,vis⟩
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,vis⟩
  case ptr ty owner l u =>
    cases z <;> try contradiction
    obtain ⟨b,last,al,n,get,own,first,stop,rest⟩ := sat
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    refine ⟨⟨b,last,al,n,get,?_,st.eval left first,
      st.eval right stop,rest⟩,?_⟩
    · cases owner with
      | cell k => exact st.cell (Bool.and_eq_true_iff.mp pre).2 own
      | pool => exact own
    cases owner with
    | cell => trivial
    | pool =>
      obtain ⟨pid,stop',et,id,first',last',back⟩ := vis
      exact ⟨pid,stop',et,id,st.eval left first',
        st.eval right last',back⟩
  case packTag k₀ ps pv o =>
    cases z <;> try exact ⟨sat,vis⟩
    obtain ⟨e,ref,eq,rest⟩ := vis
    obtain ⟨k,id,get,ty,args⟩ := ref.toLogRef
    have r : LogRef g.log (rebind i cells pos packs) k₀ ps pv e :=
      ⟨k,st.pack (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 id,get,ty,args⟩
    exact ⟨⟨e,r.toDom,eq,(by obtain ⟨_,_,_,lt⟩ := sat; exact lt)⟩,e,r.toDomAt,eq,rest⟩
  case packSlot k₀ ps pv j d o =>
    obtain ⟨e,ref,eq,rest⟩ := vis
    obtain ⟨k,id,get,ty,args⟩ := ref.toLogRef
    have r : LogRef g.log (rebind i cells pos packs) k₀ ps pv e :=
      ⟨k,st.pack (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 id,get,ty,args⟩
    exact ⟨⟨e,r.toDom,eq⟩,e,r.toDomAt,eq,rest⟩
  case align =>
    cases z <;> try contradiction
    obtain ⟨l,n,hl,hn,al⟩ := sat
    obtain ⟨cell,hp⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨l,n,st.cell cell hl,st.eval hp hn,al⟩,trivial⟩
  case len | isOne | cut | idx | eqPos | ltPos =>
    cases z <;> try contradiction
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    first
    | (obtain ⟨k,⟨b,f,l,rest⟩,cmp⟩ := sat
       exact ⟨⟨k,⟨b,st.eval left f,st.eval right l,rest⟩,cmp⟩,trivial⟩)
    | (obtain ⟨b,f,l,rest⟩ := sat
       exact ⟨⟨b,st.eval left f,st.eval right l,rest⟩,trivial⟩)
    | (obtain ⟨b,f,l⟩ := sat
       exact ⟨⟨b,st.eval left f,st.eval right l⟩,trivial⟩)
    | (obtain ⟨b,n,f,l,lt⟩ := sat
       exact ⟨⟨b,n,st.eval left f,st.eval right l,lt⟩,trivial⟩)
  all_goals cases z <;> exact ⟨sat,vis⟩

private theorem updateDenote {cap : C} (st : Preserves Γ i cells pos packs)
    (ok : cap.closedIn Γ = true) (den : denoteFlatCap p.wordWidth i tid frame cap = some w) :
    denoteFlatCap p.wordWidth (rebind i cells pos packs) tid frame cap = some w := by
  have move {c l u} (cl : Closed Γ c l u = true) {α : Type} {k : ByteRange → Option α} {x}
      (run : (i.byteRange c l u >>= k) = some x) :
      ((rebind i cells pos packs).byteRange c l u >>= k) = some x := by
    obtain ⟨_,br,rest⟩ := option_bind_some run
    rw [updateRange st cl br]; exact rest
  cases cap <;> try exact den
  case effect e => cases e <;> exact den
  case base c l u | stackFrame c l u _ _ _ _ _ =>
    have cl : Γ.memNom .cell c = true := by
      first | exact (Bool.and_eq_true_iff.mp ok).1
            | exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
                (Bool.and_eq_true_iff.mp ok).1).1).1
    cases hit : i.evalNom .cell c <;> rw [denoteFlatCap,hit] at den
    · cases den
    rw [denoteFlatCap,show (rebind i cells pos packs).evalNom .cell c = _ from st.cell cl hit]; exact den
  case mem ty c l u m =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have eq (b : ByteRange) :
        b.flatWorld (rebind i cells pos packs) m = b.flatWorld i m := by
      rw [ByteRange.flatWorld,updateFlat]; rfl
    cases ty <;> cases m <;> try exact den
    all_goals
      obtain ⟨b,br,rest⟩ := option_bind_some den
      rw [denoteFlatCap,updateRange st cl br,Option.bind_eq_bind,Option.bind_some,eq]
      exact rest
    all_goals intros; contradiction
  case pad c l u m =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨b,br,rest⟩ := option_bind_some den
    rw [denoteFlatCap,updateRange st cl br,Option.bind_eq_bind,Option.bind_some,
      ByteRange.flatWorld,updateFlat]; exact rest
  case tagTok _ _ c l u _ _ _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp ok).1
    rw [denoteFlatCap,updateFlat]
    exact move cl den
  case reclaim _ _ c l u _ | atomic _ c l u _ =>
    have cl : Closed Γ c l u = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [denoteFlatCap]
    first | rw [updateShare] | rw [updateFlat]
    exact move cl den
  all_goals
    rw [denoteFlatCap]
    first | rw [updateShare] | rw [updateRead]
    exact den

private theorem updateSat {cap : C} (st : Preserves Γ i cells pos packs)
    (ok : cap.closedIn Γ = true) (sat : FlatSat p h.raw i cap) :
    FlatSat p h.raw (rebind i cells pos packs) cap := by
  cases cap <;> try exact sat
  case mem ty c l u m =>
    cases m with
    | read => cases sat
    | uninit =>
      obtain ⟨b,et,sp⟩ := sat
      exact ⟨b,et,updateSpan st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 sp⟩
  case base c l u =>
    obtain ⟨b,d,br,rest⟩ := sat
    exact ⟨b,d,updateRange st (c := c) (lo := l) (hi := u) ok br,rest⟩
  case stackFrame c l u _ _ _ _ _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨b,d,br,rest⟩ := sat
    exact ⟨b,d,updateRange st cl br,rest⟩
  case pad c l u _ =>
    obtain ⟨b,br,rest⟩ := sat
    exact ⟨b,updateRange st (c := c) (lo := l) (hi := u) (Bool.and_eq_true_iff.mp ok).1 br,rest⟩
  case tagTok _ _ c l u _ _ _ =>
    obtain ⟨b,cl,d,br,rest⟩ := sat
    exact ⟨b,cl,d,updateRange st (c := c) (lo := l) (hi := u) (Bool.and_eq_true_iff.mp ok).1 br,rest⟩
  case reclaim _ _ c l u _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨e,b,br,rest⟩ := sat
    exact ⟨e,b,updateRange st cl br,rest⟩
  case atomic _ c l u _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨b,bs,br,rest⟩ := sat
    exact ⟨b,bs,updateRange st cl br,rest⟩

private theorem updateLink {cap : C} (st : Preserves Γ i cells pos packs)
    (ok : cap.closedIn Γ = true) (link : CapLinked p.wordWidth h g.pools g.atoms i cur cap) :
    CapLinked p.wordWidth h g.pools g.atoms (rebind i cells pos packs) cur cap := by
  cases cap <;> try exact link
  case reclaim _ _ c l u _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨id,pe,et,b,pid,get,et',br,rest⟩ := link
    exact ⟨id,pe,et,b,pid,get,et',updateRange st cl br,rest⟩
  case atomic ty c l u _ =>
    have cl : Closed Γ c l u = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨k,obj,b,get,br,h1,h2,h3,rest⟩ := link
    exact ⟨k,obj,b,get,updateRange st cl br,h1,h2,h3,by cases ty <;> exact rest⟩

theorem updateCaps {cs} (st : Preserves Γ i cells pos packs)
    (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      tid frame cur i cs w) :
    CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      tid frame cur (rebind i cells pos packs) cs w := by
  induction cs generalizing w with
  | nil => cases old; exact .nil
  | cons c cs ih =>
    cases old with
    | cons hd tl op =>
      refine .cons ?_ (ih (fun _ m => cl _ (.tail _ m)) tl) op
      have valid := cl _ (.head _)
      cases hd with
      | flat den sat link nr =>
        exact .flat (updateDenote st valid den) (updateSat st valid sat)
          (updateLink st valid link) nr
      | copy sp cp rd els =>
        refine .copy (updateSpan st (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp valid).1).2 sp) cp ?_ els
        rw [ByteRange.readWorld,updateRead]; exact rd
      | own sp lin els op =>
        exact .own (updateSpan st (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp valid).1).2 sp) lin els op
      | reclaimCopy den id get mode sp cp els rv disj =>
        exact .reclaimCopy (updateDenote st valid den) id get mode
          (updateSpan st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 sp)
          cp els rv disj
      | reclaimOwn den id get mode sp lin rr rv wv =>
        exact .reclaimOwn (updateDenote st valid den) id get mode
          (updateSpan st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 sp)
          lin rr rv wv
      | packCap ref sat lin caps own =>
        obtain ⟨k,id,get,ty,args⟩ := ref
        exact .packCap ⟨k,st.pack (Bool.and_eq_true_iff.mp valid).1 id,get,ty,args⟩ sat lin caps own

private theorem capsClosed {cs : CapPorts} (cl : ∀ k c, (k,c) ∈ cs → c.closedIn Γ = true) :
    ∀ c ∈ cs.map Prod.snd, c.closedIn Γ = true := by
  induction cs with
  | nil => intro c m; cases m
  | cons z zs ih =>
    intro c m
    cases m with
    | head => exact cl _ _ (.head _)
    | tail _ m => exact ih (fun _ _ h => cl _ _ (.tail _ h)) _ m

def expand (Γ : NomScope) (cs ps : List Nat) : NomScope :=
  {Γ with noms := {Γ.noms with cell := cs ++ Γ.noms.cell}, pos := ps ++ Γ.pos}

private theorem containsNat {xs : List Nat} {n : Nat} : xs.contains n = true ↔ n ∈ xs := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  exact List.contains_iff_mem

theorem keepCell (cs ps) (cl : Γ.memNom .cell c = true) :
    (expand Γ cs ps).memNom .cell c = true :=
  containsNat.mpr (List.mem_append_right cs (containsNat.mp cl))

theorem keepPos (cs ps) (cl : Γ.closedPosExpr lo = true) :
    (expand Γ cs ps).closedPosExpr lo = true :=
  containsNat.mpr (List.mem_append_right ps (containsNat.mp cl))

private theorem keepRange (cs ps) (cl : Closed Γ c lo hi = true) :
    Closed (expand Γ cs ps) c lo hi = true := by
  obtain ⟨cell,ends⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp ends
  exact Bool.and_eq_true_iff.mpr ⟨keepCell cs ps cell,
    Bool.and_eq_true_iff.mpr ⟨keepPos cs ps l,keepPos cs ps u⟩⟩

theorem keepVal (cs ps) (cl : v.closedIn Γ = true) : v.closedIn (expand Γ cs ps) = true := by
  cases v <;> try exact cl
  case ptr ty owner l u =>
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨et,o⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,
      Bool.and_eq_true_iff.mpr ⟨keepPos cs ps left,keepPos cs ps right⟩⟩
    · cases ty <;> exact et
    · cases owner with
      | cell => exact keepCell cs ps o
      | pool => exact o
  case align =>
    obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨keepCell cs ps k,keepPos cs ps l⟩
  all_goals
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨keepPos cs ps l,keepPos cs ps u⟩

theorem keepCap {cap : C} (cs ps) (cl : cap.closedIn Γ = true) :
    cap.closedIn (expand Γ cs ps) = true := by
  cases cap <;> try exact cl
  case mem | atomic | reclaim =>
    obtain ⟨pre,m⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨ty,b⟩ := Bool.and_eq_true_iff.mp pre
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ty,keepRange cs ps b⟩,m⟩
  case tagTok | pad =>
    obtain ⟨b,m⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨keepRange cs ps b,m⟩
  case base => exact keepRange cs ps cl
  case stackFrame =>
    obtain ⟨pre,n⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨b,m⟩ := Bool.and_eq_true_iff.mp pre
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keepRange cs ps b,m⟩,n⟩
  case threadHandle =>
    simp only [CapTy.closedIn,NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
    obtain ⟨id,⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩⟩ := cl
    exact ⟨id,⟨⟨⟨⟨⟨⟨allTrue.mpr (fun z m => keepCell cs ps (allTrue.mp cell z m)),pools⟩,
      brands⟩,packs⟩,handles⟩,allTrue.mpr (fun z m => keepPos cs ps (allTrue.mp positions z m))⟩,shares⟩⟩

theorem updateStack {stk} (st : Stable x.names i cells pos)
    (cl : ∀ k c, x.cap k = some c → c.closedIn x.names = true)
    (old : StackMatches i x stk) : StackMatches (update i cells pos) x stk := by
  have stable {k c l u d n al prev next}
      (get : x.cap k = some (.stackFrame c l u d n al prev next)) :
      (update i cells pos).evalNom .cell c = i.evalNom .cell c := by
    have ok : Closed x.names c l u = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cl _ _ get)).1).1
    exact (st.noms _ _ (Bool.and_eq_true_iff.mp ok).1).symm
  refine ⟨old.1,?_,?_⟩
  · intro k c l u d n al prev next get
    rw [stable get]; exact old.2.1 _ _ _ _ _ _ _ _ _ get
  intro d loc n get
  obtain ⟨k,c,l,u,al,prev,next,hk,hc⟩ := old.2.2 _ _ _ get
  exact ⟨k,c,l,u,al,prev,next,hk,(stable hk).trans hc⟩

theorem localFresh {cs ps : List Nat} (l : Local p g h t a u x i)
    (run : x.fresh {cells := cs, pos := ps} = some y)
    (st : Stable x.names i cells pos)
    (defined : ∀ n k, i.pos.find? n = some k → ∃ j, pos.find? n = some j)
    (allocated : ∀ n k, i.noms.cell.find? n = some k → ∃ j, cells.find? n = some j) :
    Local p g h t a u y (update i cells pos) := by
  have wf := Ctx.fresh_wf l.context run
  obtain ⟨_,ext,eq⟩ := Ctx.fresh_inv run
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  have names : y.names = expand x.names cs ps := (Option.some.inj ext).symm
  rw [names] at eq
  subst y
  refine ⟨l.same,l.cur,l.acq,l.regs,wf,l.joins,l.loop,l.caps,l.handles,
    ⟨?_,?_,l.realizes.2.2⟩,fun k v get => keepVal cs ps (l.valsClosed _ _ get),
    fun k c get => keepCap cs ps (l.capsClosed _ _ get),?_,updateCaps (preserves st) ?_ l.resources,
    updateStack (x := x) st l.capsClosed l.stack,l.size,l.scope.trans (.fresh run st.keeps)⟩
  · intro sort n mem
    obtain ⟨k,get⟩ := l.realizes.1 sort n mem
    cases sort <;> first | exact ⟨k,get⟩ | exact allocated _ _ get
  · intro n mem
    obtain ⟨k,get⟩ := l.realizes.2.1 n mem
    exact defined _ _ get
  · intro r v get
    obtain ⟨z,hr,val,vis⟩ := l.values _ _ get
    exact ⟨z,hr,updateValues (preserves st) (l.valsClosed _ _ get) val vis⟩
  exact capsClosed (fun _ _ m => l.capsClosed _ _ (Ctx.mem_liveCaps.mp m))

def Defined (a b : SortedMap Nat Nat) : Prop :=
  ∀ n k, a.find? n = some k → ∃ j, b.find? n = some j

theorem Defined.refl (m) : Defined m m := fun _ k e => ⟨k,e⟩

theorem Defined.insert {a b} (d : Defined a b) (j v) : Defined a (b.insert j v) := by
  intro n k hit
  by_cases eq : n = j
  · subst n; exact ⟨v,SortedMap.find?_insert_same ..⟩
  rw [SortedMap.find?_insert_ne _ _ eq]; exact d n k hit

theorem freshPositions {cs ps} (run : x.fresh {cells := cs, pos := ps} = some y) :
    y.names = expand x.names cs ps ∧ unique ps = true ∧
      ∀ m ∈ ps, ∀ k, x.names.pos.contains k = true → k ≠ m := by
  obtain ⟨_,ext,_⟩ := Ctx.fresh_inv run
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,gd,ext⟩ := option_bind_some ext
  obtain ⟨uniq,fr⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  refine ⟨(Option.some.inj ext).symm,uniq,?_⟩
  intro m mem k old eq
  subst k
  have neg : (!x.names.pos.contains m) = true := allTrue.mp fr _ mem
  rw [old] at neg; cases neg

theorem uniquePair {m n} (uniq : unique [m,n] = true) : m ≠ n := by
  unfold unique at uniq
  cases eq : Table.make ([m,n].map fun x => (x,())) with
  | none => rw [eq] at uniq; cases uniq
  | some t =>
    have nd : [m,n].Nodup := Table.make_keys_unique eq
    intro same; subst n
    exact (List.nodup_cons.mp nd).1 (.head _)

theorem atVar {m n} (get : pos.find? m = some n) :
    (update i cells pos).evalPos (.var m) = some n := by
  rw [Inst.evalPos]
  change (match pos.find? m with | none => none | some v => some (v + 0)) = _
  rw [get]; rfl

def addStack (x : Ctx) (ps : List Nat) (lo hi : PosExpr) (y : Ctx) :=
  if x.stackPos.contains lo.baseVar || x.stackPos.contains hi.baseVar then
    {y with stackPos := ps ++ y.stackPos} else y

theorem localStack (l : Local p g h t a u y i) (x ps lo hi) :
    Local p g h t a u (addStack x ps lo hi y) i ∧
      (addStack x ps lo hi y).names = y.names := by
  unfold addStack
  split
  · exact ⟨⟨l.same,l.cur,l.acq,l.regs,
      ⟨l.context.floor,l.context.count,l.context.top,l.context.closed⟩,l.joins,l.loop,l.caps,l.handles,l.realizes,
      l.valsClosed,l.capsClosed,l.values,l.resources,l.stack,l.size,l.scope.trans (.same rfl rfl)⟩,rfl⟩
  · exact ⟨l,rfl⟩
end Fresh

theorem bindTwo {d e v b} (run : x.bindVs [d,e] [v,b] = some y) :
    ∃ z, x.bindV d v = some z ∧ z.bindV e b = some y ∧ z.names = x.names := by
  change (x.bindV d v >>= fun z => z.bindV e b >>= fun r => some r) = some y at run
  obtain ⟨z,f,rest⟩ := option_bind_some run
  obtain ⟨z',l,fin⟩ := option_bind_some rest
  cases fin
  refine ⟨z,f,l,?_⟩
  obtain ⟨_,_,eq⟩ := option_bind_some f
  cases eq; rfl

theorem bindThree {d e f v b q} (run : x.bindVs [d,e,f] [v,b,q] = some y) :
    ∃ z z', x.bindV d v = some z ∧ z.bindV e b = some z' ∧ z'.bindV f q = some y ∧
      z.names = x.names ∧ z'.names = x.names := by
  change (x.bindV d v >>= fun z => z.bindVs [e,f] [b,q]) = some y at run
  obtain ⟨z,f,rest⟩ := option_bind_some run
  obtain ⟨z',l,last,eq⟩ := bindTwo rest
  obtain ⟨_,_,res⟩ := option_bind_some f
  cases res
  exact ⟨_,_,f,l,last,rfl,eq⟩

theorem splitCut {e m n} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.splitCut d e m r n) = some y) :
    Registers p ft g s t a y (.splitCut d e m r n) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have cut : a.ctx.val r = some (.cut stride lo hi) := of_decide_eq_true (guarded chk)
  obtain ⟨x,run,bind⟩ := option_bind_some rest
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ cut
  cases z <;> try contradiction
  rename_i k
  obtain ⟨count,⟨b,hb,last,pos,lt⟩,le⟩ := sat
  obtain ⟨total,hn,⟨b',first,last',_,_⟩⟩ := readLength ctx hv
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst total
  let mid := b + stride*k.toNat
  let ps := a.inst.pos.insert m mid
  obtain ⟨names,_,fr⟩ := freshPositions run
  have st : Stable a.ctx.names a.inst a.inst.noms.cell ps := by
    refine ⟨?_,fun j h => (SortedMap.find?_insert_ne _ _ (fr m (.head _) j h)).symm,
      fun _ _ => rfl⟩
    intro sort _ _; cases sort <;> rfl
  have l := localFresh (Local.start (g := g) ctx.act) run st
    ((Defined.refl _).insert m mid) (Defined.refl _)
  obtain ⟨l',eq⟩ := localStack l a.ctx [m] lo hi
  obtain ⟨x',ba,bb,eq'⟩ := bindTwo (x := addStack a.ctx [m] lo hi x) bind
  obtain ⟨cl,ch⟩ := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have cm : x.names.closedPosExpr (.var m) = true := by
    rw [names]; exact containsNat.mpr (.head _)
  have em : (update a.inst a.inst.noms.cell ps).evalPos (.var m) = some mid :=
    atVar (SortedMap.find?_insert_same ..)
  have left := bindLength l' ba (by rw [eq]; exact closedLen.mpr ⟨names.symm ▸ keepPos [] [m] cl,cm⟩) (n := k.toNat)
    ⟨b,(st.evalPos cl).symm.trans hb,em,pos,Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt⟩
  have stop : mid + stride*(count-k.toNat) = b + stride*count := by
    unfold mid; rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have right := bindLength left bb (by rw [eq',eq]; exact closedLen.mpr ⟨cm,names.symm ▸ keepPos [] [m] ch⟩) (n := count-k.toNat)
    ⟨mid,em,by rw [stop]; exact (st.evalPos ch).symm.trans last,pos,by rw [stop]; exact lt⟩
  refine ⟨_,_,?_,right,rfl,rfl,rfl⟩
  have read : t.nat r = some k.toNat := by rw [ThreadState.nat,ThreadState.word,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,hn]; rfl

def pairPos (i : Inst) (m j left right : Nat) := (i.pos.insert m left).insert j right

theorem pairFresh {m j} (l : Local p g s.heap t a t a.ctx a.inst)
    (run : a.ctx.fresh {pos := [m,j]} = some x) (left right : Nat) :
    let i := update a.inst a.inst.noms.cell (pairPos a.inst m j left right)
    Local p g s.heap t a t x i ∧ InstStable a.ctx.names a.inst i ∧
    i.evalPos (.var m) = some left ∧ i.evalPos (.var j) = some right ∧
    x.names.closedPosExpr (.var m) = true ∧ x.names.closedPosExpr (.var j) = true ∧
    x.names = expand a.ctx.names [] [m,j] := by
  obtain ⟨names,uniq,fr⟩ := freshPositions run
  have st : Stable a.ctx.names a.inst a.inst.noms.cell (pairPos a.inst m j left right) := by
    refine ⟨?_,?_,fun _ _ => rfl⟩
    · intro sort _ _; cases sort <;> rfl
    intro k h
    change _ = (pairPos a.inst m j left right).find? k
    rw [pairPos,SortedMap.find?_insert_ne _ _ (fr j (.tail _ (.head _)) k h),
      SortedMap.find?_insert_ne _ _ (fr m (.head _) k h)]
  refine ⟨localFresh l run st (((Defined.refl _).insert m left).insert j right)
    (Defined.refl _),st,atVar ?_,atVar (SortedMap.find?_insert_same ..),?_,?_,names⟩
  · rw [pairPos,SortedMap.find?_insert_ne _ _ (uniquePair uniq),SortedMap.find?_insert_same]
  · rw [names]; exact containsNat.mpr (.head _)
  · rw [names]; exact containsNat.mpr (.tail _ (.head _))

theorem splitIdxPos {e f m j n} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.splitIdxPos d e f m j r n) = some y) :
    Registers p ft g s t a y (.splitIdxPos d e f m j r n) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have idx : a.ctx.val r = some (.idx stride lo hi) := of_decide_eq_true (guarded chk)
  obtain ⟨x,run,bind⟩ := option_bind_some rest
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ idx
  cases z <;> try contradiction
  rename_i k
  obtain ⟨count,⟨b,hb,last,pos,lt⟩,le⟩ := sat
  obtain ⟨total,hn,⟨b',first,last',_,_⟩⟩ := readLength ctx hv
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst total
  let mid := b + stride*k.toNat
  let stop := mid + stride*1
  obtain ⟨l,st,em,ej,cm,cj,names⟩ := pairFresh (Local.start (g := g) ctx.act) run mid stop
  obtain ⟨l',eq⟩ := localStack l a.ctx [m,j] lo hi
  obtain ⟨x',x'',ba,bo,bb,eq',eq''⟩ := bindThree (x := addStack a.ctx [m,j] lo hi x) bind
  obtain ⟨cl,ch⟩ := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have midEq : stop = b + stride*(k.toNat+1) := by
    unfold stop mid; rw [Nat.add_assoc,← Nat.mul_add]
  have bound : stop < p.wordWidth.maxAddr := by
    rw [midEq]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt
  have left := bindLength l' ba (by
    rw [eq]; exact closedLen.mpr ⟨names.symm ▸ keepPos [] [m,j] cl,cm⟩) (n := k.toNat)
    ⟨b,(st.evalPos cl).symm.trans hb,em,pos,Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound⟩
  have one := left.set (w := .zeroSlot) bo (by
    rw [eq',eq]; exact Bool.and_eq_true_iff.mpr ⟨cm,cj⟩) ⟨mid,em,ej,pos,bound⟩ trivial
  have finish : stop + stride*(count-k.toNat-1) = b + stride*count := by
    rw [midEq,Nat.sub_sub,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have right := bindLength one bb (by
    rw [eq'',eq]; exact closedLen.mpr ⟨cj,names.symm ▸ keepPos [] [m,j] ch⟩) (n := count-k.toNat-1)
    ⟨stop,ej,by rw [finish]; exact (st.evalPos ch).symm.trans last,pos,by rw [finish]; exact lt⟩
  refine ⟨_,_,?_,right,rfl,rfl,rfl⟩
  have read : t.nat r = some k.toNat := by rw [ThreadState.nat,ThreadState.word,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,hn]; rfl

section Pointers
variable {ty : E} {owner : Owner PoolRef} {l off : Nat} {b : AllocBlock}

theorem depOther {v : View} (deps : RegDep v) {r k} (ne : k ≠ r) (w bound) :
    (deps.set r w bound).get k = deps.get k := by
  unfold RegDep.set RegDep.get
  split
  · unfold RegDep.erase
    dsimp only
    rw [SortedMap.find?_erase_ne _ ne]
  · dsimp only
    rw [SortedMap.find?_insert_ne _ _ ne]

def attach (u : ThreadState) (d : Nat) (z : RawVal) (v : View) (bound : v.le u.acqView) :=
  {u with regs := u.regs.insert d z, deps := u.deps.set d v bound}

theorem bindDep {ty z} (loc : Local p g s.heap t a u x i)
    (bind : x.bindV d ty = some y) (closed : ty.closedIn x.names = true)
    (v : View) (bound : v.le u.acqView) (sat : ConcValSat p s.heap.raw g.pools g.log i ty z)
    (vis : ValVisible p s.heap g.pools g.atoms g.log i u.curView (u.curView.join v) ty z) :
    Local p g s.heap t a (attach u d z v bound) y i := by
  refine Local.bind (loc.move (z := attach u d z v bound)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (View.refl _) (View.refl _) ?_)
    bind closed (SortedMap.find?_insert_same ..) sat ?_
  rotate_left
  · change ValVisible _ _ _ _ _ _ _ (u.curView.join ((u.deps.set d v bound).get d)) _ _
    rw [RegDep.get_set]; exact vis
  intro j lt
  have ne : j ≠ d := Nat.ne_of_lt ((Ctx.bindV_inv bind).1.symm ▸ lt)
  refine ⟨SortedMap.find?_insert_ne _ _ ne,?_⟩
  change (u.curView.join _).le (u.curView.join ((u.deps.set d v bound).get j))
  rw [depOther _ ne]; exact View.refl _

theorem moveOne {z} (d : Nat) (hit : t.regs.find? r = some z) :
    t.moves [d] [r] = some (attach t d z (t.deps.get r) (t.deps.get_le r)) := by
  change (((t.regs.find? r >>= fun v => some (t.regs.insert d v)) >>= fun regs => some regs)
    >>= fun regs => some {t with regs, deps := t.deps.set d (t.deps.get r) (t.deps.get_le r)}) = _
  rw [hit]; rfl

theorem ptrJoin {j} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.ptrJoin d r j) = some y) :
    Registers p ft g s t a y (.ptrJoin d r j) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i ty owner lo mid
  cases owner <;> try contradiction
  rename_i c
  obtain ⟨v,hv2,rest⟩ := option_bind_some rest
  cases v <;> try contradiction
  rename_i _ _ _ hi
  obtain ⟨_,chk,bind⟩ := option_bind_some rest
  have hj : a.ctx.val j = some (.ptr ty (.cell c) mid hi) := of_decide_eq_true (guarded chk)
  have cl := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  have ch := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hj)
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ hv
  obtain ⟨z',hr',sat',vis'⟩ := ctx.act.regsSat _ _ hj
  cases z <;> try contradiction
  rename_i l off
  cases z' <;> try contradiction
  rename_i l' off'
  obtain ⟨b,last,al,n,get,own,first,lastEq,le,_,align,aligned,size,pos,div⟩ := sat
  obtain ⟨b',stop,_,n',get',own',midEq,stopEq,le',sz,_,_,size',_,div'⟩ := sat'
  have same : b.loc = b'.loc := Option.some.inj (Eq.trans (Eq.symm own) own')
  have geom := ctx.heap.heap.geometry
  have loc := (blockInfo geom get).1.symm.trans (same.trans (blockInfo geom get').1)
  subst l'
  cases Option.some.inj (get.symm.trans get')
  cases Option.some.inj (size.symm.trans size')
  cases Option.some.inj (midEq.symm.trans lastEq)
  have diff : stop - off = (off' - off) + (stop - off') := by
    apply Nat.add_left_cancel (n := off)
    rw [Nat.add_sub_of_le (Nat.le_trans le le'),← Nat.add_assoc,
      Nat.add_sub_of_le le,Nat.add_sub_of_le le']
  refine ⟨_,_,?_,bindDep (Local.start ctx.act) bind
    (Bool.and_eq_true_iff.mpr ⟨cl.1,Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp cl.2).1,(Bool.and_eq_true_iff.mp ch.2).2⟩⟩)
    (t.deps.get r) (t.deps.get_le r) (z := .ptr l off)
    ⟨b,stop,al,n,get,own,first,stopEq,Nat.le_trans le le',sz,align,aligned,size,pos,?_⟩
    trivial,rfl,rfl,rfl⟩
  · intro limit choice; rw [Conc.memory,moveOne d hr]; rfl
  rw [diff]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero div'))

theorem addressInv {one} (get : address env x r one = some ⟨ty,owner,lo,hi⟩) :
    x.val r = some (.ptr ty owner lo hi) ∧
    ∃ n, env.sizeOfElem ty = some n ∧ x.val one = some (.isOne n lo hi) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some get
  cases v <;> try contradiction
  obtain ⟨n,size,rest⟩ := option_bind_some rest
  obtain ⟨_,gd,res⟩ := option_bind_some rest
  cases res
  exact ⟨hv,n,size,of_decide_eq_true (guarded gd)⟩

theorem dataAddress {one id ps cl} (ctx : Context p types env ft g s t a w)
    (get : address env a.ctx r one = some ⟨.data id ps,owner,lo,hi⟩)
    (layout : env.layouts.get id = some cl) :
    a.ctx.val r = some (.ptr (.data id ps) owner lo hi) ∧
    ∃ l off b, t.regs.find? r = some (.ptr l off) ∧
      s.heap.raw.getBlock l = some b ∧ a.inst.evalPos lo = some off ∧
      a.inst.evalPos hi = some (off+cl.byteSize) ∧ 0 < cl.byteSize ∧
      off+cl.byteSize ≤ b.size ∧ (b.baseAddr+off) % cl.align = 0 ∧
      ConcValSat p s.heap.raw g.pools g.log a.inst (.ptr (.data id ps) owner lo hi) (.ptr l off) ∧
      ValVisible p s.heap g.pools g.atoms g.log a.inst t.curView (t.effView r)
        (.ptr (.data id ps) owner lo hi) (.ptr l off) := by
  obtain ⟨ptr,n,size,hOne⟩ := addressInv get
  rw [Env.sizeOfElem,layout] at size
  cases size
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ ptr
  cases z <;> try contradiction
  rename_i l off
  obtain ⟨z',reg,sat',seen⟩ := ctx.act.regsSat _ _ hOne
  cases z' <;> try contradiction
  obtain ⟨start,hs,he,pos,_⟩ := sat'
  rw [Nat.mul_one] at he
  have save := sat
  obtain ⟨b,last,al,_,hb,_,first,stop,_,le,align,aligned,_⟩ := sat
  cases Option.some.inj (hs.symm.trans first)
  cases Option.some.inj (stop.symm.trans he)
  rw [← index_alignOfElem ctx.index,Env.alignOfElem,layout] at align
  cases align
  exact ⟨ptr,l,off,b,hr,hb,first,he,pos,le,aligned,save,vis⟩

private theorem closureArgs {formals bindings args ps}
    (run : List.mapM (closureMapPool formals bindings) ps = some args) :
    ListMatches (ClosureArg formals bindings) args ps := by
  induction ps generalizing args with
  | nil => cases run; trivial
  | cons q qs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨z,hz,rest⟩ := option_bind_some run
    obtain ⟨tail,ht,res⟩ := option_bind_some rest
    cases res
    exact ⟨ClosureArg.of_mapPool hz,ih ht⟩

theorem mkClosure {sid idx one cap xs} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.mkClosure d sid idx r one cap xs) = some y) :
    Registers p ft g s t a y (.mkClosure d sid idx r one cap xs) := by
  change closure env a.ctx d sid idx r one cap xs = some y at edge
  obtain ⟨ad,addr,rest⟩ := option_bind_some edge
  split at rest <;> try contradiction
  rename_i id ps pr lo hi
  obtain ⟨cl,hcl,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i k reps tail pads fields
  obtain ⟨pd,hpd,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i q code zs cs arm
  obtain ⟨sig,hs,rest⟩ := option_bind_some rest
  obtain ⟨impl,himpl,rest⟩ := option_bind_some rest
  obtain ⟨_,check,rest⟩ := option_bind_some rest
  obtain ⟨varId,hvar,rest⟩ := option_bind_some rest
  obtain ⟨args,hargs,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i first second more positions
  obtain ⟨_,expected,bind⟩ := option_bind_some rest
  obtain ⟨pre,disc⟩ := Bool.and_eq_true_iff.mp (guarded check)
  obtain ⟨pre,copy⟩ := Bool.and_eq_true_iff.mp pre
  have closed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).1
  obtain ⟨_,l,off,b,hr,hb,start,stop,pos,le,align,sat,vis⟩ := dataAddress ctx addr hcl
  rw [index_layouts ctx.index] at hcl
  rw [index_packs ctx.index] at hpd
  rw [index_sigs ctx.index] at hs himpl
  have spec : ClosureSpec p pr sid idx xs id ps cl k reps pd code sig impl varId args first second :=
    ⟨hcl,of_decide_eq_true disc,pos,⟨tail,pads,fields⟩,hpd,copy,⟨q,zs,cs,arm⟩,hs,himpl,hvar,
      closureArgs hargs,of_decide_eq_true (guarded expected)⟩
  obtain ⟨b',_,_,_,hb',own,_⟩ := sat
  cases Option.some.inj (hb.symm.trans hb')
  obtain ⟨pid,last,et,hid,_,lastEq,resolve,back⟩ := vis
  cases Option.some.inj (lastEq.symm.trans stop)
  refine ⟨_,_,?_,bindDep (Local.start ctx.act) bind closed (t.deps.get r) (t.deps.get_le r)
    (z := .ptr l off) ⟨b,hb,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) le,own⟩
    ⟨pid,id,ps,cl,k,reps,pd,code,sig,impl,varId,args,first,second,et,hid,spec,resolve,
      ⟨b,hb,align⟩,back⟩,rfl,rfl,rfl⟩
  intro limit choice; rw [Conc.memory,moveOne d hr]; rfl

theorem noHistory {ms : List MemMsg} {l} (none : ∀ m ∈ ms, m.loc ≠ l) (k) :
    (historyView ms).get (l,k) = 0 := by
  induction ms with
  | nil => exact View.get_empty _
  | cons m ms ih =>
    rw [historyView_cons,View.get_join,ih (fun _ mem => none _ (.tail _ mem)),
      MemMsg.stamp,View.get_range_out]
    · rfl
    intro i _ _ eq
    exact none m (.head _) (congrArg Prod.fst eq.symm)

theorem staticVisible {h : ViewHeap} (wf : h.Consistent ww)
    (get : h.raw.getBlock l = some b) (stat : b.isStatic = true) (lo hi v) :
    RangeVisible h ⟨l,lo,hi⟩ v := by
  have none : ∀ m ∈ h.msgs, m.loc ≠ l := by
    intro m mem eq
    obtain ⟨_,b',hb',dyn,_⟩ := wf.targets _ mem
    rw [eq,get] at hb'
    cases hb'; cases stat.symm.trans dyn
  constructor
  intro k _ _
  change (historyView h.msgs).get (l,k) ≤ _
  rw [noHistory none]; exact Nat.zero_le _

private theorem pass {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (if b then (throw msg >>= k) else k ()) = .ok ()) : b = false ∧ k () = .ok () := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

theorem staticsOK (idx : index p = some env) (verified : verifyProg p = .ok ()) :
    p.statics.all (staticOK env) = true := by
  rw [verifyProg,idx] at verified
  have neg := (pass (pass (pass (pass (pass verified).2).2).2).2).1
  rw [← (index_sound idx).prog]
  exact Bool.not_eq_false' _ |>.mp neg

private theorem staticArgs (i : Inst) (ps : List DeclPool) :
    (ps.map toStatic).mapM i.poolId = some (ps.map fun _ => poolKey .static) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,Verify.mapM_cons,ih]; rfl

theorem staticElem (i : Inst) (Γ : NomScope) (ty : ElemTy DeclPool) :
    resolveElem i.poolId (ty.mapPool toStatic) = some (Static.resolved ty) ∧
    (ty.mapPool toStatic).closedIn Γ = true := by
  have closed (ps : List DeclPool) : (ps.map toStatic).all Γ.closedPoolRef = true := by
    induction ps with
    | nil => rfl
    | cons p ps ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩
  cases ty with
  | bits => exact ⟨rfl,rfl⟩
  | data id ps | pack id ps =>
    refine ⟨?_,closed ps⟩
    rw [ElemTy.mapPool,resolveElem,staticArgs]; rfl

theorem staticBacked {decl : StaticDecl} {bs} (ctx : Context p types env ft g s t a w)
    (mem : decl ∈ p.statics) (bl : Static.Block p.wordWidth s.heap.raw decl l b bs)
    (copy : decl.elemTy.isCopy p.schema p.packs = true) (v) :
    PoolPtrBacked p s.heap g.pools g.atoms g.log 0 ⟨l,0,decl.bytes.length⟩
      (Static.resolved decl.elemTy) v := by
  have loans := ctx.heap.loans
  obtain ⟨l',loc,permanent⟩ := loans.permanent _ mem
  cases Option.some.inj (bl.loc.symm.trans loc)
  have live := ((blockInfo ctx.heap.heap.geometry bl.get).2.2.2 bl.static).1
  refine ⟨⟨b,bl.get,fun _ => live,Nat.zero_le _,Nat.le_of_eq bl.size.symm,fun _ => bl.static,?_⟩,
    fun _ => ⟨?_,(permanent 0 0).map_R (View.bot v) (fun _ owned => owned.mono (View.bot v)),
      staticVisible ctx.heap.consistent bl.get bl.static ..⟩,?_⟩
  · intro pe get; rw [loans.static] at get; cases get
  · rw [Static.resolved,ElemTy.isCopy_mapPool]; exact copy
  intro pe get; rw [loans.static] at get; cases get

theorem mapSize {A B} (f : A → B) (e : ElemTy A) (sc : Schema) :
    (e.mapPool f).byteSize? ww sc = e.byteSize? ww sc := by cases e <;> rfl

theorem mapAlign {A B} (f : A → B) (e : ElemTy A) (sc : Schema) :
    (e.mapPool f).align? ww sc = e.align? ww sc := by cases e <;> rfl

theorem staticPtr {len m j sid} (ctx : Context p types env ft g s t a w)
    (verified : verifyProg p = .ok ())
    (edge : memory env a.ctx (.staticPtr d len m j sid) = some y) :
    Registers p ft g s t a y (.staticPtr d len m j sid) := by
  obtain ⟨decl,hdecl,rest⟩ := option_bind_some edge
  rw [index_constants ctx.index] at hdecl
  have key := List.find?_some hdecl
  have id : decl.id = sid := Nat.beq_eq.mp key
  subst sid
  have mem := List.mem_of_find?_eq_some hdecl
  obtain ⟨al,n,rs,checked⟩ := staticOK_inv (allTrue.mp (staticsOK ctx.index verified) decl mem)
  obtain ⟨l,b,bs,bl⟩ := Static.block ctx.heap.heap.statics mem
  obtain ⟨x,run,rest⟩ := option_bind_some rest
  obtain ⟨n',sz,bind⟩ := option_bind_some rest
  have size := checked.size
  have align := checked.alignment
  rw [index_sizeOfElem ctx.index,mapSize] at sz
  rw [index_sizeOfElem ctx.index] at size
  rw [index_alignOfElem ctx.index] at align
  cases Option.some.inj (size.symm.trans sz)
  obtain ⟨x',bp,blen,eq⟩ := bindTwo bind
  obtain ⟨loc,_,em,ej,cm,cj,_⟩ := pairFresh (Local.start (g := g) ctx.act) run 0 decl.bytes.length
  let inst := update a.inst a.inst.noms.cell (pairPos a.inst m j 0 decl.bytes.length)
  obtain ⟨resolve,closed⟩ := staticElem inst x.names decl.elemTy
  have info := blockInfo ctx.heap.heap.geometry bl.get
  have copy : decl.elemTy.isCopy p.schema p.packs = true := by
    rw [← (index_sound ctx.index).prog]; exact checked.copy
  have aligned := info.2.2.1
  rw [bl.align] at aligned
  have ptr := loc.set bp (w := .ptr l 0)
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closed,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨cm,cj⟩⟩)
    ⟨b,decl.bytes.length,al,n,bl.get,bl.static,em,ej,Nat.zero_le _,Nat.le_of_eq bl.size.symm,
      (mapAlign ..).trans align,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
        (Nat.dvd_of_mod_eq_zero checked.divides) (Nat.dvd_of_mod_eq_zero aligned)),
      (mapSize ..).trans size,checked.stridePos,checked.whole⟩
    ⟨0,decl.bytes.length,_,rfl,em,ej,resolve,fun _ => staticBacked ctx mem bl copy _⟩
  have scale : 0 + n*(decl.bytes.length / n) = decl.bytes.length := by
    rw [Nat.zero_add,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero checked.whole)]
  have final := bindLength ptr blen (by rw [eq]; exact closedLen.mpr ⟨cm,cj⟩)
    (n := decl.bytes.length / n) ⟨0,em,by rw [scale]; exact ej,checked.stridePos,by
      rw [scale,← bl.size]; exact info.2.1⟩
  refine ⟨_,_,?_,final,rfl,rfl,rfl⟩
  intro limit choice
  rw [Conc.memory,hdecl,bl.loc]
  dsimp only [Bind.bind,Option.bind]
  rw [size]
  dsimp only [guard]
  rw [ite_eq_left checked.stridePos]; rfl

theorem permEmpty {x y : Perm} (op : PCM.op x y = some .empty) : x = .empty := by
  change Perm.op x y = some .empty at op
  cases x <;> cases y <;> first | rfl | cases op | skip
  all_goals
    rw [Perm.op] at op
    first | (split at op <;> try contradiction) | skip
    cases opt : PosDyadic.add? _ _ <;> rw [opt] at op <;> cases op

theorem factorEmpty {x : WorldPerm} (fac : Factor x .empty) : x = .empty := by
  obtain ⟨y,op⟩ := fac
  apply SortedFinMap.ext
  intro k
  exact permEmpty (SortedFinMap.op_lookup op k)

section Ranges
variable {h : ViewHeap} {v : View} {log : PackLog} {pools : PoolTable} {atoms : AtomicTable}
  {R : View → PackEntry → Prop} {tid frame : Nat} {exact : Bool}
  {et : ElemTy Nat} {pid stop : Nat} {inner : WorldPerm}

theorem splitRange (size : et.byteSize? p.wordWidth p.schema = some stride) (pos : 0 < stride)
    (n : Nat) (bound : off + stride*n ≤ stop)
    (vis : ElemRangeVisible p h pools atoms log R tid frame v exact ⟨l,off,stop⟩ et inner) :
    ∃ a b, PCM.op a b = some inner ∧
      ElemRangeVisible p h pools atoms log R tid frame v exact ⟨l,off,off+stride*n⟩ et a ∧
      ElemRangeVisible p h pools atoms log R tid frame v exact ⟨l,off+stride*n,stop⟩ et b := by
  induction n generalizing off inner with
  | zero => exact ⟨.empty,inner,PCM.op_unit_left _,.nil,vis⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (stride*n),← Nat.add_assoc] at bound ⊢
    cases vis with
    | nil =>
      exact False.elim (Nat.not_lt_of_ge bound
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (Nat.le_add_right ..)))
    | cons sz _ hd tl op =>
      rw [size] at sz; cases sz
      obtain ⟨a,b,ab,first,last⟩ := ih bound tl
      obtain ⟨c,ca,cb⟩ := PCM.op_assoc_left ab op
      exact ⟨c,b,cb,.cons size pos hd first ca,last⟩

theorem frozenFactor {x} (fac : Factor x inner) (old : FrozenWorld pools pid inner) :
    FrozenWorld pools pid x := by
  obtain ⟨q,pe,sync,total,rest,dom,get,live,mode,prod,op⟩ := old
  obtain ⟨k,eq⟩ := fac.trans (show Factor inner total from ⟨rest,op⟩)
  exact ⟨q,pe,sync,total,k,dom,get,live,mode,prod,eq⟩

theorem worldFactor {x} (fac : Factor x inner) (old : WorldVisible h inner v) :
    WorldVisible h x v := by
  obtain ⟨_,op⟩ := fac; exact (WorldVisible.factor op old).1

def SubElements (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (b d : ByteRange) (et u : ElemTy Nat) :=
  ∀ v w, ElemRangeVisible p h pools atoms log (OwnedEntry p h pools atoms log) 0 0 v false b et w →
    ∃ x, Factor x w ∧ ElemRangeVisible p h pools atoms log (OwnedEntry p h pools atoms log)
      0 0 v false d u x ∧ (u.isCopy p.schema p.packs = true → et.isCopy p.schema p.packs = false → x = .empty)

theorem subBacked {low high : Nat} {u : ElemTy Nat}
    (old : PoolPtrBacked p h pools atoms log pid ⟨l,off,stop⟩ et v)
    (lo : off ≤ low) (order : low ≤ high) (hi : high ≤ stop)
    (derived : RwDerived p h.raw ⟨l,off,stop⟩ et ⟨l,low,high⟩ u)
    (cp : et.isCopy p.schema p.packs = true → u.isCopy p.schema p.packs = true)
    (sub : SubElements p h pools atoms log ⟨l,off,stop⟩ ⟨l,low,high⟩ et u) :
    PoolPtrBacked p h pools atoms log pid ⟨l,low,high⟩ u v := by
  have seen {z} (rv : RangeVisible h ⟨l,off,stop⟩ z) : RangeVisible h ⟨l,low,high⟩ z :=
    ⟨fun k x y => rv.caught k (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y hi)⟩
  have lt (ne : low < high) : off < stop :=
    Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le ne hi)
  obtain ⟨b,get,alive,_,size,stat,dyn⟩ := old.block
  refine ⟨⟨b,get,fun ne => alive (lt ne),order,Nat.le_trans hi size,stat,
    fun pe hp mode ne => dyn pe hp mode (lt ne)⟩,?_,?_⟩
  · intro eq
    obtain ⟨copy,vis,rv⟩ := old.static eq
    obtain ⟨x,fac,els,_⟩ := sub _ _ vis
    cases factorEmpty fac
    exact ⟨cp copy,els,seen rv⟩
  intro pe hp live
  have d := old.dynamic pe hp live
  cases mode : pe.mode <;> rw [mode] at d
  · obtain ⟨slots,slice,vis,rv⟩ := d
    obtain ⟨x,fac,els,_⟩ := sub _ _ vis
    cases factorEmpty fac
    refine ⟨fun k x y => slots k (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y hi),?_,els,seen rv⟩
    intro ne
    obtain ⟨sl,mem,der⟩ := slice (lt ne)
    exact ⟨sl,mem,.trans der derived⟩
  · obtain ⟨⟨w,vis,copy,frozen,world⟩,slots,rv⟩ := d
    obtain ⟨x,fac,els,empty⟩ := sub _ _ vis
    refine ⟨⟨x,els,?_,frozenFactor fac frozen,worldFactor fac world⟩,
      fun k a b => slots k (Nat.le_trans lo a) (Nat.lt_of_lt_of_le b hi),seen rv⟩
    intro uc
    cases eq : et.isCopy p.schema p.packs with
    | false => exact empty uc eq
    | true => rw [copy eq] at fac; exact factorEmpty fac

theorem splitBacked (old : PoolPtrBacked p h pools atoms log pid ⟨l,off,stop⟩ et v)
    (size : et.byteSize? p.wordWidth p.schema = some stride) (pos : 0 < stride) (n : Nat)
    (bound : off + stride*n ≤ stop) (div : (stop - (off+stride*n)) % stride = 0) :
    PoolPtrBacked p h pools atoms log pid ⟨l,off,off+stride*n⟩ et v ∧
    PoolPtrBacked p h pools atoms log pid ⟨l,off+stride*n,stop⟩ et v := by
  have multiple : (off+stride*n-off) % stride = 0 := by
    rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
  constructor
  · refine subBacked old (Nat.le_refl _) (Nat.le_add_right ..) bound
      (.subrange size pos rfl (Nat.le_refl _) (Nat.le_add_right ..) bound
        (by change (off-off)%stride = 0; rw [Nat.sub_self,Nat.zero_mod]) multiple) id ?_
    intro z w vis
    obtain ⟨x,y,op,a,_⟩ := splitRange size pos n bound vis
    exact ⟨x,⟨y,op⟩,a,fun ht hf => False.elim (by cases ht.symm.trans hf)⟩
  refine subBacked old (Nat.le_add_right ..) bound (Nat.le_refl _)
    (.subrange size pos rfl (Nat.le_add_right ..) bound (Nat.le_refl _) multiple div) id ?_
  intro z w vis
  obtain ⟨x,y,op,_,b⟩ := splitRange size pos n bound vis
  rw [PCM.op_comm] at op
  exact ⟨y,⟨x,op⟩,b,fun ht hf => False.elim (by cases ht.symm.trans hf)⟩
end Ranges

theorem strideAlign {al} (idx : index p = some env) (sc : schemaOK env = true)
    (align : ty.align? p.wordWidth p.schema = some al) (size : ty.byteSize? p.wordWidth p.schema = some stride) :
    al ∣ stride := by
  cases ty with
  | bits rep flag =>
    cases flag <;> cases align <;> cases size
    · exact Nat.dvd_refl _
    · exact Nat.one_dvd _
  | pack =>
    cases align; cases size; exact Nat.dvd_mul_left ..
  | data id ps =>
    rw [← index_sizeOfElem idx,Env.sizeOfElem] at size
    rw [← index_alignOfElem idx,Env.alignOfElem] at align
    cases get : env.layouts.get id <;> rw [get] at align size <;> try contradiction
    cases align; cases size
    have check := Static.layout_of_get idx sc get
    exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1).2)

theorem resolvedSize {et} (res : resolveElem i.poolId ty = some et) (sc) :
    et.byteSize? ww sc = ty.byteSize? ww sc := by
  cases ty with
  | bits => cases res; rfl
  | data | pack =>
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq; rfl

theorem splitVis {n stop}
    (vis : ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
      (.ptr ty owner lo hi) (.ptr l off))
    (size : ty.byteSize? p.wordWidth p.schema = some stride) (pos : 0 < stride)
    (bound : off + stride*n ≤ stop) (div : (stop - (off+stride*n)) % stride = 0)
    {mid} (em : i.evalPos mid = some (off+stride*n)) (eh : i.evalPos hi = some stop) :
    ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
        (.ptr ty owner lo mid) (.ptr l off) ∧
    ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
        (.ptr ty owner mid hi) (.ptr l (off+stride*n)) := by
  cases owner with
  | cell => exact ⟨trivial,trivial⟩
  | pool =>
    obtain ⟨pid,last,et,hid,first,he,resolve,back⟩ := vis
    cases Option.some.inj (he.symm.trans eh)
    have parts := fun live => splitBacked (back live)
      ((resolvedSize resolve p.schema).trans size) pos n bound div
    exact ⟨⟨pid,_,et,hid,first,em,resolve,fun live => (parts live).1⟩,
      ⟨pid,_,et,hid,em,eh,resolve,fun live => (parts live).2⟩⟩

theorem partLengths {j k} (run : partition x stride lo hi j k = some hi') :
    x.val j = some (.len stride lo hi') ∧ x.val k = some (.len stride hi' hi) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some run
  cases v <;> try contradiction
  obtain ⟨_,gd,res⟩ := option_bind_some rest
  obtain ⟨pre,right⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨s,a⟩ := Bool.and_eq_true_iff.mp pre
  cases Nat.beq_eq.mp s; cases of_decide_eq_true a; cases res
  exact ⟨hv,of_decide_eq_true right⟩

theorem ptrSplit {e j k} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.ptrSplit d e stride r j k) = some y) :
    Registers p ft g s t a y (.ptrSplit d e stride r j k) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i ty owner lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have size := of_decide_eq_true (guarded chk)
  rw [index_sizeOfElem ctx.index] at size
  obtain ⟨mid,hm,bind⟩ := option_bind_some rest
  obtain ⟨hj,hk⟩ := partLengths hm
  obtain ⟨n,hn,⟨b,first,em,pos,_⟩⟩ := readLength ctx hj
  obtain ⟨m,_,⟨b',em',last,_,_⟩⟩ := readLength ctx hk
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ hv
  cases z <;> try contradiction
  rename_i l off
  obtain ⟨blk,stop,al,sz,get,own,elo,ehi,_,len,align,aligned,size',_⟩ := sat
  have sameOff := Option.some.inj (first.symm.trans elo)
  subst b
  cases Option.some.inj (em'.symm.trans em)
  cases Option.some.inj (ehi.symm.trans last)
  have bound := Nat.le_add_right (off+stride*n) (stride*m)
  have div (start count : Nat) : (start+stride*count-start)%stride = 0 := by
    rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
  obtain ⟨vl,vr⟩ := splitVis (t := t) (r := r) vis size pos bound (div ..) em last
  obtain ⟨x,bd,be,eq⟩ := bindTwo bind
  obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  obtain ⟨cl,ch⟩ := Bool.and_eq_true_iff.mp ends
  have cm := (closedLen.mp (ctx.act.valsClosed _ _ hj)).2
  let u := attach t d (.ptr l off) (t.deps.get r) (t.deps.get_le r)
  have left : Local p g s.heap t a u x a.inst := bindDep (Local.start ctx.act) bd
    (Bool.and_eq_true_iff.mpr ⟨pre,Bool.and_eq_true_iff.mpr ⟨cl,cm⟩⟩)
    (t.deps.get r) (t.deps.get_le r) (z := .ptr l off)
    ⟨blk,_,al,stride,get,own,elo,em,Nat.le_add_right ..,Nat.le_trans bound len,
      align,aligned,size,pos,div ..⟩ vl
  have al' : (blk.baseAddr + (off + stride*n)) % al = 0 := by
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero aligned)
      (Nat.dvd_trans (strideAlign ctx.index ctx.schema align size) (Nat.dvd_mul_right ..)))
  have eff : (t.effView r).le (u.curView.join (u.deps.joinDeps [r,j])) := by
    have same : u.deps.get r = t.deps.get r := by
      change (t.deps.set d (t.deps.get r) (t.deps.get_le r)).get r = _
      by_cases ed : r = d
      · subst d; rw [RegDep.get_set]
      exact depOther _ ed _ _
    rw [RegDep.joinDeps,same]
    exact View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
  have right := bindDep left be (by
    rw [eq]; exact Bool.and_eq_true_iff.mpr ⟨pre,Bool.and_eq_true_iff.mpr ⟨cm,ch⟩⟩)
    (u.deps.joinDeps [r,j]) (u.deps.joinDeps_bound _) (z := .ptr l (off+stride*n))
    ⟨blk,_,al,stride,get,own,em,last,bound,len,align,al',size,pos,div ..⟩
    (vr.mono (View.refl _) eff)
  refine ⟨_,_,?_,right,rfl,rfl,rfl⟩
  have read : t.ptr r = some (l,off) := by rw [ThreadState.ptr,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,moveOne d hr,hn]; rfl

/-- Expose the depth argument of the schema's structural copy check. -/
private def copyAt (sc : Schema) (pk : PackTable) (fuel : Nat) (ty : ElemTy DeclPool) : Bool :=
  match ty with
  | .bits .. => true
  | .pack k .. => (pk.lookup? k).any PackDecl.isCopy
  | .data k _ => match fuel with
    | 0 => false
    | n+1 => (sc.lookup? k).any fun cl => true &&
        cl.arms.all fun arm => arm.fields.all fun f => copyAt sc pk n f.ty

private theorem dataCopy {sc pk k ps} :
    (ElemTy.data (P := Nat) k ps).isCopy sc pk = copyAt sc pk sc.length (.data k []) := by rfl'

private theorem copyMono {sc pk} (n) (ty : ElemTy DeclPool)
    (ok : copyAt sc pk n ty = true) : copyAt sc pk (n+1) ty = true := by
  induction n generalizing ty with
  | zero => cases ty <;> first | exact ok | contradiction
  | succ n ih =>
    cases ty <;> try exact ok
    rename_i k ps
    rw [copyAt] at ok ⊢
    cases get : sc.lookup? k <;> rw [get] at ok <;> try contradiction
    rename_i cl
    change (cl.arms.all fun arm => arm.fields.all fun f => copyAt sc pk n f.ty) = true at ok
    refine Bool.and_eq_true_iff.mpr ⟨rfl,allTrue.mpr ?_⟩
    intro arm mem
    exact allTrue.mpr fun f hf => ih _ (allTrue.mp (allTrue.mp ok arm mem) f hf)

private theorem copyResolve {sc pk n} {ty : ElemTy DeclPool} {et} {f : DeclPool → Option Nat}
    (res : resolveElem f ty = some et) :
    copyAt sc pk n ty = copyAt sc pk n (et.mapPool (fun _ => DeclPool.static)) := by
  cases ty with
  | bits => cases res; rfl
  | data | pack =>
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq; rw [copyAt.eq_def,copyAt.eq_def]; rfl

theorem copyCheck {sc pk} (ty : ElemTy Nat) :
    ty.isCopy sc pk = copyAt sc pk sc.length (ty.mapPool (fun _ => DeclPool.static)) := by
  cases ty with
  | bits | pack => rw [copyAt.eq_def]; rfl
  | data => rw [dataCopy,copyAt.eq_def,copyAt.eq_def]; rfl

theorem copyField {k ps cl arm f et} {fn : DeclPool → Option Nat}
    (copy : (ElemTy.data (P := Nat) k ps).isCopy p.schema p.packs = true)
    (get : p.schema.lookup? k = some cl) (ha : arm ∈ cl.arms) (hf : f ∈ arm.fields)
    (res : resolveElem fn f.ty = some et) : et.isCopy p.schema p.packs = true := by
  rw [dataCopy] at copy
  rw [copyCheck,← copyResolve res]
  generalize p.schema.length = n at *
  cases n with
  | zero => contradiction
  | succ n =>
    rw [copyAt,get] at copy
    change (cl.arms.all fun a => a.fields.all fun f => copyAt p.schema p.packs n f.ty) = true at copy
    exact copyMono n _ (allTrue.mp (allTrue.mp copy arm ha) f hf)

theorem nilWorld {h pools atoms log R tid frame v}
    (vis : CapListVis p h pools atoms log R tid frame v i [] w) : w = .empty := by
  cases vis; rfl

theorem copyEmpty {h : ViewHeap} {v : View} {et : ElemTy Nat} {n}
    (vis : ElemVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 v false l off et w)
    (copy : copyAt p.schema p.packs n (et.mapPool (fun _ => DeclPool.static)) = true) :
    w = .empty := by
  induction n generalizing l off et w with
  | zero | succ =>
    cases vis with
    | bits => rfl
    | pack _ sat _ _ _ _ _ _ caps _ =>
      rw [copyAt.eq_def] at copy
      change (p.packs.lookup? _).any PackDecl.isCopy = true at copy
      rw [sat.decl] at copy
      have empty := allTrue.mp (show _ from copy)
        _ (List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm))
      rw [PackEntry.caps,List.isEmpty_iff.mp empty,List.map_nil] at caps
      exact nilWorld caps
    | data decl ar disc sel fields =>
      try contradiction
      all_goals
        rename_i n ih k ps cl j arm
        rw [ElemTy.mapPool,copyAt,decl] at copy
        change (cl.arms.all fun a => a.fields.all fun f => copyAt p.schema p.packs n f.ty) = true at copy
        have ok := allTrue.mp copy arm (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
        clear copy sel
        generalize arm.fields = fs at fields ok
        induction fs generalizing w with
        | nil => cases fields; rfl
        | cons f fs tail =>
          cases fields with
          | cons res hd tl op =>
            have cp := allTrue.mp ok f (.head _)
            rw [copyResolve res] at cp
            have a := ih hd cp
            have b := tail tl (allTrue.mpr (fun z m => allTrue.mp ok z (.tail _ m)))
            rw [a,b] at op
            exact Option.some.inj (op.symm.trans (PCM.op_unit_left _))

private theorem permForward {A : Type} {a : A} {xs ys} (perm : List.Perm xs ys)
    (mem : a ∈ xs) : a ∈ ys := by
  induction perm with
  | nil => exact mem
  | cons _ _ ih =>
    cases mem with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih m)
  | swap =>
    cases mem with
    | head => exact .tail _ (.head _)
    | tail _ m =>
      cases m with
      | head => exact .head _
      | tail _ n => exact .tail _ (.tail _ n)
  | trans _ _ left right => exact right (left mem)

theorem fieldGeometry {cl arm j k f}
    (geo : geometry env cl arm j = true) (sel : listGet arm.fields k = some f) :
    ∃ n, FieldAt env cl f (f.off,n) ∧ 0 < n ∧ f.off+n ≤ cl.byteSize := by
  obtain ⟨fs,_,fields,_,perm,tile⟩ := geometry_sound geo
  obtain ⟨⟨b,n⟩,atField,ok⟩ := fields _ _ ((listGet_eq ..).symm.trans sel)
  have eq : b = f.off := ok.offset
  subst b
  have hit := permForward perm (List.mem_append.mpr (.inl (List.mem_of_getElem? atField)))
  exact ⟨n,ok,(tile.bounds.2 _ hit).2⟩

private theorem poolList {ps : List PoolRef} {qs} (run : ps.mapM i.poolId = some qs)
    (args : List DeclPool) :
    (args.map (fun r => (r.inst .static ps).getD .static)).mapM i.poolId =
      some (args.map (fun r => (r.inst (poolKey .static) qs).getD (poolKey .static))) := by
  induction args with
  | nil => rfl
  | cons q args ih =>
    rw [List.map_cons,Verify.mapM_cons,ih]
    cases q with
    | static => rfl
    | param k =>
      rw [List.map_cons,DeclPool.inst,DeclPool.inst,listGet_eq,listGet_eq]
      cases get : ps[k]? with
      | some x =>
        obtain ⟨v,hv,eq⟩ := (mapM_inv run).2 k x get
        rw [hv,Option.getD_some,eq]; rfl
      | none =>
        have bound := List.getElem?_eq_none_iff.mp get
        rw [List.getElem?_eq_none (by rw [(mapM_inv run).1]; exact bound)]
        rfl

private theorem resolveList {qs : List Nat} {xs : List DeclPool} {ys}
    (run : xs.mapM (DeclPool.inst (poolKey .static) qs) = some ys) :
    xs.map (fun r => (r.inst (poolKey .static) qs).getD (poolKey .static)) = ys := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨v,hv,rest⟩ := option_bind_some run
    obtain ⟨us,hu,eq⟩ := option_bind_some rest
    cases eq; rw [List.map_cons,hv,ih hu]; rfl

def fieldElem (qs : List Nat) (f : FieldLayout) :=
  f.ty.mapPool fun r => (r.inst (poolKey .static) qs).getD (poolKey .static)

theorem resolveField {ps : List PoolRef} {qs} (run : ps.mapM i.poolId = some qs)
    (f : FieldLayout) : resolveElem i.poolId (fieldType ps f) = some (fieldElem qs f) := by
  unfold fieldType fieldElem
  cases f.ty with
  | bits => rfl
  | data | pack => rw [ElemTy.mapPool,resolveElem,poolList run]; rfl

theorem fieldUnique {qs f et}
    (run : resolveElem (DeclPool.inst (poolKey .static) qs) f.ty = some et) :
    fieldElem qs f = et := by
  obtain ⟨_,ty⟩ := f
  cases ty with
  | bits => cases run; rfl
  | data | pack =>
    obtain ⟨_,hm,eq⟩ := option_bind_some run
    cases eq
    unfold fieldElem; dsimp only
    rw [ElemTy.mapPool,resolveList hm]

theorem closedField {Γ : NomScope} {ps : List PoolRef} (ok : ps.all Γ.closedPoolRef = true)
    (f : FieldLayout) : (fieldType ps f).closedIn Γ = true := by
  have aux (qs : List DeclPool) :
      (qs.map (fun r => (r.inst .static ps).getD .static)).all Γ.closedPoolRef = true := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons,List.all_cons]
      refine Bool.and_eq_true_iff.mpr ⟨?_,ih⟩
      cases q with
      | static => rfl
      | param k =>
        rw [DeclPool.inst,listGet_eq]
        cases get : ps[k]? with
        | none => rfl
        | some x => exact allTrue.mp ok x (List.mem_of_getElem? get)
  unfold fieldType
  cases f.ty <;> first | rfl | exact aux _

section Fields
variable {h : ViewHeap} {cur : View} {k : Nat} {ps : List Nat} {cl : ContainerLayout}
  {arm : ArmLayout} {f : FieldLayout} {n : Nat}

theorem pickField {fs : List FieldLayout} (mem : f ∈ fs)
    (vis : FieldsVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false l off ps fs w) :
    resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some (fieldElem ps f) ∧
    ∃ x, Factor x w ∧ ElemVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false l (off+f.off) (fieldElem ps f) x := by
  induction fs generalizing w with
  | nil => cases mem
  | cons a fs ih =>
    cases vis with
    | cons res hd tl op =>
      cases mem with
      | head =>
        have same := fieldUnique (f := f) res
        rw [same]
        exact ⟨res,_,⟨_,op⟩,hd⟩
      | tail _ m =>
        obtain ⟨run,x,fac,els⟩ := ih m tl
        rw [PCM.op_comm] at op
        exact ⟨run,x,fac.trans ⟨_,op⟩,els⟩

private theorem fieldView
    (layout : p.schema.lookup? k = some cl) (unit : cl.disc = .unit)
    (sel : listGet cl.arms 0 = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize)
    (vis : ElemRangeVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false ⟨l,off,off+cl.byteSize⟩ (.data k ps) w) :
    ps.length = cl.poolArity ∧
    resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some (fieldElem ps f) ∧
    ∃ x, Factor x w ∧ ElemVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false l (off+f.off) (fieldElem ps f) x := by
  generalize eq : off + cl.byteSize = stop at vis
  cases vis with
  | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos) eq)
  | cons _ _ hd _ op =>
    cases hd with
    | data decl ar disc sa fields =>
      rw [layout] at decl; cases decl
      rw [unit,RawHeap.discArm] at disc; cases disc
      rw [sel] at sa; cases sa
      obtain ⟨res,x,fac,ev⟩ := pickField mem fields
      exact ⟨ar,res,x,fac.trans ⟨_,op⟩,ev⟩

private theorem projectBacked {pid}
    (layout : p.schema.lookup? k = some cl) (unit : cl.disc = .unit)
    (sel : listGet cl.arms 0 = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize) (size : (fieldElem ps f).byteSize? p.wordWidth p.schema = some n)
    (positive : 0 < n) (bound : f.off+n ≤ cl.byteSize)
    (live : LambekSpec.PoolLive g.pools pid)
    (old : PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,off,off+cl.byteSize⟩ (.data k ps) cur) :
    PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,off+f.off,off+f.off+n⟩ (fieldElem ps f) cur := by
  have witness : ∃ v w, ElemRangeVisible p h g.pools g.atoms g.log
      (OwnedEntry p h g.pools g.atoms g.log) 0 0 v false
      ⟨l,off,off+cl.byteSize⟩ (.data k ps) w := by
    rcases live with eq | ⟨pe,hp,alive⟩
    · exact ⟨_,_,(old.static eq).2.1⟩
    have d := old.dynamic pe hp alive
    cases mode : pe.mode <;> rw [mode] at d
    · exact ⟨_,_,d.2.2.1⟩
    obtain ⟨⟨w,vis,_⟩,_⟩ := d
    exact ⟨_,_,vis⟩
  obtain ⟨v,w,ev⟩ := witness
  obtain ⟨ar,res,_⟩ := fieldView layout unit sel mem pos ev
  have endLe : off+f.off+n ≤ off+cl.byteSize := by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _
  refine subBacked old (Nat.le_add_right ..) (Nat.le_add_right ..) endLe
    (.field layout ar rfl (by rw [unit]; rfl) sel mem res size positive bound rfl)
    (fun cp => copyField cp layout (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) mem res) ?_
  intro v w vis
  obtain ⟨_,_,x,fac,elem⟩ := fieldView layout unit sel mem pos vis
  refine ⟨x,fac,.cons size positive elem .nil (PCM.op_unit_right _),?_⟩
  intro cp _
  rw [copyCheck] at cp
  exact copyEmpty elem cp
end Fields

theorem shiftPos {off} (ev : i.evalPos lo = some off) (n) :
    i.evalPos (lo.shift n) = some (off+n) := by
  cases n with
  | zero => exact ev
  | succ n =>
    rw [Inst.evalPos] at ev
    cases get : i.pos.find? lo.baseVar <;> rw [get] at ev <;> try contradiction
    cases ev
    rw [Inst.evalPos,PosExpr.shift,PosExpr.baseVar,get,Nat.add_assoc]; rfl

theorem shiftClosed {Γ : NomScope} (cl : Γ.closedPosExpr lo = true) (n) :
    Γ.closedPosExpr (lo.shift n) = true := by cases n <;> exact cl

theorem projectInv {k j m one b}
    (edge : project env x k j m r one = some b) :
    ∃ ps o l u cl arm f, address env x r one = some ⟨.data k ps,o,l,u⟩ ∧
      env.layouts.get k = some cl ∧ (∀ pr dep, o = .pool pr dep → cl.disc = .unit) ∧
      listGet cl.arms j = some arm ∧ listGet arm.fields m = some f ∧
      fieldVals env ps o l f = some b := by
  unfold project at edge
  obtain ⟨ad,addr,rest⟩ := option_bind_some edge
  split at rest <;> try contradiction
  rename_i id ps o l u
  obtain ⟨cl,get,rest⟩ := option_bind_some rest
  obtain ⟨_,gd,branch⟩ := option_bind_some rest
  cases Nat.beq_eq.mp (guarded gd)
  refine ⟨ps,o,l,u,cl,?_⟩
  cases o with
  | cell =>
    obtain ⟨arm,sel,rest⟩ := option_bind_some branch
    obtain ⟨f,mem,run⟩ := option_bind_some rest
    exact ⟨arm,f,addr,get,fun _ _ h => (nomatch h),sel,mem,run⟩
  | pool =>
    obtain ⟨_,disc,rest⟩ := option_bind_some branch
    obtain ⟨arm,sel,rest⟩ := option_bind_some rest
    obtain ⟨f,mem,run⟩ := option_bind_some rest
    exact ⟨arm,f,addr,get,fun _ _ _ => of_decide_eq_true (guarded disc),sel,mem,run⟩

theorem projectVis {cl : ContainerLayout} {k j ps arm f n}
    (layout : p.schema.lookup? k = some cl) (lay : Verify.layout env cl = true)
    (unit : ∀ pr dep, owner = .pool pr dep → cl.disc = .unit)
    (sel : listGet cl.arms j = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize) (size : f.ty.byteSize? p.wordWidth p.schema = some n)
    (positive : 0 < n) (bound : f.off+n ≤ cl.byteSize)
    (first : i.evalPos lo = some off) (last : i.evalPos hi = some (off+cl.byteSize))
    (vis : ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
      (.ptr (.data k ps) owner lo hi) (.ptr l off)) :
    ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
      (.ptr (fieldType ps f) owner (lo.shift f.off) (lo.shift (f.off+n))) (.ptr l (off+f.off)) := by
  cases owner with
  | cell => trivial
  | pool pr dep =>
    have disc := unit pr dep rfl
    have single := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp lay).1).2
    rw [disc] at single
    have len : cl.arms.length = 1 := Nat.beq_eq.mp single
    have lt := List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)
    obtain ⟨lt',_⟩ := lt
    rw [len] at lt'
    have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt')
    subst j
    obtain ⟨pid,stop,et,hid,_,he,res,back⟩ := vis
    cases Option.some.inj (he.symm.trans last)
    obtain ⟨qs,run,eq⟩ := option_bind_some res
    cases eq
    refine ⟨pid,off+f.off+n,_,hid,shiftPos first _,?_,resolveField run f,?_⟩
    · rw [Nat.add_assoc]; exact shiftPos first _
    intro live
    exact projectBacked layout disc sel mem pos ((mapSize ..).trans size) positive bound live (back live)

theorem ptrField {e k j m one} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.ptrField d e k j m r one) = some y) :
    Registers p ft g s t a y (.ptrField d e k j m r one) := by
  obtain ⟨pair,run,bind⟩ := option_bind_some edge
  obtain ⟨ps,o,lo,hi,cl,arm,f,addr,get,unit,sel,hf,vals⟩ := projectInv run
  obtain ⟨hv,l,off,b,hr,hb,first,last,pos,le,align,sat,vis⟩ := dataAddress ctx addr get
  have lay := Static.layout_of_get ctx.index ctx.schema get
  obtain ⟨n,ok,positive,bound⟩ := fieldGeometry (layout_arm lay sel).1 hf
  obtain ⟨al,ha,_,da,df⟩ := ok.aligned
  have size : env.sizeOfElem f.ty = some n := ok.size
  rw [index_alignOfElem ctx.index] at ha
  rw [index_sizeOfElem ctx.index] at size
  rw [index_layouts ctx.index] at get
  obtain ⟨n',sz,eq⟩ := option_bind_some vals
  rw [index_sizeOfElem ctx.index,fieldType,mapSize,size] at sz
  cases sz; cases eq
  obtain ⟨x,bd,be,names⟩ := bindTwo bind
  obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  obtain ⟨et,owner⟩ := Bool.and_eq_true_iff.mp pre
  have clo := (Bool.and_eq_true_iff.mp ends).1
  have range := Bool.and_eq_true_iff.mpr ⟨shiftClosed clo f.off,shiftClosed clo (f.off+n)⟩
  have aligned : (b.baseAddr + (off + f.off)) % al = 0 := by
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero da) (Nat.dvd_of_mod_eq_zero align))
      (Nat.dvd_of_mod_eq_zero df))
  have inBlock : off+f.off+n ≤ b.size := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left bound _) le
  have high := shiftPos first (f.off+n)
  rw [← Nat.add_assoc] at high
  have low := shiftPos first f.off
  obtain ⟨blk,_,_,_,getBlk,own,_⟩ := sat
  cases Option.some.inj (hb.symm.trans getBlk)
  have seen := projectVis (t := t) (r := r) get lay unit sel
    (List.mem_of_getElem? ((listGet_eq ..).symm.trans hf)) pos size positive bound first last vis
  have eff : (t.effView r).le (t.curView.join (t.deps.joinDeps [r])) :=
    View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
  have ptr := bindDep (Local.start ctx.act) bd
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closedField et f,owner⟩,range⟩)
    (t.deps.joinDeps [r]) (t.deps.joinDeps_bound _) (z := .ptr l (off+f.off))
    ⟨b,off+f.off+n,al,n,hb,own,low,high,Nat.le_add_right ..,inBlock,(mapAlign ..).trans ha,
      aligned,(mapSize ..).trans size,positive,by rw [Nat.add_sub_cancel_left,Nat.mod_self]⟩
    (seen.mono (View.refl _) eff)
  have final := ptr.set be (w := .zeroSlot) (by rw [names]; exact range)
    ⟨off+f.off,low,by rw [Nat.mul_one]; exact high,positive,by
      rw [Nat.mul_one]; exact Nat.lt_of_le_of_lt inBlock (blockInfo ctx.heap.heap.geometry hb).2.1⟩ trivial
  refine ⟨_,_,?_,final,rfl,rfl,rfl⟩
  have read : t.ptr r = some (l,off) := by rw [ThreadState.ptr,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,get]
  dsimp only [Bind.bind,Option.bind]
  rw [sel]; dsimp only [Bind.bind,Option.bind]; rw [hf]; rfl
end Pointers

/-! Removing linear inputs isolates the frame before any heap change. -/
section Resources
variable {h : ViewHeap} {k : Nat} {cap : C} {v : View} {tid frame : Nat}

abbrev Resource (p : Prog) (g : ConcGhost) (h : ViewHeap) (tid frame : Nat) (v : View) :=
  CapVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) tid frame v

abbrev Resources (p : Prog) (g : ConcGhost) (h : ViewHeap) (tid frame : Nat) (v : View) :=
  CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) tid frame v

private theorem projectCaps {xs ys : CapPorts} (perm : xs.Perm ys) :
    (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
  induction perm with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ left right => exact left.trans right

theorem extractCap (take : x.take k = some (cap,y))
    (all : Resources p g h tid frame v i (x.liveCaps.map Prod.snd) w) :
    ∃ b rest, Resource p g h tid frame v i cap b ∧
      Resources p g h tid frame v i (y.liveCaps.map Prod.snd) rest ∧ PCM.op b rest = some w := by
  cases CapListVis_perm (projectCaps (Ctx.take_liveCaps take)) all with
  | cons hd tl op => exact ⟨_,_,hd,tl,op⟩

theorem takeVal (take : x.take k = some (cap,y)) (j) : y.val j = x.val j := by
  rw [Ctx.val,Ctx.take_preserves_vs take]; rfl

theorem takeOld {j c} (take : x.take k = some (cap,y)) (get : y.cap j = some c) :
    x.cap j = some c := by
  by_cases eq : j = k
  · subst j; rw [Ctx.take_cap_same take] at get; cases get
  exact (Ctx.take_cap_ne take eq).symm.trans get

theorem rangeEq {c l start stop}
    (loc : i.evalNom .cell c = some l) (first : i.evalPos lo = some start)
    (last : i.evalPos hi = some stop) (le : start ≤ stop) :
    i.byteRange c lo hi = some ⟨l,start,stop⟩ := by
  rw [Inst.byteRange,loc,first,last]
  dsimp only [Bind.bind,Option.bind,guard]
  rw [ite_eq_left le]; rfl

theorem cellPtr {c l stop}
    (ctx : Context p types env ft g s t a w) (get : a.ctx.val r = some (.ptr byte (.cell c) lo hi))
    (span : a.inst.byteRange c lo hi = some ⟨l,0,stop⟩) :
    t.ptr r = some (l,0) := by
  obtain ⟨loc,first,_⟩ := byteRange_inv span
  obtain ⟨z,hr,sat,_⟩ := ctx.act.regsSat _ _ get
  cases z <;> try contradiction
  obtain ⟨b,_,_,_,hb,owner,start,_⟩ := sat
  change a.inst.evalNom .cell c = some b.loc at owner
  cases Option.some.inj (start.symm.trans first)
  have eq := (blockInfo ctx.heap.heap.geometry hb).1.symm.trans (Option.some.inj (owner.symm.trans loc))
  rw [ThreadState.ptr,hr,eq]; rfl

theorem uninitWorld {c l n} (pos : 0 < n)
    (span : i.byteRange c lo hi = some ⟨l,0,n⟩)
    (mem : Resource p g h tid frame v i (.mem byte c lo hi .uninit) w) :
    w = slotRange l 0 n .uninit := by
  cases mem with
  | flat den _ _ _ =>
    rw [denoteFlatCap,span] at den
    case x_1 => intros; contradiction
    dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld] at den
    rw [ite_eq_right (fun eq : (0 == n) = true => Nat.ne_of_lt pos (Nat.beq_eq.mp eq))] at den
    exact (Option.some.inj den).symm

end Resources

section Release
variable {l n : Nat} {b : AllocBlock} {stack : Bool}

structure Released (ww : WordWidth) (h : ViewHeap) (l : Loc) (b : AllocBlock) (stack : Bool)
    (h' : ViewHeap) : Prop where
  block : h.raw.getBlock l = some b
  size : 0 < b.size
  alive : b.alive = true
  dynamic : b.isStatic = false
  kind : b.isStack = stack
  freed : h.freeBlock l = some h'
  consistent : h'.Consistent ww
  same : h' = {h with raw := h'.raw}

private theorem releaseBlock {h : ViewHeap} (wf : h.Consistent ww)
    (get : h.raw.getBlock l = some b) (pos : 0 < b.size) (live : b.alive = true)
    (dyn : b.isStatic = false) (kind : b.isStack = stack) :
    ∃ h', Released ww h l b stack h' := by
  have ex : ∃ raw, h.raw.freeBlock l = some raw := by
    rw [RawHeap.freeBlock,get]; dsimp only
    rw [ite_eq_left (And.intro live dyn)]; exact ⟨_,rfl⟩
  obtain ⟨raw,eq⟩ := ex
  have run : h.freeBlock l = some {h with raw} := by rw [ViewHeap.freeBlock,eq]; rfl
  exact ⟨_,get,pos,live,dyn,kind,run,ViewHeap.freeBlock_consistent wf run,rfl⟩

private theorem via {α β} {m : Option α} {k : α → Option β} {b : Option β} {v}
    (eq : m = some v) (next : k v = b) : (m >>= k) = b := by rw [eq]; exact next

private theorem freeCellCore {base mem} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.freeCell r base mem) = some y) :
    ∃ l b h rest mid, (∀ limit choice, Conc.memory p ft limit choice s t (.freeCell r base mem) =
        some ({s with heap := h},t,.free l false)) ∧
      Released p.wordWidth s.heap l b false h ∧ CtxWf y ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.basePerm l) mid = some a.frameWorld := by
  obtain ⟨⟨cap,x⟩,take,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  obtain ⟨_,gd,use⟩ := option_bind_some run
  have ptr := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
  rw [takeVal take] at ptr
  have taken := Ctx.useC_iff.mp use
  obtain ⟨_,mid,baseVis,more,prod⟩ := extractCap take ctx.act.resources
  obtain ⟨_,rest,memVis,tail,join⟩ := extractCap taken more
  cases baseVis with
  | flat den sat _ _ =>
    obtain ⟨⟨l,start,stop⟩,b,range,get,live,dyn,kind,pos,low,high⟩ := sat
    dsimp only at low high get; subst start stop
    have read := cellPtr ctx ptr range
    obtain ⟨h,rel⟩ := releaseBlock ctx.heap.consistent get pos live dyn kind
    rw [denoteFlatCap,(byteRange_inv range).1] at den
    cases den
    rw [uninitWorld pos range memVis] at join
    refine ⟨l,b,h,rest,mid,?_,rel,Ctx.take_wf (Ctx.take_wf ctx.act.context take) taken,tail,join,prod⟩
    intro limit choice
    rw [Conc.memory,Conc.free]
    apply via read
    apply via get
    rw [dyn,kind]
    apply via (rfl : (guard (true = true) : Option Unit) = some ())
    apply via rel.freed
    rfl

private theorem lastFrame {stk : List (Loc × Nat)} {depth}
    (len : depth+1 = stk.length) (get : listGet stk.reverse depth = some (l,n)) :
    ∃ tail, stk = (l,n)::tail ∧ depth = tail.length := by
  cases stk with
  | nil => cases len
  | cons pair tail =>
    have dep := Nat.succ.inj len
    rw [listGet_eq,List.reverse_cons,dep,List.getElem?_append_right
      (by rw [List.length_reverse]; exact Nat.le_refl _),List.length_reverse,Nat.sub_self] at get
    cases get
    exact ⟨_,rfl,dep⟩

private theorem popStackCore {top frame mem j} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.popStack r top frame mem j) = some y) :
    ∃ l b h n stk rest mid pre, t.hwStack = (l,n)::stk ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.popStack r top frame mem j) =
        some ({s with heap := h},{t with hwStack := stk,stackUsed := t.stackUsed-n},.free l true)) ∧
      Released p.wordWidth s.heap l b true h ∧ CtxWf y ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.stackFramePerm l) mid = some a.frameWorld ∧ y.cap j = some (.stackTop stk.length pre) := by
  obtain ⟨⟨cap,x⟩,take,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  rename_i c lo hi depth n al prev next
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have ptr := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
  rw [takeVal take] at ptr
  obtain ⟨z,ht,run⟩ := option_bind_some run
  obtain ⟨z',hm,bind⟩ := option_bind_some run
  have tt := Ctx.useC_iff.mp ht
  have tm := Ctx.useC_iff.mp hm
  have len := ctx.act.stack.1 _ _ _ (takeOld take (Ctx.take_inv tt).1)
  obtain ⟨k,cell,last⟩ := ctx.act.stack.2.1 _ _ _ _ _ _ _ _ _ (Ctx.take_inv take).1
  obtain ⟨stk,stack,dep⟩ := lastFrame len last
  obtain ⟨_,mid,fv,more,prod⟩ := extractCap take ctx.act.resources
  obtain ⟨_,_,tv,more,tprod⟩ := extractCap tt more
  obtain ⟨_,_,mv,tail,mprod⟩ := extractCap tm more
  cases fv with
  | flat den sat _ _ =>
    obtain ⟨⟨l,start,stop⟩,b,range,live,get,kind,pos,low,high⟩ := sat
    dsimp only at low high get; subst start stop
    have read := cellPtr ctx ptr range
    cases Option.some.inj (cell.symm.trans (byteRange_inv range).1)
    obtain ⟨b',hb,alive,_⟩ := live
    rw [get] at hb; cases hb
    have dyn : b.isStatic = false := by
      cases st : b.isStatic
      · rfl
      have bad := ((blockInfo ctx.heap.heap.geometry get).2.2.2 st).2
      cases bad.symm.trans kind
    obtain ⟨h,rel⟩ := releaseBlock ctx.heap.consistent get pos (alive pos) dyn kind
    rw [denoteFlatCap,cell] at den; cases den
    rw [uninitWorld pos range mv] at mprod
    obtain ⟨rest,tjoin,mjoin⟩ := PCM.op_assoc_swap mprod tprod
    have wf := Ctx.take_wf (Ctx.take_wf (Ctx.take_wf ctx.act.context take) tt) tm
    refine ⟨_,b,h,n,stk,rest,mid,prev,stack,?_,rel,Ctx.bindC_wf wf bind,?_,mjoin,prod,?_⟩
    · intro limit choice
      rw [Conc.memory,Conc.free]
      apply via read
      apply via get
      rw [dyn,kind]
      apply via (rfl : (guard (true = true) : Option Unit) = some ())
      apply via rel.freed
      dsimp only [Bool.not_true,Bool.false_eq_true,ite_false]
      rw [stack]
      dsimp only
      rw [show (l == l) = true from Nat.beq_eq.mpr rfl]; rfl
    · rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
      cases tv with
      | flat tok _ _ _ => exact .cons (.flat tok trivial trivial trivial) tail tjoin
    · rw [← dep]; exact Ctx.bindC_cap_same bind wf.floor
end Release

section Allocation
variable {n al addr : Nat} {h : RawHeap}

theorem roundUp (n) (pos : 0 < al) : n ≤ paddedStackBytes n al := by
  let k := n+al-1
  have eq : k+1 = n+al := Nat.sub_add_cancel (Nat.le_trans pos (Nat.le_add_left ..))
  have lt := Nat.add_lt_add_left (Nat.mod_lt k pos) (al*(k/al))
  rw [Nat.div_add_mod] at lt
  have le : k+1 ≤ al*(k/al)+al := lt
  rw [eq,Nat.mul_comm al] at le
  exact Nat.le_of_add_le_add_right le

theorem high {xs : List AllocBlock} (start : Nat) :
    let water := xs.foldl (fun n b => max n (b.baseAddr+b.size)) start
    start ≤ water ∧ ∀ b ∈ xs, b.baseAddr+b.size ≤ water := by
  induction xs generalizing start with
  | nil => exact ⟨Nat.le_refl _,fun _ m => nomatch m⟩
  | cons b xs ih =>
    obtain ⟨le,all⟩ := ih (max start (b.baseAddr+b.size))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) le,?_⟩
    intro a m
    cases m with
    | head => exact Nat.le_trans (Nat.le_max_right ..) le
    | tail _ m => exact all a m

private theorem nextUnused (wf : h.wellFormed ww = true) : h.getBlock h.nextLoc = none := by
  obtain ⟨xs,k,st,code⟩ := h
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    let tail := RawHeap.mk xs k st code
    change (if b.loc = k then some b else tail.getBlock k) = none
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    have lt : b.loc < k := by
      repeat rw [Bool.and_eq_true] at first
      exact of_decide_eq_true first.1.1.1.1.1.1.1
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    exact ih good

theorem defaultAddress (wf : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (pos : 0 < al) (small : paddedStackBytes s.nextAddr al + n < p.wordWidth.maxAddr) :
    (s.heap.raw.allocBlock p.wordWidth (paddedStackBytes s.nextAddr al) n al true).isSome = true := by
  have le := roundUp s.nextAddr pos
  unfold RawHeap.allocBlock
  split
  · rfl
  rename_i bad
  apply False.elim
  apply bad
  refine ⟨nextUnused wf.heap.geometry,Nat.lt_of_lt_of_le wf.positive le,pos,
    Nat.mul_mod_left ..,small,?_⟩
  apply allTrue.mpr
  intro b mem
  exact (Bool.or_eq_true _ _).mpr (.inr (decide_eq_true
    (Nat.le_trans ((high 0).2 b mem) (Nat.le_trans wf.water le))))

def stackRegs (t : ThreadState) (len ptr alignReg l n : Nat) :=
  ((t.number len n).set ptr (.ptr l 0)).set alignReg .zeroSlot

def pushed (t : ThreadState) (len ptr alignReg l n al : Nat) :=
  {stackRegs t len ptr alignReg l n with
    hwStack := (l,paddedStackBytes n al)::t.hwStack, stackUsed := t.stackUsed+paddedStackBytes n al}

structure Reserved (ww : WordWidth) (s : ConcState) (addr n al l : Nat) (h : ViewHeap) : Prop where
  alloc : s.heap.allocBlock ww addr n al true = some (l,h)
  fresh : s.heap.raw.getBlock l = none
  key : l = s.heap.raw.nextLoc
  found : h.raw.getBlock l = some ⟨l,addr,n,al,List.replicate n none,false,true,true⟩
  positive : 0 < al
  aligned : addr % al = 0
  small : addr+n < ww.maxAddr
  consistent : h.Consistent ww
  same : h = {s.heap with raw := h.raw}
  water : Conc.highWater h.raw 0 ≤ max s.nextAddr (addr+n)

theorem highBound {xs : List AllocBlock} {start limit : Nat} (le : start ≤ limit)
    (all : ∀ b ∈ xs, b.baseAddr+b.size ≤ limit) :
    xs.foldl (fun n b => max n (b.baseAddr+b.size)) start ≤ limit := by
  induction xs generalizing start with
  | nil => exact le
  | cons b xs ih =>
    exact ih (Nat.max_le.mpr ⟨le,all b (.head _)⟩) (fun _ m => all _ (.tail _ m))

theorem reserveStack (ctx : Context p types env ft g s t a w)
    (pos : 0 < al) (choice : SchedChoice)
    (sched : ∀ b, choice.allocAddr = some b → (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true)
    (whereAt : addr = choice.allocAddr.getD (paddedStackBytes s.nextAddr al))
    (small : addr+n < p.wordWidth.maxAddr) :
    ∃ l h, Reserved p.wordWidth s addr n al l h := by
  have ok : (s.heap.raw.allocBlock p.wordWidth addr n al true).isSome = true := by
    cases eq : choice.allocAddr <;> rw [eq] at whereAt <;> subst addr
    · exact defaultAddress ctx.heap pos small
    exact sched _ eq
  cases run : s.heap.raw.allocBlock p.wordWidth addr n al true with
  | none => rw [run] at ok; cases ok
  | some pair =>
    obtain ⟨l,raw⟩ := pair
    have alloc : s.heap.allocBlock p.wordWidth addr n al true = some (l,{s.heap with raw}) := by
      rw [ViewHeap.allocBlock,run]; rfl
    obtain ⟨fresh,key,_,get⟩ := RawHeap.alloc_fresh run
    refine ⟨_,_,alloc,fresh,key,get,pos,?_,small,
      ViewHeap.allocBlock_consistent ctx.heap.consistent alloc,rfl,?_⟩
    · unfold RawHeap.allocBlock at run
      split at run
      · rename_i good; exact good.2.2.2.1
      cases run
    unfold RawHeap.allocBlock at run
    split at run
    · cases run
      apply highBound (Nat.zero_le _)
      intro b mem
      cases mem with
      | head => exact Nat.le_max_right ..
      | tail _ m =>
        exact Nat.le_trans ((high 0).2 b m) (Nat.le_trans ctx.heap.water (Nat.le_max_left ..))
    cases run

def stackInst (i : Inst) (c low high l n : Nat) :=
  update i (i.noms.cell.insert c l) (pairPos i low high 0 n)

theorem stackFresh {c low high l} (run : x.fresh {cells := [c],pos := [low,high]} = some y)
    (i : Inst) (n) :
    let j := stackInst i c low high l n
    InstStable x.names i j ∧ j.evalNom .cell c = some l ∧
    j.evalPos (.var low) = some 0 ∧ j.evalPos (.var high) = some n ∧
    y.names.memNom .cell c = true ∧ y.names.closedPosExpr (.var low) = true ∧
    y.names.closedPosExpr (.var high) = true := by
  obtain ⟨names,uniq,fr⟩ := freshPositions run
  obtain ⟨_,ext,_⟩ := Ctx.fresh_inv run
  obtain ⟨_,gd,_⟩ := option_bind_some ext
  have fresh : x.names.freshNom .cell c = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (allTrue.mp (guarded gd) .cell (.head _))).2).1
  refine ⟨⟨?_,?_,fun _ _ => rfl⟩,SortedMap.find?_insert_same ..,atVar ?_,
    atVar (SortedMap.find?_insert_same ..),?_⟩
  · intro sort k mem
    cases sort <;> try rfl
    exact (Inst.evalNom_extend fresh i l mem).symm
  · intro k mem
    change _ = (pairPos i low high 0 n).find? k
    rw [pairPos,SortedMap.find?_insert_ne _ _ (fr high (.tail _ (.head _)) k mem),
      SortedMap.find?_insert_ne _ _ (fr low (.head _) k mem)]
  · rw [pairPos,SortedMap.find?_insert_ne _ _ (uniquePair uniq),SortedMap.find?_insert_same]
  rw [names]
  exact ⟨containsNat.mpr (.head _),containsNat.mpr (.head _),containsNat.mpr (.tail _ (.head _))⟩

theorem Reserved.inputs {l h c low high depth prev next}
    (res : Reserved ww s addr n al l h) (pos : 0 < n)
    (loc : i.evalNom .cell c = some l) (first : i.evalPos low = some 0)
    (last : i.evalPos high = some n) (p : Prog) (g : ConcGhost) (t : ThreadState) :
    let cap := Resource p g h t.tid t.frameId t.curView i
    cap (.stackFrame c low high depth (paddedStackBytes n al) al prev next) (.stackFramePerm l) ∧
    cap (.mem byte c low high .uninit) (slotRange l 0 n .uninit) := by
  have range := rangeEq loc first last (Nat.zero_le _)
  have live : ByteRange.live ⟨l,0,n⟩ h.raw := ⟨_,res.found,fun _ => rfl,Nat.zero_le _,Nat.le_refl _⟩
  refine ⟨.flat (by rw [denoteFlatCap,loc]; rfl)
    ⟨_,_,range,live,res.found,rfl,pos,rfl,rfl⟩ trivial trivial,
    .flat ?_ ⟨_,byte.mapPool (fun _ => 0),range,rfl,live,1,1,rfl,
      ⟨_,res.found,Nat.zero_lt_one,Nat.mod_one _⟩,rfl,Nat.zero_lt_one,Nat.mod_one _⟩ trivial trivial⟩
  rw [denoteFlatCap,range]
  · dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld]
    rw [ite_eq_right (fun bad : (0 == n) = true => Nat.ne_of_lt pos (Nat.beq_eq.mp bad))]; rfl
  · intros; contradiction

theorem Reserved.outputs {l h c low high len ptr ar}
    (res : Reserved p.wordWidth s addr n al l h)
    (loc : i.evalNom .cell c = some l) (first : i.evalPos low = some 0)
    (last : i.evalPos high = some n) (g : ConcGhost) (t : ThreadState)
    (bind : x.bindVs [len,ptr,ar] [.len 1 low high,.ptr byte (.cell c) low high,
      .align c low al] = some y) :
    let u := pushed t len ptr ar l n al
    ∀ j v, y.val j = some v → x.val j = none →
      ∃ z, u.regs.find? j = some z ∧ ConcValSat p h.raw g.pools g.log i v z ∧
        ValVisible p h g.pools g.atoms g.log i u.curView (u.effView j) v z := by
  obtain ⟨x₁,x₂,b₁,b₂,b₃,_⟩ := bindThree bind
  have bound := Nat.lt_of_le_of_lt (Nat.le_add_left n addr) res.small
  have num : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le bound p.wordWidth.maxAddr_le_u64)
  intro u j v hv absent
  change (∃ z, (((t.regs.insert len (.word (UInt64.ofNat n))).insert ptr (.ptr l 0)).insert ar
      .zeroSlot).find? j = some z ∧ _)
  by_cases eq : j = ar
  · subst j; rw [Ctx.bindV_val_same b₃] at hv; cases hv
    exact ⟨_,SortedMap.find?_insert_same ..,⟨l,0,loc,first,_,res.found,res.positive,res.aligned⟩,trivial⟩
  rw [Ctx.bindV_val_ne b₃ eq] at hv
  rw [SortedMap.find?_insert_ne _ _ eq]
  by_cases ep : j = ptr
  · subst j; rw [Ctx.bindV_val_same b₂] at hv; cases hv
    exact ⟨_,SortedMap.find?_insert_same ..,
      ⟨_,n,1,1,res.found,loc,first,last,Nat.zero_le _,Nat.le_refl _,rfl,Nat.mod_one _,rfl,
        Nat.zero_lt_one,Nat.mod_one _⟩,trivial⟩
  rw [Ctx.bindV_val_ne b₂ ep] at hv
  rw [SortedMap.find?_insert_ne _ _ ep]
  by_cases el : j = len
  · subst j; rw [Ctx.bindV_val_same b₁] at hv; cases hv
    refine ⟨_,SortedMap.find?_insert_same ..,⟨0,first,?_,Nat.zero_lt_one,?_⟩,trivial⟩
    · rw [num,Nat.one_mul,Nat.zero_add]; exact last
    rw [num,Nat.one_mul,Nat.zero_add]; exact bound
  rw [Ctx.bindV_val_ne b₁ el,absent] at hv
  cases hv

def enterScope (x : Ctx) (c low high sv : Nat) : Ctx :=
  let ns := x.names.addNom .stack sv
  {x with
    names := {ns with stackCells := c::ns.stackCells}
    stackPos := low::high::x.stackPos, nonempty := (.var low,.var high)::x.nonempty}

private theorem scopeWf {c low high sv} (wf : CtxWf x)
    (first : x.names.closedPosExpr (.var low) = true)
    (last : x.names.closedPosExpr (.var high) = true) : CtxWf (enterScope x c low high sv) := by
  refine ⟨wf.floor,wf.count,wf.top,?_⟩
  intro l u mem
  cases mem with
  | head => exact ⟨first,last⟩
  | tail _ m => exact wf.closed _ _ m

def StackResult (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : Activation)
    (y : Ctx) (n al c low high sv len ptr ar top j frame mem addr : Nat)
    (result : Option Conc.Change) : Prop :=
  ∃ l h x z z' depth prev rest,
    result = some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
      pushed t len ptr ar l n al,.alloc l addr n true) ∧
    Reserved p.wordWidth s addr n al l h ∧ CtxWf y ∧
    a.ctx.take top = some (.stackTop depth prev,x) ∧ depth = t.hwStack.length ∧
    PCM.op (.stackTopPerm t.tid t.frameId) rest = some a.frameWorld ∧
    x.fresh {cells := [c],pos := [low,high]} = some z ∧
    z.bindVs [len,ptr,ar] [.len 1 (.var low) (.var high),.ptr byte (.cell c) (.var low) (.var high),
      .align c (.var low) al] = some z' ∧
    (enterScope z' c low high sv).bindCs [j,frame,mem] [.stackTop (depth+1) sv,
      .stackFrame c (.var low) (.var high) depth (paddedStackBytes n al) al prev sv,
      .mem byte c (.var low) (.var high) .uninit] = some y ∧
    let i := stackInst a.inst c low high l n
    let u := pushed t len ptr ar l n al
    let cap := Resource p g h t.tid t.frameId t.curView i
    Resources p g s.heap t.tid t.frameId t.curView i (x.liveCaps.map Prod.snd) rest ∧
    cap (.stackFrame c (.var low) (.var high) depth (paddedStackBytes n al) al prev sv)
      (.stackFramePerm l) ∧
    cap (.mem byte c (.var low) (.var high) .uninit) (slotRange l 0 n .uninit) ∧
    ∀ k v, y.val k = some v → a.ctx.val k = none →
      ∃ value, u.regs.find? k = some value ∧ ConcValSat p h.raw g.pools g.log i v value ∧
        ValVisible p h g.pools g.atoms g.log i u.curView (u.effView k) v value

private theorem bindCsVals {ids cs} (run : x.bindCs ids cs = some y) : y.vs = x.vs := by
  obtain ⟨_,_,step⟩ := option_bind_some run
  clear run
  have run := step
  clear step
  generalize ids.zip cs = pairs at run
  induction pairs generalizing x with
  | nil => cases run; rfl
  | cons pair pairs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,bind,rest⟩ := option_bind_some run
    exact (ih rest).trans (Ctx.bindC_inv bind).2.2.1

/-- Stack limits and the address bound are checked before allocator admissibility. -/
theorem pushStack_trapped {c low high sv len ptr ar top j frame mem}
    (limit : Nat) (choice : SchedChoice)
    (overflow : t.stackUsed + paddedStackBytes n al > limit ∨
      choice.allocAddr.getD (paddedStackBytes s.nextAddr al) + n ≥ p.wordWidth.maxAddr) :
    Conc.memory p ft limit choice s t (.pushStack n al c low high sv len ptr ar top j frame mem) =
      some ({s with status := .trapped},t,.stackOverflow) := by
  rw [Conc.memory]
  dsimp only
  split
  · rfl
  rename_i fit
  exact False.elim (fit ((Bool.or_eq_true _ _).mpr (overflow.imp decide_eq_true decide_eq_true)))

theorem pushStack {c low high sv len ptr ar top j frame mem}
    (ctx : Context p types env ft g s t a w) (limit : Nat) (choice : SchedChoice)
    (sched : ∀ b, choice.allocAddr = some b → t.stackUsed + paddedStackBytes n al ≤ limit →
      b+n < p.wordWidth.maxAddr → (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true)
    (edge : memory env a.ctx (.pushStack n al c low high sv len ptr ar top j frame mem) = some y) :
    let addr := choice.allocAddr.getD (paddedStackBytes s.nextAddr al)
    let result := Conc.memory p ft limit choice s t (.pushStack n al c low high sv len ptr ar top j frame mem)
    if t.stackUsed + paddedStackBytes n al > limit || addr+n ≥ p.wordWidth.maxAddr then
      result = some ({s with status := .trapped},t,.stackOverflow)
    else StackResult p g s t a y n al c low high sv len ptr ar top j frame mem addr result := by
  intro addr result
  unfold result
  rw [Conc.memory]
  dsimp only
  split
  · rfl
  rename_i fits
  have small : addr+n < p.wordWidth.maxAddr := Nat.lt_of_not_ge fun bad =>
    fits ((Bool.or_eq_true _ _).mpr (.inr (decide_eq_true bad)))
  obtain ⟨_,gd,run⟩ := option_bind_some edge
  have pos : 0 < n := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
  obtain ⟨⟨cap,x⟩,take,run⟩ := option_bind_some run
  cases cap <;> try contradiction
  rename_i depth prev
  obtain ⟨z',allocate,finish⟩ := option_bind_some run
  obtain ⟨_,align,allocate⟩ := option_bind_some allocate
  obtain ⟨z,fresh,bind⟩ := option_bind_some allocate
  have positive : 0 < al := by
    cases al
    · cases guarded align
    exact Nat.zero_lt_succ _
  have within : t.stackUsed + paddedStackBytes n al ≤ limit := Nat.le_of_not_gt fun bad =>
    fits ((Bool.or_eq_true _ _).mpr (.inl (decide_eq_true bad)))
  have legal (b) (atB : choice.allocAddr = some b) :
      (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true := by
    apply sched b atB within
    unfold addr at small
    rw [atB] at small; exact small
  obtain ⟨l,h,res⟩ := reserveStack ctx positive choice legal (addr := addr) rfl small
  obtain ⟨stable,loc,first,last,closed,cl,ch⟩ := stackFresh (l := l) fresh a.inst n
  have wf := Ctx.fresh_wf (Ctx.take_wf ctx.act.context take) fresh
  have wf' := Ctx.bindVs_wf wf bind (by
    intro v m
    cases m with
    | head => exact closedLen.mpr ⟨cl,ch⟩
    | tail _ m =>
      cases m with
      | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,closed⟩,
          Bool.and_eq_true_iff.mpr ⟨cl,ch⟩⟩
      | tail _ m =>
        cases m with
        | head => exact Bool.and_eq_true_iff.mpr ⟨closed,cl⟩
        | tail _ m => cases m)
  have names : z'.names = z.names := by
    obtain ⟨_,_,_,_,last,_,eq⟩ := bindThree bind
    obtain ⟨_,_,out⟩ := option_bind_some last
    cases out; exact eq
  have wf'' := Ctx.bindCs_wf (scopeWf (c := c) (low := low) (high := high) (sv := sv) wf'
    (names.symm ▸ cl) (names.symm ▸ ch)) finish
  obtain ⟨_,rest,tok,more,prod⟩ := extractCap take ctx.act.resources
  cases tok with
  | flat den _ _ _ =>
    cases den
    have caps := res.inputs (depth := depth) (prev := prev) (next := sv) pos loc first last p g t
    refine ⟨l,h,x,z,z',depth,prev,rest,?_,res,wf'',take,ctx.act.stack.1 _ _ _ (Ctx.take_inv take).1,
      prod,fresh,bind,finish,updateCaps (preserves stable) ?_ more,caps.1,caps.2,?_⟩
    · rw [Conc.allocate, show choice.allocAddr.getD (paddedStackBytes s.nextAddr al) = addr from rfl, res.alloc]
      rfl
    · apply capsClosed
      intro k cap m
      have names : x.names = a.ctx.names := by
        obtain ⟨_,_,eq⟩ := option_bind_some take
        cases eq; rfl
      rw [names]
      exact ctx.act.capsClosed _ _ (takeOld take (Ctx.mem_liveCaps.mp m))
    intro k v get absent
    rw [Ctx.val,bindCsVals finish] at get
    apply res.outputs loc first last g t bind k v get
    obtain ⟨_,_,eq⟩ := Ctx.fresh_inv fresh
    have same := congrArg Ctx.vs eq
    change z.vs = x.vs at same
    rw [Ctx.val,same,Ctx.take_preserves_vs take]; exact absent
end Allocation

section Tag
variable {l start n off k arm cell : Nat} {b : AllocBlock} {cl : ContainerLayout}

theorem blockLength {raw : RawHeap} (wf : raw.wellFormed ww = true)
    (get : raw.getBlock l = some b) : b.bytes.length = b.size := by
  obtain ⟨xs,key,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs key st code
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    split at get
    · cases get
      repeat rw [Bool.and_eq_true] at first
      exact Nat.beq_eq.mp first.1.1.1.1.1.1.2
    exact ih good get

theorem uninitDynamic {raw : RawHeap} {global}
    (heap : HeapSat p raw global) (fac : Factor (slotRange l start (start+n) .uninit) global)
    (pos : 0 < n) (get : raw.getBlock l = some b) : b.isStatic = false := by
  obtain ⟨_,op⟩ := fac
  have hit := SortedFinMap.op_lookup op (.slot l start)
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left
    (And.intro (Nat.le_refl _) (Nat.lt_add_of_pos_right pos))] at hit
  rw [Perm.exclusive_uninit _ _ hit,PCM.op_unit_right] at hit
  have eq := (Option.some.inj hit).symm
  obtain ⟨_,found,_,_,imm⟩ := heap.slots l start (by rw [eq]; intro bad; cases bad)
  rw [get] at found; cases found
  cases st : b.isStatic with
  | false => rfl
  | true => cases eq.symm.trans (imm st)

structure Ordinary (ww : WordWidth) (s : ConcState) (t : ThreadState) (r l off : Nat) (bs : List UInt8)
    (h : ViewHeap) (m : MemMsg) : Prop where
  write : s.heap.raw.writeBytes l off bs = some h.raw
  consistent : h.Consistent ww
  hist : h.msgs = m::s.heap.msgs
  kind : m.isAtomic = false
  loc : m.loc = l
  offset : m.off = off
  payload : m.bytes = bs
  caught : RangeVisible h ⟨l,off,off+bs.length⟩ m.stamp
  phases : h.phases = s.heap.phases
  fence : h.scFenceView = s.heap.scFenceView
  sc : h.scLoc = s.heap.scLoc
  init : h.sliceInit = s.heap.sliceInit
  origins : h.fieldOrigins = s.heap.fieldOrigins.eraseRange l off bs.length
  run : ∀ base delta, t.ptr r = some (l,base) → off = base+delta →
    Conc.store s t r delta bs = some ({s with heap := h},t.wrote m.stamp,
      .ordStore l off bs.length m.ts)

theorem maxInRange {j : Nat} (v : View) (l : Loc) (lo : off ≤ j) (hi : j < off+n) :
    v.get (l,j) ≤ v.maxRange l off n := by
  induction n generalizing off with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    rw [View.maxRange]
    by_cases eq : off = j
    · subst j; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (off := off+1) (Nat.lt_of_le_of_ne lo eq)
      (by rw [Nat.add_right_comm]; exact hi)) (Nat.le_max_right _ _)

theorem writeOrdinary {bs : List UInt8} (ok : s.heap.Consistent ww)
    (get : s.heap.raw.getBlock l = some b) (alive : b.alive = true)
    (dyn : b.isStatic = false) (pos : 0 < bs.length) (bound : off+bs.length ≤ b.size)
    (t : ThreadState) (r : Nat) : ∃ h m, Ordinary ww s t r l off bs h m := by
  have ex : ∃ raw, s.heap.raw.writeBytes l off bs = some raw := by
    rw [RawHeap.writeBytes,get]; dsimp only
    rw [ite_eq_left (And.intro alive ⟨dyn,bound,blockLength ok.geometry get⟩)]
    exact ⟨_,rfl⟩
  obtain ⟨raw,write⟩ := ex
  have run : ∃ h m, s.heap.writeOrdinary t.tid l off bs pos = some (h,m) := by
    rw [ViewHeap.writeOrdinary,write]; exact ⟨_,_,rfl⟩
  obtain ⟨h,m,run⟩ := run
  have caught : RangeVisible h ⟨l,off,off+bs.length⟩ m.stamp := by
    have eq := run
    rw [ViewHeap.writeOrdinary,write] at eq
    cases eq
    constructor
    intro k lo hi
    dsimp only at lo hi
    change (s.heap.maxView.join _).get (l,k) ≤ _
    rw [View.get_join]
    refine Nat.max_le.mpr ⟨?_,Nat.le_refl _⟩
    change _ ≤ (View.range l off bs.length (s.heap.maxView.maxRange l off bs.length+1)).get (l,k)
    rw [View.get_range_in lo hi]
    apply Nat.le_succ_of_le
    exact maxInRange _ _ lo hi
  have cons := ViewHeap.writeOrdinary_consistent ok run
  let final := {h with fieldOrigins := h.fieldOrigins.eraseRange l off bs.length}
  have eq := run
  rw [ViewHeap.writeOrdinary,write] at eq
  cases eq
  refine ⟨final,_,write,⟨cons.geometry,cons.ordered,cons.targets,cons.coherent⟩,rfl,rfl,rfl,rfl,rfl,⟨caught.caught⟩,
    rfl,rfl,rfl,rfl,rfl,?_⟩
  intro base delta ptr sum
  rw [Conc.store]
  apply via ptr
  dsimp only
  rw [← sum,ViewHeap.writeOrdinary?,dite_eq_left pos,run]; rfl

private theorem tagRead {raw : RawHeap} (check : layout env cl = true) (armLt : arm < cl.arms.length)
    (disc : match cl.disc with
      | .unit => False
      | .tag d w => off = d ∧ n = w.byteWidth
      | .nicheZero d => off = d ∧ ((arm = 0 ∧ n = env.wordWidth.byteWidth) ∨ (arm = 1 ∧ n = 0)))
    (pos : 0 < n) (read : raw.readBytes l (start+off) n = some (encodeBytesNat n arm)) :
    raw.discArm env.wordWidth l start cl.disc = some arm := by
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
  rw [RawHeap.discArm.eq_def]
  cases hd : cl.disc <;> rw [hd] at disc shape
  · cases disc
  · obtain ⟨rfl,rfl⟩ := disc
    have le := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1).2
    dsimp only
    rw [read,Option.map_some,decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le armLt le)]
  · obtain ⟨rfl,⟨rfl,rfl⟩|⟨_,rfl⟩⟩ := disc
    · dsimp only; rw [read]; cases env.wordWidth <;> rfl
    cases pos

/- The ordinary write uses the same byte patch as atomic publication. -/
section WriteGeometry
variable {raw raw' : RawHeap} {bs : List UInt8}
private theorem patch_changed {b : AllocBlock} (xs : List UInt8)
    (dyn : b.isStatic = false) (fit : off+xs.length ≤ b.bytes.length) :
    Changed b.loc off xs.length b
      {b with bytes := b.bytes.take off ++ (xs.map some ++ b.bytes.drop (off+xs.length))} := by
  let ys := b.bytes.take off ++ (xs.map some ++ b.bytes.drop (off+xs.length))
  have pre := List.length_take_of_le (l := b.bytes) (Nat.le_trans (Nat.le_add_right _ _) fit)
  have miss (j) (out : Outside b.loc off xs.length b.loc j) : ys[j]? = b.bytes[j]? := by
    unfold ys
    by_cases lo : off ≤ j
    · have hi := Nat.le_of_not_lt (fun lt => out ⟨rfl,lo,lt⟩)
      rw [List.getElem?_append_right (pre.symm ▸ lo),pre,List.getElem?_append_right
        (by rw [List.length_map]; exact Nat.le_sub_of_add_le' hi),List.length_map,
        List.getElem?_drop,Nat.sub_sub,Nat.add_sub_of_le hi]
    rw [List.getElem?_append_left (by rw [pre]; exact Nat.lt_of_not_ge lo),
      List.getElem?_take_of_lt (Nat.lt_of_not_ge lo)]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun st => (nomatch st.symm.trans dyn),miss,?_⟩
  · dsimp only
    rw [List.length_append,List.length_append,pre,List.length_map,List.length_drop,
      ← Nat.add_assoc,Nat.add_sub_of_le fit]
  intro j _ old
  change ys[j]? ≠ some none
  by_cases inside : off ≤ j ∧ j < off+xs.length
  · have lt := Nat.sub_lt_left_of_lt_add inside.1 inside.2
    unfold ys
    rw [List.getElem?_append_right (pre.symm ▸ inside.1),pre,
      List.getElem?_append_left (by rw [List.length_map]; exact lt),
      List.getElem?_map,List.getElem?_eq_getElem lt]
    intro bad; cases bad
  rw [miss _ (fun h => inside h.2)]; exact old

private theorem same_block {n} (b : AllocBlock) : Changed l off n b b :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩

private def blockAt (xs : List AllocBlock) (k : Loc) := (RawHeap.mk xs 0 [] []).getBlock k

private theorem at_cons (x xs k) :
    blockAt (x::xs) k = if x.loc = k then some x else blockAt xs k := rfl

private theorem replace_blocks {a b : AllocBlock} {n}
    (edit : List AllocBlock → List AllocBlock)
    (step : ∀ c cs, edit (c::cs) = if c.loc = b.loc then b :: cs else c :: edit cs)
    {xs} (get : blockAt xs l = some a) (ok : Changed l off n a b) :
    ListMatches (Changed l off n) xs (edit xs) := by
  have loc : a.loc = l := by
    induction xs with
    | nil => cases get
    | cons c cs ih =>
      rw [at_cons] at get
      split at get
      · cases get; assumption
      exact ih get
  induction xs with
  | nil => cases get
  | cons c cs ih =>
    rw [at_cons] at get
    rw [step,ok.loc,loc]
    split at get
    · rename_i eq
      rw [ite_eq_left eq]; cases get
      refine ⟨ok,?_⟩
      clear ih
      induction cs with
      | nil => trivial
      | cons x xs ih => exact ⟨same_block x,ih⟩
    rename_i ne
    rw [ite_eq_right ne]
    exact ⟨same_block _,ih get⟩

theorem writeChanges (eq : raw.writeBytes l off bs = some raw') :
    Changes l off bs.length raw raw' := by
  unfold RawHeap.writeBytes at eq
  split at eq
  · cases eq
  rename_i a get
  split at eq
  case isFalse => cases eq
  rename_i good
  cases eq
  have loc : a.loc = l := by
    change blockAt raw.blocks l = some a at get
    generalize raw.blocks = xs at get
    induction xs with
    | nil => cases get
    | cons b xs ih =>
      rw [at_cons] at get
      split at get
      · cases get; assumption
      exact ih get
  subst l
  exact ⟨rfl,rfl,replace_blocks _ (by intros; rfl) get
    (patch_changed bs good.2.1 (good.2.2.2.symm ▸ good.2.2.1))⟩

end WriteGeometry

def TagResult (ww : WordWidth) (s : ConcState) (t : ThreadState) (r arm l start off n : Nat)
    (cl : ContainerLayout) (h : ViewHeap) (u : ThreadState) (ev : ConcAction) : Prop :=
  (n = 0 ∧ arm = 1 ∧ cl.disc = .nicheZero off ∧ h = s.heap ∧ u = t ∧ ev = .ghost) ∨
  (0 < n ∧ h.raw.discArm ww l start cl.disc = some arm ∧
    ∃ m, Ordinary ww s t r l (start+off) (encodeBytesNat n arm) h m ∧
      u = t.wrote m.stamp ∧ ev = .ordStore l (start+off) n m.ts)

private theorem storeTag (ctx : Context p types env ft g s t a w)
    (check : layout env cl = true) (get : s.heap.raw.getBlock l = some b)
    (alive : 0 < n → b.alive = true) (armLt : arm < cl.arms.length)
    (disc : match cl.disc with
      | .unit => False
      | .tag d w => off = d ∧ n = w.byteWidth
      | .nicheZero d => off = d ∧ ((arm = 0 ∧ n = p.wordWidth.byteWidth) ∨ (arm = 1 ∧ n = 0)))
    (bound : start+off+n ≤ b.size) (ptr : t.ptr r = some (l,start))
    (fac : 0 < n → Factor (slotRange l (start+off) (start+off+n) .uninit) g.globalWorld) :
    ∃ h u ev, (if n == 0 then some (s,t,ConcAction.ghost)
        else Conc.store s t r off (encodeBytesNat n arm)) = some ({s with heap := h},u,ev) ∧
      Geometry s.heap.raw h.raw ∧ TagResult p.wordWidth s t r arm l start off n cl h u ev := by
  by_cases nz : (n == 0) = true
  · have zero := Nat.beq_eq.mp nz
    subst n
    refine ⟨s.heap,t,.ghost,rfl,⟨rfl,fun _ b hb => ⟨b,hb,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      .inl ⟨rfl,?_,?_,rfl,rfl,rfl⟩⟩
    all_goals
      cases hd : cl.disc <;> rw [hd] at disc
      · cases disc
      · rename_i _ width
        exact False.elim (Nat.ne_of_gt width.byteWidth_pos disc.2.symm)
      obtain ⟨rfl,⟨_,bad⟩|⟨rfl,_⟩⟩ := disc
      · exact False.elim (Nat.ne_of_gt p.wordWidth.byteWidth_pos bad.symm)
      rfl
  have pos := Nat.pos_of_ne_zero (fun e => nz (Nat.beq_eq.mpr e))
  have dyn := uninitDynamic ctx.heap.heap (fac pos) pos get
  have len := encodeBytesNat_length n arm
  obtain ⟨h,m,wr⟩ := writeOrdinary (bs := encodeBytesNat n arm) ctx.heap.consistent get
    (alive pos) dyn (by rw [len]; exact pos) (off := start+off) (by rw [len]; exact bound) t r
  have read := RawHeap.readBytes_writeBytes wr.write
  rw [len] at read
  have run := wr.run start off ptr rfl
  rw [len] at run
  have ew : env.wordWidth = p.wordWidth := congrArg Prog.wordWidth (index_sound ctx.index).prog
  have tag : h.raw.discArm p.wordWidth l start cl.disc = some arm := by
    rw [← ew] at disc ⊢
    exact tagRead check armLt disc pos read
  exact ⟨_,_,_,(ite_eq_right nz).trans run,(writeChanges wr.write).geometry,
    .inr ⟨pos,tag,m,wr,rfl,rfl⟩⟩

private theorem putTagAt {one src dst} (ctx : Context p types env ft g s t a w)
    (frame : Factor a.frameWorld g.globalWorld)
    (edge : memory env a.ctx (.putTag k arm r one src dst) = some y) :
    ∃ h u ev cl l start off n cap old new rest, ∃ z : Ctx,
      (∀ limit choice, Conc.memory p ft limit choice s t (.putTag k arm r one src dst) =
        some ({s with heap := h},u,ev)) ∧ TagResult p.wordWidth s t r arm l start off n cl h u ev ∧
      CtxWf y ∧ y.cap dst = some cap ∧ y.liveCaps = (dst,cap)::z.liveCaps ∧
      Resource p g h t.tid t.frameId u.curView a.inst cap new ∧ PCM.FPU old new ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (z.liveCaps.map Prod.snd) rest ∧
      PCM.op old rest = some a.frameWorld ∧
      (∃ c lo hi, a.ctx.take src = some (.tagTok k arm c lo hi off n .uninit,z) ∧
        cap = .tagTok k arm c lo hi off n full ∧ z.bindC dst cap = some y ∧
        ∃ stop, a.inst.byteRange c lo hi = some ⟨l,start,stop⟩) ∧
      old = (if n == 0 then .empty else slotRange l (start+off) (start+off+n) .uninit) ∧
      new = (if n == 0 then .empty else slotRange l (start+off) (start+off+n) (.share .one)) := by
  obtain ⟨⟨ty,own,lo,hi⟩,addressed,run⟩ := option_bind_some edge
  cases ty <;> cases own <;> try contradiction
  rename_i id ps c
  obtain ⟨_,gd,rest⟩ := option_bind_some run
  cases Nat.beq_eq.mp (guarded gd)
  obtain ⟨cl,get,more⟩ := option_bind_some rest
  rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound ctx.index).prog] at more
  generalize dr : discRange p.wordWidth cl.disc arm = piece at more
  obtain ⟨off,n⟩ := piece
  obtain ⟨z,use,bind⟩ := option_bind_some more
  have tk := Ctx.useC_iff.mp use
  have wf := Ctx.take_wf ctx.act.context tk
  obtain ⟨_,l,start,b,reg,hb,first,last,_,_,_,sat,_⟩ := dataAddress ctx addressed get
  have ptr : t.ptr r = some (l,start) := by rw [ThreadState.ptr,reg]; rfl
  have decl := (index_layouts ctx.index _).symm.trans get
  obtain ⟨old,rest,res,tail,op⟩ := extractCap tk ctx.act.resources
  cases res with
  | flat den good _ _ =>
    obtain ⟨range,cl',b',br,blk,alive,low,high,layout,al,armLt,nunit,disc,_⟩ := good
    cases Option.some.inj (layout.symm.trans decl)
    obtain ⟨_,_,_,_,other,owner,_⟩ := sat
    cases Option.some.inj (other.symm.trans hb)
    have eq := (blockInfo ctx.heap.heap.geometry hb).1
    change a.inst.evalNom .cell c = some b.loc at owner
    have loc := (Option.some.inj ((byteRange_inv br).1.symm.trans owner)).trans eq
    have base := Option.some.inj ((byteRange_inv br).2.1.symm.trans first)
    clear eq
    subst l start
    cases Option.some.inj (blk.symm.trans hb)
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨token,test,out⟩ := option_bind_some den
    cases token
    have bound := Nat.le_trans (show range.lo+off+n ≤ range.hi from by
      unfold guard at test
      split at test
      · assumption
      cases test) high
    obtain ⟨h,u,ev,step,geo,tag⟩ := storeTag ctx (Static.layout_of_get ctx.index ctx.schema get)
      blk alive armLt disc bound ptr (by
        intro pos
        rw [ite_eq_right (fun bad : (n == 0) = true => Nat.ne_of_gt pos (Nat.beq_eq.mp bad))] at out
        cases out
        exact Factor.trans ⟨_,op⟩ frame)
    obtain ⟨b'',gb,e⟩ := geo.block _ _ blk
    have extra : _ := tag
    refine ⟨h,u,ev,cl,range.loc,range.lo,off,n,_,old,
      (if n == 0 then .empty else slotRange range.loc (range.lo+off) (range.lo+off+n) (.share .one)),rest,z,?_,tag,Ctx.bindC_wf wf bind,
      Ctx.bindC_cap_same bind wf.floor,Ctx.bindC_liveCaps bind wf.floor,
      .flat ?_ ⟨range,cl,b'',br,gb,fun pos => e.alive.trans (alive pos),low,e.size.symm ▸ high,
        decl,geo.align al,armLt,nunit,disc,?_⟩ trivial trivial,?_,tail,op,⟨_,_,_,tk,rfl,bind,_,br⟩,?_,rfl⟩
    · intro limit choice
      rw [Conc.memory]
      apply via decl
      rw [dr]
      exact step
    · rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,test,
        Option.bind_eq_bind,Option.bind_some]
      split
      · rfl
      rfl
    · rcases extra with ⟨zero,idx,hd,_⟩ | ⟨_,read,_⟩
      · exact .inr (.inl ⟨hd,idx,zero⟩)
      exact .inr (.inr read)
    · split at out
      · rename_i eq; cases out; rw [ite_eq_left eq]; exact PCM.fpu_refl _
      rename_i ne; cases out; rw [ite_eq_right ne]; exact WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _
    split at out
    · rename_i eq; cases out; rw [ite_eq_left eq]
    rename_i ne; cases out; rw [ite_eq_right ne]

theorem putTag {one src dst} (ctx : Context p types env ft g s t a w)
    (frame : Factor a.frameWorld g.globalWorld)
    (edge : memory env a.ctx (.putTag k arm r one src dst) = some y) :
    ∃ h u ev cl l start off n cap old new rest, ∃ z : Ctx,
      (∀ limit choice, Conc.memory p ft limit choice s t (.putTag k arm r one src dst) =
        some ({s with heap := h},u,ev)) ∧ TagResult p.wordWidth s t r arm l start off n cl h u ev ∧
      CtxWf y ∧ y.cap dst = some cap ∧ y.liveCaps = (dst,cap)::z.liveCaps ∧
      Resource p g h t.tid t.frameId u.curView a.inst cap new ∧ PCM.FPU old new ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (z.liveCaps.map Prod.snd) rest ∧
      PCM.op old rest = some a.frameWorld ∧
      (∃ c lo hi, a.ctx.take src = some (.tagTok k arm c lo hi off n .uninit,z) ∧
        cap = .tagTok k arm c lo hi off n full ∧ z.bindC dst cap = some y) ∧
      old = (if n == 0 then .empty else slotRange l (start+off) (start+off+n) .uninit) ∧
      new = (if n == 0 then .empty else slotRange l (start+off) (start+off+n) (.share .one)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,run,tag,wf,get,live,res,fpu,tail,op,⟨_,_,_,tk,eq,bind,_⟩,old,new⟩ :=
    putTagAt ctx frame edge
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,run,tag,wf,get,live,res,fpu,tail,op,⟨_,_,_,tk,eq,bind⟩,old,new⟩
end Tag

/-! Physical pointer slots after release. A slot may be padding, so require
liveness only of parameters actually selected by a payload. Induct over the
representation table, using exact agreement at every nested slot. -/
section Slots
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {v : View} {log : PackLog}
  {pools : PoolTable} {atoms : AtomicTable} {h : ViewHeap} {l : Loc} {b : AllocBlock}

private theorem any_true {α : Type} {l : List α} {f : α → Bool} :
    l.any f = true ↔ ∃ x ∈ l, f x = true := by
  induction l with
  | nil =>
    constructor
    · intro bad; cases bad
    rintro ⟨_,m,_⟩; cases m
  | cons a l ih =>
    rw [List.any_cons,Bool.or_eq_true,ih]
    constructor
    · rintro (hd|⟨z,m,val⟩)
      · exact ⟨a,.head _,hd⟩
      exact ⟨z,.tail _ m,val⟩
    rintro ⟨z,m,val⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl val
    exact .inr ⟨z,m,val⟩

private theorem filter_nil {α : Type} {l : List α} {f : α → Bool}
    (no : ∀ a ∈ l, f a ≠ true) : l.filter f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,ite_eq_right (no _ (.head _)),ih (fun _ m => no _ (.tail _ m))]

private theorem pool_at (e : PackEntry) {j n} (get : e.pools[j]? = some n) :
    e.armInst.poolId (e.ref (.param j)) = some n := by
  rw [PackEntry.ref,listGet_eq,get]
  split
  · rename_i eq; cases eq; rfl
  rw [Inst.poolId_var]
  have put (xs : List Nat) (k : Nat) (m : SortedMap Nat Nat) (i : Nat)
      (atI : xs[i]? = some n) :
      (xs.zipIdx k |>.foldl (fun u x => u.insert (2*x.2) x.1) m).find? (2*(k+i)) = some n := by
    induction xs generalizing k m i with
    | nil => cases atI
    | cons x xs ih =>
      rw [List.zipIdx_cons,List.foldl_cons]
      cases i with
      | zero =>
        cases atI
        have skip (ys : List Nat) (a : Nat) (lt : k < a) (u : SortedMap Nat Nat) :
            (ys.zipIdx a |>.foldl (fun r x => r.insert (2*x.2) x.1) u).find? (2*k) = u.find? (2*k) := by
          induction ys generalizing a u with
          | nil => rfl
          | cons z zs it =>
            rw [List.zipIdx_cons,List.foldl_cons,it _ (Nat.lt_succ_of_lt lt)]
            exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left lt (by decide)))
        exact (skip xs (k+1) (Nat.lt_succ_self _) (m.insert (2*k) n)).trans
          (SortedMap.find?_insert_same ..)
      | succ i =>
        rw [← Nat.add_assoc, Nat.add_right_comm k i 1]
        exact ih (k+1) _ i atI
  have res := put e.pools 0 (e.witnessInst.noms.pool.entries.foldl
    (fun m x => m.insert (2*x.1+1) x.2) (SortedMap.empty : SortedMap Nat Nat)) j get
  rw [Nat.zero_add] at res
  exact res

theorem evenOdd (j k : Nat) : 2*j ≠ 2*k+1 := by
  intro eq
  have cmp := congrArg (· % 2) eq
  rw [Nat.mul_mod_right,Nat.add_mod,Nat.mul_mod_right] at cmp
  cases cmp

theorem paramId (e : PackEntry) (j : Nat) :
    e.armInst.poolId (e.ref (.param j)) = e.pools[j]? := by
  cases atJ : e.pools[j]? with
  | some n => exact pool_at e atJ
  | none =>
    rw [PackEntry.ref,listGet_eq,atJ,ite_eq_right (by intro bad; cases bad),Inst.poolId_var]
    have skip (xs : List Nat) (k) (m : SortedMap Nat Nat) (le : k+xs.length ≤ j) :
        (xs.zipIdx k |>.foldl (fun u x => u.insert (2*x.2) x.1) m).find? (2*j) = m.find? (2*j) := by
      induction xs generalizing k m with
      | nil => rfl
      | cons a xs ih =>
        rw [List.zipIdx_cons,List.foldl_cons,ih]
        · exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) le) (by decide)))
        rw [Nat.add_right_comm]; exact le
    unfold Inst.evalNom PackEntry.armInst
    dsimp only [NomMap.get]
    rw [skip _ _ _ (by rw [Nat.zero_add]; exact List.getElem?_eq_none_iff.mp atJ)]
    generalize e.witnessInst.noms.pool.entries = xs
    suffices ∀ m : SortedMap Nat Nat,
        (xs.foldl (fun m x => m.insert (2*x.1+1) x.2) m).find? (2*j) = m.find? (2*j) from
      this .empty
    induction xs with
    | nil => intro; rfl
    | cons a xs ih =>
      intro m
      rw [List.foldl_cons,ih,SortedMap.find?_insert_ne _ _ (evenOdd _ _)]

def LiveTarget (pools : PoolTable) (ps : List Nat) : Option DeclPool → Prop
  | none => False
  | some .static => True
  | some (.param j) => ∀ q, ps[j]? = some q → PoolLive pools q

private theorem slotPool {copy pr sl}
    (eq : poolSlot copy pr = some sl) (lv : LiveTarget pools e.pools sl.target) :
    ∀ q, e.armInst.poolId (e.ref pr) = some q → PoolLive pools q := by
  cases pr <;> cases copy <;> cases eq <;> intro q get
  · cases get; exact .inl rfl
  · cases get; exact .inl rfl
  rw [paramId] at get
  exact lv q get

private theorem payload_mem {ts xs t} (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (m : t ∈ ts) : ∃ x, ConcValSat p h.raw pools log i t x := by
  induction sat with
  | nil | pad => cases m
  | cons hd _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,hd⟩
    exact ih m

private theorem strict {l u lo hi}
    (sat : ConcEntrySat p h.raw pools log e pd arm) (valid : strictRange arm l u = true)
    (low : e.armInst.evalPos l = some lo) (high : e.armInst.evalPos u = some hi) :
    lo < hi := by
  obtain ⟨past,_,vs,zs⟩ := sat.payload
  have step {s n x : Nat} (lhs : e.armInst.evalPos l = some x)
      (rhs : e.armInst.evalPos u = some (x+s*n)) (hs : 0 < s) (hn : 0 < n) : lo < hi := by
    rw [low] at lhs; rw [high] at rhs
    cases lhs; cases rhs
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hs hn)
  rcases (Bool.or_eq_true _ _).mp valid with first | last
  · rcases (Bool.or_eq_true _ _).mp first with base | wit
    · obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp base
      unfold Inst.evalPos at low high
      rw [Nat.beq_eq.mp eq] at low
      cases g : e.armInst.pos.find? u.baseVar <;> rw [g] at low high <;> cases low
      cases high
      exact Nat.add_lt_add_left (of_decide_eq_true lt) _
    obtain ⟨v,m,vok⟩ := any_true.mp wit
    have vsat := zs v m
    cases v <;> try cases vok
    case isOne =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
      obtain ⟨_,x,y,pos,_⟩ := vsat
      exact step x y pos (Nat.zero_lt_succ _)
    case ltPos =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true vok
      obtain ⟨_,_,x,y,lt⟩ := vsat
      change e.armInst.evalPos l = _ at x
      change e.armInst.evalPos u = _ at y
      rw [low] at x; rw [high] at y
      cases x; cases y; exact lt
  obtain ⟨v,m,vok⟩ := any_true.mp last
  obtain ⟨x,sx⟩ := payload_mem vs (mem_map_of_mem _ m)
  cases v <;> try cases vok
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
  cases x <;> cases sx
  rename_i n sn
  obtain ⟨⟨_,x,y,pos,_⟩,lt⟩ := sn
  exact step x y pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)

private theorem payload_at {ts xs val z} {j : Nat} (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (get : xs[j]? = some z) (ty : ts[j]? = some val) : ConcValSat p h.raw pools log i val z := by
  induction sat generalizing j with
  | nil | pad => cases ty
  | cons hd _ ih =>
    cases j with
    | zero => cases get; cases ty; exact hd
    | succ j => exact ih (j := j) get ty

private theorem target_join {j k null x y z} (run : joinSlot j k null x y = some z)
    (pr : PtrRep z.rep) :
    z.target = y.target ∧ ∀ a, x = some a → z.target = a.target := by
  unfold joinSlot at run
  split at run
  · obtain ⟨_,gd,r⟩ := option_bind_some run
    cases x with
    | some => cases guarded gd
    | none =>
      cases null <;> obtain ⟨_,_,eq⟩ := option_bind_some r <;> cases eq
      · rcases pr with bad|bad <;> cases bad
      exact ⟨rfl,fun _ bad => nomatch bad⟩
  cases y with
  | mk yr yt =>
    cases x with
    | none =>
      cases yr with
      | word b =>
        cases b <;> cases run
        exact ⟨rfl,fun _ bad => nomatch bad⟩
      | ptr => cases run
      | optPtr => cases run; exact ⟨rfl,fun _ bad => nomatch bad⟩
    | some a =>
      obtain ⟨xr,xt⟩ := a
      cases xr <;> cases yr
      case word.word => cases run; rcases pr with bad|bad <;> cases bad
      all_goals
        obtain ⟨_,gd,eq⟩ := option_bind_some run
        cases eq
        have h := of_decide_eq_true (guarded gd)
        refine ⟨?_,fun a ha => ?_⟩
        · first | rfl | exact h
        cases ha
        first | rfl | exact h.1.symm

private theorem target_slot {known sl z} {j : Nat} (run : storage pd known = some z)
    (mem : arm ∈ pd.arms) (get : z[j]? = some sl)
    (pr : PtrRep sl.rep) {ty} (gt : arm.valTypes[j]? = some ty) :
    ∃ src, slot known pd.isCopy arm ty = some src ∧ sl.target = src.target := by
  unfold storage at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  · rename_i a hd ha
    rw [ha] at mem
    cases mem with
    | tail _ mem => cases mem
    | head =>
      obtain ⟨_,_,m⟩ := option_bind_some run
      obtain ⟨u,gu,ok⟩ := (mapM_inv m).2 _ _ gt
      rw [get] at gu; cases gu
      exact ⟨_,ok,rfl⟩
  case h_4 => cases run
  all_goals
    rename_i k a b hd ha
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨xs,mx,run⟩ := option_bind_some run
    obtain ⟨ys,my,mz⟩ := option_bind_some run
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [(mapM_inv mz).1,List.length_zipIdx] at lt
    have gy := List.getElem?_eq_getElem lt
    have gz : ys.zipIdx[j]? = some (ys[j],j) := by
      rw [List.getElem?_zipIdx,gy,Nat.zero_add]; rfl
    obtain ⟨_,gs,ok⟩ := (mapM_inv mz).2 _ _ gz
    rw [get] at gs; cases gs
    dsimp only at ok
    rw [List.getElem?_toArray] at ok
    have both := target_join ok pr
    rw [ha] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨u,gu,yes⟩ := (mapM_inv mx).2 _ _ gt
      exact ⟨u,yes,both.2 u gu⟩
    cases mem with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨u,gu,yes⟩ := (mapM_inv my).2 _ _ gt
      rw [gy] at gu; cases gu
      exact ⟨_,yes,both.1⟩

def LiveRows (p : Prog) (g : ConcGhost) (h : ViewHeap) (rows : Reps) :=
  ∀ log v e, OwnedEntry p h g.pools g.atoms log v e → ∀ row, rows.get e.pid = some row →
    ∀ (j : Nat) sl z, row[j]? = some sl → e.slotVals[j]? = some z →
      LiveTarget g.pools e.pools sl.target → PtrRep sl.rep → PtrSlot h.raw sl.rep z

private theorem slot_safe {rows sl ty z}
    (ih : LiveRows p g h rows)
    (sat : ConcEntrySat p h.raw g.pools log e pd arm)
    (run : slot rows pd.isCopy arm ty = some sl) (lv : LiveTarget g.pools e.pools sl.target)
    (pr : PtrRep sl.rep)
    (val : ConcValSat p h.raw g.pools log e.armInst (ty.mapPool e.ref) z)
    (vis : ValVisible p h g.pools g.atoms log e.armInst v v (ty.mapPool e.ref) z) :
    PtrSlot h.raw sl.rep z := by
  cases ty <;> try cases run
  all_goals try cases lv
  case bits r => cases r <;> cases run; cases lv
  case ptr t o l u =>
    cases o with
    | cell =>
      rw [slot] at run
      split at run <;> cases run; cases lv
    | pool r d =>
      cases d with
      | true => cases run
      | false =>
        rw [slot] at run
        split at run
        case isFalse => cases run
        have live := slotPool (e := e) run lv
        cases z <;> try exact False.elim val
        obtain ⟨_,_,_,_,_,_,low,high,_⟩ := val
        have lt := strict sat (by assumption) low high
        obtain ⟨_,_,_,get,_,hi,_,back⟩ := vis
        specialize live _ get
        rw [high] at hi; cases hi
        obtain ⟨b,gb,alive,_,bound,_⟩ := (back live).block
        exact .inr ⟨_,_,b,rfl,gb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  case closure r sid idx xs =>
    rw [slot] at run
    have live := slotPool (e := e) run lv
    cases z <;> try exact False.elim val
    obtain ⟨_,_,_,cl,_,_,_,_,_,_,_,_,_,_,_,get,spec,_,_,back⟩ := vis
    specialize live _ get
    obtain ⟨b,gb,alive,_,bound,_⟩ := (back live).block
    exact .inr ⟨_,_,b,rfl,gb,alive (Nat.lt_add_of_pos_right spec.pos),
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right spec.pos) bound⟩
  case packSlot k ps pv j d o =>
    cases d <;> cases o <;> try cases run
    rw [slot] at run
    obtain ⟨row,gr,r1⟩ := option_bind_some run
    obtain ⟨a,ga,r2⟩ := option_bind_some r1
    obtain ⟨inner,⟨_,qs,_,_,id,mp,dom⟩,atSlot,own⟩ := vis
    rw [listGet_eq] at atSlot
    rw [← id] at gr
    split at r2
    · rename_i j' target
      obtain ⟨ref,gref,r3⟩ := option_bind_some r2
      obtain ⟨src,gs,r4⟩ := option_bind_some r3
      cases r4
      rw [listGet_eq] at gref
      have mg : (ps.map e.ref)[j']? = some (e.ref ref) := by
        rw [List.getElem?_map,gref]; rfl
      obtain ⟨_,get,hit⟩ := (mapM_inv mp).2 _ _ mg
      have live := slotPool (e := e) gs lv _ hit
      apply ih _ _ _ own _ gr _ _ _ ga atSlot _ pr
      rw [target]
      rw [dom.eq] at get
      intro q eq
      cases Option.some.inj (eq.symm.trans get); exact live
    cases r2
    apply ih _ _ _ own _ gr _ _ _ ga atSlot _ pr
    cases tg : sl.target with
    | none => rw [tg] at lv; cases lv
    | some t =>
      cases t with
      | static => trivial
      | param => exact False.elim (by apply ‹∀ i, sl.target ≠ some (.param i)› _ tg)

private theorem data_slot {j : Nat} {ts xs z}
    (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (get : xs[j]? = some z) (ty : ts[j]? = none) : z = .word 0 := by
  induction sat generalizing j with
  | nil => cases get
  | pad _ ih =>
    cases j with
    | zero => cases get; rfl
    | succ j => exact ih (j := j) get rfl
  | cons _ _ ih =>
    cases j with
    | zero => cases ty
    | succ j => exact ih (j := j) get ty

private theorem owned_values (own : OwnedEntry p h pools atoms log v e)
    (sat : ConcEntrySat p h.raw pools log e pd arm) {j ty z}
    (get : listGet arm.valTypes j = some ty) (slot : listGet e.slotVals j = some z) :
    ValVisible p h pools atoms log e.armInst v v (ty.mapPool e.ref) z := by
  obtain ⟨d,a,sat',values⟩ := own.unfold
  have eq := sat'.decl.symm.trans sat.decl
  cases eq
  cases sat'.arm.symm.trans sat.arm
  obtain ⟨ptr,tags,subs⟩ := values j ty z get slot
  generalize ty.mapPool e.ref = t at ptr tags subs ⊢
  cases t with
  | packTag k us pv o =>
    obtain ⟨inner,n,hx,ref,idx,owned,ro⟩ := tags k us pv o rfl
    subst hx
    refine ⟨inner,ref,idx,?_⟩
    cases o with
    | own => exact owned rfl
    | ro r => exact ro r rfl
  | packSlot k us pv n d o =>
    obtain ⟨inner,ref,atSlot,owned,ro⟩ := subs k us pv n d o rfl
    cases d <;> refine ⟨inner,ref,atSlot,?_⟩
    · cases o with
      | own => exact owned rfl
      | ro r => exact ro r rfl
    · cases o with
      | own => exact owned rfl
      | ro r => exact ro r rfl
  | _ => exact ptr

private theorem safe_rows (g : ConcGhost) (h : ViewHeap) (idx : index p = some env) :
    LiveRows p g h env.reps := by
  apply Storage.indexed_rows idx
  · intro _ _ en _ _ get; unfold Table.get at get; cases n : (en.pid+1).log2 <;> rw [n] at get <;> cases get
  intro rows k pd slots ih decl run log v e own row gr j sl z gs gz lv pr
  by_cases eq : e.pid = k
  · subst k
    rw [Table.get_put_same] at gr; cases gr
    rw [List.getElem?_toArray] at gs
    obtain ⟨d,arm,sat,_⟩ := own.unfold
    cases sat.decl.symm.trans decl
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    obtain ⟨past,ext,pl,_⟩ := sat.payload
    cases gt : arm.valTypes[j]? with
    | none =>
      have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
      rw [SlotFits,gt] at fits
      rcases fits with wd | opt
      · rw [wd] at pr; rcases pr with bad|bad <;> cases bad
      exact .inl ⟨opt,data_slot pl gz (by rw [List.getElem?_map,gt]; rfl)⟩
    | some ty =>
      obtain ⟨src,run',same⟩ := target_slot run mem gs pr gt
      have live : LiveTarget g.pools e.pools src.target := same ▸ lv
      have val := payload_at (val := ty.mapPool e.ref) pl gz (by rw [List.getElem?_map,gt]; rfl)
      have vis := owned_values own sat ((listGet_eq ..).trans gt) ((listGet_eq ..).trans gz)
      have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
      rw [SlotFits,gt] at fits
      obtain ⟨_,eq,wid⟩ := fits
      rw [run'] at eq; cases eq
      rcases wid with eq|⟨_,wd⟩|⟨ptr,opt⟩
      · rw [← eq] at pr ⊢; exact slot_safe ih sat run' live pr (val.mono_log ext) vis
      · rw [wd] at pr; rcases pr with bad | bad <;> cases bad
      rcases slot_safe ih sat run' live (.inl ptr) (val.mono_log ext) vis with null | non
      · cases ptr.symm.trans null.1
      exact .inr non
  rw [Table.get_put_ne _ _ eq] at gr
  exact ih _ _ _ own _ gr j sl z gs gz lv pr

private def containsAddr (n : Nat) (b : AllocBlock) :=
  b.alive && b.baseAddr ≤ n && n < b.baseAddr + b.size

private theorem unique_block {raw : RawHeap} {l b n}
    (wf : raw.wellFormed ww = true) (get : raw.getBlock l = some b)
    (yes : containsAddr n b = true) : raw.blocks.filter (containsAddr n) = [b] := by
  obtain ⟨xs,k,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (_ && (xs.all fun c => c.loc != a.loc && (!c.alive || !a.alive ||
        c.baseAddr+c.size ≤ a.baseAddr || a.baseAddr+a.size ≤ c.baseAddr)) &&
      tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := (Bool.and_eq_true _ _).mp wf
    have dis (c : AllocBlock) (mem : c ∈ xs)
        (ca : containsAddr n a = true) (cc : containsAddr n c = true) : False := by
      have sep := ((Bool.and_eq_true _ _).mp (allTrue.mp
        ((Bool.and_eq_true _ _).mp first).2 c mem)).2
      obtain ⟨⟨aa,al⟩,ah⟩ := (show (a.alive = true ∧ a.baseAddr ≤ n) ∧ n < a.baseAddr + a.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using ca)
      obtain ⟨⟨ac,cl⟩,ch⟩ := (show (c.alive = true ∧ c.baseAddr ≤ n) ∧ n < c.baseAddr + c.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using cc)
      rw [aa,ac] at sep
      rcases (Bool.or_eq_true _ _).mp sep with le | le
      · exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) al) ch
      exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) cl) ah
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (a::xs).filter _ = _
    rw [List.filter_cons]
    split at get
    · cases get
      rw [ite_eq_left yes,filter_nil (fun z hz => dis z hz yes)]
    have eq := ih good get
    have mem : b ∈ xs := (List.mem_filter.mp (eq.symm ▸ (List.Mem.head [] : b ∈ [b]))).1
    rw [ite_eq_right (fun ha => dis _ mem ha yes),eq]

private theorem round_cons {raw : RawHeap} {rep z rs xs tail}
    (wf : raw.wellFormed ww = true)
    (slot : (PtrRep rep ∧ PtrSlot raw rep z) ∨
      ∃ nz n, rep = .word nz ∧ raw.slotWord ww rep z = some n)
    (wr : raw.slotBytes ww rs xs = some tail) (rd : Conc.decodeSlotBytes ww raw rs tail = some xs) :
    ∃ bs, raw.slotBytes ww (rep::rs) (z::xs) = some bs ∧ bs.length = tail.length + ww.byteWidth ∧
      Conc.decodeSlotBytes ww raw (rep::rs) bs = some (z::xs) := by
  have one {w : UInt64} (write : raw.slotWord ww rep z = some w)
      (read : (match rep with
        | .word nz => if nz && w.toNat == 0 then none else some (RawVal.word w)
        | .ptr => Conc.resolvePtr raw w
        | .optPtr => if w.toNat == 0 then some (.word 0) else Conc.resolvePtr raw w) = some z) :
      ∃ bs, raw.slotBytes ww (rep::rs) (z::xs) = some bs ∧ bs.length = tail.length + ww.byteWidth ∧
        Conc.decodeSlotBytes ww raw (rep::rs) bs = some (z::xs) := by
    have len : (encodeWidth ww.intWidth w).length = ww.byteWidth := encodeWidth_length ..
    refine ⟨encodeWidth ww.intWidth w ++ tail,?_,by rw [List.length_append,len,Nat.add_comm],?_⟩
    · rw [RawHeap.slotBytes]
      apply via write
      exact via wr rfl
    have tk : (encodeWidth ww.intWidth w ++ tail).take ww.byteWidth = encodeWidth ww.intWidth w := by
      rw [← len,List.take_left]
    have dr : (encodeWidth ww.intWidth w ++ tail).drop ww.byteWidth = tail := by
      rw [← len,List.drop_left]
    rw [Conc.decodeSlotBytes,tk,dr]
    apply via (show decodeWidth ww.intWidth (encodeWidth ww.intWidth w) = some w by
      rw [decodeWidth_encodeWidth,WordWidth.trunc64_word (RawHeap.slotWord_bound write)])
    cases rep with
    | ptr => apply via read; exact via rd rfl
    | word _ | optPtr =>
      dsimp only at read ⊢
      split at read <;> rename_i eq
      · rw [ite_eq_left eq]
        cases read <;> apply via (rfl : some (RawVal.word 0) = _) <;> exact via rd rfl
      rw [ite_eq_right eq]
      apply via read
      exact via rd rfl
  rcases slot with ⟨pr,slot⟩|⟨nz,n,rfl,word⟩
  case inr =>
    refine one word ?_
    cases z with
    | word x =>
      rw [RawHeap.slotWord] at word
      split at word
      · cases word
      rename_i no
      cases word
      change (if (nz && n.toNat == 0) = true then none else some (RawVal.word n)) = _
      rw [ite_eq_right (fun h => no ((Bool.or_eq_true _ _).mpr (.inl h)))]
    | _ => cases word
  rcases slot with ⟨rfl,rfl⟩ | ⟨l,off,b,rfl,get,alive,lt⟩
  · exact one (w := 0) rfl rfl
  obtain ⟨id,pos,bound,_⟩ := block_geometry wf get
  have hi := Nat.add_lt_add_left lt b.baseAddr
  have small := Nat.lt_trans hi bound
  let w := UInt64.ofNat (b.baseAddr+off)
  have num : w.toNat = b.baseAddr+off := uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le small ww.maxAddr_le_u64)
  have ptr : raw.ptrWord ww l off = some w := by
    unfold RawHeap.ptrWord
    apply via get
    rw [decide_eq_true lt,decide_eq_true pos,decide_eq_true small]; rfl
  have resolve : Conc.resolvePtr raw w = some (.ptr l off) := by
    have yes : containsAddr w.toNat b = true := by
      rw [containsAddr,num,alive,decide_eq_true hi,decide_eq_true (Nat.le_add_right _ _)]; rfl
    unfold Conc.resolvePtr
    rw [show (raw.blocks.filter fun c => c.alive && c.baseAddr ≤ w.toNat &&
      w.toNat < c.baseAddr+c.size) = [b] from unique_block wf get yes]
    dsimp only
    rw [num,id,Nat.add_sub_cancel_left]; rfl
  rcases pr with rfl | rfl
  · exact one ptr resolve
  apply one ptr
  change (if (w.toNat == 0) = true then _ else _) = _
  rw [ite_eq_right (fun bad : (w.toNat == 0) = true => Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ off))
    (num.symm.trans (Nat.beq_eq.mp bad)))]
  exact resolve

private theorem round_trip {raw : RawHeap} {rep z}
    (wf : raw.wellFormed ww = true) (pr : PtrRep rep) (slot : PtrSlot raw rep z) :
    ∃ bs, raw.slotBytes ww [rep] [z] = some bs ∧ bs.length = ww.byteWidth ∧
      Conc.decodeSlotBytes ww raw [rep] bs = some [z] := by
  obtain ⟨bs, h1, h2, h3⟩ := round_cons (rs := []) (xs := []) (tail := []) wf (.inl ⟨pr,slot⟩) rfl rfl
  exact ⟨bs, h1, h2.trans (Nat.zero_add _), h3⟩

end Slots

section FreeAtomic
variable {h h' : ViewHeap} {l : Loc} {b : AllocBlock} {stack : Bool} {log : PackLog}

theorem Released.blocks (free : Released ww h l b stack h') (wf : h.Consistent ww) (k) :
    h'.raw.getBlock k = if k = l then some {b with alive := false} else h.raw.getBlock k := by
  have raw : h.raw.freeBlock l = some h'.raw := ViewHeap.projectRawHeap_freeBlock free.freed
  have get := free.block
  have key := (blockInfo wf.geometry get).1
  rw [RawHeap.freeBlock,get] at raw
  dsimp only at raw
  rw [ite_eq_left (And.intro free.alive free.dynamic)] at raw
  rw [← Option.some.inj raw]
  let atKey := fun (xs : List AllocBlock) (j : Loc) => (RawHeap.mk xs 0 [] []).getBlock j
  suffices ∀ (edit : List AllocBlock → List AllocBlock),
      (∀ a xs, edit (a::xs) = if a.loc = b.loc then {b with alive := false}::xs else a::edit xs) →
      ∀ xs, atKey xs l = some b →
      atKey (edit xs) k = if k = l then some {b with alive := false} else atKey xs k from
    this _ (by intros; rfl) h.raw.blocks get
  intro edit step xs
  have cons (a : AllocBlock) xs j :
      atKey (a::xs) j = if a.loc = j then some a else atKey xs j := rfl
  induction xs with
  | nil => intro miss; cases miss
  | cons a xs ih =>
    intro hit
    rw [cons] at hit
    rw [step,key]
    split at hit
    · rename_i eq; cases hit
      rw [ite_eq_left eq,cons,cons]
      dsimp only
      by_cases same : k = l
      · rw [same,ite_eq_left eq,ite_eq_left rfl,ite_eq_left rfl]
      have ne : b.loc ≠ k := fun e => same (e.symm.trans eq)
      rw [ite_eq_right same,ite_eq_right ne,ite_eq_right (Ne.symm same)]
    rename_i ne
    rw [ite_eq_right ne,cons,cons,ih hit]
    by_cases same : k = l
    · rw [same,ite_eq_right ne,ite_eq_left rfl,ite_eq_left rfl,key]
    rw [ite_eq_right same,ite_eq_right same]

theorem Released.slots (free : Released ww h l b stack h') (wf : h.Consistent ww)
    (rs : List SlotRep) (xs : List RawVal) :
    h'.raw.slotBytes ww rs xs = h.raw.slotBytes ww rs xs := by
  have ptr (k o) : h'.raw.ptrWord ww k o = h.raw.ptrWord ww k o := by
    rw [RawHeap.ptrWord,RawHeap.ptrWord,free.blocks wf]
    split
    · rename_i eq; subst k; rw [free.block]; rfl
    rfl
  have one (rep z) : h'.raw.slotWord ww rep z = h.raw.slotWord ww rep z := by
    cases rep <;> cases z <;> first | rfl | exact ptr _ _
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons rep rs ih =>
    cases xs with
    | nil => rfl
    | cons z xs => rw [RawHeap.slotBytes,RawHeap.slotBytes,one,ih]

def Retains (p : Prog) (g : ConcGhost) (log : PackLog) (h h' : ViewHeap) :=
  ∀ v e, OwnedEntry p h g.pools g.atoms log v e → OwnedEntry p h' g.pools g.atoms log v e

structure BlockEdit (ww : WordWidth) (h h' : ViewHeap) (l : Loc) : Prop where
  same : h' = {h with raw := h'.raw}
  consistent : h'.Consistent ww
  other : ∀ k, k ≠ l → h'.raw.getBlock k = h.raw.getBlock k
  block : ∀ k b, h.raw.getBlock k = some b →
    ∃ c, h'.raw.getBlock k = some c ∧ c = {b with alive := c.alive}
  dynamic : ∀ b, h.raw.getBlock l = some b → b.isStatic = false
  code : h'.raw.codeAddrs = h.raw.codeAddrs
  statics : h'.raw.staticLocs = h.raw.staticLocs

theorem Released.edit (free : Released ww h l b stack h') (wf : h.Consistent ww) : BlockEdit ww h h' l := by
  have eq : h.raw.freeBlock l = some h'.raw := ViewHeap.projectRawHeap_freeBlock free.freed
  rw [RawHeap.freeBlock,free.block] at eq
  dsimp only at eq
  rw [ite_eq_left ⟨free.alive,free.dynamic⟩] at eq
  refine ⟨free.same,free.consistent,?_,?_,?_,by rw [← Option.some.inj eq],by rw [← Option.some.inj eq]⟩
  · intro k ne; rw [free.blocks wf,ite_eq_right ne]
  · intro k c get
    rw [free.blocks wf]
    by_cases same : k = l
    · subst k; rw [ite_eq_left rfl]; cases free.block.symm.trans get; exact ⟨_,rfl,rfl⟩
    rw [ite_eq_right same]; exact ⟨_,get,rfl⟩
  intro c get; cases free.block.symm.trans get; exact free.dynamic

theorem Reserved.edit {addr n al} (res : Reserved ww s addr n al l h') : BlockEdit ww s.heap h' l := by
  have alloc : s.heap.raw.allocBlock ww addr n al true = some (l,h'.raw) :=
    ViewHeap.projectRawHeap_allocBlock res.alloc
  have other (k : Loc) (ne : k ≠ l) : h'.raw.getBlock k = s.heap.raw.getBlock k := by
    generalize h'.raw = r at alloc ⊢
    unfold RawHeap.allocBlock at alloc
    split at alloc <;> try contradiction
    cases alloc
    change (if s.heap.raw.nextLoc = k then some (AllocBlock.mk s.heap.raw.nextLoc addr n al
      (List.replicate n none) false true true) else s.heap.raw.getBlock k) = _
    rw [ite_eq_right (Ne.symm ne)]
  refine ⟨res.same,res.consistent,other,?_,?_,?_,?_⟩
  · intro k b get
    have ne : k ≠ l := by
      intro key; subst k; cases res.fresh.symm.trans get
    exact ⟨b,(other k ne).trans get,rfl⟩
  · intro b get; cases res.fresh.symm.trans get
  all_goals
    generalize h'.raw = r at alloc ⊢
    unfold RawHeap.allocBlock at alloc
    split at alloc <;> cases alloc
    rfl

theorem BlockEdit.slots (ed : BlockEdit ww h h' l) {rs xs bs}
    (read : h.raw.slotBytes ww rs xs = some bs) : h'.raw.slotBytes ww rs xs = some bs := by
  have word (rep z x) (ok : h.raw.slotWord ww rep z = some x) : h'.raw.slotWord ww rep z = some x := by
    cases rep <;> cases z <;> try exact ok
    all_goals
      obtain ⟨b,hb,rest⟩ := option_bind_some ok
      obtain ⟨_,get,eq⟩ := ed.block _ _ hb
      rw [eq] at get
      apply via get; exact rest
  induction rs generalizing xs bs with
  | nil => cases xs <;> exact read
  | cons rep rs ih =>
    cases xs with
    | nil => cases read
    | cons z xs =>
      obtain ⟨x,one,step⟩ := option_bind_some read
      obtain ⟨ys,tail,eq⟩ := option_bind_some step
      apply via (word _ _ _ one)
      apply via (ih tail); exact eq

theorem BlockEdit.encoding (free : BlockEdit p.wordWidth h h' l)
    (idx : index p = some env) (keep : Retains p g log h h') {m ty elem}
    (shape : AtomicObjectElemOk p ty elem)
    (enc : AtomicEncoding p h log g.pools g.atoms m ty elem) :
    AtomicEncoding p h' log g.pools g.atoms m ty elem := by
  cases ty with
  | scalar | pair128 => exact enc
  | ptr pid ps =>
    obtain ⟨k,e,pd,arm,rep,el,get,sat,id,dom,disc,pr,bytes,own,_⟩ := enc
    obtain ⟨_,row,_,target,_,_,_,_,hit,single,_,actual⟩ := shape env idx
    cases el.symm.trans actual
    have post := keep _ _ own
    obtain ⟨_,_,sat',_⟩ := post.unfold
    cases sat'.decl.symm.trans sat.decl
    cases sat'.arm.symm.trans sat.arm
    have bs := free.slots bytes
    refine ⟨k,e,pd,arm,rep,el,get,sat',id,dom,disc,pr,bs,post,?_⟩
    intro live
    rw [dom.eq] at live
    rw [← id] at hit
    obtain ⟨_,spec⟩ := Storage.row_spec idx sat.decl hit
    have count := spec.count
    rw [single] at count
    have len : e.slotVals.length = 1 := sat.count.trans count.symm
    obtain ⟨z,vals⟩ : ∃ z, e.slotVals = [z] := by
      cases eq : e.slotVals <;> rw [eq] at len
      · cases len
      rename_i z zs
      cases zs <;> cases len; exact ⟨_,rfl⟩
    have lv : LiveTarget g.pools e.pools (some target) := by
      cases target with
      | static => trivial
      | param j => exact fun q atJ => live q (List.mem_of_getElem? atJ)
    have slot := safe_rows g h' idx _ _ _ post _ hit 0 ⟨rep,some target⟩ z
      (by rw [← Array.getElem?_toList,single]; rfl) (by rw [vals]; rfl) lv pr
    obtain ⟨_,eq,_,decode⟩ := round_trip free.consistent.geometry pr slot
    refine ⟨?_,?_,fun _ _ _ => owned_values post sat'⟩
    · rw [vals] at bs ⊢
      rw [← Option.some.inj (eq.symm.trans bs)]; exact decode
    intro loc off mem
    rw [vals] at mem
    cases List.mem_singleton.mp mem
    rcases slot with ⟨_,bad⟩|⟨_,_,_,eq,ok⟩
    · cases bad
    cases eq; exact ⟨_,ok⟩

theorem BlockEdit.atomic (free : BlockEdit p.wordWidth h h' l)
    (idx : index p = some env) (keep : Retains p g log h h')
    (old : AtomicTableWf p h log g.pools g.atoms)
    (apart : ∀ k a, g.atoms.find? k = some a → a.loc ≠ l) :
    AtomicTableWf p h' log g.pools g.atoms := by
  have ph := congrArg ViewHeap.phases free.same
  have ms := congrArg ViewHeap.msgs free.same
  change h'.phases = h.phases at ph
  change h'.msgs = h.msgs at ms
  refine ⟨by rw [ph,ms]; exact old.generation,by rw [ph]; exact old.activeGen,
    by rw [ph]; exact old.active,by rw [ph]; exact old.objects,?_,by rw [ms]; exact old.shape,?_⟩
  · intro k a get
    obtain ⟨m,mem,matchObj,ts,read⟩ := old.latest k a get
    refine ⟨m,by rw [ms]; exact mem,matchObj,?_,?_⟩
    · rw [ViewHeap.maxTsRange,ViewHeap.maxView,ms]; exact ts
    rw [RawHeap.readBytes,free.other _ (apart k a get)]
    exact read
  intro k a get m mem matchObj
  rw [ms] at mem
  obtain ⟨len,le,enc⟩ := old.messages k a get m mem matchObj
  exact ⟨len,by rw [ViewHeap.maxView,ms]; exact le,
    free.encoding idx keep (old.objects k a get).2.2.1 enc⟩
end FreeAtomic

theorem Released.atomicOfRetains {l b stack h log}
    (free : Released p.wordWidth s.heap l b stack h)
    (heap : ConcHeapSat p s log g.pools g.atoms g.globalWorld)
    (idx : index p = some env) (keep : Retains p g log s.heap h)
    (fac : Factor (slotRange l 0 b.size .uninit) g.globalWorld) :
    AtomicTableWf p h log g.pools g.atoms := by
  apply (free.edit heap.consistent).atomic idx keep heap.atomic
  intro k a get eq
  have look := (heap.atomic.objects _ _ get).2.2.2
  obtain ⟨ph,active,rest⟩ := option_bind_some look
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨_,_,done⟩ := option_bind_some rest
  cases done
  obtain ⟨d,slot⟩ := heap.atomicSlots _ _ _ active
  rw [eq] at slot
  obtain ⟨_,hit,_,size,_⟩ := heap.heap.slots l a.phase.off (by rw [slot]; intro bad; cases bad)
  rw [free.block] at hit; cases hit
  obtain ⟨_,op⟩ := fac
  have joint := SortedFinMap.op_lookup op (.slot l a.phase.off)
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨Nat.zero_le _,size⟩,slot] at joint
  rw [Perm.exclusive_uninit _ _ joint,PCM.op_unit_right] at joint
  cases joint

/-! ## The package log and its payload witnesses -/
section Package
variable {k pv j : Nat} {ps : List PoolRef} {pd : PackDecl} {arm : PackArm}
  {e : PackEntry} {h : ViewHeap} {cur eff : View} {log : PackLog}
  {vs zs slots ds : List Nat} {vals zeros : List V} {caps : List C} {deps : List Bool}
  {wits : ExistsWits} {q : NomQuant} {tid frame : Nat}

theorem checkedPacks (idx : index p = some env) (verified : verifyProg p = .ok ()) :
    packsOK env = true := by
  rw [verifyProg,idx] at verified
  exact (Bool.not_eq_false' _).mp (pass (pass verified).2).1

private theorem present {α} {x : Option α} (yes : x.isSome = true) : ∃ v, x = some v := by
  cases x <;> first | cases yes | exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem armFacts (ok : validArm env pd arm = true) :
    arm.valTypes.length ≤ pd.slotCount ∧ (∀ v ∈ arm.zeroValWits, v.isZeroSlot = true) ∧
      ∀ c ∈ arm.hiddenCaps, c.packable = true := by
  unfold validArm at ok
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,gd,_⟩ := option_bind_some run
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨b,z⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp b).2,allTrue.mp z,allTrue.mp c⟩

theorem zipGet {α β} {xs : List α} {ys : List β} {a b}
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) : (xs.zip ys)[j]? = some (a,b) := by
  induction xs generalizing ys j with
  | nil => cases hx
  | cons x xs ih =>
    cases ys with
    | nil => cases hy
    | cons y ys =>
      cases j with
      | zero => cases hx; cases hy; rfl
      | succ j => exact ih (j := j) hx hy

theorem zipAt {α} {xs : List α} {v} (get : xs[j]? = some v) :
    xs.zipIdx[j]? = some (v,j) := by
  rw [List.getElem?_zipIdx,get,Nat.zero_add]; rfl

theorem argAt {v} (args : x.args vs vals = true) (get : vals[j]? = some v) :
    ∃ r, vs[j]? = some r ∧ x.val r = some v := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  have bound : j < vs.length := by
    rw [Nat.beq_eq.mp len]
    exact (List.getElem?_eq_some_iff.mp get).elim fun h _ => h
  have atJ := List.getElem?_eq_getElem bound
  have both : (vs.zip vals)[j]? = some (vs[j],v) := zipGet atJ get
  exact ⟨_,atJ,of_decide_eq_true (allTrue.mp all _ (List.mem_of_getElem? both))⟩

theorem arguments (ctx : Context p types env ft g s t a w) (args : a.ctx.args vs vals = true) :
    ∃ xs, vs.mapM t.regs.find? = some xs ∧ xs.length = vals.length ∧
      ∀ (j : Nat) v z, vals[j]? = some v → xs[j]? = some z →
        ∃ r, vs[j]? = some r ∧ ConcValSat p s.heap.raw g.pools g.log a.inst v z ∧
          ValVisible p s.heap g.pools g.atoms g.log a.inst t.curView (t.effView r) v z := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  have eq := Nat.beq_eq.mp len
  have run : ∃ xs, vs.mapM t.regs.find? = some xs := by
    clear args len
    induction vs generalizing vals with
    | nil => exact ⟨[],rfl⟩
    | cons r rs ih =>
      cases vals with
      | nil => cases eq
      | cons v vals =>
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
        obtain ⟨z,get,_⟩ := ctx.act.regsSat r v (of_decide_eq_true head)
        obtain ⟨xs,step⟩ := ih tail (Nat.succ.inj eq)
        exact ⟨z::xs,by rw [mapM_cons,get,step]; rfl⟩
  obtain ⟨xs,run⟩ := run
  refine ⟨xs,run,(mapM_inv run).1.trans eq,?_⟩
  intro j v z atV atZ
  obtain ⟨r,atR,get⟩ := argAt args atV
  obtain ⟨_,atZ',reg⟩ := (mapM_inv run).2 _ _ atR
  cases atZ'.symm.trans atZ
  obtain ⟨_,hr,good⟩ := ctx.act.regsSat r v get
  cases hr.symm.trans reg
  exact ⟨r,atR,good⟩

def armPool (ps : List PoolRef) (w : ExistsWits) (r : PackPool) :=
  (r.inst ps w.pools).getD .static

def armSub (w : ExistsWits) := {w.toCallSubst with pools := []}
def armValue (ps : List PoolRef) (w : ExistsWits) (v : ValTy PackPool) :=
  (armSub w).substVal (v.mapPool (armPool ps w))

structure ArmTypes (ps : List PoolRef) (arm : PackArm) (w : ExistsWits) (deps : List Bool)
    (vals zeros : List V) (caps : List C) : Prop where
  count : vals.length = arm.valTypes.length
  value : ∀ (j : Nat) v, arm.valTypes[j]? = some v →
    ∃ t, vals[j]? = some t ∧ depVal ((listGet deps j).getD false) (armValue ps w v) = some t
  zero : zeros = arm.zeroValWits.map (armValue ps w)
  hidden : arm.hiddenCaps.mapM (fun c => (armSub w).substCap (c.mapPool (armPool ps w))) = some caps

theorem armInv (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    ArmTypes ps arm wits deps vals zeros caps := by
  obtain ⟨_,vs,run⟩ := option_bind_some run
  obtain ⟨_,cs,eq⟩ := option_bind_some run
  cases eq
  exact ⟨(mapM_inv vs).1.trans List.length_zipIdx,
    fun _ _ get => (mapM_inv vs).2 _ _ (zipAt get),rfl,cs⟩

theorem depFalse (v) : depVal false v = some v := by
  cases v <;> try rfl
  case ptr => rename_i ty o l u; cases o <;> first | rfl | (rename_i _ dep; cases dep <;> rfl)
  case packSlot => rename_i _ _ _ _ dep _; cases dep <;> rfl

theorem buildPayload {ts : List V} {xs : List RawVal}
    (len : xs.length = ts.length)
    (good : ∀ (j : Nat) v z, ts[j]? = some v → xs[j]? = some z →
      ConcValSat p h.raw g.pools log i v z) (n) :
    ConcPayloadSat p h.raw g.pools log i ts (xs ++ List.replicate n (.word 0)) := by
  induction ts generalizing xs with
  | nil =>
    cases xs <;> try cases len
    induction n with
    | zero => exact .nil
    | succ n ih => rw [List.replicate_succ]; exact .pad ih
  | cons v ts ih =>
    cases xs with
    | nil => cases len
    | cons z xs => exact .cons (good 0 v z rfl rfl) (ih (Nat.succ.inj len) (fun j => good (j+1)))

def GoodVal (p : Prog) (g : ConcGhost) (h : ViewHeap) (i : Inst) (cur eff : View)
    (v : V) (z : RawVal) :=
  ConcValSat p h.raw g.pools g.log i v z ∧ ValVisible p h g.pools g.atoms g.log i cur eff v z

theorem ownPayload (sat : ConcEntrySat p h.raw g.pools g.log e pd arm)
    (vis : ∀ j v z, listGet arm.valTypes j = some v → listGet e.slotVals j = some z →
      ValVisible p h g.pools g.atoms g.log e.armInst cur cur (v.mapPool e.ref) z) :
    OwnedEntry p h g.pools g.atoms g.log cur e := by
  apply OwnedEntry.fold
  refine ⟨pd,arm,sat,?_⟩
  intro j v z gv gz
  have good := vis _ _ _ gv gz
  generalize v.mapPool e.ref = ty at good ⊢
  refine ⟨?_,?_,?_⟩
  · cases ty <;> try exact good
    all_goals trivial
  · intro k us pv o eq
    subst ty
    cases z <;> try contradiction
    obtain ⟨inner,ref,arm,ok⟩ := good
    refine ⟨inner,_,rfl,ref,arm,?_,?_⟩
    · intro ho; subst o; exact ok
    intro r ho; subst o; exact ok
  intro k us pv j dep o eq
  subst ty
  obtain ⟨inner,ref,slot,ok⟩ := good
  cases dep <;> refine ⟨inner,ref,slot,?_,?_⟩
  all_goals first | (intro ho; subst o; exact ok) | (intro r ho; subst o; exact ok)

/-- A package arm has one interpretation inside its log entry and another
in the caller. Positions may be shifted, and pool arguments may coincide. -/
structure Place where
  inst : Inst
  cell : Nat → Nat
  pos : PosExpr → PosExpr
  pack : Nat → Nat
  handle : Nat → Nat
  pool : PackPool → PoolRef

def stored (e : PackEntry) : Place := ⟨e.armInst,id,id,id,id,e.ref⟩
def caller (i : Inst) (ps : List PoolRef) (w : ExistsWits) : Place :=
  ⟨i,(armSub w).substCell,fun x => x.substPos w.pos,(armSub w).substPack,(armSub w).substHandle,armPool ps w⟩

def Place.val (a : Place) : ValTy PackPool → V
  | .ptr ty o l u => .ptr (ty.mapPool a.pool)
      (match o with | .cell c => .cell (a.cell c) | .pool r d => .pool (a.pool r) d) (a.pos l) (a.pos u)
  | .closure r sid ix ex => .closure (a.pool r) sid ix (ex.map fun z => (a.pool z.1,z.2))
  | .len n l u => .len n (a.pos l) (a.pos u)
  | .idx n l u => .idx n (a.pos l) (a.pos u)
  | .cut n l u => .cut n (a.pos l) (a.pos u)
  | .isOne n l u => .isOne n (a.pos l) (a.pos u)
  | .eqPos l u => .eqPos (a.pos l) (a.pos u)
  | .ltPos l u => .ltPos (a.pos l) (a.pos u)
  | .align c l n => .align (a.cell c) (a.pos l) n
  | .packTag k ps pv o => .packTag k (ps.map a.pool) (a.pack pv) (o.mapPool a.pool)
  | .packSlot k ps pv j d o => .packSlot k (ps.map a.pool) (a.pack pv) j d (o.mapPool a.pool)
  | .threadId j => .threadId (a.handle j)
  | v => v.mapPool a.pool

theorem storedVal (e : PackEntry) (v) : (stored e).val v = v.mapPool e.ref := by
  cases v <;> try rfl
  rename_i ty o l u
  cases o <;> rfl

private theorem congrTwo {α β γ : Type} (f : α → β → γ) {x y u v} (h : x = y) (k : u = v) :
    f x u = f y v := by cases h; cases k; rfl

theorem callerVal (i : Inst) (ps w v) : (caller i ps w).val v = armValue ps w v := by
  have pm (xs : List PackPool) :
      (xs.map (armPool ps w)).map (PoolRef.subst []) = xs.map (armPool ps w) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.map_cons,PoolRef.subst_nil,ih]
  have tm (ty : ElemTy PackPool) :
      (ty.mapPool (armPool ps w)).mapPool (PoolRef.subst []) = ty.mapPool (armPool ps w) := by
    cases ty <;> first | rfl | (dsimp only [ElemTy.mapPool]; rw [pm])
  have om (o : PackOwner PackPool) :
      (o.mapPool (armPool ps w)).mapPool (PoolRef.subst []) = o.mapPool (armPool ps w) := by
    cases o <;> first | rfl | exact congrArg PackOwner.ro (PoolRef.subst_nil _)
  cases v <;> try rfl
  case closure r sid ix ex =>
    have exeq : ((ex.map fun z => (armPool ps w z.1,z.2)).map fun z => (z.1.subst [],z.2)) =
        ex.map fun z => (armPool ps w z.1,z.2) := by
      induction ex with
      | nil => rfl
      | cons a xs ih =>
        rw [List.map_cons,List.map_cons,ih]
        dsimp only; rw [PoolRef.subst_nil]
    exact congrTwo (fun r xs => ValTy.closure r sid ix xs) (PoolRef.subst_nil _).symm exeq.symm
  case ptr ty o l u =>
    cases o with
    | cell => exact congrArg (fun ty => ValTy.ptr ty _ _ _) (tm ty).symm
    | pool r d =>
      exact congrTwo (fun ty r => ValTy.ptr ty (.pool r d) _ _) (tm ty).symm (PoolRef.subst_nil _).symm
  case packTag k us pv o =>
    exact congrTwo (fun ps o => ValTy.packTag k ps _ o) (pm us).symm (om o).symm
  case packSlot k us pv j d o =>
    exact congrTwo (fun ps o => ValTy.packSlot k ps _ j d o) (pm us).symm (om o).symm

structure Agree (Γ : NomScope) (n : Nat) (a b : Place) : Prop where
  cell : ∀ c, Γ.memNom .cell c = true →
    b.inst.evalNom .cell (b.cell c) = a.inst.evalNom .cell (a.cell c)
  pos : ∀ l, Γ.closedPosExpr l = true → b.inst.evalPos (b.pos l) = a.inst.evalPos (a.pos l)
  pack : ∀ k, Γ.memNom .pack k = true →
    b.inst.evalNom .pack (b.pack k) = a.inst.evalNom .pack (a.pack k)
  pool : ∀ r, Γ.closedPoolRef (armRef n r) = true →
    b.inst.poolId (b.pool r) = a.inst.poolId (a.pool r)

namespace Agree
variable {Γ : NomScope} {n : Nat} {A B : Place} (rel : Agree Γ n A B)
include rel

theorem pools {us : List PackPool} (cl : (us.map (armRef n)).all Γ.closedPoolRef = true) :
    (us.map B.pool).mapM B.inst.poolId = (us.map A.pool).mapM A.inst.poolId := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp cl
    rw [List.map_cons,List.map_cons,mapM_cons,mapM_cons,rel.pool u first,ih rest]

theorem elem {ty : ElemTy PackPool} (cl : (ty.mapPool (armRef n)).closedIn Γ = true) :
    resolveElem B.inst.poolId (ty.mapPool B.pool) = resolveElem A.inst.poolId (ty.mapPool A.pool) := by
  cases ty with
  | bits => rfl
  | data _ us | pack _ us =>
    dsimp only [ElemTy.mapPool,resolveElem]
    rw [rel.pools (us := us) cl]

theorem ref {r} (cl : Γ.closedPoolRef (armRef n r) = true) :
    B.inst.evalPoolRef (B.pool r) = A.inst.evalPoolRef (A.pool r) := by
  have eq := rel.pool _ cl
  unfold Inst.poolId at eq
  generalize B.inst.evalPoolRef _ = x, A.inst.evalPoolRef _ = y at eq ⊢
  cases x <;> cases y <;> try cases eq
  all_goals first | rfl | (rename_i x y; cases x <;> cases y <;> cases eq <;> rfl)

theorem logRef {us : List PackPool} {en} (cl : (us.map (armRef n)).all Γ.closedPoolRef = true)
    (pk : Γ.memNom .pack pv = true)
    (old : LogRef log A.inst k (us.map A.pool) (A.pack pv) en) :
    LogRef log B.inst k (us.map B.pool) (B.pack pv) en := by
  obtain ⟨key,get,hit,id,params⟩ := old
  exact ⟨key,(rel.pack _ pk).trans get,hit,id,(rel.pools cl).trans params⟩

end Agree

/-- Environment layout arguments are existential. Rebuild each argument
from the same formal binding, including when two actuals coincide. -/
private theorem closureLift {i j : Inst} {bs cs : List (PoolRef × Nat)} {formals args us}
    (lift : ∀ r k, (r,k) ∈ bs → ∃ q, (q,k) ∈ cs ∧ j.poolId q = i.poolId r)
    (matchesArgs : ListMatches (ClosureArg formals bs) args us) :
    ∃ vs, ListMatches (ClosureArg formals cs) args vs ∧ vs.mapM j.poolId = us.mapM i.poolId := by
  induction args generalizing us with
  | nil => cases us <;> first | cases matchesArgs | exact ⟨[],trivial,rfl⟩
           exact ⟨[],trivial,rfl⟩
  | cons a args ih =>
    cases us with
    | nil => cases matchesArgs
    | cons u us =>
      obtain ⟨vs,tail,eq⟩ := ih matchesArgs.2
      rcases matchesArgs.1 with ⟨rfl,rfl⟩|⟨fv,r,k,rfl,mem,hit,rfl⟩
      · exact ⟨.static::vs,⟨.inl ⟨rfl,rfl⟩,tail⟩,by rw [mapM_cons,mapM_cons,eq]; rfl⟩
      obtain ⟨q,m,id⟩ := lift r k mem
      exact ⟨q::vs,⟨.inr ⟨fv,q,k,rfl,m,hit,rfl⟩,tail⟩,by rw [mapM_cons,mapM_cons,id,eq]⟩

private theorem poolRefEq {i j : Inst} {r q} (eq : j.poolId q = i.poolId r) :
    j.evalPoolRef q = i.evalPoolRef r := by
  unfold Inst.poolId at eq
  generalize j.evalPoolRef q = x, i.evalPoolRef r = y at eq ⊢
  cases x <;> cases y <;> try cases eq
  all_goals first | rfl | (rename_i x y; cases x <;> cases y <;> cases eq <;> rfl)

theorem liftClosure {j : Inst} {pr qr sid ix xs ys z}
    (id : j.poolId qr = i.poolId pr)
    (lift : ∀ r k, (r,k) ∈ xs → ∃ q, (q,k) ∈ ys ∧ j.poolId q = i.poolId r)
    (old : GoodVal p g h i cur eff (.closure pr sid ix xs) z) :
    GoodVal p g h j cur eff (.closure qr sid ix ys) z := by
  obtain ⟨sat,vis⟩ := old
  cases z <;> try contradiction
  obtain ⟨b,gb,lt,own⟩ := sat
  obtain ⟨pid,ty,us,cl,k,reps,pd,code,sg,impl,en,args,a,b',u,hit,spec,res,rest⟩ := vis
  obtain ⟨vs,hm,eq⟩ := closureLift (cs := (qr,ix)::ys) (j := j) (i := i) (by
    intro r k mem
    cases mem with
    | head => exact ⟨_,.head _,id⟩
    | tail _ m =>
      obtain ⟨_,get,eq⟩ := lift _ _ m
      exact ⟨_,.tail _ get,eq⟩) spec.argsMap
  refine ⟨⟨b,gb,lt,?_⟩,pid,ty,vs,cl,k,reps,pd,code,sg,impl,en,args,a,b',u,id.trans hit,
    {spec with argsMap := hm},?_,rest⟩
  · have eq := poolRefEq id
    unfold Inst.poolId at hit
    cases v : i.evalPoolRef pr <;> rw [v] at eq hit <;> try contradiction
    rename_i r
    change (match j.evalPoolRef qr with
      | some .static => b.isStatic = true | some (.var _) => True | none => False)
    rw [eq]
    cases r
    · change (match i.evalPoolRef pr with
        | some .static => b.isStatic = true | some (.var _) => True | none => False) at own
      rw [v] at own; exact own
    trivial
  rw [resolveElem,eq]; exact res

namespace Agree
variable {Γ : NomScope} {n : Nat} {A B : Place} (rel : Agree Γ n A B)
include rel

private theorem owner {o : PackOwner PackPool} {v en}
    (cl : (o.mapPool (armRef n)).closedIn Γ = true)
    (old : match o.mapPool A.pool with
      | .own => OwnedEntry p h g.pools g.atoms g.log v en
      | .ro r => ∃ pid, A.inst.poolId r = some pid ∧
        (PoolLive g.pools pid → FrozenPack p h g.pools g.atoms g.log v pid en)) :
    match o.mapPool B.pool with
      | .own => OwnedEntry p h g.pools g.atoms g.log v en
      | .ro r => ∃ pid, B.inst.poolId r = some pid ∧
        (PoolLive g.pools pid → FrozenPack p h g.pools g.atoms g.log v pid en) := by
  cases o with
  | own => exact old
  | ro r =>
    obtain ⟨pid,get,fr⟩ := old
    exact ⟨pid,(rel.pool r cl).trans get,fr⟩

theorem val {v : ValTy PackPool} {z}
    (handles : Γ.noms.handle = [])
    (cl : (v.mapPool (armRef n)).closedIn Γ = true)
    (old : GoodVal p g h A.inst cur eff (A.val v) z) :
    GoodVal p g h B.inst cur eff (B.val v) z := by
  cases v
  case closure r sid ix ex =>
    obtain ⟨rh,all⟩ := Bool.and_eq_true_iff.mp cl
    apply liftClosure (rel.pool r rh) _ old
    intro q k mem
    obtain ⟨⟨u,j⟩,m,eq⟩ := mem_map_elim mem
    cases eq
    exact ⟨_,mem_map_of_mem (fun z => (B.pool z.1,z.2)) m,rel.pool u
      (allTrue.mp all _ (mem_map_of_mem (fun z => (armRef n z.1,z.2)) m))⟩
  case threadId k =>
    change Γ.noms.handle.contains k = true at cl
    rw [handles] at cl; cases cl
  all_goals obtain ⟨sat,vis⟩ := old
  case packTag k us pv o =>
    cases z <;> try contradiction
    obtain ⟨⟨pk,params⟩,oc⟩ := (Bool.and_eq_true_iff.mp cl).imp_left Bool.and_eq_true_iff.mp
    obtain ⟨en,ref,arm,ok⟩ := vis
    have r := rel.logRef (us := us) (pv := pv) (k := k) params pk ref.toLogRef
    exact ⟨⟨en,r.toDom,arm,(by obtain ⟨_,_,_,lt⟩ := sat; exact lt)⟩,en,r.toDomAt,arm,rel.owner (o := o) (g := g) oc ok⟩
  case packSlot k us pv j d o =>
    obtain ⟨⟨pk,params⟩,oc⟩ := (Bool.and_eq_true_iff.mp cl).imp_left Bool.and_eq_true_iff.mp
    obtain ⟨en,ref,slot,ok⟩ := vis
    have r := rel.logRef (us := us) (pv := pv) (k := k) params pk ref.toLogRef
    exact ⟨⟨en,r.toDom,slot⟩,en,r.toDomAt,slot,rel.owner (o := o) (g := g) oc ok⟩
  case ptr ty o l u =>
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    obtain ⟨tc,oc⟩ := Bool.and_eq_true_iff.mp pre
    cases o <;> cases z <;> try contradiction
    all_goals
      obtain ⟨b,stop,al,len,hb,own,first,last,le,sz,align,alg,size,rest⟩ := sat
      refine ⟨⟨b,stop,al,len,hb,?_,(rel.pos l left).trans first,(rel.pos u right).trans last,
        le,sz,(mapAlign ..).trans ((mapAlign ..).symm.trans align),alg,
        (mapSize ..).trans ((mapSize ..).symm.trans size),rest⟩,?_⟩
    · exact (rel.cell _ oc).trans own
    · trivial
    · rename_i r dep _ _
      change (match B.inst.evalPoolRef (B.pool r) with
        | some .static => b.isStatic = true | some (.var _) => True | none => False)
      rw [rel.ref (r := r) oc]; exact own
    obtain ⟨pid,stop',et,id,first',last',res,back⟩ := vis
    exact ⟨pid,stop',et,(rel.pool _ oc).trans id,(rel.pos _ left).trans first',
      (rel.pos _ right).trans last',(rel.elem (ty := ty) tc).trans res,back⟩
  case align c l al =>
    cases z <;> try contradiction
    obtain ⟨l',off,cell,pos,rest⟩ := sat
    obtain ⟨cc,lc⟩ := Bool.and_eq_true_iff.mp cl
    exact ⟨⟨l',off,(rel.cell c cc).trans cell,(rel.pos l lc).trans pos,rest⟩,trivial⟩
  case len | isOne | cut | idx | eqPos | ltPos =>
    cases z <;> try contradiction
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cl
    first
    | (obtain ⟨k,⟨b,f,l,rest⟩,cmp⟩ := sat
       exact ⟨⟨k,⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l,rest⟩,cmp⟩,trivial⟩)
    | (obtain ⟨b,f,l,rest⟩ := sat
       exact ⟨⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l,rest⟩,trivial⟩)
    | (obtain ⟨b,f,l⟩ := sat
       exact ⟨⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l⟩,trivial⟩)
    | (obtain ⟨b,n,f,l,lt⟩ := sat
       exact ⟨⟨b,n,(rel.pos _ left).trans f,(rel.pos _ right).trans l,lt⟩,trivial⟩)
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,vis⟩
  all_goals cases z <;> exact ⟨sat,vis⟩
end Agree

def Place.cap (a : Place) : CapTy PackPool → C
  | .mem ty c l u m => .mem (ty.mapPool a.pool) (a.cell c) (a.pos l) (a.pos u) m
  | .pad c l u m => .pad (a.cell c) (a.pos l) (a.pos u) m
  | .tagTok k j c l u off n m => .tagTok k j (a.cell c) (a.pos l) (a.pos u) off n m
  | .base c l u => .base (a.cell c) (a.pos l) (a.pos u)
  | .reclaim pr ty c l u m => .reclaim (a.pool pr) (ty.mapPool a.pool) (a.cell c) (a.pos l) (a.pos u) m
  | .packCap k ps pv => .packCap k (ps.map a.pool) (a.pack pv)
  | .atomic ty c l u sh => .atomic (ty.mapPool a.pool) (a.cell c) (a.pos l) (a.pos u) sh
  | c => c.mapPool a.pool

theorem storedCap (e : PackEntry) (c) : (stored e).cap c = c.mapPool e.ref := by cases c <;> rfl

theorem callerCap (i : Inst) (ps w) {c : CapTy PackPool} (pk : c.packable = true) :
    (armSub w).substCap (c.mapPool (armPool ps w)) = some ((caller i ps w).cap c) := by
  have pm (xs : List PoolRef) : xs.map (PoolRef.subst []) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,PoolRef.subst_nil,ih]
  have tm (ty : E) : ty.mapPool (PoolRef.subst []) = ty := by
    cases ty <;> first | rfl | (dsimp only [ElemTy.mapPool]; rw [pm])
  cases c <;> try cases pk
  all_goals dsimp only [CapTy.mapPool,CallSubst.substCap,CallSubst.substElem,armSub,ExistsWits.toCallSubst]
  all_goals try rw [tm]
  all_goals try rw [PoolRef.subst_nil]
  all_goals try rw [pm]
  all_goals try rw [MemPerm.subst_nil]
  all_goals try rw [ReadPerm.subst_nil]
  all_goals try rw [substShare_nil]
  all_goals try rfl
  rename_i ty _ _ _ _
  cases ty <;> first | rfl | (dsimp only [AtomicTy.mapPool]; rw [pm]; rfl)

theorem ArmTypes.capList (inv : ArmTypes ps arm wits deps vals zeros caps)
    (ok : validArm env pd arm = true) (i : Inst) : caps = arm.hiddenCaps.map (caller i ps wits).cap := by
  have run := inv.hidden
  have pack := (armFacts ok).2.2
  generalize arm.hiddenCaps = cs at pack run ⊢
  clear inv
  induction cs generalizing caps with
  | nil => cases run; rfl
  | cons c cs ih =>
    rw [mapM_cons] at run
    obtain ⟨_,first,rest⟩ := option_bind_some run
    obtain ⟨_,more,eq⟩ := option_bind_some rest
    cases eq
    cases (callerCap i ps wits (pack c (.head _))).symm.trans first
    rw [List.map_cons,ih (fun _ m => pack _ (.tail _ m)) more]

namespace Agree
variable {Γ : NomScope} {n : Nat} {A B : Place} (rel : Agree Γ n A B)
  {ty : ElemTy PackPool} {c : Nat} {range : ByteRange} {et : ElemTy Nat}
include rel

theorem rangeEq (cl : Closed Γ c lo hi = true) :
    B.inst.byteRange (B.cell c) (B.pos lo) (B.pos hi) =
      A.inst.byteRange (A.cell c) (A.pos lo) (A.pos hi) := by
  obtain ⟨cc,ends⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
  rw [Inst.byteRange,Inst.byteRange,rel.cell _ cc,rel.pos _ left,rel.pos _ right]

theorem span (tc : (ty.mapPool (armRef n)).closedIn Γ = true) (cl : Closed Γ c lo hi = true)
    (sp : Span p h.raw A.inst (ty.mapPool A.pool) (A.cell c) (A.pos lo) (A.pos hi) range et) :
    Span p h.raw B.inst (ty.mapPool B.pool) (B.cell c) (B.pos lo) (B.pos hi) range et :=
  ⟨(rel.rangeEq cl).trans sp.1,(rel.elem tc).trans sp.2.1,sp.2.2⟩

omit rel in
private theorem readEq {m : ReadPerm} (empty : Γ.shares = []) (cl : m.closedIn Γ = true)
    (a b : Inst) : b.readMode m = a.readMode m := by
  cases m with
  | imm => rfl
  | share s =>
    have st : InstStable {} b a :=
      by
        constructor
        · intro sort k mem; cases sort <;> cases mem
        · intro k mem; cases mem
        · intro k mem; cases mem
    change s.varsIn Γ.shares = true at cl
    rw [empty] at cl
    rw [Inst.readMode,st.evalShare (e := s) cl]; rfl

omit rel in
private theorem modeEq {m : MemPerm} (empty : Γ.shares = []) (cl : m.closedIn Γ = true)
    (a b : Inst) : b.flatMode m = a.flatMode m := by
  cases m with
  | uninit => rfl
  | read r => exact readEq (m := r) empty cl a b

private theorem memory {m : MemPerm} (empty : Γ.shares = [])
    (tc : (ty.mapPool (armRef n)).closedIn Γ = true)
    (cl : Closed Γ c lo hi = true) (mc : m.closedIn Γ = true)
    (old : Resource p g h tid frame cur A.inst (A.cap (.mem ty c lo hi m)) w) :
    Resource p g h tid frame cur B.inst (B.cap (.mem ty c lo hi m)) w := by
  have br := rel.rangeEq cl
  have cp := (ElemTy.isCopy_mapPool B.pool p.schema p.packs ty).trans
    (ElemTy.isCopy_mapPool A.pool p.schema p.packs ty).symm
  dsimp only [Place.cap] at old ⊢
  cases old with
  | flat den sat _ _ =>
    cases m with
    | read => cases sat
    | uninit =>
      obtain ⟨r,et,sp⟩ := sat
      refine .flat ?_ ⟨r,et,rel.span tc cl sp⟩ trivial trivial
      cases ty <;> dsimp only [ElemTy.mapPool,denoteFlatCap,ByteRange.flatWorld,Inst.flatMode] at den ⊢
      all_goals rw [br]; exact den
  | copy sp copy read els =>
    refine .copy (rel.span tc cl sp) (cp.trans copy) ?_ els
    rw [ByteRange.readWorld,readEq empty mc A.inst B.inst]; exact read
  | own sp lin els op => exact .own (rel.span tc cl sp) (cp.trans lin) els op

private theorem reclaim {m : MemPerm} {pr : PackPool} (empty : Γ.shares = [])
    (pc : Γ.closedPoolRef (armRef n pr) = true) (tc : (ty.mapPool (armRef n)).closedIn Γ = true)
    (cl : Closed Γ c lo hi = true) (mc : m.closedIn Γ = true)
    (old : Resource p g h tid frame cur A.inst (A.cap (.reclaim pr ty c lo hi m)) w) :
    Resource p g h tid frame cur B.inst (B.cap (.reclaim pr ty c lo hi m)) w := by
  have br := rel.rangeEq cl
  have cp := (ElemTy.isCopy_mapPool B.pool p.schema p.packs ty).trans
    (ElemTy.isCopy_mapPool A.pool p.schema p.packs ty).symm
  have id := rel.pool _ pc
  have denEq : denoteFlatCap p.wordWidth B.inst tid frame (B.cap (.reclaim pr ty c lo hi m)) =
      denoteFlatCap p.wordWidth A.inst tid frame (A.cap (.reclaim pr ty c lo hi m)) := by
    dsimp only [Place.cap,denoteFlatCap]
    rw [br,id,modeEq empty mc A.inst B.inst]
  dsimp only [Place.cap] at old ⊢ denEq
  cases old with
  | flat den sat link nr =>
    obtain ⟨⟨pid,ev⟩,r,get,live⟩ := sat
    obtain ⟨k,pe,et,r',hp,look,res,eq,rest⟩ := link
    refine .flat (denEq.trans den) ⟨⟨pid,(rel.ref pc).trans ev⟩,r,br.trans get,live⟩
      ⟨k,pe,et,r',id.trans hp,look,(rel.elem tc).trans res,br.trans eq,?_⟩ ?_
    · cases eq : pe.mode <;> rw [eq] at rest <;> cases m <;> try exact rest
      all_goals cases ty <;> first | exact rest | contradiction | (obtain ⟨bad,_⟩ := rest; cases bad)
    · cases m <;> exact nr
  | reclaimCopy den key get mode sp copy els rv disj =>
    exact .reclaimCopy (denEq.trans den) (id.trans key) get mode
      (rel.span tc cl sp) (cp.trans copy) els rv disj
  | reclaimOwn den key get mode sp lin rr rv wv =>
    exact .reclaimOwn (denEq.trans den) (id.trans key) get mode
      (rel.span tc cl sp) (cp.trans lin) rr rv wv

omit rel in
private theorem shareEq {s : ShareExpr} (empty : Γ.shares = []) (cl : s.varsIn Γ.shares = true)
    (a b : Inst) : b.evalShare s = a.evalShare s := by
  have st : InstStable {} b a := by
    constructor
    · intro sort k mem; cases sort <;> cases mem
    · intro k mem; cases mem
    · intro k mem; cases mem
  rw [empty] at cl
  exact st.evalShare cl

theorem cap {u : CapTy PackPool} (empty : Γ.shares = []) (pk : u.packable = true)
    (cl : (u.mapPool (armRef n)).closedIn Γ = true)
    (old : Resource p g h tid frame cur A.inst (A.cap u) w) :
    Resource p g h tid frame cur B.inst (B.cap u) w := by
  cases u <;> try cases pk
  case mem =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨tc,rc⟩ := Bool.and_eq_true_iff.mp cl
    exact rel.memory empty tc rc mc old
  case reclaim =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨cl,rc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨pc,tc⟩ := Bool.and_eq_true_iff.mp cl
    exact rel.reclaim empty pc tc rc mc old
  case packCap =>
    obtain ⟨vc,pc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | flat den => cases den
    | packCap ref sat lin inner own => exact .packCap (rel.logRef pc vc ref) sat lin inner own
  case pad =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | flat den sat =>
      obtain ⟨r,get,live⟩ := sat
      refine .flat ?_ ⟨r,(rel.rangeEq cl).trans get,live⟩ trivial trivial
      dsimp only [Place.cap,denoteFlatCap,ByteRange.flatWorld] at den ⊢
      rw [rel.rangeEq cl,modeEq empty mc A.inst B.inst]; exact den
  case tagTok =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | flat den sat =>
      obtain ⟨r,u,b,get,live⟩ := sat
      refine .flat ?_ ⟨r,u,b,(rel.rangeEq cl).trans get,live⟩ trivial trivial
      dsimp only [Place.cap,denoteFlatCap] at den ⊢
      rw [rel.rangeEq cl,modeEq empty mc A.inst B.inst]; exact den
  case base c l u =>
    cases old with
    | flat den sat =>
      obtain ⟨r,b,get,live⟩ := sat
      refine .flat ?_ ⟨r,b,(rel.rangeEq cl).trans get,live⟩ trivial trivial
      dsimp only [Place.cap,denoteFlatCap]
      rw [rel.cell c (Bool.and_eq_true_iff.mp cl).1]; exact den
  case poolCap r m mode =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | flat den sat link =>
      obtain ⟨pid,get,rest⟩ := link
      refine .flat ?_ (fun eq => sat ((rel.ref cl).symm.trans eq)) ⟨pid,(rel.pool r cl).trans get,rest⟩ trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap] at den ⊢
      rw [rel.pool r cl,readEq empty mc A.inst B.inst]; exact den
  case poolDead r =>
    cases old with
    | flat den sat link =>
      obtain ⟨pid,pe,get,rest⟩ := link
      obtain ⟨val,ev⟩ := sat
      refine .flat ?_ ⟨val,(rel.ref cl).trans ev⟩ ⟨pid,pe,(rel.pool r cl).trans get,rest⟩ trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap]
      rw [rel.pool r cl]; exact den
  case «opaque» =>
    cases old with
    | flat den =>
      refine .flat ?_ trivial trivial trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap]
      rw [shareEq empty cl A.inst B.inst]; exact den
  case atomic ty c l u sh =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨tc,rc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | flat den sat link =>
      obtain ⟨r,bs,get,rest⟩ := sat
      obtain ⟨k,a,r',look,eq,loc,off,width,shape⟩ := link
      have br := rel.rangeEq rc
      cases ty <;> refine .flat ?_ ⟨r,bs,br.trans get,rest⟩
        ⟨k,a,r',look,br.trans eq,loc,off,width,?_⟩ trivial
      all_goals try exact shape
      all_goals try
        dsimp only [Place.cap,AtomicTy.mapPool,denoteFlatCap,AtomicTy.byteWidth] at den ⊢
        rw [br,shareEq empty mc A.inst B.inst]; exact den
      obtain ⟨qs,run,ok⟩ := shape
      exact ⟨qs,(rel.pools tc).trans run,ok⟩
  case effect e =>
    cases e <;> cases old <;> first | contradiction | exact .flat (by assumption) trivial trivial trivial
  case feat =>
    cases old with
    | flat den => exact .flat den trivial trivial trivial

theorem capList {us : List (CapTy PackPool)} (empty : Γ.shares = [])
    (valid : ∀ u ∈ us, u.packable = true ∧ (u.mapPool (armRef n)).closedIn Γ = true)
    (old : Resources p g h tid frame cur A.inst (us.map A.cap) w) :
    Resources p g h tid frame cur B.inst (us.map B.cap) w := by
  induction us generalizing w with
  | nil => cases old; exact .nil
  | cons u us ih =>
    cases old with
    | cons hd tl op =>
      have ok := valid u (.head _)
      exact .cons (rel.cap empty ok.1 ok.2 hd) (ih (fun u m => valid u (.tail _ m)) tl) op
end Agree

def scope (a : PackArm) : NomScope :=
  { noms := {cell := a.existsQuant.cells, pool := 0 :: a.existsQuant.pools.map (·+2), pack := a.existsQuant.packs, handle := [], brand := [], stack := []}, pos := a.existsQuant.pos }

theorem armClosed (ok : validArm env pd arm = true) :
    (∀ v ∈ arm.valTypes ++ arm.zeroValWits, v.isDep = false ∧
      (v.mapPool (armRef pd.poolArity)).closedIn (scope arm) = true) ∧
    ∀ c ∈ arm.hiddenCaps, c.packable = true ∧
      (c.mapPool (armRef pd.poolArity)).closedIn (scope arm) = true := by
  have pk := (armFacts ok).2.2
  unfold validArm at ok
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,ext,run⟩ := option_bind_some run
  obtain ⟨_,vg,run⟩ := option_bind_some run
  obtain ⟨_,cg,_⟩ := option_bind_some run
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,eq⟩ := option_bind_some ext
  cases eq
  have empty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (guarded gd)).1).1).1).1
  have he := List.isEmpty_iff.mp empty
  have v := guarded vg
  have c := guarded cg
  dsimp only [NomQuant.toNomSet,NomMap.zipWith] at v c
  have app (xs : List Nat) : List.append xs [] = xs := List.append_nil xs

  constructor
  · intro u m
    obtain ⟨dep,ok⟩ := Bool.and_eq_true_iff.mp (allTrue.mp v u m)
    simp only [app,he,List.append_nil] at ok
    exact ⟨Bool.not_eq_true' _ |>.mp dep,(Bool.and_eq_true_iff.mp ok).1⟩
  intro u m
  have ok := allTrue.mp c u m
  simp only [app,he,List.append_nil] at ok
  exact ⟨pk u m,(Bool.and_eq_true_iff.mp ok).1⟩

theorem localId (e : PackEntry) (j : Nat) :
    e.armInst.poolId (e.ref (.local j)) = e.witnessInst.noms.pool.find? j := by
  rw [PackEntry.ref,Inst.poolId_var]
  have skip (xs : List (Nat × Nat)) (m : SortedMap Nat Nat) :
      (xs.foldl (fun u x => u.insert (2*x.2) x.1) m).find? (2*j+1) = m.find? (2*j+1) := by
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,SortedMap.find?_insert_ne _ _ (Ne.symm (evenOdd _ _))]
  unfold Inst.evalNom PackEntry.armInst
  dsimp only [NomMap.get]
  rw [skip]
  let M := e.witnessInst.noms.pool
  have step (xs : List (Nat × Nat)) (m : SortedMap Nat Nat) (sub : ∀ x ∈ xs, x ∈ M.entries)
      (base : m.find? (2*j+1) = M.find? j ∨ ∃ v, (j,v) ∈ xs) :
      (xs.foldl (fun u x => u.insert (2*x.1+1) x.2) m).find? (2*j+1) = M.find? j := by
    induction xs generalizing m with
    | nil => rcases base with eq|⟨_,bad⟩; exact eq; cases bad
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih _ (fun y mem => sub y (.tail _ mem))
      by_cases eq : j = x.1
      · left; rw [eq,SortedMap.find?_insert_same]
        exact ((SortedMap.find?_eq_some_iff_mem ..).mpr (sub x (.head _))).symm
      have ne : 2*j+1 ≠ 2*x.1+1 := fun h =>
        eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj h))
      rw [SortedMap.find?_insert_ne _ _ ne]
      rcases base with b|⟨v,mem⟩
      · exact .inl b
      rcases List.mem_cons.mp mem with e|m
      · cases e; exact False.elim (eq rfl)
      exact .inr ⟨v,m⟩
  apply step M.entries .empty (fun _ m => m)
  cases eq : M.find? j with
  | none => exact .inl rfl
  | some v => exact .inr ⟨v,(SortedMap.find?_eq_some_iff_mem ..).mp eq⟩

def capture (f : Nat → Option Nat) : List Nat → SortedMap Nat Nat
  | [] => .empty
  | k::ks => match f k with
    | none => (capture f ks).erase k
    | some v => (capture f ks).insert k v

theorem captured (f : Nat → Option Nat) {ks : List Nat} (mem : k ∈ ks) :
    (capture f ks).find? k = f k := by
  induction ks with
  | nil => cases mem
  | cons j js ih =>
    rw [capture]
    rcases List.mem_cons.mp mem with rfl|inJs
    · cases f k with
      | none => exact SortedMap.find?_erase_same _ _
      | some v => exact SortedMap.find?_insert_same _ _ _
    by_cases eq : k = j
    · subst j
      cases f k with
      | none => exact SortedMap.find?_erase_same _ _
      | some v => exact SortedMap.find?_insert_same _ _ _
    cases f j with
    | none => exact (SortedMap.find?_erase_ne _ eq).trans (ih inJs)
    | some v => exact (SortedMap.find?_insert_ne _ _ eq).trans (ih inJs)

def witnessInst (A : Place) (q : NomQuant) : Inst :=
  { noms := { ({} : Inst).noms with
      cell := capture (fun c => A.inst.evalNom .cell (A.cell c)) q.cells
      pool := capture (fun j => A.inst.poolId (A.pool (.local j))) q.pools
      pack := capture (fun j => A.inst.evalNom .pack (A.pack j)) q.packs }
    pos := capture (fun j => A.inst.evalPos (A.pos (.var j))) q.pos }

theorem paramBound {a : PackArm} {n} (cl : (scope a).closedPoolRef (armRef n (.param k)) = true) :
    k < n := by
  by_cases b : k < n
  · exact b
  rw [armRef,ite_eq_right b] at cl
  have mem : 1 ∈ 0 :: a.existsQuant.pools.map (·+2) := containsNat.mp cl
  rcases List.mem_cons.mp mem with bad|tail
  · cases bad
  obtain ⟨_,_,bad⟩ := mem_map_elim tail
  cases bad

theorem callerShift (i : Inst) (w : ExistsWits) (l : PosExpr) :
    i.evalPos (l.substPos w.pos) =
      (i.evalPos ((PosExpr.var l.baseVar).substPos w.pos)).map (· + l.delta) := by
  unfold PosExpr.substPos
  change _ = (i.evalPos (match w.pos.lookup l.baseVar with
    | none => .var l.baseVar | some t => t.shift 0)).map _
  cases w.pos.lookup l.baseVar with
  | none =>
    change i.evalPos l = (i.evalPos (.var l.baseVar)).map (· + l.delta)
    unfold Inst.evalPos
    cases l with
    | var n | offset n =>
      dsimp only [PosExpr.baseVar,PosExpr.delta]
      cases i.pos.find? n <;> rfl
  | some t => exact i.evalPos_shift t _

theorem captureAgree (i : Inst) (len : ps.length = pd.poolArity)
    (ids : ps.mapM i.poolId = some e.pools)
    (wi : e.witnessInst = witnessInst (caller i ps wits) arm.existsQuant) :
    Agree (scope arm) pd.poolArity (caller i ps wits) (stored e) := by
  constructor
  · intro c mem
    change e.witnessInst.noms.cell.find? c = _
    rw [wi]; exact captured _ (containsNat.mp mem)
  · intro l mem
    change (match e.witnessInst.pos.find? l.baseVar with
      | none => none | some v => some (v + l.delta)) = i.evalPos (l.substPos wits.pos)
    rw [wi,callerShift i wits l]
    dsimp only [witnessInst]
    have m : l.baseVar ∈ arm.existsQuant.pos := containsNat.mp mem
    rw [captured _ m]
    change (match i.evalPos ((PosExpr.var l.baseVar).substPos wits.pos) with | none => none | some v => some (v + l.delta)) = _
    cases i.evalPos ((PosExpr.var l.baseVar).substPos wits.pos) <;> rfl
  · intro k mem
    change e.witnessInst.noms.pack.find? k = _
    rw [wi]; exact captured _ (containsNat.mp mem)
  intro r cl
  change e.armInst.poolId (e.ref r) = i.poolId (armPool ps wits r)
  cases r with
  | static => rfl
  | param j =>
    have hj : j < ps.length := len.symm ▸ paramBound cl
    obtain ⟨_,atJ,hit⟩ := (mapM_inv ids).2 _ _ (List.getElem?_eq_getElem hj)
    rw [paramId,atJ,armPool,PackPool.inst,listGet_eq,List.getElem?_eq_getElem hj]
    exact hit.symm
  | «local» u =>
    have mem : u+2 ∈ 0 :: arm.existsQuant.pools.map (·+2) := containsNat.mp cl
    rcases List.mem_cons.mp mem with bad|tail
    · cases bad
    obtain ⟨v,hv,eq⟩ := mem_map_elim tail
    cases Nat.add_right_cancel eq
    rw [localId,wi]; exact captured _ hv

theorem entryValue (own : OwnedEntry p h g.pools g.atoms g.log cur e)
    (sat : ConcEntrySat p h.raw g.pools g.log e pd arm) {v z}
    (get : listGet arm.valTypes j = some v) (slot : listGet e.slotVals j = some z) :
    GoodVal p g h e.armInst cur cur (v.mapPool e.ref) z := by
  obtain ⟨past,ext,pl,_⟩ := sat.payload
  refine ⟨?_,owned_values own sat get slot⟩
  rw [listGet_eq] at get slot
  exact (payload_at pl slot (by rw [List.getElem?_map,get]; rfl)).mono_log ext

def NicheValue (null : Bool) (z : RawVal) : Prop :=
  if null then ∃ l off, z = .ptr l off else ∃ n : UInt64, z = .word n ∧ n.toNat ≠ 0

private theorem nicheValue {null fuel v z} (idx : index p = some env)
    (has : slotHasNiche env.packIndex null fuel v = true)
    (good : GoodVal p g h e.armInst cur cur (v.mapPool e.ref) z) : NicheValue null z := by
  induction fuel generalizing e v with
  | zero | succ fuel ih =>
    cases v <;> try cases has
    case nz =>
      cases null <;> try cases has
      cases z <;> first | exact ⟨_,rfl,good.1.1⟩ | exact False.elim good.1
    case ptr.refl =>
      cases z <;> first | exact ⟨_,_,rfl⟩ | exact False.elim good.1
    case closure.refl =>
      cases z <;> first | exact ⟨_,_,rfl⟩ | exact False.elim good.1
    all_goals
      rename_i k ps pv j d o
      cases d <;> cases o <;> try cases has
      obtain ⟨en,ref,slot,own⟩ := good.2
      have id := ref.toLogRef
      obtain ⟨_,_,_,pid,_⟩ := id
      obtain ⟨pd,a,sat,_⟩ := OwnedEntry.unfold own
      have get := sat.decl
      rw [pid] at get
      rw [slotHasNiche,index_packs idx,get] at has
      dsimp only [Option.any] at has
      cases hd : pd.disc <;> rw [hd] at has <;> try cases has
      cases ha : pd.arms with
      | nil => rw [ha] at has; cases has
      | cons b bs =>
        cases bs with
        | cons => rw [ha] at has; cases has
        | nil =>
          rw [ha] at has
          have arm := sat.arm
          rw [ha] at arm
          have ab := List.mem_singleton.mp (List.mem_of_getElem? ((listGet_eq ..).symm.trans arm))
          subst b
          dsimp only at has
          cases hv : listGet a.valTypes j with
          | none => rw [hv] at has; cases has
          | some v =>
            rw [hv] at has
            exact ih has (entryValue own sat hv slot)

def PayloadValues (p : Prog) (g : ConcGhost) (h : ViewHeap) (cur : View) (e : PackEntry)
    (arm : PackArm) : Prop :=
  ∀ (j : Nat) v z, arm.valTypes[j]? = some v → e.slotVals[j]? = some z →
    GoodVal p g h e.armInst cur cur (v.mapPool e.ref) z

theorem entryDisc (idx : index p = some env) (shape : packShape env pd = true)
    (sel : listGet pd.arms e.armIdx = some arm) (len : e.slotVals.length = pd.slotCount)
    (pad : ∀ j, arm.valTypes.length ≤ j → j < pd.slotCount → e.slotVals[j]? = some (.word 0))
    (vals : PayloadValues p g h cur e arm) : e.discOk pd.disc ∧ e.armIdx < p.wordWidth.maxAddr := by
  have two {a b null j} (arms : pd.arms = [a,b])
      (ok : (decide (a.valTypes.length ≤ j) && b.valTypes.length == pd.slotCount &&
        (listGet b.valTypes j).any (slotHasNiche env.packIndex null env.packs.length)) = true) :
      ((e.armIdx = 0 ∧ listGet e.slotVals j = some (.word 0)) ∨
       (e.armIdx = 1 ∧ ∃ z, listGet e.slotVals j = some z ∧ NicheValue null z)) ∧
        e.armIdx < p.wordWidth.maxAddr := by
    obtain ⟨le,niche⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨la,lb⟩ := Bool.and_eq_true_iff.mp le
    rw [listGet_eq] at niche
    cases hv : b.valTypes[j]? with
    | none => rw [hv] at niche; cases niche
    | some v =>
      rw [hv] at niche
      have bound : j < pd.slotCount := by
        rw [← Nat.beq_eq.mp lb]; exact (List.getElem?_eq_some_iff.mp hv).elim fun h _ => h
      rw [arms] at sel
      cases ha : e.armIdx with
      | zero =>
        rw [ha] at sel; cases sel
        exact ⟨.inl ⟨rfl,(listGet_eq ..).trans (pad j (of_decide_eq_true la) bound)⟩,by cases p.wordWidth <;> decide⟩
      | succ i =>
        rw [ha] at sel
        cases i with
        | succ => cases sel
        | zero =>
          cases sel
          have gz := List.getElem?_eq_getElem (show j < e.slotVals.length from len.symm ▸ bound)
          exact ⟨.inr ⟨rfl,_,(listGet_eq ..).trans gz,nicheValue idx niche (vals j _ _ hv gz)⟩,by cases p.wordWidth <;> decide⟩
  unfold packShape at shape
  cases hd : pd.disc <;> rw [hd] at shape
  case unit =>
    cases ha : pd.arms with
    | nil => rw [ha] at shape; cases shape
    | cons a xs =>
      rw [ha] at sel shape
      cases xs <;> try cases shape
      cases eq : e.armIdx <;> rw [eq] at sel
      · exact ⟨eq,by cases p.wordWidth <;> decide⟩
      cases sel
  case tag =>
    rw [listGet_eq] at sel
    have lt : e.armIdx < pd.arms.length := (List.getElem?_eq_some_iff.mp sel).elim fun h _ => h
    refine ⟨trivial,Nat.lt_trans lt ?_⟩
    cases ha : pd.arms with
    | nil => rw [ha] at shape; cases shape
    | cons a xs =>
      rw [ha] at shape
      rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]
      cases xs <;> first | cases shape | exact of_decide_eq_true shape
  all_goals
    cases ha : pd.arms with
    | nil => rw [ha] at shape; cases shape
    | cons a xs =>
      rw [ha] at shape
      cases xs with
      | nil => cases shape
      | cons b xs =>
        cases xs <;> try cases shape
        obtain ⟨r|⟨eq,z,get,ok⟩,lt⟩ := two ha shape
        · exact ⟨.inl r,lt⟩
        first
        | (obtain ⟨l,o,rfl⟩ := ok; exact ⟨.inr ⟨eq,l,o,get⟩,lt⟩)
        | (obtain ⟨n,rfl,nz⟩ := ok; exact ⟨.inr ⟨eq,n,get,nz⟩,lt⟩)

theorem consumeResources {cs} (run : x.consume cs caps = some y)
    (old : Resources p g h tid frame cur i (x.liveCaps.map Prod.snd) w) :
    ∃ b rest, Resources p g h tid frame cur i caps b ∧
      Resources p g h tid frame cur i (y.liveCaps.map Prod.snd) rest ∧ PCM.op b rest = some w := by
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps run
  have split := CapListVis_perm (projectCaps perm) old
  have snd : (cs.zip caps).map Prod.snd = caps := by
    clear run perm split
    induction caps generalizing cs with
    | nil => cases cs <;> first | rfl | cases len
    | cons c caps ih =>
      cases cs with
      | nil => cases len
      | cons k ks => rw [List.zip_cons_cons,List.map_cons,ih (Nat.succ.inj len)]
  rw [List.map_append,snd] at split
  clear run len snd perm old
  induction caps generalizing w with
  | nil => exact ⟨.empty,_,.nil,split,PCM.op_unit_left _⟩
  | cons c cs ih =>
    cases split with
    | cons hd tl op =>
      obtain ⟨b,r,hb,hr,join⟩ := ih tl
      obtain ⟨z,eq,out⟩ := PCM.op_assoc_left join op
      exact ⟨z,r,.cons hd hb eq,hr,out⟩

private theorem current {v : ValTy PackPool} {z} (nd : v.isDep = false)
    (old : GoodVal p g h i cur eff ((caller i ps wits).val v) z) :
    GoodVal p g h i cur cur ((caller i ps wits).val v) z := by
  refine ⟨old.1,?_⟩
  have vis := old.2
  cases v <;> try exact vis
  case ptr =>
    rename_i ty o l u
    cases o <;> try exact vis
    rename_i pr d
    cases d <;> try cases nd
    cases z <;> exact vis
  case packSlot =>
    rename_i _ _ _ _ d _
    cases d <;> first | exact vis | cases nd
  all_goals cases z <;> exact vis

private theorem zeroArg {v : ValTy PackPool} (zero : v.isZeroSlot = true) {z}
    (sat : ConcValSat p h.raw g.pools g.log i ((caller i ps wits).val v) z) :
    GoodVal p g h i cur cur ((caller i ps wits).val v) .zeroSlot := by
  cases v <;> try cases zero
  all_goals cases z <;> first | exact ⟨sat,trivial⟩ | exact False.elim sat

private theorem atMember {α} {a : α} {xs : List α} (m : a ∈ xs) :
    ∃ j : Nat, xs[j]? = some a := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨j,get⟩ := ih; exact ⟨j+1,get⟩

theorem packedArgs {xs : List RawVal}
    (ctx : Context p types env ft g s t a w) (ok : validArm env pd arm = true)
    (inv : ArmTypes ps arm wits [] vals zeros caps)
    (args : a.ctx.args vs vals = true) (zw : a.ctx.args zs zeros = true)
    (run : vs.mapM t.regs.find? = some xs)
    (rel : Agree (scope arm) pd.poolArity (caller a.inst ps wits) (stored e))
    (eq : e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0)) :
    PayloadValues p g s.heap t.curView e arm ∧
      ∀ v ∈ arm.zeroValWits, ConcValSat p s.heap.raw g.pools g.log e.armInst (v.mapPool e.ref) .zeroSlot := by
  obtain ⟨_,r,len,good⟩ := arguments ctx args
  cases r.symm.trans run
  constructor
  · intro j v z gv gz
    obtain ⟨ty,atTy,dep⟩ := inv.value j v gv
    change depVal false _ = some ty at dep
    rw [depFalse] at dep; cases dep
    have lt : j < _ := (List.getElem?_eq_some_iff.mp atTy).elim fun h _ => h
    rw [eq,List.getElem?_append_left (by rw [len]; exact lt)] at gz
    obtain ⟨_,_,sat,vis⟩ := good _ _ _ atTy gz
    obtain ⟨nd,cl⟩ := (armClosed ok).1 v (List.mem_append_left _ (List.mem_of_getElem? gv))
    rw [← storedVal]
    apply rel.val rfl cl
    apply current nd
    rw [callerVal]; exact ⟨sat,vis⟩
  intro v mem
  obtain ⟨j,get⟩ := atMember mem
  rw [inv.zero] at zw
  obtain ⟨r,_,vr⟩ := argAt (j := j) (v := armValue ps wits v) zw (by rw [List.getElem?_map,get]; rfl)
  obtain ⟨z,_,sat,_⟩ := ctx.act.regsSat _ _ vr
  rw [← callerVal a.inst ps wits v] at sat
  have val := zeroArg (cur := t.curView) (h := s.heap) (g := g) ((armFacts ok).2.1 v mem) sat
  have out := rel.val rfl ((armClosed ok).1 v (List.mem_append_right _ mem)).2 val
  rw [← storedVal]; exact out.1

private theorem passGuard {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  rw [ok]; rfl

theorem movesExist (len : ds.length = vs.length)
    (read : ∀ r ∈ vs, ∃ z, t.regs.find? r = some z) :
    ∃ u, t.moves ds vs = some u := by
  have regs (rs : RegEnv) : ∃ out, (ds.zip vs).foldlM (fun env (d,r) => do
      return env.insert d (← t.regs.find? r)) rs = some out := by
    induction vs generalizing ds rs with
    | nil => cases ds <;> exact ⟨_,rfl⟩
    | cons r vs ih =>
      cases ds with
      | nil => cases len
      | cons d ds =>
        obtain ⟨z,get⟩ := read r (.head _)
        obtain ⟨out,run⟩ := ih (Nat.succ.inj len) (fun _ m => read _ (.tail _ m)) (rs.insert d z)
        refine ⟨out,?_⟩
        rw [List.zip_cons_cons,List.foldlM_cons]
        apply via (v := rs.insert d z)
        · apply via get; rfl
        exact run
  obtain ⟨out,run⟩ := regs t.regs
  refine ⟨{t with regs := out, deps := (ds.zip vs).foldl (fun a (d,r) => a.set d (t.deps.get r) (t.deps.get_le r)) t.deps},?_⟩
  unfold ThreadState.moves
  apply via (passGuard (b := ds.length == vs.length) (Nat.beq_eq.mpr len))
  apply via run
  rfl

theorem buildEntry {xs : List RawVal}
    (idx : index p = some env) (shape : packShape env pd = true)
    (get : p.packs.lookup? e.pid = some pd) (sel : listGet pd.arms e.armIdx = some arm)
    (len : xs.length = arm.valTypes.length) (bound : arm.valTypes.length ≤ pd.slotCount)
    (arity : e.pools.length = pd.poolArity)
    (eq : e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0))
    (vals : PayloadValues p g h cur e arm)
    (zw : ∀ v ∈ arm.zeroValWits, ConcValSat p h.raw g.pools g.log e.armInst (v.mapPool e.ref) .zeroSlot)
    (inner : Resources p g h tid frame cur e.armInst (e.caps arm) e.innerWorld) :
    ConcEntrySat p h.raw g.pools g.log e pd arm ∧
    OwnedEntry p h g.pools g.atoms g.log cur e ∧ e.armIdx < p.wordWidth.maxAddr := by
  have count : e.slotVals.length = pd.slotCount := by
    rw [eq,List.length_append,List.length_replicate,len,Nat.add_sub_of_le bound]
  have pad (j) (le : arm.valTypes.length ≤ j) (lt : j < pd.slotCount) :
      e.slotVals[j]? = some (.word 0) := by
    rw [eq,List.getElem?_append_right (len.symm ▸ le),List.getElem?_replicate]
    rw [ite_eq_left (by rw [len]; exact Nat.sub_lt_sub_right le lt)]
  obtain ⟨disc,lt⟩ := entryDisc idx shape sel count pad vals
  have cart (cp : pd.isCopy = true) : e.innerWorld = .empty := by
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)
    have nil := List.isEmpty_iff.mp (allTrue.mp cp arm mem)
    unfold PackEntry.caps at inner
    rw [nil,List.map_nil] at inner
    generalize e.innerWorld = u at inner ⊢
    cases inner; rfl
  have sat : ConcEntrySat p h.raw g.pools g.log e pd arm := by
    refine ⟨⟨get,arity,sel,count,disc,cart⟩,g.log,packLogExt_refl _,?_,zw⟩
    rw [eq]
    apply buildPayload (g := g) (h := h) (by rw [List.length_map]; exact len)
    intro j v z atV atZ
    rw [List.getElem?_map] at atV
    cases gv : arm.valTypes[j]? <;> rw [gv] at atV <;> cases atV
    exact (vals j _ _ gv (by rw [eq,List.getElem?_append_left
      ((List.getElem?_eq_some_iff.mp atZ).elim fun h _ => h)]; exact atZ)).1
  refine ⟨sat,ownPayload sat ?_,lt⟩
  intro j v z gv gz
  rw [listGet_eq] at gv gz
  exact (vals _ _ _ gv gz).2

def recordEntry (g : ConcGhost) (e : PackEntry) := {g with log := g.log ++ [e]}

/-! ## Read-only projection of a frozen arm -/
namespace Phi
variable {pid inner : Nat} {pool : PoolRef} {v : View} {et : ElemTy Nat} {b : ByteRange}
  {pools : PoolTable} {atoms : AtomicTable} {global : WorldPerm}

theorem hidden {cs : List C} {c : C} (mem : c ∈ cs)
    (all : Resources p g h tid frame v i cs w) :
    ∃ x, Resource p g h tid frame v i c x ∧ Factor x w := by
  induction cs generalizing w with
  | nil => cases mem
  | cons d cs ih =>
    cases all with
    | cons hd tl op =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨_,hd,_,op⟩
      obtain ⟨x,ok,fac⟩ := ih m tl
      exact ⟨_,ok,fac.trans ⟨_,(PCM.op_comm ..).trans op⟩⟩

theorem frozenHidden (fr : FrozenPack p h g.pools g.atoms g.log v pid e)
    (sat : ConcEntrySat p h.raw g.pools g.log e pd arm)
    {c : CapTy PackPool} (mem : c ∈ arm.hiddenCaps) :
    ∃ x, Resource p g h 0 0 v e.armInst (c.mapPool e.ref) x ∧
      FrozenWorld g.pools pid x ∧ WorldVisible h x v := by
  obtain ⟨_,_,other,cs⟩ := fr.decl
  cases other.decl.symm.trans sat.decl
  cases other.arm.symm.trans sat.arm
  obtain ⟨x,ok,fac⟩ := hidden (mem_map_of_mem (CapTy.mapPool e.ref) mem) cs
  exact ⟨x,ok,frozenFactor fac fr.frozen,worldFactor fac fr.visible⟩

theorem readMode {q m} (eq : i.readMode m = some q) : q.isReadable = true := by
  cases m with
  | imm => cases eq; rfl
  | share u =>
    rw [Inst.readMode] at eq
    cases z : i.evalShare u <;> rw [z] at eq <;> cases eq; rfl

private theorem keepRead {a b c : Perm} (op : PCM.op a b = some c)
    (rd : a.isReadable = true) : c.isReadable = true := by
  cases a <;> try cases rd
  case share d =>
    cases b with
    | empty => cases op; rfl
    | share q =>
      change (d.add? q).map Perm.share = some c at op
      cases z : d.add? q <;> rw [z] at op <;> cases op; rfl
    | _ => cases op
  case imm => cases b <;> cases op <;> rfl

private theorem fromRead {a b c : Perm} (op : PCM.op a b = some c)
    (rd : c.isReadable = true) : a.isReadable = true ∨ b.isReadable = true := by
  cases a with
  | empty => cases op; exact .inr rd
  | imm | share => exact .inl rfl
  | uninit => cases b <;> cases op <;> cases rd
  | atomic d k =>
    cases b <;> try cases op
    · cases rd
    rename_i d' k'
    change (if k = k' then (d.add? d').map (Perm.atomic · k) else none) = some c at op
    by_cases eq : k = k'
    · rw [ite_eq_left eq] at op
      cases z : d.add? d' <;> rw [z] at op <;> cases op <;> cases rd
    rw [ite_eq_right eq] at op; cases op

theorem worldRead {key : Key} (fr : FrozenWorld pools pid w)
    (rd : (w.lookup key).isReadable = true) :
    ∃ q pe sync, PoolDominates pools pid q ∧ pools.find? q = some pe ∧ pe.alive = true ∧
      pe.mode = .ro sync ∧ ∃ x ∈ pe.worlds, (x.lookup key).isReadable = true := by
  obtain ⟨q,pe,s,total,_,dom,get,live,mode,prod,op⟩ := fr
  have seen := keepRead (SortedFinMap.op_lookup op key) rd
  refine ⟨q,pe,s,dom,get,live,mode,?_⟩
  clear op
  generalize pe.worlds = ws at prod ⊢
  induction ws generalizing total with
  | nil => cases prod; cases seen
  | cons x xs ih =>
    obtain ⟨y,rest,join⟩ := option_bind_some prod
    rcases fromRead (SortedFinMap.op_lookup join key) seen with hd|tl
    · exact ⟨x,.head _,hd⟩
    obtain ⟨z,m,r⟩ := ih y tl rest
    exact ⟨z,.tail _ m,r⟩

theorem nonzero (wf : PoolTableWf p h log pools atoms global) (fr : FrozenWorld pools pid w) :
    pid ≠ 0 := by
  have zero {u q} (dom : PoolDominates pools u q) (eq : u = 0) : q = 0 := by
    induction dom with
    | refl => exact eq
    | static => rfl
    | frozen get => rw [eq,wf.static] at get; cases get
    | trans _ _ left right => exact right (left eq)
  obtain ⟨_,_,_,_,_,dom,get,_⟩ := fr
  intro eq; rw [zero dom eq,wf.static] at get; cases get

theorem poolLink (wf : PoolTableWf p h log pools atoms global)
    (fr : FrozenWorld pools pid w) (rd : (w.lookup (.poolCap inner)).isReadable = true) :
    PoolDominates pools pid inner := by
  obtain ⟨q,pe,s,dom,get,_,mode,x,mem,read⟩ := worldRead fr rd
  have tickets := wf.tickets _ _ get
  have entries := wf.entries _ _ get
  rw [PoolEntry.worlds,mode] at mem
  unfold PoolEntry.Tickets at tickets
  rw [mode] at tickets entries
  rcases List.mem_cons.mp mem with rfl|mem
  · obtain ⟨_,_,bad,_⟩ := tickets.1 (.poolCap inner) (by intro eq; rw [eq] at read; cases read)
    cases bad
  obtain ⟨elem,m,rfl⟩ := mem_map_elim mem
  exact .trans dom (.frozen get mode ((entries.2.2.2.1 elem m).2.2.2 _ read))

structure Outer (p : Prog) (g : ConcGhost) (h : ViewHeap) (pid : Nat) : Prop where
  wf : PoolTableWf p h g.log g.pools g.atoms g.globalWorld
  live : PoolLive g.pools pid
  mode : ∃ sync, PoolModeAt g.pools pid (.ro sync)
  ne : pid ≠ 0

theorem Outer.ro (outer : Outer p g h pid) {pe} (get : g.pools.find? pid = some pe) :
    ∃ sync, pe.mode = .ro sync := by
  obtain ⟨s,⟨bad,_⟩|⟨_,eq,mode⟩⟩ := outer.mode
  · exact False.elim (outer.ne bad)
  cases eq.symm.trans get
  exact ⟨s,mode⟩

theorem widenFrozen (dom : PoolDominates pools pid inner) (old : FrozenWorld pools inner w) :
    FrozenWorld pools pid w := by
  obtain ⟨q,pe,s,total,rest,d,ok⟩ := old
  exact ⟨q,pe,s,total,rest,.trans dom d,ok⟩

theorem widen (outer : Outer p g h pid)
    (fr : FrozenWorld g.pools pid w) (dom : PoolDominates g.pools pid inner)
    (live : PoolLive g.pools inner)
    (write : ∀ pe, g.pools.find? inner = some pe → pe.mode = .rw → pe.lastWriteView.le v)
    (back : PoolPtrBacked p h g.pools g.atoms g.log inner b et v) :
    PoolPtrBacked p h g.pools g.atoms g.log pid b et v := by
  obtain ⟨blk,get,alive,le,sz,stat,_⟩ := back.block
  refine ⟨⟨blk,get,alive,le,sz,fun eq => False.elim (outer.ne eq),?_⟩,
    fun eq => False.elim (outer.ne eq),?_⟩
  · intro pe hit rw
    obtain ⟨_,ro⟩ := outer.ro hit
    cases ro.symm.trans rw
  intro pe hit _
  obtain ⟨_,ro⟩ := outer.ro hit
  rw [ro]
  have empty := frozenFactor (show Factor .empty w from ⟨_,PCM.op_unit_left _⟩) fr
  rcases live with eq|⟨u,find,ok⟩
  · obtain ⟨_,els,seen⟩ := back.static eq
    exact ⟨⟨.empty,els,fun _ => rfl,empty,WorldVisible.empty h v⟩,
      (fun _ _ _ => .inl ⟨_,get,stat eq⟩),seen⟩
  have dyn := back.dynamic u find ok
  cases mode : u.mode <;> rw [mode] at dyn
  · rw [View.le_iff_join_eq.mp (write u find mode)] at dyn
    obtain ⟨bytes,_,els,seen⟩ := dyn
    exact ⟨⟨.empty,els,fun _ => rfl,empty,WorldVisible.empty h v⟩,
      fun k l r => .inr ⟨inner,u,dom,find,ok,.inl ⟨mode,bytes k l r⟩⟩,seen⟩
  obtain ⟨⟨x,els,cp,f,vis⟩,bytes,seen⟩ := dyn
  refine ⟨⟨x,els,cp,widenFrozen dom f,vis⟩,?_,seen⟩
  intro k l r
  rcases bytes k l r with st|⟨q,entry,d,rest⟩
  · exact .inl st
  exact .inr ⟨q,entry,.trans dom d,rest⟩

theorem cellBack (outer : Outer p g h pid)
    (fr : FrozenWorld g.pools pid w) (vis : WorldVisible h w v)
    (lv : b.live h.raw) (rd : ∀ k, b.lo ≤ k → k < b.hi → (w.lookup (.slot b.loc k)).isReadable = true)
    {x} (fac : Factor x w)
    (els : ElemRangeVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 v false b et x) (empty : et.isCopy p.schema p.packs = true → x = .empty) :
    PoolPtrBacked p h g.pools g.atoms g.log pid b et v := by
  obtain ⟨blk,get,alive,le,sz⟩ := lv
  refine ⟨⟨blk,get,alive,le,sz,fun eq => False.elim (outer.ne eq),?_⟩,
    fun eq => False.elim (outer.ne eq),?_⟩
  · intro pe hit rw
    obtain ⟨_,ro⟩ := outer.ro hit
    cases ro.symm.trans rw
  intro pe hit _
  obtain ⟨_,ro⟩ := outer.ro hit
  rw [ro]
  refine ⟨⟨x,els,empty,frozenFactor fac fr,worldFactor fac vis⟩,?_,
    ⟨fun k l r => vis _ _ (.inl (rd k l r))⟩⟩
  intro k l r
  obtain ⟨q,u,_,dom,look,live,_,bytes⟩ := worldRead fr (rd k l r)
  exact .inr ⟨q,u,dom,look,live,.inr bytes⟩

theorem reborrow {ty : E} {c m}
    (outer : Outer p g h pid) (fr : FrozenWorld g.pools pid w) (vis : WorldVisible h w v)
    (mem : Resource p g h 0 0 v i (.mem ty c lo hi (.read m)) w) :
    ∃ r et, Span p h.raw i ty c lo hi r et ∧ PoolPtrBacked p h g.pools g.atoms g.log pid r et v := by
  cases mem with
  | flat _ sat => cases sat
  | copy sp _ rw els =>
    refine ⟨_,_,sp,cellBack outer fr vis sp.2.2.1 ?_ ⟨_,PCM.op_unit_left _⟩ els (fun _ => rfl)⟩
    intro k l r
    unfold ByteRange.readWorld at rw
    split at rw
    · rename_i eq; rw [Nat.beq_eq.mp eq] at l; exact False.elim (Nat.not_lt_of_ge l r)
    cases eq : i.readMode m <;> rw [eq] at rw <;> cases rw
    rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨l,r⟩]
    exact readMode eq
  | own sp lin els op =>
    refine ⟨_,_,sp,cellBack outer fr vis sp.2.2.1 ?_ ⟨_,(PCM.op_comm ..).trans op⟩ els.weaken_exact ?_⟩
    · intro k l r
      apply keepRead (SortedFinMap.op_lookup op _)
      rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨l,r⟩]; rfl
    intro cp
    rw [ElemTy.isCopy_resolveElem _ _ sp.2.1,lin] at cp; cases cp

structure Rel (i : Inst) (e : PackEntry) (arm : PackArm) (ps : List PoolRef) (q : NomQuant)
    (pool : PoolRef) (pid : Nat) : Prop where
  id : i.poolId pool = some pid
  args : ps.mapM i.poolId = some e.pools
  pos : ∀ l, (scope arm).closedPosExpr l = true →
    i.evalPos (l.substPos (Ro.ren arm q).pos) = e.armInst.evalPos l
  pack : ∀ k, (scope arm).memNom .pack k = true →
    i.evalNom .pack ((Ro.ren arm q).substPack k) = e.armInst.evalNom .pack k

structure AtView (p : Prog) (g : ConcGhost) (h : ViewHeap) (pid : Nat) (v : View)
    (e : PackEntry) (pd : PackDecl) (arm : PackArm) : Prop where
  outer : Outer p g h pid
  frozen : FrozenPack p h g.pools g.atoms g.log v pid e
  sat : ConcEntrySat p h.raw g.pools g.log e pd arm

variable (rel : Rel i e arm ps q pool pid) (av : AtView p g h pid v e pd arm)
  {pr : PackPool} {dst : PoolRef} {us : List PackPool} {ts : List PoolRef}
include rel

theorem exactId (ok : Ro.exact ps pr = some dst) :
    i.poolId dst = e.armInst.poolId (e.ref pr) := by
  cases pr with
  | static => cases ok; rfl
  | «local» => cases ok
  | param j =>
    change listGet ps j = some dst at ok
    rw [listGet_eq] at ok
    obtain ⟨_,atJ,hit⟩ := (mapM_inv rel.args).2 _ _ ok
    rw [paramId,atJ,hit]

theorem exactArgs (ok : us.mapM (Ro.exact ps) = some ts) :
    ts.mapM i.poolId = (us.map e.ref).mapM e.armInst.poolId := by
  induction us generalizing ts with
  | nil => cases ok; rfl
  | cons u us ih =>
    rw [mapM_cons] at ok
    obtain ⟨r,get,rest⟩ := option_bind_some ok
    obtain ⟨_,run,eq⟩ := option_bind_some rest; cases eq
    rw [List.map_cons,mapM_cons,mapM_cons,exactId rel get,ih run]

theorem exactElem {ty : ElemTy PackPool} {out}
    (ok : elemMapPoolM (Ro.exact ps) ty = some out) :
    resolveElem i.poolId out = resolveElem e.armInst.poolId (ty.mapPool e.ref) ∧
    ∀ sc, out.align? p.wordWidth sc = (ty.mapPool e.ref).align? p.wordWidth sc ∧
      out.byteSize? p.wordWidth sc = (ty.mapPool e.ref).byteSize? p.wordWidth sc := by
  cases ty with
  | bits => cases ok; exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
  | data | pack =>
    obtain ⟨_,run,eq⟩ := option_bind_some ok; cases eq
    refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
    dsimp only [ElemTy.mapPool,resolveElem]
    rw [exactArgs rel run]

include av

theorem poolLift (ok : Ro.pools arm pool ps pr = some dst)
    (old : e.armInst.poolId (e.ref pr) = some inner) :
    i.poolId dst = some inner ∨
    (i.poolId dst = some pid ∧ PoolDominates g.pools pid inner ∧ PoolLive g.pools inner ∧
      ∀ pe, g.pools.find? inner = some pe → pe.mode = .rw → pe.lastWriteView.le v) := by
  cases pr with
  | static => left; exact (exactId rel (pr := .static) ok).trans old
  | param j => left; exact (exactId rel (pr := .param j) ok).trans old
  | «local» u =>
    obtain ⟨rfl,_,m,mode,mem⟩ := Ro.local_pool ok
    obtain ⟨x,cap,fr,_⟩ := frozenHidden av.frozen av.sat mem
    cases cap with
    | flat den _ link =>
      obtain ⟨_,hit,live,kind,write⟩ := link
      cases hit.symm.trans old
      obtain ⟨_,get,run⟩ := option_bind_some den
      obtain ⟨_,read,eq⟩ := option_bind_some run
      cases eq
      cases old.symm.trans get
      refine .inr ⟨rel.id,poolLink av.outer.wf fr ?_,live,?_⟩
      · rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]; exact readMode read
      intro pe look rw
      rcases kind with ⟨zero,_⟩|⟨_,same,m⟩
      · rw [zero,av.outer.wf.static] at look; cases look
      cases same.symm.trans look
      exact write (m.symm.trans rw) pe look

theorem backed (ok : Ro.pools arm pool ps pr = some dst)
    (old : e.armInst.poolId (e.ref pr) = some inner)
    (back : PoolLive g.pools inner → PoolPtrBacked p h g.pools g.atoms g.log inner b et v) :
    ∃ n, i.poolId dst = some n ∧ (n = 0 → inner = 0) ∧
      (PoolLive g.pools n → PoolPtrBacked p h g.pools g.atoms g.log n b et v) := by
  rcases poolLift rel av ok old with eq|⟨eq,dom,live,write⟩
  · exact ⟨_,eq,id,back⟩
  exact ⟨_,eq,fun z => False.elim (av.outer.ne z),
    fun _ => widen av.outer av.frozen.frozen dom live write (back live)⟩

omit rel av in
theorem sameEntry {i i' : Inst} {e e' k ps ps' pv pv'}
    (a : LogRef log i k ps pv e) (b : LogRef log i' k ps' pv' e')
    (eq : i.evalNom .pack pv = i'.evalNom .pack pv') : e = e' := by
  obtain ⟨_,ia,ga,_⟩ := a
  obtain ⟨_,ib,gb,_⟩ := b
  cases ia.symm.trans (eq.trans ib)
  exact Option.some.inj (ga.symm.trans gb)

def OwnerOk (p : Prog) (g : ConcGhost) (h : ViewHeap) (i : Inst) (v : View)
    (en : PackEntry) : PackOwner PoolRef → Prop
  | .own => OwnedEntry p h g.pools g.atoms g.log v en
  | .ro r => ∃ j, i.poolId r = some j ∧ (PoolLive g.pools j → FrozenPack p h g.pools g.atoms g.log v j en)

theorem nested {d : PackDecl} {en o out}
    (ok : Ro.owner arm pool ps d k us pv o = some out)
    (ref : LogRef g.log e.armInst k (us.map e.ref) pv en)
    (old : OwnerOk p g h e.armInst v en (o.mapPool e.ref)) :
    OwnerOk p g h i v en out := by
  cases o with
  | ro r =>
    obtain ⟨_,run,rest⟩ := option_bind_some ok
    obtain ⟨_,_,eq⟩ := option_bind_some rest; cases eq
    obtain ⟨j,get,fr⟩ := old
    rcases poolLift rel av run get with hit|⟨hit,dom,live,_⟩
    · exact ⟨_,hit,fr⟩
    have frozen := fr live
    exact ⟨_,hit,fun _ => {frozen with frozen := widenFrozen dom frozen.frozen}⟩
  | own =>
    cases cp : d.isCopy with
    | true => rw [Ro.owner,ite_eq_left cp] at ok; cases ok; exact old
    | false =>
      obtain ⟨rfl,_,mem⟩ := Ro.linear_owner ok cp
      obtain ⟨_,cap,fr,vis⟩ := frozenHidden av.frozen av.sat mem
      cases cap with
      | flat _ sat => cases sat
      | packCap other sat _ cs own =>
        cases sameEntry ref other rfl
        exact ⟨_,rel.id,fun _ => ⟨⟨_,_,sat,cs⟩,fr,vis,own⟩⟩

omit av in
theorem newRef {en} (cl : (scope arm).memNom .pack pv = true)
    (ok : us.mapM (Ro.exact ps) = some ts)
    (ref : LogRef g.log e.armInst k (us.map e.ref) pv en) :
    LogRef g.log i k ts ((Ro.ren arm q).substPack pv) en := by
  obtain ⟨j,get,hit,key,args⟩ := ref
  exact ⟨j,(rel.pack _ cl).trans get,hit,key,(exactArgs rel ok).trans args⟩

omit av rel in
private theorem pointerOwner {n} {b : AllocBlock} (id : i.poolId dst = some n)
    (stat : n = 0 → b.isStatic = true) :
    match i.evalPoolRef dst with
    | some .static => b.isStatic = true
    | some (.var _) => True
    | none => False := by
  rw [Inst.poolId] at id
  cases eq : i.evalPoolRef dst with
  | none => rw [eq] at id; cases id
  | some r =>
    rw [eq] at id
    cases r with
    | static => exact stat (Option.some.inj id.symm)
    | var => trivial

theorem poolPtr {ty : ElemTy PackPool} {out z d dep}
    (left : (scope arm).closedPosExpr lo = true)
    (right : (scope arm).closedPosExpr hi = true)
    (em : elemMapPoolM (Ro.exact ps) ty = some out)
    (ok : Ro.pools arm pool ps pr = some dst)
    (old : GoodVal p g h e.armInst v v (.ptr (ty.mapPool e.ref) (.pool (e.ref pr) d) lo hi) z) :
    GoodVal p g h i v v (.ptr out (.pool dst dep)
      (lo.substPos (Ro.ren arm q).pos) (hi.substPos (Ro.ren arm q).pos)) z := by
  obtain ⟨sat,vis⟩ := old
  cases z <;> try contradiction
  obtain ⟨b,stop,al,len,hb,_,first,last,le,sz,align,alg,size,rest⟩ := sat
  obtain ⟨n,u,et,get,x,y,res,back⟩ := vis
  have b0 := fun live => back live
  rw [ite_self] at b0
  obtain ⟨pid',hit,zero,post⟩ := backed rel av ok get b0
  obtain ⟨resolve,sh⟩ := exactElem rel em
  refine ⟨⟨b,stop,al,len,hb,pointerOwner (b := b) hit ?_,(rel.pos _ left).trans first,
    (rel.pos _ right).trans last,le,sz,(sh _).1.trans align,alg,(sh _).2.trans size,rest⟩,
    pid',u,et,hit,(rel.pos _ left).trans x,(rel.pos _ right).trans y,resolve.trans res,?_⟩
  · intro eq
    obtain ⟨blk,look,_,_,_,st,_⟩ := (b0 (.inl (zero eq))).block
    cases hb.symm.trans look; exact st (zero eq)
  rw [ite_self]; exact post

theorem cellPtr {ty : ElemTy PackPool} {c out z dep m stop}
    (wf : h.raw.wellFormed p.wordWidth = true)
    (left : (scope arm).closedPosExpr lo = true)
    (right : (scope arm).closedPosExpr stop = true)
    (em : elemMapPoolM (Ro.exact ps) ty = some out)
    (mem : CapTy.mem ty c lo stop (.read m) ∈ arm.hiddenCaps)
    (sat : ConcValSat p h.raw g.pools g.log e.armInst (.ptr (ty.mapPool e.ref) (.cell c) lo hi) z) :
    GoodVal p g h i v v (.ptr out (.pool pool dep)
      (lo.substPos (Ro.ren arm q).pos) (stop.substPos (Ro.ren arm q).pos)) z := by
  cases z <;> try contradiction
  obtain ⟨b,_,al,_,hb,loc,first,_,_,_,align,alg,_,_⟩ := sat
  obtain ⟨_,cap,fr,vis⟩ := frozenHidden av.frozen av.sat mem
  obtain ⟨⟨l,start,last⟩,et,⟨range,res,live,_,sz,_,_,size,pos,div⟩,back⟩ :=
    reborrow av.outer fr vis cap
  obtain ⟨cell,x,y⟩ := byteRange_inv range
  change e.armInst.evalNom .cell c = some b.loc at loc
  have eq := (blockInfo wf hb).1.symm.trans (Option.some.inj (loc.symm.trans cell))
  change _ = l at eq
  subst l
  cases Option.some.inj (first.symm.trans x)
  obtain ⟨_,look,_,le,sz'⟩ := live
  cases hb.symm.trans look
  obtain ⟨resolve,sh⟩ := exactElem rel em
  refine ⟨⟨b,last,al,sz,hb,pointerOwner (b := b) rel.id (fun z => False.elim (av.outer.ne z)),
    (rel.pos _ left).trans first,(rel.pos _ right).trans y,le,sz',(sh _).1.trans align,alg,
    (sh _).2.trans ((resolvedSize res _).symm.trans size),pos,div⟩,
    _,last,et,rel.id,(rel.pos _ left).trans first,(rel.pos _ right).trans y,resolve.trans res,?_⟩
  rw [ite_self]; exact fun _ => back

theorem project {ty z out} (wf : h.raw.wellFormed p.wordWidth = true)
    (ok : validArm env pd arm = true)
    (atTy : arm.valTypes[j]? = some ty) (slot : listGet e.slotVals j = some z)
    (run : Ro.value env pool ps arm q deps (ty,j) = some out)
    (view : v = if (listGet deps j).getD false then eff else cur) :
    GoodVal p g h i cur eff out z := by
  have good := entryValue (g := g) av.frozen.owned av.sat ((listGet_eq ..).trans atTy) slot
  obtain ⟨nd,cl⟩ := (armClosed ok).1 ty (List.mem_append_left _ (List.mem_of_getElem? atTy))
  cases ty
  case ptr ty owner l u =>
    obtain ⟨_,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    cases owner with
    | cell c =>
      obtain ⟨_,stop,out,m,mem,_,em,rfl⟩ := Ro.cell_ptr run
      have cc := ((armClosed ok).2 _ mem).2
      have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cc).1).2).2).2
      have post := cellPtr (dep := (listGet deps j).getD false) (z := z) (hi := u)
        rel av wf left last em mem good.1
      refine ⟨post.1,?_⟩
      cases z <;> try exact trivial
      obtain ⟨_,_,_,get,x,y,res,back⟩ := post.2
      refine ⟨_,_,_,get,x,y,res,?_⟩
      rw [ite_self,view] at back; exact back
    | pool pr d =>
      change d = false at nd; subst d
      obtain ⟨out,dst,em,map,rfl⟩ := Ro.pool_ptr run
      have post := poolPtr (d := false) (dep := false || (listGet deps j).getD false)
        (z := z) rel av left right em map good
      refine ⟨post.1,?_⟩
      cases z <;> try exact trivial
      obtain ⟨_,_,_,get,x,y,res,back⟩ := post.2
      refine ⟨_,_,_,get,x,y,res,?_⟩
      rw [ite_self,view] at back; exact back
  case packSlot k us pv idx d o =>
    change d = false at nd; subst d
    obtain ⟨_,_,_,_,args,own,rfl⟩ := Ro.pack_slot run
    obtain ⟨en,ref,get,old⟩ := good.2
    have pk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1
    have r := newRef (g := g) rel pk args ref.toLogRef
    have z := nested rel av own ref.toLogRef old
    refine ⟨⟨en,r.toDom,get⟩,en,r.toDomAt,get,?_⟩
    rw [view] at z
    cases hd : (listGet deps j).getD false <;> rw [hd] at z <;> exact z
  case packTag k us pv o =>
    obtain ⟨_,_,_,_,args,own,rfl⟩ := Ro.pack_tag run
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have eq := (Bool.not_eq_true' _).mp (guarded gd)
    rw [eq] at view
    subst v
    obtain ⟨sat,vis⟩ := good
    cases z <;> try contradiction
    obtain ⟨en,ref,get,old⟩ := vis
    have pk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1
    have r := newRef (g := g) rel pk args ref.toLogRef
    exact ⟨⟨en,r.toDom,get,(by obtain ⟨_,_,_,lt⟩ := sat; exact lt)⟩,en,r.toDomAt,get,nested rel av own ref.toLogRef old⟩
  case closure pr sid idx extras =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,hp,run⟩ := option_bind_some run
    obtain ⟨_,ms,eq⟩ := option_bind_some run
    cases eq
    rw [(Bool.not_eq_true' _).mp (guarded gd)] at view
    subst v
    apply liftClosure (xs := extras.map fun x => (e.ref x.1,x.2)) (exactId rel hp)
    · intro r j mem
      obtain ⟨⟨u,n⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      obtain ⟨_,atU⟩ := atMember m
      obtain ⟨_,atR,get⟩ := (mapM_inv ms).2 _ _ atU
      obtain ⟨_,hit,eq⟩ := option_bind_some get; cases eq
      exact ⟨_,List.mem_of_getElem? atR,exactId rel hit⟩
    cases z <;> exact ⟨good.1,good.2⟩
  all_goals obtain ⟨sat,vis⟩ := good
  all_goals cases run
  case len | cut | idx =>
    cases z <;> try contradiction
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cl
    first
    | (obtain ⟨k,⟨b,f,l,rest⟩,cmp⟩ := sat
       exact ⟨⟨k,⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l,rest⟩,cmp⟩,trivial⟩)
    | (obtain ⟨b,f,l,rest⟩ := sat
       exact ⟨⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l,rest⟩,trivial⟩)
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,trivial⟩
  all_goals cases z <;> exact ⟨sat,trivial⟩

omit av in
theorem witnesses (sat : ConcEntrySat p h.raw g.pools g.log e pd arm) (ok : validArm env pd arm = true)
    (run : arm.zeroValWits.foldrM (Ro.witness arm q) [] = some zeros) :
    ∀ z ∈ zeros, GoodVal p g h i cur eff z .zeroSlot := by
  obtain ⟨_,ext,_,zero⟩ := sat.payload
  suffices ∀ xs acc, (∀ t ∈ xs, t ∈ arm.zeroValWits) →
      (∀ z ∈ acc, GoodVal p g h i cur eff z .zeroSlot) →
      List.foldlM (fun acc t => Ro.witness arm q t acc) acc xs = some zeros →
      ∀ z ∈ zeros, GoodVal p g h i cur eff z .zeroSlot from
    this _ [] (fun _ m => List.mem_reverse.mp m) (fun _ m => nomatch m) run
  intro xs
  induction xs with
  | nil => intro acc _ va eq; cases eq; exact va
  | cons t xs ih =>
    intro acc mem va step
    have m := mem t (.head _)
    have cl := ((armClosed ok).1 t (List.mem_append_right _ m)).2
    have sat := (zero _ m).mono_log ext
    rw [List.foldlM_cons] at step
    obtain ⟨next,get,tail⟩ := option_bind_some step
    apply ih next (fun _ m => mem _ (.tail _ m)) _ tail
    cases t <;> try cases get
    case align =>
      rw [Ro.witness] at get
      split at get <;> cases get
      exact va
    all_goals
      intro z mz
      rcases List.mem_cons.mp mz with rfl|mz
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cl
        first
        | (obtain ⟨b,f,l,rest⟩ := sat
           exact ⟨⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l,rest⟩,trivial⟩)
        | (obtain ⟨b,f,l⟩ := sat
           exact ⟨⟨b,(rel.pos _ left).trans f,(rel.pos _ right).trans l⟩,trivial⟩)
        | (obtain ⟨b,n,f,l,lt⟩ := sat
           exact ⟨⟨b,n,(rel.pos _ left).trans f,(rel.pos _ right).trans l,lt⟩,trivial⟩)
      exact va _ mz
end Phi

/-! ## Fresh naming of existential witnesses -/
namespace Opening

def assign (f : Nat → Option Nat) (m : SortedMap Nat Nat) : List Nat → List Nat → SortedMap Nat Nat
  | a::as, b::bs =>
    let tail := assign f m as bs
    match f a with
    | none => tail.erase b
    | some v => tail.insert b v
  | _,_ => m

theorem unchanged {as bs : List Nat} (f m) (ne : k ∉ bs) :
    (assign f m as bs).find? k = m.find? k := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have diff : k ≠ b := fun eq => ne (List.mem_cons.mpr (.inl eq))
      have rest := ih (bs := bs) (fun m => ne (.tail _ m))
      rw [assign]
      cases f a
      · exact (SortedMap.find?_erase_ne _ diff).trans rest
      exact (SortedMap.find?_insert_ne _ _ diff).trans rest

theorem assigned {as bs : List Nat} (f m) (len : as.length = bs.length)
    (nd : bs.Nodup) (mem : k ∈ as) :
    ∃ b ∈ bs, (as.zip bs).lookup k = some b ∧ (assign f m as bs).find? b = f k := by
  induction as generalizing bs with
  | nil => cases mem
  | cons a as ih =>
    cases bs with
    | nil => cases len
    | cons b bs =>
      obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
      rw [List.zip_cons_cons,List.lookup_cons,assign]
      cases eq : k == a
      · have tail : k ∈ as := by
          rcases List.mem_cons.mp mem with rfl|m
          · cases (Nat.beq_eq.mpr (rfl : k = k)).symm.trans eq
          exact m
        obtain ⟨c,hc,get,hit⟩ := ih (Nat.succ.inj len) uniq tail
        have diff : c ≠ b := fun eq => absent (eq ▸ hc)
        refine ⟨c,.tail _ hc,get,?_⟩
        cases f a
        · exact (SortedMap.find?_erase_ne _ diff).trans hit
        exact (SortedMap.find?_insert_ne _ _ diff).trans hit
      cases Nat.beq_eq.mp eq
      refine ⟨b,.head _,rfl,?_⟩
      cases f k
      · exact SortedMap.find?_erase_same _ _
      exact SortedMap.find?_insert_same _ _ _

theorem zipLookup {as bs : List Nat} {α} (g : Nat → α) (get : (as.zip bs).lookup k = some j) :
    (as.zip (bs.map g)).lookup k = some (g j) := by
  induction as generalizing bs with
  | nil => cases get
  | cons a as ih =>
    cases bs with
    | nil => cases get
    | cons b bs =>
      rw [List.zip_cons_cons,List.lookup_cons] at get
      rw [List.map_cons,List.zip_cons_cons,List.lookup_cons]
      cases eq : k == a <;> rw [eq] at get
      · exact ih get
      cases get; rfl

theorem nodup {xs} (uniq : unique xs = true) : xs.Nodup := by
  obtain ⟨_,get⟩ := present uniq
  have nd := Table.make_keys_unique get
  have eq : (xs.map (fun x => (x,()))).map Prod.fst = xs := by
    clear get nd uniq
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.map_cons,ih]
  rw [eq] at nd; exact nd

def enter (i : Inst) (e : PackEntry) (a : PackArm) (q : NomQuant) : Inst :=
  let u := a.existsQuant
  { i with
    noms := { i.noms with
      cell := assign (e.armInst.evalNom .cell) i.noms.cell u.cells q.cells
      pool := assign (fun j => e.armInst.poolId (e.ref (.local j))) i.noms.pool u.pools q.pools
      pack := assign (e.armInst.evalNom .pack) i.noms.pack u.packs q.packs }
    pos := assign e.armInst.pos.find? i.pos u.pos q.pos }

structure Fresh (Γ : NomScope) (q : NomQuant) : Prop where
  names : ∀ s, (q.toNomSet.get s).Nodup ∧ ∀ k, Γ.memNom s k = true → k ∉ q.toNomSet.get s
  positions : q.pos.Nodup ∧ ∀ k, Γ.pos.contains k = true → k ∉ q.pos

theorem fresh (run : x.fresh q = some y) : Fresh x.names q := by
  obtain ⟨_,ext,_⟩ := Ctx.fresh_inv run
  obtain ⟨_,nom,ext⟩ := option_bind_some ext
  obtain ⟨_,pos,_⟩ := option_bind_some ext
  constructor
  · intro s
    have mem : s ∈ NomSort.all := by
      unfold NomSort.all
      cases s <;> repeat' first | exact .head _ | apply List.Mem.tail
    obtain ⟨un,all⟩ := Bool.and_eq_true_iff.mp (allTrue.mp (guarded nom) s mem)
    refine ⟨nodup un,?_⟩
    intro k old m
    have neg := allTrue.mp all k m
    rw [NomScope.freshNom,old] at neg; cases neg
  obtain ⟨un,all⟩ := Bool.and_eq_true_iff.mp (guarded pos)
  refine ⟨nodup un,?_⟩
  intro k old m
  have neg : (!x.names.pos.contains k) = true := allTrue.mp all k m
  rw [old] at neg; cases neg

variable {Γ : NomScope} (fr : Fresh Γ q)
include fr

theorem stable (i e a) : InstStable Γ (enter i e a q) i := by
  refine ⟨?_,fun _ m => unchanged _ _ (fr.positions.2 _ m),fun _ _ => rfl⟩
  intro s k mem
  have ne := (fr.names s).2 _ mem
  cases s <;> first | rfl | exact unchanged _ _ ne

theorem pos (len : arm.existsQuant.pos.length = q.pos.length)
    (cl : (scope arm).closedPosExpr lo = true) :
    (enter i e arm q).evalPos (lo.substPos (Ro.ren arm q).pos) = e.armInst.evalPos lo := by
  obtain ⟨j,_,get,hit⟩ := assigned e.armInst.pos.find? i.pos len fr.positions.1 (containsNat.mp cl)
  dsimp only [Ro.ren,PosExpr.substPos]
  rw [zipLookup PosExpr.var get]
  dsimp only
  rw [Inst.evalPos_shift,Inst.evalPos,Inst.evalPos]
  change (match (assign e.armInst.pos.find? i.pos arm.existsQuant.pos q.pos).find? j with
    | none => none | some v => some (v + 0)).map (· + lo.delta) = _
  rw [hit]
  cases e.armInst.pos.find? lo.baseVar <;> rfl

theorem pack (len : arm.existsQuant.packs.length = q.packs.length)
    (cl : (scope arm).memNom .pack k = true) :
    (enter i e arm q).evalNom .pack ((Ro.ren arm q).substPack k) = e.armInst.evalNom .pack k := by
  obtain ⟨_,_,get,hit⟩ := assigned (e.armInst.evalNom .pack) i.noms.pack len
    (fr.names .pack).1 (containsNat.mp cl)
  rw [CallSubst.substPack,Ro.ren]
  dsimp only
  rw [get]; exact hit

omit fr in
theorem args {i' : Inst} (st : InstStable Γ i i') (cl : ps.all Γ.closedPoolRef = true) :
    ps.mapM i.poolId = ps.mapM i'.poolId := by
  induction ps with
  | nil => rfl
  | cons r ps ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp cl
    have eq : i.poolId r = i'.poolId r := congrArg (Option.map poolKey) (st.evalPoolRef first)
    rw [mapM_cons,mapM_cons,eq,ih rest]

theorem agree (run : rename arm.existsQuant q = some wits)
    (arity : ps.length = pd.poolArity) (cl : ps.all Γ.closedPoolRef = true)
    (ids : ps.mapM i.poolId = some e.pools) :
    Agree (scope arm) pd.poolArity (stored e) (caller (enter i e arm q) ps wits) := by
  obtain ⟨_,gd,eq⟩ := option_bind_some run
  cases eq
  obtain ⟨pre,np⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,nk⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨nc,nu⟩ := Bool.and_eq_true_iff.mp pre
  constructor
  · intro c mem
    obtain ⟨_,_,get,hit⟩ := assigned (e.armInst.evalNom .cell) i.noms.cell
      (Nat.beq_eq.mp nc) (fr.names .cell).1 (containsNat.mp mem)
    dsimp only [caller,armSub,CallSubst.substCell,ExistsWits.toCallSubst]
    rw [get]; exact hit
  · intro l mem; exact pos fr (Nat.beq_eq.mp np) mem
  · intro k mem; exact pack fr (Nat.beq_eq.mp nk) mem
  intro r mem
  cases r with
  | static => rfl
  | param j =>
    have bound : j < ps.length := arity.symm ▸ paramBound mem
    have ids' := (args (stable fr i e arm) cl).trans ids
    obtain ⟨_,atJ,hit⟩ := (mapM_inv ids').2 _ _ (List.getElem?_eq_getElem bound)
    dsimp only [stored,caller,armPool,PackPool.inst]
    rw [paramId,atJ,listGet_eq,List.getElem?_eq_getElem bound]; exact hit
  | «local» u =>
    have m : u+2 ∈ 0 :: arm.existsQuant.pools.map (·+2) := containsNat.mp mem
    rcases List.mem_cons.mp m with bad|tail
    · cases bad
    obtain ⟨_,hv,eq⟩ := mem_map_elim tail
    cases Nat.add_right_cancel eq
    obtain ⟨_,_,get,hit⟩ := assigned (fun j => e.armInst.poolId (e.ref (.local j))) i.noms.pool
      (Nat.beq_eq.mp nu) (fr.names .pool).1 hv
    dsimp only [caller,armPool,PackPool.inst]
    rw [zipLookup PoolRef.var get]
    dsimp only [Option.getD]
    rw [Inst.poolId_var]; exact hit
end Opening

namespace Opening
variable {owner : PackOwner PoolRef} {tok : Option Nat}

def atView (t : ThreadState) (deps : List Bool) (j r : Nat) :=
  if (listGet deps j).getD false then t.effView r else t.curView

def Inputs (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : Activation)
    (k : Nat) (ps : List PoolRef) (pv : Nat) (slots : List Nat) (deps : List Bool)
    (owner : PackOwner PoolRef) :=
  ∀ (j : Nat) r, slots[j]? = some r →
    ∃ z e, t.regs.find? r = some z ∧ LogRef g.log a.inst k ps pv e ∧
      listGet e.slotVals j = some z ∧ Phi.OwnerOk p g s.heap a.inst (atView t deps j r) e owner

def Transfer (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : Activation)
    (e : PackEntry) (arm : PackArm) (w : WorldPerm) : PackOwner PoolRef → Prop
  | .own => Resources p g s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      PCM.op e.innerWorld w = some a.frameWorld
  | .ro pool => w = a.frameWorld ∧ a.ctx.names.closedPoolRef pool = true ∧
      ∃ pid, a.inst.poolId pool = some pid ∧ Phi.Outer p g s.heap pid

structure Input (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : Activation)
    (pd : PackDecl) (arm : PackArm) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (slots : List Nat) (deps : List Bool) (owner : PackOwner PoolRef) (mid : Ctx)
    (e : PackEntry) (w : WorldPerm) : Prop where
  names : mid.names = a.ctx.names
  spent : mid = a.ctx ∨ ∃ c, a.ctx.take c = some (.packCap k ps pv,mid)
  count : slots.length = pd.slotCount
  arity : ps.length = pd.poolArity
  closed : ps.all a.ctx.names.closedPoolRef = true
  ref : LogRef g.log a.inst k ps pv e
  sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm
  args : Inputs p g s t a k ps pv slots deps owner
  transfer : Transfer p g s t a e arm w owner
  rest : Resources p g s.heap t.tid t.frameId t.curView a.inst (mid.liveCaps.map Prod.snd) w

theorem unitSat {pid a' d}
    (get : p.packs.lookup? k = some pd) (arms : pd.arms = [arm])
    (ref : LogRef log i k ps pv e)
    (sat : ConcEntrySat p h.raw pid log e d a') : ConcEntrySat p h.raw pid log e pd arm := by
  obtain ⟨_,_,_,key,_⟩ := ref
  have decl := sat.decl
  rw [key,get] at decl; cases decl
  have hit := sat.arm
  rw [arms,listGet_eq] at hit
  cases List.mem_singleton.mp (List.mem_of_getElem? hit)
  exact sat

def slotDeps (x : Ctx) (k : Nat) (ps : List PoolRef) (pv : Nat) (slots : List Nat)
    (o : PackOwner PoolRef) := slots.zipIdx.mapM fun (r,j) => do
  let v ← x.val r
  guard (decide (v = ValTy.packSlot k ps pv j v.isDep o))
  return v.isDep

def afterSlots (x : Ctx) (pd : PackDecl) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (tok : Option Nat) (o : PackOwner PoolRef) (ds : List Bool) :
    Option (List Bool × PackOwner PoolRef × Ctx) :=
  match o with
  | .own => do
    guard (tok.isNone == pd.isCopy)
    let y ← tok.toList.foldlM (fun z c => z.useC c (.packCap k ps pv)) x
    return (ds,.own,y)
  | .ro pool => do
    guard (!pd.isCopy)
    match tok with
    | none => none
    | some c => do
      guard (x.poolRo c pool)
      return (ds,.ro pool,x)

theorem input (ctx : Context p types env ft g s t a w)
    (get : p.packs.lookup? k = some pd) (arms : pd.arms = [arm])
    (run : packIn a.ctx pd k ps pv none slots tok = some (deps,owner,y)) :
    ∃ e rest, Input p g s t a pd arm k ps pv slots deps owner y e rest := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have norm : ∃ o, (slots = [] → tok ≠ none ∧ o = .own) ∧
      (slotDeps a.ctx k ps pv slots o >>= afterSlots a.ctx pd k ps pv tok o) =
        some (deps,owner,y) := by
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some c =>
        dsimp only at run
        cases hc : a.ctx.cap c <;> rw [hc] at run <;> try cases run
        rename_i cap
        cases cap <;> try cases run
        exact ⟨.own,fun _ => ⟨(by intro h; cases h),rfl⟩,run⟩
    | cons r rs =>
      dsimp only at run
      cases hr : a.ctx.val r <;> rw [hr] at run <;> try cases run
      rename_i val
      cases val <;> try cases run
      rename_i _ _ _ _ _ o
      refine ⟨o,(fun eq => nomatch eq),?_⟩
      cases o with
      | own => exact run
      | ro => cases tok <;> exact run
  obtain ⟨o,source,norm⟩ := norm
  obtain ⟨ds,map,use⟩ := option_bind_some norm
  unfold slotDeps at map
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨pre,cl⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,arity⟩ := Bool.and_eq_true_iff.mp pre
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp pre).1
  have ar := Nat.beq_eq.mp arity
  have inputs : Inputs p g s t a k ps pv slots ds o := by
    intro j r atR
    obtain ⟨d,atD,step⟩ := (mapM_inv map).2 _ _ (zipAt atR)
    obtain ⟨v,get,step⟩ := option_bind_some step
    obtain ⟨_,test,eq⟩ := option_bind_some step; cases eq
    have same := of_decide_eq_true (guarded test)
    obtain ⟨z,hr,_,vis⟩ := ctx.act.regsSat _ _ get
    rw [same] at vis
    obtain ⟨en,ref,slot,own⟩ := vis
    refine ⟨_,_,hr,ref.toLogRef,slot,?_⟩
    rw [atView,listGet_eq,atD]
    cases o <;> exact own
  cases o with
  | own =>
    obtain ⟨_,test,step⟩ := option_bind_some use
    obtain ⟨mid,step,eq⟩ := option_bind_some step; cases eq
    cases tok with
    | none =>
      cases step
      cases slots with
      | nil => exact False.elim ((source rfl).1 rfl)
      | cons r rs =>
        obtain ⟨_,en,_,ref,_,own⟩ := inputs 0 r rfl
        obtain ⟨d,b,sat,_⟩ := OwnedEntry.unfold own
        have sat' := unitSat (h := s.heap) get arms ref sat
        have cp : pd.isCopy = true := by
          cases cp : pd.isCopy <;> rw [cp] at test <;> first | rfl | cases test
        have mem : arm ∈ pd.arms := by rw [arms]; exact .head _
        have empty := List.isEmpty_iff.mp (allTrue.mp cp arm mem)
        refine ⟨en,a.frameWorld,rfl,.inl rfl,count,ar,cl,ref,sat',inputs,?_,ctx.act.resources⟩
        change _ ∧ PCM.op _ _ = _
        rw [sat'.cartesian cp,PackEntry.caps,empty]
        exact ⟨.nil,PCM.op_unit_left _⟩
    | some c =>
      have take := Ctx.useC_iff.mp (show a.ctx.useC c (.packCap k ps pv) = some y by
        change (a.ctx.useC c (.packCap k ps pv) >>= _) = some y at step
        obtain ⟨_,get,eq⟩ := option_bind_some step; cases eq; exact get)
      have names : y.names = a.ctx.names := by
        obtain ⟨_,_,eq⟩ := option_bind_some take; cases eq; rfl
      obtain ⟨_,rest,cap,tail,op⟩ := extractCap take ctx.act.resources
      cases cap with
      | flat _ sat => cases sat
      | packCap ref sat _ cs _ =>
        have sat' := unitSat (h := s.heap) get arms ref sat
        cases sat.decl.symm.trans sat'.decl
        cases sat.arm.symm.trans sat'.arm
        exact ⟨_,rest,names,.inr ⟨_,take⟩,count,ar,cl,ref,sat',inputs,⟨cs,op⟩,tail⟩
  | ro pool =>
    obtain ⟨_,_,step⟩ := option_bind_some use
    cases tok with
    | none => cases step
    | some c =>
      obtain ⟨_,test,eq⟩ := option_bind_some step; cases eq
      have ro := guarded test
      change a.ctx.poolRo c pool = true at ro
      unfold Ctx.poolRo at ro
      cases hit : a.ctx.cap c <;> rw [hit] at ro <;> try cases ro
      rename_i cap
      cases cap <;> try cases ro
      rename_i r q m
      cases m <;> try cases ro
      cases of_decide_eq_true ro
      obtain ⟨pid,hp,live,mode,_⟩ := ctx.act.linked _ _ hit
      have closed := (Bool.and_eq_true_iff.mp (ctx.act.capsClosed _ _ hit)).1
      cases slots with
      | nil =>
        cases (source rfl).2
      | cons r rs =>
        obtain ⟨_,en,_,ref,_,j,look,fr⟩ := inputs 0 r rfl
        cases hp.symm.trans look
        have frozen := fr live
        obtain ⟨_,_,sat,_⟩ := frozen.decl
        exact ⟨en,a.frameWorld,rfl,.inl rfl,count,ar,cl,ref,unitSat (h := s.heap) get arms ref sat,inputs,
          ⟨rfl,closed,pid,hp,ctx.heap.loans,live,⟨_,mode⟩,Phi.nonzero ctx.heap.loans frozen.frozen⟩,
          ctx.act.resources⟩

structure Output (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : Activation)
    (slots : List Nat) (i : Inst) (vals zeros : List V) (caps : List C) (rest : WorldPerm) : Prop where
  stable : InstStable a.ctx.names i a.inst
  count : vals.length = slots.length
  values : ∀ (j : Nat) r ty, slots[j]? = some r → vals[j]? = some ty →
    ∃ z, t.regs.find? r = some z ∧ GoodVal p g s.heap i t.curView (t.effView r) ty z
  witnesses : ∀ z ∈ zeros, GoodVal p g s.heap i t.curView t.curView z .zeroSlot
  capabilities : ∃ b, Resources p g s.heap t.tid t.frameId t.curView i caps b ∧
    PCM.op b rest = some a.frameWorld

theorem dependent {dep v z out} (le : cur.le eff)
    (run : depVal dep v = some out)
    (good : GoodVal p g h i (if dep then eff else cur) (if dep then eff else cur) v z) :
    GoodVal p g h i cur eff out z := by
  cases dep
  · rw [depFalse] at run; cases run
    exact ⟨good.1,good.2.mono (View.refl _) le⟩
  obtain ⟨sat,vis⟩ := good
  cases v
  case ptr =>
    rename_i ty o l u
    cases o with
    | cell => cases run; cases z <;> exact ⟨sat,trivial⟩
    | pool pr d =>
      cases run
      cases z <;> cases d <;> first | exact ⟨sat,vis⟩ | exact False.elim sat
  case packSlot =>
    rename_i _ _ _ _ d _
    cases run
    cases d <;> exact ⟨sat,vis⟩
  case packTag | closure =>
    cases run
  case bits rep => cases run; cases rep <;> cases z <;> exact ⟨sat,trivial⟩
  all_goals cases run; cases z <;> exact ⟨sat,trivial⟩

theorem ownOut {rest} (count : arm.valTypes.length = pd.slotCount)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps .own x e rest)
    (fr : Fresh a.ctx.names q) (ren : rename arm.existsQuant q = some wits)
    (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
  have inv := armInv run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  have rel := agree fr ren input.arity input.closed ids
  have len := count.trans input.count.symm
  refine ⟨stable fr _ _ _,inv.count.trans len,?_,?_,?_⟩
  · intro j r ty atR atT
    obtain ⟨z,en,hr,ref,slot,own⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    have lt : j < arm.valTypes.length := by
      rw [len]; exact (List.getElem?_eq_some_iff.mp atR).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,test⟩ := inv.value j _ gv
    cases get.symm.trans atT
    have good := entryValue (g := g) (cur := atView t deps j r) own input.sat
      ((listGet_eq ..).trans gv) slot
    have cl := ((armClosed ok).1 _ (List.mem_append_left _ (List.mem_of_getElem? gv))).2
    rw [← storedVal] at good
    have post := rel.val rfl cl good
    rw [callerVal] at post
    exact ⟨z,hr,dependent (View.le_join_left _ _) test post⟩
  · intro z mem
    rw [inv.zero] at mem
    obtain ⟨v,m,rfl⟩ := mem_map_elim mem
    obtain ⟨_,ext,_,wits⟩ := input.sat.payload
    have cl := ((armClosed ok).1 v (List.mem_append_right _ m)).2
    have good : GoodVal p g s.heap (stored e).inst t.curView t.curView ((stored e).val v) .zeroSlot := by
      rw [storedVal]
      refine ⟨(wits v m).mono_log ext,?_⟩
      have zero := (armFacts ok).2.1 v m
      cases v <;> first | cases zero; trivial | trivial
    have post := rel.val rfl cl good
    rw [callerVal] at post; exact post
  obtain ⟨cs,op⟩ := input.transfer
  refine ⟨_,?_,op⟩
  rw [inv.capList ok (enter a.inst e arm q)]
  apply rel.capList rfl (armClosed ok).2
  have eq : ∀ us : List (CapTy PackPool), us.map (stored e).cap = us.map (CapTy.mapPool e.ref) := by
    intro us; induction us with
    | nil => rfl
    | cons c us ih => rw [List.map_cons,List.map_cons,storedCap,ih]
  rw [eq]; exact cs

theorem roOut {rest pool} (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (count : arm.valTypes.length = pd.slotCount)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps (.ro pool) x e rest)
    (fr : Fresh a.ctx.names q)
    (run : roArmTypes env pool ps arm q deps = some (vals,zeros,caps)) :
    Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
  have proj := roArmTypes_sound run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  obtain ⟨eq,closed,pid,hp,outer⟩ := input.transfer
  have st := stable fr a.inst e arm
  have rel : Phi.Rel (enter a.inst e arm q) e arm ps q pool pid := by
    refine ⟨?_,(args st input.closed).trans ids,fun _ => pos fr proj.positions.symm,
      fun _ => pack fr proj.packs.symm⟩
    rw [Inst.poolId,st.evalPoolRef closed]; exact hp
  have len := count.trans input.count.symm
  have atSlot (j : Nat) r (atR : slots[j]? = some r) :
      ∃ z, t.regs.find? r = some z ∧ listGet e.slotVals j = some z ∧
        Phi.AtView p g s.heap pid (atView t deps j r) e pd arm := by
    obtain ⟨z,en,hr,ref,get,_,look,frozen⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hp.symm.trans look
    exact ⟨z,hr,get,outer,frozen outer.live,input.sat⟩
  refine ⟨st,(mapM_inv proj.values).1.trans (List.length_zipIdx.trans len),?_,?_,?_⟩
  · intro j r ty atR atT
    have lt : j < arm.valTypes.length := by
      rw [len]; exact (List.getElem?_eq_some_iff.mp atR).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,step⟩ := proj.atIndex gv
    cases get.symm.trans atT
    obtain ⟨z,hr,slot,av⟩ := atSlot _ _ atR
    exact ⟨z,hr,Phi.project rel av wf ok gv slot step rfl⟩
  · intro z mem
    exact Phi.witnesses rel input.sat ok proj.witnesses z mem
  rw [proj.caps,eq]; exact ⟨.empty,.nil,PCM.op_unit_left _⟩

def binds (x : Ctx) (q : NomQuant) (vs zs cs : List Nat) (args : List V × List V × List C) :
    Option Ctx := do
  let y ← x.fresh q
  let y ← y.bindVs vs args.1
  let y ← y.bindVs zs args.2.1
  y.bindCs cs args.2.2

def projectArm (env : Env) (arm : PackArm) (ps : List PoolRef) (q : NomQuant)
    (deps : List Bool) (owner : PackOwner PoolRef) : Option (List V × List V × List C) :=
  match owner with
  | .own => do armTypes ps arm (← rename arm.existsQuant q) deps
  | .ro pool => roArmTypes env pool ps arm q deps

theorem openInv {cs} (edge : memory env x (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ∃ pd arm deps owner mid vals zeros caps, env.packIndex.get k = some pd ∧
      pd.disc = .unit ∧ pd.arms = [arm] ∧
      packIn x pd k ps pv none slots tok = some (deps,owner,mid) ∧
      projectArm env arm ps q deps owner = some (vals,zeros,caps) ∧
      binds mid q vs zs cs (vals,zeros,caps) = some y := by
  rw [memory] at edge
  obtain ⟨pd,get,step⟩ := option_bind_some edge
  cases hd : pd.disc <;> rw [hd] at step <;> try cases step
  cases ha : pd.arms with
  | nil => rw [ha] at step; cases step
  | cons arm xs =>
    rw [ha] at step
    cases xs with
    | cons => cases step
    | nil =>
      obtain ⟨⟨deps,o,mid⟩,inp,run⟩ := option_bind_some step
      have out : (projectArm env arm ps q deps o >>= binds mid q vs zs cs) = some y := by
        cases o with
        | ro => exact run
        | own =>
          obtain ⟨w,ren,run⟩ := option_bind_some run
          rw [projectArm,ren]; exact run
      obtain ⟨⟨vals,zeros,caps⟩,proj,bind⟩ := option_bind_some out
      exact ⟨pd,arm,deps,o,mid,vals,zeros,caps,get,hd,ha,inp,proj,bind⟩

end Opening

/-! ## The register image of the package operations -/
namespace Port

structure Dense (start stop : Nat) (ds : List Nat) : Prop where
  unique : ds.Nodup
  bounds : ∀ d ∈ ds, start ≤ d ∧ d < stop

theorem seq {α} {f : Nat → α → V} {xs : List (Nat × α)}
    (bind : xs.foldlM (fun x z => x.bindV z.1 (f z.1 z.2)) x = some y) :
    Dense x.vs.size y.vs.size (xs.map Prod.fst) := by
  induction xs generalizing x with
  | nil => exact ⟨.nil,fun _ m => nomatch m⟩
  | cons z xs ih =>
    rw [List.foldlM_cons] at bind
    obtain ⟨u,first,run⟩ := option_bind_some bind
    have tail := ih run
    have eq := (Ctx.bindV_inv first).1
    have size := Ctx.bindV_size first
    have bigger : ∀ d ∈ xs.map Prod.fst, z.1 < d := by
      intro d m; rw [eq]; exact Nat.le_trans (Nat.le_of_eq size.symm) (tail.bounds d m).1
    have endLe : ∀ {w y : Ctx} {xs : List (Nat × α)},
        xs.foldlM (fun x z => x.bindV z.1 (f z.1 z.2)) w = some y → w.vs.size ≤ y.vs.size := by
      intro w y xs
      induction xs generalizing w with
      | nil => intro e; cases e; exact Nat.le_refl _
      | cons a xs ih =>
        intro run
        rw [List.foldlM_cons] at run
        obtain ⟨b,hb,rest⟩ := option_bind_some run
        exact Nat.le_trans (by rw [Ctx.bindV_size hb]; exact Nat.le_succ _) (ih rest)
    rw [List.map_cons]
    refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (bigger _ m),tail.unique⟩,?_⟩
    intro d m
    rcases List.mem_cons.mp m with rfl|m
    · rw [eq]; exact ⟨Nat.le_refl _,Nat.le_trans (Nat.le_of_eq size.symm) (endLe run)⟩
    exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq size.symm) (tail.bounds d m).1),(tail.bounds d m).2⟩

theorem bound (run : x.bindVs ds vals = some y) : Dense x.vs.size y.vs.size ds := by
  obtain ⟨_,gd,step⟩ := option_bind_some run
  have eq := Nat.beq_eq.mp (guarded gd)
  have out := seq (f := fun _ v => v) (xs := ds.zip vals) step
  have fst : (ds.zip vals).map Prod.fst = ds := by
    clear out run gd step
    induction ds generalizing vals with
    | nil => rfl
    | cons d ds ih =>
      cases vals with
      | nil => cases eq
      | cons v vals => rw [List.zip_cons_cons,List.map_cons,ih (Nat.succ.inj eq)]
  rw [fst] at out; exact out

def transfer (t : ThreadState) (regs : RegEnv) (z : Nat × Nat) : Option RegEnv := do
  return regs.insert z.1 (← t.regs.find? z.2)

def copyDep (t : ThreadState) (dep : RegDep t.acqView) (z : Nat × Nat) :=
  dep.set z.1 (t.deps.get z.2) (t.deps.get_le z.2)

theorem fold {regs out : RegEnv} (dep : RegDep t.acqView)
    (run : (ds.zip vs).foldlM (transfer t) regs = some out) (nd : ds.Nodup) :
    let after := (ds.zip vs).foldl (copyDep t) dep
    (∀ d, d ∉ ds → out.find? d = regs.find? d ∧ after.get d = dep.get d) ∧
    ∀ (j : Nat) d r, ds[j]? = some d → vs[j]? = some r →
      out.find? d = t.regs.find? r ∧ after.get d = t.deps.get r := by
  induction ds generalizing regs dep vs with
  | nil =>
    cases run; exact ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ h => nomatch h⟩
  | cons d ds ih =>
    cases vs with
    | nil => cases run; exact ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ h => nomatch h⟩
    | cons r vs =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨_,get,rest⟩ := option_bind_some run
      obtain ⟨z,hr,eq⟩ := option_bind_some get; cases eq
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨kept,put⟩ := ih (copyDep t dep (d,r)) rest tail
      rw [List.zip_cons_cons,List.foldl_cons]
      constructor
      · intro k ne
        have diff : k ≠ d := fun eq => ne (List.mem_cons.mpr (.inl eq))
        obtain ⟨a,b⟩ := kept k (fun m => ne (.tail _ m))
        exact ⟨a.trans (SortedMap.find?_insert_ne _ _ diff),b.trans (RegDep.get_other _ diff _ _)⟩
      intro j k l atD atR
      cases j with
      | zero =>
        cases atD; cases atR
        obtain ⟨a,b⟩ := kept d no
        exact ⟨a.trans ((SortedMap.find?_insert_same ..).trans hr.symm),b.trans (RegDep.get_set ..)⟩
      | succ j => exact put j _ _ atD atR

theorem moved (run : t.moves ds vs = some u) (nd : ds.Nodup) :
    u.curView = t.curView ∧ ∀ (j : Nat) d r, ds[j]? = some d → vs[j]? = some r →
      u.regs.find? d = t.regs.find? r ∧ u.effView d = t.effView r := by
  obtain ⟨_,_,step⟩ := option_bind_some run
  obtain ⟨out,movesRun,eq⟩ := option_bind_some step; cases eq
  refine ⟨rfl,?_⟩
  intro j d r atD atR
  obtain ⟨a,b⟩ := (fold (vs := vs) (regs := t.regs) (out := out) t.deps movesRun nd).2 j d r atD atR
  exact ⟨a,congrArg t.curView.join b⟩

theorem filled (t : ThreadState) (ds : List Nat) (z : RawVal) :
    let out := ds.foldl (fun u d => u.set d z) t
    out.curView = t.curView ∧ (∀ d ∈ ds, out.regs.find? d = some z) ∧
      ∀ d, d ∉ ds → out.regs.find? d = t.regs.find? d ∧ out.effView d = t.effView d := by
  induction ds generalizing t with
  | nil => exact ⟨rfl,(fun _ m => nomatch m),fun _ _ => ⟨rfl,rfl⟩⟩
  | cons d ds ih =>
    obtain ⟨cur,put,kept⟩ := ih (t.set d z)
    refine ⟨cur,?_,?_⟩
    · intro k m
      rcases List.mem_cons.mp m with rfl|m
      · by_cases inside : ds.contains k = true
        · exact put _ (containsNat.mp inside)
        exact (kept _ (fun m => inside (containsNat.mpr m))).1.trans (SortedMap.find?_insert_same ..)
      exact put _ m
    intro k ne
    have diff : k ≠ d := fun eq => ne (List.mem_cons.mpr (.inl eq))
    obtain ⟨reg,view⟩ := kept k (fun m => ne (.tail _ m))
    refine ⟨reg.trans (SortedMap.find?_insert_ne _ _ diff),view.trans ?_⟩
    dsimp only [ThreadState.effView,ThreadState.set,RegDep.get,RegDep.erase]
    rw [SortedMap.find?_erase_ne _ diff]

def Holds (p : Prog) (g : ConcGhost) (h : ViewHeap) (i : Inst) (t : ThreadState) (d : Nat) (ty : V) :=
  ∃ z, t.regs.find? d = some z ∧ GoodVal p g h i t.curView (t.effView d) ty z

def Ports (p : Prog) (g : ConcGhost) (h : ViewHeap) (i : Inst) (t : ThreadState)
    (ds : List Nat) (ts : List V) :=
  ∀ (j : Nat) d ty, ds[j]? = some d → ts[j]? = some ty → Holds p g h i t d ty

open Opening in
theorem unpackImage {cs rest}
    (unpack : t.unpack slots vs zs = some u)
    (bind : binds x q vs zs cs (vals,zeros,caps) = some y)
    (out : Output p g s t a slots i vals zeros caps rest) :
    u.curView = t.curView ∧ Ports p g s.heap i u vs vals ∧ Ports p g s.heap i u zs zeros := by
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨_,first,bind⟩ := option_bind_some bind
  obtain ⟨_,last,_⟩ := option_bind_some bind
  have size := (Ctx.bindVs_inv first).1.trans out.count
  rw [ThreadState.unpack,size,List.take_length] at unpack
  obtain ⟨m,move,eq⟩ := option_bind_some unpack; cases eq
  have left := bound first
  have right := bound last
  obtain ⟨same,put⟩ := moved move left.unique
  obtain ⟨cur,set,kept⟩ := filled m zs .zeroSlot
  refine ⟨cur.trans same,?_,?_⟩
  · intro j d ty atD atT
    have lt : j < slots.length := by
      rw [← size]; exact (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
    have atR := List.getElem?_eq_getElem lt
    obtain ⟨z,hr,sat,vis⟩ := out.values _ _ _ atR atT
    obtain ⟨reg,view⟩ := put _ _ _ atD atR
    obtain ⟨rd,eff⟩ := kept d (fun m => Nat.not_lt_of_ge (right.bounds _ m).1
      (left.bounds _ (List.mem_of_getElem? atD)).2)
    refine ⟨z,rd.trans (reg.trans hr),sat,?_⟩
    rw [cur,same,eff,view]; exact vis
  intro j d ty atD atT
  obtain ⟨sat,vis⟩ := out.witnesses ty (List.mem_of_getElem? atT)
  refine ⟨_,set d (List.mem_of_getElem? atD),sat,?_⟩
  rw [cur,same]
  unfold ThreadState.effView
  rw [cur,same]
  exact vis.mono (View.refl _) (View.le_join_left _ _)

theorem slotsDistinct {tag tok} (run : packOut x pd k ps pv tag slots tok false = some y) :
    slots.Nodup ∧ ∀ d ∈ tag.toList, d ∉ slots := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨mid,bind,run⟩ := option_bind_some run
  obtain ⟨_,more,_⟩ := option_bind_some run
  have dense := seq (f := fun _ j => .packSlot k ps pv j false .own) (xs := slots.zipIdx) more
  have eq (xs : List Nat) (n) : (xs.zipIdx n).map Prod.fst = xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
  rw [eq] at dense
  refine ⟨dense.unique,?_⟩
  cases tag with
  | none => intro _ m; cases m
  | some d =>
    intro j m mem
    cases List.mem_singleton.mp m
    obtain ⟨_,first,done⟩ := option_bind_some bind; cases done
    have ge := (dense.bounds _ mem).1
    rw [Ctx.bindV_size first,(Ctx.bindV_inv first).1] at ge
    exact Nat.not_succ_le_self _ ge

private theorem separate {n} (nd : slots.Nodup) :
    (slots.take n).Nodup ∧ ∀ d ∈ slots.take n, d ∉ slots.drop n := by
  induction slots generalizing n with
  | nil => exact ⟨(by rw [List.take_nil]; exact .nil),by rw [List.take_nil]; intro _ m; cases m⟩
  | cons d ds ih =>
    cases n with
    | zero => exact ⟨.nil,fun _ m => nomatch m⟩
    | succ n =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨uniq,apart⟩ := ih (n := n) tail
      rw [List.take_succ_cons,List.drop_succ_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun m => no (List.mem_of_mem_take m),uniq⟩,?_⟩
      intro k m
      rcases List.mem_cons.mp m with rfl|m
      · exact fun m => no (List.mem_of_mem_drop m)
      exact apart k m

def finish (t : ThreadState) (slots : List Nat) (n : Nat) (tag : Option Nat) (j : Nat) : ThreadState :=
  let pad := (slots.drop n).foldl (fun u d => u.set d (.word 0)) t
  tag.elim pad (fun d => pad.number d j)

theorem packImage {tag tok xs} (bind : packOut x pd k ps pv tag slots tok false = some y)
    (read : vs.mapM t.regs.find? = some xs)
    (move : t.moves (slots.take vs.length) vs = some u)
    (len : slots.length = pd.slotCount) :
    let out := finish u slots vs.length tag j
    out.curView = t.curView ∧ (∀ d ∈ tag.toList, out.regs.find? d = some (.word (UInt64.ofNat j))) ∧
    ∀ (idx : Nat) d, slots[idx]? = some d →
      out.regs.find? d = (xs ++ List.replicate (pd.slotCount-xs.length) (.word 0))[idx]? := by
  obtain ⟨nd,fresh⟩ := slotsDistinct bind
  obtain ⟨uniq,apart⟩ := separate (n := vs.length) nd
  obtain ⟨same,put⟩ := moved move uniq
  let pad := (slots.drop vs.length).foldl (fun m d => m.set d (.word 0)) u
  obtain ⟨cur,set,kept⟩ := filled u (slots.drop vs.length) (.word 0)
  have size := (mapM_inv read).1
  have values (idx : Nat) d (get : slots[idx]? = some d) :
      pad.regs.find? d = (xs ++ List.replicate (pd.slotCount-xs.length) (.word 0))[idx]? := by
    have top : idx < pd.slotCount := by
      rw [← len]; exact (List.getElem?_eq_some_iff.mp get).elim fun h _ => h
    by_cases lt : idx < vs.length
    · have atD : (slots.take vs.length)[idx]? = some d := by
        rw [List.getElem?_take,ite_eq_left lt]; exact get
      have atR := List.getElem?_eq_getElem lt
      obtain ⟨_,atZ,eq⟩ := (mapM_inv read).2 _ _ atR
      rw [List.getElem?_append_left (by rw [size]; exact lt),atZ]
      exact (kept _ (apart _ (List.mem_of_getElem? atD))).1.trans ((put _ _ _ atD atR).1.trans eq)
    have ge := Nat.le_of_not_gt lt
    have mem : (slots.drop vs.length)[idx-vs.length]? = some d := by
      rw [List.getElem?_drop,Nat.add_sub_of_le ge]; exact get
    rw [List.getElem?_append_right (by rw [size]; exact ge),List.getElem?_replicate,size,
      ite_eq_left (Nat.sub_lt_sub_right ge top)]
    exact set _ (List.mem_of_getElem? mem)
  cases tag with
  | none => exact ⟨cur.trans same,(fun _ m => nomatch m),values⟩
  | some z =>
    refine ⟨cur.trans same,?_,?_⟩
    · intro d m; cases List.mem_singleton.mp m; exact SortedMap.find?_insert_same ..
    intro idx d get
    have ne : d ≠ z := by
      intro eq; subst d; exact fresh _ (.head _) (List.mem_of_getElem? get)
    exact (SortedMap.find?_insert_ne _ _ ne).trans (values _ _ get)

def withPack (i : Inst) (g : ConcGhost) (pv : Nat) := i.setNom .pack pv g.log.length

structure Packed (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (i : Inst)
    (k : Nat) (ps : List PoolRef) (pv : Nat) (tag : Option Nat) (slots : List Nat)
    (tok : Option Nat) (e : PackEntry) : Prop where
  ref : LogRef g.log i k ps pv e
  tagValue : ∀ d ∈ tag.toList, Holds p g s.heap i t d (.packTag k ps pv .own)
  values : ∀ (j : Nat) d, slots[j]? = some d → Holds p g s.heap i t d (.packSlot k ps pv j false .own)
  token : ∀ d ∈ tok.toList, Resource p g s.heap t.tid t.frameId t.curView i (.packCap k ps pv) e.innerWorld
  copy : tok = none → e.innerWorld = .empty

theorem packed {tag tok xs}
    (bind : packOut x pd k ps pv tag slots tok false = some y)
    (read : vs.mapM t.regs.find? = some xs)
    (move : t.moves (slots.take vs.length) vs = some u)
    (len : slots.length = pd.slotCount) (args : ps.mapM i.poolId = some e.pools)
    (pid : e.pid = k) (armIdx : e.armIdx = j) (lt : j < p.wordWidth.maxAddr)
    (eq : e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0))
    (sat : ConcEntrySat p s.heap.raw g.pools (recordEntry g e).log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms (recordEntry g e).log t.curView e)
    (cs : Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld) :
    Packed p (recordEntry g e) s (finish u slots vs.length tag j) (withPack i g pv)
      k ps pv tag slots tok e := by
  have ref : LogRef (recordEntry g e).log (withPack i g pv) k ps pv e := by
    refine ⟨_,Inst.evalNom_set_same ..,?_,pid,args⟩
    change listGet (g.log ++ [e]) g.log.length = some e
    rw [listGet_eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  obtain ⟨cur,tags,vals⟩ := packImage (j := j) bind read move len
  obtain ⟨_,gd,_⟩ := option_bind_some bind
  have token := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).2
  have same : (finish u slots vs.length tag j).tid = t.tid ∧
      (finish u slots vs.length tag j).frameId = t.frameId := by
    have pad (m : ThreadState) (ds : List Nat) :
        let b := ds.foldl (fun u d => u.set d (.word 0)) m
        b.tid = m.tid ∧ b.frameId = m.frameId := by
      induction ds generalizing m with
      | nil => exact ⟨rfl,rfl⟩
      | cons d ds ih => exact ih (m.set d (.word 0))
    obtain ⟨_,_,step⟩ := option_bind_some move
    obtain ⟨_,_,done⟩ := option_bind_some step; cases done
    cases tag <;> exact pad _ _
  refine ⟨ref,?_,?_,?_,?_⟩
  · intro d m
    have hd := armIdx.trans (UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le lt p.wordWidth.maxAddr_le_u64)).symm
    refine ⟨_,tags _ m,⟨e,ref.toDom,hd,(Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt)⟩,e,ref.toDomAt,hd,?_⟩
    rw [cur]; exact own
  · intro idx d get
    have lt : idx < e.slotVals.length := by
      rw [sat.count,← len]; exact (List.getElem?_eq_some_iff.mp get).elim fun h _ => h
    have hz := List.getElem?_eq_getElem lt
    have slot := (listGet_eq ..).trans hz
    refine ⟨_,(vals _ _ get).trans (by rw [← eq]; exact hz),⟨e,ref.toDom,slot⟩,
      e,ref.toDomAt,slot,?_⟩
    rw [cur]; exact own
  · intro d m
    rw [same.1,same.2,cur]
    refine .packCap ref sat ?_ cs own
    cases tok with
    | none => cases m
    | some => cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
  intro absent; subst tok
  apply sat.cartesian
  cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
end Port

/-! ## Completing the caller's partial pool interpretation

As in SoundnessPureGhost's pool-name argument, an unused parameter may still
be unassigned. Fill only missing keys before recording the exact log reference.
The old register, stack, and capability witnesses continue to hold. -/
namespace Completion
variable {log : PackLog}

private theorem unmap {α β} {v : Option α} {f : α → β} {b}
    (eq : v.map f = some b) : ∃ a, v = some a ∧ f a = b := by
  cases v with
  | none => cases eq
  | some a => exact ⟨_,rfl,Option.some.inj eq⟩

variable {Γ : NomScope} {i : Inst} {m : SortedMap Nat Nat} {pr : PoolRef} {pid : Nat}
    {ty : E} {u : ElemTy Nat} {w : WorldPerm} {cur : View}

private def adopt (i : Inst) (m : SortedMap Nat Nat) : Inst :=
  {i with noms := {i.noms with pool := m}}

private structure Extends (Γ : NomScope) (i : Inst) (m : SortedMap Nat Nat) : Prop where
  old : ∀ r n, Γ.memNom .pool r = true → i.noms.pool.find? r = some n → m.find? r = some n
  defined : ∀ r n, i.noms.pool.find? r = some n → ∃ k, m.find? r = some k

private theorem Extends.pool (e : Extends Γ i m) (cl : Γ.closedPoolRef pr = true)
    (id : i.poolId pr = some pid) : (adopt i m).poolId pr = some pid := by
  cases pr with
  | static => exact id
  | var r =>
    cases get : i.evalNom .pool r with
    | none => rw [Inst.poolId,Inst.evalPoolRef,get] at id; cases id
    | some n =>
      have hit : (adopt i m).evalNom .pool r = some n := e.old r n cl get
      rw [Inst.poolId,Inst.evalPoolRef,hit]
      rw [Inst.poolId,Inst.evalPoolRef,get] at id
      exact id

private theorem Extends.pools {ps qs} (e : Extends Γ i m) (cl : List.all ps Γ.closedPoolRef = true)
    (h : ps.mapM i.poolId = some qs) : ps.mapM (adopt i m).poolId = some qs := by
  induction ps generalizing qs with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨hd,tl⟩ := (Bool.and_eq_true _ _).mp cl
    rw [Verify.mapM_cons] at h ⊢
    obtain ⟨_,key,rest⟩ := option_bind_some h
    obtain ⟨_,ids,eq⟩ := option_bind_some rest
    rw [e.pool hd key,Option.bind_eq_bind,Option.bind_some,ih tl ids]
    exact eq

private theorem Extends.elem (e : Extends Γ i m) (cl : ty.closedIn Γ = true)
    (res : resolveElem i.poolId ty = some u) : resolveElem (adopt i m).poolId ty = some u := by
  cases ty with
  | bits => exact res
  | _ =>
    obtain ⟨_,ids,eq⟩ := option_bind_some res
    rw [resolveElem,e.pools cl ids]
    exact eq

private theorem Extends.ref {k ps pv en} (e : Extends Γ i m) (cl : List.all ps Γ.closedPoolRef = true)
    (r : LogRef log i k ps pv en) : LogRef log (adopt i m) k ps pv en := by
  obtain ⟨j,h,get,eq,ids⟩ := r
  exact ⟨j,h,get,eq,e.pools cl ids⟩

private theorem Extends.span {c l h r heap} (e : Extends Γ i m) (cl : ty.closedIn Γ = true)
    (sp : Span p heap i ty c l h r u) : Span p heap (adopt i m) ty c l h r u :=
  ⟨sp.1,e.elem cl sp.2.1,sp.2.2⟩

private theorem Extends.link {cap} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (lk : CapLinked p.wordWidth s.heap g.pools g.atoms i cur cap) :
    CapLinked p.wordWidth s.heap g.pools g.atoms (adopt i m) cur cap := by
  cases cap with
  | poolCap =>
    obtain ⟨_,key,more⟩ := lk
    exact ⟨_,e.pool ((Bool.and_eq_true _ _).mp cl).1 key,more⟩
  | poolDead =>
    obtain ⟨_,pe,key,more⟩ := lk
    exact ⟨_,pe,e.pool cl key,more⟩
  | reclaim =>
    obtain ⟨_,pe,_,r,key,get,res,more⟩ := lk
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    obtain ⟨⟨⟨pool,elem⟩,_⟩,_⟩ := cl
    exact ⟨_,pe,_,r,e.pool pool key,get,e.elem elem res,more⟩
  | atomic atTy =>
    obtain ⟨k,b,r,get,br,loc,off,width,shape⟩ := lk
    refine ⟨k,b,r,get,br,loc,off,width,?_⟩
    cases atTy with
    | ptr =>
      obtain ⟨qs,ids,eq⟩ := shape
      exact ⟨qs,e.pools ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 ids,eq⟩
    | _ => exact shape
  | _ => trivial

private theorem Extends.share {q} (_e : Extends Γ i m) (cl : ShareExpr.varsIn Γ.shares q = true) :
    (adopt i m).evalShare q = i.evalShare q := by
  have st : InstStable {shares := Γ.shares} (adopt i m) i :=
    ⟨fun sort n h => (by cases sort <;> cases h),fun _ _ => rfl,fun _ _ => rfl⟩
  exact st.evalShare cl

private theorem Extends.den {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (den : denoteFlatCap p.wordWidth i tid frame cap = some w) :
    denoteFlatCap p.wordWidth (adopt i m) tid frame cap = some w := by
  cases cap <;> try exact den
  case effect effect => cases effect <;> exact den
  case poolDead =>
    obtain ⟨_,key,eq⟩ := option_bind_some den
    rw [denoteFlatCap,e.pool cl key]; exact eq
  case poolCap _ q _ =>
    obtain ⟨_,key,eq⟩ := option_bind_some den
    obtain ⟨pr,cl⟩ := (Bool.and_eq_true _ _).mp cl
    rw [denoteFlatCap,e.pool pr key,Option.bind_eq_bind,Option.bind_some]
    cases q with
    | imm => exact eq
    | share => dsimp only [Inst.readMode]; rw [e.share cl]; exact eq
  case «opaque» =>
    rw [denoteFlatCap,e.share cl]; exact den
  case atomic =>
    obtain ⟨_,br,rest⟩ := option_bind_some den
    obtain ⟨_,guard,rest⟩ := option_bind_some rest
    have same := e.share ((Bool.and_eq_true _ _).mp cl).2
    rw [denoteFlatCap,show (adopt i m).byteRange _ _ _ = _ from br,
      Option.bind_eq_bind,Option.bind_some,guard,Option.bind_eq_bind,Option.bind_some,same]
    exact rest
  case reclaim _ _ _ _ _ perm =>
    obtain ⟨_,br,rest⟩ := option_bind_some den
    obtain ⟨_,key,rest⟩ := option_bind_some rest
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    rw [denoteFlatCap,show (adopt i m).byteRange _ _ _ = _ from br,
      Option.bind_eq_bind,Option.bind_some,e.pool cl.1.1.1 key,Option.bind_eq_bind,Option.bind_some]
    cases perm with
    | uninit => exact rest
    | read q =>
      cases q with
      | imm => exact rest
      | share =>
        dsimp only [Inst.flatMode,Inst.readMode]
        rw [e.share cl.2]; exact rest
  case mem ty _ _ _ perm =>
    cases perm with
    | uninit => cases ty <;> exact den
    | read q =>
      cases q with
      | imm => cases ty <;> exact den
      | share =>
        have same := e.share ((Bool.and_eq_true _ _).mp cl).2
        cases ty <;> first | exact den | (dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]; rw [same]; exact den)
  all_goals
    rename_i perm
    cases perm with
    | uninit => exact den
    | read q =>
      cases q with
      | imm => exact den
      | share =>
        dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]
        rw [e.share ((Bool.and_eq_true _ _).mp cl).2]; exact den

private theorem Extends.flat {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (den : denoteFlatCap p.wordWidth i tid frame cap = some w) (sat : FlatSat p s.heap.raw i cap) :
    FlatSat p s.heap.raw (adopt i m) cap := by
  cases cap <;> try exact sat
  case mem ty _ _ _ perm =>
    cases perm with
    | uninit =>
      obtain ⟨r,u,sp⟩ := sat
      exact ⟨r,u,e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp⟩
    | read => exact sat
  case poolCap =>
    obtain ⟨_,key,_⟩ := option_bind_some den
    have key' := e.pool ((Bool.and_eq_true _ _).mp cl).1 key
    intro eq
    rw [Inst.poolId,eq] at key'
    cases key'
    apply sat
    rw [Inst.poolId] at key
    obtain ⟨r,get,eq'⟩ := unmap key
    cases r with
    | static => exact get
    | var => cases eq'
  case poolDead pr =>
    obtain ⟨n,h⟩ := sat
    have id := e.pool (pid := n+1) cl (by rw [Inst.poolId,h]; rfl)
    rw [Inst.poolId] at id
    obtain ⟨r,get,eq⟩ := unmap id
    cases r with
    | static => cases eq
    | var => exact ⟨_,get⟩
  case reclaim pr =>
    obtain ⟨⟨n,h⟩,rest⟩ := sat
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    have id := e.pool (pid := n+1) cl.1.1.1 (by rw [Inst.poolId,h]; rfl)
    rw [Inst.poolId] at id
    obtain ⟨r,get,eq⟩ := unmap id
    cases r with
    | static => cases eq
    | var => exact ⟨⟨_,get⟩,rest⟩

private theorem Extends.res {cap tid frame R} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (vis : CapVis p s.heap g.pools g.atoms log R tid frame cur i cap w) :
    CapVis p s.heap g.pools g.atoms log R tid frame cur (adopt i m) cap w := by
  cases vis with
  | flat den sat lk ok =>
    exact .flat (e.den cl den) (e.flat (s := s) cl den sat) (e.link (s := s) (g := g) cl lk) ok
  | copy sp cp rd elems =>
    obtain ⟨both,sh⟩ := (Bool.and_eq_true _ _).mp cl
    refine .copy (e.span ((Bool.and_eq_true _ _).mp both).1 sp) cp ?_ elems
    rename_i q
    cases q with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [e.share sh]
      exact rd
  | own sp lin elems op =>
    exact .own (e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp) lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimCopy (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimOwn (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) lin elems seen inner
  | packCap ref sat lin caps own =>
    exact .packCap (e.ref ((Bool.and_eq_true _ _).mp cl).2 ref) sat lin caps own

private theorem Extends.list {xs : CapPorts} {tid frame R} (e : Extends Γ i m)
    (cl : ∀ k c, (k,c) ∈ xs → c.closedIn Γ = true)
    (vis : CapListVis p s.heap g.pools g.atoms log R tid frame cur i (xs.map Prod.snd) w) :
    CapListVis p s.heap g.pools g.atoms log R tid frame cur (adopt i m) (xs.map Prod.snd) w := by
  induction xs generalizing w with
  | nil => cases vis; exact .nil
  | cons h xs ih =>
    cases vis with
    | cons hd tl op =>
      exact .cons (e.res (s := s) (g := g) (cl h.1 h.2 (.head _)) hd)
        (ih (fun _ _ m => cl _ _ (.tail _ m)) tl) op

private theorem Extends.eval (e : Extends Γ i m) (cl : Γ.closedPoolRef pr = true)
    (id : i.poolId pr = some pid) : (adopt i m).evalPoolRef pr = i.evalPoolRef pr := by
  have id' := e.pool cl id
  obtain ⟨r,get,eq⟩ := unmap id
  obtain ⟨r',get',eq'⟩ := unmap id'
  have same := eq.trans eq'.symm
  rw [get,get']
  cases r <;> cases r' <;> cases same <;> rfl

private theorem closure_pools {ps args formals xs idx}
    (arg : ListMatches (ClosureArg formals ((pr,idx)::xs)) args ps)
    (cl : (Γ.closedPoolRef pr && xs.all (fun e => Γ.closedPoolRef e.1)) = true) :
    ps.all Γ.closedPoolRef = true := by
  induction args generalizing ps with
  | nil => cases ps <;> first | rfl | cases arg
  | cons a args ih =>
    cases ps with
    | nil => cases arg
    | cons q ps =>
      refine (Bool.and_eq_true _ _).mpr ⟨?_,ih arg.2⟩
      rcases arg.1 with ⟨_,rfl⟩ | ⟨_,_,_,_,m,_,rfl⟩
      · rfl
      exact allTrue.mp (show ((pr,idx)::xs).all (fun e => Γ.closedPoolRef e.1) = true from cl) _ m

private theorem Extends.value {v z eff} (e : Extends Γ i m) (cl : ValTy.closedIn Γ v = true)
    (sat : ConcValSat p s.heap.raw g.pools log i v z)
    (vis : ValVisible p s.heap g.pools g.atoms log i cur eff v z) :
    ConcValSat p s.heap.raw g.pools log (adopt i m) v z ∧
    ValVisible p s.heap g.pools g.atoms log (adopt i m) cur eff v z := by
  cases v
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,vis⟩
  all_goals cases z <;> first | exact ⟨sat,vis⟩ | contradiction | skip
  case ptr.ptr ty owner _ _ _ _ =>
    cases owner with
    | cell => exact ⟨sat,vis⟩
    | pool =>
      obtain ⟨⟨ct,cp⟩,_⟩ := (by simpa only [ValTy.closedIn,Bool.and_eq_true] using cl : _ ∧ _)
      obtain ⟨_,stop,_,id,left,right,res,back⟩ := vis
      obtain ⟨b,h,a,n,get,own,rest⟩ := sat
      refine ⟨⟨b,h,a,n,get,?_,rest⟩,_,stop,_,e.pool cp id,left,right,e.elem ct res,back⟩
      change (match (adopt i m).evalPoolRef _ with
        | some .static => b.isStatic = true | some (.var _) => True | none => False)
      rw [e.eval cp id]; exact own
  case closure.ptr =>
    have cp := ((Bool.and_eq_true _ _).mp cl).1
    obtain ⟨_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,id,spec,res,al,back⟩ := vis
    obtain ⟨blk,get,lt,owner⟩ := sat
    refine ⟨⟨blk,get,lt,?_⟩,_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,e.pool cp id,
      spec,?_,al,back⟩
    · change (match (adopt i m).evalPoolRef _ with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      rw [e.eval cp id]; exact owner
    apply e.elem _ res
    exact closure_pools spec.argsMap cl
  all_goals
    obtain ⟨en,ref,eq,rest⟩ := vis
    simp only [ValTy.closedIn,Bool.and_eq_true] at cl
    have r := e.ref cl.1.2 ref.toLogRef
    first | refine ⟨⟨en,r.toDom,eq⟩,en,r.toDomAt,eq,?_⟩ |
      refine ⟨⟨en,r.toDom,eq,(by obtain ⟨_,_,_,lt⟩ := sat; exact lt)⟩,en,r.toDomAt,eq,?_⟩
    split at rest
    · exact rest
    obtain ⟨_,id,fr⟩ := rest
    exact ⟨_,e.pool cl.2 id,fr⟩

private theorem Extends.active (e : Extends a.ctx.names a.inst m)
    (act : Active p types s.heap log g.pools g.atoms t a) :
    Active p types s.heap log g.pools g.atoms t {a with inst := adopt a.inst m} := by
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,⟨?_,act.realizes.2⟩,?_,
    e.list (s := s) (g := g) (fun _ _ h => act.capsClosed _ _ (Ctx.mem_liveCaps.mp h)) act.resources,
    fun _ _ h => e.link (s := s) (g := g) (act.capsClosed _ _ h) (act.linked _ _ h),act.stack⟩
  · intro sort v mem
    obtain ⟨n,get⟩ := act.realizes.1 _ _ mem
    cases sort <;> first | exact ⟨n,get⟩ | exact e.defined _ n get
  intro r v val
  obtain ⟨z,get,sat,vis⟩ := act.regsSat _ _ val
  exact ⟨z,get,e.value (s := s) (g := g) (act.valsClosed _ _ val) sat vis⟩

private theorem fill_pools (i : Inst) (Γ : NomScope) (rs : List PoolRef) :
    ∃ m, Extends Γ i m ∧ (∀ k n, i.noms.pool.find? k = some n → m.find? k = some n) ∧ ∀ r ∈ rs, ∃ n, (adopt i m).poolId r = some n := by
  suffices ∃ m : SortedMap Nat Nat, (∀ k n, i.noms.pool.find? k = some n → m.find? k = some n) ∧
      ∀ k, PoolRef.var k ∈ rs → ∃ n, m.find? k = some n by
    obtain ⟨m,kept,full⟩ := this
    refine ⟨m,⟨fun k n _ => kept k n,fun k n h => ⟨n,kept k n h⟩⟩,kept,?_⟩
    intro r mem
    cases r with
    | static => exact ⟨_,rfl⟩
    | var k =>
      obtain ⟨n,get⟩ := full _ mem
      have hit : (adopt i m).evalNom .pool k = some n := get
      rw [Inst.poolId,Inst.evalPoolRef,hit]
      cases n <;> exact ⟨_,rfl⟩
  induction rs with
  | nil => exact ⟨i.noms.pool,fun _ _ => id,fun _ h => nomatch h⟩
  | cons r rs ih =>
    obtain ⟨m,kept,full⟩ := ih
    cases r with
    | static =>
      refine ⟨m,kept,fun k h => full _ ?_⟩
      cases h with | tail _ h => exact h
    | var x =>
      cases get : m.find? x with
      | some n =>
        refine ⟨m,kept,fun k h => ?_⟩
        cases h with
        | head => exact ⟨_,get⟩
        | tail _ h => exact full _ h
      | none =>
        refine ⟨m.insert x 0,fun k n h => ?_,fun k h => ?_⟩
        · have ne : k ≠ x := by intro eq; subst k; rw [kept _ _ h] at get; cases get
          exact (SortedMap.find?_insert_ne _ _ ne).trans (kept _ _ h)
        by_cases eq : k = x
        · subst k; exact ⟨_,SortedMap.find?_insert_same ..⟩
        have mem : PoolRef.var k ∈ rs := (List.mem_cons.mp h).resolve_left
          (fun same => eq (PoolRef.var.inj same))
        obtain ⟨n,found⟩ := full k mem
        exact ⟨n,(SortedMap.find?_insert_ne _ _ eq).trans found⟩

theorem readyWithHandles (ctx : Context p types env ft g s t a w) (rs : List PoolRef) :
    ∃ i qs, (∀ v, i.evalNom .handle v = a.inst.evalNom .handle v) ∧ InstKeeps a.ctx.names a.inst i ∧
      Context p types env ft g s t {a with inst := i} w ∧
      (∀ r n, a.inst.poolId r = some n → i.poolId r = some n) ∧
      rs.mapM i.poolId = some qs := by
  obtain ⟨m,ext,keep,defined⟩ := fill_pools a.inst a.ctx.names rs
  let i := adopt a.inst m
  have act := ext.active (s := s) (g := g) ctx.act
  have old (r n) (get : a.inst.poolId r = some n) : i.poolId r = some n := by
    cases r with
    | static => exact get
    | var k =>
      rw [Inst.poolId_var] at get ⊢
      exact keep k n get
  have full : ∃ qs, rs.mapM i.poolId = some qs := by
    induction rs with
    | nil => exact ⟨[],rfl⟩
    | cons r rs ih =>
      obtain ⟨n,get⟩ := defined r (.head _)
      obtain ⟨qs,run⟩ := ih (fun u m => defined u (.tail _ m))
      refine ⟨n::qs,?_⟩
      rw [mapM_cons,show i.poolId r = some n from get,run]; rfl
  obtain ⟨qs,run⟩ := full
  have keeps : InstKeeps a.ctx.names a.inst i := by
    refine ⟨?_,fun _ _ _ => id,fun _ _ => rfl⟩
    intro sort _ _ _ hit
    cases sort <;> first | exact hit | exact keep _ _ hit
  exact ⟨i,qs,fun _ => rfl,keeps,⟨ctx.valid,ctx.index,ctx.schema,act,ctx.agree,ctx.views,ctx.collected,ctx.func⟩,old,run⟩

theorem ready (ctx : Context p types env ft g s t a w) (rs : List PoolRef) :
    ∃ i qs, Context p types env ft g s t {a with inst := i} w ∧
      (∀ r n, a.inst.poolId r = some n → i.poolId r = some n) ∧
      rs.mapM i.poolId = some qs := by
  obtain ⟨_,_,_,_,ok⟩ := readyWithHandles ctx rs
  exact ⟨_,_,ok⟩
end Completion

theorem mkPackResolved {cs tag tok qs}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (ids : ps.mapM a.inst.poolId = some qs)
    (edge : memory env a.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    ∃ pd arm e xs u mid rest,
      (∃ m, t.moves (slots.take vs.length) vs = some m ∧ u = Port.finish m slots vs.length tag j ∧
        ps.all a.ctx.names.closedPoolRef = true ∧ validArm env pd arm = true ∧
        a.ctx.consume cs (arm.hiddenCaps.map (caller a.inst ps wits).cap) = some mid) ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.mkPack k ps j pv wits tag slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      packOut mid pd k ps pv tag slots tok false = some y ∧
      vs.mapM t.regs.find? = some xs ∧ e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0) ∧
      e.pid = k ∧ e.pools = qs ∧ e.armIdx = j ∧ j < p.wordWidth.maxAddr ∧
      ConcGhost.Valid p types s env (recordEntry g e) ∧
      ConcEntrySat p s.heap.raw g.pools (recordEntry g e).log e pd arm ∧
      OwnedEntry p s.heap g.pools g.atoms (recordEntry g e).log t.curView e ∧
      Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView a.inst (mid.liveCaps.map Prod.snd) rest ∧
      PCM.op e.innerWorld rest = some a.frameWorld ∧
      Port.Packed p (recordEntry g e) s u (Port.withPack a.inst g pv) k ps pv tag slots tok e := by
  rw [memory] at edge
  obtain ⟨pd,get,edge⟩ := option_bind_some edge
  obtain ⟨arm,sel,edge⟩ := option_bind_some edge
  obtain ⟨_,gd,edge⟩ := option_bind_some edge
  obtain ⟨⟨vals,zeros,caps⟩,run,edge⟩ := option_bind_some edge
  obtain ⟨_,args,edge⟩ := option_bind_some edge
  obtain ⟨mid,cons,out⟩ := option_bind_some edge
  have inv := armInv run
  have len : ps.length = pd.poolArity := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1).1
  obtain ⟨shape,all⟩ := Static.pack_valid ctx.index (checkedPacks ctx.index verified) get
  have ok := all arm (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
  have bound := (armFacts ok).1
  obtain ⟨args,zw⟩ := Bool.and_eq_true_iff.mp (guarded args)
  obtain ⟨xs,regs,lenX,_⟩ := arguments ctx args
  obtain ⟨b,rest,inner,res,op⟩ := consumeResources cons ctx.act.resources
  let e : PackEntry := ⟨k,qs,j,xs ++ List.replicate (pd.slotCount-xs.length) (.word 0),
    witnessInst (caller a.inst ps wits) arm.existsQuant,b⟩
  have rel := captureAgree (arm := arm) (e := e) (wits := wits) a.inst len ids rfl
  obtain ⟨values,zero⟩ := packedArgs ctx ok inv args zw regs rel rfl
  rw [inv.capList ok a.inst] at inner
  have caps' := rel.capList rfl (armClosed ok).2 inner
  have eq : arm.hiddenCaps.map (stored e).cap = e.caps arm := by
    unfold PackEntry.caps
    generalize arm.hiddenCaps = us
    induction us with
    | nil => rfl
    | cons c us ih => rw [List.map_cons,List.map_cons,storedCap,ih]
  rw [eq] at caps'
  have decl := (index_packs ctx.index k).symm.trans get
  obtain ⟨sat,own,lt⟩ := buildEntry (xs := xs) ctx.index shape decl sel (lenX.trans inv.count) bound
    ((mapM_inv ids).1.trans len) rfl values zero caps'
  have ext := packLogExt_append g.log [e]
  have log := ConcStateWf.mono_log ctx.valid ext (.append ctx.valid.history sat)
  have size : vs.length ≤ pd.slotCount := by rw [← (mapM_inv regs).1,lenX,inv.count]; exact bound
  obtain ⟨_,test,_⟩ := option_bind_some out
  have count : slots.length = pd.slotCount :=
    Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded test)).1).1
  obtain ⟨m,move⟩ := movesExist (t := t) (ds := slots.take vs.length) (vs := vs)
    (by rw [List.length_take,count,Nat.min_eq_left size]) (by
      intro r mem
      obtain ⟨_,atR⟩ := atMember mem
      obtain ⟨z,_,get⟩ := (mapM_inv regs).2 _ _ atR
      exact ⟨z,get⟩)
  let pad := (slots.drop vs.length).foldl (fun u d => u.set d (.word 0)) m
  refine ⟨pd,arm,e,xs,tag.elim pad (fun d => pad.number d j),mid,rest,
    ⟨m,move,rfl,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (guarded gd)).1).1).2,ok,by rw [← inv.capList ok a.inst]; exact cons⟩,
    ?_,out,regs,rfl,rfl,rfl,rfl,
    lt,log,sat.mono_log ext,own.mono_log ext,caps'.mono_log ext (fun _ z => z.mono_log ext),
    res.mono_log ext (fun _ z => z.mono_log ext),op,
    Port.packed (e := e) (j := j) out regs move count ids rfl rfl lt rfl
      (sat.mono_log ext) (own.mono_log ext) (caps'.mono_log ext (fun _ z => z.mono_log ext))⟩
  intro limit choice
  rw [Conc.memory]
  apply via decl
  apply via (passGuard (b := slots.length == pd.slotCount && decide (vs.length ≤ pd.slotCount))
    (Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr count,decide_eq_true size⟩))
  apply via move
  rfl

theorem mkPack {cs tag tok}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (edge : memory env a.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    ∃ i qs pd arm e xs u mid rest,
      Context p types env ft g s t {a with inst := i} w ∧
      (∀ r n, a.inst.poolId r = some n → i.poolId r = some n) ∧
      ps.mapM i.poolId = some qs ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.mkPack k ps j pv wits tag slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      packOut mid pd k ps pv tag slots tok false = some y ∧
      vs.mapM t.regs.find? = some xs ∧ e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0) ∧
      e.pid = k ∧ e.pools = qs ∧ e.armIdx = j ∧ j < p.wordWidth.maxAddr ∧
      ConcGhost.Valid p types s env (recordEntry g e) ∧
      ConcEntrySat p s.heap.raw g.pools (recordEntry g e).log e pd arm ∧
      OwnedEntry p s.heap g.pools g.atoms (recordEntry g e).log t.curView e ∧
      Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView i (mid.liveCaps.map Prod.snd) rest ∧
      PCM.op e.innerWorld rest = some a.frameWorld ∧
      Port.Packed p (recordEntry g e) s u (Port.withPack i g pv) k ps pv tag slots tok e := by
  obtain ⟨i,qs,ctx',kept,ids⟩ := Completion.ready ctx ps
  obtain ⟨pd,arm,e,xs,u,mid,rest,_,post⟩ := mkPackResolved ctx' verified ids edge
  exact ⟨i,qs,pd,arm,e,xs,u,mid,rest,ctx',kept,ids,post⟩

open Opening in
theorem openPackTyped {cs tok}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (edge : memory env a.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ∃ pd arm deps owner mid vals zeros caps e rest u,
      (∀ limit choice, Conc.memory p ft limit choice s t (.openPack k ps pv q slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      validArm env pd arm = true ∧ projectArm env arm ps q deps owner = some (vals,zeros,caps) ∧
      t.unpack slots vs zs = some u ∧
      Input p g s t a pd arm k ps pv slots deps owner mid e rest ∧
      binds mid q vs zs cs (vals,zeros,caps) = some y ∧
      Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest ∧
      u.curView = t.curView ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u vs vals ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u zs zeros := by
  obtain ⟨pd,arm,deps,owner,mid,vals,zeros,caps,get,unit,arms,inp,proj,bind⟩ := openInv edge
  obtain ⟨shape,all⟩ := Static.pack_valid ctx.index (checkedPacks ctx.index verified) get
  have ok := all arm (by rw [arms]; exact .head _)
  rw [packShape,unit,arms] at shape
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp shape).1
  have decl := (index_packs ctx.index k).symm.trans get
  obtain ⟨e,rest,inps⟩ := input ctx decl arms inp
  obtain ⟨_,fresh,step⟩ := option_bind_some bind
  obtain ⟨_,bindVs,_⟩ := option_bind_some step
  have fr := Opening.fresh fresh
  rw [inps.names] at fr
  have out : Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
    cases owner with
    | own =>
      obtain ⟨_,ren,run⟩ := option_bind_some proj
      exact ownOut count ok inps fr ren run
    | ro => exact roOut ctx.heap.consistent.geometry count ok inps fr proj
  have len := (Ctx.bindVs_inv bindVs).1.trans out.count
  obtain ⟨m,move⟩ := movesExist (t := t) len (by
    intro r mem
    obtain ⟨_,atR⟩ := atMember mem
    obtain ⟨z,_,get,_⟩ := inps.args _ _ atR
    exact ⟨z,get⟩)
  let u := zs.foldl (fun u z => u.set z .zeroSlot) m
  have unpack : t.unpack slots vs zs = some u := by
    rw [ThreadState.unpack,len,List.take_length]
    apply via move; rfl
  refine ⟨pd,arm,deps,owner,mid,vals,zeros,caps,e,rest,u,?_,ok,proj,unpack,inps,bind,out,
    Port.unpackImage unpack bind out⟩
  intro limit choice
  rw [Conc.memory]; apply via unpack; rfl

open Opening in
theorem openPack {cs tok}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (edge : memory env a.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ∃ pd arm deps owner mid vals zeros caps e rest u,
      (∀ limit choice, Conc.memory p ft limit choice s t (.openPack k ps pv q slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      t.unpack slots vs zs = some u ∧
      Input p g s t a pd arm k ps pv slots deps owner mid e rest ∧
      binds mid q vs zs cs (vals,zeros,caps) = some y ∧
      Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest ∧
      u.curView = t.curView ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u vs vals ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u zs zeros := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,run,_,_,rest⟩ := openPackTyped ctx verified edge
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,run,rest⟩

end Package

/-! ## Framing owned entries across release

The thread consumes all bytes and the unique base or stack-frame permission.
No component of a pool can therefore mention the released location, including
the worlds of nested loans. Empty spans may still mention its address. -/
namespace ReleaseFrame
variable {l : Loc} {b : AllocBlock} {stack : Bool} {h h' : ViewHeap}
  {log : PackLog} {pools : PoolTable} {atoms : AtomicTable}
  {v : View} {R : View → PackEntry → Prop} {tid frame : Nat}

inductive Hits (l : Loc) : Key → Prop where
  | slot (k) : Hits l (.slot l k)
  | base : Hits l (.baseOwn l)
  | stack : Hits l (.stackFrame l)
  | ticket (pid k) : Hits l (.reclaim pid l k)

def Avoid (l : Loc) (w : WorldPerm) := ∀ key, Hits l key → w.lookup key = .empty

theorem Avoid.factor {x} (ok : Avoid l w) (fac : Factor x w) : Avoid l x := by
  obtain ⟨_,op⟩ := fac
  intro key hit
  have eq := SortedFinMap.op_lookup op key
  rw [ok key hit] at eq
  exact permEmpty eq

theorem Avoid.parts {x y} (ok : Avoid l w) (op : PCM.op x y = some w) : Avoid l x ∧ Avoid l y :=
  ⟨ok.factor ⟨_,op⟩,ok.factor ⟨_,(PCM.op_comm ..).trans op⟩⟩

theorem Avoid.product {ws} (ok : ∀ x ∈ ws, Avoid l x) (prod : worldProduct ws = some w) : Avoid l w := by
  induction ws generalizing w with
  | nil => cases prod; exact fun _ _ => rfl
  | cons x xs ih =>
    obtain ⟨_,tail,op⟩ := option_bind_some prod
    intro k hit
    have eq := SortedFinMap.op_lookup op k
    rw [ok x (.head _) k hit,ih (fun _ m => ok _ (.tail _ m)) tail k hit] at eq
    exact (Option.some.inj (show some Perm.empty = _ from eq)).symm

def Root (l : Loc) (stack : Bool) : WorldPerm :=
  if stack then .stackFramePerm l else .basePerm l

theorem complement {spent remaining} (free : Released p.wordWidth s.heap l b stack h') (valid : ConcGhost.Valid p types s env g)
    (subPool : Factor g.poolWorld remaining) (total : PCM.op spent remaining = some g.globalWorld)
    (bytes : Factor (slotRange l 0 b.size .uninit) spent)
    (root : Factor (Root l stack) spent) : Avoid l remaining := by
  have heap := valid.heap g.log (packLogExt_refl _) valid.history
  have fac : Factor remaining g.globalWorld := ⟨_,(PCM.op_comm ..).trans total⟩
  have none (key) (miss : g.globalWorld.lookup key = .empty) : remaining.lookup key = .empty := by
    obtain ⟨_,op⟩ := fac
    have eq := SortedFinMap.op_lookup op key
    rw [miss] at eq; exact permEmpty eq
  have disjoint {x : WorldPerm} (own : Factor x spent) (key)
      (ex : PCM.Exclusive (x.lookup key)) : remaining.lookup key = .empty := by
    obtain ⟨_,op⟩ := own
    obtain ⟨_,rest,total⟩ := PCM.op_assoc_right op total
    have eq := SortedFinMap.op_lookup ((PCM.op_comm ..).trans rest) key
    rw [ex _ _ (SortedFinMap.op_lookup total key)] at eq
    exact permEmpty eq
  have slots (k) : remaining.lookup (.slot l k) = .empty := by
    by_cases miss : g.globalWorld.lookup (.slot l k) = .empty
    · exact none _ miss
    obtain ⟨_,get,_,lt,_⟩ := heap.heap.slots _ _ miss
    cases free.block.symm.trans get
    apply disjoint bytes
    rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨Nat.zero_le _,lt⟩]
    exact Perm.exclusive_uninit
  have sub (pid pe) (look : g.pools.find? pid = some pe) (x) (m : x ∈ pe.worlds) (k) :
      x.lookup (.slot l k) = .empty := by
    obtain ⟨_,_,op,_⟩ := ConcStateWf.pool_disjoint_world valid look m
    obtain ⟨_,sum⟩ := Factor.trans (show Factor x g.poolWorld from ⟨_,op⟩) subPool
    have hit := SortedFinMap.op_lookup sum (.slot l k)
    rw [slots] at hit; exact permEmpty hit
  intro key hits
  cases hits with
  | slot k => exact slots k
  | base =>
    cases st : stack with
    | false =>
      apply disjoint root
      rw [Root,st,ite_eq_right (by decide),WorldPerm.basePerm,SortedFinMap.lookup_singleton_eq]
      exact Perm.exclusive_share_one
    | true =>
      apply none
      by_cases eq : g.globalWorld.lookup (.baseOwn l) = .empty
      · exact eq
      obtain ⟨_,get,_,_,kind⟩ := heap.heap.bases l eq
      cases free.block.symm.trans get
      cases kind.symm.trans (free.kind.trans st)
  | stack =>
    cases st : stack with
    | true =>
      apply disjoint root
      rw [Root,st,ite_eq_left rfl,WorldPerm.stackFramePerm,SortedFinMap.lookup_singleton_eq]
      exact Perm.exclusive_share_one
    | false =>
      apply none
      by_cases eq : g.globalWorld.lookup (.stackFrame l) = .empty
      · exact eq
      obtain ⟨_,get,_,kind⟩ := heap.heap.stacks l eq
      cases free.block.symm.trans get
      cases kind.symm.trans (free.kind.trans st)
  | ticket pid k =>
    apply none
    by_cases eq : g.globalWorld.lookup (.reclaim pid l k) = .empty
    · exact eq
    obtain ⟨pe,get⟩ := heap.loans.present _ _ _ eq
    have tickets := heap.loans.tickets _ _ get
    unfold PoolEntry.Tickets at tickets
    cases mode : pe.mode <;> rw [mode] at tickets
    · rw [tickets.2,sub _ _ get pe.rwBytes (by rw [PoolEntry.worlds,mode]; exact .head _) k,
        ite_eq_left rfl]
    rw [tickets.2]
    exact sub _ _ get _ (by rw [PoolEntry.worlds,mode]; exact .head _) _

structure Frame (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (l : Loc) : Prop where
  wf : h.Consistent p.wordWidth
  edit : BlockEdit p.wordWidth h h' l
  avoid : ∀ pid pe, g.pools.find? pid = some pe → ∀ w ∈ pe.worlds, Avoid l w

variable (f : Frame p g h h' l)
include f

theorem Frame.frozen {pid} (fr : FrozenWorld g.pools pid w) : Avoid l w := by
  obtain ⟨_,_,_,_,_,_,get,_,_,prod,op⟩ := fr
  exact (Avoid.product (f.avoid _ _ get) prod).factor ⟨_,op⟩

theorem Frame.other {k} (ne : k ≠ l) : h'.raw.getBlock k = h.raw.getBlock k := f.edit.other k ne

theorem Frame.block (k b) (get : h.raw.getBlock k = some b) :
    ∃ c, h'.raw.getBlock k = some c ∧ c = {b with alive := c.alive} := f.edit.block k b get

theorem Frame.code : h'.raw.codeAddrs = h.raw.codeAddrs := f.edit.code

theorem Frame.same : h' = {h with raw := h'.raw} := f.edit.same

theorem Frame.value {v x}
    (sat : ConcValSat p h.raw pools log i v x) : ConcValSat p h'.raw pools log i v x := by
  cases v <;> cases x <;> first | exact sat | exact False.elim sat | skip
  all_goals try (cases ‹BitsRep› <;> exact sat)
  case fnPtr.word =>
    obtain ⟨fn,look,fast,code,sig⟩ := sat
    exact ⟨fn,look,fast,f.code.symm ▸ code,sig⟩
  case closure.ptr =>
    obtain ⟨b,get,lt,owner⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    refine ⟨c,hit,(by rw [e]; exact lt),?_⟩
    rw [e]; exact owner
  case ptr.ptr =>
    obtain ⟨b,stop,al,sz,get,own,lo,hi,lt,bound,align,modulus,rest⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    refine ⟨c,stop,al,sz,hit,?_,lo,hi,lt,(by rw [e]; exact bound),align,(by rw [e]; exact modulus),rest⟩
    rw [e]
    rename_i ty o lo' hi' l off
    cases o <;> exact own
  case align.zeroSlot =>
    obtain ⟨l,u,id,pos,b,get,modulus⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    exact ⟨l,u,id,pos,c,hit,by rw [e]; exact modulus⟩

theorem Frame.entry {e pd a}
    (sat : ConcEntrySat p h.raw pools log e pd a) : ConcEntrySat p h'.raw pools log e pd a := by
  obtain ⟨past,ext,pay,zs⟩ := sat.payload
  refine ⟨sat.toEntryShape,past,ext,?_,fun x m => f.value (zs x m)⟩
  generalize a.valTypes.map _ = vs at pay ⊢
  generalize e.slotVals = xs at pay ⊢
  induction pay with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (f.value hd) ih

theorem Frame.align {d : ByteRange} {al} (ok : d.aligned h.raw al) : d.aligned h'.raw al := by
  obtain ⟨b,get,rest⟩ := ok
  obtain ⟨c,hit,e⟩ := f.block _ _ get
  exact ⟨c,hit,by rw [e]; exact rest⟩

theorem Frame.live {d : ByteRange} (ok : d.live h.raw) (safe : d.lo < d.hi → d.loc ≠ l) :
    d.live h'.raw := by
  obtain ⟨b,get,alive,lo,hi⟩ := ok
  obtain ⟨c,hit,e⟩ := f.block _ _ get
  refine ⟨c,hit,?_,lo,by rw [e]; exact hi⟩
  intro lt; rw [f.other (safe lt),get] at hit; cases hit; exact alive lt

theorem Frame.span {t c d ty} (ok : Span p h.raw i t c lo hi d ty)
    (safe : d.lo < d.hi → d.loc ≠ l) : Span p h'.raw i t c lo hi d ty := by
  obtain ⟨id,res,lv,al,n,align,mod,sz⟩ := ok
  exact ⟨id,res,f.live lv safe,al,n,align,f.align mod,sz⟩

theorem Frame.disc {k} (ne : k ≠ l) (off disc) :
    h'.raw.discArm p.wordWidth k off disc = h.raw.discArm p.wordWidth k off disc := by
  cases disc <;> first | rfl | (dsimp only [RawHeap.discArm,RawHeap.readBytes]; rw [f.other ne])

theorem Frame.linked {c} (link : CapLinked p.wordWidth h g.pools g.atoms i v c) :
    CapLinked p.wordWidth h' g.pools g.atoms i v c := by rw [f.same]; exact link

omit f in
theorem noSlot {d : ByteRange} {q} (ok : Avoid l (d.world q)) (nonempty : q ≠ .empty)
    (lt : d.lo < d.hi) : d.loc ≠ l := by
  intro eq
  have bad := ok _ (.slot d.lo)
  rw [← eq,ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨Nat.le_refl _,lt⟩] at bad
  exact nonempty bad

omit f in
theorem modeNonempty {m q} (eq : i.flatMode m = some q) : q ≠ .empty := by
  cases m with
  | uninit => cases eq; intro bad; cases bad
  | read =>
    have rd := Phi.readMode eq
    intro bad; rw [bad] at rd; cases rd

omit f in
theorem noFlat {d : ByteRange} {m} (ok : Avoid l w) (run : d.flatWorld i m = some w)
    (lt : d.lo < d.hi) : d.loc ≠ l := by
  rw [ByteRange.flatWorld,ite_eq_right (fun b : (d.lo == d.hi) = true => Nat.ne_of_lt lt (Nat.beq_eq.mp b))] at run
  cases eq : i.flatMode m <;> rw [eq] at run <;> cases run
  exact noSlot ok (modeNonempty eq) lt

omit f in
theorem noTicket {d : ByteRange} {pr t c m}
    (ok : Avoid l w) (br : i.byteRange c lo hi = some d)
    (den : denoteFlatCap p.wordWidth i tid frame (.reclaim pr t c lo hi m) = some w)
    (lt : d.lo < d.hi) : d.loc ≠ l := by
  obtain ⟨_,eq,run⟩ := option_bind_some den; rw [br] at eq; cases eq
  obtain ⟨pid,_,run⟩ := option_bind_some run
  rw [ite_eq_right (fun b : (d.lo == d.hi) = true => Nat.ne_of_lt lt (Nat.beq_eq.mp b))] at run
  obtain ⟨q,get,eq⟩ := option_bind_some run; cases eq
  intro same
  have bad := ok _ (.ticket pid d.lo)
  rw [← same,SortedFinMap.lookup_range_in _ (Key.reclaim_strictMono pid d.loc) (Nat.le_refl _) lt] at bad
  exact modeNonempty get bad

theorem Frame.flat {c} (safe : Avoid l w) (den : denoteFlatCap p.wordWidth i tid frame c = some w)
    (ok : FlatSat p h.raw i c) : FlatSat p h'.raw i c := by
  cases c <;> try exact ok
  case mem ty c low high mode =>
    cases mode with
    | read => cases ok
    | uninit =>
      obtain ⟨r,u,sp⟩ := ok
      refine ⟨r,u,f.span sp ?_⟩
      cases ty
      all_goals
        dsimp only [denoteFlatCap] at den
        rw [sp.1] at den
        exact noFlat (d := r) (m := .uninit) (i := i) safe den
  case base =>
    obtain ⟨r,b,br,get,body⟩ := ok
    rw [denoteFlatCap,(byteRange_inv br).1] at den; cases den
    have ne : r.loc ≠ l := by
      intro eq
      have bad := safe _ .base
      rw [← eq,WorldPerm.basePerm,SortedFinMap.lookup_singleton_eq] at bad; cases bad
    exact ⟨r,b,br,(f.other ne).trans get,body⟩
  case stackFrame =>
    obtain ⟨r,b,br,lv,get,body⟩ := ok
    rw [denoteFlatCap,(byteRange_inv br).1] at den; cases den
    have ne : r.loc ≠ l := by
      intro eq
      have bad := safe _ .stack
      rw [← eq,WorldPerm.stackFramePerm,SortedFinMap.lookup_singleton_eq] at bad; cases bad
    exact ⟨r,b,br,f.live lv (fun _ => ne),(f.other ne).trans get,body⟩
  case pad =>
    obtain ⟨r,br,lv⟩ := ok
    rw [denoteFlatCap,br] at den
    rename_i c low high m
    exact ⟨r,br,f.live lv (noFlat (i := i) (m := m) safe den)⟩
  case reclaim =>
    obtain ⟨id,r,br,lv⟩ := ok
    exact ⟨id,r,br,f.live lv (noTicket safe br den)⟩
  case atomic ty c low high sh =>
    obtain ⟨r,bs,br,lv,al,read⟩ := ok
    obtain ⟨_,eq,run⟩ := option_bind_some den; rw [br] at eq; cases eq
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    have pos : 0 < ty.byteWidth p.wordWidth := by cases ty <;> first | exact p.wordWidth.byteWidth_pos | apply IntWidth.byteWidth_pos | exact Nat.zero_lt_succ _
    have lt := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := r.lo) pos) (Nat.beq_eq.mp (guarded gd))
    have ne := noSlot safe (by intro bad; cases bad) lt
    refine ⟨r,bs,br,f.live lv (fun _ => ne),f.align al,?_⟩
    rw [RawHeap.readBytes,f.other ne]; exact read
  case tagTok k j c a z off n mode =>
    obtain ⟨d,cl,b,br,get,alive,lo,hi,decl,al,bnd,disc,shape,check⟩ := ok
    by_cases zero : n = 0
    · obtain ⟨b',hit,e⟩ := f.block _ _ get
      refine ⟨d,cl,b',br,hit,fun hn => False.elim (Nat.ne_of_gt hn zero),
        lo,(by rw [e]; exact hi),decl,f.align al,bnd,disc,shape,?_⟩
      cases de : cl.disc <;> rw [de] at shape
      · cases shape
      · rename_i _ u
        exact False.elim ((Nat.ne_of_gt u.byteWidth_pos) (shape.2.symm.trans zero))
      rcases shape.2 with nz|z
      · exact False.elim (Nat.ne_of_gt p.wordWidth.byteWidth_pos (nz.2.symm.trans zero))
      exact .inr (.inl ⟨by rw [shape.1],z⟩)
    obtain ⟨_,breq,den⟩ := option_bind_some den
    rw [br] at breq; cases breq
    obtain ⟨_,_,den⟩ := option_bind_some den
    rw [ite_eq_right (fun a : (n == 0) = true => zero (Nat.beq_eq.mp a))] at den
    obtain ⟨q,modeq,den⟩ := option_bind_some den; cases den
    have ne := noSlot (d := ⟨d.loc,d.lo+off,d.lo+off+n⟩) safe (modeNonempty modeq)
      (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero zero))
    refine ⟨d,cl,b,br,(f.other ne).trans get,alive,lo,hi,decl,f.align al,bnd,disc,shape,?_⟩
    rw [f.disc ne]; exact check

omit f in
private theorem range_order {exact d u} {R : View → PackEntry → Prop} {v : View}
    (a : ElemRangeVisible p h pools atoms log R tid frame v exact d u w) : d.lo ≤ d.hi :=
  ElemRangeVisible.rec
    (motive_1 := fun _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ d _ _ _ => d.lo ≤ d.hi)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True) (motive_6 := fun _ _ _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)
    (Nat.le_refl _) (fun _ _ _ _ _ _ ih => Nat.le_trans (Nat.le_add_right _ _) ih)
    (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) a

theorem Frame.read {k} (ne : k ≠ l) (off n) :
    h'.raw.readBytes k off n = h.raw.readBytes k off n := by
  rw [RawHeap.readBytes,f.other ne]; rfl

theorem Frame.transport :
    (∀ i cs w, CapListVis p h g.pools g.atoms log R tid frame v i cs w →
      Avoid l w → CapListVis p h' g.pools g.atoms log R tid frame v i cs w) ∧
    (∀ {exact} d u w, ElemRangeVisible p h g.pools g.atoms log R tid frame v exact d u w →
      Avoid l w → (d.lo < d.hi → d.loc ≠ l) →
      ElemRangeVisible p h' g.pools g.atoms log R tid frame v exact d u w) := by
  refine ⟨?_,?_⟩
  all_goals first
    | (intro _ _ _ vis
       apply CapListVis.rec
        (motive_1 := fun ex loc o u x _ => Avoid l x → loc ≠ l →
          ElemVisible p h' g.pools g.atoms log R tid frame v ex loc o u x)
        (motive_2 := fun ex loc o ps fs x _ => Avoid l x → loc ≠ l →
          FieldsVisible p h' g.pools g.atoms log R tid frame v ex loc o ps fs x)
        (motive_3 := fun ex d u x _ => Avoid l x → (d.lo < d.hi → d.loc ≠ l) →
          ElemRangeVisible p h' g.pools g.atoms log R tid frame v ex d u x)
        (motive_4 := fun pe d u elems x _ => (∀ e ∈ elems, Avoid l e.world) → (d.lo < d.hi → d.loc ≠ l) →
          RoOwnedRange p h' g.pools g.atoms log R tid frame v pe d u elems x)
        (motive_5 := fun j c x _ => Avoid l x →
          CapVis p h' g.pools g.atoms log R tid frame v j c x)
        (motive_6 := fun j ds x _ => Avoid l x →
          CapListVis p h' g.pools g.atoms log R tid frame v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
    | (intro _ _ _ _ vis
       apply ElemRangeVisible.rec
        (motive_1 := fun ex loc o u x _ => Avoid l x → loc ≠ l →
          ElemVisible p h' g.pools g.atoms log R tid frame v ex loc o u x)
        (motive_2 := fun ex loc o ps fs x _ => Avoid l x → loc ≠ l →
          FieldsVisible p h' g.pools g.atoms log R tid frame v ex loc o ps fs x)
        (motive_3 := fun ex d u x _ => Avoid l x → (d.lo < d.hi → d.loc ≠ l) →
          ElemRangeVisible p h' g.pools g.atoms log R tid frame v ex d u x)
        (motive_4 := fun pe d u elems x _ => (∀ e ∈ elems, Avoid l e.world) → (d.lo < d.hi → d.loc ≠ l) →
          RoOwnedRange p h' g.pools g.atoms log R tid frame v pe d u elems x)
        (motive_5 := fun j c x _ => Avoid l x →
          CapVis p h' g.pools g.atoms log R tid frame v j c x)
        (motive_6 := fun j ds x _ => Avoid l x →
          CapListVis p h' g.pools g.atoms log R tid frame v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
  all_goals first
    | intro ex loc o b a bs read _ ne
      exact .bits ((f.read ne _ _).trans read)
    | intro ex loc o k ps cl j arm x decl ar disc sel _ ih safe ne
      exact .data decl ar ((f.disc ne _ _).trans disc) sel (ih safe ne)
    | intro ex loc o k e pd a qs reps bs get sat dom exEq disc count sb rb _ own ih safe ne
      exact .pack get (f.entry sat) dom exEq disc count (f.edit.slots sb)
        ((f.read ne _ _).trans rb) (ih safe) own
    | intros; exact .nil
    | intro ex loc o ps fd fs u a b x res _ _ op ih it safe ne
      exact .cons res (ih (safe.parts op).1 ne) (it (safe.parts op).2 ne) op
    | intro ex loc o hi u n a b x sz pos _ tail op ih it safe clear
      have bound : o+n ≤ hi := range_order tail
      have ne : loc ≠ l := clear (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) bound)
      exact .cons sz pos (ih (safe.parts op).1 ne) (it (safe.parts op).2 (fun _ => ne)) op
    | intro pe loc o hi u n e es b x sz pos mem er iv _ tail op ih it safe clear
      have bound : o+n ≤ hi := tail.order
      have ne : loc ≠ l := clear (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) bound)
      exact .cons sz pos mem er iv (ih (safe _ (.head _)) ne)
        (it (fun _ m => safe _ (.tail _ m)) (fun _ => ne)) op
    | intro j c x den sat cl nr fac
      exact .flat den (f.flat fac den sat) (f.linked cl) nr
    | intro j t c lo hi d u m x sp cp rw _ ih fac
      have ne := noFlat (m := .read m) (i := j) (d := d) fac rw
      exact .copy (f.span sp ne) cp rw (ih (fun _ _ => rfl) ne)
    | intro j t c lo hi d u inner x sp lin _ op ih fac
      have ne := noSlot (d := d) (fac.parts op).1 (by intro bad; cases bad)
      exact .own (f.span sp ne) lin (ih (fac.parts op).2 ne) op
    | intro j pr t c lo hi d u m pid pe sync x den id get mode sp cp _ rv disj ih fac
      have ne := noTicket fac sp.1 den
      exact .reclaimCopy den id get mode (f.span sp ne) cp (ih (fun _ _ => rfl) ne)
        ⟨fun k lo hi => by rw [f.same]; exact rv.caught k lo hi⟩ disj
    | intro j pr t c lo hi d u pid pe sync inner x elems den id get mode sp lin rr rv wv ih fac
      have ne := noTicket fac sp.1 den
      have ok : ∀ e ∈ elems, Avoid l e.world := by
        intro e mem
        apply f.avoid _ _ get
        rw [PoolEntry.worlds,mode]
        exact .tail _ (mem_map_of_mem RoOwnedElem.world (rr.bounds e mem).1)
      exact .reclaimOwn den id get mode (f.span sp ne) lin (ih ok ne)
        ⟨fun k lo hi => by rw [f.same]; exact rv.caught k lo hi⟩ (by rw [f.same]; exact wv)
    | intro j k ps pv e pd a ref sat lin _ own ih fac
      exact .packCap ref (f.entry sat) lin (ih fac) own
    | intro j c cs a b x _ _ op ih it fac
      exact .cons (ih (fac.parts op).1) (it (fac.parts op).2) op

theorem Frame.derived {d u r t}
    (der : RwDerived p h.raw d u r t) :
    r.loc = d.loc ∧ (r.loc ≠ l → RwDerived p h'.raw d u r t) := by
  induction der with
  | refl => exact ⟨rfl,fun _ => .refl⟩
  | subrange sz pos loc lo lt hi start len =>
    exact ⟨loc,fun _ => .subrange sz pos loc lo lt hi start len⟩
  | pod cp cp' loc lo lt hi al mod sz pos len =>
    exact ⟨loc,fun _ => .pod cp cp' loc lo lt hi al (f.align mod) sz pos len⟩
  | field decl ps size disc sel mem res sz pos bound eq =>
    subst_vars
    exact ⟨rfl,fun ne => .field decl ps size ((f.disc ne _ _).trans disc) sel mem res sz pos bound rfl⟩
  | trans _ _ left right =>
    exact ⟨right.1.trans left.1,fun ne => .trans (left.2 (fun eq => ne (right.1.trans eq))) (right.2 ne)⟩

theorem Frame.permanent {k b} (get : h.raw.getBlock k = some b) (st : b.isStatic = true) : k ≠ l := by
  intro eq; subst k
  cases st.symm.trans (f.edit.dynamic _ get)

theorem Frame.back {pid d u} (live : PoolLive g.pools pid)
    (ok : PoolPtrBackedWith p h g.pools g.atoms log R pid d u v) :
    PoolPtrBackedWith p h' g.pools g.atoms log R pid d u v := by
  obtain ⟨b,get,alive,le,sz,stat,dyn⟩ := ok.block
  obtain ⟨c,hit,e⟩ := f.block _ _ get
  have rwNe {pid pe} (look : g.pools.find? pid = some pe) (mode : pe.mode = .rw)
      (slot : pe.rwBytes.lookup (.slot d.loc d.lo) = .share .one) : d.loc ≠ l := by
    intro eq
    have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
    rw [eq,f.avoid _ _ look _ mem _ (.slot _)] at slot; cases slot
  have safe (lt : d.lo < d.hi) : d.loc ≠ l := by
    rcases live with eq|⟨pe,look,yes⟩
    · exact f.permanent get (stat eq)
    have old := ok.dynamic _ look yes
    cases mode : pe.mode <;> rw [mode] at old
    · exact rwNe look mode (old.1 _ (Nat.le_refl _) lt)
    rcases old.2.1 d.lo (Nat.le_refl _) lt with ⟨b',gb,st⟩|⟨_,_,_,find,_,loan⟩
    · exact f.permanent gb st
    rcases loan with ⟨mode,slot⟩|⟨w,mem,read⟩
    · exact rwNe find mode slot
    intro eq
    rw [eq,f.avoid _ _ find _ mem _ (.slot _)] at read; cases read
  refine ⟨⟨c,hit,?_,le,(by rw [e]; exact sz),?_,?_⟩,?_,?_⟩
  · intro lt; rw [f.other (safe lt),get] at hit; cases hit; exact alive lt
  · rw [e]; exact stat
  · rw [e]; exact dyn
  · intro zero
    obtain ⟨cp,vis,seen⟩ := ok.static zero
    exact ⟨cp,f.transport.2 _ _ _ vis (fun _ _ => rfl) safe,
      ⟨fun k lo hi => by rw [f.same]; exact seen.caught k lo hi⟩⟩
  intro pe find alive
  have old := ok.dynamic pe find alive
  cases mode : pe.mode <;> rw [mode] at old
  · obtain ⟨slots,der,vis,seen⟩ := old
    refine ⟨slots,?_,f.transport.2 _ _ _ vis (fun _ _ => rfl) safe,
      ⟨fun k lo hi => by rw [f.same]; exact seen.caught k lo hi⟩⟩
    intro lt
    obtain ⟨z,mem,proof⟩ := der lt
    exact ⟨z,mem,(f.derived proof).2 (safe lt)⟩
  obtain ⟨⟨inner,vis,cp,frozen,wv⟩,tickets,seen⟩ := old
  refine ⟨⟨inner,f.transport.2 _ _ _ vis (f.frozen frozen) safe,cp,frozen,by rw [f.same]; exact wv⟩,
    ?_,⟨fun k lo hi => by rw [f.same]; exact seen.caught k lo hi⟩⟩
  intro k lo hi
  rcases tickets k lo hi with ⟨b,gb,st⟩ | owned
  · exact .inl ⟨b,(f.other (f.permanent gb st)).trans gb,st⟩
  exact .inr owned

theorem Frame.pointer {cur eff ty z}
    (vis : PointerVisibleWith p h g.pools g.atoms log R i cur eff ty z) :
    PointerVisibleWith p h' g.pools g.atoms log R i cur eff ty z := by
  cases ty with
  | ptr ty owner lo hi =>
    cases owner <;> cases z <;> try trivial
    obtain ⟨pid,stop,u,id,start,last,res,back⟩ := vis
    exact ⟨pid,stop,u,id,start,last,res,fun live => f.back live (back live)⟩
  | closure pr sid idx xs =>
    cases z <;> try trivial
    obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,⟨blk,get,al⟩,back⟩ := vis
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,
      ⟨c,hit,by rw [e]; exact al⟩,fun live => f.back live (back live)⟩
  | _ => trivial

theorem Frame.packVis {pid e}
    (vis : FrozenPackWith p h g.pools g.atoms log R v pid e) :
    FrozenPackWith p h' g.pools g.atoms log R v pid e := by
  obtain ⟨⟨pd,a,sat,caps⟩,frozen,wv,own⟩ := vis
  exact ⟨⟨pd,a,f.entry sat,(f.transport (R := R) (v := v)).1 _ _ _ caps (f.frozen frozen)⟩,
    frozen,(by rw [f.same]; exact wv),own⟩

theorem Frame.owned {e}
    (vis : OwnedEntry p h g.pools g.atoms log v e) :
    OwnedEntry p h' g.pools g.atoms log v e := by
  obtain ⟨R,post,mem⟩ := vis
  refine ⟨R,?_,mem⟩
  intro u en hr
  obtain ⟨pd,a,sat,vis⟩ := post u en hr
  refine ⟨pd,a,f.entry sat,?_⟩
  intro j ty z get slot
  obtain ⟨ptr,tags,subs⟩ := vis j ty z get slot
  refine ⟨f.pointer ptr,?_,?_⟩
  · intro k ps pv owner eq
    obtain ⟨sub,n,hx,ref,idx,ok,ro⟩ := tags k ps pv owner eq
    refine ⟨sub,n,hx,ref,idx,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr live)⟩
  · intro k ps pv n dep owner eq
    obtain ⟨sub,ref,atSlot,ok,ro⟩ := subs k ps pv n dep owner eq
    refine ⟨sub,ref,atSlot,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr live)⟩

theorem Frame.visible {cur eff ty z}
    (vis : ValVisible p h g.pools g.atoms log i cur eff ty z) :
    ValVisible p h' g.pools g.atoms log i cur eff ty z := by
  cases ty with
  | packTag k ps pv o =>
    cases z with
    | word n =>
      obtain ⟨e,ref,idx,extra⟩ := vis
      refine ⟨e,ref,idx,?_⟩
      cases o with
      | own => exact f.owned extra
      | ro =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => (f.packVis (fr live)).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j d o =>
    obtain ⟨e,ref,slot,extra⟩ := vis
    refine ⟨e,ref,slot,?_⟩
    cases o with
    | own => exact f.owned extra
    | ro =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => (f.packVis (fr live)).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
  | ptr | closure =>
    exact (f.pointer vis).map_R (View.refl _) (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))
  | _ => trivial

theorem Frame.caps {cs}
    (vis : CapListVis p h g.pools g.atoms log (OwnedEntry p h g.pools g.atoms log)
      tid frame v i cs w) (fac : Avoid l w) :
    CapListVis p h' g.pools g.atoms log (OwnedEntry p h' g.pools g.atoms log) tid frame v i cs w :=
  (f.transport.1 _ _ _ vis fac).map_R (View.refl _) (fun _ z => f.owned z)

end ReleaseFrame

open ReleaseFrame in
theorem Released.atomicTableWf {l b stack h mid rest}
    (free : Released p.wordWidth s.heap l b stack h)
    (ctx : Context p types env ft g s t a w) (active : Factor a.frameWorld g.threadWorld)
    (slots : PCM.op (slotRange l 0 b.size .uninit) rest = some mid)
    (owner : PCM.op (Root l stack) mid = some a.frameWorld) :
    AtomicTableWf p h g.log g.pools g.atoms ∧ Frame p g s.heap h l ∧ Avoid l rest := by
  obtain ⟨spent,spentEq,join⟩ := PCM.op_assoc_left slots owner
  obtain ⟨others,threads⟩ := active
  obtain ⟨extra,pools,full⟩ := PCM.op_assoc_right threads ctx.valid.separated.total
  obtain ⟨remaining,kept,total⟩ := PCM.op_assoc_right join full
  have sub : Factor g.poolWorld remaining :=
    Factor.trans ⟨_,(PCM.op_comm ..).trans pools⟩ ⟨_,(PCM.op_comm ..).trans kept⟩
  have root : Factor (Root l stack) spent := ⟨_,spentEq⟩
  have bytes : Factor (slotRange l 0 b.size .uninit) spent := ⟨_,(PCM.op_comm ..).trans spentEq⟩
  have safe := complement free ctx.valid sub total bytes root
  have frame : Frame p g s.heap h l := by
    refine ⟨ctx.heap.consistent,free.edit ctx.heap.consistent,?_⟩
    intro pid pe get x m
    obtain ⟨_,_,op,_⟩ := ConcStateWf.pool_disjoint_world ctx.valid get m
    exact (safe.factor sub).factor ⟨_,op⟩
  exact ⟨free.atomicOfRetains ctx.heap ctx.index (fun _ _ z => frame.owned z)
    (bytes.trans ⟨_,total⟩),frame,(safe.parts kept).1⟩

theorem freeCell {base mem} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.freeCell r base mem) = some y) :
    ∃ l b h rest mid, (∀ limit choice, Conc.memory p ft limit choice s t (.freeCell r base mem) =
        some ({s with heap := h},t,.free l false)) ∧
      Released p.wordWidth s.heap l b false h ∧ CtxWf y ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.basePerm l) mid = some a.frameWorld ∧
      (Factor a.frameWorld g.threadWorld →
        AtomicTableWf p h g.log g.pools g.atoms ∧ ReleaseFrame.Frame p g s.heap h l ∧
        Resources p g h t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest) := by
  obtain ⟨l,b,h,rest,mid,run,free,wf,res,slots,root⟩ := freeCellCore ctx edge
  refine ⟨l,b,h,rest,mid,run,free,wf,res,slots,root,?_⟩
  intro active
  obtain ⟨atoms,frame,avoid⟩ := free.atomicTableWf ctx active slots root
  exact ⟨atoms,frame,frame.caps res avoid⟩

theorem popStack {top frame mem j} (ctx : Context p types env ft g s t a w)
    (edge : memory env a.ctx (.popStack r top frame mem j) = some y) :
    ∃ l b h n stk rest mid pre, t.hwStack = (l,n)::stk ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.popStack r top frame mem j) =
        some ({s with heap := h},{t with hwStack := stk,stackUsed := t.stackUsed-n},.free l true)) ∧
      Released p.wordWidth s.heap l b true h ∧ CtxWf y ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.stackFramePerm l) mid = some a.frameWorld ∧ y.cap j = some (.stackTop stk.length pre) ∧
      (Factor a.frameWorld g.threadWorld →
        AtomicTableWf p h g.log g.pools g.atoms ∧ ReleaseFrame.Frame p g s.heap h l ∧
        Resources p g h t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest) := by
  obtain ⟨l,b,h,n,stk,rest,mid,pre,stack,run,free,wf,res,slots,root,top⟩ := popStackCore ctx edge
  refine ⟨l,b,h,n,stk,rest,mid,pre,stack,run,free,wf,res,slots,root,top,?_⟩
  intro active
  obtain ⟨atoms,fr,avoid⟩ := free.atomicTableWf ctx active slots root
  exact ⟨atoms,fr,fr.caps res avoid⟩

/-! The two typed reads use the same decoder. The two typed writes use the
same encoder. In both directions the footprint is the verifier's stride. -/
namespace Transfer
variable {raw : RawHeap} {l off n : Nat} {bs : List UInt8}
  {rep : BitsRep} {unaligned : Bool} {z : RawVal}

theorem readSize (read : raw.readBytes l off n = some bs) : bs.length = n := by
  unfold RawHeap.readBytes at read
  split at read
  · contradiction
  rename_i b _
  split at read
  · rename_i ok
    have length : ((b.bytes.drop off).take n).length = n := by
      rw [List.length_take,List.length_drop,ok.2.2,Nat.min_eq_left (Nat.le_sub_of_add_le' ok.2.1)]
    rw [← length]
    generalize (b.bytes.drop off).take n = xs at read ⊢
    clear length
    induction xs generalizing bs with
    | nil => cases read; rfl
    | cons hd tl ih =>
      cases hd with
      | none => cases read
      | some x =>
        change Option.map (x :: ·) _ = some bs at read
        obtain ⟨_,tail,rfl⟩ := Completion.unmap read
        exact congrArg Nat.succ (ih tail)
  contradiction

private theorem width (w : IntWidth) : 256 ^ w.byteWidth = 2 ^ w.bitWidth := by
  cases w <;> rfl

theorem decodeBits (i : Inst) (p : Prog) (g : ConcGhost) (raw : RawHeap)
    (len : bs.length = rep.byteSize) (unaligned : Bool) :
    ∃ z, Conc.decode p.wordWidth raw (.bits rep unaligned) bs = some [z] ∧
      ConcValSat p raw g.pools g.log i (.bits rep) z := by
  have bound := Nat.lt_of_le_of_lt (Nat.mod_le _ (2 ^ 64)) (decodeBytesNat_lt bs)
  rw [len] at bound
  cases rep with
  | int w =>
    refine ⟨.word (UInt64.ofNat (decodeBytesNat bs)),?_,?_⟩
    · rw [Conc.decode,len,nat_beq_self]
      · rfl
      · intros; contradiction
    exact Nat.lt_of_lt_of_eq bound (width w)
  | float w =>
    refine ⟨.word (UInt64.ofNat (decodeBytesNat bs)),?_,bound⟩
    rw [Conc.decode,len,nat_beq_self]
    · rfl
    · intros; contradiction
  | vec sh =>
    obtain ⟨xs,read⟩ := decodeSimdBytes_some_iff.mpr (show bs.length = sh.byteSize from len)
    have wf := decodeSimdBytes_wf read
    refine ⟨.vec sh xs,by rw [Conc.decode,read]; rfl,rfl,wf.1,?_⟩
    intro x m
    exact wf.2 x m ▸ truncated sh.lane x

theorem encodeBits (sat : ConcValSat p raw g.pools g.log i (.bits rep) z) (unaligned : Bool) :
    ∃ bs, Conc.encode p.wordWidth raw (.bits rep unaligned) [z] = some bs ∧ bs.length = rep.byteSize := by
  cases rep <;> cases z <;> try contradiction
  case int.word => exact ⟨_,rfl,encodeWidth_length ..⟩
  case float.word => exact ⟨_,rfl,encodeBytesNat_length ..⟩
  case vec.vec sh sh' xs =>
    obtain ⟨rfl,len,all⟩ := sat
    have wf : SimdValWf sh xs := by
      refine ⟨len,fun x mem => ?_⟩
      have lt := Nat.lt_of_lt_of_eq (all x mem) (width sh.lane).symm
      rw [IntWidth.trunc64,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]
    refine ⟨_,?_,encodeSimdBytes_length wf⟩
    rw [Conc.encode,decide_eq_true (Eq.refl sh),wfVec_iff.mpr wf]; rfl

end Transfer

namespace Transfer
variable {ty : E} {owner : Owner PoolRef} {l off n c one cap : Nat} {et : ElemTy Nat}
  {inner : WorldPerm} {v : View} {exact : Bool} {tid frame : Nat} {h : ViewHeap}

structure Site (p : Prog) (ft : FuncTypes) (g : ConcGhost) (s : ConcState) (t : ThreadState)
    (a : Activation) (r : Nat) (ty : E) (owner : Owner PoolRef) (lo hi : PosExpr)
    (l off n : Nat) : Prop where
  reg : a.ctx.val r = some (.ptr ty owner lo hi)
  table : ft.valTy r = some (.ptr ty owner lo hi)
  ptr : t.ptr r = some (l,off)
  size : ty.byteSize? p.wordWidth p.schema = some n
  pos : 0 < n
  first : a.inst.evalPos lo = some off
  last : a.inst.evalPos hi = some (off+n)
  cell : ∀ c, owner = .cell c → a.inst.byteRange c lo hi = some ⟨l,off,off+n⟩
  visible : ValVisible p s.heap g.pools g.atoms g.log a.inst t.curView (t.effView r)
    (.ptr ty owner lo hi) (.ptr l off)

theorem site (ctx : Context p types env ft g s t a w)
    (addr : address env a.ctx r one = some ⟨ty,owner,lo,hi⟩) :
    ∃ l off n, Site p ft g s t a r ty owner lo hi l off n := by
  obtain ⟨reg,n,size,oneReg⟩ := addressInv addr
  rw [index_sizeOfElem ctx.index] at size
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ reg
  cases z <;> try contradiction
  rename_i l off
  obtain ⟨z,_,interval,_⟩ := ctx.act.regsSat _ _ oneReg
  cases z <;> try contradiction
  obtain ⟨start,hs,he,pos,_⟩ := interval
  obtain ⟨b,_,_,_,hb,own,first,_⟩ := sat
  cases Option.some.inj (hs.symm.trans first)
  rw [Nat.mul_one] at he
  refine ⟨l,off,n,reg,ctx.agree.values _ _ reg,by rw [ThreadState.ptr,hr]; rfl,
    size,pos,first,he,?_,vis⟩
  intro c eq
  subst owner
  apply rangeEq _ first he (Nat.le_add_right ..)
  rw [← (blockInfo ctx.heap.heap.geometry hb).1]
  exact own

abbrev Element (p : Prog) (g : ConcGhost) (h : ViewHeap) :=
  ElemVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

abbrev Elements (p : Prog) (g : ConcGhost) (h : ViewHeap) :=
  ElemRangeVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

theorem singleton {stop} (size : et.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (last : stop = off+n)
    (els : Elements p g h tid frame v exact ⟨l,off,stop⟩ et inner) :
    Element p g h tid frame v exact l off et inner := by
  cases els with
  | nil => exact False.elim (Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) last)
  | cons sz _ head tail op =>
    cases Option.some.inj (sz.symm.trans size)
    subst stop
    cases tail with
    | nil =>
      cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
      exact head
    | cons _ hn _ rest =>
      exact False.elim (Nat.not_lt_of_ge (ReleaseFrame.range_order rest)
        (Nat.lt_add_of_pos_right hn))

theorem singleRange (size : et.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (el : Element p g h tid frame v exact l off et inner) :
    Elements p g h tid frame v exact ⟨l,off,off+n⟩ et inner :=
  .cons size pos el .nil (PCM.op_unit_right _)

theorem readRange {m} (seen : WorldVisible h w v)
    (rw : ByteRange.readWorld ⟨l,off,off+n⟩ i m = some w) :
    RangeVisible h ⟨l,off,off+n⟩ v := by
  constructor
  intro k low high
  apply seen _ _ (.inl _)
  unfold ByteRange.readWorld at rw
  split at rw
  · rename_i eq
    rw [Nat.beq_eq.mp eq] at low
    exact False.elim (Nat.not_lt_of_ge low high)
  cases eq : i.readMode m <;> rw [eq] at rw <;> cases rw
  rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]
  exact Phi.readMode eq

theorem readCell {m b} (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (seen : WorldVisible s.heap b t.curView)
    (res : Resource p g s.heap t.tid t.frameId t.curView a.inst (.mem ty c lo hi (.read m)) b) :
    ∃ et exact inner outer,
      Span p s.heap.raw a.inst ty c lo hi ⟨l,off,off+n⟩ et ∧
      Element p g s.heap t.tid t.frameId t.curView exact l off et inner ∧
      RangeVisible s.heap ⟨l,off,off+n⟩ t.curView ∧
      ByteRange.readWorld ⟨l,off,off+n⟩ a.inst m = some outer ∧ PCM.op outer inner = some b := by
  have br := atR.cell _ rfl
  cases res with
  | flat _ no => cases no
  | copy span _ rd els =>
    cases Option.some.inj (span.1.symm.trans br)
    exact ⟨_,false,.empty,_,span,singleton ((resolvedSize span.2.1 _).trans atR.size)
      atR.pos rfl els,readRange seen rd,rd,PCM.op_unit_right _⟩
  | own span _ els op =>
    cases Option.some.inj (span.1.symm.trans br)
    have rd : ByteRange.readWorld ⟨l,off,off+n⟩ a.inst (.share .one) =
        some (ByteRange.world ⟨l,off,off+n⟩ (.share .one)) := by
      rw [ByteRange.readWorld,ite_eq_right (fun eq : (off == off+n) = true =>
        Nat.ne_of_lt (Nat.lt_add_of_pos_right atR.pos) (Nat.beq_eq.mp eq))]
      rfl
    exact ⟨_,true,_,_,span,singleton ((resolvedSize span.2.1 _).trans atR.size)
      atR.pos rfl els,readRange (WorldVisible.factor op seen).1 rd,rd,op⟩

end Transfer

namespace Transfer
variable {ty : E} {pr : PoolRef} {dep : Bool} {l off n cap : Nat} {et : ElemTy Nat}
  {inner : WorldPerm} {v : View} {tid frame : Nat} {h : ViewHeap}

def Source (p : Prog) (g : ConcGhost) (s : ConcState) (a : Activation)
    (ty : E) (l off n : Nat) (v : View) (po : PackOwner PoolRef) :=
  ∃ et inner tid frame, resolveElem a.inst.poolId ty = some et ∧
    Element p g s.heap tid frame v false l off et inner ∧ RangeVisible s.heap ⟨l,off,off+n⟩ v ∧
    match po with
    | .own => inner = .empty ∧ ty.isCopy p.schema p.packs = true
    | .ro pool => ∃ pid, a.inst.poolId pool = some pid ∧ FrozenWorld g.pools pid inner ∧
        WorldVisible s.heap inner v ∧ PoolLive g.pools pid ∧ tid = 0 ∧ frame = 0

theorem poolLink (ctx : Context p types env ft g s t a w) (ok : a.ctx.pool cap pr = true) :
    ∃ pid mode, a.inst.poolId pr = some pid ∧ PoolLive g.pools pid ∧
      PoolModeAt g.pools pid mode ∧
      (mode = .rw → ∀ pe, g.pools.find? pid = some pe → pe.lastWriteView.le t.curView) := by
  unfold Ctx.pool at ok
  split at ok
  · rename_i pool m mode get
    cases of_decide_eq_true ok
    obtain ⟨pid,eq,rest⟩ := ctx.act.linked _ _ get
    exact ⟨pid,mode,eq,rest⟩
  contradiction

theorem readPool (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r ty (.pool pr dep) lo hi l off n)
    (ok : a.ctx.pool cap pr = true) (cp : ty.isCopy p.schema p.packs = true) :
    Source p g s a ty l off n (if dep then t.effView r else t.curView) .own := by
  obtain ⟨pid,mode,id,live,atMode,wr⟩ := poolLink ctx ok
  obtain ⟨q,stop,et,key,_,last,res,back⟩ := atR.visible
  cases Option.some.inj (key.symm.trans id)
  cases Option.some.inj (last.symm.trans atR.last)
  have size := (resolvedSize res _).trans atR.size
  have els := back live
  refine ⟨et,.empty,0,0,res,?_,?_,rfl,cp⟩
  all_goals
    rcases live with eq|⟨pe,get,alive⟩
    · first | exact singleton size atR.pos rfl (els.static eq).2.1 | exact (els.static eq).2.2
    have dyn := els.dynamic pe get alive
    cases m : pe.mode <;> rw [m] at dyn
    · have eq : mode = .rw := by
        rcases atMode with ⟨zero,_⟩|⟨pe',get',e⟩
        · rw [zero,ctx.heap.loans.static] at get; cases get
        cases get.symm.trans get'
        exact e.symm.trans m
      have le : pe.lastWriteView.le (if dep then t.effView r else t.curView) := by
        apply View.trans (wr eq pe get)
        split
        · exact View.left _ _
        exact View.refl _
      rw [View.le_iff_join_eq.mp le] at dyn
      first | exact singleton size atR.pos rfl dyn.2.2.1 | exact dyn.2.2.2
    obtain ⟨⟨b,vis,empty,_⟩,_,seen⟩ := dyn
    cases empty (by rw [ElemTy.isCopy_resolveElem _ _ res]; exact cp)
    first | exact singleton size atR.pos rfl vis | exact seen

theorem readFrozen (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r ty (.pool pr dep) lo hi l off n)
    (ok : a.ctx.poolRo cap pr = true) (lin : ty.isCopy p.schema p.packs ≠ true) :
    Source p g s a ty l off n (if dep then t.effView r else t.curView) (.ro pr) := by
  unfold Ctx.poolRo at ok
  split at ok
  case h_2 => contradiction
  rename_i pool m sync get
  cases of_decide_eq_true ok
  obtain ⟨pid,id,live,mode,_⟩ := ctx.act.linked _ _ get
  obtain ⟨q,stop,et,key,_,last,res,back⟩ := atR.visible
  cases Option.some.inj (key.symm.trans id)
  cases Option.some.inj (last.symm.trans atR.last)
  have els := back live
  rcases mode with ⟨eq,_⟩|⟨pe,hit,ro⟩
  · have cp := (els.static eq).1
    rw [ElemTy.isCopy_resolveElem _ _ res] at cp
    exact False.elim (lin cp)
  have alive : pe.alive = true := by
    rcases live with eq|⟨_,find,alive⟩
    · rw [eq,ctx.heap.loans.static] at hit; cases hit
    cases hit.symm.trans find; exact alive
  have dyn := els.dynamic pe hit alive
  rw [ro] at dyn
  obtain ⟨⟨b,vis,_,frozen,world⟩,_,seen⟩ := dyn
  exact ⟨et,b,0,0,res,singleton ((resolvedSize res _).trans atR.size) atR.pos rfl vis,
    seen,_,key,frozen,world,live,rfl,rfl⟩

end Transfer

namespace Transfer
variable {ty : E} {owner : Owner PoolRef} {l off n cap one : Nat} {ps : List PoolRef}
  {ds ts : List Nat} {feat : Option Nat} {dep : Bool} {po : PackOwner PoolRef}

def origin (ww : WordWidth) (h : ViewHeap) (t : ThreadState) (r l off j : Nat) :=
  let init := (h.sliceInit.find? (l,slotByteOff ww off j)).getD .empty
  let src := ((h.fieldOrigins.lookupSlot ww l off j).map SlotOrigin.originView).getD .empty
  ((t.deps.get r).join init).join src

theorem originBound (ctx : Context p types env ft g s t a w) (r l off j) :
    (origin p.wordWidth s.heap t r l off j).le s.heap.maxView := by
  refine View.join_le (View.join_le (View.trans (t.deps.get_le r) ctx.views.acquire) ?_) ?_
  · cases e : s.heap.sliceInit.find? (l,slotByteOff p.wordWidth off j) with
    | none => exact View.bot _
    | some v => exact ctx.heap.sliceInitBound _ _ e
  cases e : s.heap.fieldOrigins.lookupSlot p.wordWidth l off j with
  | none => exact View.bot _
  | some v => exact ctx.heap.fieldOriginsBound _ _ e

def receiving (ww : WordWidth) (h : ViewHeap) (t : ThreadState) (r l off : Nat) (ds : List Nat) (u : ThreadState) :=
  ds.zipIdx.foldl (fun a z => Conc.attach a z.1 (origin ww h t r l off z.2)) u

theorem readAt {bs xs u} (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r ty owner lo hi l off n)
    (sz : ty.byteSize? p.wordWidth [] = some n)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ (t.effView r))
    (read : s.heap.raw.readBytes l off n = some bs)
    (decode : Conc.decode p.wordWidth s.heap.raw ty bs = some xs) (bind : t.bindVals ds xs = some u) :
    Conc.load p.wordWidth ft s t r ds = some (s,receiving p.wordWidth s.heap t r l off ds u,.ordLoad l off n) := by
  have eq := seen.read ctx.heap.consistent (off := off) (n := n) (Nat.le_refl _) (Nat.le_refl _)
  unfold Conc.load
  apply via atR.table
  apply via atR.ptr
  apply via sz
  apply via (eq.trans read)
  apply via decode
  exact via bind rfl

theorem readBits {rep unaligned tid frame v exact inner pk} {b : Activation}
    (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r (.bits rep unaligned) owner lo hi l off n)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ v) (le : v.le (t.effView r))
    (el : Element p g s.heap tid frame v exact l off (.bits rep unaligned) inner)
    (out : dataOut env x (.bits rep unaligned) ds pk dep po = some y)
    (loc : Local p g s.heap t b t x a.inst) :
    ∃ u, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Local p g s.heap t b u y a.inst ∧ Bounds s.heap u := by
  cases pk <;> try contradiction
  obtain ⟨d,rfl,bind⟩ := SoundnessEffect.bind1 (show x.bindVs ds [.bits rep] = some y from out)
  cases el with
  | bits read =>
    obtain ⟨z,decode,sat⟩ := decodeBits a.inst p g s.heap.raw (readSize read) unaligned
    have size : rep.byteSize = n := Option.some.inj atR.size
    subst n
    let src := origin p.wordWidth s.heap t r l off 0
    let u := t.set d z
    have run := readAt ctx atR rfl (seen.mono le) read decode
      (show t.bindVals [d] [z] = some u from rfl)
    have bound := originBound ctx r l off 0
    have localSet := loc.set bind rfl sat (by cases rep <;> cases z <;> trivial)
    have view : ViewWf s.heap u w :=
      ⟨ctx.views.release,ctx.views.current,ctx.views.acquire,ctx.views.readable⟩
    have acq := (acquire view bound).1
    refine ⟨_,run,localSet.move ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      (View.refl _) (View.left _ _) ?_,acq.release,acq.current,acq.acquire⟩
    intro k _
    refine ⟨rfl,View.join_le (View.left _ _) ?_⟩
    change (u.deps.get k).le (u.curView.join
      (((u.deps.grow (View.left _ src)).set d src (View.right _ _)).get k))
    by_cases eq : k = d
    · subst k
      change ((t.deps.erase d).get d).le _
      rw [RegDep.get_erase]; exact View.bot _
    rw [RegDep.get_other _ eq,RegDep.get_grow]; exact View.right _ _

theorem loadSource (ctx : Context p types env ft g s t a w)
    (active : Factor a.frameWorld w)
    (run : Verify.access env a.ctx r one cap ts feat none false = some (ty,dep,po,x)) :
    x = a.ctx ∧ authorities env a.ctx ty ts = true ∧ po.closedIn a.ctx.names = true ∧
    ∃ owner lo hi l off n, Site p ft g s t a r ty owner lo hi l off n ∧
      Source p g s a ty l off n (if dep then t.effView r else t.curView) po := by
  obtain ⟨⟨ty',o,lo,hi⟩,addr,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have auth := (Bool.and_eq_true_iff.mp (guarded gd)).2
  obtain ⟨l,off,n,atR⟩ := site ctx addr
  cases o with
  | cell c =>
    obtain ⟨u,orig,run⟩ := option_bind_some run
    clear orig
    cases u <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,check,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨has,cp⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded check)).1
    rw [(index_sound ctx.index).prog] at cp
    have get := of_decide_eq_true has
    obtain ⟨b,res,fac⟩ := Phi.hidden (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr get))
      ctx.act.resources
    have seen := worldFactor (fac.trans active) ctx.views.readable.toWorldVisible
    cases res with
    | flat _ bad => cases bad
    | own _ lin => cases lin.symm.trans cp
    | copy sp _ rd els =>
      cases Option.some.inj (sp.1.symm.trans (atR.cell _ rfl))
      refine ⟨rfl,auth,rfl,_,_,_,_,_,_,atR,_,.empty,t.tid,t.frameId,sp.2.1,?_,readRange seen rd,rfl,cp⟩
      exact singleton ((resolvedSize sp.2.1 _).trans atR.size) atR.pos rfl els
  | pool pr d =>
    change (if ty'.isCopy env.schema env.packs then _ else _) = _ at run
    split at run <;> rename_i copy <;> rw [(index_sound ctx.index).prog] at copy
    · obtain ⟨_,test,eq⟩ := option_bind_some run
      cases eq
      exact ⟨rfl,auth,rfl,_,_,_,_,_,_,atR,readPool ctx atR (guarded test) copy⟩
    obtain ⟨_,test,eq⟩ := option_bind_some run
    cases eq
    have cl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (ctx.act.valsClosed _ _ atR.reg)).1).2
    exact ⟨rfl,auth,cl,_,_,_,_,_,_,atR,readFrozen ctx atR (guarded test) copy⟩

end Transfer

section Installation
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {op : MemOp}
  {limit : Nat} {mmio : MmioOracle} {ext : ExternOracle}

structure Scheduled (p : Prog) (types : ProgTypes) (env : Env) (ft : FuncTypes) (g : ConcGhost)
    (s : ConcState) (c : SchedChoice) (t : ThreadState) (tg : ThreadGhost)
    (next : Expr) (y : Ctx) : Prop where
  wf : ConcStateWf p types s
  get : s.threads.find? c.tid = some t
  ghost : g.threads.find? c.tid = some tg
  active : t.completed = none
  ctx : Context p types env ft g s (resumed t next) tg.toActivation tg.threadWorld
  frame : Factor tg.frameWorld tg.threadWorld
  cont : TypeReplay.CheckedExpr env tg.func ft y next
  verified : ∃ z, verifyExpr env tg.func y next = some z

def Result (p : Prog) (types : ProgTypes) (s : ConcState) (c : SchedChoice)
    (t : ThreadState) (ft : FuncTypes) (limit : Nat) (op : MemOp) :=
  ∃ b u ev, Conc.memory p ft limit c s t op = some (b,u,ev) ∧
    ConcStateWf p types {b with threads := b.threads.insert c.tid u}

/-! The frame proof keeps the concrete ghost it constructs. This lets memory
steps expose permission changes even when initialization changes a slot's mode. -/
private def Witness (p : Prog) (types : ProgTypes) (env : Env) (g : ConcGhost)
    (s : ConcState) (c : SchedChoice) (t : ThreadState) (ft : FuncTypes) (limit : Nat) (op : MemOp) :=
  ∃ b u ev g', Conc.memory p ft limit c s t op = some (b,u,ev) ∧
    GhostStep p types s env g c {b with threads := b.threads.insert c.tid u} g' ⟨c.tid,ev⟩

private theorem Witness.result (sch : Scheduled p types env ft g s c t tg next y)
    (step : Witness p types env g s c (resumed t next) ft limit op) :
    Result p types s c (resumed t next) ft limit op := by
  obtain ⟨b,v,ev,_,run,ghost⟩ := step
  exact ⟨b,v,ev,run,ghost.toStateWf sch.wf.verified sch.wf.collected sch.ctx.index⟩

private def PostAt (p : Prog) (types : ProgTypes) (env : Env) (g : ConcGhost)
    (s : ConcState) (c : SchedChoice) (tg : ThreadGhost) (h : ViewHeap) (addr : Nat)
    (u : ThreadState) (D : WorldPerm → WorldPerm → Prop) (g' : ConcGhost) (a : ThreadGhost) :=
  ConcGhost.Valid p types {install s h c.tid u with nextAddr := addr} env g' ∧
    u.completed = none ∧ g'.threads.find? c.tid = some a ∧
    (∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k) ∧
    D tg.threadWorld a.threadWorld ∧ D g.globalWorld g'.globalWorld ∧
    PackLogExt g.log g'.log ∧
    (Prov.StackRetProv p (RetSpec.ofFunc tg.func tg.inst) tg.rootRet tg.saved →
      Prov.StackRetProv p (RetSpec.ofFunc a.func a.inst) a.rootRet a.saved) ∧
    (∀ pid pe, g.pools.find? pid = some pe →
      ∃ pe', g'.pools.find? pid = some pe' ∧ pe'.alive = pe.alive ∧ pe'.worlds = pe.worlds) ∧
    ∀ pid pe', g'.pools.find? pid = some pe' →
      ∃ pe, g.pools.find? pid = some pe ∧ pe'.worlds = pe.worlds

private def Post (p : Prog) (types : ProgTypes) (env : Env) (g : ConcGhost)
    (s : ConcState) (c : SchedChoice) (tg : ThreadGhost) (h : ViewHeap) (addr : Nat)
    (u : ThreadState) (D : WorldPerm → WorldPerm → Prop) :=
  ∃ g' a, PostAt p types env g s c tg h addr u D g' a

/-- Keep the identity of the installed activation and the unchanged tables. -/
private def Installed (p : Prog) (types : ProgTypes) (env : Env) (g : ConcGhost)
    (s : ConcState) (c : SchedChoice) (tg : ThreadGhost) (h : ViewHeap) (addr : Nat)
    (u : ThreadState) (D : WorldPerm → WorldPerm → Prop) (y : Ctx) (i : Inst) (fw : WorldPerm) :=
  ∃ g' a, PostAt p types env g s c tg h addr u D g' a ∧
    g'.log = g.log ∧ g'.pools = g.pools ∧ g'.atoms = g.atoms ∧
    a.ctx = y ∧ a.inst = i ∧ a.frameWorld = fw ∧ a.saved = tg.saved

private theorem Installed.post {h addr D fw}
    (ins : Installed p types env g s c tg h addr u D y i fw) :
    Post p types env g s c tg h addr u D := by
  obtain ⟨_,_,post,_⟩ := ins
  exact ⟨_,_,post⟩

private structure Flow (s : ConcState) (ev : ConcAction) (D : WorldPerm → WorldPerm → Prop) : Prop where
  other : ∀ {a b}, D a b → ∀ k, (∀ l j, k ≠ .slot l j) →
    (∀ l, k ≠ .stackFrame l) → (∀ l, k ≠ .baseOwn l) → b.lookup k = a.lookup k
  stable : ∀ {a b}, D a b → ∀ l j, l < s.heap.raw.nextLoc →
    (a.lookup (.slot l j) = .imm ∨ a.lookup (.slot l j) = .empty) →
    b.lookup (.slot l j) = a.lookup (.slot l j)
  atomic : ∀ {a b}, D a b → ∀ {l j d obj},
    b.lookup (.slot l j) = .atomic d obj → a.lookup (.slot l j) = .atomic d obj
  keep : ∀ {a b}, D a b → ∀ k, TrackedKey s.heap.raw.nextLoc k → a.lookup k ≠ .empty →
    b.lookup k ≠ .empty ∨ ∃ l j stack, k = .slot l j ∧ ev = .free l stack

private theorem Flow.identical (s ev) : Flow s ev Eq :=
  ⟨fun eq _ _ _ _ => by cases eq; rfl,fun eq _ _ _ _ => by cases eq; rfl,
    fun eq => by cases eq; exact fun h => h,
    fun eq _ _ h => by cases eq; exact .inl h⟩

private theorem Flow.origin {ev D a b} (flow : Flow s ev D) (step : D a b) (k : Key)
    (atom : AtomicOrDead s.heap.raw.nextLoc k (b.lookup k)) :
    AtomicOrDead s.heap.raw.nextLoc k (a.lookup k) := by
  cases k <;> try contradiction
  case slot l j =>
    cases eq : b.lookup (.slot l j) <;> rw [eq] at atom <;> try contradiction
    rw [flow.atomic step eq]
    exact atom
  case poolDead pid =>
    rw [flow.other step (.poolDead pid) (fun _ _ bad => nomatch bad)
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)] at atom
    exact atom

private theorem PostAt.ghost {h addr ev D g' a}
    (post : PostAt p types env g s c tg h addr u D g' a)
    (sch : Scheduled p types env ft g s c t tg next y)
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (flow : Flow s ev D) (access : AccessDelta s g c ⟨c.tid,ev⟩)
    (heap : ∀ g', PackLogExt g.log g'.log →
      HeapDelta p.wordWidth s g c {install s h c.tid u with nextAddr := addr} g' ⟨c.tid,ev⟩) :
    GhostStep p types s env g c {install s h c.tid u with nextAddr := addr} g' ⟨c.tid,ev⟩ := by
  obtain ⟨ok,done,hit,others,st,sg,log,_,pools,prior⟩ := post
  have handles (k) := flow.other st (.threadHandle k) (fun _ _ bad => nomatch bad)
    (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
  refine ⟨sch.wf.status,fun _ => ok,rfl,
    fun i ne _ _ => ⟨others i ne,.inl (SortedMap.find?_insert_ne _ _ ne)⟩,?_,?_,?_,access,heap g' log⟩
  · rw [flow.other sg (.effect .exit 0) (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)]
    exact id
  · refine ⟨fun k e => False.elim (ns k e),fun k e => False.elim (nj k e),?_,?_⟩
    · intro k b _ _ get hold _
      cases sch.ghost.symm.trans get
      exact ⟨u,a,SortedMap.find?_insert_same ..,hit,done,(handles k).trans hold⟩
    intro _ k b get ne
    cases hit.symm.trans get
    exact ⟨tg,sch.ghost,fun eq => ne ((handles k).trans eq)⟩
  refine ⟨fun l j lt emp => (flow.stable sg l j lt (.inr emp)).trans emp,
    ?_,?_,?_,?_,?_,?_,?_,fun k _ _ e => False.elim (nj k e)⟩
  · intro pid emp ne
    exact False.elim (ne ((flow.other sg (.poolDead pid) (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (fun _ bad => nomatch bad)).trans emp))
  · intro k tracked old
    cases k <;> try contradiction
    case slot l j => rw [flow.stable sg l j tracked old]; exact old
    case poolCap pid =>
      rw [flow.other sg (.poolCap pid) (fun _ _ bad => nomatch bad)
        (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)]
      exact old
  · intro tid b k _ get atom
    by_cases eq : tid = c.tid
    · subst tid
      cases hit.symm.trans get
      exact .inl ⟨tg,sch.ghost,flow.origin st k atom⟩
    rw [others tid eq] at get
    exact .inl ⟨b,get,atom⟩
  · intro pid pe' w k _ get mem atom
    obtain ⟨pe,find,ws⟩ := prior _ _ get
    exact .inl ⟨pe,w,find,ws ▸ mem,atom⟩
  · intro b k get tracked ne _
    cases sch.ghost.symm.trans get
    rcases flow.keep st k tracked ne with keep | free
    · exact .inl ⟨a,hit,keep⟩
    exact .inr (.inr (.inr (.inl free)))
  all_goals
    intro pid pe w k get alive mem _ ne _
    obtain ⟨pe',find,same,ws⟩ := pools _ _ get
    exact .inl ⟨pe',find,same.trans alive,w,ws.symm ▸ mem,ne⟩

private theorem Post.finish {h addr ev D}
    (post : Post p types env g s c tg h addr u D)
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := addr},u,ev))
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (flow : Flow s ev D) (access : AccessDelta s g c ⟨c.tid,ev⟩)
    (heap : ∀ g', PackLogExt g.log g'.log →
      HeapDelta p.wordWidth s g c {install s h c.tid u with nextAddr := addr} g' ⟨c.tid,ev⟩) :
    Witness p types env g s c (resumed t next) ft limit op := by
  obtain ⟨_,_,atStep⟩ := post
  exact ⟨_,_,_,_,run,atStep.ghost sch ns nj flow access heap⟩

private theorem Post.result {h addr ev D}
    (post : Post p types env g s c tg h addr u D)
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := addr},u,ev)) :
    Result p types s c (resumed t next) ft limit op := by
  obtain ⟨g',_,ok,_⟩ := post
  exact ⟨_,_,_,run,sch.wf.verified,sch.wf.collected,sch.wf.status,fun _ => ⟨env,g',sch.ctx.index,ok⟩⟩

private theorem Post.quiet {ev D}
    (post : Post p types env g s c tg s.heap s.nextAddr u D)
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op = some (s,u,ev))
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (flow : Flow s ev D) (access : AccessDelta s g c ⟨c.tid,ev⟩) :
    Witness p types env g s c (resumed t next) ft limit op :=
  post.finish sch run ns nj flow access (fun _ log =>
    ⟨Nat.le_refl _,Nat.le_refl _,log,sch.ctx.heap.consistent.ordered,.inl ⟨rfl,rfl⟩⟩)

private theorem pureAccess (s g c) : AccessDelta s g c ⟨c.tid,.pure⟩ := by
  refine ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,?_,
    (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
  rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e

private theorem Scheduled.localPost (sch : Scheduled p types env ft g s c t tg next y)
    (loc : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (bound : Bounds s.heap u) : Post p types env g s c tg s.heap s.nextAddr u Eq := by
  have ctx := sch.ctx
  have heap := SoundnessEffect.quiet_step ctx.valid ctx.index ctx.schema ctx.quiet tg.toActivation u.curView
  have ok := (SoundnessEffect.commit_valid ctx.valid sch.get sch.ghost sch.active
    ctx.func sch.cont sch.verified heap loc bound).2
  refine ⟨replaceGhost g c.tid y i,{tg with ctx := y,inst := i},ok,loc.same.done.trans sch.active,
    ?_,fun _ ne => SoundnessEffect.replace_other g y i ne,rfl,rfl,packLogExt_refl _,
    Prov.StackRetProv.ofStep (tg := tg) ctx.valid sch.ghost sch.get sch.active loc.scope,
    fun _ pe get => ⟨pe,get,rfl,rfl⟩,fun _ pe get => ⟨pe,get,rfl⟩⟩
  rw [replace_find,sch.ghost,Option.map_some,ite_eq_left rfl]

theorem Scheduled.quiet (sch : Scheduled p types env ft g s c t tg next y)
    {ev} (run : Conc.memory p ft limit c s (resumed t next) op = some (s,u,ev))
    (loc : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (bound : Bounds s.heap u) : Result p types s c (resumed t next) ft limit op := by
  have ctx := sch.ctx
  have heap := SoundnessEffect.quiet_step ctx.valid ctx.index ctx.schema ctx.quiet tg.toActivation u.curView
  exact ⟨_,_,_,run,SoundnessEffect.commit sch.wf ctx.index ctx.valid sch.get sch.ghost sch.active
    ctx.func sch.cont sch.verified heap loc bound⟩

theorem Scheduled.regs (sch : Scheduled p types env ft g s c t tg next y)
    (ok : Registers p ft g s (resumed t next) tg.toActivation y op) :
    Result p types s c (resumed t next) ft limit op := by
  obtain ⟨b,j,run,loc,cur,acq,rel⟩ := ok
  apply sch.quiet (run limit c) loc
  have v := sch.ctx.views
  exact ⟨by rw [rel,cur]; exact v.release,by rw [cur,acq]; exact v.current,
    by rw [acq]; exact v.acquire⟩

private theorem dispatchAt {P : ConcState → ConcEvent → Prop}
    (idx : Verify.index p = some env) (ok : ConcGhost.Valid p types s env g)
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.mem op) next)
    (execute : ∀ {ft tg y}, Scheduled p types env ft g s c t tg next y →
      memory env tg.ctx op = some y →
        ∃ b u ev, Conc.memory p ft limit c s (resumed t next) op = some (b,u,ev) ∧
          P {b with threads := b.threads.insert c.tid u} ⟨c.tid,ev⟩) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ P s' ev := by
  obtain ⟨run,_,hit,id,on,join,_⟩ := choice
  rw [get] at hit; cases hit
  obtain ⟨tg,ga,_,_,tw,_⟩ := SoundnessEffect.at_thread ok get (packLogExt_refl _)
  have body := tw.body
  rw [ThreadBodyWf,on] at body
  obtain ⟨_,act,⟨ft,func,checked,z,verified⟩,_,_,_,prod⟩ := body
  rw [expr] at checked verified
  obtain ⟨y,edge,_,cont⟩ := checked.step_inv
  obtain ⟨_,edge',after⟩ := option_bind_some verified
  rw [edge] at edge'; cases edge'
  have ctx : Context p types env ft g s (resumed t next) tg.toActivation tg.threadWorld :=
    ⟨ok,idx,SoundnessEffect.schema_ok wf idx,act,checked.agrees,
      ⟨tw.views.release,tw.views.current,tw.views.acquire,tw.views.readable⟩,wf.collected,func⟩
  obtain ⟨rest,_,sum⟩ := option_bind_some prod
  obtain ⟨b,u,ev,step,preserved⟩ := execute (ft := ft) (tg := tg)
    ⟨wf,get,ga,on,ctx,⟨rest,sum⟩,cont,z,after⟩ edge
  refine ⟨_,⟨c.tid,ev⟩,?_,preserved⟩
  rw [stepConc,run,get]
  dsimp only
  rw [on,join,id]
  have ne : (c.tid != c.tid) = false := by
    change (!(c.tid == c.tid)) = false
    rw [nat_beq_self]; rfl
  rw [ne,func,ite_eq_right (by intro bad; cases bad)]
  dsimp only
  have eq : Conc.transition p ft mmio ext limit s t c = some (b,u,ev) := by
    rw [Conc.transition,expr]; exact step
  rw [eq]

theorem dispatch {P : ConcState → Prop}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.mem op) next)
    (execute : ∀ {env ft g tg y}, Scheduled p types env ft g s c t tg next y →
      memory env tg.ctx op = some y →
        ∃ b u ev, Conc.memory p ft limit c s (resumed t next) op = some (b,u,ev) ∧
          P {b with threads := b.threads.insert c.tid u}) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ P s' := by
  obtain ⟨env,g,idx,ok⟩ := wf.model choice.1
  exact dispatchAt (P := fun s' _ => P s') idx ok wf choice get expr
    (fun sch edge => execute sch edge)

theorem trapped (wf : ConcStateWf p types s)
    (run : Conc.memory p ft limit c s t op = some ({s with status := .trapped},t,.stackOverflow)) :
    Result p types s c t ft limit op :=
  ⟨_,_,_,run,wf.verified,wf.collected,(by intro bad; cases bad),(by intro bad; cases bad)⟩

end Installation


section Loads
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat}
  {one cap : Nat} {ts ds : List Nat} {feat : Option Nat} {pk : Option (Nat × Option Nat)}

theorem below {raw : RawHeap} {l b} (wf : raw.wellFormed ww = true)
    (get : raw.getBlock l = some b) : l < raw.nextLoc := by
  obtain ⟨xs,k,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    split at get
    · rename_i eq
      subst l
      repeat rw [Bool.and_eq_true] at first
      exact of_decide_eq_true first.1.1.1.1.1.1.1
    exact ih good get

theorem readNe {a b : WorldPerm} {k} (fac : Factor a b)
    (rd : (a.lookup k).isReadable = true) : b.lookup k ≠ .empty := by
  obtain ⟨_,op⟩ := fac
  have seen := Phi.keepRead (SortedFinMap.op_lookup op k) rd
  intro eq; rw [eq] at seen; cases seen

theorem pathCap {pid q}
    (ctx : Context p types env ft g s t a w) (path : PoolDominates g.pools pid q)
    (live : PoolLive g.pools pid) :
    PoolLive g.pools q ∧ (q = pid ∨ q = 0 ∨ g.poolWorld.lookup (.poolCap q) ≠ .empty) := by
  have loans := ctx.heap.loans
  induction path with
  | refl => exact ⟨live,.inl rfl⟩
  | static => exact ⟨.inl rfl,.inr (.inl rfl)⟩
  | @frozen pid q pe sync get md mem =>
    have on : pe.alive = true := by
      rcases live with eq | ⟨_,hit,on⟩
      · rw [eq,loans.static] at get; cases get
      cases hit.symm.trans get; exact on
    have entry := loans.entries _ _ get
    rw [md] at entry
    obtain ⟨elem,m,rd⟩ := entry.2.2.2.2 on q mem
    have member : elem.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,md]
      exact .tail _ (mem_map_of_mem _ m)
    obtain ⟨_,_,pool,_,total⟩ := ConcStateWf.pool_disjoint_world ctx.valid get member
    exact ⟨loans.authority q (readNe ⟨_,total⟩ rd),.inr (.inr (readNe ⟨_,pool⟩ rd))⟩
  | trans _ _ left right =>
    obtain ⟨mid,prior⟩ := left live
    obtain ⟨last,eq|cap⟩ := right mid
    · subst_vars; exact ⟨last,prior⟩
    exact ⟨last,.inr cap⟩

theorem exclusiveAt {a b : WorldPerm} {q : Perm} {k}
    (fac : Factor a b) (ex : PCM.Exclusive q) (hit : a.lookup k = q) : b.lookup k = q := by
  obtain ⟨_,op⟩ := fac
  have atK := SortedFinMap.op_lookup op k
  rw [hit] at atK
  rw [ex _ _ atK,PCM.op_unit_right] at atK
  exact (Option.some.inj atK).symm

private theorem heldSlots {l off n q} (fac : Factor (slotRange l off (off+n) q) w)
    (ex : PCM.Exclusive q) (b) (low : off ≤ b) (high : b < off+n) :
    w.lookup (.slot l b) = q := by
  apply exclusiveAt fac ex
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]

private theorem siteBelow {ty owner l off n}
    (sch : Scheduled p types env ft g s c t tg next y)
    (site : Site p ft g s (resumed t next) tg.toActivation r ty owner lo hi l off n) :
    l < s.heap.raw.nextLoc := by
  obtain ⟨z,hr,sat,_⟩ := sch.ctx.act.regsSat _ _ site.reg
  cases z <;> try contradiction
  have ptr := site.ptr
  rw [ThreadState.ptr,hr] at ptr
  cases ptr
  obtain ⟨_,_,_,_,hb,_⟩ := sat
  exact below sch.ctx.heap.heap.geometry hb

private theorem accessView (t : ThreadState) (r : Nat) (dep : Bool) :
    let view := if dep then t.effView r else t.curView
    view = t.curView ∨ ∃ k, view = t.curView.join (t.deps.get k) := by
  cases dep
  · exact .inl rfl
  exact .inr ⟨r,rfl⟩

private theorem loadAccess {ty owner l off n dep po}
    (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (acc : Verify.access env tg.ctx r one cap ts feat none false = some (ty,dep,po,tg.ctx))
    (site : Site p ft g s (resumed t next) tg.toActivation r ty owner lo hi l off n)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ (if dep then t.effView r else t.curView)) :
    AccessDelta s g c ⟨c.tid,.ordLoad l off n⟩ := by
  refine ⟨?_,by intros; contradiction,by intros; contradiction,?_,
    (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
  case refine_2 =>
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  intro _ _ _ eq
  cases eq
  refine ⟨site.pos,siteBelow sch site,t,tg,_,sch.get,sch.ghost,?_,seen,?_⟩
  · cases dep
    · exact .inl rfl
    exact .inr ⟨r,addr,rfl⟩
  intro j low high
  have ctx := sch.ctx
  obtain ⟨⟨ty',o,lo',hi'⟩,addr,acc⟩ := option_bind_some acc
  cases (addressInv addr).1.symm.trans site.reg
  obtain ⟨_,_,acc⟩ := option_bind_some acc
  cases owner with
  | cell cell =>
    obtain ⟨u,orig,acc⟩ := option_bind_some acc
    clear orig
    cases u <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    rename_i rm
    obtain ⟨_,check,_⟩ := option_bind_some acc
    obtain ⟨has,cp⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded check)).1
    rw [(index_sound ctx.index).prog] at cp
    obtain ⟨b,res,fac⟩ := Phi.hidden (SoundnessEffect.cap_mem (of_decide_eq_true has)) ctx.act.resources
    cases res with
    | flat _ bad => cases bad
    | own _ lin => cases lin.symm.trans cp
    | copy sp _ rd _ =>
      cases Option.some.inj (sp.1.symm.trans (site.cell _ rfl))
      apply Or.inl
      apply readNe (fac.trans sch.frame)
      unfold ByteRange.readWorld at rd
      split at rd
      · rename_i e
        have eq : off = off+n := Nat.beq_eq.mp e
        exact False.elim (Nat.not_lt_of_ge (eq ▸ low : off+n ≤ j) high)
      cases e : tg.inst.readMode rm <;> rw [e] at rd <;> cases rd
      rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]
      exact Phi.readMode e
  | pool pr d =>
    have has : ∃ m mode, tg.ctx.cap cap = some (.poolCap pr m mode) := by
      change (if ty.isCopy env.schema env.packs then _ else _) = _ at acc
      split at acc
      · obtain ⟨_,test,_⟩ := option_bind_some acc
        have ok := guarded test
        unfold Ctx.pool at ok
        split at ok
        · cases of_decide_eq_true ok; exact ⟨_,_,by assumption⟩
        contradiction
      obtain ⟨_,test,_⟩ := option_bind_some acc
      have ok := guarded test
      unfold Ctx.poolRo at ok
      split at ok
      · cases of_decide_eq_true ok; exact ⟨_,_,by assumption⟩
      contradiction
    obtain ⟨m,mode,get⟩ := has
    obtain ⟨pid,id,live,_⟩ := ctx.act.linked _ _ get
    have held : tg.threadWorld.lookup (.poolCap pid) ≠ .empty := by
      obtain ⟨_,res,fac⟩ := Phi.hidden (SoundnessEffect.cap_mem get) ctx.act.resources
      cases res with
      | flat den =>
        obtain ⟨_,hit,run⟩ := option_bind_some den
        cases id.symm.trans hit
        obtain ⟨_,rd,eq⟩ := option_bind_some run
        cases eq
        apply readNe (fac.trans sch.frame)
        rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]
        exact Phi.readMode rd
    obtain ⟨_,_,_,key,_,last,_,back⟩ := site.visible
    cases key.symm.trans id
    cases last.symm.trans site.last
    have ptr := back live
    rcases live with zero | ⟨pe,find,on⟩
    · obtain ⟨blk,hb,_,_,_,st,_⟩ := ptr.block
      subst pid
      exact .inr (.inl ⟨.inl held,blk,hb,st rfl⟩)
    have dyn := ptr.dynamic pe find on
    cases md : pe.mode <;> rw [md] at dyn
    · exact .inr (.inr (.inl ⟨pid,pe,held,find,on,
        .inl ⟨md,by rw [dyn.1 j low high]; intro e; cases e⟩⟩))
    rename_i sync
    rcases dyn.2.1 j low high with st | ⟨q,qe,path,found,alive,owned⟩
    · exact .inr (.inl ⟨.inr ⟨pid,pe,sync,held,find,on,md⟩,st⟩)
    have bytes : (qe.mode = .rw ∧ qe.rwBytes.lookup (.slot l j) ≠ .empty) ∨
        ((∃ z, qe.mode = .ro z) ∧ (qe.roOuter.lookup (.slot l j) ≠ .empty ∨
          ∃ e ∈ qe.roOwned, e.world.lookup (.slot l j) ≠ .empty)) := by
      rcases owned with ⟨rw,slot⟩ | ⟨w,mem,rd⟩
      · exact .inl ⟨rw,by rw [slot]; intro e; cases e⟩
      have ne : w.lookup (.slot l j) ≠ .empty := by intro e; rw [e] at rd; cases rd
      cases mode : qe.mode <;> rw [PoolEntry.worlds,mode] at mem
      · cases mem with
        | head => exact .inl ⟨rfl,ne⟩
        | tail _ bad => cases bad
      refine .inr ⟨⟨_,rfl⟩,?_⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact .inl ne
      obtain ⟨e,em,rfl⟩ := mem_map_elim m
      exact .inr ⟨e,em,ne⟩
    rcases (pathCap ctx path (.inr ⟨pe,find,on⟩)).2 with rfl | zero | cap
    · exact .inr (.inr (.inl ⟨_,_,held,found,alive,bytes⟩))
    · rw [zero,ctx.heap.loans.static] at found; cases found
    exact .inr (.inr (.inr ⟨_,_,_,_,_,held,find,on,md,path,cap,found,alive,bytes⟩))

private theorem loadBitsGhost (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (edge : memory env tg.ctx (.load r one cap ts feat ds pk) = some y)
    (scalar : pk = none) :
    Witness p types env g s c (resumed t next) ft limit (.load r one cap ts feat ds pk) := by
  subst pk
  obtain ⟨⟨ty,dep,po,x⟩,accessed,out⟩ := option_bind_some edge
  obtain ⟨rfl,_,_,owner,lo,hi,l,off,n,atR,et,inner,tid,frame,res,el,seen,_⟩ :=
    loadSource sch.ctx sch.frame accessed
  cases ty <;> try contradiction
  cases res
  have le : (if dep then (resumed t next).effView r else (resumed t next).curView).le
      ((resumed t next).effView r) := by
    split
    · exact View.refl _
    exact View.left _ _
  obtain ⟨u,read,loc,bound⟩ := readBits sch.ctx atR seen le el out (Local.start sch.ctx.act)
  exact (sch.localPost loc bound).quiet sch read (fun _ bad => nomatch bad)
    (fun _ bad => nomatch bad) (.identical ..) (loadAccess sch addr accessed atR seen)

theorem loadBits (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (edge : memory env tg.ctx (.load r one cap ts feat ds pk) = some y)
    (scalar : pk = none) :
    Result p types s c (resumed t next) ft limit (.load r one cap ts feat ds pk) :=
  Witness.result sch (loadBitsGhost sch addr edge scalar)

/-- All instructions that change only registers and nominal witnesses. -/
def registerOp : MemOp → Bool
  | .load .. | .store .. | .put .. | .take .. | .putTag .. | .mkPack .. | .openPack ..
  | .pushStack .. | .popStack .. | .freeCell .. => false
  | _ => true

private theorem registerStepGhost {op} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx op = some y) (reg : registerOp op = true) :
    Witness p types env g s c (resumed t next) ft limit op := by
  suffices Registers p ft g s (resumed t next) tg.toActivation y op by
    obtain ⟨b,j,run,loc,cur,acq,rel⟩ := this
    have v := sch.ctx.views
    have post := sch.localPost loc ⟨by rw [rel,cur]; exact v.release,
      by rw [cur,acq]; exact v.current,by rw [acq]; exact v.acquire⟩
    exact post.quiet sch (run limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (.identical ..) (pureAccess ..)
  have ctx := sch.ctx
  cases op <;> try contradiction
  case splitCut => exact splitCut ctx edge
  case splitIdxPos => exact splitIdxPos ctx edge
  case lenJoin => exact lenJoin ctx edge
  case lenBytes => exact lenBytes ctx edge
  case oneLen => exact oneLen ctx edge
  case zeroLen => exact zeroLen ctx edge
  case ptrSplit => exact ptrSplit ctx edge
  case ptrJoin => exact ptrJoin ctx edge
  case ptrField => exact ptrField ctx edge
  case staticPtr => exact staticPtr ctx sch.wf.verified edge
  case mkFnPtr => exact mkFnPtr ctx edge
  case mkClosure => exact mkClosure ctx edge

theorem registerStep {op} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx op = some y) (reg : registerOp op = true) :
    Result p types s c (resumed t next) ft limit op :=
  Witness.result sch (registerStepGhost sch edge reg)

end Loads


namespace Transfer
variable {ty : E} {owner : Owner PoolRef} {l off n cap one j c : Nat} {ps : List PoolRef}
  {ds ts vs : List Nat} {feat : Option Nat} {dep : Bool} {po : PackOwner PoolRef}
  {rep : BitsRep} {unaligned : Bool} {tok : Option Nat} {b : AllocBlock}

theorem mutate {write}
    (ctx : Context p types env ft g s t a w)
    (run : Verify.access env a.ctx r one cap ts feat (some j) write = some (ty,dep,po,x)) :
    dep = false ∧ po = .own ∧ authorities env a.ctx ty ts = true ∧
    ∃ c lo hi l off n z, Site p ft g s t a r ty (.cell c) lo hi l off n ∧
      a.ctx.take cap = some (.mem ty c lo hi (if write then .uninit else full),z) ∧
      z.bindC j (.mem ty c lo hi (if write then full else .uninit)) = some x := by
  obtain ⟨⟨ty',o,lo,hi⟩,addr,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases o <;> try contradiction
  obtain ⟨z,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run
  cases eq
  obtain ⟨_,_,_,atR⟩ := site ctx addr
  exact ⟨rfl,rfl,(Bool.and_eq_true_iff.mp (guarded gd)).2,_,_,_,_,_,_,z,
    atR,Ctx.useC_iff.mp use,bind⟩

theorem uninit {i : Inst} (br : i.byteRange c lo hi = some ⟨l,off,off+n⟩)
    (pos : 0 < n) (ty : E) (tid frame) :
    denoteFlatCap p.wordWidth i tid frame (.mem ty c lo hi .uninit) = some (slotRange l off (off+n) .uninit) := by
  rw [denoteFlatCap,br]
  case x_1 => intros; contradiction
  dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld]
  rw [ite_eq_right (fun eq : (off == off+n) = true =>
    Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) (Nat.beq_eq.mp eq))]
  rfl

theorem fullRead (i : Inst) (l off : Nat) (pos : 0 < n) :
    ByteRange.readWorld ⟨l,off,off+n⟩ i (.share .one) = some (slotRange l off (off+n) (.share .one)) := by
  rw [ByteRange.readWorld,ite_eq_right (fun eq : (off == off+n) = true =>
    Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) (Nat.beq_eq.mp eq))]
  rfl

theorem fullDynamic (ctx : Context p types env ft g s t a w)
    (hit : s.heap.raw.getBlock l = some b)
    (fac : Factor (slotRange l off (off+n) (.share .one)) g.globalWorld)
    (pos : 0 < n) : b.isStatic = false := by
  obtain ⟨_,op⟩ := fac
  have eq := SortedFinMap.op_lookup op (.slot l off)
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left
    (And.intro (Nat.le_refl _) (Nat.lt_add_of_pos_right pos))] at eq
  rw [Perm.exclusive_share_one _ _ eq,PCM.op_unit_right] at eq
  have atSlot := (Option.some.inj eq).symm
  obtain ⟨_,hit',_,_,st⟩ := ctx.heap.heap.slots l off (by rw [atSlot]; intro bad; cases bad)
  cases hit.symm.trans hit'
  cases e : b.isStatic with
  | false => rfl
  | true => cases atSlot.symm.trans (st e)

def Writable (s : ConcState) (l off n : Nat) :=
  ∃ b, s.heap.raw.getBlock l = some b ∧ b.alive = true ∧ b.isStatic = false ∧ off+n ≤ b.size

theorem putSite (ctx : Context p types env ft g s t a w) (fac : Factor a.frameWorld g.globalWorld)
    (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (tk : a.ctx.take cap = some (.mem ty c lo hi .uninit,x)) :
    Writable s l off n ∧ ∃ et rest,
      Span p s.heap.raw a.inst ty c lo hi ⟨l,off,off+n⟩ et ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l off (off+n) .uninit) rest = some a.frameWorld := by
  obtain ⟨old,rest,res,tail,op⟩ := extractCap tk ctx.act.resources
  cases res with
  | flat den good =>
    obtain ⟨d,et,sp⟩ := good
    have br := atR.cell _ rfl
    cases Option.some.inj (sp.1.symm.trans br)
    cases Option.some.inj (den.symm.trans (uninit br atR.pos ty _ _))
    obtain ⟨b,hb,live,_,bound⟩ := sp.2.2.1
    exact ⟨⟨b,hb,live (Nat.lt_add_of_pos_right atR.pos),
      uninitDynamic ctx.heap.heap (fac.parts op).1 atR.pos hb,bound⟩,et,rest,sp,tail,op⟩

theorem writeAt {xs bs} (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r ty owner lo hi l off n)
    (dst : Writable s l off n) (args : vs.mapM t.regs.find? = some xs)
    (encode : Conc.encode p.wordWidth s.heap.raw ty xs = some bs) (length : bs.length = n) :
    ∃ h m, Ordinary p.wordWidth s t r l off bs h m ∧ h.raw.readBytes l off n = some bs ∧
      (do
        let .ptr u .. ← ft.valTy r | none
        Conc.store s t r 0 (← Conc.encode p.wordWidth s.heap.raw u (← vs.mapM t.regs.find?))) =
        some ({s with heap := h},t.wrote m.stamp,.ordStore l off n m.ts) := by
  obtain ⟨b,hb,live,dyn,bound⟩ := dst
  subst n
  obtain ⟨h,m,wr⟩ := writeOrdinary ctx.heap.consistent hb live dyn atR.pos bound t r
  refine ⟨h,m,wr,RawHeap.readBytes_writeBytes wr.write,?_⟩
  apply via atR.table
  apply via args
  apply via encode
  exact wr.run off 0 atR.ptr rfl

theorem writeBits (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r (.bits rep unaligned) owner lo hi l off n)
    (dst : Writable s l off n) (same : ∀ k, x.val k = a.ctx.val k)
    (inp : dataIn env x (.bits rep unaligned) vs tok = some y) :
    x = y ∧ ∃ h m bs, bs.length = n ∧ Ordinary p.wordWidth s t r l off bs h m ∧
      Element p g h t.tid t.frameId (t.wrote m.stamp).curView
        false l off (.bits rep unaligned) .empty ∧
      (do
        let .ptr u .. ← ft.valTy r | none
        Conc.store s t r 0 (← Conc.encode p.wordWidth s.heap.raw u (← vs.mapM t.regs.find?))) =
        some ({s with heap := h},t.wrote m.stamp,.ordStore l off n m.ts) := by
  obtain ⟨_,gd,eq⟩ := option_bind_some inp
  cases eq
  have args := (Bool.and_eq_true_iff.mp (guarded gd)).2
  have len := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp args).1
  cases vs with
  | nil => cases len
  | cons k ks =>
    cases ks <;> try cases len
    obtain ⟨_,get,reg⟩ := argAt args (j := 0) rfl
    cases get
    rw [same] at reg
    obtain ⟨z,hz,sat,_⟩ := ctx.act.regsSat _ _ reg
    obtain ⟨bs,encode,length⟩ := encodeBits sat unaligned
    have eq : rep.byteSize = n := Option.some.inj atR.size
    obtain ⟨h,m,wr,read,run⟩ := writeAt ctx atR dst
      (show [k].mapM t.regs.find? = some [z] from by rw [mapM_cons,hz]; rfl)
      encode (length.trans eq)
    exact ⟨rfl,h,m,bs,length.trans eq,wr,.bits (eq.symm ▸ read),run⟩

end Transfer

namespace Transfer
variable {ty : E} {l off n cap one j c : Nat} {ts : List Nat} {feat : Option Nat}
  {dep : Bool} {po : PackOwner PoolRef}

def Authority (g : ConcGhost) (x : Ctx) (i : Inst) (aFrame : WorldPerm) (cap l off n : Nat)
    (ty : E) (lo hi : PosExpr) : Owner PoolRef → Prop
  | .cell c => x.cap cap = some (.mem ty c lo hi full) ∧ Factor (slotRange l off (off+n) (.share .one)) aFrame
  | .pool pr _ => ∃ pid pe, x.cap cap = some (.poolCap pr (.share .one) .rw) ∧
      i.poolId pr = some pid ∧ g.pools.find? pid = some pe ∧ pe.mode = .rw ∧ pe.alive = true ∧
      ∀ k, off ≤ k → k < off+n → pe.rwBytes.lookup (.slot l k) = .share .one

theorem storeSite (ctx : Context p types env ft g s t a w) (fac : Factor a.frameWorld g.globalWorld)
    (run : Verify.access env a.ctx r one cap ts feat none true = some (ty,dep,po,x)) :
    x = a.ctx ∧ authorities env a.ctx ty ts = true ∧ ty.isCopy p.schema p.packs = true ∧
    ∃ owner lo hi l off n, Site p ft g s t a r ty owner lo hi l off n ∧
      Writable s l off n ∧ Authority g a.ctx a.inst a.frameWorld cap l off n ty lo hi owner := by
  obtain ⟨⟨ty',o,lo,hi⟩,addr,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have auth := (Bool.and_eq_true_iff.mp (guarded gd)).2
  obtain ⟨l,off,n,atR⟩ := site ctx addr
  have lt : off < off+n := Nat.lt_add_of_pos_right atR.pos
  cases o with
  | cell c =>
    obtain ⟨u,orig,run⟩ := option_bind_some run
    clear orig
    cases u <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,check,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨ok,full⟩ := Bool.and_eq_true_iff.mp (guarded check)
    cases of_decide_eq_true (((Bool.or_eq_true _ _).mp full).resolve_left (by decide))
    obtain ⟨has,cp⟩ := Bool.and_eq_true_iff.mp ok
    rw [(index_sound ctx.index).prog] at cp
    have get := of_decide_eq_true has
    obtain ⟨b,res,sub⟩ := Phi.hidden (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr get))
      ctx.act.resources
    cases res with
    | flat _ bad => cases bad
    | own _ lin => cases lin.symm.trans cp
    | copy sp _ rd els =>
      cases Option.some.inj (sp.1.symm.trans (atR.cell _ rfl))
      cases Option.some.inj (rd.symm.trans (fullRead _ _ _ atR.pos))
      obtain ⟨blk,hb,live,_,bound⟩ := sp.2.2.1
      exact ⟨rfl,auth,cp,_,_,_,_,_,_,atR,⟨blk,hb,live lt,
        fullDynamic ctx hb (sub.trans fac) atR.pos,bound⟩,get,sub⟩
  | pool pr d =>
    obtain ⟨_,test,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨has,cp⟩ := Bool.and_eq_true_iff.mp (guarded test)
    rw [(index_sound ctx.index).prog] at cp
    have get := of_decide_eq_true has
    obtain ⟨pid,id,live,mode,_⟩ := ctx.act.linked _ _ get
    rcases mode with ⟨_,bad⟩|⟨pe,hp,m⟩
    · cases bad
    have alive : pe.alive = true := by
      rcases live with zero|⟨pe',get',al⟩
      · rw [zero,ctx.heap.loans.static] at hp; cases hp
      cases hp.symm.trans get'; exact al
    obtain ⟨q,stop,et,key,_,last,_,back⟩ := atR.visible
    cases Option.some.inj (key.symm.trans id)
    cases Option.some.inj (last.symm.trans atR.last)
    obtain ⟨b,hb,al,_,bound,_,dyn⟩ := (back live).block
    have rw := (back live).dynamic pe hp alive
    rw [m] at rw
    exact ⟨rfl,auth,cp,_,_,_,_,_,_,atR,⟨b,hb,al lt,dyn pe hp m lt,bound⟩,
      _,pe,get,id,hp,m,alive,rw.1⟩

theorem takeSite (ctx : Context p types env ft g s t a w) (fac : Factor a.frameWorld w)
    (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (tk : a.ctx.take cap = some (.mem ty c lo hi full,x)) :
    ∃ et exact inner old rest, resolveElem a.inst.poolId ty = some et ∧
      Element p g s.heap t.tid t.frameId t.curView exact l off et inner ∧
      RangeVisible s.heap ⟨l,off,off+n⟩ t.curView ∧
      Resource p g s.heap t.tid t.frameId t.curView a.inst (.mem ty c lo hi .uninit)
        (slotRange l off (off+n) .uninit) ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l off (off+n) (.share .one)) inner = some old ∧
      PCM.op old rest = some a.frameWorld := by
  obtain ⟨old,rest,res,tail,op⟩ := extractCap tk ctx.act.resources
  obtain ⟨et,exact,inner,outer,sp,el,seen,rd,join⟩ :=
    readCell atR (worldFactor (fac.parts op).1 ctx.views.readable.toWorldVisible) res
  cases Option.some.inj (rd.symm.trans (fullRead _ _ _ atR.pos))
  exact ⟨et,exact,inner,old,rest,sp.2.1,el,seen,
    .flat (uninit sp.1 atR.pos ty _ _) ⟨_,_,sp⟩ trivial trivial,tail,join,op⟩

end Transfer


namespace Transfer
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {v : View}
  {h : ViewHeap} {l off c tid frame k pv : Nat} {ps : List PackPool}

theorem memLive {ty m}
    (cap : Resource p g h tid frame v i (.mem ty c lo hi m) w) :
    ∃ r, i.byteRange c lo hi = some r ∧ r.live h.raw := by
  cases cap with
  | flat _ good =>
    cases m with
    | read => cases good
    | uninit =>
      obtain ⟨_,_,sp⟩ := good
      exact ⟨_,sp.1,sp.2.2.1⟩
  | copy sp _ _ _ | own sp _ _ _ => exact ⟨_,sp.1,sp.2.2.1⟩

theorem cellSlot
    (sat : ConcEntrySat p h.raw g.pools g.log e pd arm)
    (caps : Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld)
    (owns : owned arm c (some lo) = true)
    (cell : e.armInst.evalNom .cell c = some l) (first : e.armInst.evalPos lo = some off) :
    PtrSlot h.raw .ptr (.ptr l off) := by
  have usable {u r} (nz : strictRange arm lo u = true)
      (get : e.armInst.byteRange c lo u = some r) (live : r.live h.raw) :
      PtrSlot h.raw .ptr (.ptr l off) := by
    obtain ⟨ce,le,ue⟩ := byteRange_inv get
    have lt := strict sat nz le ue
    obtain ⟨b,hb,alive,_,bound⟩ := live
    rw [Option.some.inj (cell.symm.trans ce),Option.some.inj (first.symm.trans le)]
    exact .inr ⟨_,_,b,rfl,hb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  obtain ⟨ty,m,ok⟩ := any_true.mp owns
  obtain ⟨_,cap,_⟩ := Phi.hidden (mem_map_of_mem (CapTy.mapPool e.ref) m) caps
  cases ty <;> try cases ok
  case base =>
    obtain ⟨eq,start⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    cases cap with
    | flat _ valid =>
      obtain ⟨r,b,get,hb,live,_,_,pos,zero,_⟩ := valid
      obtain ⟨ce,le,_⟩ := byteRange_inv get
      rw [Option.some.inj (cell.symm.trans ce),Option.some.inj (first.symm.trans le),zero]
      exact .inr ⟨_,_,b,rfl,hb,live,pos⟩
  case mem | atomic =>
    obtain ⟨pair,start⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eq,nz⟩ := Bool.and_eq_true_iff.mp pair
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    first
    | obtain ⟨_,get,live⟩ := memLive cap
      exact usable nz get live
    | cases cap with
      | flat _ valid =>
        obtain ⟨_,_,get,live,_⟩ := valid
        exact usable nz get live

theorem nestedCaps {inner d a j}
    (idx : index p = some env)
    (ok : validArm env pd arm = true)
    (caps : Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld)
    (mem : ValTy.packSlot k ps pv j false .own ∈ arm.valTypes)
    (ref : LogRef g.log e.armInst k (ps.map e.ref) pv inner)
    (sat : ConcEntrySat p h.raw g.pools g.log inner d a) :
    Resources p g h tid frame v inner.armInst (inner.caps a) inner.innerWorld := by
  cases cp : d.isCopy with
  | true =>
    have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    rw [sat.cartesian cp,PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp cp a ma)]
    exact .nil
  | false =>
    unfold validArm at ok
    obtain ⟨_,run⟩ := present ok
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    have sub := allTrue.mp (guarded run) _ mem
    have eq := index_packs idx k
    have ⟨_,_,_,key,_⟩ := ref
    rw [← key,sat.decl] at eq
    rw [key] at eq
    dsimp only at sub
    rw [eq,Option.any_some,cp] at sub
    obtain ⟨c,m,eq⟩ := any_true.mp (show _ from sub)
    cases of_decide_eq_true eq
    obtain ⟨_,cap,_⟩ := Phi.hidden (mem_map_of_mem (CapTy.mapPool e.ref) m) caps
    cases cap with
    | flat _ no => cases no
    | packCap other sat' _ cs _ =>
      cases Phi.sameEntry ref other rfl
      cases sat'.decl.symm.trans sat.decl
      cases sat'.arm.symm.trans sat.arm
      exact cs

end Transfer




namespace Transfer
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {v : View}
  {h : ViewHeap} {tid frame : Nat} {reps : List SlotRep} {ts : List Nat} {ps : List PoolRef}

theorem roundSlots {xs : List RawVal} (wf : h.raw.wellFormed ww = true)
    (len : reps.length = xs.length)
    (ok : ∀ (j : Nat) rep z, reps[j]? = some rep → xs[j]? = some z → Prov.Decoding.Fitted ww h.raw rep z) :
    ∃ bs, h.raw.slotBytes ww reps xs = some bs ∧ bs.length = reps.length * ww.byteWidth ∧
      Conc.decodeSlotBytes ww h.raw reps bs = some xs := by
  induction reps generalizing xs with
  | nil => cases xs <;> cases len; exact ⟨[],rfl,by simp,rfl⟩
  | cons rep reps ih =>
    cases xs with
    | nil => cases len
    | cons z xs =>
      obtain ⟨_,wr,count,rd⟩ := ih (Nat.succ.inj len) (fun j => ok (j+1))
      rw [List.length_cons,Nat.succ_mul,← count]
      apply round_cons wf _ wr rd
      have head := ok 0 rep z rfl rfl
      cases rep with
      | word nz =>
        obtain ⟨n,word⟩ := head
        exact .inr ⟨nz,n,rfl,word⟩
      | ptr => exact .inl ⟨.inl rfl,head⟩
      | optPtr => exact .inl ⟨.inr rfl,head⟩

theorem rowFits {row} (ctx : Context p types env ft g s t a w)
    (packs : packsOK env = true)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (get : env.reps.get e.pid = some row)
    (auth : authorities env a.ctx (.pack e.pid ps reps) ts = true)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (caps : Resources p g s.heap tid frame v e.armInst (e.caps arm) e.innerWorld) :
    ∀ (j : Nat) rep z, (row.toList.map Slot.rep)[j]? = some rep → e.slotVals[j]? = some z →
      Prov.Decoding.Fitted p.wordWidth s.heap.raw rep z := by
  exact Prov.Decoding.rowFits ⟨ctx.index,ctx.heap,ctx.act⟩ packs ids get auth sat own caps

end Transfer


namespace Transfer
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {v : View}
  {h : ViewHeap} {tid frame : Nat} {reps : List SlotRep} {ts : List Nat} {ps : List PoolRef}

theorem codec {row} (ctx : Context p types env ft g s t a w)
    (packs : packsOK env = true)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (get : env.reps.get e.pid = some row)
    (auth : authorities env a.ctx (.pack e.pid ps reps) ts = true)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (caps : Resources p g s.heap tid frame v e.armInst (e.caps arm) e.innerWorld) :
    let rs := row.toList.map Slot.rep
    StoredDisc rs pd.disc ∧ rs.length = pd.slotCount ∧
      ∃ bs, s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some bs ∧ bs.length = rs.length * p.wordWidth.byteWidth ∧
        Conc.decodeSlotBytes p.wordWidth s.heap.raw rs bs = some e.slotVals := by
  obtain ⟨_,spec⟩ := Storage.row_spec ctx.index sat.decl get
  exact ⟨spec.disc,spec.count,roundSlots ctx.heap.consistent.geometry (spec.count.trans sat.count.symm)
    (rowFits ctx packs ids get auth sat own caps)⟩

private theorem slotAt {xs bs}
    (wr : h.raw.slotBytes p.wordWidth reps xs = some bs) {j : Nat} {rep z}
    (gr : reps[j]? = some rep) (gz : xs[j]? = some z) :
    ∃ n, h.raw.slotWord p.wordWidth rep z = some n := by
  induction reps generalizing xs j bs with
  | nil => cases gr
  | cons r rs ih =>
    cases xs with
    | nil => cases gz
    | cons x xs =>
      obtain ⟨_,word,run⟩ := option_bind_some wr
      obtain ⟨_,tail,_⟩ := option_bind_some run
      cases j with
      | zero => cases gr; cases gz; exact ⟨_,word⟩
      | succ j => exact ih tail (j := j) gr gz

private theorem retag {src rep z n}
    (old : Prov.Decoding.Fitted ww h.raw src z) (wr : h.raw.slotWord ww rep z = some n) : Prov.Decoding.Fitted ww h.raw rep z := by
  have ptr {l off} (eq : z = .ptr l off) : PtrSlot h.raw rep z := by
    subst z
    cases src with
    | word =>
      obtain ⟨_,bad⟩ := old
      cases bad
    | ptr | optPtr =>
      rcases old with ⟨_,bad⟩|ok
      · cases bad
      exact .inr ok
  cases rep with
  | word => exact ⟨n,wr⟩
  | ptr => cases z <;> try cases wr
           exact ptr rfl
  | optPtr =>
    cases z with
    | ptr => exact ptr rfl
    | word x =>
      rw [RawHeap.slotWord] at wr
      split at wr
      · rename_i eq
        exact .inl ⟨rfl,congrArg RawVal.word (UInt64.toNat_inj.mp eq)⟩
      cases wr
    | _ => cases wr

theorem decodePack {bs} (ctx : Context p types env ft g s t a w)
    (packs : packsOK env = true)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (auth : authorities env a.ctx (.pack e.pid ps reps) ts = true)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (caps : Resources p g s.heap tid frame v e.armInst (e.caps arm) e.innerWorld)
    (count : reps.length = pd.slotCount) (wr : s.heap.raw.slotBytes p.wordWidth reps e.slotVals = some bs) :
    Conc.decodeSlotBytes p.wordWidth s.heap.raw reps bs = some e.slotVals := by
  have existsRow : ∃ row, env.reps.get e.pid = some row := by
    unfold authorities at auth
    obtain ⟨_,run⟩ := present auth
    obtain ⟨_,tgs,_⟩ := option_bind_some run
    obtain ⟨_,get,_⟩ := option_bind_some tgs
    exact ⟨_,get⟩
  obtain ⟨row,get⟩ := existsRow
  obtain ⟨_,spec⟩ := Storage.row_spec ctx.index sat.decl get
  have fits := rowFits ctx packs ids get auth sat own caps
  suffices ∀ (j : Nat) rep z, reps[j]? = some rep → e.slotVals[j]? = some z →
      Prov.Decoding.Fitted p.wordWidth s.heap.raw rep z by
    obtain ⟨_,encode,_,decode⟩ := roundSlots ctx.heap.consistent.geometry (count.trans sat.count.symm) this
    cases encode.symm.trans wr
    exact decode
  intro j rep z gr gz
  have lt : j < (row.toList.map Slot.rep).length := by
    rw [spec.count,← count]
    exact (List.getElem?_eq_some_iff.mp gr).elim fun h _ => h
  obtain ⟨_,word⟩ := slotAt wr gr gz
  exact retag (fits _ _ _ (List.getElem?_eq_getElem lt) gz) word

end Transfer


namespace Transfer
variable {ds : List Nat} {xs : List RawVal} {h : ViewHeap}

theorem putRegs (regs : RegEnv) (nd : ds.Nodup) :
    let out := (ds.zip xs).foldl (fun (m : RegEnv) x => m.insert x.1 x.2) regs
    (∀ d, d ∉ ds → out.find? d = regs.find? d) ∧
    ∀ (j : Nat) d z, ds[j]? = some d → xs[j]? = some z → out.find? d = some z := by
  induction ds generalizing xs regs with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ _ bad => nomatch bad⟩
  | cons d ds ih =>
    cases xs with
    | nil => exact ⟨fun _ _ => rfl,fun _ _ _ _ bad => nomatch bad⟩
    | cons z xs =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨kept,put⟩ := ih (xs := xs) (regs.insert d z) tail
      constructor
      · intro k ne
        exact (kept k (fun m => ne (.tail _ m))).trans
          (SortedMap.find?_insert_ne _ _ (fun eq => ne (List.mem_cons.mpr (.inl eq))))
      intro j k v atK atV
      cases j with
      | zero => cases atK; cases atV; exact (kept _ no).trans (SortedMap.find?_insert_same ..)
      | succ j => exact put j _ _ atK atV

theorem indexed (ds : List Nat) (n) : (ds.zipIdx n).map Prod.fst = ds := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih => rw [List.zipIdx_cons,List.map_cons,ih]

theorem attachSlots (ctx : Context p types env ft g s t a w) (r l off : Nat)
    (wf : ViewWf s.heap u w) (zs : List (Nat × Nat)) :
    let b := zs.foldl (fun a z => Conc.attach a z.1 (origin p.wordWidth s.heap t r l off z.2)) u
    Same u b ∧ ViewWf s.heap b w ∧ u.curView = b.curView ∧ u.acqView.le b.acqView ∧
      b.regs = u.regs ∧ (∀ j, j ∉ zs.map Prod.fst → (u.deps.get j).le (b.deps.get j)) ∧
      ∀ j ∈ zs.map Prod.fst, (t.deps.get r).le (b.deps.get j) := by
  induction zs generalizing u with
  | nil => exact ⟨.refl _,wf,rfl,View.refl _,rfl,fun _ _ => View.refl _,fun _ m => nomatch m⟩
  | cons z zs ih =>
    let src := origin p.wordWidth s.heap t r l off z.2
    have step := (acquire wf (originBound ctx r l off z.2)).1
    have view : ViewWf s.heap (Conc.attach u z.1 src) w :=
      ⟨wf.release,step.current,step.acquire,wf.readable⟩
    obtain ⟨same,wf',cur,acq,regs,keep,seen⟩ := ih view
    refine ⟨Same.trans (u := Conc.attach u z.1 src) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ same,
      wf',cur,View.trans (View.left _ _) acq,regs,?_,?_⟩
    · intro j out
      have ne : j ≠ z.1 := fun eq => out (List.mem_cons.mpr (.inl eq))
      apply View.trans _ (keep j (fun m => out (.tail _ m)))
      change (u.deps.get j).le (((u.deps.grow (View.left _ src)).set z.1 src (View.right _ _)).get j)
      rw [RegDep.get_other _ ne,RegDep.get_grow]; exact View.refl _
    intro j mem
    by_cases inside : (zs.map Prod.fst).contains j = true
    · exact seen j (containsNat.mp inside)
    have out : j ∉ zs.map Prod.fst := fun m => inside (containsNat.mpr m)
    cases (List.mem_cons.mp mem).resolve_right out
    apply View.trans _ (keep _ out)
    change (t.deps.get r).le (((u.deps.grow (View.left _ src)).set _ src (View.right _ _)).get _)
    rw [RegDep.get_set]
    exact View.trans (View.left _ _) (View.left _ _)

theorem receive (ctx : Context p types env ft g s t a w)
    (r l off : Nat) (len : ds.length = xs.length) :
    ∃ b, t.bindVals ds xs = some b ∧
      Observed s.heap t (receiving p.wordWidth s.heap t r l off ds b) ds xs (t.deps.get r) .relaxed w := by
  let b := (ds.zip xs).foldl (fun (u : ThreadState) z => u.set z.1 z.2) t
  refine ⟨b,by unfold ThreadState.bindVals; rw [len,nat_beq_self]; rfl,?_⟩
  obtain ⟨same,wf,cur,acq,regs,keep⟩ := SoundnessEffect.filled ctx.views (ds.zip xs)
  obtain ⟨same',wf',cur',acq',regs',keep',seen⟩ := attachSlots ctx r l off wf ds.zipIdx
  rw [indexed] at keep' seen
  rw [List.map_fst_zip (Nat.le_of_eq len)] at keep
  refine ⟨same.trans same',wf',?_,?_,regs'.trans regs,?_,?_,fun _ no => False.elim (no rfl)⟩
  · rw [cur,cur']; exact View.refl _
  · rw [acq]; exact acq'
  · intro j out
    apply View.trans (keep _ out)
    exact View.join_le (View.trans (by rw [cur']; exact View.refl _) (View.left _ _))
      (View.trans (keep' _ out) (View.right _ _))
  exact fun d mem => View.trans (seen d mem) (View.right _ _)

end Transfer


namespace Transfer
variable {ds : List Nat} {xs : List RawVal} {h : ViewHeap} {dep : Bool}
  {l off n k pv : Nat} {ps : List PoolRef} {po : PackOwner PoolRef} {e : PackEntry}

def bindSlots (x : Ctx) (ds : List Nat) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (dep : Bool) (po : PackOwner PoolRef) :=
  ds.zipIdx.foldlM (fun y z => y.bindV z.1 (.packSlot k ps pv z.2 dep po)) x

theorem slotBinds {zs : List (Nat × Nat)}
    (bind : zs.foldlM (fun b z => b.bindV z.1 (.packSlot k ps pv z.2 dep po)) x = some y)
    (loc : Local p g h t a u x i)
    (closed : ValTy.closedIn x.names (.packSlot k ps pv 0 dep po) = true)
    (vals : ∀ z ∈ zs, Port.Holds p g h i u z.1 (.packSlot k ps pv z.2 dep po)) :
    Local p g h t a u y i := by
  induction zs generalizing x with
  | nil => cases bind; exact loc
  | cons z zs ih =>
    rw [List.foldlM_cons] at bind
    obtain ⟨mid,hd,tl⟩ := option_bind_some bind
    obtain ⟨_,get,sat,vis⟩ := vals z (.head _)
    apply ih tl (loc.bind hd closed get sat vis) _ (fun j m => vals j (.tail _ m))
    obtain ⟨_,_,eq⟩ := option_bind_some hd
    cases eq; exact closed

theorem installSlots {b}
    (loc : Local p g h t a t x i)
    (closed : ValTy.closedIn x.names (.packSlot k ps pv 0 dep po) = true)
    (bind : bindSlots x ds k ps pv dep po = some y)
    (obs : Observed h t u ds e.slotVals (t.deps.get r) .relaxed w)
    (len : ds.length = e.slotVals.length)
    (ref : LogRef g.log i k ps pv e)
    (view : b = (if dep then t.effView r else t.curView))
    (ok : Phi.OwnerOk p g h i b e po) :
    Local p g h t a u y i := by
  subst b
  have dense := Port.seq (f := fun _ j => .packSlot k ps pv j dep po) (xs := ds.zipIdx) bind
  rw [indexed] at dense
  obtain ⟨keep,put⟩ := putRegs (xs := e.slotVals) t.regs dense.unique
  have before : Local p g h t a u x i := by
    apply loc.move obs.same obs.cur obs.acq
    intro j lt
    have out : j ∉ ds := fun m => Nat.not_lt_of_ge (dense.bounds j m).1 lt
    exact ⟨by rw [obs.regs]; exact keep j out,obs.keep _ out⟩
  apply slotBinds (zs := ds.zipIdx) bind before closed
  rintro ⟨d,j⟩ mem
  obtain ⟨n,atN⟩ := atMember mem
  rw [List.getElem?_zipIdx,Nat.zero_add] at atN
  cases atD : ds[n]? <;> rw [atD] at atN <;> cases atN
  have lt : j < e.slotVals.length := by
    rw [← len]; exact (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
  have atZ := List.getElem?_eq_getElem lt
  have slot := (listGet_eq ..).trans atZ
  refine ⟨_,?_,⟨e,ref.toDom,slot⟩,e,ref.toDomAt,slot,?_⟩
  · rw [obs.regs]; exact put j _ _ atD atZ
  have le : (if dep then t.effView r else t.curView).le (if dep then u.effView d else u.curView) := by
    split
    · exact View.join_le (View.trans obs.cur (View.left _ _)) (obs.seen d (List.mem_of_getElem? atD))
    exact obs.cur
  cases po with
  | own => exact OwnedEntry.mono ok le
  | ro pr =>
    obtain ⟨pid,id,fr⟩ := ok
    exact ⟨pid,id,fun live => (fr live).mono le⟩

end Transfer


namespace Transfer
variable {ds ts : List Nat} {dep : Bool} {po : PackOwner PoolRef} {owner : Owner PoolRef}
  {l off n k pv : Nat} {ps : List PoolRef} {reps : List SlotRep} {tok : Option Nat}

theorem freshSlots {z}
    (fr : x.fresh {packs := [pv]} = some z)
    (closed : ps.all x.names.closedPoolRef = true) (cl : po.closedIn x.names = true) :
    ValTy.closedIn z.names (.packSlot k ps pv 0 dep po) = true := by
  rw [(SoundnessEffect.fresh_names fr).2]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨NomScope.memNom_add_same ..,closed⟩,by cases po <;> exact cl⟩

theorem readPack (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (atR : Site p ft g s t a r (.pack k ps reps) owner lo hi l off n)
    (auth : authorities env a.ctx (.pack k ps reps) ts = true)
    (cl : po.closedIn a.ctx.names = true)
    (src : Source p g s a (.pack k ps reps) l off n (if dep then t.effView r else t.curView) po)
    (out : dataOut env a.ctx (.pack k ps reps) ds (some (pv,tok)) dep po = some y) :
    ∃ u i, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Local p g s.heap t a u y i ∧ Bounds s.heap u := by
  obtain ⟨_,_,tid,frame,res,el,seen,kind⟩ := src
  obtain ⟨qs,ids,eq⟩ := option_bind_some res
  cases eq
  cases el with
  | @pack _ _ _ j e pd arm _ _ bs get sat dom _ _ count wr read caps own =>
    rw [dom.eq] at ids
    have decode := decodePack ctx packs ids auth sat own caps count wr
    obtain ⟨d,hpd,pack⟩ := option_bind_some out
    cases sat.decl.symm.trans ((index_packs ctx.index _).symm.trans hpd)
    obtain ⟨_,gd,run⟩ := option_bind_some pack
    obtain ⟨len,token⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
    have size := (Nat.beq_eq.mp len).trans sat.count.symm
    have none : tok = none := by
      cases tok with
      | none => rfl
      | some =>
        cases po with
        | ro => cases token
        | own =>
          have cp := kind.2
          change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
          rw [sat.decl,Option.any_some] at cp
          rw [cp] at token; cases token
    subst tok
    obtain ⟨z,fr,run⟩ := option_bind_some run
    obtain ⟨_,tag,run⟩ := option_bind_some run; cases tag
    obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
    obtain ⟨b,put,obs⟩ := receive ctx r l off size
    have first := Local.start ctx.act (g := g)
    have closed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (ctx.act.valsClosed _ _ atR.reg)).1).1
    have ref : LogRef g.log (a.inst.setNom .pack pv j) e.pid ps pv e :=
      ⟨j,Inst.evalNom_set_same ..,get,rfl,ids⟩
    have ok : Phi.OwnerOk p g s.heap (a.inst.setNom .pack pv j)
        (if dep then t.effView r else t.curView) e po := by
      cases po with
      | own => exact own
      | ro pr =>
        obtain ⟨pid,id,fr,wv,_,rfl,rfl⟩ := kind
        exact ⟨pid,id,fun _ => ⟨⟨_,_,sat,caps⟩,fr,wv,own⟩⟩
    have loc := installSlots (first.fresh fr j) (freshSlots fr closed cl)
      bind obs size ref rfl ok
    have sizeEq : reps.length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
    subst n
    have le : (if dep then t.effView r else t.curView).le (t.effView r) := by
      split
      · exact View.refl _
      exact View.left _ _
    exact ⟨_,_,readAt ctx atR rfl (seen.mono le) read decode put,loc,
      obs.wf.release,obs.wf.current,obs.wf.acquire⟩

end Transfer

open Transfer in
private theorem loadGhost {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit one cap}
    {ts ds : List Nat} {feat pk}
    (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (edge : memory env tg.ctx (.load r one cap ts feat ds pk) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.load r one cap ts feat ds pk) := by
  cases pk with
  | none => exact loadBitsGhost sch addr edge rfl
  | some pair =>
    obtain ⟨pv,tok⟩ := pair
    obtain ⟨⟨ty,dep,po,x⟩,accessed,out⟩ := option_bind_some edge
    obtain ⟨rfl,auth,cl,_,_,_,_,_,_,atR,source⟩ := loadSource sch.ctx sch.frame accessed
    cases ty <;> try contradiction
    obtain ⟨_,_,run,loc,bound⟩ :=
      readPack sch.ctx (checkedPacks sch.ctx.index sch.wf.verified) atR auth cl source out
    obtain ⟨_,_,_,_,_,_,seen,_⟩ := source
    exact (sch.localPost loc bound).quiet sch run (fun _ bad => nomatch bad)
      (fun _ bad => nomatch bad) (.identical ..) (loadAccess sch addr accessed atR seen)

open Transfer in
theorem load {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit one cap}
    {ts ds : List Nat} {feat pk}
    (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (edge : memory env tg.ctx (.load r one cap ts feat ds pk) = some y) :
    Result p types s c (resumed t next) ft limit (.load r one cap ts feat ds pk) :=
  Witness.result sch (loadGhost sch addr edge)


/-! Framing a change between exclusive initialized and uninitialized slots.
Specialized from the ghost frame proof, allowing an acquire-view change on reads. -/
namespace Transfer
section Repartition
variable {a b : ThreadGhost} {tid : Nat} {w' f x₁ x₂ : WorldPerm} {log : PackLog}

private def put (s : ConcState) (tid : Nat) (u : ThreadState) :=
  {s with threads := s.threads.insert tid u}

private def replaceThread (tid : Nat) (b : ThreadGhost) (k : Nat) (v : ThreadGhost) :=
  if k = tid then b else v

private def threadProduct (xs : List (Nat × ThreadGhost)) :=
  worldProduct (xs.map (fun x => x.2.threadWorld))

private theorem skip_threads {xs : List (Nat × ThreadGhost)}
    (absent : ∀ a ∈ xs, a.1 ≠ tid) :
    SortedMap.mapWithKeyList (replaceThread tid b) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (absent x (.head _)),
      ih (fun a m => absent a (.tail _ m))]

private theorem thread_hole {xs : List (Nat × ThreadGhost)}
    (sorted : xs.Pairwise (fun a b => LinOrd.lt a.1 b.1))
    (mem : (tid,a) ∈ xs) (prod : threadProduct xs = some w) :
    ∃ rest, PCM.op a.threadWorld rest = some w ∧
      (∀ j b, j ≠ tid → (j,b) ∈ xs → Factor b.threadWorld rest) ∧ ∀ b,
      threadProduct (SortedMap.mapWithKeyList (replaceThread tid b) xs) =
        PCM.op b.threadWorld rest := by
  induction xs generalizing w with
  | nil => cases mem
  | cons x xs ih =>
    cases sorted with
    | cons lt sorted =>
      change (worldProduct _ >>= PCM.op x.2.threadWorld) = some w at prod
      obtain ⟨tail,sub,op⟩ := option_bind_some prod
      rcases List.mem_cons.mp mem with eq | m
      · subst x
        refine ⟨tail,op,?_,fun b => ?_⟩
        · intro j b ne mem
          have mb := (List.mem_cons.mp mem).resolve_left (fun h => ne (congrArg Prod.fst h))
          exact SoundnessEffect.Factor.frame (show Factor tail tail from ⟨_,PCM.op_unit_right _⟩) sub
            (mem_map_of_mem (fun z : Nat × ThreadGhost => z.2.threadWorld) mb)
        rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_left rfl,
          skip_threads (fun v mv => (LinOrd.ne_of_lt (lt v mv)).symm)]
        change (worldProduct _ >>= PCM.op b.threadWorld) = _
        rw [sub]; rfl
      obtain ⟨r,ar,peers,hole⟩ := ih sorted m sub
      obtain ⟨d,xd,ad⟩ := PCM.op_assoc_swap ar op
      refine ⟨d,ad,?_,fun b => ?_⟩
      · intro j b ne mem
        rcases List.mem_cons.mp mem with rfl|mb
        · exact ⟨_,xd⟩
        exact (peers j b ne mb).trans ⟨_,(PCM.op_comm ..).trans xd⟩
      rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (LinOrd.ne_of_lt (lt _ m))]
      change (threadProduct _ >>= PCM.op x.2.threadWorld) = _
      rw [hole,PCM.op_comm b.threadWorld r]
      have assoc := PCM.op_assoc x.2.threadWorld r b.threadWorld
      rw [xd] at assoc
      rw [← assoc,PCM.op_comm b.threadWorld d]
      rfl

def revise (g : ConcGhost) (tid : Nat) (b : ThreadGhost) (tw gw : WorldPerm) :=
  {g with threads := g.threads.mapWithKey (replaceThread tid b), threadWorld := tw, globalWorld := gw}

theorem revise_same {tw gw} (look : g.threads.find? tid = some a) :
    (revise g tid b tw gw).threads.find? tid = some b := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey,look,Option.map_some,replaceThread,ite_eq_left rfl]

theorem revise_ne {tw gw k} (ne : k ≠ tid) :
    (revise g tid b tw gw).threads.find? k = g.threads.find? k := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey]
  cases g.threads.find? k with
  | none => rfl
  | some => rw [Option.map_some,replaceThread,ite_eq_right ne]

/-- These changes leave the heap, ticket counts and atomic phases untouched. -/
private inductive ChangeAt : Key → Perm → Perm → Prop where
  | same {k v} : ChangeAt k v v
  | init {l o} : ChangeAt (.slot l o) .uninit (.share .one)
  | forget {l o} : ChangeAt (.slot l o) (.share .one) .uninit
def Safe (w w' : WorldPerm) := ∀ k, ChangeAt k (w.lookup k) (w'.lookup k)

private theorem Safe.frame (safe : Safe w w') (op : PCM.op w f = some x₁)
    (op' : PCM.op w' f = some x₂) : Safe x₁ x₂ := by
  intro k
  have v := SortedFinMap.op_lookup op k
  have v' := SortedFinMap.op_lookup op' k
  have step := safe k
  generalize w.lookup k = u at v step
  generalize w'.lookup k = u' at v' step
  generalize f.lookup k = r at v v'
  generalize x₁.lookup k = m at v ⊢
  generalize x₂.lookup k = n at v' ⊢
  cases step with
  | same => cases Option.some.inj (v.symm.trans v'); exact .same
  | init | forget =>
    have empty : r = .empty := by
      first | exact Perm.exclusive_share_one _ _ v | exact Perm.exclusive_share_one _ _ v'
    subst r
    rw [Perm.op_empty_right] at v v'
    cases v; cases v'
    constructor
private theorem Safe.bytes (safe : Safe w w') {heap v}
    (seen : BytesVisible heap w v) : BytesVisible heap w' v := by
  intro l o rd
  apply seen
  have step := safe (.slot l o)
  generalize w.lookup (.slot l o) = m at step ⊢
  generalize w'.lookup (.slot l o) = n at step rd
  cases step with
  | same => exact rd
  | init => exact .inr rfl
  | forget => exact .inl rfl

private theorem Safe.atomic (safe : Safe w w') {l o d obj}
    (atSlot : w.lookup (.slot l o) = .atomic d obj) : w'.lookup (.slot l o) = .atomic d obj := by
  have step := safe (.slot l o)
  rw [atSlot] at step
  generalize w'.lookup (.slot l o) = v at step ⊢
  cases step
  rfl

private theorem Safe.ticket (safe : Safe w w') (n l o) :
    w'.lookup (.reclaim n l o) = w.lookup (.reclaim n l o) := by
  have step := safe (.reclaim n l o)
  generalize w.lookup (.reclaim n l o) = v at step ⊢
  generalize w'.lookup (.reclaim n l o) = u at step ⊢
  cases step with
  | same => rfl


private theorem Safe.other (safe : Safe w w') (k : Key)
    (ne : ∀ l off, k ≠ .slot l off) : w'.lookup k = w.lookup k := by
  have step := safe k
  generalize w.lookup k = u at step ⊢
  generalize w'.lookup k = v at step ⊢
  cases step <;> first | rfl | exact False.elim (ne _ _ rfl)

private theorem Safe.heap (safe : Safe w w') {heap} (ok : HeapSat p heap w) :
    HeapSat p heap w' := by
  refine ⟨ok.geometry,ok.statics,?_,?_,?_,?_,
    fun v => by rw [safe.other (.feat v) (fun _ _ bad => nomatch bad)]; exact ok.featImm v⟩
  · intro l o ne
    have old : w.lookup (.slot l o) ≠ .empty := by
      intro bad
      have step := safe (.slot l o)
      rw [bad] at step
      generalize w'.lookup (.slot l o) = v at step ne
      cases step; exact ne rfl
    obtain ⟨b,get,live,lt,st⟩ := ok.slots l o old
    refine ⟨b,get,live,lt,fun static => ?_⟩
    have step := safe (.slot l o)
    rw [st static] at step
    generalize w'.lookup (.slot l o) = u at step ne ⊢
    cases step with
    | same => rfl
  · intro l ne
    rw [safe.other (.baseOwn l) (fun _ _ bad => nomatch bad)] at ne; exact ok.bases l ne
  · intro l ne
    rw [safe.other (.stackFrame l) (fun _ _ bad => nomatch bad)] at ne; exact ok.stacks l ne
  · intro n l o ne
    rw [safe.ticket] at ne ⊢
    exact ok.tickets _ _ _ ne

private theorem rekeyPools
    (cap : ∀ n, w'.lookup (.poolCap n) = w.lookup (.poolCap n))
    (dead : ∀ n, w'.lookup (.poolDead n) = w.lookup (.poolDead n))
    (ticket : ∀ n l o, w'.lookup (.reclaim n l o) = w.lookup (.reclaim n l o))
    {heap pools atoms}
    (ok : PoolTableWf p heap log pools atoms w) : PoolTableWf p heap log pools atoms w' := by
  refine ⟨ok.static,?_,ok.permanent,?_,?_,?_,?_,ok.writes,ok.frozen,ok.entries⟩
  · rw [cap 0]; exact ok.staticCap
  · intro n ne
    rw [cap n] at ne; exact ok.authority _ ne
  · intro n ne
    rw [dead n] at ne; exact ok.destroyed _ ne
  · intro n l o ne
    rw [ticket] at ne; exact ok.present _ _ _ ne
  intro n pe get
  have tickets := ok.tickets _ _ get
  unfold PoolEntry.Tickets at tickets ⊢
  cases mode : pe.mode <;> rw [mode] at tickets
  all_goals exact ⟨tickets.1,fun l o => (ticket _ _ _).trans (tickets.2 l o)⟩

private theorem rekeyLoans (other : ∀ k, (∀ l off, k ≠ .slot l off) → w'.lookup k = w.lookup k)
    {heap pools atoms}
    (ok : PoolTableWf p heap log pools atoms w) : PoolTableWf p heap log pools atoms w' := by
  exact rekeyPools (fun _ => other _ (fun _ _ h => nomatch h))
    (fun _ => other _ (fun _ _ h => nomatch h)) (fun _ _ _ => other _ (fun _ _ h => nomatch h)) ok

private theorem Safe.state (safe : Safe w w') {pools atoms}
    (ok : ConcHeapSat p s log pools atoms w) {tid t} (get : s.threads.find? tid = some t)
    {u : ThreadState} (next : u.nextFrameId = t.nextFrameId) :
    ConcHeapSat p (put s tid u) log pools atoms w' := by
  have keys : FreshKeys s.nextTid s.threads w' :=
    ok.toFreshKeys.change (fun _ hk => safe.other _ (by intro _ _ eq; cases eq; cases hk))
  refine ⟨keys.insert get next,ok.consistent,ok.code,ok.history,safe.heap ok.heap,rekeyLoans safe.other ok.loans,ok.atomic,?_,
    ok.positive,ok.water,ok.fence,ok.sc,ok.sliceInitBound,ok.fieldOriginsBound,
    fun v => by rw [safe.other (.feat v) (fun _ _ bad => nomatch bad)]; exact ok.featSound v⟩
  intro l k ph get
  obtain ⟨d,h⟩ := ok.atomicSlots _ _ _ get
  exact ⟨d,safe.atomic h⟩

private def Fits (global x y : WorldPerm) :=
  ∀ r, PCM.op x r = some global → ∃ z, PCM.op y r = some z

theorem repartition (D : WorldPerm → WorldPerm → Prop)
    (lift : ∀ {x y f u v}, D x y → PCM.op x f = some u → PCM.op y f = some v → D u v)
    (sep : g.Separated) (look : g.threads.find? tid = some a)
    (prod : worldProduct (a.frameWorld :: a.saved.map (fun v => v.frameWorld)) = some a.threadWorld)
    (safe : D a.frameWorld w) (fits : Fits g.globalWorld a.frameWorld w) :
    ∃ th tw gw, worldProduct (w :: a.saved.map (fun v => v.frameWorld)) = some th ∧
      D a.threadWorld th ∧ D g.globalWorld gw ∧
      ∀ b : ThreadGhost, b.threadWorld = th → (revise g tid b tw gw).Separated := by
  obtain ⟨others,joined,_,hole⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp look) sep.threads
  obtain ⟨rest,pair,full⟩ := PCM.op_assoc_right joined sep.total
  rw [worldProduct] at prod
  obtain ⟨stack,sp,fr⟩ := option_bind_some prod
  obtain ⟨all,split,total⟩ := PCM.op_assoc_right fr full
  obtain ⟨gw,new⟩ := fits all total
  obtain ⟨th,st,gl⟩ := PCM.op_assoc_left split new
  obtain ⟨tw,tp,last⟩ := PCM.op_assoc_left pair gl
  refine ⟨th,tw,gw,?_,lift safe fr st,lift safe total new,fun b hb => ⟨?_,sep.pools,last⟩⟩
  · rw [worldProduct,sp]; exact st
  · exact (hole b).trans (hb.symm ▸ tp)

theorem revise_witness {u : ThreadState} {tw gw}
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (cur : t.curView.le u.curView) {h : ViewHeap}
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (step : ∀ {l o d obj}, a.threadWorld.lookup (.slot l o) = .atomic d obj →
      b.threadWorld.lookup (.slot l o) = .atomic d obj)
    (prior : g.AtomicWitness s) : (revise g tid b tw gw).AtomicWitness (install s h tid u) := by
  intro k obj msg found mem matchesObj
  rcases prior k obj msg found (msgs msg mem (Bool.and_eq_true_iff.mp matchesObj).1) matchesObj with ⟨j,v,b',d,hv,hb,slot,ts,rel⟩ | loan
  · left
    by_cases eq : j = tid
    · subst j
      rw [get] at hv
      rw [look] at hb
      cases hv; cases hb
      exact ⟨tid,u,b,d,SortedMap.find?_insert_same _ _ _,revise_same look,step slot,
        View.trans ts cur,View.trans rel cur⟩
    exact ⟨j,v,b',d,(SortedMap.find?_insert_ne _ _ eq).trans hv,(revise_ne eq).trans hb,slot,ts,rel⟩
  · exact .inr loan

private theorem safe_range {loc lo hi} {u v : Perm}
    (change : ∀ k, ChangeAt (.slot loc k) u v) :
    Safe (WorldPerm.slotRange loc lo hi u) (WorldPerm.slotRange loc lo hi v) := by
  intro key
  have outside : ∀ key, (∀ k, lo ≤ k → k < hi → key ≠ .slot loc k) →
      ChangeAt key ((WorldPerm.slotRange loc lo hi u).lookup key)
        ((WorldPerm.slotRange loc lo hi v).lookup key) := by
    intro k ne
    rw [WorldPerm.lookup_slotRange_ne ne,WorldPerm.lookup_slotRange_ne ne]
    exact .same
  cases key <;> first | (apply outside; intro _ _ _ h; contradiction) | skip
  rename_i l k
  by_cases eq : l = loc
  · subst l
    rw [WorldPerm.lookup_slotRange_eq,WorldPerm.lookup_slotRange_eq]
    split
    · exact change _
    exact .same
  exact outside _ (fun _ _ _ h => eq (by cases h; rfl))

end Repartition

private theorem from_bind {i c k u} (wf : CtxWf x) (bind : x.bindC i c = some y)
    (cap : y.cap k = some u) : u = c ∨ x.cap k = some u := by
  by_cases eq : k = i
  · subst k
    exact .inl (Option.some.inj (cap.symm.trans (Ctx.bindC_cap_same bind wf.floor)))
  exact .inr ((Ctx.bindC_cap_ne bind eq).symm.trans cap)

def ordinary : C → Prop
  | .threadHandle .. | .stackTop .. | .stackFrame .. => False
  | _ => True

structure EditOk (x y : Ctx) : Prop where
  names : y.names = x.names
  joins : y.joins = x.joins
  loop : y.loop = x.loop
  vs : y.vs = x.vs
  wf : CtxWf x → CtxWf y
  old : ∀ k c, y.cap k = some c → ¬ ordinary c → x.cap k = some c
  kept : ∀ k c, x.cap k = some c → ¬ ordinary c → y.cap k = some c

theorem EditOk.take {i c} (take : x.take i = some (c,y)) (o : ordinary c) :
    EditOk x y := by
  have hc := (Ctx.take_inv take).1
  obtain ⟨_,_,out⟩ := option_bind_some take
  cases out
  refine ⟨rfl,rfl,rfl,rfl,fun wf => Ctx.take_wf wf take,
    fun _ _ h _ => takeOld take h,?_⟩
  intro k u cap no
  have ne : k ≠ i := by
    intro eq
    subst k
    cases Option.some.inj (hc.symm.trans cap)
    exact no o
  exact (Ctx.take_cap_ne take ne).trans cap

private theorem EditOk.bind {i c} (wf : CtxWf x) (bind : x.bindC i c = some y) (o : ordinary c) :
    EditOk x y := by
  obtain ⟨_,_,rest⟩ := option_bind_some bind
  have same : y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop := by
    cases c <;> first | exact False.elim o | (cases rest; exact ⟨rfl,rfl,rfl⟩)
  refine ⟨same.1,same.2.1,same.2.2,(Ctx.bindC_inv bind).2.2.1,fun w => Ctx.bindC_wf w bind,?_,?_⟩
  · intro k u cap no
    exact (from_bind wf bind cap).resolve_left (fun eq => no (eq.symm ▸ o))
  intro k u cap _
  have lt := (Ctx.cap_bounds cap).2
  rw [← (Ctx.bindC_inv bind).1] at lt
  exact (Ctx.bindC_cap_ne bind (Nat.ne_of_lt lt)).trans cap

private theorem EditOk.trans {z} (e : EditOk x y) (f : EditOk y z) : EditOk x z :=
  ⟨f.names.trans e.names,f.joins.trans e.joins,f.loop.trans e.loop,f.vs.trans e.vs,
    fun w => f.wf (e.wf w),fun k c h n => e.old k c (f.old k c h n) n,
    fun k c h n => f.kept k c (e.kept k c h n) n⟩

theorem EditOk.stack {i stk} (e : EditOk x y) (st : StackMatches i x stk) :
    StackMatches i y stk := by
  refine ⟨fun k d v h => st.1 k d v (e.old _ _ h id),
    fun k c l h d n a v u cap => st.2.1 k c l h d n a v u (e.old _ _ cap id),?_⟩
  intro d loc n get
  obtain ⟨k,c,l,h,a,v,u,cap,cell⟩ := st.2.2 d loc n get
  exact ⟨k,c,l,h,a,v,u,e.kept _ _ cap id,cell⟩

theorem forget (l off n : Nat) :
    Safe (slotRange l off (off+n) (.share .one)) (slotRange l off (off+n) .uninit) :=
  safe_range (fun _ => ChangeAt.forget)

end Transfer


namespace Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {op : MemOp} {limit : Nat}
  {h : ViewHeap} {b : Activation} {fw : WorldPerm}

structure Updated (p : Prog) (g : ConcGhost) (h : ViewHeap) (t : ThreadState)
    (a : Activation) (u : ThreadState) (y : Ctx) (i : Inst) (fw : WorldPerm) : Prop where
  same : Same t u
  cur : t.curView.le u.curView
  acq : t.acqView.le u.acqView
  context : CtxWf y
  joins : y.joins = a.ctx.joins
  loop : y.loop = a.ctx.loop
  handles : ∀ k v fn σ, y.cap k = some (.threadHandle v fn σ) →
    a.ctx.cap k = some (.threadHandle v fn σ) ∧ i.evalNom .handle v = a.inst.evalNom .handle v
  realizes : i.RealizesQuant a.func.quant
  valsClosed : ∀ r v, y.val r = some v → v.closedIn y.names = true
  capsClosed : ∀ k c, y.cap k = some c → c.closedIn y.names = true
  values : ∀ r v, y.val r = some v → ∃ z, u.regs.find? r = some z ∧
    ConcValSat p h.raw g.pools g.log i v z ∧ ValVisible p h g.pools g.atoms g.log i u.curView (u.effView r) v z
  resources : Resources p g h t.tid t.frameId u.curView i (y.liveCaps.map Prod.snd) fw
  stack : StackMatches i y t.hwStack
  scope : ScopeStep a.ctx a.inst y i

theorem Updated.active {log stk used} (up : Updated p g h {resumed t next with hwStack := stk,stackUsed := used} tg.toActivation u y i fw)
    (sch : Scheduled p types env ft g s c t tg next y) (ext : PackLogExt g.log log) :
    Active p types h log g.pools g.atoms u {tg.toActivation with ctx := y,inst := i,frameWorld := fw} := by
  have caps := up.resources.mono_log ext (fun _ z => z.mono_log ext)
  refine ⟨?_,⟨ft,?_,sch.cont.agrees⟩,up.context,up.valsClosed,up.capsClosed,up.realizes,?_,?_,?_,?_⟩
  · rw [up.same.fid]; exact sch.ctx.act.func
  · rw [up.same.fid]; exact sch.ctx.func
  · intro j v get
    obtain ⟨z,hit,val,vis⟩ := up.values _ _ get
    exact ⟨_,hit,val.mono_log ext,vis.mono_log ext⟩
  · rw [up.same.id,up.same.frame]; exact caps
  · exact fun _ _ get => SoundnessEffect.CapList_linked caps (SoundnessEffect.cap_mem get)
  rw [up.same.stack]; exact up.stack

def cut (g : ConcGhost) (rest : WorldPerm) := {g with globalWorld := rest}

section Protection
variable {rem rest tw gw : WorldPerm} {log : PackLog} {P : Loc → Nat → Prop}
  {ag' : ThreadGhost}

structure Protected (g : ConcGhost) (tid : Nat) (tg : ThreadGhost) (rem rest : WorldPerm) : Prop where
  localPart : Factor rem rest
  saved : ∀ a ∈ tg.saved, Factor a.frameWorld rest
  peer : ∀ k ag, k ≠ tid → g.threads.find? k = some ag → Factor ag.threadWorld rest

theorem returnFactor {j ag vs}
    (wf : ThreadWf p types env s log g.pools g.atoms j ag)
    (done : j.completed = some vs) (openJ : j.joined = false) : ag.retWorld = ag.threadWorld := by
  have body := wf.body
  rw [ThreadBodyWf,done,openJ] at body
  exact body.2.2.2.1.symm

structure Kept (p : Prog) (g : ConcGhost) (rest : WorldPerm) (h h' : ViewHeap) : Prop where
  bytes : ∀ {w v}, Factor w rest → BytesVisible h w v → BytesVisible h' w v
  value : ∀ {log i ty z}, ConcValSat p h.raw g.pools log i ty z → ConcValSat p h'.raw g.pools log i ty z
  visible : ∀ {log i v eff ty z}, ValVisible p h g.pools g.atoms log i v eff ty z →
    ValVisible p h' g.pools g.atoms log i v eff ty z
  caps : ∀ {log tid frame v i cs w}, CapListVis p h g.pools g.atoms log
      (OwnedEntry p h g.pools g.atoms log) tid frame v i cs w → Factor w rest →
    CapListVis p h' g.pools g.atoms log (OwnedEntry p h' g.pools g.atoms log) tid frame v i cs w

theorem Kept.pool (fr : PoolFrame p (cut g rest) s.heap h P) : Kept p g rest s.heap h :=
  ⟨fun fac z => fr.bytes fac z,fun z => fr.value z,fun z => fr.visible z,fun z fac => fr.caps z fac⟩

theorem Kept.returns {v tid frame vs rs} (fr : Kept p g rest s.heap h)
    (ret : RetSpec.Satisfies p s.heap log g.pools g.atoms tid frame v rs vs w)
    (fac : Factor w rest) : RetSpec.Satisfies p h log g.pools g.atoms tid frame v rs vs w := by
  obtain ⟨j,ext,vals,caps,_,_⟩ := ret
  have framed := fr.caps caps fac
  refine ⟨j,ext,?_,framed,fun _ m => SoundnessEffect.CapList_linked framed m,fun _ _ => trivial⟩
  generalize rs.vals = ts at vals ⊢
  induction ts generalizing vs with
  | nil => cases vs <;> exact vals
  | cons ty ts ih =>
    cases vs with
    | nil => cases vals
    | cons z zs => exact ⟨⟨fr.value vals.1.1,fr.visible vals.1.2⟩,ih vals.2⟩

private theorem revisedHandles (sch : Scheduled p types env ft g s c t tg next y)
    (root : ag'.rootRet = tg.rootRet) (joined : u.joined = false)
    (prior : HandleMatches env s g.threads a) :
    HandleMatches env (install s h c.tid u) (revise g c.tid ag' tw gw).threads a := by
  intro k v fn σ cap
  obtain ⟨j,child,bg,sig,nom,hj,hg,live,childSig,ret⟩ := prior k v fn σ cap
  by_cases eq : j = c.tid
  · subst j
    rw [sch.ghost] at hg; cases hg
    refine ⟨_,u,ag',sig,nom,SortedMap.find?_insert_same ..,revise_same sch.ghost,
      joined,childSig,?_⟩
    rw [root]; exact ret
  exact ⟨j,child,bg,sig,nom,(SortedMap.find?_insert_ne _ _ eq).trans hj,
    (revise_ne eq).trans hg,live,childSig,ret⟩

theorem Protected.transport {k j ag addr} (pr : Protected g c.tid tg rem rest)
    (sch : Scheduled p types env ft g s c t tg next y)
    (fr : Kept p g rest s.heap h)
    (root : ag'.rootRet = tg.rootRet) (joined : u.joined = false)
    (ne : k ≠ c.tid) (get : g.threads.find? k = some ag)
    (wf : ThreadWf p types env s log g.pools g.atoms j ag) :
    ConcStateWf.FrameTransport p env s {install s h c.tid u with nextAddr := addr} g (revise g c.tid ag' tw gw) log j ag := by
  have fac := pr.peer _ _ ne get
  have af (a : Activation) (mem : a = ag.toActivation ∨ ∃ z ∈ ag.saved, a = z.toActivation)
      (on : j.completed = none) : Factor a.frameWorld rest := by
    have body := wf.body
    rw [ThreadBodyWf,on] at body
    apply SoundnessEffect.Factor.frame fac body.2.2.2.2.2.2
    rcases mem with rfl | ⟨z,m,rfl⟩
    · exact .head _
    exact .tail _ (mem_map_of_mem (fun a : FrameGhost => a.frameWorld) m)
  refine ⟨?_,fun _ _ _ _ _ _ _ _ z => ⟨fr.value z.1,fr.visible z.2⟩,
    fun on a m _ cs => fr.caps cs (af a m on),?_,
    fun _ _ _ => revisedHandles (h := h) sch root joined,?_⟩
  · intro w mem seen
    apply fr.bytes _ seen
    rcases mem with rfl | ⟨on,z,m,rfl⟩
    · exact fac
    exact af _ (.inr ⟨z,m,rfl⟩) on
  · intro on a mem key cap hit _
    have body := wf.body
    rw [ThreadBodyWf,on] at body
    have act : ∃ frame, Resources p {g with log} s.heap j.tid frame j.curView a.inst
        (a.ctx.liveCaps.map Prod.snd) a.frameWorld := by
      rcases mem with rfl | ⟨z,m,rfl⟩
      · exact ⟨_,body.2.1.resources⟩
      have saved := body.2.2.2.2.1
      generalize ag.saved = gs at m saved
      generalize j.callStack = fs at saved
      induction gs generalizing fs with
      | nil => cases m
      | cons x xs ih =>
        cases fs with
        | nil => cases saved
        | cons f fs =>
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨_,saved.1.saved.resources⟩
          exact ih m fs saved.2
    obtain ⟨_,cs⟩ := act
    exact SoundnessEffect.CapList_linked (fr.caps cs (af a mem on)) (SoundnessEffect.cap_mem hit)
  intro vs endV openJ z
  exact fr.returns z (by rw [returnFactor wf endV openJ]; exact fac)

end Protection

private theorem Safe.flow (s ev) : Flow s ev Safe := by
  refine ⟨fun d k ne _ _ => d.other k ne,?_,?_,?_⟩
  · intro a b d l j _ old
    have ch := d (.slot l j)
    generalize a.lookup (.slot l j) = u at ch old ⊢
    generalize b.lookup (.slot l j) = v at ch ⊢
    cases ch with
    | same => rfl
    | init | forget => rcases old with h | h <;> cases h
  · intro a b d l j q obj atom
    have ch := d (.slot l j)
    rw [atom] at ch
    generalize a.lookup (.slot l j) = v at ch ⊢
    cases ch; rfl
  intro a b d k _ ne
  left
  intro emp
  have ch := d k
  rw [emp] at ch
  generalize a.lookup k = v at ch ne
  cases ch; exact ne rfl

private theorem commitBaseExact {rem rest stk used addr}
    (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g h {resumed t next with hwStack := stk,stackUsed := used} tg.toActivation u y i fw)
    (usage : ThreadWf p types env s g.log g.pools g.atoms t tg →
      u.stackUsed = hwStackBytes u.hwStack + (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum +
        callFrameOverhead p.wordWidth * u.callStack.length)
    (D : WorldPerm → WorldPerm → Prop)
    (lift : ∀ {x y f u v}, D x y → PCM.op x f = some u → PCM.op y f = some v → D u v)
    (safe : D tg.frameWorld fw) (fits : Fits g.globalWorld tg.frameWorld fw)
    (atomic : ∀ {th l o d obj}, D tg.threadWorld th →
      tg.threadWorld.lookup (.slot l o) = .atomic d obj → th.lookup (.slot l o) = .atomic d obj)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : Kept p g rest s.heap h)
    (save : ∀ {log}, ListMatches (FrameWf p types env s.heap log g.pools g.atoms t) t.callStack tg.saved →
      ListMatches (FrameWf p types env h log g.pools g.atoms u) t.callStack tg.saved)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ {gw}, D g.globalWorld gw → Factor g.poolWorld gw → ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h,nextAddr := addr,threads := s.threads.insert c.tid u}
        log g.pools g.atoms gw)
    (read : ∀ {th}, D tg.threadWorld th → BytesVisible h th u.curView) :
    Installed p types env g s c tg h addr u D y i fw := by
  have old := sch.ctx.valid
  obtain ⟨_,hit,_,_,thread,_⟩ := SoundnessEffect.at_thread old sch.get (packLogExt_refl _)
  rw [sch.ghost] at hit; cases hit
  have body := thread.body
  rw [ThreadBodyWf,sch.active] at body
  obtain ⟨th,tw,gw,prod',st,sg,sep⟩ := repartition D lift old.separated sch.ghost
    body.2.2.2.2.2.2 safe fits
  let b := {tg with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let g' := revise g c.tid b tw gw
  have done : u.completed = none := up.same.done.trans sch.active
  have join : u.joined = false := up.same.joined.trans body.1
  refine ⟨g',b,⟨?_,done,revise_same sch.ghost,fun _ ne => revise_ne ne,st,sg,
    packLogExt_refl _,Prov.StackRetProv.ofStep (tg := tg) old sch.ghost sch.get sch.active up.scope,
    fun _ pe get => ⟨pe,get,rfl,rfl⟩,fun _ pe get => ⟨pe,get,rfl⟩⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨old.history,sep b rfl,revise_witness sch.get sch.ghost up.cur msgs (atomic st) old.atomicWitness,
    heap sg ⟨tw,(PCM.op_comm ..).trans (sep b rfl).total⟩,?_⟩
  intro log ext k
  by_cases eq : k = c.tid
  · subst k
    obtain ⟨_,hit,id,lt,wf,handles⟩ := SoundnessEffect.at_thread old sch.get ext
    rw [sch.ghost] at hit; cases hit
    have active := wf.body
    rw [ThreadBodyWf,sch.active] at active
    obtain ⟨_,act,_,ctrl,saved,ret,_⟩ := active
    have transport : ∀ d, HandleMatches env s g.threads d →
        HandleMatches env (install s h c.tid u) g'.threads d :=
      fun _ => revisedHandles sch rfl join
    have hs := handles sch.active
    have here : HandleMatches env s g.threads b.toActivation := by
      exact hs.1.rebind act.capsClosed up.scope.keeps (fun _ _ _ _ h => (up.handles _ _ _ _ h).1)
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? c.tid) ((revise g c.tid b tw gw).threads.find? _)
    rw [SortedMap.find?_insert_same,revise_same sch.ghost]
    refine .some ⟨up.same.id.trans id,lt,⟨⟨bound.release,bound.current,bound.acquire,?_⟩,?_,?_⟩,
      fun _ => ⟨transport _ here,fun f m => transport _ (hs.2 f m)⟩⟩
    · exact read st
    · exact usage thread
    unfold ThreadBodyWf
    rw [done]
    refine ⟨join,up.active sch ext,⟨ft,up.same.fid.symm ▸ sch.ctx.func,?_,?_⟩,?_,?_,
      up.same.id.symm ▸ ret.mono (ctrl ft sch.ctx.func) up.scope act.realizes,prod'⟩
    · rw [up.same.expr]; exact sch.cont
    · rw [up.same.expr]; exact sch.verified
    · intro ft' get'
      rw [up.same.fid] at get'
      change ControlMatches env tg.func ft' y i u.joins u.joinLoops u.loopTarget
      rw [up.same.joins,up.same.loops,up.same.loop]
      exact (ctrl ft' get').advance up.scope up.joins up.loop up.realizes
    rw [up.same.calls]
    exact save saved
  have rel := old.threads log ext k
  unfold ConcGhost.ThreadAt at rel ⊢
  change Option.Rel _ ((s.threads.insert c.tid u).find? k) ((revise g c.tid b tw gw).threads.find? k)
  rw [SortedMap.find?_insert_ne _ _ eq,revise_ne eq]
  cases ht : s.threads.find? k <;> cases ga : g.threads.find? k <;> rw [ht,ga] at rel
  · exact .none
  · cases rel
  · cases rel
  cases rel with
  | some pair =>
    obtain ⟨id,lt,wf,handles⟩ := pair
    have tr := pr.transport (addr := addr) (ag' := b) (tw := tw) (gw := gw) sch fr rfl join eq ga wf
    refine .some ⟨id,lt,(ConcStateWf.FrameTransport.thread) tr inc wf,?_⟩
    intro live
    exact ⟨tr.handles live _ (.inl rfl) (handles live).1,
      fun f m => tr.handles live _ (.inr ⟨f,m,rfl⟩) ((handles live).2 f m)⟩

private theorem commitBasePost {rem rest stk used addr}
    (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g h {resumed t next with hwStack := stk,stackUsed := used} tg.toActivation u y i fw)
    (usage : ThreadWf p types env s g.log g.pools g.atoms t tg →
      u.stackUsed = hwStackBytes u.hwStack + (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum +
        callFrameOverhead p.wordWidth * u.callStack.length)
    (D : WorldPerm → WorldPerm → Prop)
    (lift : ∀ {x y f u v}, D x y → PCM.op x f = some u → PCM.op y f = some v → D u v)
    (safe : D tg.frameWorld fw) (fits : Fits g.globalWorld tg.frameWorld fw)
    (atomic : ∀ {th l o d obj}, D tg.threadWorld th →
      tg.threadWorld.lookup (.slot l o) = .atomic d obj → th.lookup (.slot l o) = .atomic d obj)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : Kept p g rest s.heap h)
    (save : ∀ {log}, ListMatches (FrameWf p types env s.heap log g.pools g.atoms t) t.callStack tg.saved →
      ListMatches (FrameWf p types env h log g.pools g.atoms u) t.callStack tg.saved)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ {gw}, D g.globalWorld gw → Factor g.poolWorld gw → ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h,nextAddr := addr,threads := s.threads.insert c.tid u}
        log g.pools g.atoms gw)
    (read : ∀ {th}, D tg.threadWorld th → BytesVisible h th u.curView) :
    Post p types env g s c tg h addr u D :=
  (commitBaseExact sch up usage D lift safe fits atomic bound pr fr save inc msgs heap read).post

theorem commitBase {ev rem rest stk used addr}
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := addr},u,ev))
    (up : Updated p g h {resumed t next with hwStack := stk,stackUsed := used} tg.toActivation u y i fw)
    (usage : ThreadWf p types env s g.log g.pools g.atoms t tg →
      u.stackUsed = hwStackBytes u.hwStack + (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum +
        callFrameOverhead p.wordWidth * u.callStack.length)
    (D : WorldPerm → WorldPerm → Prop)
    (lift : ∀ {x y f u v}, D x y → PCM.op x f = some u → PCM.op y f = some v → D u v)
    (safe : D tg.frameWorld fw) (fits : Fits g.globalWorld tg.frameWorld fw)
    (atomic : ∀ {th l o d obj}, D tg.threadWorld th →
      tg.threadWorld.lookup (.slot l o) = .atomic d obj → th.lookup (.slot l o) = .atomic d obj)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : Kept p g rest s.heap h)
    (save : ∀ {log}, ListMatches (FrameWf p types env s.heap log g.pools g.atoms t) t.callStack tg.saved →
      ListMatches (FrameWf p types env h log g.pools g.atoms u) t.callStack tg.saved)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ {gw}, D g.globalWorld gw → Factor g.poolWorld gw → ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h,nextAddr := addr,threads := s.threads.insert c.tid u}
        log g.pools g.atoms gw)
    (read : ∀ {th}, D tg.threadWorld th → BytesVisible h th u.curView) :
    Result p types s c (resumed t next) ft limit op :=
  Post.result (commitBasePost sch up usage D lift safe fits atomic bound pr fr save inc msgs heap read) sch run

private theorem commitFrameExact {rem rest P} (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g h (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : PoolFrame p (cut g rest) s.heap h P)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h} log g.pools g.atoms g.globalWorld)
    (read : BytesVisible h tg.threadWorld u.curView) :
    Installed p types env g s c tg h s.nextAddr u Safe y i fw := by
  refine commitBaseExact (addr := s.nextAddr) (stk := t.hwStack) (used := t.stackUsed) sch up
    (fun wf => by rw [up.same.calls,up.same.stack,up.same.used]; exact wf.used)
    Safe Safe.frame safe (fun _ sum => fits _ _ sum) (fun d => d.atomic)
    bound pr (.pool fr) (fun old => fr.saved (t := t) up.same.id up.cur up.acq old pr.saved) inc msgs
    (fun sg _ l le hist => Safe.state sg (heap l le hist) sch.get up.same.nextFrame) (fun st => st.bytes read)

private theorem commitFramePost {rem rest P} (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g h (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : PoolFrame p (cut g rest) s.heap h P)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h} log g.pools g.atoms g.globalWorld)
    (read : BytesVisible h tg.threadWorld u.curView) :
    Post p types env g s c tg h s.nextAddr u Safe :=
  (commitFrameExact sch up safe fits bound pr fr inc msgs heap read).post

theorem commitFrame {ev rem rest P} (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op = some ({s with heap := h},u,ev))
    (up : Updated p g h (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (bound : Bounds h u) (pr : Protected g c.tid tg rem rest)
    (fr : PoolFrame p (cut g rest) s.heap h P)
    (inc : s.heap.maxView.le h.maxView)
    (msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs)
    (heap : ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
      ConcHeapSat p {s with heap := h} log g.pools g.atoms g.globalWorld)
    (read : BytesVisible h tg.threadWorld u.curView) :
    Result p types s c (resumed t next) ft limit op :=
  Post.result (commitFramePost sch up safe fits bound pr fr inc msgs heap read) sch run

private theorem reframeExact (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g s.heap (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (cur : u.curView = t.curView) (bound : Bounds s.heap u) :
    Installed p types env g s c tg s.heap s.nextAddr u Safe y i fw := by
  have old := sch.ctx.valid
  obtain ⟨_,fr⟩ := (SoundnessEffect.quiet_step old sch.ctx.index sch.ctx.schema sch.ctx.quiet
    tg.toActivation u.curView).frame
  refine commitFrameExact (rem := tg.frameWorld) (rest := g.globalWorld)
    sch up safe fits bound ?_ fr (View.refl _) (fun _ m _ => m) old.heap
    (by rw [cur]; exact sch.ctx.views.readable)
  obtain ⟨_,hit,_,_,thread,_⟩ := SoundnessEffect.at_thread old sch.get (packLogExt_refl _)
  rw [sch.ghost] at hit; cases hit
  have body := thread.body
  rw [ThreadBodyWf,sch.active] at body
  have fac := SoundnessEffect.thread_fac old sch.ghost
  exact ⟨sch.frame.trans fac,fun z m => SoundnessEffect.Factor.frame fac body.2.2.2.2.2.2
    (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m)),
    fun _ _ _ ga => SoundnessEffect.thread_fac old ga⟩

private theorem reframePost (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g s.heap (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (cur : u.curView = t.curView) (bound : Bounds s.heap u) :
    Post p types env g s c tg s.heap s.nextAddr u Safe :=
  (reframeExact sch up safe fits cur bound).post

theorem reframe {ev} (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op = some (s,u,ev))
    (up : Updated p g s.heap (resumed t next) tg.toActivation u y i fw)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (cur : u.curView = t.curView) (bound : Bounds s.heap u) :
    Result p types s c (resumed t next) ft limit op :=
  Post.result (reframePost sch up safe fits cur bound) sch run

end Transfer


namespace Transfer
variable {fw inner rest : WorldPerm} {h : ViewHeap} {z : Ctx} {cap : C}
  {ds : List Nat} {xs : List RawVal} {l off n j : Nat}

theorem curRead (ctx : Context p types env ft g s t a w)
    (run : Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n)) : u.curView = t.curView := by
  unfold Conc.load at run
  obtain ⟨ty,_,run⟩ := option_bind_some run
  cases ty <;> try contradiction
  obtain ⟨⟨k,o⟩,_,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨vs,_,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run
  cases eq
  obtain ⟨_,_,eq⟩ := option_bind_some bind
  cases eq
  obtain ⟨_,view,cur,_⟩ := SoundnessEffect.filled ctx.views (ds.zip vs)
  exact ((attachSlots ctx r l off view ds.zipIdx).2.2.1.symm).trans cur.symm

def startAt (a : Activation) (x : Ctx) (fw : WorldPerm) :=
  {a with ctx := x,frameWorld := fw}

theorem beginRead (ctx : Context p types env ft g s t a w)
    (edit : EditOk a.ctx x)
    (closed : ∀ k c, x.cap k = some c → c.closedIn a.ctx.names = true)
    (caps : Resources p g s.heap t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) fw) :
    Local p g s.heap t (startAt a x fw) t x a.inst := by
  have eq := EditOk.vs edit
  have names := EditOk.names edit
  refine ⟨.refl _,View.refl _,View.refl _,fun _ _ _ => rfl,EditOk.wf edit ctx.act.context,
    rfl,rfl,fun _ => rfl,fun _ => rfl,ctx.act.realizes,?_,?_,?_,caps,
    EditOk.stack edit ctx.act.stack,Nat.le_refl _,.refl ..⟩
  · rw [names]; unfold Ctx.val; rw [eq]; exact ctx.act.valsClosed
  · rw [names]; exact closed
  unfold Ctx.val; rw [eq]; exact ctx.act.regsSat

theorem finishRead (edit : EditOk a.ctx x)
    (loc : Local p g h t (startAt a x fw) u y i) : Updated p g h t a u y i fw := by
  refine ⟨loc.same,loc.cur,loc.acq,loc.context,loc.joins.trans (EditOk.joins edit),
    loc.loop.trans (EditOk.loop edit),?_,loc.realizes,loc.valsClosed,loc.capsClosed,
    loc.values,loc.resources,loc.stack,
    (ScopeStep.same (EditOk.vs edit) (EditOk.names edit)).trans loc.scope⟩
  intro k v f σ hit
  rw [loc.caps] at hit
  exact ⟨EditOk.old edit k _ hit id,loc.handles v⟩

theorem Updated.bind (up : Updated p g h t a u x i rest)
    (bind : x.bindC j cap = some y) (ord : ordinary cap)
    (cl : cap.closedIn x.names = true)
    (res : Resource p g h t.tid t.frameId u.curView i cap inner)
    (op : PCM.op inner rest = some fw) : Updated p g h t a u y i fw := by
  have edit := EditOk.bind up.context bind ord
  have eq := EditOk.vs edit
  have names := EditOk.names edit
  refine ⟨up.same,up.cur,up.acq,Ctx.bindC_wf up.context bind,
    (EditOk.joins edit).trans up.joins,(EditOk.loop edit).trans up.loop,
    fun k v f σ hit => up.handles k v f σ (EditOk.old edit k _ hit id),
    up.realizes,?_,?_,?_,?_,EditOk.stack edit up.stack,up.scope.trans (.same eq names)⟩
  · rw [names]; unfold Ctx.val; rw [eq]; exact up.valsClosed
  · rw [names]
    intro k c hit
    rcases from_bind up.context bind hit with rfl|old
    · exact cl
    exact up.capsClosed _ _ old
  · unfold Ctx.val; rw [eq]; exact up.values
  rw [Ctx.bindC_liveCaps bind up.context.floor,List.map_cons]
  exact .cons res up.resources op

end Transfer


namespace Transfer
variable {fw inner rest : WorldPerm} {h : ViewHeap} {z : Ctx} {ty : E}
  {ds ts : List Nat} {ps : List PoolRef} {reps : List SlotRep} {tok : Option Nat}
  {l off n j k c pv cap : Nat} {pk : Option (Nat × Option Nat)} {exact : Bool}

theorem slotNames {dep po}
    (bind : bindSlots x ds k ps pv dep po = some y) : y.names = x.names := by
  unfold bindSlots at bind
  generalize ds.zipIdx = zs at bind
  induction zs generalizing x with
  | nil => cases bind; rfl
  | cons z zs ih =>
    rw [List.foldlM_cons] at bind
    obtain ⟨mid,hd,tl⟩ := option_bind_some bind
    obtain ⟨_,_,eq⟩ := option_bind_some hd
    have prev := ih (x := mid) tl
    cases eq; exact prev

theorem takePack (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (atR : Site p ft g s t a r (.pack k ps reps) (.cell c) lo hi l off n)
    (auth : authorities env a.ctx (.pack k ps reps) ts = true)
    (edit : EditOk a.ctx x)
    (start : Local p g s.heap t (startAt a x rest) t x a.inst)
    (join : PCM.op inner rest = some fw)
    {et} (res : resolveElem a.inst.poolId (.pack k ps reps) = some et)
    (el : Element p g s.heap t.tid t.frameId t.curView exact l off et inner)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ t.curView)
    (out : dataOut env x (.pack k ps reps) ds pk false .own = some y) :
    ∃ u i, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Updated p g s.heap t a u y i fw ∧ Bounds s.heap u := by
  cases pk with
  | none => cases out
  | some pair =>
    obtain ⟨pv,tok⟩ := pair
    obtain ⟨qs,ids,eq⟩ := option_bind_some res
    cases eq
    cases el with
    | @pack _ _ _ j e pd arm _ _ bs get sat dom _ _ count wr read caps own =>
      rw [dom.eq] at ids
      have decode := decodePack ctx packs ids auth sat own caps count wr
      obtain ⟨d,hpd,pack⟩ := option_bind_some out
      cases sat.decl.symm.trans ((index_packs ctx.index _).symm.trans hpd)
      obtain ⟨_,gd,run⟩ := option_bind_some pack
      obtain ⟨len,token⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
      have size := (Nat.beq_eq.mp len).trans sat.count.symm
      obtain ⟨z,fr,run⟩ := option_bind_some run
      obtain ⟨_,tag,run⟩ := option_bind_some run; cases tag
      obtain ⟨mid,bind,last⟩ := option_bind_some run
      obtain ⟨b,put,obs⟩ := receive ctx r l off size
      have closed : ps.all x.names.closedPoolRef = true := by
        rw [EditOk.names edit]
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (ctx.act.valsClosed _ _ atR.reg)).1).1
      have ref : LogRef g.log (a.inst.setNom .pack pv j) e.pid ps pv e :=
        ⟨j,Inst.evalNom_set_same ..,get,rfl,ids⟩
      have cl := freshSlots (k := e.pid) (dep := false) (po := .own) fr closed rfl
      have loc := installSlots (dep := false) (po := .own) (start.fresh fr j) cl
        bind obs size ref rfl own
      have up := finishRead edit loc
      have sizeEq : reps.length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
      subst n
      refine ⟨_,a.inst.setNom .pack pv j,readAt ctx atR rfl (seen.mono (View.left _ _)) read decode put,?_,
        obs.wf.release,obs.wf.current,obs.wf.acquire⟩
      cases tok with
      | none =>
        cases last
        have cp : pd.isCopy = true := by
          cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
        rw [sat.cartesian cp] at join
        cases (PCM.op_unit_left rest).symm.trans join
        exact up
      | some dst =>
        obtain ⟨_,add,eq⟩ := option_bind_some last; cases eq
        have lin : pd.isCopy = false := by
          cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
        refine up.bind add True.intro ?_ (.packCap ref sat lin
          (caps.map_R obs.cur (fun _ z => z.mono obs.cur)) (own.mono obs.cur)) join
        rw [slotNames (ds := ds) (k := e.pid) (ps := ps) (pv := pv) (dep := false) (po := .own) bind]
        exact (Bool.and_eq_true_iff.mp cl).1

theorem taking (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (fac : Factor a.frameWorld w)
    (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (auth : authorities env a.ctx ty ts = true)
    (tk : a.ctx.take cap = some (.mem ty c lo hi full,z))
    (bind : z.bindC j (.mem ty c lo hi .uninit) = some x)
    (out : dataOut env x ty ds pk false .own = some y) :
    ∃ u i fw, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Updated p g s.heap t a u y i fw ∧ Safe a.frameWorld fw ∧ PCM.FPU a.frameWorld fw ∧
      Bounds s.heap u := by
  obtain ⟨et,exact,inner,old,rest,res,el,seen,hd,tl,outer,prod⟩ := takeSite ctx fac atR tk
  obtain ⟨mid,left,step⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_share_one_to_uninit l off (off+n)) outer
  obtain ⟨fw,right,fpu⟩ := PCM.fpu_frame step prod
  have safe := Safe.frame (Safe.frame (forget l off n) outer left) prod right
  obtain ⟨rest',sum,join⟩ := PCM.op_assoc_right ((PCM.op_comm ..).trans left) right
  have wf := Ctx.take_wf ctx.act.context tk
  have edit := EditOk.trans (EditOk.take tk True.intro)
    (EditOk.bind wf bind True.intro)
  have tail : Resources p g s.heap t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest' := by
    rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
    exact .cons hd tl sum
  have start := beginRead ctx edit (by
    intro k d get
    rcases from_bind wf bind get with rfl|prior
    · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp cl).1,rfl⟩
    exact ctx.act.capsClosed _ _ (takeOld tk prior)) tail
  cases ty with
  | data => cases pk <;> cases out
  | bits =>
    cases res
    obtain ⟨u,run,loc,bound⟩ := readBits ctx atR seen (View.left _ _) el out start
    cases el
    cases (PCM.op_unit_left rest').symm.trans join
    exact ⟨_,_,_,run,finishRead edit loc,safe,fpu,bound⟩
  | pack =>
    obtain ⟨_,_,run,up,bound⟩ := takePack ctx packs atR auth edit start join res el seen out
    exact ⟨_,_,_,run,up,safe,fpu,bound⟩

end Transfer

open Transfer in
private theorem takeGhost {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit one cap j}
    {ts ds : List Nat} {feat pk}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.take r one cap j ts feat ds pk) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.take r one cap j ts feat ds pk) := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,out⟩ := option_bind_some edge
  obtain ⟨rfl,rfl,auth,_,_,_,_,_,_,_,atR,tk,bind⟩ := mutate sch.ctx accessed
  obtain ⟨_,_,_,run,up,safe,fpu,bound⟩ := taking sch.ctx (checkedPacks sch.ctx.index sch.wf.verified)
    sch.frame atR auth tk bind out
  have cur := curRead sch.ctx run
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,outer,prod⟩ := takeSite sch.ctx sch.frame atR tk
  have fac := ((sch.frame.parts prod).1.parts outer).1
  refine (reframePost sch up safe fpu cur bound).quiet sch run (fun _ bad => nomatch bad)
    (fun _ bad => nomatch bad) (Safe.flow ..)
      ⟨?_,by intros; contradiction,by intros; contradiction,?_,
        (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
  · intro _ _ _ eq
    cases eq
    refine ⟨atR.pos,siteBelow sch atR,t,tg,t.curView,sch.get,sch.ghost,.inl rfl,seen,?_⟩
    intro b low high
    left
    rw [heldSlots fac Perm.exclusive_share_one b low high]
    intro bad; cases bad
  rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e

open Transfer in
theorem take {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit one cap j}
    {ts ds : List Nat} {feat pk}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.take r one cap j ts feat ds pk) = some y) :
    Result p types s c (resumed t next) ft limit (.take r one cap j ts feat ds pk) :=
  Witness.result sch (takeGhost sch edge)


namespace Transfer
variable {vs ts : List Nat} {ps : List PoolRef} {reps : List SlotRep} {tok : Option Nat}
  {l off n j k c pv cap : Nat} {pd : PackDecl} {deps : List Bool} {e : PackEntry}

private theorem mapRegs {xs : List RawVal}
    (len : vs.length = xs.length)
    (get : ∀ (j : Nat) r, vs[j]? = some r → xs[j]? = t.regs.find? r) :
    vs.mapM t.regs.find? = some xs := by
  induction vs generalizing xs with
  | nil => cases xs <;> cases len; rfl
  | cons r rs ih =>
    cases xs with
    | nil => cases len
    | cons z zs =>
      rw [mapM_cons,← get 0 r rfl,ih (Nat.succ.inj len) (fun j => get (j+1))]
      rfl

theorem packedRegs (ctx : Context p types env ft g s t a w)
    (same : ∀ k, x.val k = a.ctx.val k)
    (use : packIn x pd k ps pv none (r::vs) tok = some (deps,.own,y))
    (clear : (!deps.any id) = true) :
    ∃ e, LogRef g.log a.inst k ps pv e ∧ OwnedEntry p s.heap g.pools g.atoms g.log t.curView e ∧
      (r::vs).length = pd.slotCount ∧
      ((r::vs).length = e.slotVals.length → (r::vs).mapM t.regs.find? = some e.slotVals) ∧
      match tok with
      | none => x = y ∧ pd.isCopy = true
      | some c => x.take c = some (.packCap k ps pv,y) := by
  obtain ⟨_,gd,run⟩ := option_bind_some use
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1).1).1
  have norm : ∃ o, (Opening.slotDeps x k ps pv (r::vs) o >>=
      Opening.afterSlots x pd k ps pv tok o) = some (deps,.own,y) := by
    dsimp only at run
    cases hr : x.val r <;> rw [hr] at run <;> try cases run
    rename_i val
    cases val <;> try cases run
    rename_i _ _ _ _ _ o
    refine ⟨o,?_⟩
    cases o with
    | own => exact run
    | ro => cases tok <;> exact run
  obtain ⟨o,norm⟩ := norm
  obtain ⟨ds,map,after⟩ := option_bind_some norm
  cases o with
  | ro =>
    obtain ⟨_,_,after⟩ := option_bind_some after
    cases tok <;> try cases after
    obtain ⟨_,_,bad⟩ := option_bind_some after; cases bad
  | own =>
    obtain ⟨_,test,step⟩ := option_bind_some after
    obtain ⟨_,step,eq⟩ := option_bind_some step; cases eq
    unfold Opening.slotDeps at map
    have inputs (j : Nat) d (atD : (r::vs)[j]? = some d) :
        ∃ z en, t.regs.find? d = some z ∧ LogRef g.log a.inst k ps pv en ∧
          en.slotVals[j]? = some z ∧ OwnedEntry p s.heap g.pools g.atoms g.log t.curView en := by
      obtain ⟨b,atB,run⟩ := (mapM_inv map).2 _ _ (zipAt atD)
      obtain ⟨v,get,run⟩ := option_bind_some run
      obtain ⟨_,check,eq⟩ := option_bind_some run; cases eq
      rw [same] at get
      obtain ⟨z,hr,_,vis⟩ := ctx.act.regsSat _ _ get
      rw [of_decide_eq_true (guarded check)] at vis
      obtain ⟨en,ref,slot,own⟩ := vis
      rw [listGet_eq] at slot
      refine ⟨z,en,hr,ref.toLogRef,slot,?_⟩
      cases dep : v.isDep with
      | false => rw [dep] at own; exact own
      | true =>
        rw [dep] at atB
        have bad := (any_true (f := id)).mpr ⟨true,List.mem_of_getElem? atB,rfl⟩
        rw [bad] at clear; cases clear
    obtain ⟨_,en,_,ref,_,own⟩ := inputs 0 r rfl
    refine ⟨en,ref,own,count,?_,?_⟩
    · intro len
      apply mapRegs len
      intro j d atD
      obtain ⟨_,_,get,other,slot,_⟩ := inputs j d atD
      cases Phi.sameEntry ref other rfl
      exact slot.trans get.symm
    cases tok with
    | none =>
      cases step
      refine ⟨rfl,?_⟩
      cases cp : pd.isCopy <;> rw [cp] at test <;> first | rfl | cases test
    | some c =>
      obtain ⟨_,take,eq⟩ := option_bind_some step; cases eq
      exact Ctx.useC_iff.mp take

def Spent (a : Activation) (x y : Ctx) (e : PackEntry) (k : Nat) (ps : List PoolRef)
    (pv : Nat) : Option Nat → Prop
  | none => x = y ∧ e.innerWorld = .empty
  | some c => x.take c = some (.packCap k ps pv,y) ∧ a.ctx.cap c = some (.packCap k ps pv)

theorem packInput (ctx : Context p types env ft g s t a w)
    (same : ∀ k, x.val k = a.ctx.val k)
    (old : ∀ c v, x.cap c = some (.packCap k ps v) → a.ctx.cap c = some (.packCap k ps v))
    (inp : dataIn env x (.pack k ps reps) vs tok = some y) :
    ∃ pv e pd arm, LogRef g.log a.inst k ps pv e ∧
      OwnedEntry p s.heap g.pools g.atoms g.log t.curView e ∧
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧
      Resources p g s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      vs.mapM t.regs.find? = some e.slotVals ∧ Spent a x y e k ps pv tok := by
  cases vs with
  | nil => cases inp
  | cons d ds =>
    obtain ⟨v,_,run⟩ := option_bind_some inp
    cases v <;> try contradiction
    rename_i _ _ pv _ _ _
    obtain ⟨pd,get,run⟩ := option_bind_some run
    obtain ⟨⟨deps,o,mid⟩,use,run⟩ := option_bind_some run
    obtain ⟨_,gd,eq⟩ := option_bind_some run; cases eq
    obtain ⟨own,clear⟩ := Bool.and_eq_true_iff.mp (guarded gd)
    cases of_decide_eq_true own
    obtain ⟨e,ref,vis,len,regs,spent⟩ := packedRegs ctx same use clear
    obtain ⟨decl,arm,sat,_⟩ := vis.unfold
    have ⟨_,_,_,key,_⟩ := ref
    rw [← key, index_packs ctx.index,sat.decl] at get
    cases get
    refine ⟨_,e,pd,arm,ref,vis,sat,?_,regs (len.trans sat.count.symm),?_⟩
    · cases tok with
      | none =>
        have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
        rw [sat.cartesian spent.2,PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp spent.2 arm mem)]
        exact .nil
      | some c =>
        have hit := old c _ (Ctx.take_inv spent).1
        obtain ⟨_,res,_⟩ := Phi.hidden (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr hit))
          ctx.act.resources
        cases res with
        | flat _ bad => cases bad
        | packCap other sat' _ caps _ =>
          cases Phi.sameEntry ref other rfl
          cases sat'.decl.symm.trans sat.decl
          cases sat'.arm.symm.trans sat.arm
          exact caps
    cases tok with
    | none => exact ⟨spent.1,sat.cartesian spent.2⟩
    | some c => exact ⟨spent,old c _ (Ctx.take_inv spent).1⟩

end Transfer


namespace Transfer
variable {vs ts : List Nat} {ps : List PoolRef} {reps : List SlotRep} {tok : Option Nat}
  {l off n j k c pv cap : Nat} {owner : Owner PoolRef} {ty : E}
  {h : ViewHeap} {m : MemMsg} {bs : List UInt8} {inner : WorldPerm}

def Canonical (env : Env) : E → Prop
  | .pack k _ rs => ∃ row, env.reps.get k = some row ∧ row.toList.map Slot.rep = rs
  | _ => True

def PtrRows (env : Env) (x : Ctx) : Prop :=
  ∀ r ty owner lo hi, x.val r = some (.ptr ty owner lo hi) → Canonical env ty

theorem bounds (ctx : Context p types env ft g s t a w) (wr : Ordinary p.wordWidth s t r l off bs h m) :
    Bounds h (t.wrote m.stamp) := by
  have max : h.maxView = s.heap.maxView.join m.stamp := by
    rw [ViewHeap.maxView,wr.hist]; rfl
  refine ⟨View.trans ctx.views.release (View.left _ _),View.join_le
    (View.trans ctx.views.current (View.left _ _)) (View.right _ _),?_⟩
  rw [max]
  have first := View.trans ctx.views.acquire (View.left s.heap.maxView m.stamp)
  exact View.join_le first (View.right _ _)

/-- The element is independent of the frame chosen to transport the payload.
For a linear package the caller supplies precisely its separated inner world. -/
def Written (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (h : ViewHeap)
    (l off : Nat) (et : ElemTy Nat) (inner : WorldPerm) :=
  ∀ pools (R : View → PackEntry → Prop) v tid frame exact, t.curView.le v →
    (∀ e (pd : PackDecl) arm, (et.isCopy p.schema p.packs = true → pd.isCopy = true) →
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm →
      OwnedEntry p s.heap g.pools g.atoms g.log t.curView e →
      Resources p g s.heap t.tid t.frameId t.curView e.armInst (e.caps arm) inner →
      ConcEntrySat p h.raw pools g.log e pd arm ∧
        R v e ∧ CapListVis p h pools g.atoms g.log R tid frame v e.armInst (e.caps arm) inner) →
    ElemVisible p h pools g.atoms g.log R tid frame v exact l off et inner

def Consumption (g : ConcGhost) (a : Activation) (x y : Ctx) (inner : WorldPerm) : Option Nat → Prop
  | none => x = y ∧ inner = .empty
  | some d => ∃ k ps pv, ∃ e : PackEntry, inner = e.innerWorld ∧
      x.take d = some (.packCap k ps pv,y) ∧ a.ctx.cap d = some (.packCap k ps pv) ∧
      LogRef g.log a.inst k ps pv e

def WriteRun (ww : WordWidth) (ft : FuncTypes) (s : ConcState) (t : ThreadState) (r : Nat) (vs : List Nat)
    (h : ViewHeap) (m : MemMsg) (l off n : Nat) :=
  (do
    let .ptr u .. ← ft.valTy r | none
    Conc.store s t r 0 (← Conc.encode ww s.heap.raw u (← vs.mapM t.regs.find?))) =
      some ({s with heap := h},t.wrote m.stamp,.ordStore l off n m.ts)

theorem writeValue (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (canonical : Canonical env ty)
    (atR : Site p ft g s t a r ty owner lo hi l off n) (dst : Writable s l off n)
    (auth : authorities env a.ctx ty ts = true)
    (same : ∀ k, x.val k = a.ctx.val k)
    (old : ∀ c k ps v, x.cap c = some (.packCap k ps v) → a.ctx.cap c = some (.packCap k ps v))
    (inp : dataIn env x ty vs tok = some y) :
    ∃ h m, ∃ bs : List UInt8, ∃ et inner, bs.length = n ∧ Ordinary p.wordWidth s t r l off bs h m ∧
      WriteRun p.wordWidth ft s t r vs h m l off n ∧ resolveElem a.inst.poolId ty = some et ∧
      Consumption g a x y inner tok ∧ (ty.isCopy p.schema p.packs = true → inner = .empty) ∧
      Written p g s t h l off et inner := by
  cases ty with
  | data => cases inp
  | bits rep unaligned =>
    obtain ⟨eq,h,m,bs,len,wr,el,run⟩ := writeBits ctx atR dst same inp
    refine ⟨h,m,bs,_,.empty,len,wr,run,rfl,?_,fun _ => rfl,?_⟩
    · obtain ⟨_,gd,_⟩ := option_bind_some inp
      cases tok with
      | none => exact ⟨eq,rfl⟩
      | some => cases (Bool.and_eq_true_iff.mp (guarded gd)).1
    intro pools R v tid frame exact _ _
    cases el with
    | bits read => exact .bits read
  | pack k ps reps =>
    obtain ⟨row,get,rfl⟩ := canonical
    obtain ⟨pv,e,pd,arm,ref,own,sat,caps,args,spent⟩ := packInput ctx same (fun d => old d k ps) inp
    have ⟨j,key,hit,id,ids⟩ := ref
    subst k
    obtain ⟨disc,count,bs,encode,len,_⟩ := codec ctx packs ids get auth sat own caps
    have size : (row.toList.map Slot.rep).length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
    subst n
    obtain ⟨h,m,wr,read,run⟩ := writeAt ctx atR dst args encode len
    refine ⟨h,m,bs,.pack e.pid e.pools (row.toList.map Slot.rep),e.innerWorld,len,wr,run,?_,?_,?_,?_⟩
    · rw [resolveElem,ids]; rfl
    · cases tok with
      | none => exact spent
      | some d => exact ⟨_,_,_,e,rfl,spent.1,spent.2,ref⟩
    · intro cp
      change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
      rw [sat.decl,Option.any_some] at cp
      exact sat.cartesian cp
    intro pools R v tid frame exact _ carry
    obtain ⟨sat',own',caps'⟩ := carry e pd arm (by
      intro cp
      change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
      rw [sat.decl,Option.any_some] at cp
      exact cp) sat own caps
    exact .pack hit sat' (DomPoolsAt.refl ..) (fun _ _ => rfl) disc count
      ((writeChanges wr.write).geometry.slots encode) read caps' own'

end Transfer


namespace Transfer
variable {vs ts : List Nat} {feat tok : Option Nat} {z : Ctx} {ty : E}
  {l off n j k c pv cap : Nat} {inner rest : WorldPerm}

private theorem removeOne {α} {c : α} {xs : List α} (mem : c ∈ xs) :
    ∃ ys, xs.Perm (c::ys) := by
  induction mem with
  | head => exact ⟨_,.refl _⟩
  | tail x _ ih =>
    obtain ⟨ys,perm⟩ := ih
    exact ⟨x::ys,(List.Perm.cons _ perm).trans (.swap ..)⟩

theorem separateInput (wf : CtxWf z)
    (bind : z.bindC j (.mem ty c lo hi full) = some x)
    (spent : Consumption g a x y inner tok)
    (tail : Resources p g s.heap t.tid t.frameId t.curView a.inst (z.liveCaps.map Prod.snd) rest) :
    ∃ cs rem, y.liveCaps.Perm ((j,CapTy.mem ty c lo hi full)::cs) ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (cs.map Prod.snd) rem ∧
      PCM.op inner rem = some rest ∧ EditOk z y := by
  have edit := EditOk.bind wf bind True.intro
  have eq := Ctx.bindC_liveCaps bind wf.floor
  cases tok with
  | none =>
    obtain ⟨rfl,rfl⟩ := spent
    rw [eq]
    exact ⟨_,_,.refl _,tail,PCM.op_unit_left _,edit⟩
  | some d =>
    obtain ⟨k,ps,pv,e,rfl,tk,_,ref⟩ := spent
    have old := (from_bind wf bind (Ctx.take_inv tk).1).resolve_left (by intro bad; cases bad)
    obtain ⟨cs,perm⟩ := removeOne (Ctx.mem_liveCaps.mpr old)
    have order := Ctx.take_liveCaps tk
    rw [eq] at order
    have next := ((order.symm.trans (.cons _ perm)).trans (.swap ..)).cons_inv
    cases CapListVis_perm (projectCaps perm) tail with
    | cons hd tl op =>
      cases hd with
      | flat _ bad => cases bad
      | packCap other =>
        cases Phi.sameEntry ref other rfl
        exact ⟨cs,_,next,tl,op,edit.trans (.take tk True.intro)⟩

theorem frameFactor {tg : ThreadGhost} {c : SchedChoice} {next}
    (sch : Scheduled p types env ft g s c t tg next y) : Factor tg.frameWorld g.globalWorld :=
  sch.frame.trans (SoundnessEffect.thread_fac sch.ctx.valid sch.ghost)

end Transfer

section Stores
open Transfer
variable {vs ts : List Nat} {feat tok : Option Nat} {one cap j : Nat}

theorem store (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (fac : Factor a.frameWorld g.globalWorld) (rows : PtrRows env a.ctx)
    (edge : memory env a.ctx (.store r one cap ts feat vs) = some y) :
    y = a.ctx ∧ ∃ ty owner lo hi l off n h, ∃ m : MemMsg, ∃ bs : List UInt8, ∃ et,
      Site p ft g s t a r ty owner lo hi l off n ∧ ty.isCopy p.schema p.packs = true ∧
      Authority g a.ctx a.inst a.frameWorld cap l off n ty lo hi owner ∧
      resolveElem a.inst.poolId ty = some et ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.store r one cap ts feat vs) =
        some ({s with heap := h},t.wrote m.stamp,.ordStore l off n m.ts)) ∧
      bs.length = n ∧ Ordinary p.wordWidth s t r l off bs h m ∧
      Bounds h (t.wrote m.stamp) ∧ Written p g s t h l off et .empty ∧
      ∀ k ps, et ≠ .data k ps := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,inp⟩ := option_bind_some edge
  obtain ⟨rfl,auth,cp,_,_,_,_,_,_,atR,dst,permit⟩ := storeSite ctx fac accessed
  obtain ⟨h,m,bs,et,inner,len,wr,run,res,spent,_,post⟩ := writeValue ctx (checkedPacks ctx.index verified)
    (rows _ _ _ _ _ atR.reg) atR dst auth (fun _ => rfl) (fun _ _ _ _ => id) inp
  obtain ⟨rfl,rfl⟩ := spent
  refine ⟨rfl,_,_,_,_,_,_,_,h,m,bs,et,atR,cp,permit,res,fun _ _ => run,len,wr,bounds ctx wr,post,?_⟩
  intro k ps eq
  cases ty with
  | data => cases inp
  | bits => cases res; cases eq
  | pack =>
    obtain ⟨_,_,endEq⟩ := option_bind_some res
    cases endEq; cases eq

theorem put (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (fac : Factor a.frameWorld g.globalWorld) (rows : PtrRows env a.ctx)
    (edge : memory env a.ctx (.put r one cap j ts feat vs tok) = some y) :
    ∃ ty c lo hi l off n h, ∃ m : MemMsg, ∃ bs : List UInt8, ∃ et cs inner rest rem,
      Site p ft g s t a r ty (.cell c) lo hi l off n ∧
      Span p s.heap.raw a.inst ty c lo hi ⟨l,off,off+n⟩ et ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.put r one cap j ts feat vs tok) =
        some ({s with heap := h},t.wrote m.stamp,.ordStore l off n m.ts)) ∧
      bs.length = n ∧ Ordinary p.wordWidth s t r l off bs h m ∧
      Bounds h (t.wrote m.stamp) ∧
      Written p g s t h l off et inner ∧ (ty.isCopy p.schema p.packs = true → inner = .empty) ∧
      (∀ k v, y.cap k = some v → v.closedIn a.ctx.names = true) ∧
      EditOk a.ctx y ∧ y.liveCaps.Perm ((j,CapTy.mem ty c lo hi full)::cs) ∧
      Resources p g s.heap t.tid t.frameId t.curView a.inst (cs.map Prod.snd) rem ∧
      PCM.op inner rem = some rest ∧
      PCM.op (slotRange l off (off+n) .uninit) rest = some a.frameWorld := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,inp⟩ := option_bind_some edge
  obtain ⟨rfl,rfl,auth,c,lo,hi,l,off,n,z,atR,tk,bind⟩ := mutate ctx accessed
  obtain ⟨dst,et,rest,sp,tail,op⟩ := putSite ctx fac atR tk
  have wf := Ctx.take_wf ctx.act.context tk
  have same (k) : x.val k = a.ctx.val k := by
    rw [Ctx.val,(Ctx.bindC_inv bind).2.2.1,Ctx.take_preserves_vs tk]; rfl
  have old : ∀ d k ps v, x.cap d = some (.packCap k ps v) → a.ctx.cap d = some (.packCap k ps v) :=
    fun _ _ _ _ hit => takeOld tk ((from_bind wf bind hit).resolve_left (by intro bad; cases bad))
  obtain ⟨h,m,bs,et',inner,len,wr,run,res,spent,copy,post⟩ := writeValue ctx (checkedPacks ctx.index verified)
    (rows _ _ _ _ _ atR.reg) atR dst auth same old inp
  cases sp.2.1.symm.trans res
  obtain ⟨cs,rem,perm,tail',join,edit⟩ := separateInput wf bind spent tail
  refine ⟨ty,c,lo,hi,l,off,n,h,m,bs,et,cs,inner,rest,rem,atR,sp,fun _ _ => run,len,wr,
    bounds ctx wr,post,copy,?_,(EditOk.take tk True.intro).trans edit,perm,tail',join,op⟩
  intro d v hit
  have oldCap : x.cap d = some v := by
    cases tok with
    | none => rw [spent.1]; exact hit
    | some =>
      obtain ⟨_,_,_,_,_,use,_⟩ := spent
      exact takeOld use hit
  rcases from_bind wf bind oldCap with rfl|prior
  · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
    exact cl
  exact ctx.act.capsClosed _ _ (takeOld tk prior)

end Stores


namespace Transfer
variable {cs slots vs ds : List Nat} {rest : WorldPerm} {caps : List C} {tag tok : Option Nat}
  {arm : PackArm} {ps : List PoolRef} {pd : PackDecl} {k pv j : Nat} {e : PackEntry}

theorem consumeEdit (run : x.consume cs caps = some y) (ord : ∀ c ∈ caps, ordinary c) :
    EditOk x y ∧ ∀ k c, y.cap k = some c → x.cap k = some c := by
  obtain ⟨_,gd,tail⟩ := option_bind_some run
  have len := Nat.beq_eq.mp (guarded gd)
  clear gd run
  revert tail
  intro run
  induction cs generalizing x caps with
  | nil =>
    cases caps <;> try cases len
    cases run
    exact ⟨⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩,fun _ _ => id⟩
  | cons d cs ih =>
    cases caps with
    | nil => cases len
    | cons c caps =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,use,run⟩ := option_bind_some run
      have tk := Ctx.useC_iff.mp use
      obtain ⟨tl,old⟩ := ih (x := z) (caps := caps) (fun _ m => ord _ (.tail _ m))
        (Nat.succ.inj len) run
      exact ⟨(EditOk.take tk (ord _ (.head _))).trans tl,fun k c get => takeOld tk (old k c get)⟩

structure Moved (t u : ThreadState) (ds : List Nat) : Prop where
  same : Same t u
  cur : u.curView = t.curView
  acq : u.acqView = t.acqView
  rel : u.relView = t.relView
  keep : ∀ r, r ∉ ds → u.regs.find? r = t.regs.find? r ∧ u.effView r = t.effView r

theorem moved (run : t.moves ds vs = some u) (nd : ds.Nodup) : Moved t u ds := by
  obtain ⟨_,_,step⟩ := option_bind_some run
  obtain ⟨out,movesRun,eq⟩ := option_bind_some step; cases eq
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  intro r no
  obtain ⟨a,b⟩ := (Port.fold (ds := ds) (vs := vs) (regs := t.regs)
    (out := out) t.deps movesRun nd).1 r no
  exact ⟨a,congrArg t.curView.join b⟩


theorem filled (t : ThreadState) (ds : List Nat) (z : RawVal) :
    Moved t (ds.foldl (fun u d => u.set d z) t) ds := by
  refine ⟨?_,?_,?_,?_,(Port.filled t ds z).2.2⟩
  all_goals
    induction ds generalizing t with
    | nil => first | rfl | exact .refl _
    | cons d ds ih =>
      first
      | exact ih (t.set d z)
      | exact Same.trans (t := t) (u := t.set d z) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (ih (t.set d z))

theorem Moved.thenMove {b : ThreadState} {es fs : List Nat}
    (m : Moved t u ds) (n : Moved u b es) (sub : ∀ d ∈ ds, d ∈ fs) (sub' : ∀ d ∈ es, d ∈ fs) :
    Moved t b fs := by
  refine ⟨m.same.trans n.same,n.cur.trans m.cur,n.acq.trans m.acq,n.rel.trans m.rel,?_⟩
  intro r out
  have a := m.keep r (fun h => out (sub _ h))
  have b := n.keep r (fun h => out (sub' _ h))
  exact ⟨b.1.trans a.1,b.2.trans a.2⟩

theorem finishMove (run : t.moves (slots.take vs.length) vs = some u) (nd : slots.Nodup) :
    Moved t (Port.finish u slots vs.length tag j) (tag.toList ++ slots) := by
  have m := moved run (Port.separate nd).1
  let z := (slots.drop vs.length).foldl (fun u d => u.set d (.word 0)) u
  have n : Moved t z slots := m.thenMove (filled u (slots.drop vs.length) (.word 0))
    (fun _ => List.mem_of_mem_take) (fun _ => List.mem_of_mem_drop)
  cases tag with
  | none => exact n
  | some d =>
    exact n.thenMove (filled z [d] (.word (UInt64.ofNat j)))
      (fun _ h => .tail _ h) (fun _ h => List.mem_append.mpr (.inl h))

end Transfer


namespace Transfer
variable {cs slots vs ds : List Nat} {rest : WorldPerm} {caps : List C} {tag tok : Option Nat}
  {arm : PackArm} {ps : List PoolRef} {pd : PackDecl} {k pv j : Nat} {e : PackEntry}

theorem extendContext (ctx : Context p types env ft g s t a w)
    (log : ConcGhost.Valid p types s env (recordEntry g e)) :
    Context p types env ft (recordEntry g e) s t a w := by
  have act := ctx.act
  have ext := packLogExt_append g.log [e]
  refine ⟨log,ctx.index,ctx.schema,?_,ctx.agree,ctx.views,ctx.collected,ctx.func⟩
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,act.realizes,?_,
    act.resources.mono_log ext (fun _ z => z.mono_log ext),act.linked,act.stack⟩
  intro r v get
  obtain ⟨_,hit,sat,vis⟩ := act.regsSat _ _ get
  exact ⟨_,hit,sat.mono_log ext,vis.mono_log ext⟩

theorem Moved.localStep {h}
    (m : Moved t u ds) (loc : Local p g h t a t x i)
    (fresh : ∀ d ∈ ds, x.vs.size ≤ d) : Local p g h t a u x i := by
  refine loc.move m.same (by rw [m.cur]; exact View.refl _) (by rw [m.acq]; exact View.refl _) ?_
  intro r lt
  have keep := m.keep r (fun h => Nat.not_lt_of_ge (fresh _ h) lt)
  exact ⟨keep.1,by rw [keep.2]; exact View.refl _⟩

theorem Moved.bound (m : Moved t u ds) (ctx : Context p types env ft g s t a w) :
    Bounds s.heap u := by
  have v := ctx.views
  exact ⟨by rw [m.rel,m.cur]; exact v.release,by rw [m.cur,m.acq]; exact v.current,
    by rw [m.acq]; exact v.acquire⟩

end Transfer


namespace Transfer
variable {slots : List Nat} {rest : WorldPerm} {tag tok : Option Nat}
  {ps : List PoolRef} {pd : PackDecl} {k pv j : Nat} {e : PackEntry}

theorem installPack (ctx : Context p types env ft g s t a w)
    (log : ConcGhost.Valid p types s env (recordEntry g e))
    (edit : EditOk a.ctx x) (old : ∀ k c, x.cap k = some c → a.ctx.cap k = some c)
    (caps : Resources p (recordEntry g e) s.heap t.tid t.frameId t.curView a.inst
      (x.liveCaps.map Prod.snd) rest)
    (op : PCM.op e.innerWorld rest = some a.frameWorld)
    (closed : ps.all a.ctx.names.closedPoolRef = true)
    (out : packOut x pd k ps pv tag slots tok false = some y)
    (move : Moved t u (tag.toList ++ slots))
    (image : Port.Packed p (recordEntry g e) s u (Port.withPack a.inst g pv) k ps pv tag slots tok e) :
    Updated p (recordEntry g e) s.heap t a u y (Port.withPack a.inst g pv) a.frameWorld := by
  have start := beginRead (extendContext ctx log) edit
    (fun d c hit => ctx.act.capsClosed _ _ (old d c hit)) caps
  obtain ⟨_,_,run⟩ := option_bind_some out
  obtain ⟨z,fr,run⟩ := option_bind_some run
  obtain ⟨b,tagged,run⟩ := option_bind_some run
  obtain ⟨m,bind,last⟩ := option_bind_some run
  have dense := Port.seq (f := fun _ j => .packSlot k ps pv j false .own)
    (xs := slots.zipIdx) bind
  rw [indexed] at dense
  have fresh : ∀ d ∈ tag.toList ++ slots, z.vs.size ≤ d := by
    cases tag with
    | none =>
      cases tagged
      exact fun _ h => (dense.bounds _ h).1
    | some d =>
      obtain ⟨_,first,eq⟩ := option_bind_some tagged; cases eq
      intro r mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact Nat.le_of_eq (Ctx.bindV_inv first).1.symm
      have lt := (dense.bounds _ mem).1
      rw [Ctx.bindV_size first] at lt
      exact Nat.le_trans (Nat.le_succ _) lt
  have before := move.localStep (start.fresh fr g.log.length) fresh
  rw [← EditOk.names edit] at closed
  have cl := freshSlots (k := k) (dep := false) (po := .own) fr closed rfl
  have tagStep : Local p (recordEntry g e) s.heap t (startAt a x rest) u b
      (Port.withPack a.inst g pv) ∧ b.names = z.names := by
    cases tag with
    | none => cases tagged; exact ⟨before,rfl⟩
    | some d =>
      obtain ⟨_,first,eq⟩ := option_bind_some tagged; cases eq
      obtain ⟨_,get,sat,vis⟩ := image.tagValue d (.head _)
      refine ⟨before.bind first cl get sat vis,?_⟩
      obtain ⟨_,_,eq⟩ := option_bind_some first
      cases eq; rfl
  rw [← tagStep.2] at cl
  have loc := slotBinds (zs := slots.zipIdx) bind tagStep.1 cl (by
    rintro ⟨d,j⟩ mem
    obtain ⟨n,atN⟩ := atMember mem
    rw [List.getElem?_zipIdx,Nat.zero_add] at atN
    cases atD : slots[n]? <;> rw [atD] at atN <;> cases atN
    exact image.values _ _ atD)
  have up := finishRead edit loc
  cases tok with
  | none =>
    cases last
    rw [image.copy rfl] at op
    cases (PCM.op_unit_left rest).symm.trans op
    exact up
  | some d =>
    obtain ⟨_,add,eq⟩ := option_bind_some last; cases eq
    have res := image.token d (.head _)
    rw [move.same.id,move.same.frame] at res
    refine up.bind add True.intro ?_ res op
    rw [slotNames (ds := slots) (k := k) (ps := ps) (pv := pv) (dep := false) (po := .own) bind]
    exact (Bool.and_eq_true_iff.mp cl).1

end Transfer


open Transfer in
private theorem mkPackStepGhost {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit}
    {k ps j pv wits tag slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.mkPack k ps j pv wits tag slots tok vs zs cs) := by
  obtain ⟨i,qs,handles,keeps,ctx,_,ids⟩ := Completion.readyWithHandles sch.ctx ps
  obtain ⟨pd,arm,e,xs,u,mid,rest,⟨m,run,rfl,closed,ok,cons⟩,exec,out,_,_,_,_,_,_,log,_,_,_,caps,
    op,image⟩ := mkPackResolved ctx sch.wf.verified ids edge
  have move := finishMove (tag := tag) (j := j) run (Port.slotsDistinct out).1
  obtain ⟨edit,old⟩ := consumeEdit cons (by
    intro cap mem
    obtain ⟨n,get⟩ := atMember mem
    rw [List.getElem?_map] at get
    cases hit : arm.hiddenCaps[n]? <;> rw [hit] at get <;> cases get
    have pk := (armFacts ok).2.2 _ (List.mem_of_getElem? hit)
    rename_i c'
    cases c' <;> first | exact True.intro | cases pk)
  have update := installPack ctx log edit old caps op closed out move image
  have sch' : Scheduled p types env ft (recordEntry g e) s c t tg next y :=
    ⟨sch.wf,sch.get,sch.ghost,sch.active,extendContext sch.ctx log,sch.frame,sch.cont,sch.verified⟩
  suffices Post p types env (recordEntry g e) s c tg s.heap s.nextAddr
      (Port.finish m slots vs.length tag j) Safe by
    obtain ⟨g',a,ok,done,hit,others,st,sg,ext,pools⟩ := this
    have post : Post p types env g s c tg s.heap s.nextAddr (Port.finish m slots vs.length tag j) Safe :=
      ⟨g',a,ok,done,hit,others,st,sg,packLogExt_trans (packLogExt_append _ [e]) ext,pools⟩
    exact post.quiet sch (exec limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (Safe.flow ..) (pureAccess ..)
  refine reframePost sch' (i := Port.withPack i g pv) (fw := tg.frameWorld)
    ?_ (fun _ => .same) (fun _ _ h => ⟨_,h⟩) move.cur (move.bound ctx)
  refine ⟨update.same,update.cur,update.acq,update.context,update.joins,update.loop,?_,
    update.realizes,update.valsClosed,update.capsClosed,update.values,update.resources,update.stack,
    ScopeStep.trans (y := tg.ctx) (j := i) ⟨fun _ _ => id,.refl _,keeps⟩ update.scope⟩
  intro d v f σ hit
  have hs := update.handles _ _ _ _ hit
  exact ⟨hs.1,hs.2.trans (handles _)⟩

open Transfer in
theorem mkPackStep {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit}
    {k ps j pv wits tag slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    Result p types s c (resumed t next) ft limit (.mkPack k ps j pv wits tag slots tok vs zs cs) :=
  Witness.result sch (mkPackStepGhost sch edge)


/-! Remove the exclusive destination from the world used for the frame rule.
The reclaim keys and pool components remain in the residual world. -/
namespace Transfer
variable {l off n : Nat} {rest : WorldPerm} {q : Perm} {bs : List UInt8}
  {h : ViewHeap} {m : MemMsg} {log : PackLog}

structure Hole (g : ConcGhost) (l off n : Nat) (rest : WorldPerm) : Prop where
  pool : Factor g.poolWorld rest
  sub : Factor rest g.globalWorld
  other : ∀ k, (∀ l o, k ≠ .slot l o) → rest.lookup k = g.globalWorld.lookup k
  empty : ∀ j, off ≤ j → j < off+n → rest.lookup (.slot l j) = .empty
  noAtomic : ∀ j, off ≤ j → j < off+n → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj

theorem hole (sep : g.Separated) (ex : PCM.Exclusive q)
    (ordinary : ∀ d obj, q ≠ .atomic d obj)
    {thread} (split : PCM.op (slotRange l off (off+n) q) thread = some g.threadWorld) :
    ∃ rest, Factor thread rest ∧ Hole g l off n rest := by
  obtain ⟨rest,pool,op⟩ := PCM.op_assoc_right split sep.total
  have inside (j) (lo : off ≤ j) (hi : j < off+n) :
      rest.lookup (.slot l j) = .empty ∧ g.globalWorld.lookup (.slot l j) = q := by
    have atJ := SortedFinMap.op_lookup op (.slot l j)
    rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left (And.intro lo hi)] at atJ
    have empty := ex _ _ atJ
    rw [empty,PCM.op_unit_right] at atJ
    exact ⟨empty,(Option.some.inj atJ).symm⟩
  refine ⟨rest,⟨_,pool⟩,⟨_,(PCM.op_comm ..).trans pool⟩,⟨_,(PCM.op_comm ..).trans op⟩,?_,
    fun j a b => (inside j a b).1,fun j a b d obj h => ordinary d obj ((inside j a b).2.symm.trans h)⟩
  intro k ne
  have atK := SortedFinMap.op_lookup op k
  have zero : (slotRange l off (off+n) q).lookup k = .empty := by
    exact WorldPerm.lookup_slotRange_ne (fun _ _ _ => ne _ _)
  rw [zero,Perm.op_empty_left] at atK
  exact Option.some.inj atK

theorem Hole.slot (f : Hole g l off n rest) (fac : Factor w rest) (k j)
    (rd : (w.lookup (.slot k j)).isReadable = true ∨ w.lookup (.slot k j) = .uninit) :
    Outside l off n k j := by
  rintro ⟨rfl,lo,hi⟩
  obtain ⟨_,sum⟩ := fac
  have lk := SortedFinMap.op_lookup sum (.slot l j)
  rw [f.empty _ lo hi] at lk
  rw [permEmpty lk] at rd
  rcases rd with h|h <;> cases h

theorem Hole.world (f : Hole g l off n rest) (ok : ConcGhost.Valid p types s env g) {pid pe}
    (get : g.pools.find? pid = some pe) (mem : w ∈ pe.worlds) : Factor w rest := by
  obtain ⟨_,_,op,_⟩ := ConcStateWf.pool_disjoint_world ok get mem
  exact Factor.trans ⟨_,op⟩ f.pool

theorem Hole.subset (f : Hole g l off n rest) (ok : ConcGhost.Valid p types s env g)
    {pid pe sync inner} {elems : List RoOwnedElem}
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (sub : ∀ e ∈ elems, e ∈ pe.roOwned)
    (disj : elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo))
    (prod : worldProduct (elems.map RoOwnedElem.world) = some inner) : Factor inner rest := by
  have entry := (ok.heap g.log (packLogExt_refl _) ok.history).loans.entries _ _ get
  rw [mode] at entry
  have nd : elems.Pairwise (fun a b => a ≠ b) := by
    clear prod
    induction elems with
    | nil => exact .nil
    | cons a xs ih =>
      cases disj with
      | cons sep tail =>
        refine .cons (fun b m eq => ?_) (ih (fun _ m => sub _ (.tail _ m)) tail)
        subst b
        have lt := (entry.2.2.2.1 a (sub a (.head _))).1
        exact (sep a m).elim (Nat.not_le_of_lt lt) (Nat.not_le_of_lt lt)
  obtain ⟨pw,r1,hpw,hr1⟩ :=
    (ConcStateWf.flatMap_worlds_factor)
      ((SortedMap.find?_eq_some_iff_mem ..).mp get) ok.separated.pools
  rw [PoolEntry.worlds,mode,worldProduct] at hpw
  obtain ⟨_,hall,outer⟩ := option_bind_some hpw
  obtain ⟨_,_,prod',op⟩ := ConcStateWf.worldProduct_subset_exists RoOwnedElem.world nd sub hall
  cases prod'.symm.trans prod
  exact Factor.trans ⟨_,op⟩ (Factor.trans ⟨_,(PCM.op_comm ..).trans outer⟩ (Factor.trans ⟨_,hr1⟩ f.pool))

end Transfer


namespace Transfer
variable {l off n : Nat} {rest : WorldPerm} {bs : List UInt8}
  {h : ViewHeap} {m : MemMsg} {log : PackLog}

theorem outTime (wr : Ordinary ww s t r l off bs h m) {j i}
    (safe : Outside l off bs.length j i) : h.maxTs j i = s.heap.maxTs j i := by
  have max : h.maxView = s.heap.maxView.join m.stamp := by rw [ViewHeap.maxView,wr.hist]; rfl
  rw [ViewHeap.maxTs,max,View.get_join,MemMsg.stamp,wr.loc,wr.offset,wr.payload,
    View.get_range_out,Nat.max_eq_left (Nat.zero_le _)]
  · rfl
  intro k lo hi eq
  cases eq; exact safe ⟨rfl,lo,hi⟩

theorem readable {total : WorldPerm} {key} (fac : Factor w total)
    (rd : (w.lookup key).isReadable = true) : (total.lookup key).isReadable = true := by
  obtain ⟨_,op⟩ := fac
  have atK := SortedFinMap.op_lookup op key
  cases eq : w.lookup key <;> rw [eq] at rd atK <;> try cases rd
  · obtain ⟨_,hit⟩ := perm_op_share_left atK; rw [hit]; rfl
  · rw [perm_op_imm_left atK]; rfl

theorem Hole.frame (f : Hole g l off bs.length rest)
    (ctx : Context p types env ft g s t a w) (wr : Ordinary p.wordWidth s t r l off bs h m) :
    PoolFrame p (cut g rest) s.heap h (Outside l off bs.length) := by
  have ok := ctx.valid
  have tab := ctx.heap.loans
  have ch := writeChanges wr.write
  have rwF : ∀ pid pe, g.pools.find? pid = some pe → pe.mode = .rw → Factor pe.rwBytes rest := by
    intro pid pe get mode
    exact f.world ok get (by rw [PoolEntry.worlds,mode]; exact .head _)
  refine ⟨⟨ch.geometry,wr.consistent,fun _ _ => outTime wr,
    SoundnessEffect.Changes.read ch ctx.heap.consistent.geometry,
    fun _ _ _ _ => SoundnessEffect.Changes.defined ch,?_,fun _ fac => f.slot fac,?_,?_,
    fun _ _ _ get mode _ sub disj _ prod => f.subset ok get mode sub disj prod,
    fun k _ decl => ⟨env,ctx.index,Static.layout_of_get ctx.index ctx.schema
      ((index_layouts ctx.index k).trans decl)⟩⟩,rwF,?_,fun _ _ get _ mem => f.world ok get mem,?_⟩
  · intro j b get st i eq
    rw [← eq.1] at get
    have write := wr.write
    rw [RawHeap.writeBytes,get] at write
    dsimp only at write
    split at write
    · rename_i good; cases st.symm.trans good.2.1
    cases write
  · intro x fac pid pe get mode k j perm
    have tickets := tab.tickets _ _ get
    rw [PoolEntry.Tickets,mode] at tickets
    have entry := tickets.2 k j
    rw [SoundnessEffect.factor_ticket (fac.trans f.sub) perm] at entry
    split at entry
    · cases entry
    rename_i ne
    obtain ⟨_,_,_,full⟩ := tickets.1 _ ne
    exact f.slot (rwF _ _ get mode) _ _ (.inl (by rw [full]; rfl))
  · intro x fac pid pe sync get mode k j perm
    have tickets := tab.tickets _ _ get
    rw [PoolEntry.Tickets,mode] at tickets
    have rd := readable (fac.trans f.sub) perm
    rw [tickets.2 k j] at rd
    have mem : pe.roOuter ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
    exact f.slot (f.world ok get mem) _ _ (.inl rd)
  · intro pid pe get mode alive d mem k lo hi
    have entry := tab.entries _ _ get
    rw [mode] at entry
    have slot := (entry.2.2.2 alive d mem).covered k lo hi
    exact f.slot (rwF _ _ get mode) _ _ (.inl (by rw [slot]; rfl))
  intro pid w frozen
  obtain ⟨q,pe,_,total,rest,_,get,_,_,prod,j⟩ := frozen
  obtain ⟨_,_,prod',op⟩ := (ConcStateWf.flatMap_worlds_factor)
    ((SortedMap.find?_eq_some_iff_mem ..).mp get) ok.separated.pools
  cases prod'.symm.trans prod
  exact Factor.trans ⟨rest,j⟩ (Factor.trans ⟨_,op⟩ f.pool)

end Transfer


namespace Transfer
variable {l off : Nat} {rest : WorldPerm} {bs : List UInt8}
  {h : ViewHeap} {m : MemMsg} {log : PackLog}

theorem increases (wr : Ordinary ww s t r l off bs h m) : s.heap.maxView.le h.maxView := by
  unfold ViewHeap.maxView
  rw [wr.hist]; exact View.left _ _

theorem Hole.atoms (f : Hole g l off bs.length rest)
    (fr : PoolFrame p (cut g rest) s.heap h (Outside l off bs.length))
    (wr : Ordinary p.wordWidth s t r l off bs h m) (heap : ConcHeapSat p s log g.pools g.atoms g.globalWorld) :
    AtomicTableWf p h log g.pools g.atoms := by
  have old := heap.atomic
  have sub (x) (hx : x ∈ h.msgs) (atom : x.isAtomic = true) : x ∈ s.heap.msgs := by
    rw [wr.hist] at hx
    rcases List.mem_cons.mp hx with rfl|mem
    · cases wr.kind.symm.trans atom
    exact mem
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx a
    rw [wr.phases]; exact old.generation _ (sub x hx a) a
  · rw [wr.phases]; exact old.activeGen
  · rw [wr.phases]; exact old.active
  · rw [wr.phases]; exact old.objects
  · intro j a ga
    have look := (old.objects _ _ ga).2.2.2
    have safe : Clear (Outside l off bs.length) a.loc a.phase.off (a.phase.off + a.phase.width) := by
      intro i lo hi bad
      obtain ⟨d,slot⟩ := heap.atomicSlots _ _ _ (SoundnessEffect.active_byte look lo hi)
      rw [← bad.1] at slot
      exact f.noAtomic _ bad.2.1 bad.2.2 d _ slot
    obtain ⟨x,mem,obj,ts,read⟩ := old.latest j a ga
    refine ⟨x,by rw [wr.hist]; exact .tail _ mem,obj,?_,(fr.read _ _ _ safe).trans read⟩
    exact ts.trans (SoundnessEffect.range_congr (fun _ lo hi => (outTime wr (safe _ lo hi)).symm))
  · intro j a ga x hx atom kid
    exact old.shape j a ga x (sub x hx atom) atom kid
  intro j a ga x hx ok
  obtain ⟨size,v,valid⟩ := old.messages j a ga x (sub x hx (Bool.and_eq_true_iff.mp ok).1) ok
  exact ⟨size,View.trans v (increases wr),fr.encoding (writeChanges wr.write) valid⟩

private theorem erased {orig : FieldOriginMap} {key val n}
    (hit : (orig.eraseRange l off n).find? key = some val) : orig.find? key = some val := by
  induction n with
  | zero => exact hit
  | succ n ih =>
    change ((orig.eraseRange l off n).erase (l,off+n)).find? key = some val at hit
    by_cases same : key = (l,off+n)
    · rw [same,SortedMap.find?_erase_same] at hit; cases hit
    rw [SortedMap.find?_erase_ne _ same] at hit
    exact ih hit

theorem Hole.heap (f : Hole g l off bs.length rest)
    (fr : PoolFrame p (cut g rest) s.heap h (Outside l off bs.length))
    (wr : Ordinary p.wordWidth s t r l off bs h m) (old : ConcHeapSat p s log g.pools g.atoms g.globalWorld) :
    ConcHeapSat p {s with heap := h} log g.pools g.atoms g.globalWorld := by
  have ch := writeChanges wr.write
  have le := increases wr
  have eq := f.other
  have loans := fr.loans le ch.1 old.heap.statics (rekeyLoans eq old.loans)
  refine ⟨old.toFreshKeys,wr.consistent,?_,old.history,ch.heap old.heap wr.consistent.geometry,
    rekeyLoans (fun k ne => (eq k ne).symm) loans,f.atoms fr wr old,?_,old.positive,?_,?_,?_,?_,?_,old.featSound⟩
  · change CodeAddrsOk p h.raw.codeAddrs
    rw [ch.2.1]; exact old.code
  · intro j k ph get
    change h.phases.active.find? (j,k) = some ph at get
    rw [wr.phases] at get; exact old.atomicSlots _ _ _ get
  · change Conc.highWater h.raw 0 ≤ s.nextAddr
    rw [SoundnessEffect.Changes.water ch]; exact old.water
  · exact View.trans (wr.fence.symm ▸ old.fence) le
  · exact View.trans (wr.sc.symm ▸ old.sc) le
  · intro key v get
    change h.sliceInit.find? key = some v at get
    rw [wr.init] at get
    exact View.trans (old.sliceInitBound _ _ get) le
  intro key v get
  change h.fieldOrigins.find? key = some v at get
  rw [wr.origins] at get
  exact View.trans (old.fieldOriginsBound _ _ (erased get)) le

end Transfer


namespace Transfer
variable {tg b : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l off n : Nat}
  {q : Perm} {bs : List UInt8} {h : ViewHeap} {m : MemMsg} {log : PackLog}
  {rest rem tw gw : WorldPerm} {P : Loc → Nat → Prop}

theorem enclose {spent} {Q : WorldPerm → Prop}
    (sch : Scheduled p types env ft g s c t tg next y)
    (op : PCM.op spent rem = some tg.frameWorld)
    (cover : ∀ tail, PCM.op spent tail = some g.threadWorld →
      ∃ rest, Factor tail rest ∧ Q rest) :
    ∃ rest, Protected g c.tid tg rem rest ∧ Q rest := by
  have ok := sch.ctx.valid
  obtain ⟨_,hit,_,_,th,_⟩ := SoundnessEffect.at_thread ok sch.get (packLogExt_refl _)
  rw [sch.ghost] at hit; cases hit
  have body := th.body
  rw [ThreadBodyWf,sch.active] at body
  have prod := body.2.2.2.2.2.2
  rw [worldProduct] at prod
  obtain ⟨stack,sp,fr⟩ := option_bind_some prod
  obtain ⟨peers,joined,other,_⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp sch.ghost) ok.separated.threads
  obtain ⟨r1,a1,b1⟩ := PCM.op_assoc_right op fr
  obtain ⟨r2,a2,b2⟩ := PCM.op_assoc_right b1 joined
  obtain ⟨rest,fac,f⟩ := cover r2 b2
  obtain ⟨active,peer⟩ := fac.parts a2
  obtain ⟨localPart,saved⟩ := active.parts a1
  refine ⟨rest,⟨localPart,?_,?_⟩,f⟩
  · intro a h
    exact SoundnessEffect.Factor.frame saved sp (mem_map_of_mem (fun a : FrameGhost => a.frameWorld) h)
  intro k ag ne get
  exact (other k ag ne ((SortedMap.find?_eq_some_iff_mem ..).mp get)).trans peer

theorem protect (sch : Scheduled p types env ft g s c t tg next y)
    (ex : PCM.Exclusive q) (kind : ∀ d obj, q ≠ .atomic d obj)
    (op : PCM.op (slotRange l off (off+n) q) rem = some tg.frameWorld) :
    ∃ rest, Protected g c.tid tg rem rest ∧ Hole g l off n rest := by
  exact enclose sch op (fun _ sum => hole sch.ctx.valid.separated ex kind sum)

end Transfer


namespace Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l off n : Nat}
  {bs : List UInt8} {h : ViewHeap} {m : MemMsg} {rem rest fw inner : WorldPerm}
  {op : MemOp} {v : View} {et : ElemTy Nat}

theorem grown (t : ThreadState) (v : View) : Growth t (t.advance v) := by
  refine ⟨View.left _ _,View.left _ _,fun j => ?_⟩
  change (t.deps.get j).le ((t.deps.grow (View.left _ v)).get j)
  rw [RegDep.get_grow]; exact View.refl _

theorem writtenBytes (wr : Ordinary ww s t r l off bs h m)
    (old : BytesVisible s.heap w t.curView) :
    BytesVisible h w (t.wrote m.stamp).curView := by
  let v := (t.wrote m.stamp).curView
  intro k j rd
  have seen : h.maxTs k j ≤ v.get (k,j) := by
    by_cases inside : l = k ∧ off ≤ j ∧ j < off+bs.length
    · obtain ⟨rfl,lo,hi⟩ := inside
      have le : m.stamp.le v := View.right _ _
      exact Nat.le_trans (wr.caught.caught _ lo hi) (le _)
    rw [outTime wr inside]
    exact Nat.le_trans (old _ _ rd).1 ((View.left _ _) _)
  refine ⟨seen,ViewHeap.readBytesAtView_of_caughtUp wr.consistent ?_⟩
  intro i lo hi
  cases Nat.le_antisymm (Nat.lt_succ_iff.mp hi) lo
  exact seen

private theorem finishWrite {D}
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},u,.ordStore l off n m.ts))
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m) (len : bs.length = n)
    (flow : Flow s (.ordStore l off n m.ts) D)
    (access : AccessDelta s g c ⟨c.tid,.ordStore l off n m.ts⟩)
    (post : Post p types env g s c tg h s.nextAddr u D) :
    Witness p types env g s c (resumed t next) ft limit op := by
  refine post.finish sch run (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) flow access ?_
  intro g' log
  refine ⟨?_,Nat.le_refl _,log,wr.consistent.ordered,.inr (.inr (.inr (.inl
    ⟨m,?_,wr.hist,wr.kind,wr.loc,wr.offset,(congrArg List.length wr.payload).trans len⟩)))⟩
  · change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    have write := wr.write
    unfold RawHeap.writeBytes at write
    split at write
    · cases write
    split at write
    · have eq := congrArg RawHeap.nextLoc (Option.some.inj write)
      exact Nat.le_of_eq eq
    cases write
  change s.heap.raw.writeBytes m.loc m.off m.bytes = some h.raw
  rw [wr.loc,wr.offset,wr.payload]
  exact wr.write

private theorem cellAccess {q ts}
    (sch : Scheduled p types env ft g s c t tg next y)
    (pos : 0 < n) (kind : q = Perm.share .one ∨ q = .uninit)
    (fac : Factor (slotRange l off (off+n) q) tg.frameWorld) :
    AccessDelta s g c ⟨c.tid,.ordStore l off n ts⟩ := by
  refine ⟨by intros; contradiction,?_,by intros; contradiction,?_,
    (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
  case refine_2 =>
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  intro _ _ _ _ eq
  cases eq
  have ex : PCM.Exclusive q := by
    rcases kind with rfl | rfl
    · exact Perm.exclusive_share_one
    exact Perm.exclusive_uninit
  have held := heldSlots (fac.trans sch.frame) ex
  have glob := heldSlots (fac.trans (frameFactor sch)) ex off (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)
  obtain ⟨_,get,_⟩ := sch.ctx.heap.heap.slots l off (by
    rw [glob]; rcases kind with rfl | rfl <;> intro bad <;> cases bad)
  refine ⟨pos,below sch.ctx.heap.heap.geometry get,t,tg,t.curView,sch.get,sch.ghost,.inl rfl,⟨?_⟩,?_⟩
  · intro j low high
    apply sch.ctx.views.readable.toWorldVisible l j
    rw [held j low high]
    rcases kind with rfl | rfl
    · exact .inl rfl
    exact .inr rfl
  intro j low high
  rw [held j low high]
  exact kind.imp_right Or.inl

private theorem commitWriteExact (sch : Scheduled p types env ft g s c t tg next y)
    (pr : Protected g c.tid tg rem rest) (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (edit : EditOk tg.ctx y) (closed : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (res : Resources p g h t.tid t.frameId (t.curView.join m.stamp)
      tg.inst (y.liveCaps.map Prod.snd) fw) :
    Installed p types env g s c tg h s.nextAddr
      ((resumed t next).wrote m.stamp) Safe y tg.inst fw := by
  have ctx := sch.ctx
  have fr := hole.frame ctx wr
  have grow := grown (resumed t next) m.stamp
  refine commitFrameExact (i := tg.inst) sch ?_ safe fits
    (bounds ctx wr) pr fr (increases wr) ?_
    (fun log le hist => hole.heap fr wr (ctx.valid.heap log le hist))
    (writtenBytes wr ctx.views.readable)
  · refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,grow.cur,grow.acq,
      edit.wf ctx.act.context,edit.joins,edit.loop,fun _ _ _ _ hit => ⟨edit.old _ _ hit id,rfl⟩,
      ctx.act.realizes,?_,?_,?_,res,edit.stack ctx.act.stack,.same edit.vs edit.names⟩
    · rw [edit.names]; unfold Ctx.val; rw [edit.vs]; exact ctx.act.valsClosed
    · rw [edit.names]; exact closed
    unfold Ctx.val
    rw [edit.vs]
    intro j v hit
    obtain ⟨z,get,sat,vis⟩ := ctx.act.regsSat _ _ hit
    exact ⟨_,get,fr.value sat,(fr.visible vis).mono grow.cur (grow.eff _)⟩
  intro x mem atom
  rw [wr.hist] at mem
  exact (List.mem_cons.mp mem).resolve_left (fun eq => by subst x; cases wr.kind.symm.trans atom)

private theorem commitWritePost (sch : Scheduled p types env ft g s c t tg next y)
    (pr : Protected g c.tid tg rem rest) (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (edit : EditOk tg.ctx y) (closed : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (res : Resources p g h t.tid t.frameId (t.curView.join m.stamp)
      tg.inst (y.liveCaps.map Prod.snd) fw) :
    Post p types env g s c tg h s.nextAddr ((resumed t next).wrote m.stamp) Safe :=
  (commitWriteExact sch pr hole wr safe fits edit closed res).post

theorem commitWrite {ev} (sch : Scheduled p types env ft g s c t tg next y)
    (pr : Protected g c.tid tg rem rest) (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},(resumed t next).wrote m.stamp,ev))
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (edit : EditOk tg.ctx y) (closed : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (res : Resources p g h t.tid t.frameId (t.curView.join m.stamp)
      tg.inst (y.liveCaps.map Prod.snd) fw) : Result p types s c (resumed t next) ft limit op :=
  Post.result (commitWritePost sch pr hole wr safe fits edit closed res) sch run

theorem Written.cell (post : Written p g s t h l off et inner)
    (fr : PoolFrame p (cut g rest) s.heap h (Outside l off n))
    (fac : Factor inner rest) (le : t.curView.le v) (exact : Bool) :
    Element p g h t.tid t.frameId v exact l off et inner := by
  apply post g.pools _ v _ _ exact le
  intro e pd arm _ sat own caps
  exact ⟨fr.entry sat,(fr.owned own).mono le,(fr.caps caps fac).map_R le (fun _ z => z.mono le)⟩

end Transfer


open Transfer in
private theorem storeCellGhost {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit one cap ts feat vs}
    {ty cell lo hi l off n h m bs et}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (atR : Site p ft g s (resumed t next) tg.toActivation r ty (.cell cell) lo hi l off n)
    (cp : ty.isCopy p.schema p.packs = true)
    (get : tg.ctx.cap cap = some (.mem ty cell lo hi full))
    (resolve : resolveElem tg.inst.poolId ty = some et)
    (run : Conc.memory p ft limit c s (resumed t next) (.store r one cap ts feat vs) =
      some ({s with heap := h},(resumed t next).wrote m.stamp,.ordStore l off n m.ts))
    (len : bs.length = n) (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (post : Written p g s (resumed t next) h l off et .empty) :
    Witness p types env g s c (resumed t next) ft limit (.store r one cap ts feat vs) := by
  subst n
  obtain ⟨cs,perm⟩ := removeOne (Ctx.mem_liveCaps.mpr get)
  cases CapListVis_perm (projectCaps perm) sch.ctx.act.resources with
  | cons hd tail op =>
    cases hd with
    | flat _ bad => cases bad
    | own _ lin => cases lin.symm.trans cp
    | copy sp _ rd _ =>
      cases Option.some.inj (sp.1.symm.trans (atR.cell _ rfl))
      cases Option.some.inj (sp.2.1.symm.trans resolve)
      cases Option.some.inj (rd.symm.trans (fullRead _ _ _ atR.pos))
      obtain ⟨other,pr,hole⟩ := protect sch Perm.exclusive_share_one (fun _ _ h => nomatch h) op
      have fr := hole.frame sch.ctx wr
      refine finishWrite sch run wr rfl (Safe.flow ..)
        (cellAccess sch atR.pos (.inl rfl) ⟨_,op⟩) ?_
      refine commitWritePost sch pr hole wr (fw := tg.frameWorld) (fun _ => .same) (PCM.fpu_refl _)
        ⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩ sch.ctx.act.capsClosed ?_
      apply CapListVis_perm (projectCaps perm.symm)
      rw [List.map_cons]
      have le : t.curView.le (t.curView.join m.stamp) := View.left _ _
      have els := singleRange ((resolvedSize sp.2.1 p.schema).trans atR.size) atR.pos
        (post.cell fr ⟨_,PCM.op_unit_left _⟩ le false)
      exact .cons (.copy (fr.span sp) cp (fullRead _ _ _ atR.pos) els)
        ((fr.caps tail pr.localPart).map_R le (fun _ z => z.mono le)) op

open Transfer in
theorem storeCell {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit one cap ts feat vs}
    {ty cell lo hi l off n h m bs et}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (atR : Site p ft g s (resumed t next) tg.toActivation r ty (.cell cell) lo hi l off n)
    (cp : ty.isCopy p.schema p.packs = true)
    (get : tg.ctx.cap cap = some (.mem ty cell lo hi full))
    (resolve : resolveElem tg.inst.poolId ty = some et)
    (run : Conc.memory p ft limit c s (resumed t next) (.store r one cap ts feat vs) =
      some ({s with heap := h},(resumed t next).wrote m.stamp,.ordStore l off n m.ts))
    (len : bs.length = n) (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (post : Written p g s (resumed t next) h l off et .empty) :
    Result p types s c (resumed t next) ft limit (.store r one cap ts feat vs) :=
  Witness.result sch (storeCellGhost sch atR cp get resolve run len wr post)


open Transfer in
private theorem putTagStepGhost {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit k arm one src dst}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.putTag k arm r one src dst) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.putTag k arm r one src dst) := by
  have ctx := sch.ctx
  obtain ⟨h,u,ev,cl,l,start,off,n,cap,old,new,rest,z,run,tag,_,_,live,res,_,tail,op,
    ⟨cell,lo,hi,tk,rfl,bind⟩,rfl,rfl⟩ := putTag ctx (frameFactor sch) edge
  have wf := Ctx.take_wf ctx.act.context tk
  have edit := (EditOk.take tk True.intro).trans (EditOk.bind wf bind True.intro)
  have closed : ∀ j v, y.cap j = some v → v.closedIn tg.ctx.names = true := by
    intro j v hit
    rcases from_bind wf bind hit with rfl|prior
    · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
      exact cl
    exact ctx.act.capsClosed _ _ (takeOld tk prior)
  rcases tag with ⟨rfl,_,_,rfl,rfl,rfl⟩ | ⟨pos,_,m,wr,rfl,rfl⟩
  · have all : Resources p g s.heap t.tid t.frameId t.curView tg.inst
        (y.liveCaps.map Prod.snd) tg.frameWorld := by
      rw [live,List.map_cons]
      exact .cons res tail op
    have keep := reframePost sch (finishRead edit (beginRead ctx edit closed all))
      (fun _ => .same) (PCM.fpu_refl _) rfl ⟨ctx.views.release,ctx.views.current,ctx.views.acquire⟩
    refine keep.quiet sch (run limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (Safe.flow ..)
        ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,?_,
          (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  have ne : ¬ (n == 0) = true := fun eq => Nat.ne_of_gt pos (Nat.beq_eq.mp eq)
  rw [ite_eq_right ne] at res op
  have len := encodeBytesNat_length n arm
  rw [← len] at op
  obtain ⟨_,pr,hole⟩ := protect sch Perm.exclusive_uninit (fun _ _ h => nomatch h) op
  have fr := hole.frame ctx wr
  rw [len] at op
  obtain ⟨fw,sum,fpu⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _) op
  have safe : Safe tg.frameWorld fw := Safe.frame (safe_range (fun _ => .init)) op sum
  refine finishWrite sch (run limit c) wr len (Safe.flow ..)
    (cellAccess sch pos (.inr rfl) ⟨_,op⟩) ?_
  refine commitWritePost sch pr hole wr safe fpu edit closed ?_
  rw [live,List.map_cons]
  exact .cons res ((fr.caps tail pr.localPart).map_R (View.left _ _)
    (fun _ z => z.mono (View.left _ _))) sum

open Transfer in
theorem putTagStep {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit k arm one src dst}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.putTag k arm r one src dst) = some y) :
    Result p types s c (resumed t next) ft limit (.putTag k arm r one src dst) :=
  Witness.result sch (putTagStepGhost sch edge)


/-! Representation agreement is a property of the collected register table.
It is needed for writing arbitrary inputs, even when the old bytes are absent. -/
namespace Rows
open Transfer
variable {v : V} {vs : List V} {ds : List Nat} {cs : List C} {cap : C}
  {j k : Nat} {z : Ctx} {Γ : NomScope} {q : NomQuant}

def Good (env : Env) : V → Prop
  | .ptr ty .. => Canonical env ty
  | _ => True

def Valid (env : Env) (x : Ctx) := ∀ r v, x.val r = some v → Good env v
def Values (env : Env) (vs : List V) := ∀ v ∈ vs, Good env v
def Ports (env : Env) (vs : ValPorts) := ∀ z ∈ vs, Good env z.2

theorem Valid.ptr (good : Valid env x) : PtrRows env x := fun _ _ _ _ _ h => good _ _ h

theorem elem {P} {u : ElemTy P} (f : P → PoolRef) (ok : validElem env u = true) :
    Canonical env (u.mapPool f) := by
  cases u with
  | bits | data => trivial
  | pack k ps rs =>
    rw [validElem] at ok
    cases get : env.packIndex.get k <;> rw [get] at ok <;> try contradiction
    rename_i pd
    rw [Option.any_some] at ok
    obtain ⟨_,row⟩ := Bool.and_eq_true_iff.mp ok
    cases get : env.reps.get k <;> rw [get] at row <;> try contradiction
    exact ⟨_,get,of_decide_eq_true row⟩

theorem canonical {u : E} (ok : validElem env u = true) : Canonical env u := by
  have eq := elem id ok
  cases u <;> exact eq

theorem valid (ok : validV env Γ v = true) : Good env v := by
  cases v <;> try exact True.intro
  exact canonical (Bool.and_eq_true_iff.mp ok).2

theorem substVal (σ : CallSubst) (ok : Good env v) : Good env (σ.substVal v) := by
  cases v <;> try exact True.intro
  rename_i ty _ _ _
  cases ty <;> exact ok

theorem remap {P} (f g : P → PoolRef) (v : ValTy P)
    (ok : Good env (v.mapPool f)) : Good env (v.mapPool g) := by
  cases v <;> try exact True.intro
  rename_i ty _ _ _
  cases ty <;> exact ok

theorem Valid.eq (good : Valid env x) (eq : y.vs = x.vs) : Valid env y := by
  unfold Valid Ctx.val; rw [eq]; exact good

theorem Valid.bind (good : Valid env x) (run : x.bindV j v = some y)
    (val : Good env v) : Valid env y := by
  intro r t hit
  by_cases same : r = j
  · subst r; cases (Ctx.bindV_val_same run).symm.trans hit; exact val
  exact good _ _ ((Ctx.bindV_val_ne run same).symm.trans hit)

theorem Valid.bindCap (good : Valid env x) (run : x.bindC j cap = some y) : Valid env y :=
  good.eq (Ctx.bindC_inv run).2.2.1

theorem Valid.take (good : Valid env x) (run : x.take j = some (cap,y)) : Valid env y :=
  good.eq (Ctx.take_preserves_vs run)

theorem Valid.use (good : Valid env x) (run : x.useC j cap = some y) : Valid env y :=
  good.take (Ctx.useC_iff.mp run)

theorem Valid.fresh (good : Valid env x) (run : x.fresh q = some y) : Valid env y := by
  obtain ⟨_,_,eq⟩ := Ctx.fresh_inv run
  have same := congrArg Ctx.vs eq
  exact good.eq same

theorem Valid.caps (good : Valid env x) (run : x.bindCs ds cs = some y) : Valid env y :=
  good.eq (bindCsVals run)

theorem fold {α : Type} {xs : List α} {f : Ctx → α → Option Ctx}
    (good : Valid env x) (run : xs.foldlM f x = some y)
    (step : ∀ a ∈ xs, ∀ b c, Valid env b → f b a = some c → Valid env c) : Valid env y := by
  induction xs generalizing x with
  | nil => cases run; exact good
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b,h,t⟩ := option_bind_some run
    exact ih (step a (.head _) _ _ good h) t (fun z m => step z (.tail _ m))

theorem Valid.consume (good : Valid env x) (run : x.consume ds cs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact fold good run (fun a _ _ _ g h => g.use h)

theorem Valid.binds (good : Valid env x) (run : x.bindVs ds vs = some y)
    (ok : Values env vs) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  apply fold good run
  intro a m b c g h
  exact g.bind h (ok _ (List.of_mem_zip m).2)

theorem Valid.ports {vs cs tc tp}
    (good : Valid env x) (run : bindPorts env x vs cs q tc tp = some y) : Valid env y := by
  obtain ⟨b,fresh,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have vals := allTrue.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
  apply fold _ rest (fun a _ _ _ g h => g.bindCap h)
  refine fold ?_ bind (fun a m _ _ g h => g.bind h (valid (vals a m)))
  exact good.fresh (y := b) fresh

end Rows


namespace Rows
open Transfer
variable {vs zs : List V} {ds slots : List Nat} {cs : List C} {tag tok : Option Nat}
  {k pv : Nat} {ps : List PoolRef} {deps : List Bool} {po : PackOwner PoolRef}
  {pd : PackDecl} {arm : PackArm} {q : NomQuant} {dep : Bool} {ty : E}

theorem mapAt {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {v}
    (run : xs.mapM f = some ys) (m : v ∈ ys) : ∃ a ∈ xs, f a = some v := by
  obtain ⟨j,atV⟩ := atMember m
  have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
  rw [(mapM_inv run).1] at lt
  have get := List.getElem?_eq_getElem lt
  obtain ⟨_,atV',ok⟩ := (mapM_inv run).2 _ _ get
  cases atV'.symm.trans atV
  exact ⟨_,List.mem_of_getElem? get,ok⟩

theorem Valid.packIn (good : Valid env x)
    (run : Verify.packIn x pd k ps pv tag slots tok = some (deps,po,y)) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag k ps pv o)))
        Opening.slotDeps x k ps pv slots o >>= Opening.afterSlots x pd k ps pv tok o)
          = some (deps,po,y)) : Valid env y := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      exact fold good bind (fun _ _ _ _ g h => g.use h)
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact good
  cases tag with
  | some d =>
    dsimp only at run
    cases get : x.val d <;> rw [get] at run <;> try cases run
    rename_i v
    cases v <;> try cases run
    rename_i _ _ _ o
    cases o with
    | own => exact later .own run
    | ro r => cases tok <;> exact later (.ro r) run
  | none =>
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some d =>
        dsimp only at run
        cases get : x.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : x.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run

theorem Valid.packOut (good : Valid env x)
    (run : Verify.packOut x pd k ps pv tag slots tok dep po = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,tagged,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have b := fold (good.fresh fr) tagged (fun _ _ _ _ g h => g.bind h True.intro)
  have c := fold b bind (fun _ _ _ _ g h => g.bind h True.intro)
  exact fold c rest (fun _ _ _ _ g h => g.bindCap h)

theorem Valid.out {pk} (good : Valid env x)
    (run : dataOut env x ty ds pk dep po = some y) : Valid env y := by
  cases ty <;> cases pk <;> try contradiction
  · exact good.binds run (by intro v m; cases List.mem_singleton.mp m; exact True.intro)
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact good.packOut run

theorem Valid.input (good : Valid env x) (run : dataIn env x ty ds tok = some y) : Valid env y := by
  cases ty with
  | data => cases run
  | bits =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  | pack =>
    cases ds <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,inp,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good.packIn inp

theorem Valid.access {one cap ts feat dst write} (good : Valid env x)
    (run : Verify.access env x r one cap ts feat dst write = some (ty,dep,po,y)) :
    Valid env y := by
  obtain ⟨⟨_,o,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  · obtain ⟨c,hc,run⟩ := option_bind_some run
    clear hc
    cases c <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  · dsimp only at run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact good
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
  exact (good.use use).bindCap bind

end Rows


namespace Rows
open Transfer
variable {vs zs : List V} {cs : List C} {k pv : Nat} {ps : List PoolRef}
  {deps : List Bool} {po : PackOwner PoolRef} {pd : PackDecl} {arm : PackArm} {q : NomQuant}

theorem dep {d v z} (ok : Good env v) (run : depVal d v = some z) : Good env z := by
  cases v <;> try (cases run; exact ok)
  case ptr =>
    rename_i _ o _ _
    cases o <;> cases run <;> exact ok
  all_goals cases d <;> cases run <;> exact True.intro

theorem roValue {v : ValTy PackPool} {t pool i n}
    (ok : Good env (v.mapPool (armRef n)))
    (run : Ro.value env pool ps arm q deps (v,i) = some t) : Good env t := by
  have mapped {ty et} (h : Canonical env (ty.mapPool (armRef n)))
      (m : elemMapPoolM (Ro.exact ps) ty = some et) : Canonical env et := by
    cases ty with
    | bits => cases m; exact True.intro
    | data | pack => obtain ⟨_,_,eq⟩ := option_bind_some m; cases eq; exact h
  cases v <;> try (cases run <;> exact True.intro)
  case ptr =>
    rename_i _ o _ _
    cases o with
    | cell =>
      obtain ⟨_,_,_,_,_,_,m,rfl⟩ := Ro.cell_ptr run
      exact mapped ok m
    | pool =>
      obtain ⟨_,_,m,_,rfl⟩ := Ro.pool_ptr run
      exact mapped ok m
  case packTag =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_tag run
    exact True.intro
  case packSlot =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_slot run
    exact True.intro
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact True.intro

theorem armValues (ok : validArm env pd arm = true)
    (run : Opening.projectArm env arm ps q deps po = some (vs,zs,cs)) :
    Values env vs ∧ Values env zs := by
  obtain ⟨_,_,_,types⟩ := validArm_types ok
  cases po with
  | own =>
    obtain ⟨wits,_,run⟩ := option_bind_some run
    have inv := armInv run
    have base (v) (m : v ∈ arm.valTypes ++ arm.zeroValWits) : Good env (armValue ps wits v) :=
      substVal _ (remap _ _ _ (valid (types _ m).2))
    constructor
    · intro v m
      obtain ⟨j,atV⟩ := atMember m
      have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
      rw [inv.count] at lt
      have get := List.getElem?_eq_getElem lt
      obtain ⟨_,hit,d⟩ := inv.value _ _ get
      cases hit.symm.trans atV
      exact dep (base _ (List.mem_append.mpr (.inl (List.mem_of_getElem? get)))) d
    rw [inv.zero]
    intro v m
    obtain ⟨j,atV⟩ := atMember m
    rw [List.getElem?_map] at atV
    cases get : arm.zeroValWits[j]? <;> rw [get] at atV <;> cases atV
    exact base _ (List.mem_append.mpr (.inr (List.mem_of_getElem? get)))
  | ro pool =>
    have proj := roArmTypes_sound run
    constructor
    · intro v m
      obtain ⟨⟨t,j⟩,mem,map⟩ := mapAt proj.values m
      obtain ⟨n,get⟩ := atMember mem
      rw [List.getElem?_zipIdx] at get
      cases h : arm.valTypes[n]? <;> rw [h] at get <;> cases get
      exact roValue (valid (types _ (List.mem_append.mpr (.inl (List.mem_of_getElem? h)))).2) map
    suffices ∀ xs acc, Values env acc →
        List.foldlM (fun acc t => Ro.witness arm q t acc) acc xs = some zs → Values env zs from
      this _ [] (fun _ m => nomatch m) proj.witnesses
    intro xs
    induction xs with
    | nil => intro acc va eq; cases eq; exact va
    | cons t xs ih =>
      intro acc va step
      rw [List.foldlM_cons] at step
      obtain ⟨next,get,tail⟩ := option_bind_some step
      apply ih next _ tail
      cases t <;> try cases get
      case align =>
        rw [Ro.witness] at get; split at get <;> cases get
        exact va
      all_goals
        intro z mz
        rcases List.mem_cons.mp mz with rfl|mz
        · exact True.intro
        exact va _ mz

end Rows


namespace Rows
open Transfer
variable {vs : List V} {cs : List C} {ids : List Nat} {k j : Nat} {v : V}

theorem Values.nil : Values env [] := fun _ h => nomatch h

theorem Values.cons (ok : Good env v) (tail : Values env vs) : Values env (v::vs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact ok
  exact tail _ m

theorem Valid.alloc {c l h a len ptr al} (good : Valid env x)
    (run : Verify.alloc x c l h a len ptr al = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,bind⟩ := option_bind_some run
  exact (good.fresh fr).binds bind (.cons True.intro (.cons True.intro (.cons True.intro
    (fun _ m => nomatch m))))

theorem fields {a b ps o l f cl arm}
    (idx : index p = some env) (sc : schemaOK env = true)
    (get : env.layouts.get k = some cl) (sel : arm ∈ cl.arms) (mem : f ∈ arm.fields)
    (run : fieldVals env ps o l f = some (a,b)) : Good env a ∧ Good env b := by
  obtain ⟨_,ha⟩ := atMember sel
  obtain ⟨_,hf⟩ := atMember mem
  have geo := (layout_arm (Static.layout_of_get idx sc get) ((listGet_eq ..).trans ha)).1
  obtain ⟨_,ok,_⟩ := fieldGeometry geo ((listGet_eq ..).trans hf)
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases eq
  exact ⟨elem (fun r => (DeclPool.inst PoolRef.static ps r).getD .static) ok.valid,True.intro⟩

theorem Valid.closure {d sid i r o c xs} (good : Valid env x)
    (run : Verify.closure env x d sid i r o c xs = some y) : Valid env y := by
  unfold Verify.closure at run
  obtain ⟨addr,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,bind⟩ := option_bind_some run
  exact good.bind bind True.intro

theorem Valid.mem (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : MemOp) (run : memory env x op = some y) : Valid env y := by
  cases op <;> rw [memory] at run
  case load | take =>
    obtain ⟨⟨_,_,_,_⟩,access,out⟩ := option_bind_some run
    exact (good.access access).out out
  case store | put =>
    obtain ⟨⟨_,_,_,_⟩,access,inp⟩ := option_bind_some run
    exact (good.access access).input inp
  case putTag =>
    obtain ⟨a,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    dsimp only at run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind
  case mkPack =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).packOut bind
  case openPack k ps pv q slots tok vs zs cs =>
    obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,inp,proj,bind⟩ :=
      Opening.openInv (k := k) (ps := ps) (pv := pv) (q := q) (slots := slots) (tok := tok)
        (vs := vs) (zs := zs) (cs := cs) run
    have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm
      (by rw [arms]; exact .head _)
    obtain ⟨v,z⟩ := armValues ok proj
    obtain ⟨_,fr,run⟩ := option_bind_some bind
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,b2,b3⟩ := option_bind_some run
    exact (((((good.packIn inp).fresh fr).binds b1 v).binds b2 z).caps b3)
  case pushStack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨b,alloc,run⟩ := option_bind_some run
    apply Valid.caps _ run
    exact (good.take take).alloc (y := b) alloc
  case popStack | freeCell =>
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    first
    | exact (good.take take).use run
    | (obtain ⟨_,use,run⟩ := option_bind_some run
       obtain ⟨_,use',bind⟩ := option_bind_some run
       exact (((good.take take).use use).use use').bindCap bind)
  case staticPtr =>
    obtain ⟨decl,get,run⟩ := option_bind_some run
    rw [index_constants idx] at get
    obtain ⟨_,_,_,ok⟩ := staticOK_inv (allTrue.mp (staticsOK idx verified) _
      (List.mem_of_find?_eq_some get))
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact (good.fresh fr).binds bind (.cons (elem toStatic ok.valid) (.cons True.intro
      (fun _ m => nomatch m)))
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact good.bind run True.intro
  case mkClosure => exact good.closure run
  case ptrField =>
    obtain ⟨⟨_,_⟩,project,bind⟩ := option_bind_some run
    obtain ⟨_,_,_,_,_,_,_,_,get,_,sel,mem,vals⟩ := projectInv project
    obtain ⟨f,s⟩ := fields idx sc get (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
      (List.mem_of_getElem? ((listGet_eq ..).symm.trans mem)) vals
    exact good.binds bind (.cons f (.cons s (fun _ m => nomatch m)))
  case zeroLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> first | contradiction | exact good.bind run True.intro
  all_goals
    obtain ⟨v,get,run⟩ := option_bind_some run
    cases v <;> try contradiction
  case ptrSplit =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.binds run (.cons ok (.cons ok (fun _ m => nomatch m)))
  case ptrJoin =>
    rename_i _ o _ _
    cases o <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.bind bind ok
  case splitCut | splitIdxPos =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨z,fr,bind⟩ := option_bind_some run
    dsimp only at bind
    have fresh := good.fresh fr
    split at bind <;> refine Valid.binds ?_ bind ?_
    all_goals first | exact fresh | exact .cons True.intro (.cons True.intro .nil) |
      exact .cons True.intro (.cons True.intro (.cons True.intro .nil))
  case lenJoin =>
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case lenBytes =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  all_goals exact good.bind run True.intro

end Rows


namespace Rows
open Transfer
variable {v : V} {ty : E} {i j dst ptr : Nat}

theorem Valid.cast {proofs} (good : Valid env x)
    (run : castMem env x ty dst ptr i j proofs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨⟨c,z⟩,tk,run⟩ := option_bind_some run
  cases c <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have ok := canonical (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).2
  dsimp only at run
  split at run
  case' h_2 => obtain ⟨_,_,run⟩ := option_bind_some run
  all_goals
    split at run
    case' h_1 => iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
    all_goals
      obtain ⟨_,bind,run⟩ := option_bind_some run
      exact ((good.take tk).bind bind ok).bindCap run

theorem Valid.phase {promote one target} (good : Valid env x)
    (run : Verify.phase env x promote ptr one i target j = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  dsimp only at run
  split at run
  all_goals
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind

theorem Valid.ghost (good : Valid env x) (op : GhostOp) (run : Verify.ghost env x op = some y) :
    Valid env y := by
  cases op <;> unfold Verify.ghost at run
  case castMem => exact good.cast run
  case uncastMem _ _ k =>
    rcases k with _|⟨a,b⟩
    · obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,bind⟩ := option_bind_some run
      exact good.bind bind True.intro
    exact good.cast run
  case promoteAtomic | demoteAtomic => exact good.phase run
  case castPosVal =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨v,hv,run⟩ := option_bind_some run
    obtain ⟨_,cast,bind⟩ := option_bind_some run
    have old := good _ _ hv
    cases v <;> cases cast <;> exact good.bind bind old
  case alignWeaken | alignStep =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    try
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case brandNew =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    apply Valid.bindCap _ bind; exact good
  case staticCap => exact good.bindCap run
  case poolNew =>
    obtain ⟨_,fr,bind⟩ := option_bind_some run
    exact (good.fresh fr).bindCap bind
  case joinFields | joinVariant =>
    unfold joinFields at run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).bindCap bind
  case memSplit | reclaimSplit =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,_,b2⟩ := option_bind_some run
    exact ((good.take tk).bindCap b1).bindCap b2
  case joinMem | joinReclaim | joinCap =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk',run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact ((good.take tk).take tk').bindCap run
  case castPosCap =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).bindCap run
  case deposit | reclaimUninit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    cases c <;> try contradiction
    have g := good.take tk
    first
    | (rename_i _ _ _ _ m
       cases m <;> try contradiction
       obtain ⟨_,_,bind⟩ := option_bind_some run
       exact g.bindCap bind)
    | (obtain ⟨_,gd,run⟩ := option_bind_some run
       have old := g _ _ (of_decide_eq_true (guarded gd))
       split at run
       · obtain ⟨_,_,run⟩ := option_bind_some run
         obtain ⟨_,bind,run⟩ := option_bind_some run
         exact (g.bind bind old).bindCap run
       split at run <;> try contradiction
       obtain ⟨_,_,run⟩ := option_bind_some run
       obtain ⟨_,bind,run⟩ := option_bind_some run
       exact (g.bind bind old).bindCap run)
  case splitFields | splitUninitVariant =>
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    rename_i he; cases he
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).caps run
  all_goals
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    have g := good.take tk
  case splitCap =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact g.caps run
  case dupImm =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.caps bind
  case dropImm =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact g
  all_goals
    split at run <;> try contradiction
    rename_i he; cases he
    first | (cases run; exact g) | (obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.bindCap bind)

end Rows


namespace Rows
open Transfer

theorem Valid.atomOut {ty ds pk dep} (good : Valid env x)
    (run : Verify.atomOut env x ty ds pk dep = some y) : Valid env y := by
  cases ty
  case data =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.binds bind (.cons True.intro (.cons True.intro .nil))
  all_goals exact good.out (po := .own) run

theorem Valid.effects (good : Valid env x) (op : EffectOp)
    (run : Verify.effects env x op = some y) : Valid env y := by
  cases op <;> unfold Verify.effects at run
  case fence =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,bind⟩ := option_bind_some run
    apply good.binds bind
    intro v m
    obtain ⟨_,_,src⟩ := mapAt map m
    obtain ⟨w,get,eq⟩ := option_bind_some src
    have old := good _ _ get
    cases w <;> try contradiction
    case ptr =>
      rename_i _ o _ _
      cases o <;> try contradiction
      rename_i _ d; cases d <;> cases eq; exact old
    rename_i _ _ _ _ d _
    cases d <;> cases eq; exact True.intro
  case mmioLoad =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact good.bind bind True.intro
  case ioEmit | mmioStore | cpuRelax =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  all_goals iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  case atomicCas =>
    obtain ⟨_,out,bind⟩ := option_bind_some run
    exact (good.atomOut out).bind bind True.intro
  case atomicLoad => exact good.atomOut run
  case atomicRmw => exact fold good run (fun _ _ _ _ g h => g.bind h True.intro)
  all_goals cases run; exact good

theorem pureVal {args op v} (run : pureType env x op args = some v) : Good env v := by
  cases op <;> unfold pureType at run
  case simd =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact True.intro
  case const | divNz =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    all_goals
      first
      | (cases run <;> exact True.intro)
      | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro)
      | (dsimp only at run; split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;>
          cases eq <;> exact True.intro)

theorem Valid.instr (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : Instr) (run : step env x op = some y) : Valid env y := by
  cases op with
  | pure =>
    obtain ⟨_,ty,bind⟩ := option_bind_some run
    exact good.bind bind (pureVal ty)
  | mem op => exact good.mem idx verified sc op run
  | ghost op => exact good.ghost op run
  | effect op => exact good.effects op run

end Rows


namespace Rows
open Transfer
variable {sig : FuncSig} {fn : Nat}

theorem results (ok : validSig env sig = true) : Values env sig.retVals := by
  obtain ⟨_,run⟩ := present ok
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  exact fun _ m => valid (allTrue.mp (Bool.and_eq_true_iff.mp (guarded gd)).2 _ m)

structure Links (env : Env) : Prop where
  funcs : ∀ k f, env.functions.get k = some f → Values env (signature f).retVals
  external : ∀ k f, env.foreign.get k = some f → Values env f.sig.retVals
  sigs : ∀ k f, env.sigIndex.get k = some f → Values env f.retVals

theorem links (idx : index p = some env) (verified : verifyProg p = .ok ()) : Links env := by
  rw [verifyProg,idx] at verified
  obtain ⟨sigs,h⟩ := pass (pass (pass (pass verified).2).2).2
  obtain ⟨ext,h⟩ := pass (pass h).2
  have fns := (pass h).2
  dsimp only at fns
  refine ⟨?_,?_,?_⟩
  · intro k f hit
    rw [index_functions idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    cases run : env.funcs.mapM (checkFunc env) with
    | none => rw [run] at fns; cases fns
    | some =>
      obtain ⟨j,get⟩ := atMember mem
      obtain ⟨_,_,check⟩ := (mapM_inv run).2 _ _ get
      obtain ⟨_,gd,_⟩ := option_bind_some check
      exact results (guarded gd)
  · intro k f hit
    rw [index_foreign idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    have ok : env.externs.all (fun e => validSig env e.sig) = true := by
      cases h : env.externs.all (fun e => validSig env e.sig) with
      | true => rfl
      | false =>
        rw [h] at ext
        rw [Bool.not_false,Bool.or_true] at ext; cases ext
    exact results (allTrue.mp ok f mem)
  intro k f hit
  have mem := (Table.make_get_mem (index_sound idx).sigs _ _).mp hit
  rw [← (index_sound idx).prog] at mem
  exact results (allTrue.mp ((Bool.not_eq_false' _).mp sigs) _ mem)

theorem Links.resolve {σ target fs} (ok : Links env)
    (run : Verify.resolve env x σ target = some (sig,fs)) : Values env sig.retVals := by
  cases target <;> unfold Verify.resolve at run
  · obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get
  case extern =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.external _ _ get
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,get,run⟩ := option_bind_some run
    try obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact ok.sigs _ _ get

theorem Links.child (ok : Links env) (run : Verify.child env fn = some sig) :
    Values env sig.retVals := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get

theorem Valid.outputs {ds es σ q} (good : Valid env x) (ok : Values env sig.retVals)
    (run : Verify.outputs x sig ds es σ q = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,fr,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,last⟩ := option_bind_some run
  apply Valid.caps _ last
  refine Valid.binds ?_ bind ?_
  · exact good.fresh (y := b) fr
  intro v mem
  obtain ⟨_,get⟩ := atMember mem
  rw [List.getElem?_map] at get
  rename_i n
  cases atN : sig.retVals[n]? <;> rw [atN] at get <;> cases get
  exact substVal _ (ok _ (List.mem_of_getElem? atN))

theorem Valid.caller {target vs cs ds es σ q} (good : Valid env x) (ok : Links env)
    (run : Verify.caller env x target vs cs ds es σ q = some y) : Valid env y := by
  obtain ⟨⟨_,_⟩,resolve,run⟩ := option_bind_some run
  obtain ⟨b,ins,out⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,ins⟩ := option_bind_some ins
  apply Valid.outputs _ (ok.resolve resolve) out
  exact good.consume (y := b) ins

end Rows


namespace Rows
open Transfer
variable {arms : List Arm} {op : NarrowCond} {n : Nat}

def Arms (env : Env) (arms : List Arm) := ∀ a ∈ arms, Ports env a.vs

theorem armOfPorts {vs ts cs us q a} (run : armOf vs ts cs us q = some a)
    (vals : Values env ts) : Ports env a.vs := by
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  exact fun _ m => vals _ (List.of_mem_zip m).2

theorem Valid.openArms {k ps pv tag slots tok specs} (good : Valid env x)
    (idx : index p = some env) (verified : verifyProg p = .ok ())
    (run : Verify.openArms env x k ps pv tag slots tok specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨pd,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,z⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
  refine ⟨good.packIn inp,?_⟩
  intro a m
  obtain ⟨⟨arm,s⟩,mem,step⟩ := mapAt map m
  have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm (List.of_mem_zip mem).1
  let finish := fun (args : List V × List V × List C) => do
    guard (s.valDsts.length == args.1.length)
    armOf (s.valDsts ++ s.zeroWitDsts) (args.1 ++ args.2.1) s.capDsts args.2.2 s.binders
  have norm : (Opening.projectArm env arm ps s.binders deps o >>= finish) = some a := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨_,_,_⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,_,bind⟩ := option_bind_some run
  obtain ⟨left,right⟩ := armValues ok proj
  exact armOfPorts bind (fun _ m => (List.mem_append.mp m).elim (left _) (right _))

theorem flatMember {α : Type} {v : α} {xs : List (List α)} (h : v ∈ xs.flatten) :
    ∃ ys ∈ xs, v ∈ ys := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.flatten_cons] at h
    rcases List.mem_append.mp h with m | m
    · exact ⟨a,.head _,m⟩
    obtain ⟨ys,hy,hv⟩ := ih m
    exact ⟨ys,.tail _ hy,hv⟩

theorem Valid.matchArms {k r o c specs} (good : Valid env x)
    (idx : index p = some env) (sc : schemaOK env = true)
    (run : Verify.matchArms env x k r o c specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good.use use,?_⟩
    intro a m
    obtain ⟨⟨_,_⟩,_,step⟩ := mapAt map m
    obtain ⟨_,_,bind⟩ := option_bind_some step
    exact armOfPorts bind .nil
  · obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good,?_⟩
    intro a m
    obtain ⟨⟨ds,arm⟩,ma,step⟩ := mapAt map m
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨vs,each,eq⟩ := option_bind_some step; cases eq
    intro v hv
    obtain ⟨_,mem,hit⟩ := flatMember hv
    obtain ⟨⟨⟨_,_⟩,f⟩,mf,run⟩ := mapAt each mem
    obtain ⟨⟨_,_⟩,field,eq⟩ := option_bind_some run; cases eq
    obtain ⟨first,last⟩ := fields idx sc get (List.of_mem_zip ma).2 (List.of_mem_zip mf).2 field
    rcases List.mem_cons.mp hit with rfl|hit
    · exact first
    cases List.mem_singleton.mp hit; exact last
  cases run

end Rows


namespace Rows
open Transfer

theorem pair {a b : Arm} (l : Ports env a.vs) (r : Ports env b.vs) : Arms env [a,b] := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact l
  cases List.mem_singleton.mp m; exact r

theorem portsCons {z : Nat × V} {xs} (val : Good env z.2) (tail : Ports env xs) :
    Ports env (z::xs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact val
  exact tail _ m

theorem portsNil : Ports env [] := fun _ h => nomatch h

theorem Valid.narrow {n arms} (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : NarrowCond) (run : Verify.narrow env x n op = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  cases op <;> unfold Verify.narrow at run
  case brOpenPack => exact good.openArms idx verified run
  case brMatch => exact good.matchArms idx sc run
  case brHasFeat => cases run; exact ⟨good,pair portsNil portsNil⟩
  case brSwitch =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,fun _ m => by rw [(List.mem_replicate.mp m).2]; exact portsNil⟩
  case brSpawn =>
    obtain ⟨_,spawned,eq⟩ := option_bind_some run; cases eq
    iterate 5 obtain ⟨_,_,spawned⟩ := option_bind_some spawned
    cases spawned
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brLtIdx =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨b,fr,run⟩ := option_bind_some run
    obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
    refine ⟨Valid.binds ?_ bind (.cons True.intro (.cons True.intro (.cons True.intro .nil))),?_⟩
    · have h := good.fresh fr; split <;> exact h
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact portsCons True.intro portsNil
    rcases List.mem_cons.mp m with rfl|m
    · exact portsNil
    cases List.mem_singleton.mp m
    exact portsCons True.intro portsNil
  case brPoolCastPod =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    have ok := canonical (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1).2
    exact ⟨good,pair (portsCons ok (portsCons True.intro portsNil)) portsNil⟩
  case brTakeBytes =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro portsNil)) portsNil⟩
  case brUnconsLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    all_goals exact ⟨good,pair (portsCons True.intro portsNil)
      (portsCons True.intro (portsCons True.intro portsNil))⟩
  case brAllocCell =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro (portsCons True.intro portsNil))) portsNil⟩
  case brNz =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
      exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
    all_goals cases run <;> exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brAdj =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩

end Rows


namespace Rows
open Transfer
private abbrev collect := FuncTypes.collect
private abbrev collectArms := FuncTypes.collectArms
private abbrev record := FuncTypes.record
private abbrev appendSlots {α} : Array (Option α) → Array α → Nat → Array α := FuncTypes.appendSlots

private theorem nextSlot {α} (a : Array (Option α)) (b : Array α) (n) :
    appendSlots a b (n+1) = appendSlots a (match a[a.size-(n+1)]? with
      | some (some v) => b.push v | _ => b) n := by rfl
private abbrev recordArm := FuncTypes.recordArm

def TableOk (env : Env) (a : Array V) := ∀ (j : Nat) v, a[j]? = some v → Good env v
def Slots (env : Env) (a : Array (Option V)) := ∀ (j : Nat) v, a[j]? = some (some v) → Good env v

theorem Valid.slots (good : Valid env x) : Slots env x.vs := by
  intro j v hit
  apply good j
  rw [Ctx.val,Array.getD_eq_getD_getElem?,hit]; rfl

theorem validSlots (ok : Slots env x.vs) : Valid env x := by
  intro j v hit
  rw [Ctx.val,Array.getD_eq_getD_getElem?] at hit
  cases h : x.vs[j]? <;> rw [h] at hit <;> cases hit
  exact ok _ _ h

theorem TableOk.push {a v} (ok : TableOk env a) (val : Good env v) : TableOk env (a.push v) := by
  intro j u hit
  have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
  rw [Array.size_push] at lt
  rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; exact lt)] at hit
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [Array.getElem_push_lt l] at hit
    exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
  rw [Array.getElem_push_eq] at hit; cases hit; exact val

theorem appended {a b} (ok : Slots env a) (start : TableOk env b) (n) :
    TableOk env (appendSlots a b n) := by
  induction n generalizing b with
  | zero => exact start
  | succ n ih =>
    rw [nextSlot]
    apply ih
    split
    · rename_i h; exact start.push (ok _ _ h)
    exact start

theorem recorded (ok : TableOk env ft.vs) (xs : Valid env x) :
    TableOk env (record ft x).vs := appended xs.slots ok _

theorem recordedArms {arms} (ok : TableOk env ft.vs) (xs : Arms env arms) :
    TableOk env (arms.foldl recordArm ft).vs := by
  induction arms generalizing ft with
  | nil => exact ok
  | cons a arms ih =>
    rw [List.foldl_cons]
    apply ih _ (fun b m => xs b (.tail _ m))
    have push (vs : ValPorts) (start : Array V) (good : Ports env vs) (prev : TableOk env start) :
        TableOk env (vs.foldl (fun v i => v.push i.2) start) := by
      induction vs generalizing start with
      | nil => exact prev
      | cons x xs ih => exact ih _ (fun _ m => good _ (.tail _ m)) (prev.push (good x (.head _)))
    change TableOk env (if a.shared then ft else
      ⟨a.vs.foldl (fun v i => v.push i.2) ft.vs,a.cs.foldl (fun v i => v.push i.2) ft.cs⟩).vs
    split
    · exact ok
    exact push _ _ (xs _ (.head _)) ok

theorem Slots.set {a j val} (ok : Slots env a) (good : ∀ v, val = some v → Good env v) :
    Slots env (a.setIfInBounds j val) := by
  intro k v h
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact good _ (Option.some.inj h)
    cases h
  exact ok _ _ h

theorem Valid.unwind (good : Valid env x) (scope prev) : Valid env (x.unwind scope prev) := by
  have undo (es : List Edit) (a : Ctx.Arrays) (ok : Slots env a.1) :
      Slots env (es.foldl Ctx.restore a).1 := by
    induction es generalizing a with
    | nil => exact ok
    | cons hd tl ih =>
      rw [List.foldl_cons]
      apply ih
      cases hd with
      | val => exact ok.set (fun _ h => nomatch h)
      | cap => exact ok
  exact validSlots (undo x.undo (x.vs,x.cs) good.slots)

end Rows


namespace Rows

theorem Valid.reserve {a} (good : Valid env x) (run : Verify.reserve x a = some y) :
    Valid env y := by
  unfold Verify.reserve at run
  split at run
  · cases run; exact good
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  apply validSlots
  dsimp only
  suffices ∀ (ps : ValPorts) (vs out : Array (Option V)), Slots env vs →
      ps.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) vs = some out →
      Slots env out from this _ _ _ good.slots bind
  intro ps
  induction ps with
  | nil => intro vs out ok eq; cases eq; exact ok
  | cons z ps ih =>
    intro vs out ok run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq
    refine ih _ _ ?_ tail
    intro j v hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
    rw [Array.getElem?_eq_getElem lt] at hit
    rw [Array.size_push] at lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · rw [Array.getElem_push_lt l] at hit
      exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
    rw [Array.getElem_push_eq] at hit; cases hit

theorem Valid.activate {a : Arm} (good : Valid env x) (ports : Ports env a.vs)
    (run : Verify.activate x a = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,move,eq⟩ := option_bind_some run
  have before : Valid env b := by
    refine fold ?_ move ?_
    · exact good
    intro d _ _ _ g h
    obtain ⟨⟨_,_⟩,tk,eq⟩ := option_bind_some h
    cases eq; exact g.take tk
  have vals {α} (f : Ctx → α → Ctx) (vs : List α)
      (step : ∀ a ∈ vs, ∀ b, Valid env b → Valid env (f b a))
      (b : Ctx) (prev : Valid env b) : Valid env (vs.foldl f b) := by
    induction vs generalizing b with
    | nil => exact prev
    | cons hd tl ih => exact ih (fun z m => step z (.tail _ m)) _ (step _ (.head _) _ prev)
  cases eq
  apply vals
  · intro z _ _ g; exact g
  apply vals _ _ _ _ before
  intro z mem b g
  apply validSlots
  exact g.slots.set (fun v h => by cases h; exact ports _ mem)

theorem Valid.complete {target vs cs wits} (good : Valid env x)
    (run : Verify.complete x target vs cs wits = some y) : Valid env y := by
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
  exact good.consume tr

end Rows


namespace Rows

private def Check (env : Env) (e : Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y,
  TableOk env t.vs → Valid env x → collect env t x e = some (u,y) → TableOk env u.vs ∧ Valid env y

private def CheckArms (env : Env) (es : List Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y arms,
  TableOk env t.vs → Valid env x → Arms env arms → collectArms env t x es arms = some (u,y) →
  TableOk env u.vs ∧ Valid env y

private theorem check (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (e : Expr) : Check env e := by
  apply Expr.rec (motive_1 := Check env) (motive_2 := CheckArms env)
  · intro op e ih t x u y start good run
    obtain ⟨_,step,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.instr idx verified sc op step) run
  · intro k vs ids ds es σ q e ih t x u y start good run
    obtain ⟨_,call,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.caller links call) run
  · intro r c vs ids q e ih t x u y start good run
    obtain ⟨⟨cap,z⟩,tk,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,child,run⟩ := option_bind_some run
    obtain ⟨_,out,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) ((good.take tk).outputs (links.child child) out) run
  · intro j vs ids q body cont ih next t x u y start good run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
    have port := Valid.ports (env := env) (run := bind) (by exact good)
    obtain ⟨table,valid⟩ := ih _ _ _ _ (recorded start good) port body
    refine next _ _ _ _ table ?_ run
    exact valid.unwind _ _
  · intro vs ids w ds es q body ih t x u y start good run
    obtain ⟨b,hc,run⟩ := option_bind_some run
    obtain ⟨_,port,run⟩ := option_bind_some run
    refine ih _ _ _ _ (recorded start good) (Valid.ports ?_ port) run
    exact good.complete (y := b) hc
  · intro cond arms ih t x u y start good run
    obtain ⟨⟨b,specs⟩,hn,run⟩ := option_bind_some run
    obtain ⟨_,res,run⟩ := option_bind_some run
    obtain ⟨ok,sa⟩ := good.narrow idx verified sc cond hn
    have table := recordedArms (recorded (recorded start good) ok) sa
    exact ih _ _ _ _ _ table (fold ok res (fun _ _ _ _ g h => g.reserve h)) sa run
  · intro _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro t x u y specs start good sa run
    cases specs <;> cases run
    exact ⟨start,good⟩
  · intro e es ih rest t x u y specs start good sa run
    cases specs with
    | nil => cases run
    | cons a more =>
      obtain ⟨_,act,run⟩ := option_bind_some run
      obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
      obtain ⟨table,valid⟩ := ih _ _ _ _ start (good.activate (sa _ (.head _)) act) body
      exact rest _ _ _ _ more table (valid.unwind x.toScope x.undo) (fun _ m => sa _ (.tail _ m)) run

end Rows


namespace Rows
open Transfer

theorem built {f} (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (build : FuncTypes.build env f = some ft) :
    TableOk env ft.vs := by
  obtain ⟨_,_,build⟩ := option_bind_some build
  obtain ⟨_,bind,build⟩ := option_bind_some build
  obtain ⟨_,push,build⟩ := option_bind_some build
  obtain ⟨⟨_,_⟩,run,build⟩ := option_bind_some build
  obtain ⟨_,_,eq⟩ := option_bind_some build; cases eq
  have good := Valid.ports (env := env) (run := bind) (by intro j v hit; cases hit)
  exact (check idx verified sc links f.body _ _ _ _ (by intro j v hit; cases hit)
    (good.bindCap push) run).1

theorem collected (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (col : collectProgTypes p = some types) (k)
    (hit : types.get k = some ft) : TableOk env ft.vs := by
  rw [collectProgTypes,idx] at col
  have ok := links idx verified
  suffices ∀ (fs : List Func) (init : ProgTypes), (init.get k = some ft → TableOk env ft.vs) →
      fs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build env f)) init = some types →
      TableOk env ft.vs from this p.funcs .nil (by
        intro h
        have nil (i n : Nat) : Table.read (α := FuncTypes) i n .nil = none := by cases n <;> rfl
        unfold Table.get at h
        rw [nil] at h; cases h) col
  intro fs
  induction fs with
  | nil => intro init old eq; cases eq; exact old hit
  | cons f fs ih =>
    intro init old run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,build,eq⟩ := option_bind_some step; cases eq
    refine ih _ ?_ tail
    intro get
    by_cases same : k = f.id
    · rw [same,Table.get_put_same] at get
      cases get; exact built idx verified sc ok build
    rw [Table.get_put_ne _ _ same] at get; exact old get

theorem pointers (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ()) :
    PtrRows env a.ctx := by
  have table := collected ctx.index verified ctx.schema ctx.collected _ ctx.func
  exact fun _ _ _ _ _ get => table _ _ (ctx.agree.values _ _ get)

end Rows

open Transfer in
private theorem putStepGhost {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit one cap j ts feat vs tok}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.put r one cap j ts feat vs tok) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.put r one cap j ts feat vs tok) := by
  obtain ⟨ty,cell,lo,hi,l,off,n,h,m,bs,et,cs,inner,rest,rem,atR,sp,run,len,wr,_,post,copy,
    cl,edit,perm,tail,join,op⟩ := put sch.ctx sch.wf.verified (frameFactor sch)
      (Rows.pointers sch.ctx sch.wf.verified) edge
  subst n
  obtain ⟨other,pr,hole⟩ := protect sch Perm.exclusive_uninit (fun _ _ h => nomatch h) op
  have fr := hole.frame sch.ctx wr
  have parts := pr.localPart.parts join
  obtain ⟨fw,sum,fpu⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _) op
  have safe : Safe tg.frameWorld fw := Safe.frame (safe_range (fun _ => .init)) op sum
  refine finishWrite sch (run limit c) wr rfl (Safe.flow ..)
    (cellAccess sch atR.pos (.inr rfl) ⟨_,op⟩) ?_
  refine commitWritePost sch pr hole wr safe fpu edit cl ?_
  apply CapListVis_perm (projectCaps perm.symm)
  rw [List.map_cons]
  let v := t.curView.join m.stamp
  have le : t.curView.le v := View.left _ _
  have tl := (fr.caps tail parts.2).map_R le (fun _ z => z.mono le)
  have size := (resolvedSize sp.2.1 p.schema).trans atR.size
  cases cp : ty.isCopy p.schema p.packs with
  | false =>
    obtain ⟨cellWorld,inside,final⟩ := PCM.op_assoc_left join sum
    have els := singleRange size atR.pos (post.cell fr parts.1 le true)
    exact .cons (.own (fr.span sp) cp els inside) tl final
  | true =>
    have els := singleRange size atR.pos (post.cell fr parts.1 le false)
    rw [copy cp] at els join
    cases (PCM.op_unit_left rem).symm.trans join
    exact .cons (.copy (fr.span sp) cp (fullRead _ _ _ atR.pos) els) tl sum

open Transfer in
theorem putStep {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit one cap j ts feat vs tok}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.put r one cap j ts feat vs tok) = some y) :
    Result p types s c (resumed t next) ft limit (.put r one cap j ts feat vs tok) :=
  Witness.result sch (putStepGhost sch edge)






namespace ReleaseFrame
variable {l : Loc} {h h' : ViewHeap} {log : PackLog} {v : View} {gw : WorldPerm}
  (f : Frame p g h h' l)
include f

theorem Frame.bytes (seen : BytesVisible h w v) : BytesVisible h' w v := by
  intro k j ok
  have bound : h'.maxTs k j ≤ v.get (k,j) := by rw [f.same]; exact (seen k j ok).1
  refine ⟨bound,ViewHeap.readBytesAtView_of_caughtUp f.edit.consistent ?_⟩
  intro i lo hi
  cases Nat.le_antisymm lo (Nat.le_of_lt_succ hi)
  exact bound

theorem Frame.loans (stat : h.raw.staticsOk p = true)
    (old : PoolTableWf p h log g.pools g.atoms gw) : PoolTableWf p h' log g.pools g.atoms gw := by
  have max : h'.maxView = h.maxView := by rw [f.same]; rfl
  refine ⟨old.static,old.staticCap,?_,old.authority,old.destroyed,old.present,old.tickets,?_,?_,?_⟩
  · intro s mem
    obtain ⟨j,get,vis⟩ := old.permanent s mem
    obtain ⟨k,b,_,bl⟩ := Static.block stat mem
    have loc := bl.loc
    rw [get] at loc; cases loc
    refine ⟨j,by rw [f.edit.statics]; exact get,?_⟩
    intro tid frame
    exact (f.transport.2 _ _ _ (vis tid frame) (fun _ _ => rfl)
      (fun _ => f.permanent bl.get bl.static)).map_R (View.refl _) (fun _ z => f.owned z)
  · intro pid pe get mode
    rw [f.same]; exact old.writes _ _ get mode
  · intro pid pe sync get mode d m
    obtain ⟨view,seen⟩ := old.frozen pid pe sync get mode d m
    exact ⟨by rw [max]; exact view,f.bytes seen⟩
  intro pid pe get
  have entry := old.entries pid pe get
  cases mode : pe.mode <;> rw [mode] at entry
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
    intro a d mem
    have sat := entry.2.2.2 a d mem
    obtain ⟨b,gb,dyn⟩ := sat.block
    obtain ⟨c,hit,e⟩ := f.block _ _ gb
    refine ⟨by rw [max]; exact sat.view,⟨c,hit,fun lt => by rw [e]; exact dyn lt⟩,
      sat.copy,sat.covered,?_⟩
    have clear : d.lo < d.hi → d.loc ≠ l := by
      intro lt eq
      have empty := f.avoid _ _ get pe.rwBytes (by rw [PoolEntry.worlds,mode]; exact .head _)
        _ (.slot d.lo)
      rw [← eq,sat.covered _ (Nat.le_refl _) lt] at empty
      cases empty
    intro tid frame
    exact (f.transport.2 _ _ _ (sat.initialized tid frame) (fun _ _ => rfl) clear).map_R
      (View.refl _) (fun _ z => f.owned z)
  · rw [max]; exact entry

end ReleaseFrame


namespace ReleaseFrame
variable {l : Loc} {h h' : ViewHeap} {b : AllocBlock} {stack : Bool}
  {addr n al : Nat} {log : PackLog} {gw : WorldPerm}

def Listed (h : RawHeap) := h.blocks.all fun b =>
  !b.isStatic || h.staticLocs.any fun x => x.2 == b.loc

theorem releasedList (free : Released ww h l b stack h') (wf : h.Consistent ww) (ok : Listed h.raw = true) :
    Listed h'.raw = true ∧ Conc.highWater h'.raw 0 = Conc.highWater h.raw 0 := by
  have raw : h.raw.freeBlock l = some h'.raw := ViewHeap.projectRawHeap_freeBlock free.freed
  rw [RawHeap.freeBlock,free.block] at raw
  dsimp only at raw
  rw [ite_eq_left ⟨free.alive,free.dynamic⟩] at raw
  rw [← Option.some.inj raw]
  let test := fun a : AllocBlock => !a.isStatic || h.raw.staticLocs.any fun x => x.2 == a.loc
  let water := fun j (a : AllocBlock) => max j (a.baseAddr + a.size)
  let get := fun xs => (RawHeap.mk xs 0 [] []).getBlock l
  have key := (blockInfo wf.geometry free.block).1
  suffices ∀ (edit : List AllocBlock → List AllocBlock),
      (∀ a xs, edit (a::xs) = if a.loc = b.loc then {b with alive := false}::xs else a::edit xs) →
      ∀ xs, get xs = some b → xs.all test = true → ∀ j, (edit xs).all test = true ∧
        (edit xs).foldl water j = xs.foldl water j from
    this _ (by intros; rfl) h.raw.blocks free.block ok 0
  intro edit step xs
  induction xs with
  | nil => intro miss; cases miss
  | cons a xs ih =>
    intro hit all j
    change (if a.loc = l then some a else get xs) = some b at hit
    rw [step]
    rw [← key] at hit
    split at hit
    · rename_i eq; rw [ite_eq_left eq]; cases hit; exact ⟨all,rfl⟩
    rename_i ne; rw [ite_eq_right ne]
    rw [List.all_cons] at all ⊢
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨post,eq⟩ := ih hit tail (water j a)
    exact ⟨Bool.and_eq_true_iff.mpr ⟨first,post⟩,eq⟩

theorem reservedList (res : Reserved ww s addr n al l h') (ok : Listed s.heap.raw = true) :
    Listed h'.raw = true := by
  have alloc : s.heap.raw.allocBlock ww addr n al true = some (l,h'.raw) :=
    ViewHeap.projectRawHeap_allocBlock res.alloc
  generalize h'.raw = r at alloc ⊢
  unfold RawHeap.allocBlock at alloc
  split at alloc <;> cases alloc
  exact ok

variable (f : Frame p g h h' l)
include f

theorem Frame.resolve {r loc} (eq : Static.resolve p.wordWidth h.raw r = some loc) :
    Static.resolve p.wordWidth h'.raw r = some loc := by
  cases r with
  | fnPtr => rw [Static.resolve,f.code]; exact eq
  | staticPtr =>
    obtain ⟨k,get,eq⟩ := option_bind_some eq
    obtain ⟨b,gb,eq⟩ := option_bind_some eq
    obtain ⟨_,gd,_⟩ := option_bind_some eq
    have st := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (guarded gd)).1).1).1
    rw [Static.resolve,f.edit.statics]
    exact via get (via ((f.other (f.permanent gb st)).trans gb) eq)

theorem Frame.relocate
    (run : List UInt8 → List Nat → List StaticReloc → Option (List UInt8))
    (base : ∀ bs used, run bs used [] = some bs)
    (step : ∀ bs used r rs, run bs used (r::rs) = do
      let (o,addr) ← Static.resolve p.wordWidth h'.raw r
      guard (o+p.wordWidth.byteWidth ≤ bs.length && used.all fun k => k+p.wordWidth.byteWidth ≤ o || o+p.wordWidth.byteWidth ≤ k)
      run (bs.take o ++ encodeBytesNat p.wordWidth.byteWidth addr ++ bs.drop (o+p.wordWidth.byteWidth)) (o::used) rs)
    {xs used rs out} (good : Static.Relocated p.wordWidth h.raw xs used rs out) :
    run xs used rs = some out := by
  induction good with
  | nil => exact base _ _
  | cons get bound away _ ih =>
    rw [step]
    apply via (f.resolve get)
    rename_i bs1 used1 r1 rs1 o addr1 bytes1 rest1
    have val : (used1.all fun k => k+p.wordWidth.byteWidth ≤ o || o+p.wordWidth.byteWidth ≤ k) = true := allTrue.mpr (fun k m =>
      (Bool.or_eq_true _ _).mpr ((away k m).imp decide_eq_true decide_eq_true))
    dsimp only
    rw [decide_eq_true bound,val]; exact ih

theorem Frame.statics (old : h.raw.staticsOk p = true) (listed : Listed h'.raw = true) :
    h'.raw.staticsOk p = true := by
  have len := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).1
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,listed⟩,allTrue.mpr ?_⟩
  · rw [f.edit.statics]; exact len
  intro d mem
  obtain ⟨k,b,bytes,bl⟩ := Static.block old mem
  apply (SoundnessEffect.is_some).mpr
  refine ⟨(),?_⟩
  apply via (show h'.raw.staticLocs.lookup d.id = some k by rw [f.edit.statics]; exact bl.loc)
  apply via ((f.other (f.permanent bl.get bl.static)).trans bl.get)
  apply via (f.relocate _ (by intros; rfl) (by intros; rfl) bl.image)
  rw [bl.static,bl.align,bl.size,bl.bytes,nat_beq_self,nat_beq_self,decide_eq_true rfl]; rfl

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {l n : Nat} {stack : Bool} {x₁ x₂ r₁ r₂ mid rest : WorldPerm} {h : ViewHeap}

def Expand (l n : Nat) (stack : Bool) (x y : WorldPerm) :=
  ∃ m, PCM.op (slotRange l 0 n .uninit) x = some m ∧ PCM.op (Root l stack) m = some y

theorem Expand.frame (e : Expand l n stack x₁ x₂)
    (a : PCM.op x₁ rest = some r₁) (b : PCM.op x₂ rest = some r₂) : Expand l n stack r₁ r₂ := by
  obtain ⟨mid,slots,root⟩ := e
  obtain ⟨v,j,k⟩ := PCM.op_assoc_right root b
  obtain ⟨_,u,f⟩ := PCM.op_assoc_right slots j
  cases a.symm.trans u
  exact ⟨v,f,k⟩

def rootKey (l : Nat) (stack : Bool) := if stack then Key.stackFrame l else Key.baseOwn l

theorem root_lookup (l stack k) : (Root l stack).lookup k =
    if k = rootKey l stack then .share .one else .empty := by
  have eq : Root l stack = SortedFinMap.singleton (rootKey l stack) (.share .one) := by
    cases stack <;> rfl
  rw [eq]
  split
  · subst k; rw [SortedFinMap.lookup_singleton_eq]
  rename_i ne; exact SortedFinMap.lookup_singleton_ne ne _

theorem Expand.other (e : Expand l n stack x₁ x₂) (k)
    (key : k ≠ rootKey l stack) (byte : ∀ i, i < n → k ≠ .slot l i) :
    x₂.lookup k = x₁.lookup k := by
  obtain ⟨m,slots,root⟩ := e
  have a := SortedFinMap.op_lookup slots k
  have b := SortedFinMap.op_lookup root k
  rw [root_lookup,ite_eq_right key,Perm.op_empty_left] at b
  rw [slotRange,WorldPerm.lookup_slotRange_ne (fun i _ h => byte i h),Perm.op_empty_left] at a
  exact Option.some.inj (b.symm.trans a.symm)

theorem Expand.outside (e : Expand l n stack x₁ x₂) (k) (miss : ¬ Hits l k) :
    x₂.lookup k = x₁.lookup k := by
  apply e.other
  · intro eq; subst k; cases stack <;> exact miss (by first | exact .base | exact .stack)
  intro i _ eq; subst k; exact miss (.slot i)

theorem Expand.ticket (e : Expand l n stack x₁ x₂) (pid k i) :
    x₂.lookup (.reclaim pid k i) = x₁.lookup (.reclaim pid k i) :=
  e.other _ (by cases stack <;> intro bad <;> cases bad) (fun _ _ bad => nomatch bad)

theorem Expand.root (e : Expand l n stack x₁ x₂) :
    x₂.lookup (rootKey l stack) = .share .one := by
  obtain ⟨_,_,root⟩ := e
  have op := SortedFinMap.op_lookup root (rootKey l stack)
  rw [root_lookup,ite_eq_left rfl] at op
  rw [Perm.exclusive_share_one _ _ op,PCM.op_unit_right] at op
  exact (Option.some.inj op).symm

theorem Expand.bytes (e : Expand l n stack x₁ x₂) (i) (lt : i < n) :
    x₂.lookup (.slot l i) = .uninit ∧ x₁.lookup (.slot l i) = .empty := by
  obtain ⟨m,slots,root⟩ := e
  have a := SortedFinMap.op_lookup slots (.slot l i)
  have b := SortedFinMap.op_lookup root (.slot l i)
  rw [root_lookup,ite_eq_right (by cases stack <;> intro h <;> cases h),Perm.op_empty_left] at b
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨Nat.zero_le _,lt⟩] at a
  have z := Perm.exclusive_uninit _ _ a
  rw [z,PCM.op_unit_right] at a
  exact ⟨(Option.some.inj (a.trans b)).symm,z⟩

theorem Expand.atomic (e : Expand l n stack x₁ x₂) {k i d obj} :
    x₂.lookup (.slot k i) = .atomic d obj ↔ x₁.lookup (.slot k i) = .atomic d obj := by
  by_cases eq : k = l ∧ i < n
  · obtain ⟨rfl,lt⟩ := eq
    rw [(e.bytes i lt).1,(e.bytes i lt).2]
    constructor <;> intro h <;> cases h
  rw [e.other _ (by cases stack <;> intro h <;> cases h) (by
    intro j lt hit; cases hit; exact eq ⟨rfl,lt⟩)]

theorem Avoid.fresh (ok : HeapSat p h.raw w) (fresh : h.raw.getBlock l = none) : Avoid l w := by
  intro k hit
  by_cases miss : w.lookup k = .empty
  · exact miss
  cases hit with
  | slot i => obtain ⟨_,get,_⟩ := ok.slots _ _ miss; cases fresh.symm.trans get
  | base => obtain ⟨_,get,_⟩ := ok.bases _ miss; cases fresh.symm.trans get
  | stack => obtain ⟨_,get,_⟩ := ok.stacks _ miss; cases fresh.symm.trans get
  | ticket pid i => obtain ⟨_,get,_⟩ := ok.tickets _ _ _ miss; cases fresh.symm.trans get

theorem Avoid.expand (ok : Avoid l w) (n stack) : ∃ y, Expand l n stack w y := by
  have compat : PCM.Compat (slotRange l 0 n .uninit) w := by
    apply SortedFinMap.compat_iff_lookup.mpr
    intro k
    by_cases empty : w.lookup k = .empty
    · rw [empty]; exact PCM.compat_unit_right _
    rw [slotRange,WorldPerm.lookup_slotRange_ne (by
      intro i _ _ eq; subst k; exact empty (ok _ (.slot i)))]
    exact PCM.compat_unit_left _
  obtain ⟨m,slots⟩ := (SoundnessEffect.is_some).mp compat
  have fits : PCM.Compat (Root l stack) m := by
    apply SortedFinMap.compat_iff_lookup.mpr
    intro k
    rw [root_lookup]
    split
    · subst k
      have op := SortedFinMap.op_lookup slots (rootKey l stack)
      rw [slotRange,WorldPerm.lookup_slotRange_ne (by cases stack <;> intro _ _ _ h <;> cases h),
        Perm.op_empty_left,ok _ (by cases stack <;> first | exact .base | exact .stack)] at op
      rw [← Option.some.inj op]; exact PCM.compat_unit_right _
    exact PCM.compat_unit_left _
  obtain ⟨y,root⟩ := (SoundnessEffect.is_some).mp fits
  exact ⟨y,m,slots,root⟩

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {l n : Nat} {stack : Bool} {small large : WorldPerm} {h h' : ViewHeap}
  {log : PackLog} {v : View} {addr al : Nat} {b : AllocBlock}

theorem Expand.loans (e : Expand l n stack small large) {pools atoms} :
    PoolTableWf p h log pools atoms small ↔ PoolTableWf p h log pools atoms large := by
  have cap (pid) := e.outside (.poolCap pid) (by intro a; cases a)
  have dead (pid) := e.outside (.poolDead pid) (by intro a; cases a)
  exact ⟨rekeyPools cap dead e.ticket,rekeyPools (fun pid => (cap pid).symm)
    (fun pid => (dead pid).symm) (fun pid k i => (e.ticket pid k i).symm)⟩

theorem Expand.readable (e : Expand l n stack small large) (seen : BytesVisible h large v) :
    BytesVisible h small v := by
  intro k i rd
  apply seen
  by_cases eq : k = l ∧ i < n
  · obtain ⟨rfl,lt⟩ := eq
    exact .inr (e.bytes i lt).1
  rw [e.other _ (by cases stack <;> intro h <;> cases h) (by
    intro j lt hit; cases hit; exact eq ⟨rfl,lt⟩)]
  exact rd

theorem Expand.allocate (e : Expand l n true small large)
    (res : Reserved ww s addr n al l h) (wf : s.heap.Consistent ww)
    (seen : BytesVisible s.heap small v) : BytesVisible h large v := by
  have zero (i) : s.heap.maxTs l i = 0 := by
    have ne (m) (mem : m ∈ s.heap.msgs) : m.loc ≠ l :=
      Nat.ne_of_lt (by rw [res.key]; exact (wf.targets m mem).1)
    unfold ViewHeap.maxTs ViewHeap.maxView
    generalize s.heap.msgs = ms at ne ⊢
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [historyView_cons,View.get_join,ih (fun _ z => ne _ (.tail _ z)),
        MemMsg.stamp,View.get_range_out (by intro j _ _ hit; cases hit; exact ne m (.head _) rfl)]
      rfl
  intro k i rd
  have caught : h.maxTs k i ≤ v.get (k,i) := by
    rw [res.same]
    change s.heap.maxTs k i ≤ _
    by_cases eq : k = l
    · subst k; rw [zero]; exact Nat.zero_le _
    rw [e.outside _ (by intro hit; cases hit; exact eq rfl)] at rd
    exact (seen k i rd).1
  refine ⟨caught,ViewHeap.readBytesAtView_of_caughtUp res.consistent ?_⟩
  intro j lo hi; cases Nat.le_antisymm lo (Nat.le_of_lt_succ hi); exact caught

theorem Frame.restrict (f : Frame p g h h' l) (e : Expand l n stack small large)
    (avoid : Avoid l small) (listed : Listed h'.raw = true) (old : HeapSat p h.raw large) :
    HeapSat p h'.raw small := by
  refine ⟨f.edit.consistent.geometry,f.statics old.statics listed,?_,?_,?_,?_,
    fun v => by rw [← e.outside (.feat v) (by intro h; cases h)]; exact old.featImm v⟩
  · intro k i has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.slot i))
    have same := e.outside (.slot k i) (by intro hit; cases hit; exact ne rfl)
    rw [← same] at has ⊢
    obtain ⟨b,get,rest⟩ := old.slots _ _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ .base)
    rw [← e.outside _ (by intro hit; cases hit; exact ne rfl)] at has
    obtain ⟨b,get,rest⟩ := old.bases _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ .stack)
    rw [← e.outside _ (by intro hit; cases hit; exact ne rfl)] at has
    obtain ⟨b,get,rest⟩ := old.stacks _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  intro pid k i has
  have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.ticket pid i))
  rw [← e.ticket] at has ⊢
  obtain ⟨b,get,rest⟩ := old.tickets _ _ _ has
  exact ⟨b,(f.other ne).trans get,rest⟩

theorem Frame.extend (f : Frame p g s.heap h l) (e : Expand l n true small large)
    (res : Reserved p.wordWidth s addr n al l h) (old : HeapSat p s.heap.raw small) :
    HeapSat p h.raw large := by
  have avoid := Avoid.fresh old res.fresh
  have listed := reservedList res (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old.statics).1).2
  refine ⟨res.consistent.geometry,f.statics old.statics listed,?_,?_,?_,?_,
    fun v => by rw [e.outside (.feat v) (by intro h; cases h)]; exact old.featImm v⟩
  · intro k i has
    by_cases eq : k = l ∧ i < n
    · obtain ⟨rfl,lt⟩ := eq
      exact ⟨_,res.found,rfl,lt,fun bad => nomatch bad⟩
    rw [e.other _ (by intro a; cases a) (by
      intro j lt hit; cases hit; exact eq ⟨rfl,lt⟩)] at has ⊢
    obtain ⟨b,get,rest⟩ := old.slots _ _ has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.slot i))
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    rw [e.other (.baseOwn k) (by intro a; cases a) (fun _ _ bad => nomatch bad)] at has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ .base)
    obtain ⟨b,get,rest⟩ := old.bases _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    by_cases ne : k = l
    · subst k; exact ⟨_,res.found,rfl,rfl⟩
    rw [e.outside _ (by intro hit; cases hit; exact ne rfl)] at has
    obtain ⟨b,get,rest⟩ := old.stacks _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  intro pid k i has
  rw [e.ticket] at has ⊢
  have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.ticket pid i))
  obtain ⟨b,get,rest⟩ := old.tickets _ _ _ has
  exact ⟨b,(f.other ne).trans get,rest⟩

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {l : Loc} {h : ViewHeap} {log : PackLog} {rest gw : WorldPerm} {addr : Nat}
  (f : Frame p g s.heap h l)
include f

theorem Frame.kept (avoid : Avoid l rest) : Kept p g rest s.heap h :=
  ⟨fun _ z => f.bytes z,fun z => f.value z,fun z => f.visible z,
    fun z fac => f.caps z (avoid.factor fac)⟩

theorem Frame.saved {fs gs}
    (id : u.tid = t.tid) (cur : u.curView = t.curView) (acq : u.acqView = t.acqView)
    (old : ListMatches (FrameWf p types env s.heap log g.pools g.atoms t) fs gs)
    (avoid : ∀ a ∈ gs, Avoid l a.frameWorld) :
    ListMatches (FrameWf p types env h log g.pools g.atoms u) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact old
  | cons a fs ih =>
    cases gs with
    | nil => cases old
    | cons b gs =>
      have wf := old.1
      have caps := f.caps wf.saved.resources (avoid b (.head _))
      refine ⟨⟨?_,wf.control,by rw [cur]; exact f.bytes wf.readable,by rw [acq]; exact wf.acquired,
        wf.resumedLink,wf.verified⟩,ih old.2 (fun _ m => avoid _ (.tail _ m))⟩
      rw [id,cur]
      have act := wf.saved
      refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,act.realizes,?_,
        caps,fun _ _ get => f.linked (act.linked _ _ get),act.stack⟩
      intro r v get
      obtain ⟨z,reg,sat,vis⟩ := act.regsSat _ _ get
      exact ⟨z,reg,f.value sat,f.visible vis⟩

theorem Frame.heap {tid : Nat}
    (idx : index p = some env)
    (old : ConcHeapSat p s log g.pools g.atoms g.globalWorld)
    (fresh : FreshKeys s.nextTid (s.threads.insert tid u) gw)
    (post : HeapSat p h.raw gw)
    (feat : ∀ v, gw.lookup (.feat v) = g.globalWorld.lookup (.feat v))
    (loans : PoolTableWf p s.heap log g.pools g.atoms gw)
    (atSlot : ∀ {k j d obj}, g.globalWorld.lookup (.slot k j) = .atomic d obj →
      gw.lookup (.slot k j) = .atomic d obj)
    (clear : ∀ i d obj, g.globalWorld.lookup (.slot l i) ≠ .atomic d obj)
    (inc : s.nextAddr ≤ addr) (water : Conc.highWater h.raw 0 ≤ addr) :
    ConcHeapSat p {s with heap := h,nextAddr := addr,threads := s.threads.insert tid u}
      log g.pools g.atoms gw := by
  refine ⟨fresh,f.edit.consistent,?_,old.history,post,f.loans old.heap.statics loans,?_,?_,
    Nat.lt_of_lt_of_le old.positive inc,water,?_,?_,?_,?_,
    fun v => by rw [feat]; exact old.featSound v⟩
  · change CodeAddrsOk p h.raw.codeAddrs
    rw [f.code]; exact old.code
  · apply f.edit.atomic idx (fun _ _ z => f.owned z) old.atomic
    intro k a get eq
    obtain ⟨_,active,_⟩ := option_bind_some (old.atomic.objects k a get).2.2.2
    obtain ⟨_,slot⟩ := old.atomicSlots _ _ _ active
    rw [eq] at slot
    exact clear _ _ _ slot
  · intro j i ph get
    change h.phases.active.find? (j,i) = some ph at get
    rw [f.same] at get
    obtain ⟨d,slot⟩ := old.atomicSlots j i ph get
    exact ⟨d,atSlot slot⟩
  · rw [f.same]; exact old.fence
  · rw [f.same]; exact old.sc
  · rw [f.same]; exact old.sliceInitBound
  · rw [f.same]; exact old.fieldOriginsBound

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l : Nat}
  {h : ViewHeap} {b : AllocBlock} {stack : Bool} {fw : WorldPerm} {op : MemOp}
  {stk : List (Loc × Nat)} {used : Nat}

def adjusted (t : ThreadState) (next : Expr) (stk : List (Loc × Nat)) (used : Nat) :=
  {resumed t next with hwStack := stk,stackUsed := used}

private theorem shrinkFlow (s l n stack) :
    Flow s (.free l stack) (fun x y => Expand l n stack y x) := by
  constructor
  · intro a b e k slot stk base
    exact (e.other k (by cases stack; exact base l; exact stk l) (fun j _ => slot l j)).symm
  · intro a b e j i _ old
    by_cases hit : j = l ∧ i < n
    · obtain ⟨rfl,lt⟩ := hit
      rw [(e.bytes i lt).1] at old
      rcases old with h | h <;> cases h
    exact (e.other _ (by cases stack <;> intro bad <;> cases bad)
      (by intro k lt eq; cases eq; exact hit ⟨rfl,lt⟩)).symm
  · exact fun e => e.atomic.mpr
  intro a b e k tracked ne
  cases k <;> try contradiction
  case slot j i =>
    by_cases hit : j = l
    · subst j
      exact .inr ⟨l,i,stack,rfl,rfl⟩
    exact .inl (fun eq => ne ((e.outside _ (by intro h; cases h; exact hit rfl)).trans eq))
  all_goals exact .inl (fun eq => ne ((e.outside _ (by intro h; cases h)).trans eq))

private theorem releaseAccess (sch : Scheduled p types env ft g s c t tg next y)
    (free : Released p.wordWidth s.heap l b stack h) (e : Expand l b.size stack fw tg.frameWorld) :
    AccessDelta s g c ⟨c.tid,.free l stack⟩ := by
  refine ⟨by intros; contradiction,by intros; contradiction,?_,?_,
    (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
  case refine_2 =>
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  intro _ _ eq
  cases eq
  have heap := sch.ctx.heap.heap
  have held (j) (lt : j < b.size) :=
    exclusiveAt sch.frame Perm.exclusive_uninit (e.bytes j lt).1
  refine ⟨below heap.geometry free.block,t,tg,b,sch.get,sch.ghost,free.block,⟨?_⟩,
    exclusiveAt sch.frame Perm.exclusive_share_one e.root,?_,held,?_⟩
  · intro j _ lt
    exact sch.ctx.views.readable.toWorldVisible l j (.inr (held j lt))
  · cases st : stack
    · change g.globalWorld.lookup (.stackFrame l) = .empty
      by_cases empty : g.globalWorld.lookup (.stackFrame l) = .empty
      · exact empty
      obtain ⟨_,get,_,kind⟩ := heap.stacks l empty
      cases free.block.symm.trans get
      cases kind.symm.trans (free.kind.trans st)
    change g.globalWorld.lookup (.baseOwn l) = .empty
    by_cases empty : g.globalWorld.lookup (.baseOwn l) = .empty
    · exact empty
    obtain ⟨_,get,_,_,kind⟩ := heap.bases l empty
    cases free.block.symm.trans get
    cases kind.symm.trans (free.kind.trans st)
  intro j
  by_cases empty : g.globalWorld.lookup (.slot l j) = .empty
  · exact .inl empty
  obtain ⟨_,get,_,lt,_⟩ := heap.slots _ _ empty
  cases free.block.symm.trans get
  exact .inr (held j lt)

private theorem releaseInstalled (sch : Scheduled p types env ft g s c t tg next y)
    (free : Released p.wordWidth s.heap l b stack h)
    (e : Expand l b.size stack fw tg.frameWorld)
    (post : Frame p g s.heap h l → Avoid l fw →
      Updated p g h (adjusted t next stk used) tg.toActivation (adjusted t next stk used) y tg.inst fw)
    (usage : ∀ tail, t.stackUsed = hwStackBytes t.hwStack + tail → used = hwStackBytes stk + tail) :
    Frame p g s.heap h l ∧
    Installed p types env g s c tg h s.nextAddr (adjusted t next stk used)
      (fun x y => Expand l b.size stack y x) y tg.inst fw := by
  obtain ⟨mid,slots,root⟩ := e
  have valid := sch.ctx.valid
  obtain ⟨_,f,_⟩ := free.atomicTableWf sch.ctx
    (sch.frame.trans (show Factor tg.threadWorld g.threadWorld from by
      obtain ⟨_,joined,_⟩ := thread_hole g.threads.sorted
        ((SortedMap.find?_eq_some_iff_mem ..).mp sch.ghost) valid.separated.threads
      exact ⟨_,joined⟩)) slots root
  obtain ⟨spent,foot,join⟩ := PCM.op_assoc_left slots root
  have safe {small} (sub : Factor g.poolWorld small) (sum : PCM.op spent small = some g.globalWorld) :=
    complement free valid sub sum ⟨_,(PCM.op_comm ..).trans foot⟩ ⟨_,foot⟩
  have kept : ∃ rest, Protected g c.tid tg fw rest ∧ Avoid l rest := by
    refine enclose sch join ?_
    intro tail sum
    obtain ⟨rest,pair,full⟩ := PCM.op_assoc_right sum valid.separated.total
    exact ⟨rest,⟨_,pair⟩,safe ⟨_,(PCM.op_comm ..).trans pair⟩ full⟩
  obtain ⟨rest,pr,avoid⟩ := kept
  have max : h.maxView = s.heap.maxView := by rw [f.same]; rfl
  have views := sch.ctx.views
  refine ⟨f,?_⟩
  refine commitBaseExact (addr := s.nextAddr) sch (post f (avoid.factor pr.localPart)) ?_
    (fun x y => Expand l b.size stack y x) (fun d j k => d.frame k j)
    ⟨mid,slots,root⟩ ?_ (fun d => d.atomic.mp)
    ⟨views.release,views.current,by rw [max]; exact views.acquire⟩ pr (f.kept avoid)
    (fun old => f.saved (t := t) rfl rfl rfl old (fun a m => avoid.factor (pr.saved a m)))
    (by rw [max]; exact View.refl _) (by rw [f.same]; exact fun _ m _ => m) ?_
    (fun d => f.bytes (d.readable views.readable))
  · intro wf
    have eq := wf.used
    rw [Nat.add_assoc] at eq
    change used = hwStackBytes stk + _ + _
    rw [Nat.add_assoc]
    exact usage _ eq
  · intro r sum
    obtain ⟨m,hit,_⟩ := PCM.op_assoc_right join sum
    exact ⟨m,hit⟩
  intro gw d sub log ext hist
  have old := valid.heap log ext hist
  obtain ⟨listed,water⟩ := releasedList free old.consistent
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old.heap.statics).1).2
  have empty : Avoid l gw := by
    obtain ⟨m,a,z⟩ := d
    obtain ⟨_,eq,full⟩ := PCM.op_assoc_left a z
    cases foot.symm.trans eq
    exact safe sub full
  have keys : FreshKeys s.nextTid s.threads gw := by
    apply old.toFreshKeys.change
    intro k hk
    exact (d.outside k (by intro hit; cases hit <;> cases hk)).symm
  refine f.heap sch.ctx.index old (keys.insert sch.get rfl) (f.restrict d empty listed old.heap)
    (fun v => (d.outside (.feat v) (by intro h; cases h)).symm) (d.loans.mpr old.loans)
    d.atomic.mp ?_ (Nat.le_refl _) (water.symm ▸ old.water)
  intro j u obj hit
  have bad := d.atomic.mp hit
  rw [empty _ (.slot j)] at bad; cases bad

private theorem releaseGhost (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},adjusted t next stk used,.free l stack))
    (free : Released p.wordWidth s.heap l b stack h)
    (e : Expand l b.size stack fw tg.frameWorld)
    (post : Frame p g s.heap h l → Avoid l fw →
      Updated p g h (adjusted t next stk used) tg.toActivation (adjusted t next stk used) y tg.inst fw)
    (usage : ∀ tail, t.stackUsed = hwStackBytes t.hwStack + tail → used = hwStackBytes stk + tail) :
    Witness p types env g s c (resumed t next) ft limit op := by
  suffices Post p types env g s c tg h s.nextAddr (adjusted t next stk used)
      (fun x y => Expand l b.size stack y x) by
    refine this.finish sch run (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (shrinkFlow ..) (releaseAccess sch free e) ?_
    intro g' log
    have raw : s.heap.raw.freeBlock l = some h.raw := ViewHeap.projectRawHeap_freeBlock free.freed
    have msgs : h.msgs = s.heap.msgs := by rw [free.same]
    refine ⟨?_,Nat.le_refl _,log,free.consistent.ordered,.inr (.inr (.inl ⟨l,stack,rfl,raw,msgs⟩))⟩
    change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    rw [RawHeap.freeBlock,free.block] at raw
    dsimp only at raw
    rw [ite_eq_left ⟨free.alive,free.dynamic⟩] at raw
    rw [← Option.some.inj raw]
    exact Nat.le_refl _
  exact (releaseInstalled sch free e post usage).2.post

theorem release (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},adjusted t next stk used,.free l stack))
    (free : Released p.wordWidth s.heap l b stack h)
    (e : Expand l b.size stack fw tg.frameWorld)
    (post : Frame p g s.heap h l → Avoid l fw →
      Updated p g h (adjusted t next stk used) tg.toActivation (adjusted t next stk used) y tg.inst fw)
    (usage : ∀ tail, t.stackUsed = hwStackBytes t.hwStack + tail → used = hwStackBytes stk + tail) :
    Result p types s c (resumed t next) ft limit op :=
  Witness.result sch (releaseGhost sch run free e post usage)

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l : Nat}
  {h : ViewHeap} {b : AllocBlock} {stack : Bool} {fw : WorldPerm} {op : MemOp}
  {stk : List (Loc × Nat)} {used : Nat}

theorem consumed (sch : Scheduled p types env ft g s c t tg next y)
    (f : Frame p g s.heap h l) (avoid : Avoid l fw)
    (wf : CtxWf y)
    (res : Resources p g s.heap t.tid t.frameId t.curView tg.inst (y.liveCaps.map Prod.snd) fw)
    (names : y.names = tg.ctx.names) (joins : y.joins = tg.ctx.joins)
    (loop : y.loop = tg.ctx.loop) (vs : y.vs = tg.ctx.vs)
    (kept : ∀ k v fn σ, y.cap k = some (.threadHandle v fn σ) →
      tg.ctx.cap k = some (.threadHandle v fn σ))
    (cl : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (st : StackMatches tg.inst y stk) :
    Updated p g h (adjusted t next stk used) tg.toActivation (adjusted t next stk used) y tg.inst fw := by
  have act := sch.ctx.act
  have vals (j) : y.val j = tg.ctx.val j := by rw [Ctx.val,vs]; rfl
  refine ⟨Same.refl _,View.refl _,View.refl _,wf,joins,loop,fun _ _ _ _ get => ⟨kept _ _ _ _ get,rfl⟩,
    act.realizes,?_,?_,?_,f.caps res avoid,st,.same vs names⟩
  · intro j v hit; rw [names]; exact act.valsClosed _ _ ((vals j).symm.trans hit)
  · intro j cap hit; rw [names]; exact cl _ _ hit
  intro j v hit
  obtain ⟨z,get,sat,vis⟩ := act.regsSat _ _ ((vals j).symm.trans hit)
  exact ⟨z,get,f.value sat,f.visible vis⟩

private theorem freeStepGhost {base mem} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.freeCell r base mem) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.freeCell r base mem) := by
  obtain ⟨l,b,h,rest,mid,run,free,wf,res,slots,root⟩ := freeCellCore sch.ctx edge
  refine releaseGhost (stk := t.hwStack) (used := t.stackUsed) sch (run limit c) free
    (fw := rest) ⟨mid,slots,root⟩ ?_ (fun _ => id)
  intro f avoid
  obtain ⟨⟨cap,x⟩,tk,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  obtain ⟨_,_,use⟩ := option_bind_some run
  have tm := Ctx.useC_iff.mp use
  have edit := (EditOk.take tk trivial).trans (EditOk.take tm trivial)
  exact consumed sch f avoid wf res edit.names edit.joins edit.loop edit.vs
    (fun _ _ _ _ z => takeOld tk (takeOld tm z))
    (fun _ _ z => sch.ctx.act.capsClosed _ _ (takeOld tk (takeOld tm z)))
    (edit.stack sch.ctx.act.stack)

theorem freeStep {base mem} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.freeCell r base mem) = some y) :
    Result p types s c (resumed t next) ft limit (.freeCell r base mem) :=
  Witness.result sch (freeStepGhost sch edge)

theorem noFrame {x : Ctx} {k a u d n c prev z} {tid frame v}
    (res : Resources p g h tid frame v i (x.liveCaps.map Prod.snd) fw) (avoid : Avoid l fw)
    (get : x.cap k = some (.stackFrame c lo u d n a prev z)) (key : i.evalNom .cell c = some l) : False := by
  obtain ⟨w,vis,fac⟩ := Phi.hidden (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr get)) res
  cases vis with
  | flat den _ _ _ =>
    rw [denoteFlatCap,key] at den; cases den
    have bad := (avoid.factor fac) _ .stack
    rw [WorldPerm.stackFramePerm,SortedFinMap.lookup_singleton_eq] at bad
    cases bad

theorem beforeTop {n d j m} (get : listGet ((l,n)::stk).reverse d = some (j,m))
    (ne : j ≠ l) : listGet stk.reverse d = some (j,m) := by
  rw [listGet_eq,List.reverse_cons] at get
  rw [listGet_eq]
  by_cases lt : d < stk.reverse.length
  · rw [List.getElem?_append_left lt] at get; exact get
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at get
  generalize d - stk.reverse.length = a at get
  cases a with
  | zero => cases get; exact False.elim (ne rfl)
  | succ a => rw [List.getElem?_eq_none (Nat.succ_le_succ (Nat.zero_le a))] at get; cases get

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l : Nat}
  {h : ViewHeap} {fw : WorldPerm} {stk : List (Loc × Nat)}

theorem beforePush {n d j m} (get : listGet stk.reverse d = some (j,m)) :
    d < stk.length ∧ listGet ((l,n)::stk).reverse d = some (j,m) := by
  rw [listGet_eq] at get
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [listGet_eq,List.reverse_cons,List.getElem?_append_left lt]
  exact ⟨by rw [List.length_reverse] at lt; exact lt,get⟩

theorem takeInfo {k u} (take : x.take k = some (u,y)) :
    y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧ y.vs = x.vs := by
  obtain ⟨_,_,eq⟩ := option_bind_some take; cases eq; exact ⟨rfl,rfl,rfl,rfl⟩

theorem topInfo {k d a} (bind : x.bindC k (.stackTop d a) = some y) :
    y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧ y.vs = x.vs := by
  obtain ⟨_,_,run⟩ := option_bind_some bind
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem popStepGhost {top frame mem j} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.popStack r top frame mem j) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.popStack r top frame mem j) := by
  obtain ⟨l,b,h,n,stk,rest,mid,pre,stack,run,free,wf,res,slots,root,hit⟩ := popStackCore sch.ctx edge
  change t.hwStack = (l,n)::stk at stack
  refine releaseGhost (stk := stk) (used := t.stackUsed-n) sch (run limit c) free
    (fw := rest) ⟨mid,slots,root⟩ ?_ ?_
  · intro f avoid
    obtain ⟨⟨cap,x⟩,tk,run⟩ := option_bind_some edge
    cases cap <;> try contradiction
    rename_i cell low high depth bytes al prev sv
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨z,ht,run⟩ := option_bind_some run
    obtain ⟨z',hm,bind⟩ := option_bind_some run
    have tt := Ctx.useC_iff.mp ht
    have tm := Ctx.useC_iff.mp hm
    have act := sch.ctx.act
    have w := Ctx.take_wf (Ctx.take_wf (Ctx.take_wf act.context tk) tt) tm
    cases Option.some.inj ((Ctx.bindC_cap_same bind w.floor).symm.trans hit)
    have old {k cap} (get : y.cap k = some cap) :
        cap = .stackTop stk.length pre ∨ tg.ctx.cap k = some cap :=
      (from_bind w bind get).imp_right (fun g => takeOld tk (takeOld tt (takeOld tm g)))
    obtain ⟨a,b,c,d⟩ := takeInfo tk
    obtain ⟨a',b',c',d'⟩ := takeInfo tt
    obtain ⟨a'',b'',c'',d''⟩ := takeInfo tm
    obtain ⟨a₃,b₃,c₃,d₃⟩ := topInfo bind
    refine consumed sch f avoid wf res (a₃.trans (a''.trans (a'.trans a)))
      (b₃.trans (b''.trans (b'.trans b))) (c₃.trans (c''.trans (c'.trans c)))
      (d₃.trans (d''.trans (d'.trans d))) (fun _ _ _ _ get =>
        (old get).resolve_left (by intro bad; cases bad)) ?_ ?_
    · intro k cap get
      rcases old get with rfl|prior
      · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (act.capsClosed _ _ (Ctx.take_inv tk).1)).1).2
      exact act.capsClosed _ _ prior
    have st : StackMatches tg.inst tg.ctx ((l,n)::stk) := stack ▸
      (show StackMatches tg.inst tg.ctx t.hwStack from act.stack)
    refine ⟨?_,?_,?_⟩
    · intro k d sv get
      cases wf.unique_top get hit
      cases get.symm.trans hit; rfl
    · intro k cell low high d m al prev sv get
      obtain ⟨j,key,atJ⟩ := st.2.1 _ _ _ _ _ _ _ _ _
        ((old get).resolve_left (by intro bad; cases bad))
      exact ⟨j,key,beforeTop atJ (fun eq => noFrame res avoid get (eq ▸ key))⟩
    intro d loc m get
    obtain ⟨lt,atD⟩ := beforePush (l := l) (n := n) get
    obtain ⟨k,cell,low,high,al,prev,sv,cap,key⟩ := st.2.2 _ _ _ atD
    refine ⟨k,cell,low,high,al,prev,sv,?_,key⟩
    have neq : k ≠ frame := by
      intro eq; subst k
      cases cap.symm.trans (Ctx.take_inv tk).1
      exact Nat.lt_irrefl _ lt
    have edit := EditOk.take tm trivial
    have cap' := (Ctx.take_cap_ne tk neq).trans cap
    have neq' : k ≠ top := by intro eq; subst k; cases cap'.symm.trans (Ctx.take_inv tt).1
    have cap'' := edit.kept _ _ ((Ctx.take_cap_ne tt neq').trans cap') id
    have klt := (Ctx.cap_bounds cap'').2
    rw [← (Ctx.bindC_inv bind).1] at klt
    exact (Ctx.bindC_cap_ne bind (Nat.ne_of_lt klt)).trans cap''
  intro tail eq
  rw [stack,hwStackBytes,List.map_cons,List.sum_cons,Nat.add_assoc] at eq
  rw [eq,Nat.add_sub_cancel_left]; rfl

theorem popStep {top frame mem j} (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.popStack r top frame mem j) = some y) :
    Result p types s c (resumed t next) ft limit (.popStack r top frame mem j) :=
  Witness.result sch (popStepGhost sch edge)

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l n al addr : Nat}
  {h : ViewHeap} {op : MemOp} {len ptr ar : Nat}

theorem Expand.fit {small big w m : WorldPerm} (e : Expand l n true small big)
    (avoid : Avoid l w) (sum : PCM.op small m = some w) : ∃ v, PCM.op big m = some v := by
  obtain ⟨mid,fst,snd⟩ := e
  obtain ⟨v,a,sl,root⟩ := avoid.expand n true
  obtain ⟨_,eq,rest⟩ := PCM.op_assoc_left sum sl
  cases fst.symm.trans eq
  obtain ⟨_,eq,rest⟩ := PCM.op_assoc_left rest root
  cases snd.symm.trans eq
  exact ⟨v,rest⟩

private theorem expandFlow (fresh : l = s.heap.raw.nextLoc) :
    Flow s (.alloc l addr n true) (Expand l n true) := by
  constructor
  · intro a b e k slot stk _
    exact e.other k (stk l) (fun j _ => slot l j)
  · intro a b e j i lt _
    have ne : j ≠ l := fun eq => Nat.ne_of_lt lt (eq.trans fresh)
    exact e.outside _ (by intro hit; cases hit; exact ne rfl)
  · exact fun e => e.atomic.mp
  intro a b e k tracked ne
  left
  rw [e.outside k (by
    intro hit
    cases hit <;> try contradiction
    exact Nat.ne_of_lt tracked fresh)]
  exact ne

private theorem allocationInstalled (sch : Scheduled p types env ft g s c t tg next y)
    (res : Reserved p.wordWidth s addr n al l h)
    (post : ∀ {fw}, Frame p g s.heap h l → Avoid l g.globalWorld →
      Expand l n true tg.frameWorld fw →
      Updated p g h (adjusted t next ((l,paddedStackBytes n al)::t.hwStack)
        (t.stackUsed+paddedStackBytes n al)) tg.toActivation
        (pushed (resumed t next) len ptr ar l n al) y i fw) :
    Frame p g s.heap h l ∧ ∃ fw, Expand l n true tg.frameWorld fw ∧
      Installed p types env g s c tg h (max s.nextAddr (addr+n))
        (pushed (resumed t next) len ptr ar l n al) (Expand l n true) y i fw := by
  have valid := sch.ctx.valid
  have avoid := Avoid.fresh sch.ctx.heap.heap res.fresh
  obtain ⟨fw,e⟩ := (avoid.factor (frameFactor sch)).expand n true
  have f : Frame p g s.heap h l := by
    refine ⟨sch.ctx.heap.consistent,res.edit,?_⟩
    intro pid pe get w mem
    obtain ⟨_,_,sum,_⟩ := ConcStateWf.pool_disjoint_world valid get mem
    exact (avoid.factor ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩).factor ⟨_,sum⟩
  have pr : Protected g c.tid tg tg.frameWorld g.globalWorld := by
    obtain ⟨_,hit,_,_,thread,_⟩ := SoundnessEffect.at_thread valid sch.get (packLogExt_refl _)
    rw [sch.ghost] at hit; cases hit
    have body := thread.body
    rw [ThreadBodyWf,sch.active] at body
    have fac := SoundnessEffect.thread_fac valid sch.ghost
    exact ⟨frameFactor sch,fun z m => SoundnessEffect.Factor.frame fac body.2.2.2.2.2.2
      (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m)),
      fun _ _ _ ga => SoundnessEffect.thread_fac valid ga⟩
  have maxEq : h.maxView = s.heap.maxView := by rw [f.same]; rfl
  have views := sch.ctx.views
  refine ⟨f,fw,e,?_⟩
  refine commitBaseExact sch (post f avoid e) ?_ (Expand l n true) Expand.frame e
    (fun _ sum => e.fit avoid sum) (fun d => d.atomic.mpr)
    ⟨views.release,views.current,by rw [maxEq]; exact views.acquire⟩ pr (f.kept avoid)
    (fun old => f.saved (t := t) rfl rfl rfl old (fun a m => avoid.factor (pr.saved a m)))
    (by rw [maxEq]; exact View.refl _) (by rw [f.same]; exact fun _ m _ => m) ?_
    (fun d => d.allocate res sch.ctx.heap.consistent views.readable)
  · intro wf
    change t.stackUsed + paddedStackBytes n al =
      hwStackBytes ((l,paddedStackBytes n al)::t.hwStack) + _ + _
    rw [wf.used,hwStackBytes,hwStackBytes,List.map_cons,List.sum_cons,
      Nat.add_comm _ (paddedStackBytes n al),Nat.add_assoc,Nat.add_assoc]
    exact (Nat.add_assoc ..).symm
  intro gw d _ log ext hist
  have old := valid.heap log ext hist
  have keys : FreshKeys s.nextTid s.threads gw := by
    apply old.toFreshKeys.change
    intro k hk
    exact (d.outside k (by intro hit; cases hit <;> cases hk))
  refine f.heap sch.ctx.index old (keys.insert sch.get rfl) (f.extend d res old.heap)
    (fun v => d.outside (.feat v) (by intro h; cases h)) (d.loans.mp old.loans)
    d.atomic.mpr ?_ (Nat.le_max_left ..) res.water
  intro j u obj hit; rw [avoid _ (.slot j)] at hit; cases hit

private theorem allocationGhost (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
        pushed (resumed t next) len ptr ar l n al,.alloc l addr n true))
    (res : Reserved p.wordWidth s addr n al l h)
    (post : ∀ {fw}, Frame p g s.heap h l → Avoid l g.globalWorld →
      Expand l n true tg.frameWorld fw →
      Updated p g h (adjusted t next ((l,paddedStackBytes n al)::t.hwStack)
        (t.stackUsed+paddedStackBytes n al)) tg.toActivation
        (pushed (resumed t next) len ptr ar l n al) y i fw) :
    Witness p types env g s c (resumed t next) ft limit op := by
  suffices Post p types env g s c tg h (max s.nextAddr (addr+n))
      (pushed (resumed t next) len ptr ar l n al) (Expand l n true) by
    refine this.finish sch run (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (expandFlow res.key)
        ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,?_,
          (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩ ?_
    · rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
    intro g' log
    have raw : s.heap.raw.allocBlock p.wordWidth addr n al true = some (l,h.raw) :=
      ViewHeap.projectRawHeap_allocBlock res.alloc
    have msgs : h.msgs = s.heap.msgs := by rw [res.same]
    refine ⟨?_,Nat.le_refl _,log,res.consistent.ordered,.inr (.inl ⟨l,addr,n,al,true,rfl,raw,msgs⟩)⟩
    change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    rw [(RawHeap.alloc_fresh raw).2.2.1,res.key]
    exact Nat.le_succ _
  obtain ⟨_,_,_,out⟩ := allocationInstalled sch res post
  exact out.post

theorem allocation (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
        pushed (resumed t next) len ptr ar l n al,.alloc l addr n true))
    (res : Reserved p.wordWidth s addr n al l h)
    (post : ∀ {fw}, Frame p g s.heap h l → Avoid l g.globalWorld →
      Expand l n true tg.frameWorld fw →
      Updated p g h (adjusted t next ((l,paddedStackBytes n al)::t.hwStack)
        (t.stackUsed+paddedStackBytes n al)) tg.toActivation
        (pushed (resumed t next) len ptr ar l n al) y i fw) :
    Result p types s c (resumed t next) ft limit op :=
  Witness.result sch (allocationGhost sch run res post)

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {l n al addr top depth prev cell low high sv len ptr ar : Nat}
  {h : ViewHeap} {rest : WorldPerm} {z : Ctx}

theorem topTaken (ctx : Context p types env ft g s t a w) (f : Frame p g s.heap h l)
    (avoid : Avoid l g.globalWorld) (fac : Factor a.frameWorld g.globalWorld)
    (tk : a.ctx.take top = some (.stackTop depth prev,x))
    (op : PCM.op (.stackTopPerm t.tid t.frameId) rest = some a.frameWorld) :
    Local p g h t (startAt a x rest) t x a.inst := by
  obtain ⟨names,_,_,vs⟩ := takeInfo tk
  have act := ctx.act
  obtain ⟨_,r,tok,tail,sum⟩ := extractCap tk act.resources
  have eq : r = rest := by
    cases tok with
    | flat den _ _ _ =>
      cases den
      apply SortedFinMap.ext
      intro k
      refine WorldPerm.lookup_cancel_of_isCancel ?_ ((PCM.op_comm ..).trans sum)
        ((PCM.op_comm ..).trans op)
      rw [WorldPerm.stackTopPerm,SortedFinMap.lookup_singleton]
      split <;> trivial
  subst r
  have vals (k) := takeVal tk k
  refine ⟨.refl _,View.refl _,View.refl _,fun _ _ _ => rfl,Ctx.take_wf act.context tk,rfl,rfl,
    fun _ => rfl,fun _ => rfl,act.realizes,?_,?_,?_,
    f.caps tail (avoid.factor ((show Factor rest a.frameWorld from
      ⟨_,(PCM.op_comm ..).trans op⟩).trans fac)),?_,by change x.vs.size ≤ x.vs.size; exact Nat.le_refl _,.refl ..⟩
  · intro j v hit; rw [names]; exact act.valsClosed _ _ ((vals j).symm.trans hit)
  · intro j cap hit; rw [names]; exact act.capsClosed _ _ (takeOld tk hit)
  · intro j v hit
    obtain ⟨z,get,sat,vis⟩ := act.regsSat _ _ ((vals j).symm.trans hit)
    exact ⟨z,get,f.value sat,f.visible vis⟩
  refine ⟨fun _ _ _ hit => act.stack.1 _ _ _ (takeOld tk hit),
    fun _ _ _ _ _ _ _ _ _ hit => act.stack.2.1 _ _ _ _ _ _ _ _ _ (takeOld tk hit),?_⟩
  intro d loc m get
  obtain ⟨k,c,lo,hi,al,prev,sv,cap,key⟩ := act.stack.2.2 _ _ _ get
  have ne : k ≠ top := by intro eq; subst k; cases cap.symm.trans (Ctx.take_inv tk).1
  exact ⟨k,c,lo,hi,al,prev,sv,(Ctx.take_cap_ne tk ne).trans cap,key⟩

theorem stackValues (loc : Local p g h t a t x i)
    (res : Reserved p.wordWidth s addr n al l h)
    (fresh : x.fresh {cells := [cell],pos := [low,high]} = some z)
    (bind : z.bindVs [len,ptr,ar] [.len 1 (.var low) (.var high),
      .ptr byte (.cell cell) (.var low) (.var high),.align cell (.var low) al] = some y) :
    Local p g h t a (stackRegs t len ptr ar l n) y (stackInst i cell low high l n) ∧
    y.names = expand x.names [cell] [low,high] := by
  obtain ⟨st,id,first,last,closed,cl,ch⟩ := stackFresh (l := l) fresh i n
  have freshLoc := localFresh loc fresh st (((Defined.refl _).insert low 0).insert high n)
    ((Defined.refl _).insert cell l)
  obtain ⟨x₁,x₂,b₁,b₂,b₃,e₁,e₂⟩ := bindThree bind
  have bound := Nat.lt_of_le_of_lt (Nat.le_add_left n addr) res.small
  have num : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le bound p.wordWidth.maxAddr_le_u64)
  have firstLoc := freshLoc.set (w := .word (UInt64.ofNat n)) b₁ (closedLen.mpr ⟨cl,ch⟩)
    ⟨0,first,by rw [num,Nat.one_mul,Nat.zero_add]; exact last,Nat.zero_lt_one,
      by rw [num,Nat.one_mul,Nat.zero_add]; exact bound⟩ trivial
  have second := firstLoc.set (w := .ptr l 0) b₂ (by
    rw [e₁]; exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,closed⟩,
      Bool.and_eq_true_iff.mpr ⟨cl,ch⟩⟩)
    ⟨_,n,1,1,res.found,id,first,last,Nat.zero_le _,Nat.le_refl _,rfl,Nat.mod_one _,rfl,
      Nat.zero_lt_one,Nat.mod_one _⟩ trivial
  refine ⟨second.set (w := .zeroSlot) b₃ (by rw [e₂]; exact Bool.and_eq_true_iff.mpr ⟨closed,cl⟩)
    ⟨l,0,id,first,_,res.found,res.positive,res.aligned⟩ trivial,?_⟩
  obtain ⟨_,_,eq⟩ := option_bind_some b₃; cases eq
  exact e₂.trans (freshPositions fresh).1

end ReleaseFrame


namespace ReleaseFrame
open Transfer
variable {cell low high sv len ptr ar : Nat} {n al l top j frame mem prev : Nat}
  {h : ViewHeap} {rest fw : WorldPerm} {z : Ctx}

theorem stackClosed {cap : C} (cl : cap.closedIn x.names = true) :
    cap.closedIn (enterScope x cell low high sv).names = true := by
  have keep {r} (mem : x.names.memNom .stack r = true) :
      (enterScope x cell low high sv).names.memNom .stack r = true :=
    containsNat.mpr (.tail _ (containsNat.mp mem))
  cases cap <;> try exact cl
  case stackTop => exact keep cl
  case stackFrame =>
    obtain ⟨pre,z⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨r,p⟩ := Bool.and_eq_true_iff.mp pre
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨r,keep p⟩,keep z⟩

theorem stackShape {ids cs}
    (bind : x.bindCs ids cs = some y) :
    y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧ y.vs = x.vs := by
  obtain ⟨_,_,run⟩ := option_bind_some bind
  clear bind
  generalize ids.zip cs = args at run
  induction args generalizing x with
  | nil => cases run; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,_,step⟩ := option_bind_some step
    have out := ih tail
    cases ty : a.2 <;> rw [ty] at step <;> first | (cases step; exact out) | skip
    obtain ⟨_,_,eq⟩ := option_bind_some step
    cases eq; exact out

theorem stackEnd
    (tk : a.ctx.take top = some (.stackTop t.hwStack.length prev,x))
    (old : a.ctx.names.memNom .stack prev = true)
    (loc : Local p g h t (startAt a x rest) (stackRegs t len ptr ar l n) z i)
    (names : z.names = expand x.names [cell] [low,high])
    (key : i.evalNom .cell cell = some l)
    (bind : (enterScope z cell low high sv).bindCs [j,frame,mem] [.stackTop (t.hwStack.length+1) sv,
      .stackFrame cell (.var low) (.var high) t.hwStack.length (paddedStackBytes n al) al prev sv,
      .mem byte cell (.var low) (.var high) .uninit] = some y)
    (wf : CtxWf y)
    (root : PCM.op (.stackTopPerm t.tid t.frameId) rest = some a.frameWorld)
    (owned : Resource p g h t.tid t.frameId t.curView i
      (.stackFrame cell (.var low) (.var high) t.hwStack.length (paddedStackBytes n al) al prev sv)
      (.stackFramePerm l))
    (bytes : Resource p g h t.tid t.frameId t.curView i
      (.mem byte cell (.var low) (.var high) .uninit) (slotRange l 0 n .uninit))
    (e : Expand l n true a.frameWorld fw) :
    Updated p g h {t with hwStack := (l,paddedStackBytes n al)::t.hwStack,stackUsed := t.stackUsed+paddedStackBytes n al} a (pushed t len ptr ar l n al) y i fw := by
  obtain ⟨eq,joins,loop,vs⟩ := stackShape bind
  have perm := (Ctx.bindCs_liveCaps bind loc.context.floor).2
  have topAt : y.cap j = some (.stackTop (t.hwStack.length+1) sv) :=
    Ctx.mem_liveCaps.mp (permForward perm.symm (.head _))
  have frameAt : y.cap frame = some (.stackFrame cell (.var low) (.var high) t.hwStack.length
      (paddedStackBytes n al) al prev sv) :=
    Ctx.mem_liveCaps.mp (permForward perm.symm (.tail _ (.head _)))
  have prevCl : z.names.memNom .stack prev = true := by
    rw [names,(takeInfo tk).1]; exact old
  have vals (k) : y.val k = z.val k := by rw [Ctx.val,vs]; rfl
  have earlier {k v} (get : z.cap k = some v) : y.cap k = some v :=
    Ctx.mem_liveCaps.mp (permForward perm.symm (.tail _ (.tail _ (.tail _ (Ctx.mem_liveCaps.mpr get)))))
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,View.refl _,View.refl _,wf,
    joins.trans (loc.joins.trans (takeInfo tk).2.1),loop.trans (loc.loop.trans (takeInfo tk).2.2.1),
    ?_,loc.realizes,?_,?_,fun k v get => loc.values k v ((vals k).symm.trans get),?_,?_,
    (ScopeStep.same (takeInfo tk).2.2.2 (takeInfo tk).1).trans
      (loc.scope.trans ⟨fun k _ h => (vals k).trans h,
        by
          rw [eq]
          have inc := ScopeIncl.add z.names .stack sv
          exact ⟨inc.noms,inc.pos,inc.shares⟩,(InstStable.refl ..).keeps⟩)⟩
  · intro k v fn σ get
    have m := permForward perm (Ctx.mem_liveCaps.mpr get)
    iterate 3 first | (cases m; rename_i m)
    exact ⟨takeOld tk ((loc.caps _).symm.trans (Ctx.mem_liveCaps.mp m)),loc.handles _⟩
  · intro k v get
    have cl := loc.valsClosed _ _ ((vals k).symm.trans get)
    rw [eq]; cases v <;> exact cl
  · intro k cap get
    rw [eq]
    have m := permForward perm (Ctx.mem_liveCaps.mpr get)
    have new : (enterScope z cell low high sv).names.memNom .stack sv = true :=
      z.names.memNom_add_same .stack sv
    have cellOk : z.names.memNom .cell cell = true := by
      rw [names]; exact containsNat.mpr (.head _)
    have left : z.names.closedPosExpr (.var low) = true := by
      rw [names]; exact containsNat.mpr (.head _)
    have right : z.names.closedPosExpr (.var high) = true := by
      rw [names]; exact containsNat.mpr (.tail _ (.head _))
    cases m with
    | head => exact new
    | tail _ m =>
      cases m with
      | head =>
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨cellOk,Bool.and_eq_true_iff.mpr ⟨left,right⟩⟩,
            containsNat.mpr (.tail _ (containsNat.mp prevCl))⟩,new⟩
      | tail _ m =>
        cases m with
        | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
            ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cellOk,Bool.and_eq_true_iff.mpr ⟨left,right⟩⟩⟩,rfl⟩
        | tail _ m =>
          have prior : z.cap k = some cap := Ctx.mem_liveCaps.mp m
          exact stackClosed (loc.capsClosed _ _ prior)
  · obtain ⟨m,sl,fr⟩ := e
    apply CapListVis_perm (projectCaps perm.symm)
    obtain ⟨tail,sub,sum⟩ := PCM.op_assoc_swap root sl
    obtain ⟨tail',sub',sum'⟩ := PCM.op_assoc_swap sum fr
    exact .cons (.flat rfl trivial trivial trivial) (.cons owned (.cons bytes loc.resources sub) sub') sum'
  refine ⟨?_,?_,?_⟩
  · intro k d v get
    cases wf.unique_top get topAt; cases get.symm.trans topAt; rfl
  · intro k c a b d m al' p q get
    have mem := permForward perm (Ctx.mem_liveCaps.mpr get)
    cases mem with
    | tail _ m =>
      cases m with
      | head =>
        refine ⟨l,key,?_⟩
        rw [listGet_eq,List.reverse_cons,List.getElem?_append_right
          (by rw [List.length_reverse]; exact Nat.le_refl _),List.length_reverse,Nat.sub_self]; rfl
      | tail _ m =>
        cases m with
        | tail _ m =>
          obtain ⟨j,key,atJ⟩ := loc.stack.2.1 _ _ _ _ _ _ _ _ _ (Ctx.mem_liveCaps.mp m)
          exact ⟨j,key,(beforePush atJ).2⟩
  intro d u m get
  rw [listGet_eq,List.reverse_cons] at get
  by_cases lt : d < t.hwStack.reverse.length
  · rw [List.getElem?_append_left lt,← listGet_eq] at get
    obtain ⟨k,c,a,b,al',p,q,cap,key⟩ := loc.stack.2.2 _ _ _ get
    exact ⟨k,c,a,b,al',p,q,earlier cap,key⟩
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at get
  have size := (List.getElem?_eq_some_iff.mp get).elim fun d _ => d
  have le : d ≤ t.hwStack.reverse.length := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ size))
  cases Nat.le_antisymm le (Nat.le_of_not_gt lt)
  rw [Nat.sub_self] at get
  cases get
  rw [List.length_reverse]
  exact ⟨frame,_,_,_,_,_,_,frameAt,key⟩

end ReleaseFrame


open ReleaseFrame in
private theorem pushStepGhost {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit n al cell low high sv len ptr ar top j frame mem}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.pushStack n al cell low high sv len ptr ar top j frame mem) = some y)
    (alloc : ∀ b, c.allocAddr = some b → (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true) :
    Witness p types env g s c (resumed t next) ft limit (.pushStack n al cell low high sv len ptr ar top j frame mem) := by
  have step := pushStack sch.ctx limit c (fun b eq _ _ => alloc b eq) edge
  dsimp only at step
  split at step
  · refine ⟨_,_,_,g,step,GhostStep.ofTerminal (fun bad => nomatch bad) (fun bad => nomatch bad)
      rfl (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (fun _ _ _ bad => nomatch bad) (fun _ _ _ _ bad => nomatch bad) (fun _ _ bad => nomatch bad)
      ?_ (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e) (fun _ _ _ _ _ bad => nomatch bad)
      (fun _ ne => SortedMap.find?_insert_ne _ _ ne) rfl rfl (Nat.le_refl _) sch.ctx.heap.consistent.ordered⟩
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  obtain ⟨l,h,x,z,z',depth,prev,rest,run,res,wf,tk,dep,prod,fresh,bind,finish,_,own,bytes,_⟩ := step
  subst depth
  refine allocationGhost (i := stackInst tg.inst cell low high l n) sch run res ?_
  intro fw f avoid e
  have start := topTaken sch.ctx f avoid (Transfer.frameFactor sch) tk prod
  obtain ⟨loc,names⟩ := stackValues start res fresh bind
  have key := (stackFresh (l := l) fresh tg.inst n).2.1
  exact stackEnd tk (sch.ctx.act.capsClosed _ _ (Ctx.take_inv tk).1) loc names key finish wf prod own bytes e

open ReleaseFrame in
theorem pushStep {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit n al cell low high sv len ptr ar top j frame mem}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.pushStack n al cell low high sv len ptr ar top j frame mem) = some y)
    (alloc : ∀ b, c.allocAddr = some b → (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true) :
    Result p types s c (resumed t next) ft limit (.pushStack n al cell low high sv len ptr ar top j frame mem) :=
  Witness.result sch (pushStepGhost sch edge alloc)


namespace Opening
open Completion
variable {Γ : NomScope} {u : Inst} {j : Inst} {e : PackEntry} {arm : PackArm} {q : NomQuant}

/-- Retain all defined projections of an opened witness and fill only its missing
indices from the ambient interpretation. -/
theorem completeMap (a b : SortedMap Nat Nat) :
    ∃ c, Defined a c ∧ ∀ k v, b.find? k = some v → c.find? k = some v := by
  suffices ∀ xs : List (Nat × Nat), ∃ c : SortedMap Nat Nat,
      (∀ k v, (k,v) ∈ xs → ∃ z, c.find? k = some z) ∧
      ∀ k v, b.find? k = some v → c.find? k = some v by
    obtain ⟨c,all,old⟩ := this a.entries
    exact ⟨c,fun k v hit => all k v ((SortedMap.find?_eq_some_iff_mem ..).mp hit),old⟩
  intro xs
  induction xs with
  | nil => exact ⟨b,fun _ _ h => (nomatch h),fun _ _ h => h⟩
  | cons z xs ih =>
    obtain ⟨c,all,old⟩ := ih
    rcases z with ⟨k,v⟩
    cases hit : c.find? k with
    | some n =>
      refine ⟨c,?_,old⟩
      intro r u m
      cases m with
      | head => exact ⟨n,hit⟩
      | tail _ m => exact all r u m
    | none =>
      refine ⟨c.insert k v,?_,?_⟩
      · intro r u m
        by_cases eq : r = k
        · subst r; exact ⟨_,SortedMap.find?_insert_same ..⟩
        rw [SortedMap.find?_insert_ne _ _ eq]
        cases m with
        | head => exact False.elim (eq rfl)
        | tail _ m => exact all _ _ m
      intro r u get
      have ne : r ≠ k := by intro eq; subst r; cases hit.symm.trans (old _ _ get)
      rw [SortedMap.find?_insert_ne _ _ ne]; exact old _ _ get

structure Ext (Γ : NomScope) (i j : Inst) : Prop where
  fixed : adopt (rebind i j.noms.cell j.pos j.noms.pack) j.noms.pool = j
  ids : ∀ sort r n, Γ.memNom sort r = true → i.evalNom sort r = some n → j.evalNom sort r = some n
  pos : ∀ r n, Γ.pos.contains r = true → i.pos.find? r = some n → j.pos.find? r = some n
  pools : Defined i.noms.pool j.noms.pool

theorem complete (st : InstStable Γ (enter i e arm q) i) (Δ : NomScope)
    {fq} (real : i.RealizesQuant fq) :
    ∃ j, Ext Γ i j ∧ Ext Δ (enter i e arm q) j ∧ j.RealizesQuant fq ∧
      ∀ k, j.evalNom .handle k = i.evalNom .handle k := by
  let a := enter i e arm q
  obtain ⟨cells,c₁,c₂⟩ := completeMap i.noms.cell a.noms.cell
  obtain ⟨pools,p₁,p₂⟩ := completeMap i.noms.pool a.noms.pool
  obtain ⟨packs,k₁,k₂⟩ := completeMap i.noms.pack a.noms.pack
  obtain ⟨pos,s₁,s₂⟩ := completeMap i.pos a.pos
  let j := adopt (rebind i cells pos packs) pools
  have keep (sort r n) (get : a.evalNom sort r = some n) : j.evalNom sort r = some n := by
    cases sort <;> first | exact get | exact c₂ _ _ get | exact p₂ _ _ get | exact k₂ _ _ get
  refine ⟨j,⟨rfl,?_,?_,p₁⟩,⟨rfl,fun s r n _ h => keep s r n h,fun r n _ h => s₂ r n h,
    fun r n h => ⟨n,p₂ r n h⟩⟩,⟨?_,?_,real.2.2⟩,fun _ => rfl⟩
  · intro s r n cl get; exact keep _ _ _ ((st.noms s r cl).trans get)
  · intro r n cl get; exact s₂ _ _ ((st.pos r cl).trans get)
  · intro sort r mem
    obtain ⟨n,get⟩ := real.1 sort r mem
    cases sort <;> first | exact ⟨n,get⟩ | exact c₁ _ _ get | exact p₁ _ _ get | exact k₁ _ _ get
  intro r mem
  obtain ⟨n,get⟩ := real.2.1 r mem
  exact s₁ _ _ get

theorem Ext.cells (f : Ext Γ i j) : Preserves Γ i j.noms.cell j.pos j.noms.pack := by
  refine ⟨fun cl hit => f.ids .pack _ _ cl hit,fun cl hit => f.ids .cell _ _ cl hit,?_⟩
  intro e v cl hit
  rw [Inst.evalPos] at hit ⊢
  cases eq : i.pos.find? e.baseVar <;> rw [eq] at hit <;> cases hit
  rw [show (rebind i j.noms.cell j.pos j.noms.pack).pos.find? e.baseVar = _ from f.pos _ _ cl eq]

private theorem Ext.pool (f : Ext Γ i j) :
    Extends Γ (rebind i j.noms.cell j.pos j.noms.pack) j.noms.pool :=
  ⟨fun r n cl hit => f.ids .pool r n cl hit,f.pools⟩

theorem Ext.value {v eff ty z} (f : Ext Γ i j) (cl : ValTy.closedIn Γ ty = true)
    (ok : GoodVal p g s.heap i v eff ty z) : GoodVal p g s.heap j v eff ty z := by
  have post := updateValues (h := s.heap) (g := g) f.cells cl ok.1 ok.2
  have val := f.pool.value (s := s) (g := g) cl post.1 post.2
  rw [f.fixed] at val
  exact val

theorem Ext.resources {cs tid frame v} (f : Ext Γ i j) (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : Resources p g s.heap tid frame v i cs w) :
    Resources p g s.heap tid frame v j cs w := by
  have caps := updateCaps (h := s.heap) (g := g) f.cells cl old
  suffices Resources p g s.heap tid frame v
      (adopt (rebind i j.noms.cell j.pos j.noms.pack) j.noms.pool) cs w by
    rw [f.fixed] at this; exact this
  clear old
  induction cs generalizing w with
  | nil => cases caps; exact .nil
  | cons a xs ih =>
    cases caps with
    | cons hd tl op =>
      exact .cons (f.pool.res (s := s) (g := g) (cl _ (.head _)) hd)
        (ih (fun _ m => cl _ (.tail _ m)) tl) op

end Opening


namespace Opening
variable {Γ Δ : NomScope} {q : NomQuant}

structure Wider (Γ Δ : NomScope) : Prop where
  names : ∀ {s n}, Γ.memNom s n = true → Δ.memNom s n = true
  pos : ∀ {l}, Γ.closedPosExpr l = true → Δ.closedPosExpr l = true
  shares : Δ.shares = Γ.shares

structure Binds (Δ : NomScope) (q : NomQuant) : Prop where
  names : ∀ s n, n ∈ q.toNomSet.get s → Δ.memNom s n = true
  pos : ∀ n ∈ q.pos, Δ.pos.contains n = true

theorem scopeOf (fr : x.fresh q = some y) : Wider x.names y.names ∧ Binds y.names q := by
  obtain ⟨_,ext,eq⟩ := Ctx.fresh_inv fr
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  rw [← Option.some.inj ext]
  refine ⟨⟨?_,fun h => containsNat.mpr (List.mem_append.mpr (.inr (containsNat.mp h))),rfl⟩,
    ?_,fun _ m => containsNat.mpr (List.mem_append.mpr (.inl m))⟩
  · intro s n cl
    cases s <;> exact containsNat.mpr (List.mem_append.mpr (.inr (containsNat.mp cl)))
  intro s n mem
  cases s <;> exact containsNat.mpr (List.mem_append.mpr (.inl mem))

theorem Wider.pool {pr} (f : Wider Γ Δ) (h : Γ.closedPoolRef pr = true) :
    Δ.closedPoolRef pr = true := by cases pr with
    | static => rfl
    | var => exact f.names h

theorem Wider.pools {ps} (f : Wider Γ Δ) (h : List.all ps Γ.closedPoolRef = true) :
    List.all ps Δ.closedPoolRef = true := allTrue.mpr fun _ m => f.pool (allTrue.mp h _ m)

theorem Wider.elem {ty : E} (f : Wider Γ Δ) (h : ty.closedIn Γ = true) : ty.closedIn Δ = true := by
  cases ty <;> first | rfl | exact f.pools h

theorem Wider.range {c} (f : Wider Γ Δ) (h : Closed Γ c lo hi = true) : Closed Δ c lo hi = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
  exact Bool.and_eq_true_iff.mpr ⟨f.names a,Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩

theorem Wider.val {v : V} (f : Wider Γ Δ) (h : v.closedIn Γ = true) : v.closedIn Δ = true := by
  cases v <;> try rfl
  case threadId => exact f.names h
  case ptr ty owner _ _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ty,o⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.elem ty,?_⟩,
      Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩
    cases owner <;> first | exact f.names o | exact f.pool o
  case closure =>
    obtain ⟨r,ps⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨f.pool r,allTrue.mpr fun _ m => f.pool (allTrue.mp ps _ m)⟩
  case packTag _ _ _ owner | packSlot _ _ _ _ _ owner =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨p,ps⟩ := Bool.and_eq_true_iff.mp a
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.names p,f.pools ps⟩,?_⟩
    cases owner <;> first | rfl | exact f.pool b
  case align =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨f.names a,f.pos b⟩
  all_goals
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨f.pos a,f.pos b⟩

theorem Wider.read {m : ReadPerm} (f : Wider Γ Δ) (h : m.closedIn Γ = true) : m.closedIn Δ = true := by
  cases m with
  | imm => rfl
  | share => rw [ReadPerm.closedIn,f.shares]; exact h

theorem Wider.mode {m : MemPerm} (f : Wider Γ Δ) (h : m.closedIn Γ = true) : m.closedIn Δ = true := by
  cases m <;> first | rfl | exact f.read h

theorem Wider.cap {v : C} (f : Wider Γ Δ) (h : v.closedIn Γ = true) : v.closedIn Δ = true := by
  cases v <;> try rfl
  case base => exact f.range h
  case brand | stackTop => exact f.names h
  case poolDead => exact f.pool h
  case «opaque» => rw [CapTy.closedIn,f.shares]; exact h
  case threadHandle =>
    simp only [CapTy.closedIn,NomScope.closedCallSubst,Bool.and_eq_true] at h ⊢
    obtain ⟨id,⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩⟩ := h
    rw [f.shares]
    exact ⟨f.names id,⟨⟨⟨⟨⟨⟨allTrue.mpr (fun z m => f.names (allTrue.mp cell z m)),
      allTrue.mpr (fun z m => f.pool (allTrue.mp pools z m))⟩,
      allTrue.mpr (fun z m => f.names (allTrue.mp brands z m))⟩,
      allTrue.mpr (fun z m => f.names (allTrue.mp packs z m))⟩,
      allTrue.mpr (fun z m => f.names (allTrue.mp handles z m))⟩,
      allTrue.mpr (fun z m => f.pos (allTrue.mp positions z m))⟩,shares⟩⟩
  all_goals obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  case pad | tagTok => exact Bool.and_eq_true_iff.mpr ⟨f.range a,f.mode b⟩
  case poolCap => exact Bool.and_eq_true_iff.mpr ⟨f.pool a,f.read b⟩
  case packCap => exact Bool.and_eq_true_iff.mpr ⟨f.names a,f.pools b⟩
  all_goals obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  case stackFrame => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.range c,f.names d⟩,f.names b⟩
  case mem => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.elem c,f.range d⟩,f.mode b⟩
  case reclaim =>
    obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp c
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨f.pool r,f.elem t⟩,f.range d⟩,f.mode b⟩
  case atomic ty _ _ _ _ =>
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,f.range d⟩,by rw [f.shares]; exact b⟩
    cases ty <;> first | rfl | exact f.pools c

end Opening


namespace Opening
open Transfer
variable {Γ Δ : NomScope} {q : NomQuant} {arm : PackArm} {ps : List PoolRef}
  {wits : ExistsWits} {A : Place} {k n : Nat}

structure Target (arm : PackArm) (Δ : NomScope) (A : Place) : Prop where
  cell : ∀ {k}, (scope arm).memNom .cell k = true → Δ.memNom .cell (A.cell k) = true
  pack : ∀ {k}, (scope arm).memNom .pack k = true → Δ.memNom .pack (A.pack k) = true
  pos : ∀ {l}, (scope arm).closedPosExpr l = true → Δ.closedPosExpr (A.pos l) = true
  pool : ∀ r, Δ.closedPoolRef (A.pool r) = true

theorem target (fr : Fresh Γ q) (names : Binds Δ q)
    (params : ps.all Δ.closedPoolRef = true) (ren : rename arm.existsQuant q = some wits) :
    Target arm Δ (caller i ps wits) := by
  obtain ⟨_,gd,eq⟩ := option_bind_some ren; cases eq
  obtain ⟨pre,np⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,nk⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨nc,_⟩ := Bool.and_eq_true_iff.mp pre
  constructor
  · intro c mem
    obtain ⟨r,m,get,_⟩ := assigned (fun _ => none) .empty (Nat.beq_eq.mp nc)
      (fr.names .cell).1 (containsNat.mp mem)
    dsimp only [caller,armSub,CallSubst.substCell,ExistsWits.toCallSubst]
    rw [get]; exact names.names .cell r m
  · intro p mem
    obtain ⟨r,m,get,_⟩ := assigned (fun _ => none) .empty (Nat.beq_eq.mp nk)
      (fr.names .pack).1 (containsNat.mp mem)
    dsimp only [caller,armSub,CallSubst.substPack,ExistsWits.toCallSubst]
    rw [get]; exact names.names .pack r m
  · intro l mem
    obtain ⟨r,m,get,_⟩ := assigned (fun _ => none) .empty (Nat.beq_eq.mp np)
      fr.positions.1 (containsNat.mp mem)
    dsimp only [caller,PosExpr.substPos]
    rw [zipLookup PosExpr.var get]; exact shiftClosed (lo := .var r) (names.pos r m) _
  intro r
  cases r with
  | static => rfl
  | param j =>
    dsimp only [caller,armPool,PackPool.inst]
    rw [listGet_eq]
    cases get : ps[j]? with
    | none => rfl
    | some t => exact allTrue.mp params _ (List.mem_of_getElem? get)
  | «local» j =>
    dsimp only [caller,armPool,PackPool.inst]
    generalize arm.existsQuant.pools = xs
    suffices ∀ xs ys : List Nat, (∀ v ∈ ys, Δ.memNom .pool v = true) →
        Δ.closedPoolRef (((xs.zip (ys.map PoolRef.var)).lookup j).getD .static) = true from
      this xs _ (names.names .pool)
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons a xs ih =>
      intro ys cl
      cases ys with
      | nil => rfl
      | cons b ys =>
        rw [List.map_cons,List.zip_cons_cons,List.lookup_cons]
        cases j == a
        · exact ih ys (fun v m => cl v (.tail _ m))
        exact cl _ (.head _)

variable (f : Target arm Δ A)
include f

theorem Target.pools (xs : List PackPool) : (xs.map A.pool).all Δ.closedPoolRef = true :=
  allTrue.mpr fun _ m => by obtain ⟨_,_,rfl⟩ := mem_map_elim m; exact f.pool _

theorem Target.elem (ty : ElemTy PackPool) : (ty.mapPool A.pool).closedIn Δ = true := by
  cases ty <;> first | rfl | exact f.pools _

theorem Target.range (cl : Closed (scope arm) k lo hi = true) :
    Closed Δ (A.cell k) (A.pos lo) (A.pos hi) = true := by
  obtain ⟨c,b⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
  exact Bool.and_eq_true_iff.mpr ⟨f.cell c,Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩

theorem Target.val {v : ValTy PackPool}
    (cl : (v.mapPool (armRef n)).closedIn (scope arm) = true) :
    (A.val v).closedIn Δ = true := by
  cases v <;> try rfl
  case threadId => cases cl
  case ptr ty o _ _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.elem ty,?_⟩,
      Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩
    cases o with
    | cell => exact f.cell (Bool.and_eq_true_iff.mp a).2
    | pool => exact f.pool _
  case closure =>
    refine Bool.and_eq_true_iff.mpr ⟨f.pool _,allTrue.mpr ?_⟩
    intro z m
    obtain ⟨_,_,rfl⟩ := mem_map_elim m; exact f.pool _
  case packTag _ _ _ o | packSlot _ _ _ _ _ o =>
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨f.pack (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1,f.pools _⟩,?_⟩
    cases o <;> first | rfl | exact f.pool _
  case align =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨f.cell a,f.pos b⟩
  all_goals
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩

end Opening


namespace Opening
open Transfer
variable {Δ : NomScope} {q : NomQuant} {arm : PackArm} {ps : List PoolRef}
  {wits : ExistsWits} {A : Place} {k n : Nat} {vals zeros : List V} {caps : List C}
  {pd : PackDecl} {deps : List Bool}

theorem share {sh : ShareExpr} (h : sh.varsIn [] = true) : sh.varsIn Δ.shares = true := by
  apply allTrue.mpr
  intro t m
  have bad := allTrue.mp h t m; cases bad

theorem read {m : ReadPerm} (h : m.closedIn (scope arm) = true) : m.closedIn Δ = true := by
  cases m with
  | imm => rfl
  | share => exact share h

theorem mode {m : MemPerm} (h : m.closedIn (scope arm) = true) : m.closedIn Δ = true := by
  cases m <;> first | rfl | exact read h

theorem Target.cap {c : CapTy PackPool} (f : Target arm Δ A) (pk : c.packable = true)
    (cl : (c.mapPool (armRef n)).closedIn (scope arm) = true) :
    (A.cap c).closedIn Δ = true ∧ ordinary (A.cap c) := by
  cases c <;> try contradiction
  all_goals refine ⟨?_,trivial⟩
  case base => exact f.range cl
  case poolDead => exact f.pool _
  case «opaque» => exact share cl
  case effect | feat => rfl
  all_goals obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
  case pad | tagTok => exact Bool.and_eq_true_iff.mpr ⟨f.range a,mode b⟩
  case poolCap => exact Bool.and_eq_true_iff.mpr ⟨f.pool _,read b⟩
  case packCap => exact Bool.and_eq_true_iff.mpr ⟨f.pack a,f.pools _⟩
  all_goals obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  case mem => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.elem _,f.range d⟩,mode b⟩
  case reclaim =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨f.pool _,f.elem _⟩,f.range d⟩,mode b⟩
  case atomic ty _ _ _ _ =>
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,f.range d⟩,share b⟩
    cases ty <;> first | rfl | exact f.pools _

theorem depClosed {d v z} (cl : ValTy.closedIn Δ v = true) (dep : depVal d v = some z) :
    z.closedIn Δ = true := by
  cases v <;> try (cases dep; exact cl)
  case ptr _ o _ _ => cases o <;> cases dep <;> exact cl
  all_goals cases d <;> cases dep <;> exact cl

structure OutputsClosed (Δ : NomScope) (vals zeros : List V) (caps : List C) : Prop where
  values : ∀ v ∈ vals, v.closedIn Δ = true
  witnesses : ∀ v ∈ zeros, v.closedIn Δ = true
  capsOk : ∀ c ∈ caps, c.closedIn Δ = true ∧ ordinary c

theorem ownClosed (valid : validArm env pd arm = true)
    (f : Target arm Δ (caller i ps wits)) (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    OutputsClosed Δ vals zeros caps := by
  have inv := armInv run
  have cl := armClosed valid
  have val (v) (m : v ∈ arm.valTypes ++ arm.zeroValWits) :
      (armValue ps wits v).closedIn Δ = true := by
    rw [← callerVal i]; exact f.val (cl.1 v m).2
  constructor
  · intro v m
    obtain ⟨j,get⟩ := atMember m
    have lt : j < arm.valTypes.length := by
      rw [← inv.count]; exact (List.getElem?_eq_some_iff.mp get).elim fun h _ => h
    obtain ⟨_,hit,dep⟩ := inv.value j _ (List.getElem?_eq_getElem lt)
    cases hit.symm.trans get
    exact depClosed (val _ (List.mem_append.mpr (.inl (List.getElem_mem lt)))) dep
  · intro v m
    rw [inv.zero] at m
    obtain ⟨_,mem,rfl⟩ := mem_map_elim m
    exact val _ (List.mem_append.mpr (.inr mem))
  intro c m
  obtain ⟨u,mem,step⟩ := Rows.mapAt inv.hidden m
  obtain ⟨pk,ok⟩ := cl.2 u mem
  cases step.symm.trans (callerCap i ps wits pk)
  exact f.cap pk ok

theorem projected {a : Activation} {e : PackEntry} {rest slots pv owner}
    (valid : validArm env pd arm = true)
    (inp : Input p g s t a pd arm k ps pv slots deps owner x e rest)
    (fr : x.fresh q = some y)
    (run : projectArm env arm ps q deps owner = some (vals,zeros,caps)) :
    OutputsClosed y.names vals zeros caps := by
  obtain ⟨wider,names⟩ := scopeOf fr
  have params := wider.pools (inp.names.symm ▸ inp.closed)
  cases owner with
  | own =>
    obtain ⟨_,ren,run⟩ := option_bind_some run
    exact ownClosed valid (target (i := a.inst) (fresh fr) names params ren) run
  | ro pool =>
    have cl : x.names.closedPoolRef pool = true := by rw [inp.names]; exact inp.transfer.2.1
    obtain ⟨vs,zs,rfl⟩ := roArmTypes_valid valid run (wider.pool cl) params
      (names.names .pack) names.pos
    exact ⟨fun _ m => (Bool.and_eq_true_iff.mp (allTrue.mp vs _ m)).1,
      fun _ m => (Bool.and_eq_true_iff.mp (allTrue.mp zs _ m)).1,fun _ m => nomatch m⟩

end Opening


namespace Opening
open Transfer
variable {Γ Δ : NomScope} {q : NomQuant} {j : Inst} {ds : List Nat} {vals : List V}
  {cs : List C} {inner rest fw : WorldPerm} {h : ViewHeap}

theorem Ext.stack {stk} (f : Ext x.names i j) (cl : ∀ k c, x.cap k = some c → c.closedIn x.names = true)
    (old : StackMatches i x stk) : StackMatches j x stk := by
  have cell {k c l u d n al prev next loc}
      (get : x.cap k = some (.stackFrame c l u d n al prev next))
      (key : i.evalNom .cell c = some loc) : j.evalNom .cell c = some loc :=
    f.ids _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (cl _ _ get)).1).1).1 key
  refine ⟨old.1,?_,?_⟩
  · intro k c l u d n al prev next get
    obtain ⟨_,key,hit⟩ := old.2.1 _ _ _ _ _ _ _ _ _ get
    exact ⟨_,cell get key,hit⟩
  intro d loc n hit
  obtain ⟨k,c,l,u,al,prev,next,get,key⟩ := old.2.2 _ _ _ hit
  exact ⟨k,c,l,u,al,prev,next,get,cell get key⟩

theorem introduce (loc : Local p g s.heap t a t x i)
    (fresh : x.fresh q = some y) (f : Ext x.names i j) (real : j.RealizesQuant a.func.quant)
    (handles : ∀ k, j.evalNom .handle k = i.evalNom .handle k) :
    Local p g s.heap t a t y j := by
  have keep : InstKeeps x.names i j := by
    refine ⟨f.ids,f.pos,?_⟩
    intro n _
    have eq := congrArg (fun u : Inst => u.shares.find? n) f.fixed
    exact eq
  have wider := (scopeOf fresh).1
  have wf := Ctx.fresh_wf loc.context fresh
  obtain ⟨_,_,eq⟩ := Ctx.fresh_inv fresh
  generalize y.names = Δ at eq wider
  subst y
  refine ⟨loc.same,loc.cur,loc.acq,loc.regs,wf,loc.joins,loc.loop,loc.caps,
    fun k => (handles k).trans (loc.handles k),real,
    fun k v hit => wider.val (loc.valsClosed _ _ hit),fun k c hit => wider.cap (loc.capsClosed _ _ hit),
    ?_,f.resources (s := s) (g := g) ?_ loc.resources,?_,loc.size,loc.scope.trans (.fresh fresh keep)⟩
  · intro k v get
    obtain ⟨z,hit,good⟩ := loc.values _ _ get
    exact ⟨_,hit,f.value (s := s) (g := g) (loc.valsClosed _ _ get) good⟩
  · exact capsClosed (fun _ _ m => loc.capsClosed _ _ (Ctx.mem_liveCaps.mp m))
  exact f.stack loc.capsClosed loc.stack

theorem bindPorts (loc : Local p g s.heap t a u x i)
    (bind : x.bindVs ds vals = some y)
    (cl : ∀ v ∈ vals, v.closedIn Γ = true) (names : x.names = Γ)
    (ports : Port.Ports p g s.heap j u ds vals) (ext : Ext Γ j i) :
    Local p g s.heap t a u y i ∧ y.names = Γ ∧ x.vs.size ≤ y.vs.size := by
  have size := (Ctx.bindVs_inv bind).1
  induction ds generalizing vals x with
  | nil =>
    cases vals <;> try cases size
    cases bind; exact ⟨loc,names,Nat.le_refl _⟩
  | cons d ds ih =>
    cases vals with
    | nil => cases size
    | cons v vs =>
      obtain ⟨_,_,run⟩ := option_bind_some bind
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,step,tail⟩ := option_bind_some run
      have more : z.bindVs ds vs = some y := by
        rw [Ctx.bindVs,Nat.succ.inj size,nat_beq_self]; exact tail
      obtain ⟨val,get,good⟩ := ports 0 d v rfl rfl
      have valid := cl v (.head _)
      have newer := ext.value (s := s) (g := g) valid good
      have next := loc.bind step (names.symm ▸ valid) get newer.1 newer.2
      have nz : z.names = Γ := by
        obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact names
      obtain ⟨post,eq,le⟩ := ih next more (fun _ m => cl _ (.tail _ m)) nz
        (fun k r b => ports (k+1) r b) (Nat.succ.inj size)
      exact ⟨post,eq,Nat.le_trans (by rw [Ctx.bindV_size step]; exact Nat.le_succ _) le⟩

theorem bindResources (up : Updated p g h t a u x i rest)
    (bind : x.bindCs ds cs = some y)
    (cl : ∀ c ∈ cs, c.closedIn x.names = true ∧ ordinary c)
    (res : Resources p g h t.tid t.frameId u.curView i cs inner)
    (sum : PCM.op inner rest = some fw) : Updated p g h t a u y i fw := by
  obtain ⟨_,gd,run⟩ := option_bind_some bind
  have size := Nat.beq_eq.mp (guarded gd)
  clear bind gd
  induction ds generalizing cs x rest inner with
  | nil =>
    cases cs <;> try cases size
    cases res; cases run
    cases (PCM.op_unit_left rest).symm.trans sum
    exact up
  | cons d ds ih =>
    cases cs with
    | nil => cases size
    | cons c cs =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,step,tail⟩ := option_bind_some run
      obtain ⟨valid,ord⟩ := cl _ (.head _)
      have names := (EditOk.bind up.context step ord).names
      cases res with
      | cons hd tl op =>
        obtain ⟨w,j,k⟩ := PCM.op_assoc_swap ((PCM.op_comm ..).trans op) ((PCM.op_comm ..).trans sum)
        refine ih (up.bind step ord valid hd ((PCM.op_comm ..).trans j)) ?_ tl k tail (Nat.succ.inj size)
        intro _ m; rw [names]; exact cl _ (.tail _ m)

end Opening


open Opening Transfer in
private theorem openPackStepGhost {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit k ps pv q slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    Witness p types env g s c (resumed t next) ft limit (.openPack k ps pv q slots tok vs zs cs) := by
  obtain ⟨pd,arm,deps,owner,mid,vals,zeros,caps,e,rest,u,run,ok,proj,unpack,inp,bind,out,cur,
    vsOk,zsOk⟩ := openPackTyped sch.ctx sch.wf.verified edge
  obtain ⟨x,fr,bind⟩ := option_bind_some bind
  obtain ⟨x',first,bind⟩ := option_bind_some bind
  obtain ⟨x'',last,add⟩ := option_bind_some bind
  have closed := projected ok inp fr proj
  have edit : EditOk tg.ctx mid ∧ ∀ j cap, mid.cap j = some cap → tg.ctx.cap j = some cap := by
    rcases inp.spent with same | ⟨_,tk⟩
    · subst mid; exact ⟨⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩,fun _ _ => id⟩
    exact ⟨EditOk.take tk trivial,fun _ _ => takeOld tk⟩
  have start := beginRead sch.ctx edit.1
    (fun _ _ get => sch.ctx.act.capsClosed _ _ (edit.2 _ _ get)) inp.rest
  obtain ⟨j,prior,opened,real,handles⟩ := complete out.stable x.names sch.ctx.act.realizes
  rw [← inp.names] at prior
  have base := introduce (s := s) start fr prior real handles
  have move : Moved (resumed t next) u (vs ++ zs) := by
    have size := (Ctx.bindVs_inv first).1.trans out.count
    rw [ThreadState.unpack,size,List.take_length] at unpack
    obtain ⟨m,move,eq⟩ := option_bind_some unpack; cases eq
    exact (Transfer.moved move (Port.bound first).unique).thenMove (Transfer.filled m zs .zeroSlot)
      (fun _ m => List.mem_append.mpr (.inl m)) (fun _ m => List.mem_append.mpr (.inr m))
  have left := Port.bound first
  have right := Port.bound last
  have moved := move.localStep base (by
    intro d mem
    rcases List.mem_append.mp mem with l | r
    · exact (left.bounds _ l).1
    exact Nat.le_trans (by rw [(Ctx.bindVs_inv first).2.1]; exact Nat.le_add_right ..) (right.bounds _ r).1)
  obtain ⟨a,names,_⟩ := bindPorts (s := s) moved first closed.values rfl vsOk opened
  obtain ⟨b,names,_⟩ := bindPorts (s := s) a last closed.witnesses names zsOk opened
  obtain ⟨inner,res,sum⟩ := out.capabilities
  have caps' := opened.resources (s := s) (g := g) (fun _ m => (closed.capsOk _ m).1) res
  rw [← cur] at caps'
  have step := bindResources (finishRead edit.1 b) add (by rw [names]; exact closed.capsOk) caps' sum
  exact (reframePost sch step (fun _ => .same) (PCM.fpu_refl _) cur (move.bound sch.ctx)).quiet
    sch (run limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) (Safe.flow ..) (pureAccess ..)

open Opening Transfer in
theorem openPackStep {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit k ps pv q slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    Result p types s c (resumed t next) ft limit (.openPack k ps pv q slots tok vs zs cs) :=
  Witness.result sch (openPackStepGhost sch edge)


namespace Shared
open Transfer

/-- Keep the old greatest fixed point as the candidate relation until all
aliases have been transported. -/
structure Edit (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (b : PoolTable)
    (l o n : Nat) (ty : ElemTy Nat) (stamp : View) : Prop where
  geom : Geometry h.raw h'.raw
  layout : ∀ k cl, p.schema.lookup? k = some cl → ∃ env, index p = some env ∧ Verify.layout env cl = true
  read : ∀ x j m, Clear (Outside l o n) x j (j+m) →
    h'.raw.readBytes x j m = h.raw.readBytes x j m
  defined : ∀ x j m bs, h.raw.readBytes x j m = some bs → ∃ ys, h'.raw.readBytes x j m = some ys
  dom : ∀ x y, PoolDominates g.pools x y → PoolDominates b x y
  value : ∀ tid fr v, stamp.le v →
    ElemVisible p h' b g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      tid fr v false l o ty .empty
  size : ty.byteSize? p.wordWidth p.schema = some n
  pos : 0 < n
  leaf : ∀ k ps, ty ≠ .data k ps

variable {h h' : ViewHeap} {b : PoolTable} {l o n x j tid fr : Nat}
  {ty et : ElemTy Nat} {stamp v v' : View} {d : ByteRange}
  {k : TypeId} {ps : List Nat} {cl : ContainerLayout} {arm : ArmLayout}

abbrev NewElem (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (b : PoolTable) :=
  ElemVisible p h' b g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

abbrev NewFields (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (b : PoolTable) :=
  FieldsVisible p h' b g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

/-- A write either misses an element, affects only plain data, replaces
a complete leaf, or respects the selected arm field by field. -/
inductive Plan (p : Prog) (h h' : ViewHeap) (l o n : Nat) (ty : ElemTy Nat) :
    Nat → Nat → ElemTy Nat → Prop where
  | clear {x j : Nat} {et : ElemTy Nat} : SafeElem p (Outside l o n) x j et → Plan p h h' l o n ty x j et
  | plain {x j : Nat} {et : ElemTy Nat} : SoundnessPureGhost.Plain p.schema et → Plan p h h' l o n ty x j et
  | replace : Plan p h h' l o n ty l o ty
  | data {x j k : Nat} {ps : List Nat} {cl : ContainerLayout} {tag : Nat} {arm : ArmLayout} : p.schema.lookup? k = some cl →
      h.raw.discArm p.wordWidth x j cl.disc = some tag → listGet cl.arms tag = some arm →
      h'.raw.discArm p.wordWidth x j cl.disc = some tag →
      (∀ f ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        Plan p h h' l o n ty x (j+f.off) u) →
      Plan p h h' l o n ty x j (.data k ps)

def Plans (p : Prog) (h h' : ViewHeap) (l o n : Nat) (ty : ElemTy Nat)
    (d : ByteRange) (u : ElemTy Nat) :=
  ∀ s, u.byteSize? p.wordWidth p.schema = some s → 0 < s → ∀ j, d.lo ≤ j → j+s ≤ d.hi →
    s ∣ j-d.lo → Plan p h h' l o n ty d.loc j u

theorem Edit.disc (e : Edit p g h h' b l o n ty stamp) {tag}
    (idx : index p = some env) (lay : Verify.layout env cl = true) (sel : listGet cl.arms tag = some arm)
    (ok : Clear (Outside l o n) x j (j+cl.byteSize)) :
    h'.raw.discArm p.wordWidth x j cl.disc = h.raw.discArm p.wordWidth x j cl.disc := by
  have same {d m} (eq : discRange p.wordWidth cl.disc 0 = (d,m)) (ne : m ≠ 0) :=
    e.read x (j+d) m (fun _ lo hi => ok _ (Nat.le_trans (Nat.le_add_right ..) lo)
      (Nat.lt_of_lt_of_le hi (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (SoundnessEffect.disc_bound lay sel (by rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]; exact eq) ne) _)))
  cases shape : cl.disc with
  | unit => rfl
  | tag d u =>
    have eq := same (d := d) (m := u.byteWidth) (by rw [shape]; rfl) (Nat.ne_of_gt u.byteWidth_pos)
    rw [RawHeap.discArm,RawHeap.discArm,eq]
  | nicheZero d =>
    have eq := same (d := d) (m := p.wordWidth.byteWidth) (by rw [shape]; rfl) (Nat.ne_of_gt p.wordWidth.byteWidth_pos)
    rw [RawHeap.discArm,RawHeap.discArm,eq]

theorem Plan.down (plan : Plan p h h' l o n ty x j (.data k ps))
    (e : Edit p g h h' b l o n ty stamp) {tag} (get : p.schema.lookup? k = some cl)
    (disc : h.raw.discArm p.wordWidth x j cl.disc = some tag) (sel : listGet cl.arms tag = some arm) :
    h'.raw.discArm p.wordWidth x j cl.disc = some tag ∧
    ∀ f ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
      Plan p h h' l o n ty x (j+f.off) u := by
  cases plan with
  | replace => exact False.elim (e.leaf _ _ rfl)
  | clear safe =>
    obtain ⟨env,idx,lay⟩ := e.layout _ _ get
    have ok := safe cl.byteSize (by rw [ElemTy.byteSize?,get]; rfl)
    exact ⟨(e.disc idx lay sel ok).trans disc,(fun f m u res =>
      .clear (SoundnessEffect.fields_safe idx lay sel ok f m u res))⟩
  | data look old hit after kids =>
    cases get.symm.trans look
    cases disc.symm.trans old
    cases sel.symm.trans hit
    exact ⟨after,kids⟩
  | plain pl =>
    cases pl with
    | data look unit one _ fields =>
      cases get.symm.trans look
      rw [unit,RawHeap.discArm] at disc ⊢
      cases disc
      rw [one] at sel
      cases sel
      refine ⟨rfl,?_⟩
      intro f m u res
      have sub := fields _ m
      generalize f.ty = ft at res sub
      cases sub with
      | bits => cases res; exact .plain SoundnessPureGhost.Plain.bits
      | data look unit arms pads sub =>
        obtain ⟨_,_,eq⟩ := option_bind_some res
        cases eq
        exact .plain (SoundnessPureGhost.Plain.data look unit arms pads sub)


def Children (p : Prog) (h h' : ViewHeap) (l o n : Nat) (ty : ElemTy Nat)
    (x j : Nat) (ps : List Nat) (fs : List FieldLayout) :=
  ∀ f ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
    u.isCopy p.schema p.packs = true ∧ Plan p h h' l o n ty x (j+f.off) u

theorem Edit.elem (e : Edit p g h h' b l o n ty stamp)
    (le : v.le v') (seen : stamp.le v')
    (el : Element p g h tid fr v false x j et w)
    (cp : et.isCopy p.schema p.packs = true) (pl : Plan p h h' l o n ty x j et) :
    NewElem p g h h' b tid fr v' false x j et w := by
  revert cp pl
  apply ElemVisible.rec
    (motive_1 := fun _ x j u w _ => u.isCopy p.schema p.packs = true →
      Plan p h h' l o n ty x j u → NewElem p g h h' b tid fr v' false x j u w)
    (motive_2 := fun _ x j ps fs w _ => Children p h h' l o n ty x j ps fs →
      NewFields p g h h' b tid fr v' false x j ps fs w)
    (motive_3 := fun _ _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True) (motive_6 := fun _ _ _ _ => True)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el
  · intro _ _ _ _ _ _ read _ _
    obtain ⟨_,hit⟩ := e.defined _ _ _ _ read
    exact .bits hit
  · intro _ x j k ps cl tag arm w get ar disc sel _ ih cp plan
    obtain ⟨new,fields⟩ := plan.down e get disc sel
    exact .data get ar new sel (ih fun f m u res =>
      ⟨copyField cp get (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) m res,fields f m u res⟩)
  · intro _ x j k ent pd arm qs reps bs hit sat dom _ disc count slots read _ own _ cp plan
    change (p.packs.lookup? ent.pid).any PackDecl.isCopy = true at cp
    rw [sat.decl,Option.any_some] at cp
    have unit := sat.cartesian cp
    cases plan with
    | plain pl => cases pl
    | replace => rw [unit]; exact e.value _ _ _ seen
    | clear safe =>
      rw [dom.eq]
      refine .pack hit ((e.geom.entry sat).mono_pools e.dom) (DomPoolsAt.refl ..)
        (fun _ _ => rfl) disc count (e.geom.slots slots) ((e.read _ _ _ (safe _ rfl)).trans read)
        ?_ (own.mono le)
      have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
      rw [unit,PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp cp arm ma)]
      exact .nil
  · intros; exact .nil
  · intro _ x j ps f fs u a b w res _ _ op ih it kids
    obtain ⟨cp,plan⟩ := kids f (.head _) u res
    exact .cons res (ih cp plan) (it fun _ m => kids _ (.tail _ m)) op
  all_goals intros; trivial

theorem Edit.fields (e : Edit p g h h' b l o n ty stamp)
    (le : v.le v') (seen : stamp.le v') {fs}
    (vis : FieldsVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      tid fr v false x j ps fs w) (kids : Children p h h' l o n ty x j ps fs) :
    NewFields p g h h' b tid fr v' false x j ps fs w := by
  induction fs generalizing w with
  | nil => cases vis; exact .nil
  | cons f fs ih =>
    cases vis with
    | cons res hd tl op =>
      obtain ⟨cp,plan⟩ := kids f (.head _) _ res
      exact .cons res (e.elem le seen hd cp plan) (ih tl fun _ m => kids _ (.tail _ m)) op


abbrev NewRange (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (b : PoolTable) :=
  ElemRangeVisible p h' b g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

private theorem minus {a b c : Nat} (ab : a ≤ b) : c-a-(b-a) = c-b := by
  rw [Nat.sub_sub,Nat.add_sub_of_le ab]

private theorem addDvd {a b c s : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (left : s ∣ b-a) (right : s ∣ c-b) : s ∣ c-a := by
  have eq : c-b+(b-a) = c-a := by
    rw [← minus (c := c) ab,Nat.sub_add_cancel (Nat.sub_le_sub_right bc _)]
  rw [← eq]
  exact Nat.dvd_add right left

theorem Edit.range (e : Edit p g h h' b l o n ty stamp)
    (le : v.le v') (seen : stamp.le v') (cp : et.isCopy p.schema p.packs = true)
    (vis : Elements p g h tid fr v false d et w) (pl : Plans p h h' l o n ty d et) :
    NewRange p g h h' b tid fr v' false d et w := by
  obtain ⟨x,a,z⟩ := d
  generalize len : z-a = m
  induction m using Nat.strongRecOn generalizing a w with
  | ind m ih =>
    cases vis with
    | nil => exact .nil
    | @cons _ _ _ _ _ s _ _ _ sz pos hd tl op =>
      have bound : a+s ≤ z := ReleaseFrame.range_order tl
      have sub : Plans p h h' l o n ty ⟨x,a+s,z⟩ et := by
        intro u size _ j lo hi dv
        cases sz.symm.trans size
        exact pl s sz pos j (Nat.le_trans (Nat.le_add_right ..) lo) hi
          (addDvd (Nat.le_add_right ..) lo (by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_refl _) dv)
      have dec : z-(a+s) < m := by
        rw [← len,← Nat.sub_sub]
        exact Nat.sub_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) bound)) pos
      exact .cons sz pos (e.elem le seen hd cp (pl _ sz pos a (Nat.le_refl _) bound
        (by rw [Nat.sub_self]; exact Nat.dvd_zero _))) (ih _ dec _ tl sub rfl) op

theorem singlePlan {s} (sz : et.byteSize? p.wordWidth p.schema = some s)
    (pl : Plan p h h' l o n ty x j et) : Plans p h h' l o n ty ⟨x,j,j+s⟩ et := by
  intro t size _ a lo hi _
  cases sz.symm.trans size
  have eq := Nat.le_antisymm lo (Nat.le_of_add_le_add_right hi)
  change j = a at eq
  subst a
  exact pl

theorem Edit.descend (e : Edit p g h h' b l o n ty stamp) {r u}
    (der : RwDerived p h.raw d et r u) (pl : Plans p h h' l o n ty d et) :
    RwDerived p h'.raw d et r u ∧ Plans p h h' l o n ty r u := by
  induction der with
  | refl => exact ⟨.refl,pl⟩
  | @subrange R r u s sz pos loc lo lt hi start len =>
    refine ⟨.subrange sz pos loc lo lt hi start len,?_⟩
    intro m size _ a left right dv
    cases sz.symm.trans size
    rw [loc]
    exact pl _ sz pos a (Nat.le_trans lo left) (Nat.le_trans right hi)
      (addDvd lo left (Nat.dvd_of_mod_eq_zero start) dv)
  | pod cp cp' loc lo lt hi al mod sz pos len =>
    exact ⟨.pod cp cp' loc lo lt hi al (e.geom.align mod) sz pos len,
      fun _ _ _ _ _ _ _ => .plain (SoundnessPureGhost.plain_of_pod cp').1⟩
  | @field R r t ps cl tag arm f u s decl ar size disc sel mem res sz pos bound eq =>
    have positive : 0 < cl.byteSize :=
      Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_left _ _) bound)
    have root := pl cl.byteSize (by rw [ElemTy.byteSize?,decl]; rfl) positive R.lo
      (Nat.le_refl _) (Nat.le_of_eq size.symm) (by rw [Nat.sub_self]; exact Nat.dvd_zero _)
    obtain ⟨after,kids⟩ := root.down e decl disc sel
    exact ⟨.field decl ar size after sel mem res sz pos bound eq,eq.symm ▸ singlePlan sz (kids f mem u res)⟩
  | trans _ _ left right =>
    obtain ⟨a,ok⟩ := left pl
    obtain ⟨b,more⟩ := right ok
    exact ⟨.trans a b,more⟩


def Contains (l o n : Nat) (d : ByteRange) :=
  d.loc = l ∧ d.lo ≤ o ∧ o+n ≤ d.hi

theorem contains {r u} (der : RwDerived p h.raw d et r u) (inc : Contains l o n r) :
    Contains l o n d := by
  induction der with
  | refl => exact inc
  | subrange _ _ loc lo _ hi _ _ | pod _ _ loc lo _ hi _ _ _ _ _ =>
    exact ⟨loc.symm.trans inc.1,Nat.le_trans lo inc.2.1,Nat.le_trans inc.2.2 hi⟩
  | field _ _ size _ _ _ _ _ _ bd eq =>
    rw [eq] at inc
    refine ⟨inc.1,Nat.le_trans (Nat.le_add_right ..) inc.2.1,Nat.le_trans inc.2.2 ?_⟩
    rw [size]; dsimp only; rw [Nat.add_assoc]; exact Nat.add_le_add_left bd _
  | trans _ _ left right => exact left (right inc)

private theorem crop {s} {r : ByteRange} (sz : et.byteSize? p.wordWidth p.schema = some s) (pos : 0 < s)
    (loc : r.loc = d.loc) (lo : d.lo ≤ r.lo) (ord : r.lo ≤ r.hi) (hi : r.hi ≤ d.hi)
    (start : (r.lo-d.lo)%s = 0) (len : (r.hi-r.lo)%s = 0)
    (vis : Elements p g h tid fr v false d et .empty) :
    Elements p g h tid fr v false r et .empty := by
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero start
  obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero len
  have left : d.lo+s*a = r.lo := by rw [← ha,Nat.add_sub_of_le lo]
  have right : r.lo+s*z = r.hi := by rw [← hz,Nat.add_sub_of_le ord]
  obtain ⟨x,y,op,_,tail⟩ := splitRange sz pos a (by rw [left]; exact Nat.le_trans ord hi) vis
  rw [left,factorEmpty (x := y) ⟨x,(PCM.op_comm ..).trans op⟩] at tail
  obtain ⟨x,y,op,head,_⟩ := splitRange sz pos z (by rw [right]; exact hi) tail
  rw [right,← loc,factorEmpty (x := x) ⟨y,op⟩] at head
  exact head

private theorem grid {s a b j : Nat} (start : s ∣ j-a) (more : s ∣ b-a)
    (lo : a ≤ j) (lt : j < b) : j+s ≤ b := by
  have dv := Nat.dvd_sub more start
  rw [minus lo] at dv
  have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  rw [Nat.add_comm]; exact Nat.add_le_of_le_sub (Nat.le_of_lt lt) bd

private theorem extend {s} {r : ByteRange} (sz : et.byteSize? p.wordWidth p.schema = some s) (pos : 0 < s)
    (loc : r.loc = d.loc) (lo : d.lo ≤ r.lo) (ord : r.lo ≤ r.hi)
    (start : (r.lo-d.lo)%s = 0) (len : (r.hi-r.lo)%s = 0)
    (inc : Contains l o n r) (sub : Plans p h h' l o n ty r et) :
    Plans p h h' l o n ty d et := by
  intro m size _ j left _ dv
  cases sz.symm.trans size
  have a := Nat.dvd_of_mod_eq_zero start
  have z := addDvd lo ord a (Nat.dvd_of_mod_eq_zero len)
  rcases Nat.lt_or_ge j r.lo with low | low
  · have bd := grid dv a left low
    refine .clear ?_
    intro m eq; cases sz.symm.trans eq
    exact fun _ _ hi bad => Nat.not_lt_of_ge
      (Nat.le_trans bd (Nat.le_trans inc.2.1 bad.2.1)) hi
  rcases Nat.lt_or_ge j r.hi with high | high
  · have rest := Nat.dvd_sub dv a
    rw [minus lo] at rest
    rw [← loc]; exact sub _ sz pos j low (grid dv z left high) rest
  refine .clear ?_
  intro m eq; cases sz.symm.trans eq
  exact fun _ le _ bad => Nat.not_lt_of_ge (Nat.le_trans inc.2.2 (Nat.le_trans high le)) bad.2.2

private def spanOf (p : Prog) (f : FieldLayout) : Verify.Interval :=
  (f.off,(f.ty.byteSize? p.wordWidth p.schema).getD 0)

private theorem apart {fs : List FieldLayout} {f a}
    (pw : (fs.map (spanOf p)).Pairwise Apart) (m : f ∈ fs) (mem : a ∈ fs) :
    f = a ∨ Apart (spanOf p f) (spanOf p a) := by
  induction fs with
  | nil => cases m
  | cons hd tl ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp m with rfl | mf <;> rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    · exact .inr (first _ (mem_map_of_mem _ mem))
    · exact .inr (Or.symm (first _ (mem_map_of_mem _ mf)))
    exact ih rest mf mem

private theorem spanEq {f : FieldLayout} {s}
    (res : resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some et)
    (sz : et.byteSize? p.wordWidth p.schema = some s) : spanOf p f = (f.off,s) := by
  have eq : f.ty.byteSize? p.wordWidth p.schema = some s := by
    cases t : f.ty <;> rw [t] at res
    · cases res; exact sz
    all_goals obtain ⟨_,_,eq⟩ := option_bind_some res; cases eq; exact sz
  rw [spanOf,eq]; rfl

private theorem untouched {a s z m}
    (inc : Contains l o n ⟨x,j+a,j+a+s⟩) (dis : Apart (a,s) (z,m)) :
    Clear (Outside l o n) x (j+z) (j+z+m) := by
  intro k lo hi bad
  rcases dis with le | le
  · have bd : j+a+s ≤ j+z := by rw [Nat.add_assoc]; exact Nat.add_le_add_left le _
    exact Nat.not_lt_of_ge (Nat.le_trans inc.2.2 (Nat.le_trans bd lo)) bad.2.2
  have bd : j+z+m ≤ j+a := by rw [Nat.add_assoc]; exact Nat.add_le_add_left le _
  exact Nat.not_lt_of_ge (Nat.le_trans bd (Nat.le_trans inc.2.1 bad.2.1)) hi


private theorem separate {α} {R : α → α → Prop} {xs ys : List α}
    (pw : (xs ++ ys).Pairwise R) : xs.Pairwise R ∧
    ∀ a ∈ xs, ∀ b ∈ ys, R a b := by
  induction xs with
  | nil => exact ⟨.nil,fun _ m => nomatch m⟩
  | cons hd tl ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pw
    obtain ⟨left,both⟩ := ih tail
    refine ⟨.cons (fun _ m => first _ (List.mem_append.mpr (.inl m))) left,?_⟩
    intro a ma b mb
    cases ma with
    | head => exact first _ (List.mem_append.mpr (.inr mb))
    | tail _ m => exact both _ m _ mb

private theorem Edit.field (e : Edit p g h h' b l o n ty stamp) {tag s} {f : FieldLayout}
    (look : p.schema.lookup? k = some cl) (disc : h.raw.discArm p.wordWidth x j cl.disc = some tag)
    (sel : listGet cl.arms tag = some arm) (mem : f ∈ arm.fields)
    (res : resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some et)
    (sz : et.byteSize? p.wordWidth p.schema = some s)
    (inc : Contains l o n ⟨x,j+f.off,j+f.off+s⟩)
    (cp : (ElemTy.data k ps).isCopy p.schema p.packs = true)
    (fields : FieldsVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 v false x j ps arm.fields .empty)
    (pl : Plan p h h' l o n ty x (j+f.off) et) : Plan p h h' l o n ty x j (.data k ps) := by
  obtain ⟨env,idx,lay⟩ := e.layout _ _ look
  have geo := (layout_arm lay sel).1
  obtain ⟨_,len,atF,part⟩ := geometry_sound geo
  obtain ⟨rfl,_⟩ := SoundnessPureGhost.fields_index idx len atF
  have pw : (arm.fields.map (spanOf p) ++
      (arm.pads ++ discPieces (discRange p.wordWidth cl.disc tag))).Pairwise Apart := by
    rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]
    exact part.disjoint
  obtain ⟨sep,cross⟩ := separate pw
  have kids : Children p h h' l o n ty x j ps arm.fields := by
    intro a ma u ru
    refine ⟨copyField cp look (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) ma ru,?_⟩
    rcases apart sep mem ma with eq | dis
    · subst a
      cases res.symm.trans ru
      exact pl
    refine .clear ?_
    intro z size
    rw [spanEq res sz,spanEq ru size] at dis
    exact untouched inc dis
  refine .data look disc sel ?_ (fun a ma u ru => (kids a ma u ru).2)
  have read {a m} (eq : discRange p.wordWidth cl.disc tag = (a,m)) (ne : m ≠ 0) :
      h'.raw.readBytes x (j+a) m = h.raw.readBytes x (j+a) m := by
    have dis := cross (spanOf p f) (mem_map_of_mem _ mem) (a,m)
      (List.mem_append.mpr (.inr (by rw [eq,discPieces,ite_eq_right ne]; exact .head _)))
    rw [spanEq res sz] at dis
    exact e.read _ _ _ (untouched inc dis)
  cases eq : cl.disc with
  | unit => rw [eq] at disc; exact disc
  | tag a u =>
    have same := read (a := a) (m := u.byteWidth) (by rw [eq]; rfl) (Nat.ne_of_gt u.byteWidth_pos)
    rw [eq,RawHeap.discArm] at disc
    rw [RawHeap.discArm,same]; exact disc
  | nicheZero a =>
    have tags : tag = 0 ∨ tag = 1 := by
      rw [eq,RawHeap.discArm] at disc
      obtain ⟨_,_,endEq⟩ := option_bind_some disc
      change some (if _ then 0 else 1) = some tag at endEq
      split at endEq <;> cases endEq
      · exact .inl rfl
      exact .inr rfl
    rcases tags with rfl | rfl
    · have same := read (a := a) (m := p.wordWidth.byteWidth) (by rw [eq]; rfl) (Nat.ne_of_gt p.wordWidth.byteWidth_pos)
      rw [eq,RawHeap.discArm] at disc
      rw [RawHeap.discArm,same]; exact disc
    rw [← eq]
    exact SoundnessPureGhost.niche_disc idx geo eq
      (e.fields (View.left v stamp) (View.right _ _) fields kids)

theorem Edit.ascend (e : Edit p g h h' b l o n ty stamp) {r u}
    (der : RwDerived p h.raw d et r u) (inc : Contains l o n r)
    (sub : u.isCopy p.schema p.packs = true → Elements p g h 0 0 v false r u .empty →
      Plans p h h' l o n ty r u)
    (cp : et.isCopy p.schema p.packs = true) (vis : Elements p g h 0 0 v false d et .empty) :
    Plans p h h' l o n ty d et := by
  induction der with
  | refl => exact sub cp vis
  | subrange sz pos loc lo ord hi start len =>
    exact extend sz pos loc lo ord start len inc
      (sub cp (crop sz pos loc lo ord hi start len vis))
  | pod pod _ _ _ _ _ _ _ _ _ _ =>
    exact fun _ _ _ _ _ _ _ => .plain (SoundnessPureGhost.plain_of_pod pod).1
  | trans _ second left right =>
    exact left (contains second inc) (right inc sub) cp vis
  | @field R r t ps cl tag arm f u s look ar size disc sel mem res sz pos bound eq =>
    subst r
    have positive : 0 < cl.byteSize :=
      Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_left _ _) bound)
    have root : (ElemTy.data t ps).byteSize? p.wordWidth p.schema = some cl.byteSize :=
      by rw [ElemTy.byteSize?,look]; rfl
    have el := singleton root positive size vis
    cases el with
    | data decl _ old hit fields =>
      cases look.symm.trans decl
      cases disc.symm.trans old
      cases sel.symm.trans hit
      obtain ⟨same,w,fac,child⟩ := pickField mem fields
      cases res.symm.trans same
      rw [factorEmpty fac] at child
      have cc := copyField cp look (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) mem res
      have plan := sub cc (singleRange sz pos child) _ sz pos _ (Nat.le_refl _) (Nat.le_refl _)
        (by rw [Nat.sub_self]; exact Nat.dvd_zero _)
      have rebuilt := e.field look disc sel mem res sz inc cp fields plan
      have eq : R = ⟨R.loc,R.lo,R.lo+cl.byteSize⟩ := by rw [← size]
      exact eq.symm ▸ singlePlan root rebuilt


variable {pid q : Nat} {pe : PoolEntry} {rest : WorldPerm}

def adjust (pid : Nat) (stamp : View) (q : Nat) (pe : PoolEntry) : PoolEntry :=
  {pe with lastWriteView := if q = pid then stamp else pe.lastWriteView}

def publish (b : PoolTable) (pid : Nat) (stamp : View) : PoolTable :=
  b.mapWithKey (adjust pid stamp)

theorem published (get : b.find? q = some pe) (pid stamp) :
    (publish b pid stamp).find? q = some (adjust pid stamp q pe) := by
  rw [publish,SortedMap.find?_mapWithKey,get]; rfl

theorem prior (get : (publish b pid stamp).find? q = some pe) :
    ∃ a, b.find? q = some a ∧ pe = adjust pid stamp q a := by
  rw [publish,SortedMap.find?_mapWithKey] at get
  cases hit : b.find? q <;> rw [hit] at get <;> cases get
  exact ⟨_,rfl,rfl⟩

theorem unchanged (get : b.find? q = some pe) (ne : q ≠ pid) (stamp) :
    (publish b pid stamp).find? q = some pe := by
  rw [published get,adjust,ite_eq_right ne]

theorem total (b : PoolTable) (pid stamp) : (publish b pid stamp).totalWorld = b.totalWorld := by
  apply congrArg worldProduct
  dsimp only [publish,SortedMap.mapWithKey]
  generalize b.entries = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [SortedMap.mapWithKeyList,List.flatMap_cons,List.flatMap_cons,ih]
    rfl

theorem live (on : PoolLive b q) : PoolLive (publish b pid stamp) q := by
  rcases on with eq | ⟨pe,get,on⟩
  · exact .inl eq
  exact .inr ⟨_,published get _ _,on⟩

theorem wasLive (on : PoolLive (publish b pid stamp) q) : PoolLive b q := by
  rcases on with eq | ⟨pe,get,on⟩
  · exact .inl eq
  obtain ⟨_,hit,rfl⟩ := prior get
  exact .inr ⟨_,hit,on⟩

theorem mode {m} (md : PoolModeAt b q m) : PoolModeAt (publish b pid stamp) q m := by
  rcases md with eq | ⟨_,get,md⟩
  · exact .inl eq
  exact .inr ⟨_,published get _ _,md⟩

theorem dom {y} (d : PoolDominates b q y) : PoolDominates (publish b pid stamp) q y := by
  induction d with
  | refl => exact .refl _
  | static md => exact .static (mode md)
  | frozen get md mem => exact .frozen (published get _ _) md mem
  | trans _ _ left right => exact left.trans right

theorem frozen (fr : FrozenWorld b q w) : FrozenWorld (publish b pid stamp) q w := by
  obtain ⟨_,_,_,_,_,d,get,on,md,prod,op⟩ := fr
  exact ⟨_,_,_,_,_,dom d,published get _ _,on,md,prod,op⟩

def residual (g : ConcGhost) (rest : WorldPerm) : ConcGhost :=
  {g with pools := .empty, globalWorld := rest}

structure Keep (rest : WorldPerm) (pid : Nat) (stamp v : View) (w : WorldPerm) : Prop where
  fac : Factor w rest
  seen : w.lookup (.poolCap pid) ≠ .empty → stamp.le v

theorem Keep.part {z} (ok : Keep rest pid stamp v w) (fac : Factor z w) :
    Keep rest pid stamp v z := by
  refine ⟨fac.trans ok.fac,?_⟩
  intro ne
  apply ok.seen
  intro eq
  obtain ⟨_,op⟩ := fac
  have look := SortedFinMap.op_lookup op (.poolCap pid)
  rw [eq] at look
  exact ne (permEmpty look)

theorem Keep.parts {a b} (ok : Keep rest pid stamp v w) (op : PCM.op a b = some w) :
    Keep rest pid stamp v a ∧ Keep rest pid stamp v b :=
  ⟨ok.part ⟨_,op⟩,ok.part ⟨_,(PCM.op_comm ..).trans op⟩⟩

theorem Keep.unit : Keep rest pid stamp v .empty :=
  ⟨⟨_,PCM.op_unit_left _⟩,fun bad => False.elim (bad rfl)⟩

structure Frame (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (rest : WorldPerm)
    (pid l o n : Nat) (ty : ElemTy Nat) (stamp : View) : Prop where
  edit : Edit p g h h' (publish g.pools pid stamp) l o n ty stamp
  patch : Patch p (residual g rest) h h' (Outside l o n)
  prior : PoolTableWf p h g.log g.pools g.atoms g.globalWorld
  sub : Factor rest g.globalWorld
  remote : ∀ q pe, g.pools.find? q = some pe → q ≠ pid →
    ∃ total, worldProduct pe.worlds = some total ∧ ∀ v, Keep rest pid stamp v total
  absent : ∀ q pe, g.pools.find? q = some pe → q ≠ pid →
    ∀ w ∈ pe.worlds, w.lookup (.poolCap pid) = .empty
  writer : ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw ∧ pe.alive = true ∧
    pe.lastWriteView.le stamp ∧ ∀ r ∈ pe.rwSlices, Plans p h h' l o n ty r.toByteRange r.ty
  bounded : stamp.le h'.maxView
  caught : RangeVisible h' ⟨l,o,o+n⟩ stamp

variable (f : Frame p g h h' rest pid l o n ty stamp)
include f

theorem Frame.other {sync} (get : g.pools.find? q = some pe) (md : pe.mode = .ro sync) :
    q ≠ pid := by
  intro eq; subst q; cases md.symm.trans (f.writer _ get).1

theorem Frame.world (get : g.pools.find? q = some pe) (ne : q ≠ pid) (mem : w ∈ pe.worlds) :
    Keep rest pid stamp v w := by
  obtain ⟨_,prod,ok⟩ := f.remote _ _ get ne
  exact (ok v).part (SoundnessEffect.Factor.frame ⟨_,PCM.op_unit_right _⟩ prod mem)

theorem Frame.hidden (frz : FrozenWorld g.pools q w) : Keep rest pid stamp v w := by
  obtain ⟨_,_,_,_,_,_,get,_,md,prod,op⟩ := frz
  obtain ⟨_,pr,ok⟩ := f.remote _ _ get (f.other get md)
  cases prod.symm.trans pr
  exact (ok v).part ⟨_,op⟩

theorem Frame.old (get : g.pools.find? q = some pe) :
    pe.lastWriteView.le (adjust pid stamp q pe).lastWriteView := by
  by_cases eq : q = pid
  · subst q; rw [adjust,ite_eq_left rfl]; exact (f.writer _ get).2.2.1
  rw [adjust,ite_eq_right eq]; exact View.refl _

theorem Frame.after (seen : RangeVisible h d v) (le : v.le v') (new : stamp.le v') :
    RangeVisible h' d v' := by
  constructor
  intro k lo hi
  by_cases inner : l = d.loc ∧ o ≤ k ∧ k < o+n
  · obtain ⟨rfl,a,z⟩ := inner
    exact Nat.le_trans (f.caught.caught _ a z) (new _)
  rw [f.patch.maxTs _ _ inner]
  exact Nat.le_trans (seen.caught _ lo hi) (le _)

theorem Frame.rw (get : g.pools.find? q = some pe) (md : pe.mode = .rw) (ne : q ≠ pid) :
    Factor pe.rwBytes rest :=
  (f.world (v := .empty) get ne (by rw [PoolEntry.worlds,md]; exact .head _)).fac


theorem Frame.linked {c} (keep : Keep rest pid stamp v w)
    (den : denoteFlatCap p.wordWidth i tid fr c = some w) (ok : CapLinked p.wordWidth h g.pools g.atoms i v c) :
    CapLinked p.wordWidth h' (publish g.pools pid stamp) g.atoms i v c := by
  cases c <;> try exact ok
  case poolCap pr m md =>
    obtain ⟨q,key,on,md,wr⟩ := ok
    refine ⟨q,key,live on,mode md,?_⟩
    intro rw pe found
    obtain ⟨prev,get,rfl⟩ := Shared.prior found
    by_cases eq : q = pid
    · subst q
      rw [adjust,ite_eq_left rfl]
      apply keep.seen
      obtain ⟨_,hk,next⟩ := option_bind_some den
      cases key.symm.trans hk
      obtain ⟨perm,rd,endEq⟩ := option_bind_some next
      cases endEq
      rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]
      intro zero
      have read := SoundnessEffect.read_perm rd
      rw [zero] at read; cases read
    rw [adjust,ite_eq_right eq]; exact wr rw _ get
  case poolDead =>
    obtain ⟨q,pe,key,get,dead,wr⟩ := ok
    have ne : q ≠ pid := by
      intro eq; subst q; cases dead.symm.trans (f.writer _ get).2.1
    exact ⟨_,_,key,unchanged get ne _,dead,wr⟩
  case reclaim pr ty cell lo hi m =>
    obtain ⟨q,pe,et,d,key,get,res,br,body⟩ := ok
    refine ⟨q,_,et,d,key,published get _ _,res,br,?_⟩
    rw [show (adjust pid stamp q pe).mode = pe.mode from rfl]
    cases pm : pe.mode <;> rw [pm] at body <;> cases m <;> try exact body
    by_cases eq : q = pid
    · subst q
      refine ⟨body.1,?_⟩
      rw [adjust,ite_eq_left rfl]
      exact (f.after (d := d) ⟨body.2⟩
        (View.join_le (View.trans (f.writer _ get).2.2.1 (View.left _ _)) (View.right _ _))
        (View.left _ _)).caught
    refine ⟨body.1,fun k low high => ?_⟩
    obtain ⟨_,b,den⟩ := option_bind_some den
    rw [br] at b; cases b
    obtain ⟨_,a,den⟩ := option_bind_some den
    rw [key] at a; cases a
    have ne : (d.lo == d.hi) ≠ true := fun e =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt low high) (Nat.beq_eq.mp e)
    rw [ite_eq_right ne] at den
    cases den
    have full := SoundnessEffect.factor_ticket (keep.fac.trans f.sub)
      (SortedFinMap.lookup_range_in (Key.reclaim q d.loc) (Key.reclaim_strictMono q d.loc) low high Perm.uninit)
    have tickets := f.prior.tickets _ _ get
    rw [PoolEntry.Tickets,pm] at tickets
    rw [tickets.2] at full
    split at full
    · cases full
    rename_i used
    obtain ⟨_,_,_,slot⟩ := tickets.1 _ used
    rw [f.patch.maxTs _ _ (f.patch.slot _ (f.rw get pm eq) _ _ (.inl (by rw [slot]; rfl))),
      adjust,ite_eq_right eq]
    exact body.2 k low high

theorem Frame.clearRead {pr t c lo hi m sync}
    (keep : Keep rest pid stamp v w)
    (den : denoteFlatCap p.wordWidth i tid fr (.reclaim pr t c lo hi (.read m)) = some w)
    (id : i.poolId pr = some q) (get : g.pools.find? q = some pe) (md : pe.mode = .ro sync)
    (br : i.byteRange c lo hi = some d) : Clear (Outside l o n) d.loc d.lo d.hi := by
  intro k low high
  obtain ⟨_,b,den⟩ := option_bind_some den
  rw [br] at b; cases b
  obtain ⟨_,a,den⟩ := option_bind_some den
  rw [id] at a; cases a
  have ne : (d.lo == d.hi) ≠ true := fun e =>
    Nat.ne_of_lt (Nat.lt_of_le_of_lt low high) (Nat.beq_eq.mp e)
  rw [ite_eq_right ne] at den
  obtain ⟨perm,hq,den⟩ := option_bind_some den
  cases den
  have tickets := f.prior.tickets _ _ get
  rw [PoolEntry.Tickets,md] at tickets
  have rd := readable (key := .reclaim q d.loc k) (keep.fac.trans f.sub)
    (by rw [SortedFinMap.lookup_range_in _ (Key.reclaim_strictMono q d.loc) low high]; exact SoundnessEffect.read_perm hq)
  rw [tickets.2 d.loc k] at rd
  have mem : pe.roOuter ∈ pe.worlds := by rw [PoolEntry.worlds,md]; exact .head _
  exact f.patch.slot _ (f.world (v := v) get (f.other get md) mem).fac _ _ (.inl rd)

theorem Frame.ro {sync es inner R} (get : g.pools.find? q = some pe) (md : pe.mode = .ro sync)
    (rr : RoOwnedRange p h g.pools g.atoms g.log R tid fr v pe d et es inner) :
    Keep rest pid stamp v inner := by
  obtain ⟨_,prod,ok⟩ := f.remote _ _ get (f.other get md)
  have entry := f.prior.entries _ _ get
  rw [md] at entry
  have nd : es.Pairwise (fun a b => a ≠ b) := by
    have nonempty : ∀ a ∈ es, a.range.lo < a.range.hi :=
      fun a m => (entry.2.2.2.1 a (rr.bounds a m).1).1
    have pair := rr.pairwise
    clear rr
    induction es with
    | nil => exact .nil
    | cons x xs ih =>
      cases pair with
      | cons hd tl =>
        refine .cons (fun a m eq => ?_) (ih (fun _ m => nonempty _ (.tail _ m)) tl)
        subst a
        rcases hd x m with le | le <;> exact Nat.not_lt_of_ge le (nonempty _ (.head _))
  rw [PoolEntry.worlds,md,worldProduct] at prod
  obtain ⟨_,sub,op⟩ := option_bind_some prod
  obtain ⟨_,_,prod',whole⟩ := ConcStateWf.worldProduct_subset_exists RoOwnedElem.world nd
    (fun _ m => (rr.bounds _ m).1) sub
  cases rr.worldProduct.symm.trans prod'
  exact ((ok v).parts op).2.part ⟨_,whole⟩

theorem Frame.worldVis (keep : Keep rest pid stamp v w) (vis : WorldVisible h w v) :
    WorldVisible h' w v :=
  fun l off rd => (f.patch.maxTs l off (f.patch.slot _ keep.fac l off rd)).symm ▸ vis l off rd

theorem Frame.transport {R : View → PackEntry → Prop} :
    (∀ i cs w, CapListVis p h g.pools g.atoms g.log R tid fr v i cs w →
      Keep rest pid stamp v w → CapListVis p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v i cs w) ∧
    (∀ {exact} d u w, ElemRangeVisible p h g.pools g.atoms g.log R tid fr v exact d u w →
      Keep rest pid stamp v w → Clear (Outside l o n) d.loc d.lo d.hi →
      ElemRangeVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v exact d u w) := by
  refine ⟨?_,?_⟩
  all_goals first
    | (intro _ _ _ vis
       apply CapListVis.rec
        (motive_1 := fun ex loc off u x _ => Keep rest pid stamp v x → SafeElem p (Outside l o n) loc off u →
          ElemVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex loc off u x)
        (motive_2 := fun ex loc off ps fs x _ => Keep rest pid stamp v x → SafeFields p (Outside l o n) loc off ps fs →
          FieldsVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex loc off ps fs x)
        (motive_3 := fun ex d u x _ => Keep rest pid stamp v x → Clear (Outside l o n) d.loc d.lo d.hi →
          ElemRangeVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex d u x)
        (motive_4 := fun pe d u elems x _ => Keep rest pid stamp v x → Clear (Outside l o n) d.loc d.lo d.hi →
          RoOwnedRange p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v pe d u elems x)
        (motive_5 := fun j c x _ => Keep rest pid stamp v x →
          CapVis p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v j c x)
        (motive_6 := fun j ds x _ => Keep rest pid stamp v x →
          CapListVis p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
    | (intro _ _ _ _ vis
       apply ElemRangeVisible.rec
        (motive_1 := fun ex loc off u x _ => Keep rest pid stamp v x → SafeElem p (Outside l o n) loc off u →
          ElemVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex loc off u x)
        (motive_2 := fun ex loc off ps fs x _ => Keep rest pid stamp v x → SafeFields p (Outside l o n) loc off ps fs →
          FieldsVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex loc off ps fs x)
        (motive_3 := fun ex d u x _ => Keep rest pid stamp v x → Clear (Outside l o n) d.loc d.lo d.hi →
          ElemRangeVisible p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v ex d u x)
        (motive_4 := fun pe d u elems x _ => Keep rest pid stamp v x → Clear (Outside l o n) d.loc d.lo d.hi →
          RoOwnedRange p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v pe d u elems x)
        (motive_5 := fun j c x _ => Keep rest pid stamp v x →
          CapVis p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v j c x)
        (motive_6 := fun j ds x _ => Keep rest pid stamp v x →
          CapListVis p h' (publish g.pools pid stamp) g.atoms g.log R tid fr v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
  all_goals first
    | intro ex l o b a bs read _ clear
      exact .bits ((f.patch.read _ _ _ (clear _ rfl)).trans read)
    | intro ex l o k ps cl j arm x decl ar disc sel _ ih fac clear
      obtain ⟨env,idx,lay⟩ := f.patch.layouts _ _ decl
      have safe := clear cl.byteSize (by rw [ElemTy.byteSize?,decl]; rfl)
      exact .data decl ar ((f.patch.disc idx lay sel safe).trans disc) sel
        (ih fac (SoundnessEffect.fields_safe idx lay sel safe))
    | intro ex l o k e pd a qs reps bs get sat dom exEq disc count sb rb _ own ih fac clear
      exact .pack get ((f.patch.entry sat).mono_pools (fun _ _ => Shared.dom)) (by rw [dom.eq]; exact DomPoolsAt.refl ..) exEq disc count (f.patch.slots sb)
        ((f.patch.read _ _ _ (clear _ rfl)).trans rb) (ih fac) own
    | intros; exact .nil
    | intro ex l o ps fd fs u a b x res _ _ op ih it fac clear
      exact .cons res (ih (fac.parts op).1 (clear fd (.head _) u res))
        (it (fac.parts op).2 (fun _ m => clear _ (.tail _ m))) op
    | intro ex l o hi u n a b x sz pos _ tail op ih it fac clear
      have bound : o+n ≤ hi := ReleaseFrame.range_order tail
      refine .cons sz pos (ih (fac.parts op).1 ?_)
        (it (fac.parts op).2 (SoundnessEffect.Clear.sub clear (Nat.le_add_right _ _) (Nat.le_refl _))) op
      intro m eq; rw [sz] at eq; cases eq
      exact SoundnessEffect.Clear.sub clear (Nat.le_refl _) bound
    | intro pe l o hi u n e es b x sz pos mem er iv _ tail op ih it fac clear
      have bound : o+n ≤ hi := tail.order
      refine .cons sz pos mem er iv (ih (fac.parts op).1 ?_)
        (it (fac.parts op).2 (SoundnessEffect.Clear.sub clear (Nat.le_add_right _ _) (Nat.le_refl _))) op
      intro m eq; rw [sz] at eq; cases eq
      exact SoundnessEffect.Clear.sub clear (Nat.le_refl _) bound
    | intro j c x den sat cl nr fac
      exact .flat den (f.patch.flat fac.fac den sat) (f.linked fac den cl) nr
    | intro j t c lo hi d u m x sp cp rw _ ih fac
      exact .copy (f.patch.span sp) cp rw (ih Keep.unit (f.patch.copy fac.fac rw))
    | intro j t c lo hi d u inner x sp lin _ op ih fac
      exact .own (f.patch.span sp) lin (ih (fac.parts op).2 (f.patch.range (fac.parts op).1.fac (.inl rfl))) op
    | intro j pr t c lo hi d u m pid pe sync x den id get mode sp cp _ rv disj ih fac
      have safe := f.clearRead fac den id get mode sp.1
      exact .reclaimCopy den id (unchanged get (f.other get mode) _) mode (f.patch.span sp) cp (ih Keep.unit safe)
        ⟨fun k lo hi => (f.patch.maxTs _ _ (safe _ lo hi)).symm ▸ rv.caught k lo hi⟩ disj
    | intro j pr t c lo hi d u pid pe sync inner x elems den id get mode sp lin rr rv wv ih fac
      have safe := f.clearRead fac den id get mode sp.1
      have facInner := f.ro get mode rr
      exact .reclaimOwn den id (unchanged get (f.other get mode) _) mode (f.patch.span sp) lin (ih facInner safe)
        ⟨fun k lo hi => (f.patch.maxTs _ _ (safe _ lo hi)).symm ▸ rv.caught k lo hi⟩
        (f.worldVis facInner wv)
    | intro j k ps pv e pd a ref sat lin _ own ih fac
      exact .packCap ref ((f.patch.entry sat).mono_pools (fun _ _ => Shared.dom)) lin (ih fac) own
    | intro j c cs a b x _ _ op ih it fac
      exact .cons (ih (fac.parts op).1) (it (fac.parts op).2) op



theorem Frame.follow {z} (path : PoolDominates g.pools q z)
    (start : PoolLive g.pools q) (ne : q ≠ pid) : PoolLive g.pools z ∧ (z = 0 ∨ z ≠ pid) := by
  induction path with
  | refl => exact ⟨start,.inr ne⟩
  | static => exact ⟨.inl rfl,.inl rfl⟩
  | @frozen q z pe sync get md mem =>
    have on : pe.alive = true := by
      rcases start with eq | ⟨_,hit,on⟩
      · rw [eq,f.prior.static] at get; cases get
      cases hit.symm.trans get; exact on
    have entry := f.prior.entries _ _ get
    rw [md] at entry
    obtain ⟨a,m,rd⟩ := entry.2.2.2.2 on z mem
    have member : a.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,md]
      exact .tail _ (mem_map_of_mem _ m)
    have fac := (f.world (v := .empty) get ne member).fac.trans f.sub
    refine ⟨f.prior.authority z ?_,.inr ?_⟩
    · have r := readable fac rd
      intro zero; rw [zero] at r; cases r
    intro eq; subst z; rw [f.absent _ _ get ne _ member] at rd; cases rd
  | @trans i j k _ right a b =>
    obtain ⟨on,eq|diff⟩ := a start ne
    · subst j
      have aux {x y} (step : PoolDominates g.pools x y) (zero : x = 0) : y = 0 := by
        induction step with
        | refl => exact zero
        | static => rfl
        | frozen get => rw [zero,f.prior.static] at get; cases get
        | trans _ _ left last => exact last (left zero)
      have endEq := aux right rfl
      exact ⟨.inl endEq,.inl endEq⟩
    exact b on diff

omit f in
theorem derivedCopy {r u} (der : RwDerived p h.raw d et r u) (cp : et.isCopy p.schema p.packs = true) :
    u.isCopy p.schema p.packs = true := by
  induction der with
  | refl | subrange => exact cp
  | pod _ pod => exact (SoundnessPureGhost.plain_of_pod pod).2
  | field decl _ _ _ sel mem res =>
    exact copyField cp decl (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) mem res
  | trans _ _ left right => exact right (left cp)

theorem Frame.root {r} (get : g.pools.find? q = some pe) (md : pe.mode = .rw)
    (on : pe.alive = true) (mem : r ∈ pe.rwSlices) :
    RwSlice.Sat p h g.pools g.atoms g.log pe.lastWriteView pe.rwBytes r := by
  have entry := f.prior.entries _ _ get
  rw [md] at entry
  exact entry.2.2.2 on r mem

theorem Frame.back
    (ok : PoolPtrBackedWith p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) q d et v) :
    PoolPtrBackedWith p h' (publish g.pools pid stamp) g.atoms g.log
      (OwnedEntry p h g.pools g.atoms g.log) q d et v := by
  obtain ⟨blk,get,old⟩ := ok.block
  obtain ⟨c,hit,e⟩ := f.patch.block _ _ get
  refine ⟨⟨c,hit,?_⟩,?_,?_⟩
  · rw [SoundnessEffect.BlockEq.form e]
    refine ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,?_⟩
    intro pe found
    obtain ⟨_,find,rfl⟩ := Shared.prior found
    intro md lt
    exact old.2.2.2.2 _ find md lt
  · intro static
    have safe : Clear (Outside l o n) d.loc d.lo d.hi :=
      fun k _ _ => f.patch.staticBlock _ _ get (old.2.2.2.1 static) k
    obtain ⟨cp,vis,seen⟩ := ok.static static
    exact ⟨cp,f.transport.2 _ _ _ vis Keep.unit safe,f.patch.seen safe seen⟩
  intro pe find alive
  obtain ⟨pe,getPe,rfl⟩ := Shared.prior find
  change pe.alive = true at alive
  have dyn := ok.dynamic pe getPe alive
  rw [show (adjust pid stamp q pe).mode = pe.mode from rfl]
  cases md : pe.mode <;> rw [md] at dyn
  · obtain ⟨slots,der,vis,seen⟩ := dyn
    by_cases eq : q = pid
    · subst q
      rw [adjust,ite_eq_left rfl]
      have writer := f.writer _ getPe
      have le := View.join_le (View.trans writer.2.2.1 (View.left stamp v)) (View.right _ _)
      refine ⟨slots,?_,?_,f.after seen le (View.left _ _)⟩
      · intro lt
        obtain ⟨z,mem,proof⟩ := der lt
        exact ⟨z,mem,(f.edit.descend proof (writer.2.2.2 z mem)).1⟩
      rcases Nat.eq_or_lt_of_le old.2.1 with same | lt
      · obtain ⟨x,a,b⟩ := d
        change a = b at same; subst b
        exact .nil
      obtain ⟨z,mem,proof⟩ := der lt
      exact f.edit.range le (View.left _ _) (derivedCopy proof (f.root getPe md alive mem).copy)
        vis (f.edit.descend proof (writer.2.2.2 z mem)).2
    rw [adjust,ite_eq_right eq]
    have safe : Clear (Outside l o n) d.loc d.lo d.hi := fun k lo hi =>
      f.patch.slot _ (f.rw getPe md eq) _ _ (.inl (by rw [slots _ lo hi]; rfl))
    refine ⟨slots,?_,f.transport.2 _ _ _ vis Keep.unit safe,f.patch.seen safe seen⟩
    intro lt
    obtain ⟨z,mem,proof⟩ := der lt
    have sat := f.root getPe md alive mem
    exact ⟨z,mem,(f.patch.derived proof (fun k lo hi => f.patch.slot _ (f.rw getPe md eq)
      _ _ (.inl (by rw [sat.covered k lo hi]; rfl)))).1⟩
  · obtain ⟨⟨inner,vis,cp,frz,wv⟩,tickets,seen⟩ := dyn
    have safe : Clear (Outside l o n) d.loc d.lo d.hi := by
      intro k lo hi
      rcases tickets k lo hi with ⟨blk,gb,st⟩ | ⟨z,owner,path,found,_,owned⟩
      · exact f.patch.staticBlock _ _ gb st k
      have ne : z ≠ pid := by
        rcases (f.follow path (.inr ⟨_,getPe,alive⟩) (f.other getPe md)).2 with zero|ne
        · rw [zero,f.prior.static] at found; cases found
        exact ne
      rcases owned with ⟨rw,slot⟩ | ⟨w,mem,read⟩
      · exact f.patch.slot _ (f.rw found rw ne) _ _ (.inl (by rw [slot]; rfl))
      exact f.patch.slot _ (f.world (v := v) found ne mem).fac _ _ (.inl read)
    refine ⟨⟨inner,f.transport.2 _ _ _ vis (f.hidden frz) safe,cp,frozen frz,
      f.worldVis (f.hidden frz) wv⟩,?_,f.patch.seen safe seen⟩
    intro k lo hi
    rcases tickets k lo hi with ⟨blk,gb,st⟩ | ⟨z,owner,path,found,on,owned⟩
    · obtain ⟨b,hb,eq⟩ := f.patch.block _ _ gb
      exact .inl ⟨b,hb,eq.static.trans st⟩
    exact .inr ⟨z,_,dom path,published found _ _,on,owned⟩

theorem Frame.pointer {cur eff ty z}
    (vis : PointerVisibleWith p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) i cur eff ty z) :
    PointerVisibleWith p h' (publish g.pools pid stamp) g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) i cur eff ty z := by
  cases ty with
  | ptr ty owner lo hi =>
    cases owner <;> cases z <;> try trivial
    obtain ⟨pid,stop,u,id,start,last,res,back⟩ := vis
    exact ⟨pid,stop,u,id,start,last,res,fun live => f.back (back (wasLive live))⟩
  | closure pr sid idx xs =>
    cases z <;> try trivial
    obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,⟨blk,get,al⟩,back⟩ := vis
    obtain ⟨c,hit,e⟩ := f.patch.block _ _ get
    exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,
      ⟨c,hit,e.base.symm ▸ al⟩,fun live => f.back (back (wasLive live))⟩
  | _ => trivial

theorem Frame.packVis {z e}
    (vis : FrozenPack p h g.pools g.atoms g.log v z e) :
    FrozenPackWith p h' (publish g.pools pid stamp) g.atoms g.log
      (OwnedEntry p h g.pools g.atoms g.log) v z e := by
  obtain ⟨⟨pd,a,sat,caps⟩,frz,wv,own⟩ := vis
  exact ⟨⟨pd,a,(f.patch.entry sat).mono_pools (fun _ _ => dom),f.transport.1 _ _ _ caps (f.hidden frz)⟩,
    frozen frz,f.worldVis (f.hidden frz) wv,own⟩

theorem Frame.owned {e}
    (vis : OwnedEntry p h g.pools g.atoms g.log v e) :
    OwnedEntry p h' (publish g.pools pid stamp) g.atoms g.log v e := by
  refine ⟨OwnedEntry p h g.pools g.atoms g.log,?_,vis⟩
  intro u en hr
  obtain ⟨pd,a,sat,vis⟩ := hr.unfold
  refine ⟨pd,a,(f.patch.entry sat).mono_pools (fun _ _ => dom),?_⟩
  intro j ty z get slot
  obtain ⟨ptr,tags,subs⟩ := vis j ty z get slot
  refine ⟨f.pointer ptr,?_,?_⟩
  · intro k ps pv owner eq
    obtain ⟨sub,n,hx,ref.toLogRef.toDomAt,idx,ok,ro⟩ := tags k ps pv owner eq
    refine ⟨sub,n,hx,ref.toLogRef.toDomAt,idx,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr (wasLive live))⟩
  · intro k ps pv n dep owner eq
    obtain ⟨sub,ref.toLogRef.toDomAt,atSlot,ok,ro⟩ := subs k ps pv n dep owner eq
    refine ⟨sub,ref.toLogRef.toDomAt,atSlot,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr (wasLive live))⟩

theorem Frame.visible {cur eff ty z}
    (vis : ValVisible p h g.pools g.atoms g.log i cur eff ty z) :
    ValVisible p h' (publish g.pools pid stamp) g.atoms g.log i cur eff ty z := by
  cases ty with
  | packTag k ps pv o =>
    cases z with
    | word n =>
      obtain ⟨e,ref.toLogRef.toDomAt,idx,extra⟩ := vis
      refine ⟨e,ref.toLogRef.toDomAt,idx,?_⟩
      cases o with
      | own => exact f.owned extra
      | ro =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => (f.packVis (fr (wasLive live))).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j d o =>
    obtain ⟨e,ref.toLogRef.toDomAt,slot,extra⟩ := vis
    refine ⟨e,ref.toLogRef.toDomAt,slot,?_⟩
    cases o with
    | own => exact f.owned extra
    | ro =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => (f.packVis (fr (wasLive live))).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
  | ptr | closure =>
    exact (f.pointer vis).map_R (View.refl _) (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))
  | _ => trivial

theorem Frame.caps {cs}
    (vis : CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      tid fr v i cs w) (fac : Keep rest pid stamp v w) :
    CapListVis p h' (publish g.pools pid stamp) g.atoms g.log (OwnedEntry p h' (publish g.pools pid stamp) g.atoms g.log) tid fr v i cs w :=
  (f.transport.1 _ _ _ vis fac).map_R (View.refl _) (fun _ z => f.owned z)



theorem Frame.loans
    (le : h.maxView.le h'.maxView) (eq : h'.raw.staticLocs = h.raw.staticLocs)
    (stat : h.raw.staticsOk p = true) :
    PoolTableWf p h' g.log (publish g.pools pid stamp) g.atoms g.globalWorld := by
  have old := f.prior
  refine ⟨?_,old.staticCap,?_,fun q ne => live (old.authority q ne),?_,?_,?_,?_,?_,?_⟩
  · rw [publish,SortedMap.find?_mapWithKey,old.static]; rfl
  · intro s mem
    obtain ⟨x,get,vis⟩ := old.permanent s mem
    obtain ⟨k,b,_,bl⟩ := Static.block stat mem
    have loc := bl.loc
    rw [get] at loc; cases loc
    refine ⟨x,by rw [eq]; exact get,?_⟩
    intro tid frame
    exact (f.transport.2 _ _ _ (vis tid frame) Keep.unit
      (fun i _ _ => f.patch.staticBlock _ _ bl.get bl.static i)).map_R (View.refl _) (fun _ z => f.owned z)
  · intro q ne
    obtain ⟨_,get,dead⟩ := old.destroyed _ ne
    exact ⟨_,published get _ _,dead⟩
  · intro q x j ne
    obtain ⟨_,get⟩ := old.present _ _ _ ne
    exact ⟨_,published get _ _⟩
  · intro q pe hit
    obtain ⟨_,get,rfl⟩ := Shared.prior hit
    have tickets := old.tickets _ _ get
    exact tickets
  · intro q pe hit md
    obtain ⟨pe,get,rfl⟩ := Shared.prior hit
    change pe.mode = .rw at md
    obtain ⟨view,wr⟩ := old.writes _ _ get md
    by_cases same : q = pid
    · subst q
      rw [adjust,ite_eq_left rfl]
      refine ⟨f.bounded,?_⟩
      intro a d mem x j cov slot
      by_cases inside : l = x ∧ o ≤ j ∧ j < o+n
      · obtain ⟨rfl,left,right⟩ := inside
        exact Nat.le_trans (f.caught.caught _ left right) (View.left stamp d.initView _)
      rw [f.patch.maxTs _ _ inside]
      exact Nat.le_trans (wr a d mem x j cov slot)
        (View.join_le (View.trans (f.writer _ get).2.2.1 (View.left _ _)) (View.right _ _) _)
    rw [adjust,ite_eq_right same]
    refine ⟨View.trans view le,?_⟩
    intro a d mem x j cov slot
    rw [f.patch.maxTs _ _ (f.patch.slot _ (f.rw get md same) _ _ (.inl (by rw [slot]; rfl)))]
    exact wr a d mem x j cov slot
  · intro q pe sync hit md d m
    obtain ⟨pe,get,rfl⟩ := Shared.prior hit
    change pe.mode = .ro sync at md
    obtain ⟨view,seen⟩ := old.frozen q pe sync get md d m
    have memW : d.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,md]; exact .tail _ (mem_map_of_mem _ m)
    exact ⟨View.trans view le,f.patch.bytes (f.world (v := .empty) get (f.other get md) memW).fac seen⟩
  intro q pe hit
  obtain ⟨pe,get,rfl⟩ := Shared.prior hit
  have entry := old.entries q pe get
  rw [show (adjust pid stamp q pe).mode = pe.mode from rfl]
  cases md : pe.mode <;> rw [md] at entry
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
    intro a d mem
    have sat := entry.2.2.2 a d mem
    obtain ⟨blk,gb,dyn⟩ := sat.block
    obtain ⟨c,hit,e⟩ := f.patch.block _ _ gb
    refine ⟨View.trans sat.view le,⟨c,hit,fun lt => e.static.trans (dyn lt)⟩,sat.copy,sat.covered,?_⟩
    intro tid frame
    by_cases same : q = pid
    · subst q
      rw [adjust,ite_eq_left rfl]
      have writer := f.writer _ get
      exact (f.edit.range (View.join_le (View.trans writer.2.2.1 (View.left stamp d.initView))
        (View.right _ _)) (View.left _ _) sat.copy (sat.initialized tid frame)
        (writer.2.2.2 d mem)).map_R (View.refl _) (fun _ z => f.owned z)
    rw [adjust,ite_eq_right same]
    exact (f.transport.2 _ _ _ (sat.initialized tid frame) Keep.unit
      (fun k lo hi => f.patch.slot _ (f.rw get md same) _ _
        (.inl (by rw [sat.covered k lo hi]; rfl)))).map_R (View.refl _) (fun _ z => f.owned z)
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,fun d mem => ?_,entry.2.2.2.2⟩
    obtain ⟨lt,view,cov,fc⟩ := entry.2.2.2.1 d mem
    exact ⟨lt,View.trans view le,cov,fc⟩

theorem Frame.encoding (ch : Changes l o n h.raw h'.raw)
    {t u m} (enc : AtomicEncoding p h g.log g.pools g.atoms m t u) :
    AtomicEncoding p h' g.log (publish g.pools pid stamp) g.atoms m t u := by
  cases t with
  | scalar | pair128 => exact enc
  | ptr =>
    obtain ⟨k,e,pd,a,r,ty,get,sat,id,ps,disc,rep,sb,vis,ok⟩ := enc
    refine ⟨k,e,pd,a,r,ty,get,(f.patch.entry sat).mono_pools (fun _ _ => dom),id,
      by rw [ps.eq]; exact DomPoolsAt.refl ..,disc,rep,f.patch.slots sb,f.owned vis,?_⟩
    intro on
    obtain ⟨read,ptr,values⟩ := ok (fun q mem => wasLive (on q mem))
    refine ⟨(ch.decode ..).trans read,?_,fun j v x gt gx => f.visible (values j v x gt gx)⟩
    intro k j mem
    obtain ⟨b,gb,alive,lt⟩ := ptr k j mem
    obtain ⟨c,hit,e⟩ := ch.block gb
    exact ⟨c,hit,e.alive.trans alive,e.size.symm ▸ lt⟩

omit f
variable {off : Nat} {bs : List UInt8} {m : MemMsg}
theorem Frame.atoms (f : Frame p g s.heap h rest pid l off bs.length ty stamp)
    (noAtomic : ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj)
    (wr : Ordinary p.wordWidth s t r l off bs h m) (heap : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld) :
    AtomicTableWf p h g.log (publish g.pools pid stamp) g.atoms := by
  have old := heap.atomic
  have sub (x) (hx : x ∈ h.msgs) (atom : x.isAtomic = true) : x ∈ s.heap.msgs := by
    rw [wr.hist] at hx
    rcases List.mem_cons.mp hx with rfl|mem
    · cases wr.kind.symm.trans atom
    exact mem
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx a
    rw [wr.phases]; exact old.generation _ (sub x hx a) a
  · rw [wr.phases]; exact old.activeGen
  · rw [wr.phases]; exact old.active
  · rw [wr.phases]; exact old.objects
  · intro j a ga
    have look := (old.objects _ _ ga).2.2.2
    have safe : Clear (Outside l off bs.length) a.loc a.phase.off (a.phase.off + a.phase.width) := by
      intro i lo hi bad
      obtain ⟨d,slot⟩ := heap.atomicSlots _ _ _ (SoundnessEffect.active_byte look lo hi)
      rw [← bad.1] at slot
      exact noAtomic _ bad.2.1 bad.2.2 d _ slot
    obtain ⟨x,mem,obj,ts,read⟩ := old.latest j a ga
    refine ⟨x,by rw [wr.hist]; exact .tail _ mem,obj,?_,(f.patch.read _ _ _ safe).trans read⟩
    exact ts.trans (SoundnessEffect.range_congr (fun _ lo hi => (outTime wr (safe _ lo hi)).symm))
  · intro j a ga x hx atom kid
    exact old.shape j a ga x (sub x hx atom) atom kid
  intro j a ga x hx ok
  obtain ⟨size,v,valid⟩ := old.messages j a ga x (sub x hx (Bool.and_eq_true_iff.mp ok).1) ok
  exact ⟨size,View.trans v (increases wr),f.encoding (writeChanges wr.write) valid⟩

theorem Frame.heap {k : Nat} {prior : ThreadState} (f : Frame p g s.heap h rest pid l off bs.length ty stamp)
    (noAtomic : ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj)
    (get : s.threads.find? k = some prior) (next : u.nextFrameId = prior.nextFrameId)
    (wr : Ordinary p.wordWidth s t r l off bs h m) (old : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld) :
    ConcHeapSat p (install s h k u) g.log (publish g.pools pid stamp) g.atoms g.globalWorld := by
  have ch := writeChanges wr.write
  have le := increases wr
  have loans := f.loans le ch.1 old.heap.statics
  refine ⟨old.toFreshKeys.insert get next,wr.consistent,?_,old.history.mono_pools (fun _ _ => dom),ch.heap old.heap wr.consistent.geometry,
    loans,f.atoms noAtomic wr old,?_,old.positive,?_,?_,?_,?_,?_,old.featSound⟩
  · change CodeAddrsOk p h.raw.codeAddrs
    rw [ch.2.1]; exact old.code
  · intro j k ph get
    change h.phases.active.find? (j,k) = some ph at get
    rw [wr.phases] at get; exact old.atomicSlots _ _ _ get
  · change Conc.highWater h.raw 0 ≤ s.nextAddr
    rw [SoundnessEffect.Changes.water ch]; exact old.water
  · exact View.trans (wr.fence.symm ▸ old.fence) le
  · exact View.trans (wr.sc.symm ▸ old.sc) le
  · intro key v get
    change h.sliceInit.find? key = some v at get
    rw [wr.init] at get
    exact View.trans (old.sliceInitBound _ _ get) le
  intro key v get
  change h.fieldOrigins.find? key = some v at get
  rw [wr.origins] at get
  exact View.trans (old.fieldOriginsBound _ _ (Transfer.erased get)) le



private theorem poolHole {xs : List (Nat × PoolEntry)} (mem : (pid,pe) ∈ xs)
    (md : pe.mode = .rw) (prod : worldProduct (xs.flatMap fun p => p.2.worlds) = some w) :
    ∃ rest, PCM.op pe.rwBytes rest = some w ∧
      ∀ q a, q ≠ pid → (q,a) ∈ xs → ∃ z, worldProduct a.worlds = some z ∧ Factor z rest := by
  induction xs generalizing w with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.flatMap_cons] at prod
    obtain ⟨a,b,head,tail,op⟩ := (SoundnessPureGhost.product_append _ _).mp prod
    rcases List.mem_cons.mp mem with rfl | m
    · change worldProduct pe.worlds = some a at head
      rw [PoolEntry.worlds,md,worldProduct,worldProduct,Option.bind_some,
        show PCM.op pe.rwBytes WorldPerm.empty = some pe.rwBytes from PCM.op_unit_right _] at head
      cases head
      refine ⟨b,op,?_⟩
      intro q e ne hit
      have sub := (List.mem_cons.mp hit).resolve_left (fun eq => ne (congrArg Prod.fst eq))
      obtain ⟨_,_,pr,j⟩ := (ConcStateWf.flatMap_worlds_factor) sub tail
      exact ⟨_,pr,_,j⟩
    obtain ⟨u,cut,peers⟩ := ih m tail
    obtain ⟨z,other,all⟩ := PCM.op_assoc_swap cut op
    refine ⟨z,all,?_⟩
    intro q e ne hit
    rcases List.mem_cons.mp hit with rfl|sub
    · exact ⟨_,head,_,other⟩
    obtain ⟨_,pr,fac⟩ := peers q e ne sub
    exact ⟨_,pr,fac.trans ⟨_,(PCM.op_comm ..).trans other⟩⟩

private theorem poolRoot {s r : RwSlice} {rs : List RwSlice}
    (pw : rs.Pairwise (fun a b => ∀ x j, a.Covers x j → ¬ b.Covers x j))
    (ms : s ∈ rs) (mr : r ∈ rs) (a : s.Covers x j) (b : r.Covers x j) : s = r := by
  induction rs with
  | nil => cases ms
  | cons h t ih =>
    cases pw with
    | cons hd tl =>
      cases ms with
      | head =>
        cases mr with
        | head => rfl
        | tail _ m => exact False.elim (hd _ m _ _ a b)
      | tail _ m =>
        cases mr with
        | head => exact False.elim (hd _ m _ _ b a)
        | tail _ m' => exact ih tl m m'

theorem Edit.roots (e : Edit p g h h' b l o n ty stamp)
    (tab : PoolTableWf p h g.log g.pools g.atoms g.globalWorld)
    (get : g.pools.find? pid = some pe) (md : pe.mode = .rw) (on : pe.alive = true)
    (back : PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,o,o+n⟩ ty v) :
    ∀ r ∈ pe.rwSlices, Plans p h h' l o n ty r.toByteRange r.ty := by
  have entries := tab.entries _ _ get
  have dyn := back.dynamic pe get on
  rw [md] at entries dyn
  obtain ⟨z,mem,path⟩ := dyn.2.1 (Nat.lt_add_of_pos_right e.pos)
  have inc : Contains l o n ⟨l,o,o+n⟩ := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  have bound := contains path inc
  intro r mr
  have root := entries.2.2.2 on z mem
  have sub := e.ascend path inc (fun _ _ => singlePlan e.size .replace)
    root.copy (root.initialized 0 0)
  intro s sz pos j lo hi dv
  by_cases overlap : r.loc = l ∧ r.lo < o+n ∧ o < r.hi
  · have same := poolRoot entries.2.2.1 mem mr (x := l) (j := max o r.lo)
      ⟨bound.1,Nat.le_trans bound.2.1 (Nat.le_max_left ..),Nat.lt_of_lt_of_le
        (Nat.max_lt.mpr ⟨Nat.lt_add_of_pos_right e.pos,overlap.2.1⟩) bound.2.2⟩
      ⟨overlap.1,Nat.le_max_right ..,Nat.max_lt.mpr ⟨overlap.2.2,Nat.lt_of_le_of_lt lo
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) hi)⟩⟩
    subst r; exact sub s sz pos j lo hi dv
  refine .clear ?_
  intro m size; cases sz.symm.trans size
  intro i left right bad
  exact overlap ⟨bad.1.symm,Nat.lt_of_le_of_lt (Nat.le_trans lo left) bad.2.2,
    Nat.lt_of_le_of_lt bad.2.1 (Nat.lt_of_lt_of_le right hi)⟩

def TicketFree (rest : WorldPerm) (pid : Nat) (w : WorldPerm) :=
  Factor w rest ∧ w.lookup (.poolCap pid) = .empty

theorem TicketFree.part {z} (ok : TicketFree rest pid w) (fac : Factor z w) :
    TicketFree rest pid z := by
  refine ⟨fac.trans ok.1,?_⟩
  obtain ⟨_,op⟩ := fac
  have lk := SortedFinMap.op_lookup op (.poolCap pid)
  rw [ok.2] at lk
  exact permEmpty lk

theorem TicketFree.keep (ok : TicketFree rest pid w) : Keep rest pid stamp v w :=
  ⟨ok.1,fun ne => False.elim (ne ok.2)⟩

theorem Edit.build (e : Edit p g s.heap h (publish g.pools pid stamp) l off bs.length ty stamp)
    (ctx : Context p types env ft g s t a w) (wr : Ordinary p.wordWidth s t r l off bs h m)
    (get : g.pools.find? pid = some pe) (md : pe.mode = .rw) (on : pe.alive = true)
    (cover : ∀ j, off ≤ j → j < off+bs.length → pe.rwBytes.lookup (.slot l j) = .share .one)
    (back : PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,off,off+bs.length⟩ ty v)
    (held : Factor (WorldPerm.poolCapPerm pid (.share .one)) g.threadWorld)
    (prev : pe.lastWriteView.le stamp) (max : stamp.le h.maxView)
    (seen : RangeVisible h ⟨l,off,off+bs.length⟩ stamp) :
    ∃ rest, Frame p g s.heap h rest pid l off bs.length ty stamp ∧ Factor g.threadWorld rest ∧
      ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj := by
  have sep := ctx.valid.separated
  obtain ⟨z,split,peers⟩ := poolHole ((SortedMap.find?_eq_some_iff_mem ..).mp get) md sep.pools
  obtain ⟨rest,sum,cut⟩ := PCM.op_assoc_swap split sep.total
  have slots (j) (lo : off ≤ j) (hi : j < off+bs.length) :
      rest.lookup (.slot l j) = .empty ∧ g.globalWorld.lookup (.slot l j) = .share .one := by
    have eq := SortedFinMap.op_lookup cut (.slot l j)
    rw [cover j lo hi] at eq
    have none := Perm.exclusive_share_one _ _ eq
    rw [none,PCM.op_unit_right] at eq
    exact ⟨none,(Option.some.inj eq).symm⟩
  have peer : TicketFree rest pid z := by
    obtain ⟨_,part⟩ := held
    obtain ⟨_,op,all⟩ := PCM.op_assoc_right part sum
    exact ⟨⟨_,(PCM.op_comm ..).trans sum⟩,
      (TicketFree.part (rest := rest) ⟨⟨_,(PCM.op_comm ..).trans all⟩,
        WorldPerm.poolCap_one_exclusive _ all⟩ ⟨_,(PCM.op_comm ..).trans op⟩).2⟩
  refine ⟨rest,⟨e,?_,ctx.heap.loans,⟨_,(PCM.op_comm ..).trans cut⟩,?_,?_,?_,max,seen⟩,⟨_,sum⟩,?_⟩
  · refine ⟨e.geom,wr.consistent,fun _ _ => outTime wr,e.read,e.defined,?_,?_,?_,?_,?_,e.layout⟩
    · intro j b get st i eq
      rw [← eq.1] at get
      have write := wr.write
      rw [RawHeap.writeBytes,get] at write
      dsimp only at write
      split at write
      · rename_i good; cases st.symm.trans good.2.1
      cases write
    · intro w fac j k rd bad
      change Factor w rest at fac
      obtain ⟨rfl,lo,hi⟩ := bad
      obtain ⟨_,op⟩ := fac
      have hit := SortedFinMap.op_lookup op (.slot l k)
      rw [(slots _ lo hi).1] at hit
      rw [permEmpty hit] at rd
      rcases rd with bad|bad <;> cases bad
    all_goals intros <;> contradiction
  · intro q a find ne
    obtain ⟨x,prod,fac⟩ := peers q a ne ((SortedMap.find?_eq_some_iff_mem ..).mp find)
    exact ⟨x,prod,fun _ => (peer.part fac).keep⟩
  · intro q a find ne w mem
    obtain ⟨x,prod,fac⟩ := peers q a ne ((SortedMap.find?_eq_some_iff_mem ..).mp find)
    exact (peer.part (SoundnessEffect.Factor.frame fac prod mem)).2
  · intro other hit
    cases get.symm.trans hit
    exact ⟨md,on,prev,e.roots ctx.heap.loans get md on back⟩
  intro j lo hi d obj eq; cases (slots _ lo hi).2.symm.trans eq


def update (g : ConcGhost) (pid : Nat) (stamp : View) := {g with pools := publish g.pools pid stamp}

theorem Frame.carry (f : Frame p g h h' rest pid l o n ty stamp) :
    SoundnessPureGhost.Carry p h h' g.pools (publish g.pools pid stamp) g.atoms g.atoms
      g.log g.log (fun _ => True) (TicketFree rest pid) := by
  refine SoundnessPureGhost.Carry.mk ?_ ?_
  · intro i cur eff ty x _ sat vis
    exact ⟨(f.patch.value sat).mono_pools (fun _ _ => dom),f.visible vis⟩
  intro tid frame v i cs w keep vis
  exact f.caps vis keep.keep

variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {tail rem : WorldPerm}

theorem Frame.frames (f : Frame p g s.heap h rest pid l o n ty stamp)
    (c : SchedChoice) (inc : s.heap.maxView.le h.maxView) (joined : u.joined = false) :
    SoundnessPureGhost.Frames p env s (install s h c.tid u) g (update g pid stamp)
      g.log g.log (fun _ => True) (TicketFree rest pid) := by
  refine SoundnessPureGhost.Frames.mk f.carry inc (Nat.le_refl _) (fun _ _ safe => f.patch.bytes safe.1) ?_
  intro j u₀ bg get hit live
  by_cases eq : j = c.tid
  · subst j
    exact ⟨u,bg,SortedMap.find?_insert_same ..,hit,joined,rfl⟩
  exact ⟨u₀,bg,(SortedMap.find?_insert_ne _ _ eq).trans get,hit,live,rfl⟩

theorem Frame.peers (f : Frame p g s.heap h rest pid l o n ty stamp)
    (sch : Scheduled p types env ft g s c t tg next y)
    (pr : Protected g c.tid tg rem tail) (free : TicketFree rest pid tail)
    (inc : s.heap.maxView.le h.maxView) (_done : u.completed = none) (joined : u.joined = false)
    (j : Nat) (ne : j ≠ c.tid) :
    (update g pid stamp).ThreadAt p types env (install s h c.tid u) g.log j := by
  have old := sch.ctx.valid.threads _ (packLogExt_refl _) j
  have frames := f.frames (env := env) c inc joined
  cases get : s.threads.find? j with
  | none =>
    unfold ConcGhost.ThreadAt at old ⊢
    rw [get] at old
    change Option.Rel _ ((s.threads.insert c.tid u).find? j) (g.threads.find? j)
    rw [SortedMap.find?_insert_ne _ _ ne,get]
    cases hit : g.threads.find? j <;> rw [hit] at old
    · exact .none
    cases old
  | some peer =>
    obtain ⟨ag,hit,_⟩ := SoundnessEffect.at_thread sch.ctx.valid get (packLogExt_refl _)
    have safe := free.part (pr.peer _ _ ne hit)
    exact SoundnessPureGhost.Frames.thread frames get hit ((SortedMap.find?_insert_ne _ _ ne).trans get)
      hit old (SoundnessPureGhost.ready_of_all old get hit (fun _ => trivial))
      safe (fun _ _ op => safe.part ⟨_,op⟩)

theorem witness (get : s.threads.find? c.tid = some t)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m) (old : g.AtomicWitness s)
    (grow : t.curView.le u.curView) : (update g pid stamp).AtomicWitness (install s h c.tid u) := by
  intro k a msg hit mem matchObj
  change msg ∈ h.msgs at mem
  rw [wr.hist] at mem
  rcases List.mem_cons.mp mem with rfl|prior
  · cases wr.kind.symm.trans (Bool.and_eq_true_iff.mp matchObj).1
  rcases old _ _ _ hit prior matchObj with ⟨j,b,ag,d,find,look,slot,ts,rel⟩|⟨q,pe,el,d,found,inPs,more⟩
  · left
    by_cases same : j = c.tid
    · subst j
      cases find.symm.trans get
      exact ⟨_,u,_,d,SortedMap.find?_insert_same ..,look,slot,View.trans ts grow,View.trans rel grow⟩
    exact ⟨_,b,_,d,(SortedMap.find?_insert_ne _ _ same).trans find,look,slot,ts,rel⟩
  exact .inr ⟨q,_,el,d,published found _ _,inPs,more⟩


def advanced (t : ThreadState) (next : Expr) (_r : Nat) (m : MemMsg) :=
  (resumed t next).wrote m.stamp

private theorem Frame.commitAt
    (f : Frame p g s.heap h rest pid l off bs.length ty (advanced t next r m).curView)
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (pr : Protected g c.tid tg rem tail) (free : TicketFree rest pid tail)
    (fac : Factor g.threadWorld rest)
    (noAtomic : ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj) :
    PostAt p types env g s c tg h s.nextAddr (advanced t next r m) Eq
      (update g pid (advanced t next r m).curView) tg := by
  let u := advanced t next r m
  let g' := update g pid u.curView
  have ctx := sch.ctx
  have old := ctx.valid
  obtain ⟨_,hit,id,lt,wf,_⟩ := SoundnessEffect.at_thread old sch.get (packLogExt_refl _)
  rw [sch.ghost] at hit; cases hit
  have body := wf.body
  rw [ThreadBodyWf,sch.active] at body
  have grow := grown (resumed t next) m.stamp
  have bd := bounds ctx wr
  have done : u.completed = none := sch.active
  have joined : u.joined = false := body.1
  have frames := f.frames (env := env) c (increases wr) joined
  have ready : SoundnessPureGhost.Ready p env s g g.log t tg (fun _ => True) :=
    SoundnessPureGhost.ready_of_all
    (old.threads _ (packLogExt_refl _) _) sch.get sch.ghost (fun _ => trivial)
  have active := SoundnessPureGhost.Ready.active ready sch.active
  refine ⟨?_,done,sch.ghost,fun _ _ => rfl,rfl,rfl,packLogExt_refl _,fun ret => ret,
    fun _ _ hit => ⟨_,published hit pid u.curView,rfl,rfl⟩,?_⟩
  case refine_2 =>
    intro q pe' hit
    obtain ⟨pe,get,rfl⟩ := Shared.prior (b := g.pools) (pid := pid) (stamp := u.curView) hit
    exact ⟨pe,get,rfl⟩
  apply SoundnessPureGhost.close_model
  · exact f.heap (k := c.tid) (u := u) noAtomic sch.get rfl wr ctx.heap
  · exact ⟨old.separated.threads,(total ..).trans old.separated.pools,old.separated.total⟩
  · exact witness sch.get wr old.atomicWitness grow.cur
  intro j
  by_cases same : j = c.tid
  · subst j
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? c.tid) (g.threads.find? c.tid)
    rw [SortedMap.find?_insert_same,sch.ghost]
    refine .some ⟨id,lt,⟨⟨bd.release,bd.current,bd.acquire,writtenBytes wr ctx.views.readable⟩,wf.used,?_⟩,
      fun _ => ⟨SoundnessPureGhost.Frames.handles frames active.2.1,
        fun a ma => SoundnessPureGhost.Frames.handles frames (active.2.2 a ma).2⟩⟩
    unfold ThreadBodyWf
    rw [done]
    refine ⟨joined,?_,⟨ft,ctx.func,sch.cont,sch.verified⟩,body.2.2.2.1,?_,body.2.2.2.2.2⟩
    · obtain ⟨_,_,thread,_⟩ := ConcStateWf.thread_disjoint_world old sch.ghost
      have sub := sch.frame.trans (Factor.trans ⟨_,thread⟩ fac)
      have caps := f.caps (ctx.act.resources.map_R grow.cur (fun _ ent => ent.mono grow.cur))
        ⟨sub,fun _ => View.refl _⟩
      refine ⟨ctx.act.func,ctx.act.agreement,ctx.act.context,ctx.act.valsClosed,ctx.act.capsClosed,
        ctx.act.realizes,?_,caps,fun _ _ get => SoundnessEffect.CapList_linked caps
          (SoundnessEffect.cap_mem get),ctx.act.stack⟩
      intro j v hit
      obtain ⟨z,get,sat,vis⟩ := ctx.act.regsSat _ _ hit
      exact ⟨z,get,(f.patch.value sat).mono_pools (fun _ _ => dom),
        (f.visible vis).mono grow.cur (grow.eff _)⟩
    exact SoundnessPureGhost.Carry.saved f.carry body.2.2.2.2.1
      (fun a ma => ⟨trivial,free.part (pr.saved _ ma)⟩)
      (fun _ safe vis => (f.patch.bytes safe.1 vis).mono wr.consistent grow.cur) rfl grow.cur grow.acq
  exact f.peers sch pr free (increases wr) done joined j same

private theorem Frame.commitPost
    (f : Frame p g s.heap h rest pid l off bs.length ty (advanced t next r m).curView)
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (pr : Protected g c.tid tg rem tail) (free : TicketFree rest pid tail)
    (fac : Factor g.threadWorld rest)
    (noAtomic : ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj) :
    Post p types env g s c tg h s.nextAddr (advanced t next r m) Eq :=
  ⟨_,_,f.commitAt sch wr pr free fac noAtomic⟩

theorem Frame.commit
    (f : Frame p g s.heap h rest pid l off bs.length ty (advanced t next r m).curView)
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (pr : Protected g c.tid tg rem tail) (free : TicketFree rest pid tail)
    (fac : Factor g.threadWorld rest)
    (noAtomic : ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj) :
    ConcStateWf p types (install s h c.tid (advanced t next r m)) := by
  obtain ⟨g',_,ok,_⟩ := (Frame.commitPost f sch wr pr free fac noAtomic)
  exact ⟨sch.wf.verified,sch.wf.collected,sch.wf.status,fun _ => ⟨env,g',sch.ctx.index,ok⟩⟩

private theorem storePoolFrame {pr dep cap} {source : E}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (site : Site p ft g s (resumed t next) tg.toActivation r source (.pool pr dep) lo hi l off n)
    (cp : source.isCopy p.schema p.packs = true)
    (auth : Authority g tg.ctx tg.inst tg.frameWorld cap l off n source lo hi (.pool pr dep))
    (res : resolveElem tg.inst.poolId source = some ty)
    (len : bs.length = n) (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (post : Written p g s (resumed t next) h l off ty .empty)
    (leaf : ∀ k ps, ty ≠ .data k ps) :
    (∃ pid pe rest rem tail,
      g.pools.find? pid = some pe ∧
      (∃ v, PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,off,off+bs.length⟩ ty v) ∧
      Frame p g s.heap h rest pid l off bs.length ty (advanced t next r m).curView ∧
      Protected g c.tid tg rem tail ∧ TicketFree rest pid tail ∧ Factor g.threadWorld rest ∧
      ∀ j, off ≤ j → j < off+bs.length → ∀ d obj, g.globalWorld.lookup (.slot l j) ≠ .atomic d obj) ∧
      AccessDelta s g c ⟨c.tid,.ordStore l off n m.ts⟩ := by
  subst n
  obtain ⟨pid,pe,capAt,key,get,md,on,cover⟩ := auth
  have ctx := sch.ctx
  obtain ⟨_,key',_,_,seen⟩ := ctx.act.linked _ _ capAt
  cases key.symm.trans key'
  obtain ⟨q,stop,et,key',_,last,res',back⟩ := site.visible
  cases key.symm.trans key'
  cases res.symm.trans res'
  cases last.symm.trans site.last
  have pointer := back (.inr ⟨_,get,on⟩)
  have held : Factor (WorldPerm.poolCapPerm pid (.share .one)) tg.frameWorld := by
    obtain ⟨_,cap,fac⟩ := Phi.hidden (SoundnessEffect.cap_mem capAt) ctx.act.resources
    cases cap with
    | flat den =>
      obtain ⟨_,id,den⟩ := option_bind_some den
      cases key.symm.trans id
      cases den
      exact fac
  have ticket := exclusiveAt (held.trans sch.frame) Perm.exclusive_share_one
    (k := .poolCap pid) (by rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq])
  refine ⟨?_,by
    refine ⟨by intros; contradiction,?_,by intros; contradiction,?_,
      (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
    · intro _ _ _ _ eq
      cases eq
      let view := if dep then t.effView r else t.curView
      have le : pe.lastWriteView.le view := by
        apply View.trans (seen rfl _ get)
        unfold view
        split
        · exact View.left _ _
        exact View.refl _
      have dyn := pointer.dynamic pe get on
      rw [md] at dyn
      have visible : RangeVisible s.heap ⟨l,off,off+bs.length⟩ (pe.lastWriteView.join view) :=
        dyn.2.2.2
      rw [View.le_iff_join_eq.mp le] at visible
      refine ⟨site.pos,siteBelow sch site,t,tg,view,sch.get,sch.ghost,?_,visible,
        fun j lo hi => .inr (.inr ⟨pid,pe,ticket,get,on,md,cover j lo hi⟩)⟩
      exact accessView t r dep
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e⟩
  obtain ⟨rem,op⟩ := held
  obtain ⟨tail,pr,tailOp⟩ := enclose
    (Q := fun w => PCM.op (WorldPerm.poolCapPerm pid (.share .one)) w = some g.threadWorld)
    sch op (fun w j => ⟨w,⟨_,PCM.op_unit_right _⟩,j⟩)
  let v := (advanced t next r m).curView
  have before : t.curView.le v := View.left _ _
  have bound := bounds ctx wr
  have ch := writeChanges wr.write
  have edit : Edit p g s.heap h (publish g.pools pid v) l off bs.length ty v := by
    refine ⟨ch.geometry,fun k _ decl => ⟨env,ctx.index,Static.layout_of_get ctx.index ctx.schema
      ((index_layouts ctx.index k).trans decl)⟩,SoundnessEffect.Changes.read ch ctx.heap.consistent.geometry,
      fun _ _ _ _ => SoundnessEffect.Changes.defined ch,fun _ _ => dom,?_,
      (resolvedSize res _).trans site.size,site.pos,leaf⟩
    intro tid fr v' le
    have grow := View.trans before le
    apply post _ _ _ _ _ false grow
    intro ent pd arm copy sat own _
    have cart := copy ((ElemTy.isCopy_resolveElem _ _ res).trans cp)
    refine ⟨(ch.geometry.entry sat).mono_pools (fun _ _ => dom),own.mono grow,?_⟩
    have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    rw [PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp cart arm ma)]
    exact .nil
  obtain ⟨rest,f,fac,noAtom⟩ := edit.build ctx wr get md on cover pointer ⟨_,tailOp⟩
    (View.trans (seen rfl _ get) before) (View.trans bound.current bound.acquire)
    (wr.caught.mono (View.right _ _))
  exact ⟨pid,pe,rest,_,tail,get,⟨_,pointer⟩,f,pr,⟨Factor.trans ⟨_,(PCM.op_comm ..).trans tailOp⟩ fac,
    WorldPerm.poolCap_one_exclusive _ tailOp⟩,fac,noAtom⟩

private theorem storePoolPost {pr dep cap} {source : E}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (site : Site p ft g s (resumed t next) tg.toActivation r source (.pool pr dep) lo hi l off n)
    (cp : source.isCopy p.schema p.packs = true)
    (auth : Authority g tg.ctx tg.inst tg.frameWorld cap l off n source lo hi (.pool pr dep))
    (res : resolveElem tg.inst.poolId source = some ty)
    (len : bs.length = n) (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (post : Written p g s (resumed t next) h l off ty .empty)
    (leaf : ∀ k ps, ty ≠ .data k ps) :
    Post p types env g s c tg h s.nextAddr (advanced t next r m) Eq ∧
      AccessDelta s g c ⟨c.tid,.ordStore l off n m.ts⟩ := by
  obtain ⟨⟨_,_,_,_,_,_,_,f,pr,free,fac,noAtom⟩,access⟩ :=
    storePoolFrame sch site cp auth res len wr post leaf
  exact ⟨f.commitPost sch wr pr free fac noAtom,access⟩

theorem storePool {pr dep cap} {source : E}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (site : Site p ft g s (resumed t next) tg.toActivation r source (.pool pr dep) lo hi l off n)
    (cp : source.isCopy p.schema p.packs = true)
    (auth : Authority g tg.ctx tg.inst tg.frameWorld cap l off n source lo hi (.pool pr dep))
    (res : resolveElem tg.inst.poolId source = some ty)
    (len : bs.length = n) (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (post : Written p g s (resumed t next) h l off ty .empty)
    (leaf : ∀ k ps, ty ≠ .data k ps) :
    ConcStateWf p types (install s h c.tid (advanced t next r m)) := by
  obtain ⟨g',_,ok,_⟩ := (storePoolPost sch site cp auth res len wr post leaf).1
  exact ⟨sch.wf.verified,sch.wf.collected,sch.wf.status,fun _ => ⟨env,g',sch.ctx.index,ok⟩⟩

end Shared

/-! ## Provenance of non-writing memory instructions -/

def ProvWitness (p : Prog) (types : ProgTypes) (env : Verify.Env)
    (g : ConcGhost) (s : ConcState) (m : Placement.ByteMap) (z : Placement.MsgMap)
    (c : SchedChoice) (t : ThreadState) (ft : FuncTypes) (limit : Nat) (op : MemOp) : Prop :=
  ∃ b u ev g',
    Conc.memory p ft limit c s t op = some (b,u,ev) ∧
    GhostStep p types s env g c {b with threads := b.threads.insert c.tid u} g' ⟨c.tid,ev⟩ ∧
    (b.status = .running → ∃ ed,
      Prov.ProvInv p types env {b with threads := b.threads.insert c.tid u} g'
        (ed.bytes m) (ed.messages z) ∧
      Prov.UnaryEdit p types s {b with threads := b.threads.insert c.tid u} m ⟨c.tid,ev⟩ ed)

section Provenance
open Transfer
variable {tg ag : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat} {op : MemOp}
  {bm : Placement.ByteMap} {zs : Placement.MsgMap} {fw : WorldPerm} {g' : ConcGhost}
  {h : ViewHeap} {addr : Nat} {D : WorldPerm → WorldPerm → Prop}

private abbrev Tags := SoundnessEffect.Tags

private theorem Scheduled.identity (sch : Scheduled p types env ft g s c t tg next y) :
    t.tid = c.tid := by
  obtain ⟨_,_,id,_⟩ := SoundnessEffect.at_thread sch.ctx.valid sch.get (packLogExt_refl _)
  exact id

private theorem Scheduled.tags (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs) :
    Tags p s g bm (resumed t next) tg.frameWorld (resumed t next) tg.ctx tg.inst := by
  obtain ⟨caps,vals,_⟩ := inv.threads _ _ _ sch.ghost sch.get sch.active
  rw [← sch.identity] at caps
  exact ⟨caps,vals⟩

private theorem PostAt.changes {P Z}
    (post : PostAt p types env g s c tg h addr u D g' ag)
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (f : Prov.HeapFrame p s {install s h c.tid u with nextAddr := addr} g g' bm P Z)
    (saved : ag.saved = tg.saved) (cur : u.curView = t.curView)
    (calls : u.callStack = t.callStack)
    (actor : P ag.frameWorld →
      Prov.ActivationProv p {install s h c.tid u with nextAddr := addr} g' bm
        c.tid u.frameId u.curView u.effView u.regs ag.toActivation) :
    Prov.ThreadChanges p s {install s h c.tid u with nextAddr := addr} g g' bm := by
  obtain ⟨ok,done,hit,others,_,_,_,returns,_⟩ := post
  intro k a r gh th
  change (s.threads.insert c.tid u).find? k = some r at th
  by_cases eq : k = c.tid
  · subst k
    rw [hit] at gh
    rw [SortedMap.find?_insert_same] at th
    cases gh; cases th
    right
    refine ⟨fun _ => ?_,fun _ h => by cases done.symm.trans h⟩
    obtain ⟨_,_,frames,ret⟩ := inv.threads _ _ _ sch.ghost sch.get sch.active
    obtain ⟨_,get,id,_,old,_⟩ := SoundnessEffect.at_thread sch.ctx.valid sch.get (packLogExt_refl _)
    rw [sch.ghost] at get; cases get
    have body := old.body
    rw [ThreadBodyWf,sch.active] at body
    obtain ⟨_,_,_,_,stack,_⟩ := body
    obtain ⟨_,get',_,_,new,_⟩ := SoundnessEffect.at_thread ok
      (show (install s h c.tid u).threads.find? c.tid = some u from SortedMap.find?_insert_same ..)
      (packLogExt_refl _)
    rw [hit] at get'; cases get'
    have after := new.body
    rw [ThreadBodyWf,done] at after
    obtain ⟨_,tail,sum⟩ := option_bind_some after.2.2.2.2.2.2
    rw [saved] at tail
    obtain ⟨_,_,_,_,total⟩ := ConcStateWf.thread_disjoint_world ok hit
    have safe := f.safe ⟨_,total⟩
    refine ⟨⟨actor (f.smaller ⟨_,sum⟩ safe),?_⟩,returns ret⟩
    rw [← id] at frames
    have kept := f.saved stack frames tail (f.smaller ⟨_,(PCM.op_comm ..).trans sum⟩ safe)
    rw [id] at kept
    rw [calls,saved,cur]
    exact kept
  rw [others k eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at th
  exact .inl ⟨gh,th⟩

private theorem Installed.preserve {P Z}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (post : PostAt p types env g s c tg h addr u D g' ag)
    (f : Prov.HeapFrame p s {install s h c.tid u with nextAddr := addr} g g' bm P Z)
    (log : g'.log = g.log) (ctx : ag.ctx = y) (inst : ag.inst = i)
    (world : ag.frameWorld = fw) (saved : ag.saved = tg.saved)
    (cur : u.curView = t.curView) (calls : u.callStack = t.callStack) (frame : u.frameId = t.frameId)
    (tags : Tags p s g bm (resumed t next) fw u y i) :
    Prov.ThreadChanges p s {install s h c.tid u with nextAddr := addr} g g' bm := by
  apply post.changes sch inv f saved cur calls
  intro safe
  change P ag.frameWorld at safe
  rw [world] at safe
  unfold Prov.ActivationProv
  rw [ctx,inst,world]
  refine ⟨?_,fun _ _ _ hv hit => f.val f.live (tags.2 _ _ _ hv hit) (.inl log)⟩
  have caps : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView i (y.liveCaps.map Prod.snd) fw := tags.1
  rw [sch.identity] at caps
  rw [cur,frame]
  exact f.capList f.live caps safe

private theorem installSame (sch : Scheduled p types env ft g s c t tg next y)
    (up : Updated p g s.heap (resumed t next) tg.toActivation u y i tg.frameWorld)
    (cur : u.curView = t.curView) (bound : Bounds s.heap u) :
    Installed p types env g s c tg s.heap s.nextAddr u Eq y i tg.frameWorld := by
  have old := sch.ctx.valid
  obtain ⟨_,fr⟩ := (SoundnessEffect.quiet_step old sch.ctx.index sch.ctx.schema sch.ctx.quiet
    tg.toActivation u.curView).frame
  refine commitBaseExact (rem := tg.frameWorld) (rest := g.globalWorld)
    (stk := t.hwStack) (used := t.stackUsed) sch up
    (fun wf => by rw [up.same.calls,up.same.stack,up.same.used]; exact wf.used)
    Eq (fun eq a b => by cases eq; exact Option.some.inj (a.symm.trans b))
    rfl (fun _ sum => ⟨_,sum⟩) (fun eq => by cases eq; exact id) bound ?_
    (.pool fr) (fun stack => fr.saved (t := t) up.same.id up.cur up.acq stack ?_)
    (View.refl _) (fun _ m _ => m)
    (fun eq _ l le hist => by cases eq; exact Safe.state (fun _ => .same) (old.heap l le hist) sch.get up.same.nextFrame)
    (fun eq => by rw [← eq,cur]; exact sch.ctx.views.readable)
  all_goals
    obtain ⟨_,hit,_,_,thread,_⟩ := SoundnessEffect.at_thread old sch.get (packLogExt_refl _)
    rw [sch.ghost] at hit; cases hit
    have body := thread.body
    rw [ThreadBodyWf,sch.active] at body
    have fac := SoundnessEffect.thread_fac old sch.ghost
    have pr : Protected g c.tid tg tg.frameWorld g.globalWorld :=
      ⟨sch.frame.trans fac,fun z m => SoundnessEffect.Factor.frame fac body.2.2.2.2.2.2
        (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m)),
        fun _ _ _ ga => SoundnessEffect.thread_fac old ga⟩
    first | exact pr | exact pr.saved

private theorem sameResult (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (ins : Installed p types env g s c tg s.heap s.nextAddr u Eq y i tg.frameWorld)
    (cur : u.curView = t.curView) (same : Same (resumed t next) u)
    (tags : Tags p s g bm (resumed t next) tg.frameWorld u y i) :
    ∃ g' ag, PostAt p types env g s c tg s.heap s.nextAddr u Eq g' ag ∧
      Prov.ProvInv p types env (install s s.heap c.tid u) g' bm zs := by
  obtain ⟨g',ag,post,log,pools,atoms,ctx,inst,world,saved⟩ := ins
  have gl : g'.globalWorld = g.globalWorld := post.2.2.2.2.2.1.symm
  have ext := post.2.2.2.2.2.2.1
  have f := inv.sameHeapFrame (s' := install s s.heap c.tid u)
    sch.wf.verified sch.ctx.index sch.ctx.valid rfl pools atoms gl ext
  exact ⟨_,_,post,inv.ofSameHeap sch.wf.verified sch.ctx.index sch.ctx.valid post.1 rfl
    pools atoms gl ext (Installed.preserve sch inv post f log ctx inst world saved cur same.calls same.frame tags)⟩

private theorem keepResult {ev}
    (sch : Scheduled p types env ft g s c t tg next y)
    (run : Conc.memory p ft limit c s (resumed t next) op = some (s,u,ev))
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (flow : Flow s ev D) (access : AccessDelta s g c ⟨c.tid,ev⟩)
    (result : ∃ g' ag, PostAt p types env g s c tg s.heap s.nextAddr u D g' ag ∧
      Prov.ProvInv p types env (install s s.heap c.tid u) g' bm zs) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  obtain ⟨_,_,post,inv⟩ := result
  exact ⟨_,_,_,_,run,post.ghost sch ns nj flow access (fun _ log =>
    ⟨Nat.le_refl _,Nat.le_refl _,log,sch.ctx.heap.consistent.ordered,.inl ⟨rfl,rfl⟩⟩),
    fun _ => ⟨.keep,inv,.keep rfl rfl⟩⟩

private theorem localResult {ev}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (run : Conc.memory p ft limit c s (resumed t next) op = some (s,u,ev))
    (loc : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (cur : u.curView = t.curView) (bound : Bounds s.heap u)
    (tags : Tags p s g bm (resumed t next) tg.frameWorld u y i)
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (access : AccessDelta s g c ⟨c.tid,ev⟩) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  have up : Updated p g s.heap (resumed t next) tg.toActivation u y i tg.frameWorld :=
    ⟨loc.same,loc.cur,loc.acq,loc.context,loc.joins,loc.loop,
      fun _ _ _ _ hit => ⟨(loc.caps _).symm.trans hit,loc.handles _⟩,
      loc.realizes,loc.valsClosed,loc.capsClosed,loc.values,loc.resources,loc.stack,loc.scope⟩
  exact keepResult sch run ns nj (.identical ..) access
    (sameResult sch inv (installSame sch up cur bound) cur loc.same tags)

end Provenance

section TagBindings
variable {Γ : NomScope} {cells pos packs : SortedMap Nat Nat} {tid frame : Nat}
  {cur eff : View} {bm : Placement.ByteMap} {v : V} {z : RawVal}

private theorem updateTags {cs} (st : Preserves Γ i cells pos packs)
    (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : Prov.TagCapListLive p s g bm
      tid frame cur i cs w) :
    Prov.TagCapListLive p s g bm
      tid frame cur (rebind i cells pos packs) cs w := by
  induction cs generalizing w with
  | nil => cases old; exact .nil
  | cons c cs ih =>
    cases old with
    | cons hd tl op =>
      refine .cons ?_ (ih (fun _ m => cl _ (.tail _ m)) tl) op
      have valid := cl _ (.head _)
      cases hd with
      | tag den sat link br bytes plain =>
        exact .tag (updateDenote st valid den) (updateSat st valid sat)
          (updateLink st valid link) (updateRange st (Bool.and_eq_true_iff.mp valid).1 br) bytes plain
      | other den sat link nr =>
        exact .other (updateDenote st valid den) (updateSat st valid sat)
          (updateLink st valid link) nr
      | memCopy sp cp rd els =>
        refine .memCopy (updateSpan st (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp valid).1).2 sp) cp ?_ els
        rw [ByteRange.readWorld,updateRead]; exact rd
      | memOwn sp lin els op =>
        exact .memOwn (updateSpan st (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp valid).1).2 sp) lin els op
      | reclaimCopy den id get mode sp cp els rv disj =>
        exact .reclaimCopy (updateDenote st valid den) id get mode
          (updateSpan st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 sp)
          cp els rv disj
      | reclaimOwn den id get mode sp lin rr rv wv =>
        exact .reclaimOwn (updateDenote st valid den) id get mode
          (updateSpan st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 sp)
          lin rr rv wv
      | pack ref sat lin caps own tag =>
        obtain ⟨k,id,get,ty,args⟩ := ref
        exact .pack ⟨k,st.pack (Bool.and_eq_true_iff.mp valid).1 id,get,ty,args⟩ sat lin caps own tag


namespace Completion
variable {m : SortedMap Nat Nat}

private theorem Extends.tag {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (vis : Prov.TagCapLive p s g bm tid frame cur i cap w) :
    Prov.TagCapLive p s g bm tid frame cur (adopt i m) cap w := by
  cases vis with
  | tag den sat lk br bytes pl =>
    exact .tag (e.den cl den) (e.flat (s := s) cl den sat) trivial br bytes pl
  | other den sat lk ok =>
    exact .other (e.den cl den) (e.flat (s := s) cl den sat) (e.link (s := s) (g := g) cl lk) ok
  | memCopy sp cp rd elems =>
    obtain ⟨both,sh⟩ := (Bool.and_eq_true _ _).mp cl
    refine .memCopy (e.span ((Bool.and_eq_true _ _).mp both).1 sp) cp ?_ elems
    cases ‹ReadPerm› with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [e.share sh]
      exact rd
  | memOwn sp lin elems op =>
    exact .memOwn (e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp) lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimCopy (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimOwn (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) lin elems seen inner
  | pack ref sat lin caps own tag =>
    exact .pack (e.ref ((Bool.and_eq_true _ _).mp cl).2 ref) sat lin caps own tag


end Completion

namespace Opening
open Completion
variable {j : Inst}

theorem Ext.tagList {cs} (f : Ext Γ i j)
    (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : Prov.TagCapListLive p s g bm tid frame cur i cs w) :
    Prov.TagCapListLive p s g bm tid frame cur j cs w := by
  have tags := updateTags f.cells cl old
  suffices Prov.TagCapListLive p s g bm tid frame cur
      (adopt (rebind i j.noms.cell j.pos j.noms.pack) j.noms.pool) cs w by
    rw [f.fixed] at this; exact this
  clear old
  induction cs generalizing w with
  | nil => cases tags; exact .nil
  | cons a xs ih =>
    cases tags with
    | cons hd tl op =>
      exact .cons (f.pool.tag (cl _ (.head _)) hd) (ih (fun _ m => cl _ (.tail _ m)) tl) op

theorem Ext.tagValue (f : Ext Γ i j) (cl : v.closedIn Γ = true)
    (good : GoodVal p g s.heap i cur eff v z) (tag : Prov.ValProv p s g bm i cur eff v z) :
    Prov.ValProv p s g bm j cur eff v z := by
  have ext := f.pool
  have pos := f.cells
  have key {pr pid} (closed : Γ.closedPoolRef pr = true) (get : i.poolId pr = some pid) :
      j.poolId pr = some pid := by
    rw [← f.fixed]; exact ext.pool closed get
  have elem {ty et} (closed : ElemTy.closedIn Γ ty = true) (res : resolveElem i.poolId ty = some et) :
      resolveElem j.poolId ty = some et := by
    rw [← f.fixed]; exact ext.elem closed res
  have atPos {e n} (closed : Γ.closedPosExpr e = true) (get : i.evalPos e = some n) :
      j.evalPos e = some n := pos.eval closed get
  have vis := good.2
  clear good
  cases v
  case ptr ty owner l h =>
    cases owner <;> cases z <;> try exact True.intro
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨ct,cp⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    obtain ⟨_,_,_,id,x,y,res,_⟩ := vis
    intro pid lo hi u id' live x' y' res'
    cases (key cp id).symm.trans id'
    cases (atPos left x).symm.trans x'
    cases (atPos right y).symm.trans y'
    cases (elem ct res).symm.trans res'
    exact tag _ _ _ _ id live x y res
  case closure =>
    cases z <;> try exact True.intro
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,id,_⟩ := vis
    intro pid id' live
    cases (key (Bool.and_eq_true_iff.mp cl).1 id).symm.trans id'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,rest⟩ := tag _ id live
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,elem (closure_pools spec.argsMap cl) res,rest⟩
  case packSlot k ps pv n dep po | packTag k ps pv po =>
    cases po <;> cases z <;> try exact True.intro
    all_goals
      obtain ⟨_,ref,_,rest⟩ := vis
      obtain ⟨idx,id,_,_,_⟩ := ref.toLogRef
      have id' := f.ids .pack pv idx (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1 id
      first
      | intro a e h get
        cases id'.symm.trans h
        exact tag _ _ id get
      | intro pid a e hp live h get
        cases id'.symm.trans h
        obtain ⟨_,look,_⟩ := rest
        cases (key (Bool.and_eq_true_iff.mp cl).2 look).symm.trans hp
        exact tag _ _ _ look live id get
  all_goals cases z <;> exact True.intro

end Opening

theorem freshTags {cs ps}
    (act : Active p types s.heap g.log g.pools g.atoms t a)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (run : a.ctx.fresh {cells := cs, pos := ps} = some y)
    (st : Stable a.ctx.names a.inst cells pos) :
    Tags p s g bm t a.frameWorld t y (update a.inst cells pos) := by
  have f : Opening.Ext a.ctx.names a.inst (update a.inst cells pos) :=
    ⟨rfl,st.keeps.noms,st.keeps.pos,.refl _⟩
  rw [(Ctx.fresh_inv run).2.2]
  refine ⟨f.tagList (capsClosed (fun _ _ m => act.capsClosed _ _ (Ctx.mem_liveCaps.mp m))) tags.1,?_⟩
  intro r v z hv get
  obtain ⟨_,hit,good⟩ := act.regsSat _ _ hv
  cases hit.symm.trans get
  exact f.tagValue (act.valsClosed _ _ hv) good (tags.2 _ _ _ hv get)

private theorem depTags {val : RawVal}
    (tags : Tags p s g bm t w u x i) (bind : x.bindV d v = some y)
    (view : View) (bound : view.le u.acqView)
    (tag : Prov.ValProv p s g bm i u.curView (u.curView.join view) v val) :
    Tags p s g bm t w (attach u d val view bound) y i := by
  refine SoundnessEffect.Tags.bind ?_ bind (SortedMap.find?_insert_same ..) ?_
  · refine SoundnessEffect.Tags.move tags ?_ (View.refl _) ?_
    · intro j _ hv
      exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (by rw [(Ctx.bindV_inv bind).1]; exact SoundnessEffect.val_lt hv))
    intro j lt
    have ne : j ≠ d := Nat.ne_of_lt ((Ctx.bindV_inv bind).1.symm ▸ lt)
    change (u.curView.join _).le (u.curView.join ((u.deps.set d view bound).get j))
    rw [depOther _ ne]; exact View.refl _
  change Prov.ValProv _ _ _ _ _ _ (u.curView.join ((u.deps.set d view bound).get d)) _ _
  rw [RegDep.get_set]; exact tag

end TagBindings

section RegisterTags
variable {bm : Placement.ByteMap} {zs : Placement.MsgMap} {ty : E}
  {owner : Owner PoolRef} {l off : Nat}

theorem subInner {pid w'} (fac : Factor w' w) (pool : Prov.PoolInner g.pools pid w) :
    Prov.PoolInner g.pools pid w' := by
  rcases pool with ⟨eq,rfl⟩ | ⟨pe,get,on,kind⟩
  · exact .inl ⟨eq,factorEmpty fac⟩
  right
  refine ⟨pe,get,on,?_⟩
  cases md : pe.mode <;> rw [md] at kind
  · subst w; exact factorEmpty fac
  exact frozenFactor fac kind

theorem subDerived {pid stop low high et u}
    (old : Prov.PoolRwDerived p s.heap.raw g.pools pid ⟨l,off,stop⟩ et)
    (lo : off ≤ low) (hi : high ≤ stop)
    (step : RwDerived p s.heap.raw ⟨l,off,stop⟩ et ⟨l,low,high⟩ u) :
    Prov.PoolRwDerived p s.heap.raw g.pools pid ⟨l,low,high⟩ u := by
  intro ne pe get on mode lt
  obtain ⟨sl,mem,der⟩ := old ne pe get on mode (Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le lt hi))
  exact ⟨sl,mem,.trans der step⟩

private theorem splitTags {n stop mid}
    (tag : Prov.ValProv p s g bm i t.curView (t.effView r) (.ptr ty owner lo hi) (.ptr l off))
    (size : ty.byteSize? p.wordWidth p.schema = some stride)
    (pos : 0 < stride) (bound : off + stride*n ≤ stop) (div : (stop - (off+stride*n)) % stride = 0)
    (first : i.evalPos lo = some off)
    (em : i.evalPos mid = some (off+stride*n)) (eh : i.evalPos hi = some stop) :
    Prov.ValProv p s g bm i t.curView (t.effView r) (.ptr ty owner lo mid) (.ptr l off) ∧
    Prov.ValProv p s g bm i t.curView (t.effView r) (.ptr ty owner mid hi) (.ptr l (off+stride*n)) := by
  cases owner with
  | cell => exact ⟨trivial,trivial⟩
  | pool =>
    constructor <;> intro pid x y et id live a b res
    all_goals
      obtain ⟨_,_,pool,wv,rv,der,tags⟩ := tag _ _ _ _ id live first eh res
      have sz := (resolvedSize res _).trans size
      have multiple : (off+stride*n-off) % stride = 0 := by rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
      obtain ⟨_,_,op,left,right⟩ := tags.split sz (off+stride*n) (Nat.le_add_right ..) bound multiple
    · cases first.symm.trans a; cases em.symm.trans b
      exact ⟨rfl,_,subInner ⟨_,op⟩ pool,worldFactor ⟨_,op⟩ wv,
        ⟨fun _ h k => rv.caught _ h (Nat.lt_of_lt_of_le k bound)⟩,
        subDerived der (Nat.le_refl _) bound (.subrange sz pos rfl (Nat.le_refl _) (Nat.le_add_right ..)
          bound (by change (off-off)%stride = 0; rw [Nat.sub_self,Nat.zero_mod]) multiple),left⟩
    cases em.symm.trans a; cases eh.symm.trans b
    rw [PCM.op_comm] at op
    exact ⟨rfl,_,subInner ⟨_,op⟩ pool,worldFactor ⟨_,op⟩ wv,
      ⟨fun _ h k => rv.caught _ (Nat.le_trans (Nat.le_add_right ..) h) k⟩,
      subDerived der (Nat.le_add_right ..) (Nat.le_refl _) (.subrange sz pos rfl (Nat.le_add_right ..)
        bound (Nat.le_refl _) multiple div),right⟩

private theorem projectTags {cl : ContainerLayout} {k j ps arm f n}
    (layout : p.schema.lookup? k = some cl) (lay : Verify.layout env cl = true)
    (unit : ∀ pr dep, owner = .pool pr dep → cl.disc = .unit)
    (sel : listGet cl.arms j = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize) (size : f.ty.byteSize? p.wordWidth p.schema = some n)
    (positive : 0 < n) (bound : f.off+n ≤ cl.byteSize)
    (first : i.evalPos lo = some off) (last : i.evalPos hi = some (off+cl.byteSize))
    (vis : ValVisible p s.heap g.pools g.atoms g.log i t.curView (t.effView r)
      (.ptr (.data k ps) owner lo hi) (.ptr l off))
    (tag : Prov.ValProv p s g bm i t.curView (t.effView r) (.ptr (.data k ps) owner lo hi) (.ptr l off)) :
    Prov.ValProv p s g bm i t.curView (t.effView r)
      (.ptr (fieldType ps f) owner (lo.shift f.off) (lo.shift (f.off+n))) (.ptr l (off+f.off)) := by
  cases owner with
  | cell => trivial
  | pool pr dep =>
    have disc := unit pr dep rfl
    have single := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp lay).1).2
    rw [disc] at single
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)
    rw [show cl.arms.length = 1 from Nat.beq_eq.mp single] at lt
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    obtain ⟨_,_,_,_,_,_,res,_⟩ := vis
    intro pid x y et id live a b field
    obtain ⟨_,_,pool,wv,rv,der,tags⟩ := tag _ _ _ _ id live first last res
    obtain ⟨qs,run,eq⟩ := option_bind_some res
    cases eq
    cases (resolveField run f).symm.trans field
    cases (shiftPos first _).symm.trans a
    have high := shiftPos first (f.off+n)
    rw [← Nat.add_assoc] at high
    cases high.symm.trans b
    generalize stop : off+cl.byteSize = endPos at tags
    cases tags with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos) stop)
    | cons _ _ hd _ op =>
      cases hd with
      | data decl ar _ _ read sa _ fields =>
        rw [layout] at decl; cases decl
        rw [disc,RawHeap.discArm] at read; cases read
        rw [sel] at sa; cases sa
        obtain ⟨_,_,res,elem,fac⟩ := fields.mem mem
        cases fieldUnique (f := f) res
        have sub := Prov.Factor.trans fac ⟨_,op⟩
        have le : off+f.off+n ≤ off+cl.byteSize := by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _
        exact ⟨rfl,_,subInner sub pool,worldFactor sub wv,
          ⟨fun _ h k => rv.caught _ (Nat.le_trans (Nat.le_add_right ..) h) (Nat.lt_of_lt_of_le k le)⟩,
          subDerived der (Nat.le_add_right ..) le (.field layout ar rfl (by rw [disc]; rfl)
            sel mem res ((mapSize ..).trans size) positive bound rfl),
          .cons ((mapSize ..).trans size) positive elem .nil (PCM.op_unit_right _)⟩

private def TaggedRegs (p : Prog) (ft : FuncTypes) (g : ConcGhost) (s : ConcState)
    (bm : Placement.ByteMap) (t : ThreadState) (a : Activation) (y : Ctx) (op : MemOp) :=
  ∃ u i, (∀ limit c, Conc.memory p ft limit c s t op = some (s,u,.pure)) ∧
    Local p g s.heap t a u y i ∧ u.curView = t.curView ∧ u.acqView = t.acqView ∧
    u.relView = t.relView ∧ Tags p s g bm t a.frameWorld u y i

theorem stackTags (tags : Tags p s g bm t w t y i) (x ps lo hi) :
    Tags p s g bm t w t (addStack x ps lo hi y) i := by
  unfold addStack
  split <;> exact tags

theorem numberTags (tags : Tags p s g bm t w u x i)
    (bind : x.bindV d (.len stride lo hi) = some y) (n) :
    Tags p s g bm t w (u.number d n) y i :=
  SoundnessEffect.Tags.set tags bind trivial

private theorem oneLenTags (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.oneLen d r) = some y) :
    TaggedRegs p ft g s bm t a y (.oneLen d r) := by
  obtain ⟨v,hv,bind⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨z,_,sat,_⟩ := ctx.act.regsSat _ _ hv
  cases z <;> try contradiction
  have closed := ctx.act.valsClosed _ _ hv
  exact ⟨_,_,fun _ _ => rfl,bindLength (Local.start ctx.act) bind
    closed (n := 1) ⟨sat⟩,rfl,rfl,rfl,
    numberTags tags bind 1⟩

private theorem lenJoinTags {j} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.lenJoin d r j) = some y) :
    TaggedRegs p ft g s bm t a y (.lenJoin d r j) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨v,hu,rest⟩ := option_bind_some rest
  cases v <;> try contradiction
  obtain ⟨_,guardEq,bind⟩ := option_bind_some rest
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true (guarded guardEq)
  obtain ⟨m,hm,⟨b,hb,mid,pos,_⟩⟩ := readLength ctx hv
  obtain ⟨n,hn,⟨c,hc,last,_,lt⟩⟩ := readLength ctx hu
  cases Option.some.inj (hc.symm.trans mid)
  rw [Nat.add_assoc,← Nat.mul_add] at last lt
  have cl := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have cr := closedLen.mp (ctx.act.valsClosed _ _ hu)
  refine ⟨_,_,?_,bindLength (Local.start ctx.act) bind
    (closedLen.mpr ⟨cl.1,cr.2⟩) (n := m+n) ⟨b,hb,last,pos,lt⟩,rfl,rfl,rfl,
    numberTags tags bind (m+n)⟩
  intro limit choice
  rw [Conc.memory,hm,hn]; rfl

private theorem lenBytesTags (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.lenBytes d stride r) = some y) :
    TaggedRegs p ft g s bm t a y (.lenBytes d stride r) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  obtain ⟨_,check,bind⟩ := option_bind_some rest
  cases Nat.beq_eq.mp (guarded check)
  obtain ⟨n,hn,⟨b,hb,last,_,lt⟩⟩ := readLength ctx hv
  have cl := ctx.act.valsClosed _ _ hv
  refine ⟨_,_,?_,bindLength (Local.start ctx.act) bind cl (n := stride*n)
    ⟨b,hb,by rw [Nat.one_mul]; exact last,Nat.zero_lt_one,by rw [Nat.one_mul]; exact lt⟩,rfl,rfl,rfl,
    numberTags tags bind (stride*n)⟩
  intro limit choice
  rw [Conc.memory,hn]; rfl

private theorem mkFnPtrTags {fn sid} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.mkFnPtr d fn sid) = some y) :
    TaggedRegs p ft g s bm t a y (.mkFnPtr d fn sid) := by
  obtain ⟨f,get,rest⟩ := option_bind_some edge
  obtain ⟨_,check,bind⟩ := option_bind_some rest
  obtain ⟨fast,sg⟩ := Bool.and_eq_true_iff.mp (guarded check)
  rw [index_functions ctx.index] at get
  have key := List.find?_some get
  have fid : f.id = fn := Nat.beq_eq.mp key
  subst fn
  obtain ⟨addr,ha⟩ := ctx.heap.code.covers f (List.mem_of_find?_eq_some get)
  have mem : (f.id,addr) ∈ s.heap.raw.codeAddrs := lookupMember ha
  have bound : (UInt64.ofNat addr).toNat = addr :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (ctx.heap.code.bounds _ mem).2 p.wordWidth.maxAddr_le_u64)
  have sig := of_decide_eq_true sg
  rw [index_sigs ctx.index] at sig
  refine ⟨_,_,?_,Local.set (Local.start ctx.act) (w := .word (UInt64.ofNat addr)) bind rfl
    ⟨f,get,of_decide_eq_true fast,by rw [bound]; exact ha,sig⟩ trivial,rfl,rfl,rfl,
    SoundnessEffect.Tags.set tags bind trivial⟩
  intro limit choice
  rw [Conc.memory,ha]; rfl

private theorem zeroAtTags {op : MemOp} {e : PosExpr} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (eval : ∀ limit c, Conc.memory p ft limit c s t op = some (s,t.number d 0,.pure))
    (pos : 0 < stride) (ok : Endpoint p.wordWidth a e) (bind : a.ctx.bindV d (.len stride e e) = some y) :
    TaggedRegs p ft g s bm t a y op := by
  obtain ⟨closed,b,hb,lt⟩ := ok
  exact ⟨_,_,eval,bindLength (Local.start ctx.act) bind
    (closedLen.mpr ⟨closed,closed⟩) (n := 0) ⟨b,hb,hb,pos,lt⟩,rfl,rfl,rfl,
    numberTags tags bind 0⟩

private theorem zeroLenTags {useHi} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.zeroLen d stride r useHi) = some y) :
    TaggedRegs p ft g s bm t a y (.zeroLen d stride r useHi) := by
  obtain ⟨_,check,rest⟩ := option_bind_some edge
  have pos : 0 < stride := by
    by_cases h : stride > 0
    · exact h
    rw [guard,ite_eq_right h] at check; cases check
  obtain ⟨v,hv,bind⟩ := option_bind_some rest
  have cl := ctx.act.valsClosed _ _ hv
  obtain ⟨z,reg,sat,vis⟩ := ctx.act.regsSat _ _ hv
  cases v <;> try contradiction
  all_goals
    refine zeroAtTags ctx tags (fun _ _ => rfl) pos ?_ bind
    cases z <;> try contradiction
  case ptr.ptr =>
    obtain ⟨b,stop,_,_,get,_,first,last,le,sz,_⟩ := sat
    have lt := Nat.lt_of_le_of_lt sz (blockInfo ctx.heap.heap.geometry get).2.1
    have ends := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).2
    split
    · exact ⟨ends.2,_,last,lt⟩
    · exact ⟨ends.1,_,first,Nat.lt_of_le_of_lt le lt⟩
  case cut.word | idx.word =>
    obtain ⟨n,ok,cmp⟩ := sat
    rename_i stride' lo' hi' _
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := n) ⟨ok⟩
    split <;> first | exact ends.2 | exact ends.1
  case len.word =>
    rename_i stride' lo' hi' n
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := n.toNat) ⟨sat⟩
    split <;> first | exact ends.2 | exact ends.1
  case isOne.zeroSlot =>
    rename_i stride' lo' hi'
    have ends := endpoints (a := a) (stride := stride') (lo := lo') (hi := hi') cl (n := 1) ⟨sat⟩
    split <;> first | exact ends.2 | exact ends.1

private theorem splitCutTags {e m n} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.splitCut d e m r n) = some y) :
    TaggedRegs p ft g s bm t a y (.splitCut d e m r n) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have cut : a.ctx.val r = some (.cut stride lo hi) := of_decide_eq_true (guarded chk)
  obtain ⟨x,run,bind⟩ := option_bind_some rest
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ cut
  cases z <;> try contradiction
  rename_i k
  obtain ⟨count,⟨b,hb,last,pos,lt⟩,le⟩ := sat
  obtain ⟨total,hn,⟨b',first,last',_,_⟩⟩ := readLength ctx hv
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst total
  let mid := b + stride*k.toNat
  let ps := a.inst.pos.insert m mid
  obtain ⟨names,_,fr⟩ := freshPositions run
  have st : Stable a.ctx.names a.inst a.inst.noms.cell ps := by
    refine ⟨?_,fun j h => (SortedMap.find?_insert_ne _ _ (fr m (.head _) j h)).symm,
      fun _ _ => rfl⟩
    intro sort _ _; cases sort <;> rfl
  have l := localFresh (Local.start (g := g) ctx.act) run st
    ((Defined.refl _).insert m mid) (Defined.refl _)
  obtain ⟨l',eq⟩ := localStack l a.ctx [m] lo hi
  obtain ⟨x',ba,bb,eq'⟩ := bindTwo (x := addStack a.ctx [m] lo hi x) bind
  obtain ⟨cl,ch⟩ := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have cm : x.names.closedPosExpr (.var m) = true := by
    rw [names]; exact containsNat.mpr (.head _)
  have em : (update a.inst a.inst.noms.cell ps).evalPos (.var m) = some mid :=
    atVar (SortedMap.find?_insert_same ..)
  have left := bindLength l' ba (by rw [eq]; exact closedLen.mpr ⟨names.symm ▸ keepPos [] [m] cl,cm⟩) (n := k.toNat)
    ⟨b,(st.evalPos cl).symm.trans hb,em,pos,Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt⟩
  have stop : mid + stride*(count-k.toNat) = b + stride*count := by
    unfold mid; rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have right := bindLength left bb (by rw [eq',eq]; exact closedLen.mpr ⟨cm,names.symm ▸ keepPos [] [m] ch⟩) (n := count-k.toNat)
    ⟨mid,em,by rw [stop]; exact (st.evalPos ch).symm.trans last,pos,by rw [stop]; exact lt⟩
  refine ⟨_,_,?_,right,rfl,rfl,rfl,
    numberTags (numberTags (stackTags (freshTags ctx.act tags run st) a.ctx [m] lo hi) ba k.toNat) bb (count-k.toNat)⟩
  have read : t.nat r = some k.toNat := by rw [ThreadState.nat,ThreadState.word,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,hn]; rfl

private theorem splitIdxPosTags {e f m j n} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.splitIdxPos d e f m j r n) = some y) :
    TaggedRegs p ft g s bm t a y (.splitIdxPos d e f m j r n) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have idx : a.ctx.val r = some (.idx stride lo hi) := of_decide_eq_true (guarded chk)
  obtain ⟨x,run,bind⟩ := option_bind_some rest
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ idx
  cases z <;> try contradiction
  rename_i k
  obtain ⟨count,⟨b,hb,last,pos,lt⟩,le⟩ := sat
  obtain ⟨total,hn,⟨b',first,last',_,_⟩⟩ := readLength ctx hv
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst total
  let mid := b + stride*k.toNat
  let stop := mid + stride*1
  obtain ⟨l,st,em,ej,cm,cj,names⟩ := pairFresh (Local.start (g := g) ctx.act) run mid stop
  obtain ⟨l',eq⟩ := localStack l a.ctx [m,j] lo hi
  obtain ⟨x',x'',ba,bo,bb,eq',eq''⟩ := bindThree (x := addStack a.ctx [m,j] lo hi x) bind
  obtain ⟨cl,ch⟩ := closedLen.mp (ctx.act.valsClosed _ _ hv)
  have midEq : stop = b + stride*(k.toNat+1) := by
    unfold stop mid; rw [Nat.add_assoc,← Nat.mul_add]
  have bound : stop < p.wordWidth.maxAddr := by
    rw [midEq]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt
  have left := bindLength l' ba (by
    rw [eq]; exact closedLen.mpr ⟨names.symm ▸ keepPos [] [m,j] cl,cm⟩) (n := k.toNat)
    ⟨b,(st.evalPos cl).symm.trans hb,em,pos,Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound⟩
  have one := left.set (w := .zeroSlot) bo (by
    rw [eq',eq]; exact Bool.and_eq_true_iff.mpr ⟨cm,cj⟩) ⟨mid,em,ej,pos,bound⟩ trivial
  have finish : stop + stride*(count-k.toNat-1) = b + stride*count := by
    rw [midEq,Nat.sub_sub,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have right := bindLength one bb (by
    rw [eq'',eq]; exact closedLen.mpr ⟨cj,names.symm ▸ keepPos [] [m,j] ch⟩) (n := count-k.toNat-1)
    ⟨stop,ej,by rw [finish]; exact (st.evalPos ch).symm.trans last,pos,by rw [finish]; exact lt⟩
  refine ⟨_,_,?_,right,rfl,rfl,rfl,
    numberTags (SoundnessEffect.Tags.set
    (numberTags (stackTags (freshTags ctx.act tags run st) a.ctx [m,j] lo hi) ba k.toNat)
    bo trivial) bb (count-k.toNat-1)⟩
  have read : t.nat r = some k.toNat := by rw [ThreadState.nat,ThreadState.word,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,hn]; rfl

private theorem ptrJoinTags {j} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.ptrJoin d r j) = some y) :
    TaggedRegs p ft g s bm t a y (.ptrJoin d r j) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i ty owner lo mid
  cases owner <;> try contradiction
  rename_i c
  obtain ⟨v,hv2,rest⟩ := option_bind_some rest
  cases v <;> try contradiction
  rename_i _ _ _ hi
  obtain ⟨_,chk,bind⟩ := option_bind_some rest
  have hj : a.ctx.val j = some (.ptr ty (.cell c) mid hi) := of_decide_eq_true (guarded chk)
  have cl := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  have ch := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hj)
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ hv
  obtain ⟨z',hr',sat',vis'⟩ := ctx.act.regsSat _ _ hj
  cases z <;> try contradiction
  rename_i l off
  cases z' <;> try contradiction
  rename_i l' off'
  obtain ⟨b,last,al,n,get,own,first,lastEq,le,_,align,aligned,size,pos,div⟩ := sat
  obtain ⟨b',stop,_,n',get',own',midEq,stopEq,le',sz,_,_,size',_,div'⟩ := sat'
  have same : b.loc = b'.loc := Option.some.inj (Eq.trans (Eq.symm own) own')
  have geom := ctx.heap.heap.geometry
  have loc := (blockInfo geom get).1.symm.trans (same.trans (blockInfo geom get').1)
  subst l'
  cases Option.some.inj (get.symm.trans get')
  cases Option.some.inj (size.symm.trans size')
  cases Option.some.inj (midEq.symm.trans lastEq)
  have diff : stop - off = (off' - off) + (stop - off') := by
    apply Nat.add_left_cancel (n := off)
    rw [Nat.add_sub_of_le (Nat.le_trans le le'),← Nat.add_assoc,
      Nat.add_sub_of_le le,Nat.add_sub_of_le le']
  refine ⟨_,_,?_,bindDep (Local.start ctx.act) bind
    (Bool.and_eq_true_iff.mpr ⟨cl.1,Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp cl.2).1,(Bool.and_eq_true_iff.mp ch.2).2⟩⟩)
    (t.deps.get r) (t.deps.get_le r) (z := .ptr l off)
    ⟨b,stop,al,n,get,own,first,stopEq,Nat.le_trans le le',sz,align,aligned,size,pos,?_⟩
    trivial,rfl,rfl,rfl,
    depTags tags bind (t.deps.get r) (t.deps.get_le r) (val := .ptr l off) trivial⟩
  · intro limit choice; rw [Conc.memory,moveOne d hr]; rfl
  rw [diff]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero div'))

private theorem ptrSplitTags {e j k} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.ptrSplit d e stride r j k) = some y) :
    TaggedRegs p ft g s bm t a y (.ptrSplit d e stride r j k) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some edge
  cases v <;> try contradiction
  rename_i ty owner lo hi
  obtain ⟨_,chk,rest⟩ := option_bind_some rest
  have size := of_decide_eq_true (guarded chk)
  rw [index_sizeOfElem ctx.index] at size
  obtain ⟨mid,hm,bind⟩ := option_bind_some rest
  obtain ⟨hj,hk⟩ := partLengths hm
  obtain ⟨n,hn,⟨b,first,em,pos,_⟩⟩ := readLength ctx hj
  obtain ⟨m,_,⟨b',em',last,_,_⟩⟩ := readLength ctx hk
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ hv
  cases z <;> try contradiction
  rename_i l off
  obtain ⟨blk,stop,al,sz,get,own,elo,ehi,_,len,align,aligned,size',_⟩ := sat
  have sameOff := Option.some.inj (first.symm.trans elo)
  subst b
  cases Option.some.inj (em'.symm.trans em)
  cases Option.some.inj (ehi.symm.trans last)
  have bound := Nat.le_add_right (off+stride*n) (stride*m)
  have div (start count : Nat) : (start+stride*count-start)%stride = 0 := by
    rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
  obtain ⟨tl,tr⟩ := splitTags (t := t) (r := r) (tags.2 _ _ _ hv hr) size pos bound (div ..) elo em last
  obtain ⟨vl,vr⟩ := splitVis (t := t) (r := r) vis size pos bound (div ..) em last
  obtain ⟨x,bd,be,eq⟩ := bindTwo bind
  obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  obtain ⟨cl,ch⟩ := Bool.and_eq_true_iff.mp ends
  have cm := (closedLen.mp (ctx.act.valsClosed _ _ hj)).2
  let u := attach t d (.ptr l off) (t.deps.get r) (t.deps.get_le r)
  have left : Local p g s.heap t a u x a.inst := bindDep (Local.start ctx.act) bd
    (Bool.and_eq_true_iff.mpr ⟨pre,Bool.and_eq_true_iff.mpr ⟨cl,cm⟩⟩)
    (t.deps.get r) (t.deps.get_le r) (z := .ptr l off)
    ⟨blk,_,al,stride,get,own,elo,em,Nat.le_add_right ..,Nat.le_trans bound len,
      align,aligned,size,pos,div ..⟩ vl
  have al' : (blk.baseAddr + (off + stride*n)) % al = 0 := by
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero aligned)
      (Nat.dvd_trans (strideAlign ctx.index ctx.schema align size) (Nat.dvd_mul_right ..)))
  have eff : (t.effView r).le (u.curView.join (u.deps.joinDeps [r,j])) := by
    have same : u.deps.get r = t.deps.get r := by
      change (t.deps.set d (t.deps.get r) (t.deps.get_le r)).get r = _
      by_cases ed : r = d
      · subst d; rw [RegDep.get_set]
      exact depOther _ ed _ _
    rw [RegDep.joinDeps,same]
    exact View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
  have right := bindDep left be (by
    rw [eq]; exact Bool.and_eq_true_iff.mpr ⟨pre,Bool.and_eq_true_iff.mpr ⟨cm,ch⟩⟩)
    (u.deps.joinDeps [r,j]) (u.deps.joinDeps_bound _) (z := .ptr l (off+stride*n))
    ⟨blk,_,al,stride,get,own,em,last,bound,len,align,al',size,pos,div ..⟩
    (vr.mono (View.refl _) eff)
  refine ⟨_,_,?_,right,rfl,rfl,rfl,
    depTags (depTags tags bd (t.deps.get r) (t.deps.get_le r) tl) be
    (u.deps.joinDeps [r,j]) (u.deps.joinDeps_bound _) (Prov.ValProv.mono_view tr (View.refl _) eff)⟩
  have read : t.ptr r = some (l,off) := by rw [ThreadState.ptr,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,moveOne d hr,hn]; rfl

private theorem ptrFieldTags {e k j m one} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.ptrField d e k j m r one) = some y) :
    TaggedRegs p ft g s bm t a y (.ptrField d e k j m r one) := by
  obtain ⟨pair,run,bind⟩ := option_bind_some edge
  obtain ⟨ps,o,lo,hi,cl,arm,f,addr,get,unit,sel,hf,vals⟩ := projectInv run
  obtain ⟨hv,l,off,b,hr,hb,first,last,pos,le,align,sat,vis⟩ := dataAddress ctx addr get
  have lay := Static.layout_of_get ctx.index ctx.schema get
  obtain ⟨n,ok,positive,bound⟩ := fieldGeometry (layout_arm lay sel).1 hf
  obtain ⟨al,ha,_,da,df⟩ := ok.aligned
  have size : env.sizeOfElem f.ty = some n := ok.size
  rw [index_alignOfElem ctx.index] at ha
  rw [index_sizeOfElem ctx.index] at size
  rw [index_layouts ctx.index] at get
  obtain ⟨n',sz,eq⟩ := option_bind_some vals
  rw [index_sizeOfElem ctx.index,fieldType,mapSize,size] at sz
  cases sz; cases eq
  obtain ⟨x,bd,be,names⟩ := bindTwo bind
  obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  obtain ⟨et,owner⟩ := Bool.and_eq_true_iff.mp pre
  have clo := (Bool.and_eq_true_iff.mp ends).1
  have range := Bool.and_eq_true_iff.mpr ⟨shiftClosed clo f.off,shiftClosed clo (f.off+n)⟩
  have aligned : (b.baseAddr + (off + f.off)) % al = 0 := by
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero da) (Nat.dvd_of_mod_eq_zero align))
      (Nat.dvd_of_mod_eq_zero df))
  have inBlock : off+f.off+n ≤ b.size := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left bound _) le
  have high := shiftPos first (f.off+n)
  rw [← Nat.add_assoc] at high
  have low := shiftPos first f.off
  obtain ⟨blk,_,_,_,getBlk,own,_⟩ := sat
  cases Option.some.inj (hb.symm.trans getBlk)
  have fieldTag := projectTags (t := t) (r := r) get lay unit sel
    (List.mem_of_getElem? ((listGet_eq ..).symm.trans hf)) pos size positive bound first last vis
    (tags.2 _ _ _ hv hr)
  have seen := projectVis (t := t) (r := r) get lay unit sel
    (List.mem_of_getElem? ((listGet_eq ..).symm.trans hf)) pos size positive bound first last vis
  have eff : (t.effView r).le (t.curView.join (t.deps.joinDeps [r])) :=
    View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
  have ptr := bindDep (Local.start ctx.act) bd
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closedField et f,owner⟩,range⟩)
    (t.deps.joinDeps [r]) (t.deps.joinDeps_bound _) (z := .ptr l (off+f.off))
    ⟨b,off+f.off+n,al,n,hb,own,low,high,Nat.le_add_right ..,inBlock,(mapAlign ..).trans ha,
      aligned,(mapSize ..).trans size,positive,by rw [Nat.add_sub_cancel_left,Nat.mod_self]⟩
    (seen.mono (View.refl _) eff)
  have final := ptr.set be (w := .zeroSlot) (by rw [names]; exact range)
    ⟨off+f.off,low,by rw [Nat.mul_one]; exact high,positive,by
      rw [Nat.mul_one]; exact Nat.lt_of_le_of_lt inBlock (blockInfo ctx.heap.heap.geometry hb).2.1⟩ trivial
  refine ⟨_,_,?_,final,rfl,rfl,rfl,
    SoundnessEffect.Tags.set (depTags tags bd (t.deps.joinDeps [r]) (t.deps.joinDeps_bound _)
    (Prov.ValProv.mono_view fieldTag (View.refl _) eff)) be trivial⟩
  have read : t.ptr r = some (l,off) := by rw [ThreadState.ptr,hr]; rfl
  intro limit choice
  rw [Conc.memory,read,get]
  dsimp only [Bind.bind,Option.bind]
  rw [sel]; dsimp only [Bind.bind,Option.bind]; rw [hf]; rfl

private theorem mkClosureTags {sid idx one cap xs} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.mkClosure d sid idx r one cap xs) = some y) :
    TaggedRegs p ft g s bm t a y (.mkClosure d sid idx r one cap xs) := by
  change closure env a.ctx d sid idx r one cap xs = some y at edge
  obtain ⟨ad,addr,rest⟩ := option_bind_some edge
  split at rest <;> try contradiction
  rename_i id ps pr lo hi
  obtain ⟨cl,hcl,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i k reps tail pads fields
  obtain ⟨pd,hpd,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i q code zs cs arm
  obtain ⟨sig,hs,rest⟩ := option_bind_some rest
  obtain ⟨impl,himpl,rest⟩ := option_bind_some rest
  obtain ⟨_,check,rest⟩ := option_bind_some rest
  obtain ⟨varId,hvar,rest⟩ := option_bind_some rest
  obtain ⟨args,hargs,rest⟩ := option_bind_some rest
  split at rest <;> try contradiction
  rename_i first second more positions
  obtain ⟨_,expected,bind⟩ := option_bind_some rest
  obtain ⟨pre,disc⟩ := Bool.and_eq_true_iff.mp (guarded check)
  obtain ⟨pre,copy⟩ := Bool.and_eq_true_iff.mp pre
  have closed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).1
  obtain ⟨hv,l,off,b,hr,hb,start,stop,pos,le,align,sat,vis⟩ := dataAddress ctx addr hcl
  rw [index_layouts ctx.index] at hcl
  rw [index_packs ctx.index] at hpd
  rw [index_sigs ctx.index] at hs himpl
  have spec : ClosureSpec p pr sid idx xs id ps cl k reps pd code sig impl varId args first second :=
    ⟨hcl,of_decide_eq_true disc,pos,⟨tail,pads,fields⟩,hpd,copy,⟨q,zs,cs,arm⟩,hs,himpl,hvar,
      closureArgs hargs,of_decide_eq_true (guarded expected)⟩
  obtain ⟨b',_,_,_,hb',own,_⟩ := sat
  cases Option.some.inj (hb.symm.trans hb')
  obtain ⟨pid,last,et,hid,_,lastEq,resolve,back⟩ := vis
  cases Option.some.inj (lastEq.symm.trans stop)
  have clo : Prov.ValProv p s g bm a.inst t.curView (t.effView r) (.closure pr sid idx xs) (.ptr l off) := by
    intro q key live
    obtain ⟨_,_,more⟩ := tags.2 _ _ _ hv hr _ _ _ _ key live start stop resolve
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,resolve,more⟩
  refine ⟨_,_,?_,bindDep (Local.start ctx.act) bind closed (t.deps.get r) (t.deps.get_le r)
    (z := .ptr l off) ⟨b,hb,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) le,own⟩
    ⟨pid,id,ps,cl,k,reps,pd,code,sig,impl,varId,args,first,second,et,hid,spec,resolve,
      ⟨b,hb,align⟩,back⟩,rfl,rfl,rfl,
    depTags tags bind (t.deps.get r) (t.deps.get_le r) clo⟩
  intro limit choice; rw [Conc.memory,moveOne d hr]; rfl

private theorem staticPtrTags {len m j sid} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (inv : Prov.ProvInv p types env s g bm zs)
    (verified : verifyProg p = .ok ())
    (edge : memory env a.ctx (.staticPtr d len m j sid) = some y) :
    TaggedRegs p ft g s bm t a y (.staticPtr d len m j sid) := by
  obtain ⟨decl,hdecl,rest⟩ := option_bind_some edge
  rw [index_constants ctx.index] at hdecl
  have key := List.find?_some hdecl
  have id : decl.id = sid := Nat.beq_eq.mp key
  subst sid
  have mem := List.mem_of_find?_eq_some hdecl
  obtain ⟨al,n,rs,checked⟩ := staticOK_inv (allTrue.mp (staticsOK ctx.index verified) decl mem)
  obtain ⟨l,b,bs,bl⟩ := Static.block ctx.heap.heap.statics mem
  obtain ⟨x,run,rest⟩ := option_bind_some rest
  obtain ⟨n',sz,bind⟩ := option_bind_some rest
  have size := checked.size
  have align := checked.alignment
  rw [index_sizeOfElem ctx.index,mapSize] at sz
  rw [index_sizeOfElem ctx.index] at size
  rw [index_alignOfElem ctx.index] at align
  cases Option.some.inj (size.symm.trans sz)
  obtain ⟨x',bp,blen,eq⟩ := bindTwo bind
  obtain ⟨loc,st,em,ej,cm,cj,_⟩ := pairFresh (Local.start (g := g) ctx.act) run 0 decl.bytes.length
  let inst := update a.inst a.inst.noms.cell (pairPos a.inst m j 0 decl.bytes.length)
  obtain ⟨resolve,closed⟩ := staticElem inst x.names decl.elemTy
  have info := blockInfo ctx.heap.heap.geometry bl.get
  have copy : decl.elemTy.isCopy p.schema p.packs = true := by
    rw [← (index_sound ctx.index).prog]; exact checked.copy
  have aligned := info.2.2.1
  rw [bl.align] at aligned
  have ptrTag : Prov.ValProv p s g bm inst t.curView t.curView
      (.ptr (decl.elemTy.mapPool toStatic) (.pool .static false) (.var m) (.var j)) (.ptr l 0) := by
    intro pid x y et id _ a b res
    cases id; cases em.symm.trans a; cases ej.symm.trans b; cases resolve.symm.trans res
    have resolved (ty : ElemTy DeclPool) : resolveElem (fun _ => some 0) ty = some (Static.resolved ty) := by
      have args (ps : List DeclPool) :
          ps.mapM (fun _ => some 0) = some (ps.map (fun _ => poolKey .static)) := by
        induction ps with
        | nil => rfl
        | cons _ _ ih => rw [mapM_cons,ih]; rfl
      cases ty with
      | bits => rfl
      | pack | data =>
        dsimp only [resolveElem,Static.resolved,ElemTy.mapPool]
        rw [args]; rfl
    exact ⟨rfl,_,.inl ⟨rfl,rfl⟩,WorldVisible.empty _ _,
      staticVisible ctx.heap.consistent bl.get bl.static _ _ _,fun ne => False.elim (ne rfl),
      (inv.staticElems _ _ _ mem bl.loc (resolved _)).mono_view (View.bot _) (fun _ _ _ le h => h.mono_view le)⟩
  have ptr := loc.set bp (w := .ptr l 0)
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closed,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨cm,cj⟩⟩)
    ⟨b,decl.bytes.length,al,n,bl.get,bl.static,em,ej,Nat.zero_le _,Nat.le_of_eq bl.size.symm,
      (mapAlign ..).trans align,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
        (Nat.dvd_of_mod_eq_zero checked.divides) (Nat.dvd_of_mod_eq_zero aligned)),
      (mapSize ..).trans size,checked.stridePos,checked.whole⟩
    ⟨0,decl.bytes.length,_,rfl,em,ej,resolve,fun _ => staticBacked ctx mem bl copy _⟩
  have scale : 0 + n*(decl.bytes.length / n) = decl.bytes.length := by
    rw [Nat.zero_add,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero checked.whole)]
  have final := bindLength ptr blen (by rw [eq]; exact closedLen.mpr ⟨cm,cj⟩)
    (n := decl.bytes.length / n) ⟨0,em,by rw [scale]; exact ej,checked.stridePos,by
      rw [scale,← bl.size]; exact info.2.1⟩
  refine ⟨_,_,?_,final,rfl,rfl,rfl,
    numberTags (SoundnessEffect.Tags.set (freshTags ctx.act tags run st) bp ptrTag) blen (decl.bytes.length / n)⟩
  intro limit choice
  rw [Conc.memory,hdecl,bl.loc]
  dsimp only [Bind.bind,Option.bind]
  rw [size]
  dsimp only [guard]
  rw [ite_eq_left checked.stridePos]; rfl

variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat}

theorem registerStepProv {op} (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx op = some y) (reg : registerOp op = true) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  suffices TaggedRegs p ft g s bm (resumed t next) tg.toActivation y op by
    obtain ⟨b,j,run,loc,cur,acq,rel,tags⟩ := this
    have v := sch.ctx.views
    exact localResult sch inv (run limit c) loc cur ⟨by rw [rel,cur]; exact v.release,
      by rw [cur,acq]; exact v.current,by rw [acq]; exact v.acquire⟩ tags
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) (pureAccess ..)
  have tags := sch.tags inv
  have ctx := sch.ctx
  cases op <;> try contradiction
  case splitCut => exact splitCutTags ctx tags edge
  case splitIdxPos => exact splitIdxPosTags ctx tags edge
  case lenJoin => exact lenJoinTags ctx tags edge
  case lenBytes => exact lenBytesTags ctx tags edge
  case oneLen => exact oneLenTags ctx tags edge
  case zeroLen => exact zeroLenTags ctx tags edge
  case ptrSplit => exact ptrSplitTags ctx tags edge
  case ptrJoin => exact ptrJoinTags ctx tags edge
  case ptrField => exact ptrFieldTags ctx tags edge
  case staticPtr => exact staticPtrTags ctx tags inv sch.wf.verified edge
  case mkFnPtr => exact mkFnPtrTags ctx tags edge
  case mkClosure => exact mkClosureTags ctx tags edge

end RegisterTags

section ReadTags
open Transfer
variable {bm : Placement.ByteMap} {zs : Placement.MsgMap} {ty : E}
  {l off n pv k cap one : Nat} {owner : Owner PoolRef} {dep : Bool} {po : PackOwner PoolRef}
  {ds ts : List Nat} {ps : List PoolRef} {reps : List SlotRep} {feat : Option Nat}
  {tok : Option Nat} {e : PackEntry} {inner fw : WorldPerm} {et : ElemTy Nat}
  {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat}

theorem extractTag {cap : C} {tid frame v}
    (take : x.take k = some (cap,y))
    (all : Prov.TagCapListLive p s g bm tid frame v i (x.liveCaps.map Prod.snd) w) :
    ∃ b rest, Prov.TagCapLive p s g bm tid frame v i cap b ∧
      Prov.TagCapListLive p s g bm tid frame v i (y.liveCaps.map Prod.snd) rest ∧ PCM.op b rest = some w := by
  cases all.of_perm (projectCaps (Ctx.take_liveCaps take)) with
  | cons hd tl op => exact ⟨_,_,hd,tl,op⟩

private theorem singletonTag {stop tid frame v exact cover} (size : et.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (last : stop = off+n)
    (els : Prov.TagRangeLive p s g bm tid frame v exact cover ⟨l,off,stop⟩ et inner) :
    Prov.TagElemLive p s g bm tid frame v exact cover l off et inner := by
  cases els with
  | nil => exact False.elim (Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) last)
  | cons sz _ head tail op =>
    cases Option.some.inj (sz.symm.trans size)
    subst stop
    cases tail with
    | nil =>
      cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
      exact head
    | cons _ hn _ rest =>
      exact False.elim (Nat.not_lt_of_ge (rest.ordered)
        (Nat.lt_add_of_pos_right hn))

private def TagSource (bm : Placement.ByteMap) (p : Prog) (g : ConcGhost) (s : ConcState) (a : Activation)
    (ty : E) (l off n : Nat) (v : View) (po : PackOwner PoolRef) :=
  ∃ et inner tid frame cover, resolveElem a.inst.poolId ty = some et ∧
    Prov.TagElemLive p s g bm tid frame v false cover l off et inner ∧ RangeVisible s.heap ⟨l,off,off+n⟩ v ∧
    match po with
    | .own => ty.isCopy p.schema p.packs = true
    | .ro pool => ∃ pid, a.inst.poolId pool = some pid ∧ FrozenWorld g.pools pid inner ∧
        WorldVisible s.heap inner v ∧ PoolLive g.pools pid ∧ tid = 0 ∧ frame = 0

private theorem taggedSource (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (active : Factor a.frameWorld w)
    (run : Verify.access env a.ctx r one cap ts feat none false = some (ty,dep,po,x)) :
    x = a.ctx ∧ authorities env a.ctx ty ts = true ∧ po.closedIn a.ctx.names = true ∧
    ∃ owner lo hi l off n, Site p ft g s t a r ty owner lo hi l off n ∧
      TagSource bm p g s a ty l off n (if dep then t.effView r else t.curView) po := by
  obtain ⟨⟨ty',o,lo,hi⟩,addr,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have auth := (Bool.and_eq_true_iff.mp (guarded gd)).2
  obtain ⟨l,off,n,atR⟩ := site ctx addr
  cases o with
  | cell c =>
    obtain ⟨u,orig,run⟩ := option_bind_some run
    clear orig
    cases u <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,check,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨has,cp⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded check)).1
    rw [(index_sound ctx.index).prog] at cp
    have get := of_decide_eq_true has
    obtain ⟨b,res,fac⟩ := tags.1.mem (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr get))
    have seen := worldFactor (fac.trans active) ctx.views.readable.toWorldVisible
    cases res with
    | other _ _ _ bad => cases bad
    | memOwn _ lin => cases lin.symm.trans cp
    | memCopy sp _ rd els =>
      cases Option.some.inj (sp.1.symm.trans (atR.cell _ rfl))
      refine ⟨rfl,auth,rfl,_,_,_,_,_,_,atR,_,.empty,t.tid,t.frameId,Prov.ByteIn s.heap.raw b,sp.2.1,?_,readRange seen rd,cp⟩
      exact singletonTag ((resolvedSize sp.2.1 _).trans atR.size) atR.pos rfl els
  | pool pr d =>
    have hr : t.regs.find? r = some (.ptr l off) := by
      have ptr := atR.ptr
      unfold ThreadState.ptr at ptr
      cases h : t.regs.find? r <;> rw [h] at ptr <;> try contradiction
      rename_i z
      cases z <;> cases ptr; rfl
    obtain ⟨pid,_,et,id,_,_,res,_⟩ := atR.visible
    let v := if d then t.effView r else t.curView
    have read (live : PoolLive g.pools pid)
        (writes : ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le v) :
        ∃ inner, Prov.PoolInner g.pools pid inner ∧ WorldVisible s.heap inner v ∧
          RangeVisible s.heap ⟨l,off,off+n⟩ v ∧
          Prov.TagElemLive p s g bm 0 0 v false (Prov.PoolByteIn s.heap.raw g.pools pid) l off et inner := by
      obtain ⟨_,_,pool,wv,rv,_,range⟩ := tags.2 _ _ _ atR.reg hr _ _ _ _ id live atR.first atR.last res
      have le := Prov.poolView.le (View.refl _) writes
      exact ⟨_,pool,wv,rv.mono le,singletonTag ((resolvedSize res _).trans atR.size)
        atR.pos rfl (range.mono_view le (fun _ _ _ grow h => h.mono_view grow))⟩
    change (if ty'.isCopy env.schema env.packs then _ else _) = _ at run
    split at run <;> rename_i copy <;> rw [(index_sound ctx.index).prog] at copy
    · obtain ⟨_,test,eq⟩ := option_bind_some run
      cases eq
      obtain ⟨_,mode,hit,live,kind,wr⟩ := poolLink ctx (guarded test)
      cases id.symm.trans hit
      obtain ⟨_,_,_,seen,tag⟩ := read live (by
        intro pe get rw
        rcases kind with ⟨zero,_⟩ | ⟨_,find,md⟩
        · rw [zero,ctx.heap.loans.static] at get; cases get
        cases get.symm.trans find
        apply View.trans (wr (md.symm.trans rw) pe get)
        unfold v
        split
        · exact View.left _ _
        exact View.refl _)
      exact ⟨rfl,auth,rfl,_,_,_,_,_,_,atR,_,_,_,_,_,res,tag,seen,copy⟩
    obtain ⟨_,test,eq⟩ := option_bind_some run
    cases eq
    have cl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (ctx.act.valsClosed _ _ atR.reg)).1).2
    obtain ⟨_,_,_,_,_,_,_,_,hit,_,_,live,_⟩ := readFrozen ctx atR (guarded test) copy
    cases id.symm.trans hit
    have ro := guarded test
    change a.ctx.poolRo cap pr = true at ro
    unfold Ctx.poolRo at ro
    split at ro
    case h_2 => contradiction
    rename_i pool m sync get
    cases of_decide_eq_true ro
    obtain ⟨_,look,_,kind,_⟩ := ctx.act.linked _ _ get
    cases id.symm.trans look
    rcases kind with ⟨zero,_⟩ | ⟨pe,find,md⟩
    · obtain ⟨_,_,_,_,_,_,_,_,key,frozen,_⟩ := readFrozen ctx atR (guarded test) copy
      cases id.symm.trans key
      exact False.elim (Phi.nonzero ctx.heap.loans frozen zero)
    obtain ⟨_,inner,wv,rv,tag⟩ := read live (by
      intro q hp mode
      cases find.symm.trans hp; cases md.symm.trans mode)
    rcases inner with ⟨zero,_⟩ | ⟨_,hp,_,fr⟩
    · rw [zero,ctx.heap.loans.static] at find; cases find
    cases find.symm.trans hp
    rw [md] at fr
    exact ⟨rfl,auth,cl,_,_,_,_,_,_,atR,_,_,_,_,_,res,tag,rv,pid,id,fr,wv,live,rfl,rfl⟩

private theorem taggedBits {rep unaligned tid frame v exact inner pk} {b : Activation}
    (ctx : Context p types env ft g s t a w)
    (atR : Site p ft g s t a r (.bits rep unaligned) owner lo hi l off n)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ v) (le : v.le (t.effView r))
    (el : Element p g s.heap tid frame v exact l off (.bits rep unaligned) inner)
    (out : dataOut env x (.bits rep unaligned) ds pk dep po = some y)
    (loc : Local p g s.heap t b t x a.inst)
    (tags : Tags p s g bm t b.frameWorld t x a.inst) :
    ∃ u, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Local p g s.heap t b u y a.inst ∧ Bounds s.heap u ∧ Tags p s g bm t b.frameWorld u y a.inst := by
  cases pk <;> try contradiction
  obtain ⟨d,rfl,bind⟩ := SoundnessEffect.bind1 (show x.bindVs ds [.bits rep] = some y from out)
  cases el with
  | bits read =>
    obtain ⟨z,decode,sat⟩ := decodeBits a.inst p g s.heap.raw (readSize read) unaligned
    have size : rep.byteSize = n := Option.some.inj atR.size
    subst n
    let src := origin p.wordWidth s.heap t r l off 0
    let u := t.set d z
    have run := readAt ctx atR rfl (seen.mono le) read decode
      (show t.bindVals [d] [z] = some u from rfl)
    have bound := originBound ctx r l off 0
    have localSet := loc.set bind rfl sat (by cases rep <;> cases z <;> trivial)
    have view : ViewWf s.heap u w :=
      ⟨ctx.views.release,ctx.views.current,ctx.views.acquire,ctx.views.readable⟩
    have acq := (acquire view bound).1
    have more : ∀ k, (u.effView k).le ((receiving p.wordWidth s.heap t r l off [d] u).effView k) := by
      intro k
      refine View.join_le (View.left _ _) ?_
      change (u.deps.get k).le (u.curView.join
        (((u.deps.grow (View.left _ src)).set d src (View.right _ _)).get k))
      by_cases eq : k = d
      · subst k
        change ((t.deps.erase d).get d).le _
        rw [RegDep.get_erase]; exact View.bot _
      rw [RegDep.get_other _ eq,RegDep.get_grow]; exact View.right _ _
    refine ⟨_,run,localSet.move ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      (View.refl _) (View.left _ _) ?_,⟨acq.release,acq.current,acq.acquire⟩,?_⟩
    · exact fun k _ => ⟨rfl,more k⟩
    exact SoundnessEffect.Tags.move (SoundnessEffect.Tags.set tags bind
      (show Prov.ValProv p s g bm a.inst t.curView t.curView (.bits rep) z from trivial))
      (fun _ _ _ => rfl) (View.refl _) (fun k _ => more k)

private def OwnerTag (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (i : Inst) (v : View) (e : PackEntry) : PackOwner PoolRef → Prop
  | .own => Prov.EntryValProv p s g bm v e
  | .ro pr => ∀ pid, i.poolId pr = some pid → PoolLive g.pools pid → Prov.FrozenPackProv p s g bm v pid e

private theorem slotTags {ports : List (Nat × Nat)}
    (bind : ports.foldlM (fun b z => b.bindV z.1 (.packSlot k ps pv z.2 dep po)) x = some y)
    (tags : Tags p s g bm t fw u x i)
    (vals : ∀ z ∈ ports, ∃ val, u.regs.find? z.1 = some val ∧
      Prov.ValProv p s g bm i u.curView (u.effView z.1) (.packSlot k ps pv z.2 dep po) val) :
    Tags p s g bm t fw u y i := by
  induction ports generalizing x with
  | nil => cases bind; exact tags
  | cons z rest ih =>
    rw [List.foldlM_cons] at bind
    obtain ⟨mid,hd,tl⟩ := option_bind_some bind
    obtain ⟨_,get,tag⟩ := vals z (.head _)
    exact ih tl (SoundnessEffect.Tags.bind tags hd get tag) (fun j m => vals j (.tail _ m))

private theorem installTags (tags : Tags p s g bm t fw t x i)
    (bind : bindSlots x ds k ps pv dep po = some y)
    (obs : Observed s.heap t u ds e.slotVals (t.deps.get r) .relaxed w)
    (len : ds.length = e.slotVals.length)
    (ref : LogRef g.log i k ps pv e)
    (ok : OwnerTag p s g bm i (if dep then t.effView r else t.curView) e po) :
    Tags p s g bm t fw u y i := by
  have dense := Port.seq (f := fun _ j => .packSlot k ps pv j dep po) (xs := ds.zipIdx) bind
  rw [indexed] at dense
  obtain ⟨keep,put⟩ := putRegs (xs := e.slotVals) t.regs dense.unique
  have out (j) (lt : j < x.vs.size) : j ∉ ds := fun m => Nat.not_lt_of_ge (dense.bounds j m).1 lt
  have before : Tags p s g bm t fw u x i :=
    SoundnessEffect.Tags.move tags (fun j _ hv => by rw [obs.regs]; exact keep j (out j (SoundnessEffect.val_lt hv)))
      obs.cur (fun j lt => obs.keep _ (out j lt))
  apply slotTags (ports := ds.zipIdx) bind before
  rintro ⟨d,j⟩ mem
  obtain ⟨n,atN⟩ := atMember mem
  rw [List.getElem?_zipIdx,Nat.zero_add] at atN
  cases atD : ds[n]? <;> rw [atD] at atN <;> cases atN
  have lt : j < e.slotVals.length := by
    rw [← len]; exact (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
  have atZ := List.getElem?_eq_getElem lt
  refine ⟨e.slotVals[j],?_,?_⟩
  · rw [obs.regs]; exact put j _ _ atD atZ
  have le : (if dep then t.effView r else t.curView).le (if dep then u.effView d else u.curView) := by
    split
    · exact View.join_le (View.trans obs.cur (View.left _ _)) (obs.seen d (List.mem_of_getElem? atD))
    exact obs.cur
  obtain ⟨idx,key,get,_⟩ := ref
  cases po with
  | own =>
    intro _ _ id hit
    cases key.symm.trans id; cases get.symm.trans hit
    exact Prov.EntryValProv.mono_view ok le
  | ro pr =>
    intro pid _ _ hp live id hit
    cases key.symm.trans id; cases get.symm.trans hit
    exact (ok _ hp live).map_R le (fun _ _ _ grow h => h.mono_view grow)

private theorem taggedPack (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (atR : Site p ft g s t a r (.pack k ps reps) owner lo hi l off n)
    (auth : authorities env a.ctx (.pack k ps reps) ts = true)
    (cl : po.closedIn a.ctx.names = true)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (src : TagSource bm p g s a (.pack k ps reps) l off n (if dep then t.effView r else t.curView) po)
    (out : dataOut env a.ctx (.pack k ps reps) ds (some (pv,tok)) dep po = some y) :
    ∃ u i, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Local p g s.heap t a u y i ∧ Bounds s.heap u ∧ Tags p s g bm t a.frameWorld u y i := by
  obtain ⟨_,_,tid,frame,_,res,el,seen,kind⟩ := src
  obtain ⟨qs,ids,eq⟩ := option_bind_some res
  cases eq
  cases el with
  | @pack _ _ _ _ _ _ j e pd arm bs _ get sat dom _ _ count wr read _ _ own entry caps =>
    rw [dom.eq] at ids
    have decode := decodePack ctx packs ids auth sat own caps.toCapListVis count wr
    obtain ⟨d,hpd,pack⟩ := option_bind_some out
    cases sat.decl.symm.trans ((index_packs ctx.index _).symm.trans hpd)
    obtain ⟨_,gd,run⟩ := option_bind_some pack
    obtain ⟨len,token⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
    have size := (Nat.beq_eq.mp len).trans sat.count.symm
    have none : tok = none := by
      cases tok with
      | none => rfl
      | some =>
        cases po with
        | ro => cases token
        | own =>
          have cp := kind
          change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
          rw [sat.decl,Option.any_some] at cp
          rw [cp] at token; cases token
    subst tok
    obtain ⟨z,fr,run⟩ := option_bind_some run
    obtain ⟨_,tag,run⟩ := option_bind_some run; cases tag
    obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
    obtain ⟨b,put,obs⟩ := receive ctx r l off size
    have first := Local.start ctx.act (g := g)
    have closed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (ctx.act.valsClosed _ _ atR.reg)).1).1
    have ref : LogRef g.log (a.inst.setNom .pack pv j) e.pid ps pv e :=
      ⟨j,Inst.evalNom_set_same ..,get,rfl,ids⟩
    have mark : OwnerTag p s g bm (a.inst.setNom .pack pv j)
        (if dep then t.effView r else t.curView) e po := by
      cases po with
      | own => exact entry
      | ro pr =>
        obtain ⟨pid,id,fr,wv,_,rfl,rfl⟩ := kind
        intro q hp _
        cases id.symm.trans hp
        exact ⟨_,_,sat.decl,sat.arm,fr,wv,entry,caps⟩
    have ok : Phi.OwnerOk p g s.heap (a.inst.setNom .pack pv j)
        (if dep then t.effView r else t.curView) e po := by
      cases po with
      | own => exact own
      | ro pr =>
        obtain ⟨pid,id,fr,wv,_,rfl,rfl⟩ := kind
        exact ⟨pid,id,fun live => (mark pid id live).toFrozenPack own⟩
    have loc := installSlots (first.fresh fr j) (freshSlots fr closed cl)
      bind obs size ref rfl ok
    have sizeEq : reps.length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
    subst n
    have le : (if dep then t.effView r else t.curView).le (t.effView r) := by
      split
      · exact View.refl _
      exact View.left _ _
    exact ⟨_,_,readAt ctx atR rfl (seen.mono le) read decode put,loc,
      ⟨obs.wf.release,obs.wf.current,obs.wf.acquire⟩,
      installTags (SoundnessEffect.Tags.fresh tags first fr j) bind obs size ref mark⟩

theorem loadProv {pk} (sch : Scheduled p types env ft g s c t tg next y)
    (addr : readAddress t.expr = some r)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx (.load r one cap ts feat ds pk) = some y) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.load r one cap ts feat ds pk) := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,out⟩ := option_bind_some edge
  obtain ⟨rfl,auth,cl,_,_,_,_,_,_,atR,source⟩ := taggedSource sch.ctx (sch.tags inv) sch.frame accessed
  have seen := source
  obtain ⟨_,_,_,_,_,res,el,rv,_⟩ := seen
  have access := loadAccess sch addr accessed atR rv
  cases ty with
  | data => cases pk <;> cases out
  | bits =>
    cases res
    obtain ⟨_,run,loc,bound,tags⟩ := taggedBits sch.ctx atR rv
      (by split; exact View.refl _; exact View.left _ _) el.toElemVisible out (Local.start sch.ctx.act) (sch.tags inv)
    have cur := curRead sch.ctx run
    exact localResult sch inv run loc cur bound tags
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) access
  | pack =>
    cases pk with
    | none => cases out
    | some pair =>
      obtain ⟨pv,tok⟩ := pair
      obtain ⟨_,_,run,loc,bound,tags⟩ :=
        taggedPack sch.ctx (checkedPacks sch.ctx.index sch.wf.verified) atR auth cl (sch.tags inv) source out
      have cur := curRead sch.ctx run
      exact localResult sch inv run loc cur bound tags
        (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) access

private theorem taggedTakePack {c : Nat} {rest : WorldPerm} {pk exact cover} (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (atR : Site p ft g s t a r (.pack k ps reps) (.cell c) lo hi l off n)
    (auth : authorities env a.ctx (.pack k ps reps) ts = true)
    (edit : EditOk a.ctx x)
    (start : Local p g s.heap t (startAt a x rest) t x a.inst)
    (tags : Tags p s g bm t rest t x a.inst)
    (join : PCM.op inner rest = some fw)
    {et} (res : resolveElem a.inst.poolId (.pack k ps reps) = some et)
    (el : Prov.TagElemLive p s g bm t.tid t.frameId t.curView exact cover l off et inner)
    (seen : RangeVisible s.heap ⟨l,off,off+n⟩ t.curView)
    (out : dataOut env x (.pack k ps reps) ds pk false .own = some y) :
    ∃ u i, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Updated p g s.heap t a u y i fw ∧ Bounds s.heap u ∧ Tags p s g bm t fw u y i := by
  cases pk with
  | none => cases out
  | some pair =>
    obtain ⟨pv,tok⟩ := pair
    obtain ⟨qs,ids,eq⟩ := option_bind_some res
    cases eq
    cases el with
    | @pack _ _ _ _ _ _ j e pd arm bs _ get sat dom _ _ count wr read _ _ own entry caps =>
      rw [dom.eq] at ids
      have decode := decodePack ctx packs ids auth sat own caps.toCapListVis count wr
      obtain ⟨d,hpd,pack⟩ := option_bind_some out
      cases sat.decl.symm.trans ((index_packs ctx.index _).symm.trans hpd)
      obtain ⟨_,gd,run⟩ := option_bind_some pack
      obtain ⟨len,token⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
      have size := (Nat.beq_eq.mp len).trans sat.count.symm
      obtain ⟨z,fr,run⟩ := option_bind_some run
      obtain ⟨_,tag,run⟩ := option_bind_some run; cases tag
      obtain ⟨mid,bind,last⟩ := option_bind_some run
      obtain ⟨b,put,obs⟩ := receive ctx r l off size
      have closed : ps.all x.names.closedPoolRef = true := by
        rw [EditOk.names edit]
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (ctx.act.valsClosed _ _ atR.reg)).1).1
      have ref : LogRef g.log (a.inst.setNom .pack pv j) e.pid ps pv e :=
        ⟨j,Inst.evalNom_set_same ..,get,rfl,ids⟩
      have cl := freshSlots (k := e.pid) (dep := false) (po := .own) fr closed rfl
      have loc := installSlots (dep := false) (po := .own) (start.fresh fr j) cl
        bind obs size ref rfl own
      have tagged := installTags (dep := false) (po := .own)
        (SoundnessEffect.Tags.fresh tags start fr j) bind obs size ref entry
      have up := finishRead edit loc
      have sizeEq : reps.length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
      subst n
      refine ⟨_,a.inst.setNom .pack pv j,readAt ctx atR rfl (seen.mono (View.left _ _)) read decode put,?_,
        ⟨obs.wf.release,obs.wf.current,obs.wf.acquire⟩,?_⟩
      all_goals
        cases tok with
        | none =>
          cases last
          have cp : pd.isCopy = true := by
            cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
          rw [sat.cartesian cp] at join
          cases (PCM.op_unit_left rest).symm.trans join
          first | exact up | exact tagged
        | some dst =>
          obtain ⟨_,add,eq⟩ := option_bind_some last; cases eq
          have lin : pd.isCopy = false := by
            cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
          first
          | constructor
            · rw [Ctx.bindC_liveCaps add up.context.floor,List.map_cons]
              exact .cons (.pack ref sat lin caps own entry) tagged.1 join
            unfold Ctx.val; rw [(Ctx.bindC_inv add).2.2.1]; exact tagged.2
          | refine up.bind add True.intro ?_ (.packCap ref sat lin
              (caps.toCapListVis.map_R obs.cur (fun _ z => z.mono obs.cur)) (own.mono obs.cur)) join
            rw [slotNames (ds := ds) (k := e.pid) (ps := ps) (pv := pv) (dep := false) (po := .own) bind]
            exact (Bool.and_eq_true_iff.mp cl).1

private theorem takeTags {c : Nat} (ctx : Context p types env ft g s t a w) (fac : Factor a.frameWorld w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (tk : a.ctx.take cap = some (.mem ty c lo hi full,x)) :
    ∃ et exact inner old rest cover, resolveElem a.inst.poolId ty = some et ∧
      Prov.TagElemLive p s g bm t.tid t.frameId t.curView exact cover l off et inner ∧
      RangeVisible s.heap ⟨l,off,off+n⟩ t.curView ∧
      Prov.TagCapLive p s g bm t.tid t.frameId t.curView a.inst (.mem ty c lo hi .uninit)
        (slotRange l off (off+n) .uninit) ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l off (off+n) (.share .one)) inner = some old ∧
      PCM.op old rest = some a.frameWorld := by
  obtain ⟨old,rest,res,tail,op⟩ := extractTag tk tags.1
  have seen := worldFactor (fac.parts op).1 ctx.views.readable.toWorldVisible
  have br := atR.cell _ rfl
  cases res with
  | other _ _ _ bad => cases bad
  | memCopy sp _ rd els =>
    cases sp.1.symm.trans br
    cases rd.symm.trans (fullRead _ _ _ atR.pos)
    exact ⟨_,false,.empty,_,_,_,sp.2.1,
      singletonTag ((resolvedSize sp.2.1 _).trans atR.size) atR.pos rfl els,readRange seen rd,
      .other (uninit br atR.pos ty _ _) ⟨_,_,sp⟩ trivial trivial,tail,PCM.op_unit_right _,op⟩
  | memOwn sp _ els join =>
    cases sp.1.symm.trans br
    exact ⟨_,true,_,_,_,_,sp.2.1,
      singletonTag ((resolvedSize sp.2.1 _).trans atR.size) atR.pos rfl els,
      readRange (WorldVisible.factor join seen).1 (fullRead a.inst _ _ atR.pos),
      .other (uninit br atR.pos ty _ _) ⟨_,_,sp⟩ trivial trivial,tail,join,op⟩

private theorem taggedTaking {j c : Nat} {pk} {z : Ctx} (ctx : Context p types env ft g s t a w) (packs : packsOK env = true)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (fac : Factor a.frameWorld w)
    (atR : Site p ft g s t a r ty (.cell c) lo hi l off n)
    (auth : authorities env a.ctx ty ts = true)
    (tk : a.ctx.take cap = some (.mem ty c lo hi full,z))
    (bind : z.bindC j (.mem ty c lo hi .uninit) = some x)
    (out : dataOut env x ty ds pk false .own = some y) :
    ∃ u i fw, Conc.load p.wordWidth ft s t r ds = some (s,u,.ordLoad l off n) ∧
      Updated p g s.heap t a u y i fw ∧ Safe a.frameWorld fw ∧ PCM.FPU a.frameWorld fw ∧
      Bounds s.heap u ∧ Tags p s g bm t fw u y i := by
  obtain ⟨et,exact,inner,old,rest,_,res,el,seen,hd,tl,outer,prod⟩ := takeTags ctx fac tags atR tk
  obtain ⟨mid,left,step⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_share_one_to_uninit l off (off+n)) outer
  obtain ⟨fw,right,fpu⟩ := PCM.fpu_frame step prod
  have safe := Safe.frame (Safe.frame (forget l off n) outer left) prod right
  obtain ⟨rest',sum,join⟩ := PCM.op_assoc_right ((PCM.op_comm ..).trans left) right
  have wf := Ctx.take_wf ctx.act.context tk
  have edit := EditOk.trans (EditOk.take tk True.intro)
    (EditOk.bind wf bind True.intro)
  have tail : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest' := by
    rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
    exact .cons hd tl sum
  have start := beginRead ctx edit (by
    intro k d get
    rcases from_bind wf bind get with rfl|prior
    · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp cl).1,rfl⟩
    exact ctx.act.capsClosed _ _ (takeOld tk prior)) tail.toCapListVis
  have beginTags : Tags p s g bm t rest' t x a.inst := by
    refine ⟨tail,?_⟩
    unfold Ctx.val; rw [EditOk.vs edit]; exact tags.2
  cases ty with
  | data => cases pk <;> cases out
  | bits =>
    cases res
    obtain ⟨u,run,loc,bound,mark⟩ := taggedBits ctx atR seen (View.left _ _) el.toElemVisible out start beginTags
    cases el
    cases (PCM.op_unit_left rest').symm.trans join
    exact ⟨_,_,_,run,finishRead edit loc,safe,fpu,bound,mark⟩
  | pack =>
    obtain ⟨_,_,run,up,bound,mark⟩ := taggedTakePack ctx packs atR auth edit start beginTags join res el seen out
    exact ⟨_,_,_,run,up,safe,fpu,bound,mark⟩

/-- A take exchanges exclusive readable bytes for uninitialized bytes. The
heap stays fixed, but only factors of the new global world can be framed. -/
private theorem takeResult (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (ins : Installed p types env g s c tg s.heap s.nextAddr u Safe y i fw)
    (cur : u.curView = t.curView) (same : Same (resumed t next) u)
    (tags : Tags p s g bm (resumed t next) fw u y i) :
    ∃ g' ag, PostAt p types env g s c tg s.heap s.nextAddr u Safe g' ag ∧
      Prov.ProvInv p types env (install s s.heap c.tid u) g' bm zs := by
  obtain ⟨g',ag,post,log,pools,atoms,ctx,inst,world,saved⟩ := ins
  have valid := post.1
  have old := sch.ctx.valid
  let s' := install s s.heap c.tid u
  have base := inv.sameHeapFrame (s' := s') sch.wf.verified sch.ctx.index old
    (g' := {g' with globalWorld := g.globalWorld}) rfl pools atoms rfl post.2.2.2.2.2.2.1
  have poolSafe : Prov.Factor (Prov.poolsW g) g'.globalWorld := by
    unfold Prov.poolsW
    rw [← pools,valid.separated.pools]
    exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩
  have f : Prov.HeapFrame p s s' g g' bm (fun x => Prov.Factor x g'.globalWorld) True :=
    ⟨⟨base.schema,old.history,base.log,pools,old.separated.pools,poolSafe,
      base.roFactor,base.roots,base.unique,fun h safe => h.trans safe,fun safe _ => safe,base.stable,
      fun _ h => ⟨h,rfl⟩,fun _ _ _ h => h,base.owned,fun _ _ => base.caps _ trivial,base.times⟩,
      fun h => h,rfl,atoms,rfl,base.block,rfl,base.back,base.both,base.realized,base.visible⟩
  exact ⟨_,_,post,f.rebuild sch.wf.verified sch.ctx.index old valid inv
    (Installed.preserve sch inv post f log ctx inst world saved cur same.calls same.frame tags)⟩

theorem takeProv {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit one cap j}
    {ts ds : List Nat} {feat pk}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx (.take r one cap j ts feat ds pk) = some y) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.take r one cap j ts feat ds pk) := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,out⟩ := option_bind_some edge
  obtain ⟨rfl,rfl,auth,_,_,_,_,_,_,_,atR,tk,bind⟩ := mutate sch.ctx accessed
  obtain ⟨_,_,_,run,up,safe,fpu,bound,tags⟩ := taggedTaking sch.ctx (checkedPacks sch.ctx.index sch.wf.verified)
    (sch.tags inv) sch.frame atR auth tk bind out
  have cur := curRead sch.ctx run
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,outer,prod⟩ := takeSite sch.ctx sch.frame atR tk
  have fac := ((sch.frame.parts prod).1.parts outer).1
  refine keepResult sch run (fun _ bad => nomatch bad)
    (fun _ bad => nomatch bad) (Safe.flow ..)
      ⟨?_,by intros; contradiction,by intros; contradiction,?_,
        (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
      (takeResult sch inv (reframeExact sch up safe fpu cur bound) cur up.same tags)
  · intro _ _ _ eq
    cases eq
    refine ⟨atR.pos,siteBelow sch atR,t,tg,t.curView,sch.get,sch.ghost,.inl rfl,seen,?_⟩
    intro b low high
    left
    rw [heldSlots fac Perm.exclusive_share_one b low high]
    intro bad; cases bad
  rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e

end ReadTags

section PackageTags
open Transfer
variable {bm : Placement.ByteMap} {msgs : Placement.MsgMap}
variable {k pv j : Nat} {ps : List PoolRef} {pd : PackDecl} {arm : PackArm}
  {e : PackEntry} {h : ViewHeap} {cur eff : View} {log : PackLog}
  {vs zs slots ds : List Nat} {vals zeros : List V} {caps : List C} {deps : List Bool}
  {wits : ExistsWits} {q : NomQuant} {tid frame : Nat}

theorem closureTag {j : Inst} {pr qr sid ix xs ys z}
    (id : j.poolId qr = i.poolId pr)
    (lift : ∀ r k, (r,k) ∈ xs → ∃ q, (q,k) ∈ ys ∧ j.poolId q = i.poolId r)
    (old : Prov.ValProv p s g bm i cur eff (.closure pr sid ix xs) z) :
    Prov.ValProv p s g bm j cur eff (.closure qr sid ix ys) z := by
  cases z <;> try exact True.intro
  intro pid key live
  obtain ⟨ty,us,cl,k,reps,pd,code,sg,impl,en,args,a,b,u,w,spec,res,rest⟩ :=
    old _ (id.symm.trans key) live
  obtain ⟨vs,hm,eq⟩ := closureLift (cs := (qr,ix)::ys) (j := j) (i := i) (by
    intro r k mem
    cases mem with
    | head => exact ⟨_,.head _,id⟩
    | tail _ m =>
      obtain ⟨_,get,eq⟩ := lift _ _ m
      exact ⟨_,.tail _ get,eq⟩) spec.argsMap
  refine ⟨ty,vs,cl,k,reps,pd,code,sg,impl,en,args,a,b,u,w,{spec with argsMap := hm},?_,rest⟩
  rw [resolveElem,eq]; exact res

namespace Agree
variable {Γ : NomScope} {n : Nat} {A B : Place} (rel : Agree Γ n A B)
  {ty : ElemTy PackPool} {c : Nat} {range : ByteRange} {et : ElemTy Nat}
include rel

theorem tagVal {v : ValTy PackPool} {z}
    (cl : (v.mapPool (armRef n)).closedIn Γ = true)
    (old : Prov.ValProv p s g bm A.inst cur eff (A.val v) z) :
    Prov.ValProv p s g bm B.inst cur eff (B.val v) z := by
  cases v
  case closure r sid ix ex =>
    obtain ⟨rh,all⟩ := Bool.and_eq_true_iff.mp cl
    apply closureTag (rel.pool r rh) _ old
    intro q k mem
    obtain ⟨⟨u,j⟩,m,eq⟩ := mem_map_elim mem
    cases eq
    exact ⟨_,mem_map_of_mem (fun z => (B.pool z.1,z.2)) m,rel.pool u
      (allTrue.mp all _ (mem_map_of_mem (fun z => (armRef n z.1,z.2)) m))⟩
  case ptr ty o l u =>
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    obtain ⟨tc,oc⟩ := Bool.and_eq_true_iff.mp pre
    cases o <;> cases z <;> try exact True.intro
    intro pid lo hi et key live a b res
    exact old _ _ _ _ ((rel.pool _ oc).symm.trans key) live
      ((rel.pos _ left).symm.trans a) ((rel.pos _ right).symm.trans b) ((rel.elem (ty := ty) tc).symm.trans res)
  case packTag k us pv o | packSlot k us pv _ _ o =>
    obtain ⟨pre,oc⟩ := Bool.and_eq_true_iff.mp cl
    have pk := rel.pack pv (Bool.and_eq_true_iff.mp pre).1
    cases o <;> cases z <;> try exact True.intro
    all_goals first
      | exact fun _ _ id hit => old _ _ (pk.symm.trans id) hit
      | exact fun _ _ _ hp live id hit => old _ _ _ ((rel.pool _ oc).symm.trans hp) live (pk.symm.trans id) hit
  all_goals cases z <;> exact True.intro

private theorem taggedMem {m : MemPerm} (empty : Γ.shares = [])
    (tc : (ty.mapPool (armRef n)).closedIn Γ = true)
    (cl : Closed Γ c lo hi = true) (mc : m.closedIn Γ = true)
    (old : Prov.TagCapLive p s g bm tid frame cur A.inst (A.cap (.mem ty c lo hi m)) w) :
    Prov.TagCapLive p s g bm tid frame cur B.inst (B.cap (.mem ty c lo hi m)) w := by
  have br := rel.rangeEq cl
  have cp := (ElemTy.isCopy_mapPool B.pool p.schema p.packs ty).trans
    (ElemTy.isCopy_mapPool A.pool p.schema p.packs ty).symm
  dsimp only [Place.cap] at old ⊢
  cases old with
  | other den sat _ _ =>
    cases m with
    | read => cases sat
    | uninit =>
      obtain ⟨r,et,sp⟩ := sat
      refine .other ?_ ⟨r,et,rel.span tc cl sp⟩ trivial trivial
      cases ty <;> dsimp only [ElemTy.mapPool,denoteFlatCap,ByteRange.flatWorld,Inst.flatMode] at den ⊢
      all_goals rw [br]; exact den
  | memCopy sp copy read els =>
    refine .memCopy (rel.span tc cl sp) (cp.trans copy) ?_ els
    rw [ByteRange.readWorld,readEq empty mc A.inst B.inst]; exact read
  | memOwn sp lin els op => exact .memOwn (rel.span tc cl sp) (cp.trans lin) els op

private theorem taggedReclaim {m : MemPerm} {pr : PackPool} (empty : Γ.shares = [])
    (pc : Γ.closedPoolRef (armRef n pr) = true) (tc : (ty.mapPool (armRef n)).closedIn Γ = true)
    (cl : Closed Γ c lo hi = true) (mc : m.closedIn Γ = true)
    (old : Prov.TagCapLive p s g bm tid frame cur A.inst (A.cap (.reclaim pr ty c lo hi m)) w) :
    Prov.TagCapLive p s g bm tid frame cur B.inst (B.cap (.reclaim pr ty c lo hi m)) w := by
  have br := rel.rangeEq cl
  have cp := (ElemTy.isCopy_mapPool B.pool p.schema p.packs ty).trans
    (ElemTy.isCopy_mapPool A.pool p.schema p.packs ty).symm
  have id := rel.pool _ pc
  have denEq : denoteFlatCap p.wordWidth B.inst tid frame (B.cap (.reclaim pr ty c lo hi m)) =
      denoteFlatCap p.wordWidth A.inst tid frame (A.cap (.reclaim pr ty c lo hi m)) := by
    dsimp only [Place.cap,denoteFlatCap]
    rw [br,id,modeEq empty mc A.inst B.inst]
  dsimp only [Place.cap] at old ⊢ denEq
  cases old with
  | other den sat link nr =>
    obtain ⟨⟨pid,ev⟩,r,get,live⟩ := sat
    obtain ⟨k,pe,et,r',hp,look,res,eq,rest⟩ := link
    refine .other (denEq.trans den) ⟨⟨pid,(rel.ref pc).trans ev⟩,r,br.trans get,live⟩
      ⟨k,pe,et,r',id.trans hp,look,(rel.elem tc).trans res,br.trans eq,?_⟩ ?_
    · cases eq : pe.mode <;> rw [eq] at rest <;> cases m <;> try exact rest
      all_goals cases ty <;> first | exact rest | contradiction | (obtain ⟨bad,_⟩ := rest; cases bad)
    · cases m <;> exact nr
  | reclaimCopy den key get mode sp copy els rv disj =>
    exact .reclaimCopy (denEq.trans den) (id.trans key) get mode
      (rel.span tc cl sp) (cp.trans copy) els rv disj
  | reclaimOwn den key get mode sp lin rr rv wv =>
    exact .reclaimOwn (denEq.trans den) (id.trans key) get mode
      (rel.span tc cl sp) (cp.trans lin) rr rv wv

private theorem tagCap {u : CapTy PackPool} (empty : Γ.shares = []) (pk : u.packable = true)
    (cl : (u.mapPool (armRef n)).closedIn Γ = true)
    (old : Prov.TagCapLive p s g bm tid frame cur A.inst (A.cap u) w) :
    Prov.TagCapLive p s g bm tid frame cur B.inst (B.cap u) w := by
  cases u <;> try cases pk
  case mem =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨tc,rc⟩ := Bool.and_eq_true_iff.mp cl
    exact rel.taggedMem empty tc rc mc old
  case reclaim =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨cl,rc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨pc,tc⟩ := Bool.and_eq_true_iff.mp cl
    exact rel.taggedReclaim empty pc tc rc mc old
  case packCap =>
    obtain ⟨vc,pc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | other den => cases den
    | pack ref sat lin inner own tag => exact .pack (rel.logRef pc vc ref) sat lin inner own tag
  case pad =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | other den sat =>
      obtain ⟨r,get,live⟩ := sat
      refine .other ?_ ⟨r,(rel.rangeEq cl).trans get,live⟩ trivial trivial
      dsimp only [Place.cap,denoteFlatCap,ByteRange.flatWorld] at den ⊢
      rw [rel.rangeEq cl,modeEq empty mc A.inst B.inst]; exact den
  case tagTok _ _ _ _ _ _ _ mode =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | tag den sat link br bytes plain =>
      obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
      obtain ⟨r,u,b,get,live⟩ := sat
      refine .tag ?_ ⟨r,u,b,(rel.rangeEq cl).trans get,live⟩ trivial
        ((rel.rangeEq cl).trans br) bytes plain
      dsimp only [Place.cap,denoteFlatCap] at den ⊢
      rw [rel.rangeEq cl,modeEq empty mc A.inst B.inst]; exact den
    | other den sat _ nr =>
      obtain ⟨r,u,b,get,live⟩ := sat
      refine .other ?_ ⟨r,u,b,(rel.rangeEq cl).trans get,live⟩ trivial (by cases mode <;> exact nr)
      dsimp only [Place.cap,denoteFlatCap] at den ⊢
      rw [rel.rangeEq cl,modeEq empty mc A.inst B.inst]; exact den
  case base c l u =>
    cases old with
    | other den sat =>
      obtain ⟨r,b,get,live⟩ := sat
      refine .other ?_ ⟨r,b,(rel.rangeEq cl).trans get,live⟩ trivial trivial
      dsimp only [Place.cap,denoteFlatCap]
      rw [rel.cell c (Bool.and_eq_true_iff.mp cl).1]; exact den
  case poolCap r m mode =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | other den sat link =>
      obtain ⟨pid,get,rest⟩ := link
      refine .other ?_ (fun eq => sat ((rel.ref cl).symm.trans eq)) ⟨pid,(rel.pool r cl).trans get,rest⟩ trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap] at den ⊢
      rw [rel.pool r cl,readEq empty mc A.inst B.inst]; exact den
  case poolDead r =>
    cases old with
    | other den sat link =>
      obtain ⟨pid,pe,get,rest⟩ := link
      obtain ⟨val,ev⟩ := sat
      refine .other ?_ ⟨val,(rel.ref cl).trans ev⟩ ⟨pid,pe,(rel.pool r cl).trans get,rest⟩ trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap]
      rw [rel.pool r cl]; exact den
  case «opaque» =>
    cases old with
    | other den =>
      refine .other ?_ trivial trivial trivial
      dsimp only [Place.cap,CapTy.mapPool,denoteFlatCap]
      rw [shareEq empty cl A.inst B.inst]; exact den
  case atomic ty c l u sh =>
    obtain ⟨cl,mc⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨tc,rc⟩ := Bool.and_eq_true_iff.mp cl
    cases old with
    | other den sat link =>
      obtain ⟨r,bs,get,rest⟩ := sat
      obtain ⟨k,a,r',look,eq,loc,off,width,shape⟩ := link
      have br := rel.rangeEq rc
      cases ty <;> refine .other ?_ ⟨r,bs,br.trans get,rest⟩
        ⟨k,a,r',look,br.trans eq,loc,off,width,?_⟩ trivial
      all_goals try exact shape
      all_goals try
        dsimp only [Place.cap,AtomicTy.mapPool,denoteFlatCap,AtomicTy.byteWidth] at den ⊢
        rw [br,shareEq empty mc A.inst B.inst]; exact den
      obtain ⟨qs,run,ok⟩ := shape
      exact ⟨qs,(rel.pools tc).trans run,ok⟩
  case effect e =>
    cases e <;> cases old <;> first | contradiction | exact .other (by assumption) trivial trivial trivial
  case feat =>
    cases old with
    | other den => exact .other den trivial trivial trivial

theorem tagList {us : List (CapTy PackPool)} (empty : Γ.shares = [])
    (valid : ∀ u ∈ us, u.packable = true ∧ (u.mapPool (armRef n)).closedIn Γ = true)
    (old : Prov.TagCapListLive p s g bm tid frame cur A.inst (us.map A.cap) w) :
    Prov.TagCapListLive p s g bm tid frame cur B.inst (us.map B.cap) w := by
  induction us generalizing w with
  | nil => cases old; exact .nil
  | cons u us ih =>
    cases old with
    | cons hd tl op =>
      have ok := valid u (.head _)
      exact .cons (rel.tagCap empty ok.1 ok.2 hd) (ih (fun u m => valid u (.tail _ m)) tl) op
end Agree

private theorem consumeTags {cs} (run : x.consume cs caps = some y)
    (old : Prov.TagCapListLive p s g bm tid frame cur i (x.liveCaps.map Prod.snd) w) :
    ∃ b rest, Prov.TagCapListLive p s g bm tid frame cur i caps b ∧
      Prov.TagCapListLive p s g bm tid frame cur i (y.liveCaps.map Prod.snd) rest ∧ PCM.op b rest = some w := by
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps run
  have split := old.of_perm (projectCaps perm)
  have snd : (cs.zip caps).map Prod.snd = caps := by
    clear run perm split
    induction caps generalizing cs with
    | nil => cases cs <;> first | rfl | cases len
    | cons c caps ih =>
      cases cs with
      | nil => cases len
      | cons k ks => rw [List.zip_cons_cons,List.map_cons,ih (Nat.succ.inj len)]
  rw [List.map_append,snd] at split
  clear run len snd perm old
  induction caps generalizing w with
  | nil => exact ⟨.empty,_,.nil,split,PCM.op_unit_left _⟩
  | cons c cs ih =>
    cases split with
    | cons hd tl op =>
      obtain ⟨b,r,hb,hr,join⟩ := ih tl
      obtain ⟨z,eq,out⟩ := PCM.op_assoc_left join op
      exact ⟨z,r,.cons hd hb eq,hr,out⟩

theorem storedCaps (e : PackEntry) (arm : PackArm) :
    arm.hiddenCaps.map (stored e).cap = e.caps arm := by
  unfold PackEntry.caps
  generalize arm.hiddenCaps = us
  induction us with
  | nil => rfl
  | cons c us ih => rw [List.map_cons,List.map_cons,storedCap,ih]

private theorem payloadTags {xs pad}
    (len : List.length xs = vals.length)
    (tags : ∀ (j : Nat) v z, vals[j]? = some v → xs[j]? = some z →
      Prov.ValProv p s g bm i cur cur v z) :
    Prov.PayloadProv p s g bm i cur vals (xs ++ List.replicate pad (.word 0)) := by
  induction vals generalizing xs with
  | nil =>
    cases xs <;> try cases len
    induction pad with
    | zero => exact .nil
    | succ n ih => rw [List.replicate_succ]; exact .pad ih
  | cons v vs ih =>
    cases xs with
    | nil => cases len
    | cons z xs =>
      exact .cons (tags 0 v z rfl rfl) (ih (Nat.succ.inj len) (fun j => tags (j+1)))

private theorem packedTags {xs : List RawVal}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (ok : validArm env pd arm = true)
    (inv : ArmTypes ps arm wits [] vals zeros caps)
    (args : a.ctx.args vs vals = true)
    (run : vs.mapM t.regs.find? = some xs)
    (rel : Agree (scope arm) pd.poolArity (caller a.inst ps wits) (stored e))
    (eq : e.slotVals = xs ++ List.replicate (pd.slotCount-xs.length) (.word 0))
    (decl : p.packs.lookup? e.pid = some pd) (sel : listGet pd.arms e.armIdx = some arm) :
    Prov.EntryValProv p s g bm t.curView e := by
  refine Prov.EntryValProv.fold ⟨pd,arm,decl,sel,?_⟩
  rw [eq]
  have len := (mapM_inv run).1.trans (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp args).1)
  apply payloadTags (by rw [len,inv.count,List.length_map])
  intro j v z atV atZ
  rw [List.getElem?_map] at atV
  cases gv : arm.valTypes[j]? <;> rw [gv] at atV <;> cases atV
  rename_i ty
  obtain ⟨_,atTy,dep⟩ := inv.value j ty gv
  change depVal false _ = some _ at dep
  rw [depFalse] at dep; cases dep
  obtain ⟨r,atR,get⟩ := argAt args atTy
  obtain ⟨_,hit,reg⟩ := (mapM_inv run).2 _ _ atR
  cases hit.symm.trans atZ
  obtain ⟨nd,cl⟩ := (armClosed ok).1 ty (List.mem_append_left _ (List.mem_of_getElem? gv))
  rw [← storedVal]
  apply rel.tagVal cl
  rw [callerVal]
  apply Prov.ValProv.of_noDep _ (tags.2 _ _ _ get reg)
  rw [← callerVal a.inst ps wits ty]
  cases ty <;> try exact nd
  all_goals cases ‹Owner PackPool› <;> exact nd

private theorem moveTags {fw}
    (move : Moved t u ds) (tags : Tags p s g bm t fw t x i)
    (fresh : ∀ d ∈ ds, x.vs.size ≤ d) : Tags p s g bm t fw u x i := by
  refine ⟨tags.1,?_⟩
  intro r v z hv get
  have keep := move.keep r (fun h => Nat.not_lt_of_ge (fresh _ h) (SoundnessEffect.val_lt hv))
  rw [move.cur,keep.2]
  exact tags.2 _ _ _ hv (keep.1.symm.trans get)

private theorem extendTags {j : Inst} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst) (ext : Opening.Ext a.ctx.names a.inst j) :
    Tags p s g bm t a.frameWorld t a.ctx j := by
  refine ⟨ext.tagList (capsClosed (fun _ _ m => ctx.act.capsClosed _ _ (Ctx.mem_liveCaps.mp m))) tags.1,?_⟩
  intro r v z hv get
  obtain ⟨_,hit,good⟩ := ctx.act.regsSat _ _ hv
  cases hit.symm.trans get
  exact ext.tagValue (ctx.act.valsClosed _ _ hv) good (tags.2 _ _ _ hv get)

namespace Completion
private theorem readyTags (ctx : Context p types env ft g s t a w) (rs : List PoolRef) :
    ∃ i qs, Opening.Ext a.ctx.names a.inst i ∧ (∀ v, i.evalNom .handle v = a.inst.evalNom .handle v) ∧ InstKeeps a.ctx.names a.inst i ∧
      Context p types env ft g s t {a with inst := i} w ∧
      (∀ r n, a.inst.poolId r = some n → i.poolId r = some n) ∧
      rs.mapM i.poolId = some qs := by
  obtain ⟨m,ext,keep,defined⟩ := fill_pools a.inst a.ctx.names rs
  let i := adopt a.inst m
  have act := ext.active (s := s) (g := g) ctx.act
  have old (r n) (get : a.inst.poolId r = some n) : i.poolId r = some n := by
    cases r with
    | static => exact get
    | var k =>
      rw [Inst.poolId_var] at get ⊢
      exact keep k n get
  have full : ∃ qs, rs.mapM i.poolId = some qs := by
    induction rs with
    | nil => exact ⟨[],rfl⟩
    | cons r rs ih =>
      obtain ⟨n,get⟩ := defined r (.head _)
      obtain ⟨qs,run⟩ := ih (fun u m => defined u (.tail _ m))
      refine ⟨n::qs,?_⟩
      rw [mapM_cons,show i.poolId r = some n from get,run]; rfl
  obtain ⟨qs,run⟩ := full
  have keeps : InstKeeps a.ctx.names a.inst i := by
    refine ⟨?_,fun _ _ _ => id,fun _ _ => rfl⟩
    intro sort _ _ _ hit
    cases sort <;> first | exact hit | exact keep _ _ hit
  exact ⟨i,qs,⟨rfl,keeps.noms,keeps.pos,ext.defined⟩,fun _ => rfl,keeps,⟨ctx.valid,ctx.index,ctx.schema,act,ctx.agree,ctx.views,ctx.collected,ctx.func⟩,old,run⟩

end Completion

private theorem makeEntry {cs tag tok qs}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (ids : ps.mapM a.inst.poolId = some qs)
    (edge : memory env a.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    ∃ pd arm e u mid rest,
      (∃ m, t.moves (slots.take vs.length) vs = some m ∧ u = Port.finish m slots vs.length tag j ∧
        ps.all a.ctx.names.closedPoolRef = true ∧ validArm env pd arm = true ∧
        a.ctx.consume cs (arm.hiddenCaps.map (caller a.inst ps wits).cap) = some mid) ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.mkPack k ps j pv wits tag slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      packOut mid pd k ps pv tag slots tok false = some y ∧
      ConcGhost.Valid p types s env (recordEntry g e) ∧
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧
      Prov.EntryValProv p s g bm t.curView e ∧
      OwnedEntry p s.heap g.pools g.atoms (recordEntry g e).log t.curView e ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (mid.liveCaps.map Prod.snd) rest ∧
      PCM.op e.innerWorld rest = some a.frameWorld ∧
      Port.Packed p (recordEntry g e) s u (Port.withPack a.inst g pv) k ps pv tag slots tok e := by
  rw [memory] at edge
  obtain ⟨pd,get,edge⟩ := option_bind_some edge
  obtain ⟨arm,sel,edge⟩ := option_bind_some edge
  obtain ⟨_,gd,edge⟩ := option_bind_some edge
  obtain ⟨⟨vals,zeros,caps⟩,run,edge⟩ := option_bind_some edge
  obtain ⟨_,args,edge⟩ := option_bind_some edge
  obtain ⟨mid,cons,out⟩ := option_bind_some edge
  have inv := armInv run
  have len : ps.length = pd.poolArity := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1).1
  obtain ⟨shape,all⟩ := Static.pack_valid ctx.index (checkedPacks ctx.index verified) get
  have ok := all arm (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
  have bound := (armFacts ok).1
  obtain ⟨args,zw⟩ := Bool.and_eq_true_iff.mp (guarded args)
  obtain ⟨xs,regs,lenX,_⟩ := arguments ctx args
  obtain ⟨b,rest,inner,res,op⟩ := consumeTags cons tags.1
  let e : PackEntry := ⟨k,qs,j,xs ++ List.replicate (pd.slotCount-xs.length) (.word 0),
    witnessInst (caller a.inst ps wits) arm.existsQuant,b⟩
  have rel := captureAgree (arm := arm) (e := e) (wits := wits) a.inst len ids rfl
  obtain ⟨values,zero⟩ := packedArgs ctx ok inv args zw regs rel rfl
  rw [inv.capList ok a.inst] at inner
  have caps' := rel.tagList rfl (armClosed ok).2 inner
  rw [storedCaps] at caps'
  have decl := (index_packs ctx.index k).symm.trans get
  obtain ⟨sat,own,lt⟩ := buildEntry (xs := xs) ctx.index shape decl sel (lenX.trans inv.count) bound
    ((mapM_inv ids).1.trans len) rfl values zero caps'.toCapListVis
  have ext := packLogExt_append g.log [e]
  have log := ConcStateWf.mono_log ctx.valid ext (.append ctx.valid.history sat)
  have size : vs.length ≤ pd.slotCount := by rw [← (mapM_inv regs).1,lenX,inv.count]; exact bound
  obtain ⟨_,test,_⟩ := option_bind_some out
  have count : slots.length = pd.slotCount :=
    Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded test)).1).1
  obtain ⟨m,move⟩ := movesExist (t := t) (ds := slots.take vs.length) (vs := vs)
    (by rw [List.length_take,count,Nat.min_eq_left size]) (by
      intro r mem
      obtain ⟨_,atR⟩ := atMember mem
      obtain ⟨z,_,get⟩ := (mapM_inv regs).2 _ _ atR
      exact ⟨z,get⟩)
  let pad := (slots.drop vs.length).foldl (fun u d => u.set d (.word 0)) m
  refine ⟨pd,arm,e,tag.elim pad (fun d => pad.number d j),mid,rest,
    ⟨m,move,rfl,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (guarded gd)).1).1).2,ok,by rw [← inv.capList ok a.inst]; exact cons⟩,
    ?_,out,log,sat,packedTags tags ok inv args regs rel rfl decl sel,own.mono_log ext,
    caps',res,op,
    Port.packed (e := e) (j := j) out regs move count ids rfl rfl lt rfl
      (sat.mono_log ext) (own.mono_log ext) (caps'.toCapListVis.mono_log ext (fun _ z => z.mono_log ext))⟩
  intro limit choice
  rw [Conc.memory]
  apply via decl
  apply via (passGuard (b := slots.length == pd.slotCount && decide (vs.length ≤ pd.slotCount))
    (Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr count,decide_eq_true size⟩))
  apply via move
  rfl

private theorem installPackedTags {rest tag tok} (ctx : Context p types env ft g s t a w)
    (log : ConcGhost.Valid p types s env (recordEntry g e))
    (edit : EditOk a.ctx x) (old : ∀ k c, x.cap k = some c → a.ctx.cap k = some c)
    (tags : Tags p s (recordEntry g e) bm t a.frameWorld t a.ctx a.inst)
    (sat : ConcEntrySat p s.heap.raw g.pools (recordEntry g e).log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms (recordEntry g e).log t.curView e)
    (entry : Prov.EntryValProv p s (recordEntry g e) bm t.curView e)
    (inner : Prov.TagCapListLive p s (recordEntry g e) bm t.tid t.frameId t.curView
      e.armInst (e.caps arm) e.innerWorld)
    (caps : Prov.TagCapListLive p s (recordEntry g e) bm t.tid t.frameId t.curView a.inst
      (x.liveCaps.map Prod.snd) rest)
    (op : PCM.op e.innerWorld rest = some a.frameWorld)
    (out : packOut x pd k ps pv tag slots tok false = some y)
    (move : Moved t u (tag.toList ++ slots))
    (image : Port.Packed p (recordEntry g e) s u (Port.withPack a.inst g pv) k ps pv tag slots tok e) :
    Tags p s (recordEntry g e) bm t a.frameWorld u y (Port.withPack a.inst g pv) := by
  have start := beginRead (extendContext ctx log) edit
    (fun d c hit => ctx.act.capsClosed _ _ (old d c hit)) caps.toCapListVis
  obtain ⟨_,gd,run⟩ := option_bind_some out
  obtain ⟨z,fr,run⟩ := option_bind_some run
  obtain ⟨b,tagged,run⟩ := option_bind_some run
  obtain ⟨m,bind,last⟩ := option_bind_some run
  have dense := Port.seq (f := fun _ j => .packSlot k ps pv j false .own)
    (xs := slots.zipIdx) bind
  rw [indexed] at dense
  have fresh : ∀ d ∈ tag.toList ++ slots, z.vs.size ≤ d := by
    cases tag with
    | none =>
      cases tagged
      exact fun _ h => (dense.bounds _ h).1
    | some d =>
      obtain ⟨_,first,eq⟩ := option_bind_some tagged; cases eq
      intro r mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact Nat.le_of_eq (Ctx.bindV_inv first).1.symm
      have lt := (dense.bounds _ mem).1
      rw [Ctx.bindV_size first] at lt
      exact Nat.le_trans (Nat.le_succ _) lt
  have init : Tags p s (recordEntry g e) bm t (startAt a x rest).frameWorld t x a.inst := by
    refine ⟨caps,?_⟩
    unfold Ctx.val; rw [EditOk.vs edit]; exact tags.2
  have before := moveTags move (SoundnessEffect.Tags.fresh init start fr g.log.length) fresh
  obtain ⟨key,id,get,_⟩ := image.ref
  have mark : ∀ j en, (Port.withPack a.inst g pv).evalNom .pack pv = some j →
      listGet (recordEntry g e).log j = some en → Prov.EntryValProv p s (recordEntry g e) bm u.curView en := by
    intro j en key' hit
    cases id.symm.trans key'; cases get.symm.trans hit
    rw [move.cur]; exact entry
  have tagStep : Tags p s (recordEntry g e) bm t rest u b (Port.withPack a.inst g pv) := by
    cases tag with
    | none => cases tagged; exact before
    | some d =>
      obtain ⟨_,first,eq⟩ := option_bind_some tagged; cases eq
      obtain ⟨val,hv,_⟩ := image.tagValue d (.head _)
      refine SoundnessEffect.Tags.bind before first hv ?_
      cases val <;> first | exact mark | exact True.intro
  have loc := slotTags (ports := slots.zipIdx) bind tagStep (by
    rintro ⟨d,j⟩ mem
    obtain ⟨n,atN⟩ := atMember mem
    rw [List.getElem?_zipIdx,Nat.zero_add] at atN
    cases atD : slots[n]? <;> rw [atD] at atN <;> cases atN
    obtain ⟨_,hit,_⟩ := image.values _ _ atD
    exact ⟨_,hit,mark⟩)
  cases tok with
  | none =>
    cases last
    rw [image.copy rfl] at op
    cases (PCM.op_unit_left rest).symm.trans op
    exact loc
  | some d =>
    obtain ⟨_,add,eq⟩ := option_bind_some last; cases eq
    have lin : pd.isCopy = false := by
      have token := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).2
      cases cp : pd.isCopy <;> rw [cp] at token <;> first | rfl | cases token
    have floor : m.floor ≤ m.cs.size := by
      have pre : b.floor ≤ b.cs.size := by
        have base := (Ctx.fresh_wf start.context fr).floor
        cases tag with
        | none => cases tagged; exact base
        | some d =>
          obtain ⟨_,first,eq⟩ := option_bind_some tagged; cases eq
          obtain ⟨_,_,eq⟩ := option_bind_some first; cases eq; exact base
      change bindSlots b slots k ps pv false .own = some m at bind
      unfold bindSlots at bind
      generalize slots.zipIdx = ports at bind
      clear tagged tagStep dense run
      induction ports generalizing b with
      | nil => cases bind; exact pre
      | cons hd tl ih =>
        rw [List.foldlM_cons] at bind
        obtain ⟨next,step,tail⟩ := option_bind_some bind
        refine ih next ?_ tail
        obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact pre
    constructor
    · rw [Ctx.bindC_liveCaps add floor,List.map_cons]
      exact .cons (.pack image.ref sat lin inner own entry) loc.1 op
    unfold Ctx.val; rw [(Ctx.bindC_inv add).2.2.1]; exact loc.2

private theorem extendEntry (f : Prov.HeapFrame p s s g (recordEntry g e) bm (fun _ => True) True)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (entry : Prov.EntryValProv p s g bm cur e) :
    Prov.EntryValProv p s (recordEntry g e) bm cur e := by
  obtain ⟨_,_,decl,sel,payload⟩ := entry.unfold
  cases sat.decl.symm.trans decl; cases sat.arm.symm.trans sel
  obtain ⟨_,ext,vals,_⟩ := sat.payload
  exact Prov.EntryValProv.fold ⟨_,_,sat.decl,sat.arm,f.payload f.live payload (.inr ⟨_,_,ext,vals⟩)⟩

theorem mkPackProv {c : SchedChoice} {tg : ThreadGhost} {next : Expr} {limit}
    {k ps j pv wits tag slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (edge : memory env tg.ctx (.mkPack k ps j pv wits tag slots tok vs zs cs) = some y) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit (.mkPack k ps j pv wits tag slots tok vs zs cs) := by
  obtain ⟨i,qs,ext,handles,keeps,ctx,_,ids⟩ := Completion.readyTags sch.ctx ps
  obtain ⟨pd,arm,e,u,mid,rest,⟨m,run,rfl,closed,ok,cons⟩,exec,out,log,sat,entry,own,inner,caps,
    op,image⟩ := makeEntry ctx sch.wf.verified (extendTags (a := tg.toActivation) (j := i) sch.ctx (sch.tags inv) ext) ids edge
  have move := finishMove (tag := tag) (j := j) run (Port.slotsDistinct out).1
  obtain ⟨edit,old⟩ := consumeEdit cons (by
    intro cap mem
    obtain ⟨n,get⟩ := atMember mem
    rw [List.getElem?_map] at get
    cases hit : arm.hiddenCaps[n]? <;> rw [hit] at get <;> cases get
    have pk := (armFacts ok).2.2 _ (List.mem_of_getElem? hit)
    rename_i c'
    cases c' <;> first | exact True.intro | cases pk)
  have le := packLogExt_append g.log [e]
  have f := inv.sameHeapFrame (s' := s) (g' := recordEntry g e) sch.wf.verified
    sch.ctx.index sch.ctx.valid rfl rfl rfl rfl le
  have tags := extendTags (a := tg.toActivation) (j := i) sch.ctx (sch.tags inv) ext
  have any : Tags p s (recordEntry g e) bm (resumed t next) tg.frameWorld (resumed t next) tg.ctx i := by
    refine ⟨f.capList f.live tags.1 trivial,?_⟩
    intro r v z hv get
    obtain ⟨_,hit,val,_⟩ := ctx.act.regsSat _ _ hv
    cases hit.symm.trans get
    exact f.val f.live (tags.2 _ _ _ hv get) (.inr ⟨_,val⟩)
  have tail := f.capList f.live caps trivial
  have update := installPack ctx log edit old tail.toCapListVis op closed out move image
  have after := installPackedTags ctx log edit old any (sat.mono_log le) own (extendEntry f sat entry)
    (f.capList f.live inner trivial) tail op out move image
  have sch' : Scheduled p types env ft (recordEntry g e) s c t tg next y :=
    ⟨sch.wf,sch.get,sch.ghost,sch.active,extendContext sch.ctx log,sch.frame,sch.cont,sch.verified⟩
  have inv' : Prov.ProvInv p types env s (recordEntry g e) bm msgs :=
    inv.ofSameHeap sch.wf.verified sch.ctx.index sch.ctx.valid log rfl rfl rfl rfl le
      (fun _ _ _ gh th => .inl ⟨gh,th⟩)
  suffices up : Updated p (recordEntry g e) s.heap (resumed t next) tg.toActivation
      (Port.finish m slots vs.length tag j) y (Port.withPack i g pv) tg.frameWorld by
    obtain ⟨g',ag,⟨valid,done,hit,others,st,sg,log',pools⟩,result⟩ :=
      sameResult sch' inv' (installSame sch' up move.cur (move.bound ctx)) move.cur move.same after
    exact keepResult sch (exec limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (.identical ..) (pureAccess ..) ⟨g',ag,⟨valid,done,hit,others,st,sg,packLogExt_trans le log',pools⟩,result⟩
  refine ⟨update.same,update.cur,update.acq,update.context,update.joins,update.loop,?_,
    update.realizes,update.valsClosed,update.capsClosed,update.values,update.resources,update.stack,
    ScopeStep.trans (y := tg.ctx) (j := i) ⟨fun _ _ => id,.refl _,keeps⟩ update.scope⟩
  intro d v f σ hit
  have hs := update.handles _ _ _ _ hit
  exact ⟨hs.1,hs.2.trans (handles _)⟩

end PackageTags

section ProjectionTags
open Transfer
variable {bm : Placement.ByteMap} {msgs : Placement.MsgMap}
variable {k pv j : Nat} {ps : List PoolRef} {pd : PackDecl} {arm : PackArm}
  {e : PackEntry} {h : ViewHeap} {cur eff : View} {log : PackLog}
  {vs zs slots ds : List Nat} {vals zeros : List V} {caps : List C} {deps : List Bool}
  {wits : ExistsWits} {q : NomQuant} {tid frame : Nat}

private theorem payloadAt {ts xs v z}
    (payload : Prov.PayloadProv p s g bm i cur ts xs) (get : ts[j]? = some v)
    (slot : listGet xs j = some z) : Prov.ValProv p s g bm i cur cur v z := by
  induction payload generalizing j with
  | nil | pad => cases get
  | cons hd _ ih =>
    cases j with
    | zero => cases get; cases slot; exact hd
    | succ j => exact ih get slot

theorem slotValueTag {ty z} (entry : Prov.EntryValProv p s g bm cur e)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (get : arm.valTypes[j]? = some ty) (slot : listGet e.slotVals j = some z) :
    Prov.ValProv p s g bm e.armInst cur cur (ty.mapPool e.ref) z := by
  obtain ⟨_,_,decl,sel,pl⟩ := entry.unfold
  cases sat.decl.symm.trans decl; cases sat.arm.symm.trans sel
  exact payloadAt pl (by rw [List.getElem?_map,get]; rfl) slot

namespace Phi
variable {pid inner : Nat} {pool : PoolRef} {v : View}
  {pr : PackPool} {dst : PoolRef} {us : List PackPool}
  (av : AtView p g s.heap pid v e pd arm)
  (mark : Prov.FrozenPackProv p s g bm v pid e)
  (rel : Rel i e arm ps q pool pid)

include mark av in
private theorem hiddenTag {c : CapTy PackPool} (mem : c ∈ arm.hiddenCaps) :
    ∃ x, Prov.TagCapLive p s g bm 0 0 v e.armInst (c.mapPool e.ref) x ∧
      FrozenWorld g.pools pid x ∧ WorldVisible s.heap x v := by
  obtain ⟨_,_,decl,sel,fr,wv,_,tags⟩ := mark
  cases av.sat.decl.symm.trans decl; cases av.sat.arm.symm.trans sel
  obtain ⟨_,hd,fac⟩ := tags.mem (mem_map_of_mem (CapTy.mapPool e.ref) mem)
  exact ⟨_,hd,frozenFactor fac fr,worldFactor fac wv⟩

private theorem outerPool (outer : Outer p g h pid) :
    ∃ pe sync, g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync := by
  rcases outer.live with zero|⟨pe,get,on⟩
  · exact False.elim (outer.ne zero)
  obtain ⟨_,md⟩ := outer.ro get
  exact ⟨_,_,get,on,md⟩

private theorem outerDerived {r u} (outer : Outer p g h pid) :
    Prov.PoolRwDerived p h.raw g.pools pid r u := by
  intro _ pe get _ rw
  obtain ⟨_,ro⟩ := outer.ro get
  cases ro.symm.trans rw

private theorem outerView (outer : Outer p g h pid) (v) : Prov.poolView g.pools pid v = v := by
  obtain ⟨_,_,get,_,md⟩ := outerPool outer
  rw [Prov.poolView,ite_eq_right (fun h : (pid == 0) = true => outer.ne (Nat.beq_eq.mp h)),get]
  dsimp only; rw [md]

private theorem widenByte (outer : Outer p g h pid) (dom : PoolDominates g.pools pid inner)
    {l k} (b : Prov.PoolByteIn h.raw g.pools inner l k) : Prov.PoolByteIn h.raw g.pools pid l k := by
  obtain ⟨_,_,get,on,md⟩ := outerPool outer
  refine .inr ⟨_,get,on,?_⟩
  rw [md]
  rcases b with ⟨_,st⟩|⟨pe,hit,live,bytes⟩
  · exact .inl st
  cases mode : pe.mode <;> rw [mode] at bytes
  · exact .inr ⟨_,_,dom,hit,live,.inl ⟨mode,bytes⟩⟩
  rcases bytes with st|⟨_,_,path,more⟩
  · exact .inl st
  exact .inr ⟨_,_,.trans dom path,more⟩

private theorem widenInner (outer : Outer p g h pid) (fr : FrozenWorld g.pools pid w)
    (dom : PoolDominates g.pools pid inner) {b} (old : Prov.PoolInner g.pools inner b) :
    Prov.PoolInner g.pools pid b := by
  obtain ⟨_,_,get,on,md⟩ := outerPool outer
  refine .inr ⟨_,get,on,?_⟩
  rw [md]
  have zero := frozenFactor (show Factor .empty w from ⟨_,PCM.op_unit_left _⟩) fr
  rcases old with ⟨_,rfl⟩|⟨pe,_,_,kind⟩
  · exact zero
  cases mode : pe.mode <;> rw [mode] at kind
  · subst b; exact zero
  exact widenFrozen dom kind

include av rel in
private theorem poolPtrTag {ty : ElemTy PackPool} {out z d}
    (left : (scope arm).closedPosExpr lo = true)
    (right : (scope arm).closedPosExpr hi = true)
    (em : elemMapPoolM (Ro.exact ps) ty = some out)
    (ok : Ro.pools arm pool ps pr = some dst)
    (good : GoodVal p g s.heap e.armInst v v (.ptr (ty.mapPool e.ref) (.pool (e.ref pr) d) lo hi) z)
    (tag : Prov.ValProv p s g bm e.armInst v v (.ptr (ty.mapPool e.ref) (.pool (e.ref pr) d) lo hi) z) :
    Prov.ValProv p s g bm i v v (.ptr out (.pool dst false)
      (lo.substPos (Ro.ren arm q).pos) (hi.substPos (Ro.ren arm q).pos)) z := by
  cases z <;> try exact True.intro
  obtain ⟨_,_,_,get,_⟩ := good.2
  intro n a b u key live x y res
  have src := fun alive => tag _ _ _ _ get alive ((rel.pos _ left).symm.trans x)
    ((rel.pos _ right).symm.trans y) ((exactElem (p := p) rel em).1.symm.trans res)
  rw [ite_self] at src
  rcases poolLift rel av ok get with eq | ⟨eq,dom,on,write⟩
  · cases eq.symm.trans key; exact src live
  cases eq.symm.trans key
  obtain ⟨same,_,fac,wv,rv,_,tags⟩ := src on
  have le := Prov.poolView.le (View.refl _) write
  refine ⟨same,_,widenInner av.outer av.frozen.frozen dom fac,wv,?_,outerDerived av.outer,?_⟩
  · rw [outerView av.outer]; exact rv.mono le
  rw [outerView av.outer]
  exact (tags.mono_view le (fun _ _ _ grow h => h.mono_view grow)).mapCover (fun _ _ => widenByte av.outer dom)

private theorem seenRange {r : ByteRange} {m}
    (seen : WorldVisible h w v) (rd : r.readWorld i m = some w) : RangeVisible h r v := by
  constructor
  intro k low high
  apply seen _ _ (.inl _)
  unfold ByteRange.readWorld at rd
  split at rd
  · rename_i eq; rw [Nat.beq_eq.mp eq] at low; exact False.elim (Nat.not_lt_of_ge low high)
  cases eq : i.readMode m <;> rw [eq] at rd <;> cases rd
  rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]
  exact readMode eq

include av mark rel in
private theorem cellPtrTag {ty : ElemTy PackPool} {c out z m stop}
    (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (left : (scope arm).closedPosExpr lo = true)
    (right : (scope arm).closedPosExpr stop = true)
    (em : elemMapPoolM (Ro.exact ps) ty = some out)
    (mem : CapTy.mem ty c lo stop (.read m) ∈ arm.hiddenCaps)
    (sat : ConcValSat p s.heap.raw g.pools g.log e.armInst (.ptr (ty.mapPool e.ref) (.cell c) lo hi) z) :
    Prov.ValProv p s g bm i v v (.ptr out (.pool pool false)
      (lo.substPos (Ro.ren arm q).pos) (stop.substPos (Ro.ren arm q).pos)) z := by
  cases z <;> try exact True.intro
  rename_i locId start
  obtain ⟨b,_,_,_,hb,loc,first,_⟩ := sat
  obtain ⟨_,cap,fr,vis⟩ := hiddenTag av mark mem
  intro n a d u key _ x y res
  cases rel.id.symm.trans key
  obtain ⟨_,_,get,on,md⟩ := outerPool av.outer
  have byte {w' l k} (f : FrozenWorld g.pools pid w') (rd : (w'.lookup (.slot l k)).isReadable = true) :
      Prov.PoolByteIn s.heap.raw g.pools pid l k := by
    obtain ⟨_,_,_,dom,hit,alive,_,bytes⟩ := worldRead f rd
    refine .inr ⟨_,get,on,?_⟩
    rw [md]; exact .inr ⟨_,_,dom,hit,alive,.inr bytes⟩
  have cover {w' l k} (f : FrozenWorld g.pools pid w') (h : Prov.ByteIn s.heap.raw w' l k) :
      Prov.PoolByteIn s.heap.raw g.pools pid l k := by
    rcases h with st|rd
    · refine .inr ⟨_,get,on,?_⟩
      rw [md]; exact .inl st
    exact byte f rd
  have fz {b} (f : FrozenWorld g.pools pid b) : Prov.PoolInner g.pools pid b := by
    refine .inr ⟨_,get,on,?_⟩
    rw [md]; exact f
  have ex := (rel.pos _ left).symm.trans x
  have ey := (rel.pos _ right).symm.trans y
  have et := (exactElem (p := p) rel em).1.symm.trans res
  cases cap with
  | other _ _ _ bad => cases bad
  | @memCopy _ _ _ _ _ _ range _ _ sp _ rd tags | @memOwn _ _ _ _ _ range _ _ _ sp _ tags op =>
    cases range
    rename_i locN loN hiN
    obtain ⟨cell,x',y'⟩ := byteRange_inv sp.1
    change e.armInst.evalNom .cell c = some b.loc at loc
    have eq := (blockInfo wf hb).1.symm.trans (Option.some.inj (loc.symm.trans cell))
    dsimp only at eq x' y'
    subst locN
    cases first.symm.trans ex
    cases ex.symm.trans x'; cases ey.symm.trans y'; cases et.symm.trans sp.2.1
    rw [outerView av.outer]
    first
    | exact ⟨rfl,_,fz (frozenFactor ⟨_,PCM.op_unit_left _⟩ fr),WorldVisible.empty _ _,
        seenRange vis rd,outerDerived av.outer,tags.mapCover (fun _ _ => cover fr)⟩
    | have pair := WorldVisible.factor op vis
      have seen : RangeVisible s.heap ⟨locId,start,d⟩ v := ⟨fun k low high => pair.1 _ _ (.inl (by
        rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]; rfl))⟩
      exact ⟨rfl,_,fz (frozenFactor ⟨_,(PCM.op_comm ..).trans op⟩ fr),pair.2,seen,outerDerived av.outer,
        tags.weaken_exact.mapCover (fun _ _ => cover (frozenFactor ⟨_,op⟩ fr))⟩

include av mark rel in
private theorem nestedTag {d : PackDecl} {en o out}
    (ok : Ro.owner arm pool ps d k us pv o = some out)
    (ref : LogRef g.log e.armInst k (us.map e.ref) pv en)
    (old : OwnerOk p g s.heap e.armInst v en (o.mapPool e.ref))
    (tag : OwnerTag p s g bm e.armInst v en (o.mapPool e.ref)) :
    OwnerTag p s g bm i v en out := by
  cases o with
  | ro r =>
    obtain ⟨_,run,rest⟩ := option_bind_some ok
    obtain ⟨_,_,eq⟩ := option_bind_some rest; cases eq
    obtain ⟨j,get,_⟩ := old
    intro n key live
    rcases poolLift rel av run get with hit|⟨hit,dom,on,_⟩
    · cases hit.symm.trans key; exact tag _ get live
    cases hit.symm.trans key
    obtain ⟨_,_,decl,sel,fr,rest⟩ := tag _ get on
    exact ⟨_,_,decl,sel,widenFrozen dom fr,rest⟩
  | own =>
    cases cp : d.isCopy with
    | true => rw [Ro.owner,ite_eq_left cp] at ok; cases ok; exact tag
    | false =>
      obtain ⟨rfl,_,mem⟩ := Ro.linear_owner ok cp
      obtain ⟨_,cap,fr,vis⟩ := hiddenTag av mark mem
      cases cap with
      | other _ _ _ bad => cases bad
      | pack other sat _ cs _ entry =>
        cases sameEntry ref other rfl
        intro n key _
        cases rel.id.symm.trans key
        exact ⟨_,_,sat.decl,sat.arm,fr,vis,entry,cs⟩

private theorem fromOwner {i : Inst} {en o j z} {d : Bool}
    (ref : LogRef g.log i k ps pv en) (tag : OwnerTag p s g bm i (if d then eff else cur) en o) :
    Prov.ValProv p s g bm i cur eff (.packSlot k ps pv j d o) z := by
  obtain ⟨_,id,get,_⟩ := ref
  cases o with
  | own =>
    intro _ _ key hit
    cases id.symm.trans key; cases get.symm.trans hit
    exact tag
  | ro =>
    intro _ _ _ hp live key hit
    cases id.symm.trans key; cases get.symm.trans hit
    exact tag _ hp live

private theorem ptrDep {ty pr l h z} {d : Bool} (view : v = if d then eff else cur)
    (tag : Prov.ValProv p s g bm i v v (.ptr ty (.pool pr false) l h) z) :
    Prov.ValProv p s g bm i cur eff (.ptr ty (.pool pr d) l h) z := by
  subst v
  cases z <;> exact tag


include av mark rel in
theorem projectTag {ty z out} (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (ok : validArm env pd arm = true)
    (atTy : arm.valTypes[j]? = some ty) (slot : listGet e.slotVals j = some z)
    (run : Ro.value env pool ps arm q deps (ty,j) = some out)
    (view : v = if (listGet deps j).getD false then eff else cur) :
    Prov.ValProv p s g bm i cur eff out z := by
  have good := entryValue (g := g) av.frozen.owned av.sat ((listGet_eq ..).trans atTy) slot
  have entry : Prov.EntryValProv p s g bm v e := by
    obtain ⟨_,_,_,_,_,_,tag,_⟩ := mark; exact tag
  have tag := slotValueTag entry av.sat atTy slot
  obtain ⟨nd,cl⟩ := (armClosed ok).1 ty (List.mem_append_left _ (List.mem_of_getElem? atTy))
  cases ty
  case ptr ty owner l u =>
    obtain ⟨_,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    cases owner with
    | cell c =>
      obtain ⟨_,stop,out,m,mem,_,em,rfl⟩ := Ro.cell_ptr run
      have cc := ((armClosed ok).2 _ mem).2
      have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cc).1).2).2).2
      exact ptrDep view (cellPtrTag (hi := u) av mark rel wf left last em mem good.1)
    | pool pr d =>
      change d = false at nd; subst d
      obtain ⟨out,dst,em,map,rfl⟩ := Ro.pool_ptr run
      rw [Bool.false_or]
      exact ptrDep view (poolPtrTag av rel left right em map good tag)
  case packSlot k us pv idx d o =>
    change d = false at nd; subst d
    obtain ⟨_,_,dst,_,args,own,rfl⟩ := Ro.pack_slot run
    obtain ⟨en,ref,get,old⟩ := good.2
    have pk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1
    have r := newRef (g := g) rel pk args ref.toLogRef
    have ownerTag : OwnerTag p s g bm e.armInst v en (o.mapPool e.ref) := by
      obtain ⟨idx,key,get,_⟩ := ref.toLogRef
      cases o with
      | own => exact tag idx en key get
      | ro => exact fun _ hp live => tag _ idx en hp live key get
    have result := nestedTag av mark rel own ref.toLogRef old ownerTag
    rw [view] at result
    rw [Bool.false_or]
    exact fromOwner r result
  case packTag k us pv o =>
    obtain ⟨_,_,dst,_,args,own,rfl⟩ := Ro.pack_tag run
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have eq := (Bool.not_eq_true' _).mp (guarded gd)
    rw [eq] at view
    subst v
    obtain ⟨sat,vis⟩ := good
    cases z <;> try contradiction
    obtain ⟨en,ref,get,old⟩ := vis
    have pk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1
    have r := newRef (g := g) rel pk args ref.toLogRef
    obtain ⟨idx,key,hit,_⟩ := ref.toLogRef
    have ownerTag : OwnerTag p s g bm e.armInst cur en (o.mapPool e.ref) := by
      cases o with
      | own => exact tag idx en key hit
      | ro => exact fun _ hp live => tag _ idx en hp live key hit
    have result := nestedTag av mark rel own ref.toLogRef old ownerTag
    obtain ⟨_,id,look,_⟩ := r
    cases dst with
    | own =>
      intro _ _ key hit
      cases id.symm.trans key; cases look.symm.trans hit; exact result
    | ro =>
      intro _ _ _ hp live key hit
      cases id.symm.trans key; cases look.symm.trans hit; exact result _ hp live
  case closure pr sid idx extras =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,hp,run⟩ := option_bind_some run
    obtain ⟨_,ms,eq⟩ := option_bind_some run
    cases eq
    rw [(Bool.not_eq_true' _).mp (guarded gd)] at view
    subst v
    apply closureTag (xs := extras.map fun x => (e.ref x.1,x.2)) (exactId rel hp)
    · intro r j mem
      obtain ⟨⟨u,n⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      obtain ⟨_,atU⟩ := atMember m
      obtain ⟨_,atR,get⟩ := (mapM_inv ms).2 _ _ atU
      obtain ⟨_,hit,eq⟩ := option_bind_some get; cases eq
      exact ⟨_,List.mem_of_getElem? atR,exactId rel hit⟩
    cases z <;> exact tag
  all_goals cases run <;> cases z <;> exact True.intro

end Phi

namespace Opening
variable {owner : PackOwner PoolRef} {tok : Option Nat}

theorem slotCheck
    (run : packIn x pd k ps pv none slots tok = some (deps,owner,y)) :
    slotDeps x k ps pv slots owner = some deps ∧ afterSlots x pd k ps pv tok owner deps = some (deps,owner,y) := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have norm : ∃ o, (slots = [] → tok ≠ none ∧ o = .own) ∧
      (slotDeps x k ps pv slots o >>= afterSlots x pd k ps pv tok o) =
        some (deps,owner,y) := by
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some c =>
        dsimp only at run
        cases hc : x.cap c <;> rw [hc] at run <;> try cases run
        rename_i cap
        cases cap <;> try cases run
        exact ⟨.own,fun _ => ⟨(by intro h; cases h),rfl⟩,run⟩
    | cons r rs =>
      dsimp only at run
      cases hr : x.val r <;> rw [hr] at run <;> try cases run
      rename_i val
      cases val <;> try cases run
      rename_i _ _ _ _ _ o
      refine ⟨o,(fun eq => nomatch eq),?_⟩
      cases o with
      | own => exact run
      | ro => cases tok <;> exact run
  obtain ⟨o,source,norm⟩ := norm
  obtain ⟨ds,map,use⟩ := option_bind_some norm
  cases o with
  | own =>
    obtain ⟨_,_,step⟩ := option_bind_some use
    obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact ⟨map,use⟩
  | ro =>
    obtain ⟨_,_,step⟩ := option_bind_some use
    cases tok <;> try cases step
    obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact ⟨map,use⟩

theorem slotInput {rest z}
    (input : Input p g s t a pd arm k ps pv slots deps owner x e rest)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (map : slotDeps a.ctx k ps pv slots owner = some deps)
    (atR : slots[j]? = some r) (hr : t.regs.find? r = some z) :
    OwnerTag p s g bm a.inst (atView t deps j r) e owner := by
  unfold slotDeps at map
  obtain ⟨_,atD,step⟩ := (mapM_inv map).2 _ _ (zipAt atR)
  obtain ⟨v,get,step⟩ := option_bind_some step
  obtain ⟨_,test,eq⟩ := option_bind_some step; cases eq
  have same := of_decide_eq_true (guarded test)
  have mark := tags.2 _ _ _ get hr
  generalize v.isDep = d at same atD
  rw [same] at mark
  obtain ⟨idx,id,hit,_⟩ := input.ref
  rw [atView,listGet_eq,atD]
  cases owner with
  | own => exact mark idx e id hit
  | ro => exact fun _ hp live => mark _ idx e hp live id hit

theorem depTag {dep v z out} (le : cur.le eff)
    (run : depVal dep v = some out)
    (old : Prov.ValProv p s g bm i (if dep then eff else cur) (if dep then eff else cur) v z) :
    Prov.ValProv p s g bm i cur eff out z := by
  cases dep
  · rw [depFalse] at run; cases run
    exact Prov.ValProv.mono_view old (View.refl _) le
  cases v
  case ptr _ owner _ _ =>
    cases owner <;> cases run <;> cases z <;> first | exact True.intro | cases ‹Bool› <;> exact old
  case packSlot =>
    cases run
    cases ‹Bool› <;> cases ‹PackOwner PoolRef› <;> exact old
  all_goals cases run <;> cases z <;> exact True.intro

def Marks (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (a : Activation) (x : Ctx) (slots : List Nat) (i : Inst)
    (vals zeros : List V) (caps : List C) :=
  (∀ (j : Nat) r ty z, slots[j]? = some r → vals[j]? = some ty → t.regs.find? r = some z →
    Prov.ValProv p s g bm i t.curView (t.effView r) ty z) ∧
  (∀ z ∈ zeros, z.isZeroSlot = true) ∧
  ∃ b rest, Prov.TagCapListLive p s g bm t.tid t.frameId t.curView i caps b ∧
    Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) rest ∧
    PCM.op b rest = some a.frameWorld

private theorem ownMarks {rest}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (count : arm.valTypes.length = pd.slotCount) (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps .own x e rest)
    (src : packIn a.ctx pd k ps pv none slots tok = some (deps,.own,x))
    (fr : Fresh a.ctx.names q) (ren : rename arm.existsQuant q = some wits)
    (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    Marks p s g bm t a x slots (enter a.inst e arm q) vals zeros caps := by
  obtain ⟨map,use⟩ := slotCheck src
  have inv := armInv run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  have rel := agree fr ren input.arity input.closed ids
  have len := count.trans input.count.symm
  refine ⟨?_,?_,?_⟩
  · intro j r ty z atR atT hr
    obtain ⟨_,en,hit,ref,slot,_⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hr.symm.trans hit
    have lt : j < arm.valTypes.length := by
      rw [len]; exact (List.getElem?_eq_some_iff.mp atR).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,test⟩ := inv.value j _ gv
    cases get.symm.trans atT
    have entry : Prov.EntryValProv p s g bm (atView t deps j r) e := slotInput input tags map atR hr
    have tag := slotValueTag entry input.sat gv slot
    have cl := ((armClosed ok).1 _ (List.mem_append_left _ (List.mem_of_getElem? gv))).2
    rw [← storedVal] at tag
    have post := rel.tagVal cl tag
    rw [callerVal] at post
    exact depTag (View.le_join_left _ _) test post
  · intro z mem
    rw [inv.zero] at mem
    obtain ⟨v,m,rfl⟩ := mem_map_elim mem
    rw [← callerVal a.inst ps wits v]
    have zero := (armFacts ok).2.1 v m
    cases v <;> first | rfl | cases zero
  rw [inv.capList ok (enter a.inst e arm q)]
  obtain ⟨_,test,step⟩ := option_bind_some use
  obtain ⟨_,step,eq⟩ := option_bind_some step; cases eq
  cases tok with
  | none =>
    cases step
    have cp : pd.isCopy = true := by
      cases cp : pd.isCopy <;> rw [cp] at test <;> first | rfl | cases test
    have empty := List.isEmpty_iff.mp (allTrue.mp cp arm (List.mem_of_getElem? ((listGet_eq ..).symm.trans input.sat.arm)))
    rw [empty]
    exact ⟨_,_,.nil,tags.1,PCM.op_unit_left _⟩
  | some d =>
    obtain ⟨_,use,eq⟩ := option_bind_some step; cases eq
    obtain ⟨_,_,cap,tail,op⟩ := extractTag (Ctx.useC_iff.mp use) tags.1
    cases cap with
    | other _ _ _ bad => cases bad
    | pack ref sat _ inner =>
      cases Phi.sameEntry input.ref ref rfl
      cases input.sat.decl.symm.trans sat.decl
      cases input.sat.arm.symm.trans sat.arm
      refine ⟨_,_,rel.tagList rfl (armClosed ok).2 ?_,tail,op⟩
      rw [storedCaps]; exact inner

theorem roZeros {xs : List (ValTy PackPool)} {acc}
    (run : List.foldlM (fun acc t => Ro.witness arm q t acc) acc xs = some zeros)
    (old : ∀ z ∈ acc, ValTy.isZeroSlot z = true) : ∀ z ∈ zeros, z.isZeroSlot = true := by
  induction xs generalizing acc with
  | nil => cases run; exact old
  | cons t xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,get,tail⟩ := option_bind_some run
    apply ih tail
    cases t <;> try cases get
    case align =>
      rw [Ro.witness] at get
      split at get <;> cases get
      exact old
    all_goals
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      exact old _ m

private theorem roMarks {rest pool}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (count : arm.valTypes.length = pd.slotCount) (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps (.ro pool) x e rest)
    (src : packIn a.ctx pd k ps pv none slots tok = some (deps,.ro pool,x))
    (fr : Fresh a.ctx.names q)
    (run : roArmTypes env pool ps arm q deps = some (vals,zeros,caps)) :
    Marks p s g bm t a x slots (enter a.inst e arm q) vals zeros caps := by
  obtain ⟨map,use⟩ := slotCheck src
  have proj := roArmTypes_sound run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  obtain ⟨_,_,pid,hp,outer⟩ := input.transfer
  have st := stable fr a.inst e arm
  have rel : Phi.Rel (enter a.inst e arm q) e arm ps q pool pid := by
    refine ⟨?_,(args st input.closed).trans ids,fun _ => pos fr proj.positions.symm,
      fun _ => pack fr proj.packs.symm⟩
    rw [Inst.poolId,st.evalPoolRef input.transfer.2.1]; exact hp
  refine ⟨?_,roZeros proj.witnesses (fun _ m => nomatch m),?_⟩
  · intro j r ty z atR atT hr
    have lt : j < arm.valTypes.length := by
      rw [count,← input.count]; exact (List.getElem?_eq_some_iff.mp atR).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,step⟩ := proj.atIndex gv
    cases get.symm.trans atT
    obtain ⟨_,en,hit,ref,slot,_,key,frozen⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hr.symm.trans hit
    cases hp.symm.trans key
    exact Phi.projectTag ⟨outer,frozen outer.live,input.sat⟩
      (slotInput input tags map atR hr pid hp outer.live) rel wf ok gv slot step rfl
  rw [proj.caps]
  obtain ⟨_,_,step⟩ := option_bind_some use
  cases tok <;> try cases step
  obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq
  exact ⟨_,_,.nil,tags.1,PCM.op_unit_left _⟩

private theorem taggedOpen {cs tok}
    (ctx : Context p types env ft g s t a w) (verified : verifyProg p = .ok ())
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ∃ pd arm deps owner mid vals zeros caps e rest u,
      (∀ limit choice, Conc.memory p ft limit choice s t (.openPack k ps pv q slots tok vs zs cs) =
        some (s,u,.pure)) ∧
      validArm env pd arm = true ∧ projectArm env arm ps q deps owner = some (vals,zeros,caps) ∧
      t.unpack slots vs zs = some u ∧
      Input p g s t a pd arm k ps pv slots deps owner mid e rest ∧
      binds mid q vs zs cs (vals,zeros,caps) = some y ∧
      Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest ∧
      Marks p s g bm t a mid slots (enter a.inst e arm q) vals zeros caps ∧
      u.curView = t.curView ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u vs vals ∧
      Port.Ports p g s.heap (enter a.inst e arm q) u zs zeros := by
  obtain ⟨pd,arm,deps,owner,mid,vals,zeros,caps,get,unit,arms,inp,proj,bind⟩ := openInv edge
  obtain ⟨shape,all⟩ := Static.pack_valid ctx.index (checkedPacks ctx.index verified) get
  have ok := all arm (by rw [arms]; exact .head _)
  rw [packShape,unit,arms] at shape
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp shape).1
  have decl := (index_packs ctx.index k).symm.trans get
  obtain ⟨e,rest,inps⟩ := input ctx decl arms inp
  obtain ⟨_,fresh,step⟩ := option_bind_some bind
  obtain ⟨_,bindVs,_⟩ := option_bind_some step
  have fr := Opening.fresh fresh
  rw [inps.names] at fr
  have out : Output p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
    cases owner with
    | own =>
      obtain ⟨_,ren,run⟩ := option_bind_some proj
      exact ownOut count ok inps fr ren run
    | ro => exact roOut ctx.heap.consistent.geometry count ok inps fr proj
  have marks : Marks p s g bm t a mid slots (enter a.inst e arm q) vals zeros caps := by
    cases owner with
    | own =>
      obtain ⟨_,ren,run⟩ := option_bind_some proj
      exact ownMarks tags count ok inps inp fr ren run
    | ro => exact roMarks tags ctx.heap.consistent.geometry count ok inps inp fr proj
  have len := (Ctx.bindVs_inv bindVs).1.trans out.count
  obtain ⟨m,move⟩ := movesExist (t := t) len (by
    intro r mem
    obtain ⟨_,atR⟩ := atMember mem
    obtain ⟨z,_,get,_⟩ := inps.args _ _ atR
    exact ⟨z,get⟩)
  let u := zs.foldl (fun u z => u.set z .zeroSlot) m
  have unpack : t.unpack slots vs zs = some u := by
    rw [ThreadState.unpack,len,List.take_length]
    apply via move; rfl
  refine ⟨pd,arm,deps,owner,mid,vals,zeros,caps,e,rest,u,?_,ok,proj,unpack,inps,bind,out,marks,
    Port.unpackImage unpack bind out⟩
  intro limit choice
  rw [Conc.memory]; apply via unpack; rfl

private def PortTags (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (i : Inst) (t : ThreadState) (ds : List Nat) (ts : List V) :=
  ∀ (j : Nat) d ty z, ds[j]? = some d → ts[j]? = some ty → t.regs.find? d = some z →
    Prov.ValProv p s g bm i t.curView (t.effView d) ty z

open Port in
private theorem unpackTags {cs rest}
    (unpack : t.unpack slots vs zs = some u)
    (bind : binds x q vs zs cs (vals,zeros,caps) = some y)
    (out : Output p g s t a slots i vals zeros caps rest)
    (marks : Marks p s g bm t a x slots i vals zeros caps) :
    PortTags p s g bm i u vs vals ∧ PortTags p s g bm i u zs zeros := by
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨_,first,bind⟩ := option_bind_some bind
  obtain ⟨_,last,_⟩ := option_bind_some bind
  have size := (Ctx.bindVs_inv first).1.trans out.count
  rw [ThreadState.unpack,size,List.take_length] at unpack
  obtain ⟨m,move,eq⟩ := option_bind_some unpack; cases eq
  have left := bound first
  have right := bound last
  obtain ⟨same,put⟩ := Port.moved move left.unique
  obtain ⟨cur,set,kept⟩ := Port.filled m zs .zeroSlot
  constructor
  · intro j d ty z atD atT hit
    have lt : j < slots.length := by
      rw [← size]; exact (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
    have atR := List.getElem?_eq_getElem lt
    obtain ⟨reg,view⟩ := put _ _ _ atD atR
    obtain ⟨rd,eff⟩ := kept d (fun m => Nat.not_lt_of_ge (right.bounds _ m).1
      (left.bounds _ (List.mem_of_getElem? atD)).2)
    rw [cur,same,eff,view]
    exact marks.1 _ _ _ _ atR atT ((rd.trans reg).symm.trans hit)
  intro j d ty z _ atT _
  have zero := marks.2.1 ty (List.mem_of_getElem? atT)
  cases ty <;> first | exact True.intro | cases zero

private theorem bindTaggedPorts {fw Γ} {j : Inst} (tags : Tags p s g bm t fw u x i)
    (bind : x.bindVs ds vals = some y)
    (cl : ∀ v ∈ vals, v.closedIn Γ = true)
    (ports : Port.Ports p g s.heap j u ds vals)
    (marked : PortTags p s g bm j u ds vals) (ext : Ext Γ j i) :
    Tags p s g bm t fw u y i := by
  have size := (Ctx.bindVs_inv bind).1
  induction ds generalizing vals x with
  | nil =>
    cases vals <;> try cases size
    cases bind; exact tags
  | cons d ds ih =>
    cases vals with
    | nil => cases size
    | cons v vs =>
      obtain ⟨_,_,run⟩ := option_bind_some bind
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,step,tail⟩ := option_bind_some run
      have more : z.bindVs ds vs = some y := by
        rw [Ctx.bindVs,Nat.succ.inj size,nat_beq_self]; exact tail
      obtain ⟨val,get,good⟩ := ports 0 d v rfl rfl
      have valid := cl v (.head _)
      have newer := ext.tagValue valid good (marked 0 d v val rfl rfl get)
      exact ih (SoundnessEffect.Tags.bind tags step get newer) more (fun _ m => cl _ (.tail _ m))
        (fun k => ports (k+1)) (fun k => marked (k+1)) (Nat.succ.inj size)

private theorem bindTaggedResources {fw rest inner cs}
    (wf : CtxWf x) (tags : Tags p s g bm t rest u x i)
    (bind : x.bindCs ds cs = some y)
    (res : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView i cs inner)
    (sum : PCM.op inner rest = some fw) : Tags p s g bm t fw u y i := by
  obtain ⟨_,gd,run⟩ := option_bind_some bind
  have size := Nat.beq_eq.mp (guarded gd)
  clear bind gd
  induction ds generalizing cs x rest inner with
  | nil =>
    cases cs <;> try cases size
    cases res; cases run
    cases (PCM.op_unit_left rest).symm.trans sum
    exact tags
  | cons d ds ih =>
    cases cs with
    | nil => cases size
    | cons c cs =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,step,tail⟩ := option_bind_some run
      cases res with
      | cons hd tl op =>
        obtain ⟨w,j,k⟩ := PCM.op_assoc_swap ((PCM.op_comm ..).trans op) ((PCM.op_comm ..).trans sum)
        refine ih (Ctx.bindC_wf wf step) ⟨?_,?_⟩ tl k tail (Nat.succ.inj size)
        · rw [Ctx.bindC_liveCaps step wf.floor,List.map_cons]
          exact .cons hd tags.1 ((PCM.op_comm ..).trans j)
        unfold Ctx.val; rw [(Ctx.bindC_inv step).2.2.1]; exact tags.2

end Opening

open Opening in
theorem openPackProv {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit k ps pv q slots tok vs zs cs}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (edge : memory env tg.ctx (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit (.openPack k ps pv q slots tok vs zs cs) := by
  obtain ⟨pd,arm,deps,owner,mid,vals,zeros,caps,e,rest,u,run,ok,proj,unpack,inp,bind,out,marks,cur,
    vsOk,zsOk⟩ := taggedOpen sch.ctx sch.wf.verified (sch.tags inv) edge
  obtain ⟨valTags,zeroTags⟩ := unpackTags unpack bind out marks
  obtain ⟨inner,remain,res,tail,sum⟩ := marks.2.2
  obtain ⟨x,fr,bind⟩ := option_bind_some bind
  obtain ⟨x',first,bind⟩ := option_bind_some bind
  obtain ⟨x'',last,add⟩ := option_bind_some bind
  have closed := projected ok inp fr proj
  have edit : EditOk tg.ctx mid ∧ ∀ j cap, mid.cap j = some cap → tg.ctx.cap j = some cap := by
    rcases inp.spent with same | ⟨_,tk⟩
    · subst mid; exact ⟨⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩,fun _ _ => id⟩
    exact ⟨EditOk.take tk trivial,fun _ _ => takeOld tk⟩
  have start := beginRead sch.ctx edit.1
    (fun _ _ get => sch.ctx.act.capsClosed _ _ (edit.2 _ _ get)) tail.toCapListVis
  obtain ⟨j,prior,opened,real,handles⟩ := complete out.stable x.names sch.ctx.act.realizes
  rw [← inp.names] at prior
  have base := introduce (s := s) start fr prior real handles
  have startTags : Tags p s g bm (resumed t next) remain (resumed t next) x j := by
    obtain ⟨_,_,eq⟩ := Ctx.fresh_inv fr
    rw [eq]
    refine ⟨prior.tagList (capsClosed (fun _ _ m => start.capsClosed _ _ (Ctx.mem_liveCaps.mp m))) tail,?_⟩
    intro r v z hv get
    change mid.val r = some v at hv
    obtain ⟨_,hit,good⟩ := start.values _ _ hv
    cases hit.symm.trans get
    apply prior.tagValue (start.valsClosed _ _ hv) good
    unfold Ctx.val at hv; rw [edit.1.vs] at hv
    exact (sch.tags inv).2 _ _ _ hv get
  have move : Moved (resumed t next) u (vs ++ zs) := by
    have size := (Ctx.bindVs_inv first).1.trans out.count
    rw [ThreadState.unpack,size,List.take_length] at unpack
    obtain ⟨m,move,eq⟩ := option_bind_some unpack; cases eq
    exact (Transfer.moved move (Port.bound first).unique).thenMove (Transfer.filled m zs .zeroSlot)
      (fun _ m => List.mem_append.mpr (.inl m)) (fun _ m => List.mem_append.mpr (.inr m))
  have left := Port.bound first
  have right := Port.bound last
  have fresh : ∀ d ∈ vs ++ zs, x.vs.size ≤ d := by
    intro d mem
    rcases List.mem_append.mp mem with l | r
    · exact (left.bounds _ l).1
    exact Nat.le_trans (by rw [(Ctx.bindVs_inv first).2.1]; exact Nat.le_add_right ..) (right.bounds _ r).1
  have moved := move.localStep base fresh
  have ta := bindTaggedPorts (moveTags move startTags fresh) first closed.values vsOk valTags opened
  have tb := bindTaggedPorts ta last closed.witnesses zsOk zeroTags opened
  obtain ⟨a,names,_⟩ := bindPorts (s := s) moved first closed.values rfl vsOk opened
  obtain ⟨b,names,_⟩ := bindPorts (s := s) a last closed.witnesses names zsOk opened
  have marked := opened.tagList (fun _ m => (closed.capsOk _ m).1) res
  have tags := bindTaggedResources b.context tb add marked sum
  have caps' := marked.toCapListVis
  rw [← cur] at caps'
  have step := bindResources (finishRead edit.1 b) add (by rw [names]; exact closed.capsOk) caps' sum
  exact keepResult sch (run limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
    (.identical ..) (pureAccess ..)
    (sameResult sch inv (installSame sch step cur (move.bound sch.ctx)) cur move.same tags)

end ProjectionTags

section ReleaseTags
open Transfer ReleaseFrame
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l : Nat}
  {h : ViewHeap} {b : AllocBlock} {stack : Bool} {fw : WorldPerm} {op : MemOp}
  {stk : List (Loc × Nat)} {used : Nat} {bm : Placement.ByteMap} {msgs : Placement.MsgMap}

private theorem freeCellCoreTags {base mem} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.freeCell r base mem) = some y) :
    ∃ l b h rest mid, (∀ limit choice, Conc.memory p ft limit choice s t (.freeCell r base mem) =
        some ({s with heap := h},t,.free l false)) ∧
      Released p.wordWidth s.heap l b false h ∧ CtxWf y ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.basePerm l) mid = some a.frameWorld := by
  obtain ⟨⟨cap,x⟩,take,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  obtain ⟨_,gd,use⟩ := option_bind_some run
  have ptr := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
  rw [takeVal take] at ptr
  have taken := Ctx.useC_iff.mp use
  obtain ⟨_,mid,baseVis,more,prod⟩ := extractTag take tags.1
  obtain ⟨_,rest,memVis,tail,join⟩ := extractTag taken more
  cases baseVis with
  | other den sat _ _ =>
    obtain ⟨⟨l,start,stop⟩,b,range,get,live,dyn,kind,pos,low,high⟩ := sat
    dsimp only at low high get; subst start stop
    have read := cellPtr ctx ptr range
    obtain ⟨h,rel⟩ := releaseBlock ctx.heap.consistent get pos live dyn kind
    rw [denoteFlatCap,(byteRange_inv range).1] at den
    cases den
    rw [uninitWorld pos range memVis.toCapVis] at join
    refine ⟨l,b,h,rest,mid,?_,rel,Ctx.take_wf (Ctx.take_wf ctx.act.context take) taken,tail,join,prod⟩
    intro limit choice
    rw [Conc.memory,Conc.free]
    apply via read
    apply via get
    rw [dyn,kind]
    apply via (rfl : (guard (true = true) : Option Unit) = some ())
    apply via rel.freed
    rfl


private theorem popStackCoreTags {top frame mem j} (ctx : Context p types env ft g s t a w)
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (edge : memory env a.ctx (.popStack r top frame mem j) = some y) :
    ∃ l b h n stk rest mid pre, t.hwStack = (l,n)::stk ∧
      (∀ limit choice, Conc.memory p ft limit choice s t (.popStack r top frame mem j) =
        some ({s with heap := h},{t with hwStack := stk,stackUsed := t.stackUsed-n},.free l true)) ∧
      Released p.wordWidth s.heap l b true h ∧ CtxWf y ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) rest ∧
      PCM.op (slotRange l 0 b.size .uninit) rest = some mid ∧
      PCM.op (.stackFramePerm l) mid = some a.frameWorld ∧ y.cap j = some (.stackTop stk.length pre) := by
  obtain ⟨⟨cap,x⟩,take,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  rename_i c lo hi depth n al prev next
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have ptr := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded gd)).1
  rw [takeVal take] at ptr
  obtain ⟨z,ht,run⟩ := option_bind_some run
  obtain ⟨z',hm,bind⟩ := option_bind_some run
  have tt := Ctx.useC_iff.mp ht
  have tm := Ctx.useC_iff.mp hm
  have len := ctx.act.stack.1 _ _ _ (takeOld take (Ctx.take_inv tt).1)
  obtain ⟨k,cell,last⟩ := ctx.act.stack.2.1 _ _ _ _ _ _ _ _ _ (Ctx.take_inv take).1
  obtain ⟨stk,stack,dep⟩ := lastFrame len last
  obtain ⟨_,mid,fv,more,prod⟩ := extractTag take tags.1
  obtain ⟨_,_,tv,more,tprod⟩ := extractTag tt more
  obtain ⟨_,_,mv,tail,mprod⟩ := extractTag tm more
  cases fv with
  | other den sat _ _ =>
    obtain ⟨⟨l,start,stop⟩,b,range,live,get,kind,pos,low,high⟩ := sat
    dsimp only at low high get; subst start stop
    have read := cellPtr ctx ptr range
    cases Option.some.inj (cell.symm.trans (byteRange_inv range).1)
    obtain ⟨b',hb,alive,_⟩ := live
    rw [get] at hb; cases hb
    have dyn : b.isStatic = false := by
      cases st : b.isStatic
      · rfl
      have bad := ((blockInfo ctx.heap.heap.geometry get).2.2.2 st).2
      cases bad.symm.trans kind
    obtain ⟨h,rel⟩ := releaseBlock ctx.heap.consistent get pos (alive pos) dyn kind
    rw [denoteFlatCap,cell] at den; cases den
    rw [uninitWorld pos range mv.toCapVis] at mprod
    obtain ⟨rest,tjoin,mjoin⟩ := PCM.op_assoc_swap mprod tprod
    have wf := Ctx.take_wf (Ctx.take_wf (Ctx.take_wf ctx.act.context take) tt) tm
    refine ⟨_,b,h,n,stk,rest,mid,prev,stack,?_,rel,Ctx.bindC_wf wf bind,?_,mjoin,prod,?_⟩
    · intro limit choice
      rw [Conc.memory,Conc.free]
      apply via read
      apply via get
      rw [dyn,kind]
      apply via (rfl : (guard (true = true) : Option Unit) = some ())
      apply via rel.freed
      dsimp only [Bool.not_true,Bool.false_eq_true,ite_false]
      rw [stack]
      dsimp only
      rw [show (l == l) = true from Nat.beq_eq.mpr rfl]; rfl
    · rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
      cases tv with
      | other tok _ _ _ => exact .cons (.other tok trivial trivial trivial) tail tjoin
    · rw [← dep]; exact Ctx.bindC_cap_same bind wf.floor

private theorem releaseProv (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},adjusted t next stk used,.free l stack))
    (free : Released p.wordWidth s.heap l b stack h)
    (e : Expand l b.size stack fw tg.frameWorld)
    (caps : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView tg.inst (y.liveCaps.map Prod.snd) fw)
    (vs : y.vs = tg.ctx.vs)
    (post : Frame p g s.heap h l → Avoid l fw →
      Updated p g h (adjusted t next stk used) tg.toActivation (adjusted t next stk used) y tg.inst fw)
    (usage : ∀ tail, t.stackUsed = hwStackBytes t.hwStack + tail → used = hwStackBytes stk + tail) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit op := by
  obtain ⟨fr,g',ag,out,log,pools,atoms,ctx,inst,world,saved⟩ := releaseInstalled sch free e post usage
  let s' := install s h c.tid (adjusted t next stk used)
  have valid : ConcGhost.Valid p types s' env g' := out.1
  have own : Prov.RetainsOwned p s s' g g' := by
    unfold Prov.RetainsOwned; rw [pools,atoms,log]
    exact fun _ _ z => fr.owned z
  have vis : Prov.RetainsVisible p s s' g g' := by
    unfold Prov.RetainsVisible; rw [pools,atoms,log]
    exact fun _ _ _ _ z => fr.visible z
  have kept : Prov.RetainsCaps p s s' g g' (fun w => Factor w g'.globalWorld) := by
    have pool : Factor g.poolWorld g'.globalWorld := by
      have eq := valid.separated.pools
      rw [pools,sch.ctx.valid.separated.pools] at eq
      rw [Option.some.inj eq]
      exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩
    obtain ⟨_,slots,root⟩ := out.2.2.2.2.2.1
    obtain ⟨_,foot,total⟩ := PCM.op_assoc_left slots root
    have safe := complement free sch.ctx.valid pool total ⟨_,(PCM.op_comm ..).trans foot⟩ ⟨_,foot⟩
    intro w sub tid frame v i cs old
    unfold Prov.Decoding.Resources
    rw [pools,atoms,log]
    exact fr.caps old (safe.factor sub)
  have f := inv.freeFrame sch.wf.verified sch.ctx.index sch.ctx.valid valid free.freed free.block
    free.dynamic pools atoms log own kept vis
  have tags : Tags p s g bm (resumed t next) fw (adjusted t next stk used) y tg.inst := by
    refine ⟨caps,?_⟩
    unfold Ctx.val; rw [vs]; exact (sch.tags inv).2
  obtain ⟨_,slots,root⟩ := e
  have held : Factor (slotRange l 0 b.size .uninit) tg.frameWorld :=
    Factor.trans ⟨_,slots⟩ ⟨_,(PCM.op_comm ..).trans root⟩
  have result := inv.ofFree sch.wf.verified sch.ctx.index sch.ctx.valid valid free.freed free.block
    free.alive free.dynamic (held.trans (frameFactor sch)) pools atoms log own kept vis
    (Installed.preserve sch inv out f log ctx inst world saved rfl rfl rfl tags)
  have raw : s.heap.raw.freeBlock l = some h.raw := ViewHeap.projectRawHeap_freeBlock free.freed
  have same : h.msgs = s.heap.msgs := by rw [free.same]
  refine ⟨_,_,_,_,run,out.ghost sch (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
    (shrinkFlow ..) (releaseAccess sch free ⟨_,slots,root⟩) ?_,
    fun _ => ⟨.keep,result,.free rfl raw same⟩⟩
  intro g' ext
  refine ⟨?_,Nat.le_refl _,ext,free.consistent.ordered,.inr (.inr (.inl ⟨l,stack,rfl,raw,same⟩))⟩
  change s.heap.raw.nextLoc ≤ h.raw.nextLoc
  rw [RawHeap.freeBlock,free.block] at raw
  dsimp only at raw
  rw [ite_eq_left ⟨free.alive,free.dynamic⟩] at raw
  rw [← Option.some.inj raw]
  exact Nat.le_refl _

theorem freeStepProv {base mem} (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (edge : memory env tg.ctx (.freeCell r base mem) = some y) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit (.freeCell r base mem) := by
  obtain ⟨l,b,h,rest,mid,exec,free,wf,res,slots,root⟩ := freeCellCoreTags sch.ctx (sch.tags inv) edge
  obtain ⟨⟨cap,x⟩,tk,run⟩ := option_bind_some edge
  cases cap <;> try contradiction
  obtain ⟨_,_,use⟩ := option_bind_some run
  have tm := Ctx.useC_iff.mp use
  have edit := (EditOk.take tk trivial).trans (EditOk.take tm trivial)
  refine releaseProv (stk := t.hwStack) (used := t.stackUsed) sch inv (exec limit c) free
    (fw := rest) ⟨mid,slots,root⟩ res edit.vs ?_ (fun _ => id)
  intro f avoid
  exact consumed sch f avoid wf res.toCapListVis edit.names edit.joins edit.loop edit.vs
    (fun _ _ _ _ z => takeOld tk (takeOld tm z))
    (fun _ _ z => sch.ctx.act.capsClosed _ _ (takeOld tk (takeOld tm z)))
    (edit.stack sch.ctx.act.stack)

theorem popStepProv {top frame mem j} (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (edge : memory env tg.ctx (.popStack r top frame mem j) = some y) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit (.popStack r top frame mem j) := by
  obtain ⟨l,b,h,n,stk,rest,mid,pre,stack,run,free,wf,res,slots,root,hit⟩ := popStackCoreTags sch.ctx (sch.tags inv) edge
  change t.hwStack = (l,n)::stk at stack
  refine releaseProv (stk := stk) (used := t.stackUsed-n) sch inv (run limit c) free
    (fw := rest) ⟨mid,slots,root⟩ res ?_ ?_ ?_
  · obtain ⟨⟨cap,x⟩,tk,run⟩ := option_bind_some edge
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,ht,run⟩ := option_bind_some run
    obtain ⟨_,hm,bind⟩ := option_bind_some run
    exact (topInfo bind).2.2.2.trans ((takeInfo (Ctx.useC_iff.mp hm)).2.2.2.trans
      ((takeInfo (Ctx.useC_iff.mp ht)).2.2.2.trans (takeInfo tk).2.2.2))
  · intro f avoid
    obtain ⟨⟨cap,x⟩,tk,run⟩ := option_bind_some edge
    cases cap <;> try contradiction
    rename_i cell low high depth bytes al prev sv
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨z,ht,run⟩ := option_bind_some run
    obtain ⟨z',hm,bind⟩ := option_bind_some run
    have tt := Ctx.useC_iff.mp ht
    have tm := Ctx.useC_iff.mp hm
    have act := sch.ctx.act
    have w := Ctx.take_wf (Ctx.take_wf (Ctx.take_wf act.context tk) tt) tm
    cases Option.some.inj ((Ctx.bindC_cap_same bind w.floor).symm.trans hit)
    have old {k cap} (get : y.cap k = some cap) :
        cap = .stackTop stk.length pre ∨ tg.ctx.cap k = some cap :=
      (from_bind w bind get).imp_right (fun g => takeOld tk (takeOld tt (takeOld tm g)))
    obtain ⟨a,b,c,d⟩ := takeInfo tk
    obtain ⟨a',b',c',d'⟩ := takeInfo tt
    obtain ⟨a'',b'',c'',d''⟩ := takeInfo tm
    obtain ⟨a₃,b₃,c₃,d₃⟩ := topInfo bind
    refine consumed sch f avoid wf res.toCapListVis (a₃.trans (a''.trans (a'.trans a)))
      (b₃.trans (b''.trans (b'.trans b))) (c₃.trans (c''.trans (c'.trans c)))
      (d₃.trans (d''.trans (d'.trans d))) (fun _ _ _ _ get =>
        (old get).resolve_left (by intro bad; cases bad)) ?_ ?_
    · intro k cap get
      rcases old get with rfl|prior
      · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (act.capsClosed _ _ (Ctx.take_inv tk).1)).1).2
      exact act.capsClosed _ _ prior
    have st : StackMatches tg.inst tg.ctx ((l,n)::stk) := stack ▸
      (show StackMatches tg.inst tg.ctx t.hwStack from act.stack)
    refine ⟨?_,?_,?_⟩
    · intro k d sv get
      cases wf.unique_top get hit
      cases get.symm.trans hit; rfl
    · intro k cell low high d m al prev sv get
      obtain ⟨j,key,atJ⟩ := st.2.1 _ _ _ _ _ _ _ _ _
        ((old get).resolve_left (by intro bad; cases bad))
      exact ⟨j,key,beforeTop atJ (fun eq => noFrame res.toCapListVis avoid get (eq ▸ key))⟩
    intro d loc m get
    obtain ⟨lt,atD⟩ := beforePush (l := l) (n := n) get
    obtain ⟨k,cell,low,high,al,prev,sv,cap,key⟩ := st.2.2 _ _ _ atD
    refine ⟨k,cell,low,high,al,prev,sv,?_,key⟩
    have neq : k ≠ frame := by
      intro eq; subst k
      cases cap.symm.trans (Ctx.take_inv tk).1
      exact Nat.lt_irrefl _ lt
    have edit := EditOk.take tm trivial
    have cap' := (Ctx.take_cap_ne tk neq).trans cap
    have neq' : k ≠ top := by intro eq; subst k; cases cap'.symm.trans (Ctx.take_inv tt).1
    have cap'' := edit.kept _ _ ((Ctx.take_cap_ne tt neq').trans cap') id
    have klt := (Ctx.cap_bounds cap'').2
    rw [← (Ctx.bindC_inv bind).1] at klt
    exact (Ctx.bindC_cap_ne bind (Nat.ne_of_lt klt)).trans cap''
  intro tail eq
  rw [stack,hwStackBytes,List.map_cons,List.sum_cons,Nat.add_assoc] at eq
  rw [eq,Nat.add_sub_cancel_left]; rfl

end ReleaseTags

section AllocationTags
open Transfer ReleaseFrame
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit l n al addr : Nat}
  {h : ViewHeap} {op : MemOp} {bm : Placement.ByteMap} {msgs : Placement.MsgMap}
  {len ptr ar : Nat}

private theorem existsBefore {d : ByteRange} (fresh : s.heap.raw.getBlock l = none)
    (live : d.live s.heap.raw) : d.loc ≠ l := by
  obtain ⟨_,get,_⟩ := live
  intro eq; rw [eq,fresh] at get; cases get

private theorem allocFlat {c} (f : Frame p g s.heap h l)
    (fresh : s.heap.raw.getBlock l = none)
    (ok : FlatSat p s.heap.raw i c) : FlatSat p h.raw i c := by
  have other {k b} (get : s.heap.raw.getBlock k = some b) : k ≠ l := by
    intro eq; rw [eq,fresh] at get; cases get
  cases c <;> try exact ok
  case mem ty c low high mode =>
    cases mode with
    | read => cases ok
    | uninit =>
      obtain ⟨r,u,sp⟩ := ok
      exact ⟨r,u,f.span sp (fun _ => existsBefore fresh sp.2.2.1)⟩
  case base =>
    obtain ⟨r,b,br,get,body⟩ := ok
    exact ⟨r,b,br,(f.other (other get)).trans get,body⟩
  case stackFrame =>
    obtain ⟨r,b,br,lv,get,body⟩ := ok
    exact ⟨r,b,br,f.live lv (fun _ => other get),(f.other (other get)).trans get,body⟩
  case pad =>
    obtain ⟨r,br,lv⟩ := ok
    exact ⟨r,br,f.live lv (fun _ => existsBefore fresh lv)⟩
  case reclaim =>
    obtain ⟨id,r,br,lv⟩ := ok
    exact ⟨id,r,br,f.live lv (fun _ => existsBefore fresh lv)⟩
  case atomic =>
    obtain ⟨r,bs,br,lv,al,read⟩ := ok
    have ne := existsBefore fresh lv
    refine ⟨r,bs,br,f.live lv (fun _ => ne),f.align al,?_⟩
    rw [RawHeap.readBytes,f.other ne]; exact read
  case tagTok =>
    obtain ⟨d,cl,b,br,get,alive,lo,hi,decl,al,bnd,disc,shape,check⟩ := ok
    refine ⟨d,cl,b,br,(f.other (other get)).trans get,alive,lo,hi,decl,f.align al,bnd,disc,shape,?_⟩
    rw [f.disc (other get)]; exact check

/-- Allocation preserves arbitrary capability lists. Every span already has
a block, even when its byte range is empty. -/
theorem allocList {log : PackLog} {R : View → PackEntry → Prop} {tid frame v cs}
    (f : Frame p g s.heap h l) (fresh : s.heap.raw.getBlock l = none)
    (vis : CapListVis p s.heap g.pools g.atoms log R tid frame v i cs w) :
    CapListVis p h g.pools g.atoms log R tid frame v i cs w := by
  apply CapListVis.rec
        (motive_1 := fun ex loc o u x _ => loc ≠ l →
          ElemVisible p h g.pools g.atoms log R tid frame v ex loc o u x)
        (motive_2 := fun ex loc o ps fs x _ => loc ≠ l →
          FieldsVisible p h g.pools g.atoms log R tid frame v ex loc o ps fs x)
        (motive_3 := fun ex d u x _ => (d.lo < d.hi → d.loc ≠ l) →
          ElemRangeVisible p h g.pools g.atoms log R tid frame v ex d u x)
        (motive_4 := fun pe d u elems x _ => (d.lo < d.hi → d.loc ≠ l) →
          RoOwnedRange p h g.pools g.atoms log R tid frame v pe d u elems x)
        (motive_5 := fun j c x _ =>
          CapVis p h g.pools g.atoms log R tid frame v j c x)
        (motive_6 := fun j ds x _ =>
          CapListVis p h g.pools g.atoms log R tid frame v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis
  all_goals first
    | intro ex loc o b a bs read ne
      exact .bits ((f.read ne _ _).trans read)
    | intro ex loc o k ps cl j arm x decl ar disc sel _ ih ne
      exact .data decl ar ((f.disc ne _ _).trans disc) sel (ih ne)
    | intro ex loc o k e pd a qs reps bs get sat dom exEq disc count sb rb _ own ih ne
      exact .pack get (f.entry sat) dom exEq disc count (f.edit.slots sb)
        ((f.read ne _ _).trans rb) ih own
    | intros; exact .nil
    | intro ex loc o ps fd fs u a b x res _ _ op ih it ne
      exact .cons res (ih ne) (it ne) op
    | intro ex loc o hi u n a b x sz pos _ tail op ih it clear
      have bound : o+n ≤ hi := range_order tail
      have ne : loc ≠ l := clear (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) bound)
      exact .cons sz pos (ih ne) (it (fun _ => ne)) op
    | intro pe loc o hi u n e es b x sz pos mem er iv _ tail op ih it clear
      have bound : o+n ≤ hi := tail.order
      have ne : loc ≠ l := clear (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) bound)
      exact .cons sz pos mem er iv (ih ne)
        (it (fun _ => ne)) op
    | intro j c x den sat cl nr
      exact .flat den (allocFlat f fresh sat) (f.linked cl) nr
    | intro j t c lo hi d u m x sp cp rw _ ih
      have ne := fun _ : d.lo < d.hi => existsBefore fresh sp.2.2.1
      exact .copy (f.span sp ne) cp rw (ih ne)
    | intro j t c lo hi d u inner x sp lin _ op ih
      have ne := fun _ : d.lo < d.hi => existsBefore fresh sp.2.2.1
      exact .own (f.span sp ne) lin (ih ne) op
    | intro j pr t c lo hi d u m pid pe sync x den id get mode sp cp _ rv disj ih
      have ne := fun _ : d.lo < d.hi => existsBefore fresh sp.2.2.1
      exact .reclaimCopy den id get mode (f.span sp ne) cp (ih ne)
        ⟨fun k lo hi => by rw [f.same]; exact rv.caught k lo hi⟩ disj
    | intro j pr t c lo hi d u pid pe sync inner x elems den id get mode sp lin rr rv wv ih
      have ne := fun _ : d.lo < d.hi => existsBefore fresh sp.2.2.1
      exact .reclaimOwn den id get mode (f.span sp ne) lin (ih ne)
        ⟨fun k lo hi => by rw [f.same]; exact rv.caught k lo hi⟩ (by rw [f.same]; exact wv)
    | intro j k ps pv e pd a ref sat lin _ own ih
      exact .packCap ref (f.entry sat) lin ih own
    | intro j c cs a b x _ _ op ih it
      exact .cons ih it op

private theorem allocationProv (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
        pushed (resumed t next) len ptr ar l n al,.alloc l addr n true))
    (res : Reserved p.wordWidth s addr n al l h)
    (post : ∀ {fw}, Frame p g s.heap h l → Avoid l g.globalWorld →
      Expand l n true tg.frameWorld fw →
      Updated p g h (adjusted t next ((l,paddedStackBytes n al)::t.hwStack)
        (t.stackUsed+paddedStackBytes n al)) tg.toActivation
        (pushed (resumed t next) len ptr ar l n al) y i fw)
    (tags : ∀ {fw} {g' : ConcGhost} {s' : ConcState}, Expand l n true tg.frameWorld fw → s'.heap = h →
      g'.log = g.log → g'.pools = g.pools → g'.atoms = g.atoms →
      Prov.HeapFrame p s s' g g' bm (fun _ => True) True →
      Tags p s' g' bm (resumed t next) fw (pushed (resumed t next) len ptr ar l n al) y i) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit op := by
  obtain ⟨fr,fw,e,g',ag,out,log,pools,atoms,ctx,inst,world,saved⟩ := allocationInstalled sch res post
  let u := pushed (resumed t next) len ptr ar l n al
  let s' := {install s h c.tid u with nextAddr := max s.nextAddr (addr+n)}
  have valid : ConcGhost.Valid p types s' env g' := out.1
  have own : Prov.RetainsOwned p s s' g g' := by
    unfold Prov.RetainsOwned; rw [pools,atoms,log]
    exact fun _ _ z => fr.owned z
  have vis : Prov.RetainsVisible p s s' g g' := by
    unfold Prov.RetainsVisible; rw [pools,atoms,log]
    exact fun _ _ _ _ z => fr.visible z
  have kept : Prov.RetainsCaps p s s' g g' (fun _ => True) := by
    intro w _ tid frame v i cs old
    unfold Prov.Decoding.Resources
    rw [pools,atoms,log]
    exact (allocList fr res.fresh old).map_R (View.refl _) (fun _ z => fr.owned z)
  have glob : Factor g.globalWorld g'.globalWorld := by
    obtain ⟨_,slots,root⟩ := out.2.2.2.2.2.1
    exact Factor.trans ⟨_,(PCM.op_comm ..).trans slots⟩ ⟨_,(PCM.op_comm ..).trans root⟩
  have f := inv.allocFrame (s' := s') sch.wf.verified sch.ctx.index sch.ctx.valid res.alloc
    pools atoms log glob own kept vis
  have marked := tags (s' := s') e rfl log pools atoms f
  have changes := out.changes sch inv f saved rfl rfl (by
    intro _
    unfold Prov.ActivationProv
    rw [ctx,inst,world]
    have caps : Prov.TagCapListLive p s' g' bm t.tid t.frameId t.curView i (y.liveCaps.map Prod.snd) fw :=
      marked.1
    rw [sch.identity] at caps
    exact ⟨caps,marked.2⟩)
  have result := inv.ofAlloc sch.wf.verified sch.ctx.index sch.ctx.valid valid res.alloc
    pools atoms log glob own kept vis changes
  have raw : s.heap.raw.allocBlock p.wordWidth addr n al true = some (l,h.raw) :=
    ViewHeap.projectRawHeap_allocBlock res.alloc
  have same : h.msgs = s.heap.msgs := by rw [res.same]
  refine ⟨_,_,_,_,run,out.ghost sch (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
    (expandFlow res.key)
    ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,?_,
      (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩ ?_,
    fun _ => ⟨.keep,result,.alloc rfl raw same⟩⟩
  · rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  intro g' ext
  refine ⟨?_,Nat.le_refl _,ext,res.consistent.ordered,.inr (.inl ⟨l,addr,n,al,true,rfl,raw,same⟩)⟩
  change s.heap.raw.nextLoc ≤ h.raw.nextLoc
  rw [(RawHeap.alloc_fresh raw).2.2.1,res.key]
  exact Nat.le_succ _

theorem pushStepProv {tg : ThreadGhost} {c : SchedChoice} {next : Expr}
    {limit n al cell low high sv len ptr ar top j frame mem}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm msgs)
    (edge : memory env tg.ctx (.pushStack n al cell low high sv len ptr ar top j frame mem) = some y)
    (alloc : ∀ b, c.allocAddr = some b → (s.heap.raw.allocBlock p.wordWidth b n al true).isSome = true) :
    ProvWitness p types env g s bm msgs c (resumed t next) ft limit (.pushStack n al cell low high sv len ptr ar top j frame mem) := by
  have step := pushStack sch.ctx limit c (fun b eq _ _ => alloc b eq) edge
  dsimp only at step
  split at step
  · refine ⟨_,_,_,g,step,GhostStep.ofTerminal (fun bad => nomatch bad) (fun bad => nomatch bad)
      rfl (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
      (fun _ _ _ bad => nomatch bad) (fun _ _ _ _ bad => nomatch bad) (fun _ _ bad => nomatch bad)
      ?_ (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e) (fun _ _ _ _ _ bad => nomatch bad)
      (fun _ ne => SortedMap.find?_insert_ne _ _ ne) rfl rfl (Nat.le_refl _) sch.ctx.heap.consistent.ordered,
      fun bad => nomatch bad⟩
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  obtain ⟨l,h,x,z,z',depth,prev,_,run,res,wf,tk,dep,_,fresh,bind,finish,_,own,bytes,_⟩ := step
  subst depth
  have old := sch.tags inv
  obtain ⟨_,rest,tok,tail,prod⟩ := extractTag tk old.1
  cases tok with
  | other den =>
    cases den
    refine allocationProv (i := stackInst tg.inst cell low high l n) sch inv run res ?_ ?_
    · intro fw f avoid e
      have start := topTaken sch.ctx f avoid (frameFactor sch) tk prod
      obtain ⟨loc,names⟩ := stackValues start res fresh bind
      have key := (stackFresh (l := l) fresh tg.inst n).2.1
      exact stackEnd tk (sch.ctx.act.capsClosed _ _ (Ctx.take_inv tk).1) loc names key finish wf prod own bytes e
    intro fw g' s' e heap log pools atoms f
    let i := stackInst tg.inst cell low high l n
    let t₀ := resumed t next
    have act := sch.ctx.act
    have st := (stackFresh (l := l) fresh tg.inst n).1
    have ext : Opening.Ext x.names tg.inst i := ⟨rfl,st.keeps.noms,st.keeps.pos,.refl _⟩
    have start : Tags p s' g' bm t₀ rest t₀ z i := by
      rw [(Ctx.fresh_inv fresh).2.2]
      refine ⟨f.capList f.live (ext.tagList (capsClosed ?_) tail) trivial,?_⟩
      · intro _ _ m
        rw [(takeInfo tk).1]
        exact act.capsClosed _ _ (takeOld tk (Ctx.mem_liveCaps.mp m))
      intro r v val hv get
      change x.val r = some v at hv
      rw [takeVal tk] at hv
      obtain ⟨_,hit,good⟩ := act.regsSat _ _ hv
      cases hit.symm.trans get
      have cl := act.valsClosed _ _ hv
      rw [← (takeInfo tk).1] at cl
      exact f.val f.live (ext.tagValue cl good (old.2 _ _ _ hv get)) (.inl log)
    obtain ⟨x₁,x₂,first,second,last,_⟩ := bindThree bind
    have one : Tags p s' g' bm t₀ rest (t₀.number len n) x₁ i :=
      SoundnessEffect.Tags.set start first trivial
    have two : Tags p s' g' bm t₀ rest ((t₀.number len n).set ptr (.ptr l 0)) x₂ i :=
      SoundnessEffect.Tags.set one second trivial
    have regs : Tags p s' g' bm t₀ rest (stackRegs t₀ len ptr ar l n) z' i :=
      SoundnessEffect.Tags.set two last trivial
    have floor : z'.floor ≤ z'.cs.size := by
      obtain ⟨_,_,a,b,_⟩ := Ctx.bindV_inv first
      obtain ⟨_,_,c,d,_⟩ := Ctx.bindV_inv second
      obtain ⟨_,_,e,f,_⟩ := Ctx.bindV_inv last
      rw [e,f,c,d,a,b]
      exact (Ctx.fresh_wf (Ctx.take_wf act.context tk) fresh).floor
    have perm := (Ctx.bindCs_liveCaps finish floor).2
    refine ⟨?_,?_⟩
    · obtain ⟨m,sl,fr⟩ := e
      refine Prov.TagCapListWith.of_perm ?_ (projectCaps perm.symm)
      obtain ⟨_,sub,sum⟩ := PCM.op_assoc_swap prod sl
      obtain ⟨_,sub',sum'⟩ := PCM.op_assoc_swap sum fr
      refine .cons (.other rfl trivial trivial trivial) (.cons ?_ (.cons ?_ regs.1 sub) sub') sum'
      · cases own with
        | flat den sat link nr =>
          refine .other den ?_ ?_ trivial
          · rw [heap]; exact sat
          rw [heap,pools,atoms]; exact link
      cases bytes with
      | flat den sat link nr =>
        refine .other den ?_ ?_ trivial
        · rw [heap]; exact sat
        rw [heap,pools,atoms]; exact link
    unfold Ctx.val; rw [(stackShape finish).2.2.2]; exact regs.2

end AllocationTags

/-! ## Provenance of ordinary writes -/

namespace Writes
open Transfer Placement

variable {tg ag : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat} {op : MemOp}
  {bm bm' : ByteMap} {zs : MsgMap} {rest rem fw : WorldPerm} {g' : ConcGhost}
  {s' : ConcState} {h : ViewHeap} {l off n tid fr : Nat} {m : MemMsg} {bs : List UInt8}
  {enc : Encoding} {v : View} {D : WorldPerm → WorldPerm → Prop}

/-- The frame shared by the two kinds of ordinary store. The last factor
premise accounts for initialization changing the global permissions. -/
private structure Move (p : Prog) (s s' : ConcState) (g g' : ConcGhost)
    (bm bm' : ByteMap) (rest : WorldPerm) : Prop where
  atoms : g'.atoms = g.atoms
  value : ∀ {i ty z}, ConcValSat p s.heap.raw g.pools g.log i ty z →
    ConcValSat p s'.heap.raw g'.pools g'.log i ty z
  visible : ∀ {i v eff ty z}, ValVisible p s.heap g.pools g.atoms g.log i v eff ty z →
    ValVisible p s'.heap g'.pools g'.atoms g'.log i v eff ty z
  val : ∀ {i v eff ty z}, Prov.ValProv p s g bm i v eff ty z → Prov.ValProv p s' g' bm' i v eff ty z
  caps : ∀ {tid fr v i cs w}, Prov.TagCapListLive p s g bm tid fr v i cs w →
    Factor w rest → Factor w g'.globalWorld → Prov.TagCapListLive p s' g' bm' tid fr v i cs w
  static : ∀ {l n et}, Prov.TagRangeLive p s g bm 0 0 .empty false (Prov.PoolByteIn s.heap.raw g.pools 0)
    ⟨l,0,n⟩ et .empty → Prov.TagRangeLive p s' g' bm' 0 0 .empty false
      (Prov.PoolByteIn s'.heap.raw g'.pools 0) ⟨l,0,n⟩ et .empty
  entry : ∀ {v e}, Prov.EntryValProv p s g bm v e → Prov.EntryValProv p s' g' bm' v e
  msg : ∀ {obj msg ds}, SoundnessEffect.MsgTags p s g bm obj msg ds →
    SoundnessEffect.MsgTags p s' g' bm' obj msg ds

private theorem Move.saved {frames stack}
    (f : Move p s s' g g' bm bm' rest)
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s g bm tid fr.frameId v
        (fun j => v.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack)
    (safe : ∀ a ∈ stack, Factor a.frameWorld rest ∧ Factor a.frameWorld g'.globalWorld) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s' g' bm' tid fr.frameId v
        (fun j => v.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack := by
  induction frames generalizing stack with
  | nil => cases stack <;> exact tags
  | cons fr fs ih =>
    cases stack with
    | nil => cases tags
    | cons a stack =>
      obtain ⟨⟨caps,vals⟩,tail⟩ := tags
      have fac := safe a (.head _)
      exact ⟨⟨f.caps caps fac.1 fac.2,fun _ _ _ hv hit => f.val (vals _ _ _ hv hit)⟩,
        ih tail (fun _ m => safe _ (.tail _ m))⟩

private theorem Move.done {vs}
    (f : Move p s s' g g' bm bm' rest)
    (fac : Factor tg.threadWorld rest) (gl : Factor tg.threadWorld g'.globalWorld)
    (tags : Prov.CompletedProv p s g bm tid t tg vs) :
    Prov.CompletedProv p s' g' bm' tid t tg vs := by
  obtain ⟨⟨ext,vis,_,_,handles⟩,caps,vals⟩ := tags
  have caps' := f.caps caps fac gl
  have res := caps'.toCapListVis
  refine ⟨⟨ext,?_,res,fun _ mem => SoundnessEffect.CapList_linked res mem,handles⟩,caps',?_⟩
  · clear vals
    generalize tg.rootRet.vals = ts at vis ⊢
    induction ts generalizing vs with
    | nil => cases vs <;> exact vis
    | cons ty ts ih =>
      cases vs with
      | nil => cases vis
      | cons x xs => exact ⟨⟨f.value vis.1.1,f.visible vis.1.2⟩,ih vis.2⟩
  clear vis
  generalize tg.rootRet.vals = ts at vals ⊢
  induction ts generalizing vs with
  | nil => cases vs <;> exact vals
  | cons ty ts ih =>
    cases vs with
    | nil => cases vals
    | cons x xs => exact ⟨f.val vals.1,ih vals.2⟩

private theorem frames (ok : ConcGhost.Valid p types s env g)
    (gh : g.threads.find? tid = some tg) (th : s.threads.find? tid = some t)
    (active : t.completed = none) (fac : Factor tg.threadWorld w) :
    Factor tg.frameWorld w ∧ ∀ a ∈ tg.saved, Factor a.frameWorld w := by
  obtain ⟨_,get,_,_,wf,_⟩ := SoundnessEffect.at_thread ok th (packLogExt_refl _)
  rw [gh] at get; cases get
  have body := wf.body
  rw [ThreadBodyWf,active] at body
  have prod := body.2.2.2.2.2.2
  exact ⟨SoundnessEffect.Factor.frame fac prod (.head _),fun _ mem =>
    SoundnessEffect.Factor.frame fac prod (.tail _ (mem_map_of_mem (fun a : FrameGhost => a.frameWorld) mem))⟩

private theorem Move.threads
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (post : PostAt p types env g s c tg h s.nextAddr u D g' ag)
    (f : Move p s (install s h c.tid u) g g' bm bm' rest)
    (pr : Protected g c.tid tg rem rest)
    (saved : ag.saved = tg.saved) (calls : u.callStack = t.callStack) (grow : t.curView.le u.curView)
    (actor : Prov.ActivationProv p (install s h c.tid u) g' bm'
      c.tid u.frameId u.curView u.effView u.regs ag.toActivation) :
    ∀ j a b, g'.threads.find? j = some a → (install s h c.tid u).threads.find? j = some b →
      (b.completed = none → Prov.RunningProvWithRet p (install s h c.tid u) g' bm' j b a) ∧
      ∀ vs, b.completed = some vs → b.joined = false →
        Prov.CompletedProv p (install s h c.tid u) g' bm' j b a vs := by
  obtain ⟨ok,done,hit,others,_,_,_,returns,_⟩ := post
  intro j a b gh th
  have gl := SoundnessEffect.thread_fac ok gh
  have curr := fun active => frames ok gh th active gl
  change (s.threads.insert c.tid u).find? j = some b at th
  by_cases eq : j = c.tid
  · subst j
    rw [hit] at gh
    rw [SortedMap.find?_insert_same] at th
    cases gh; cases th
    obtain ⟨_,_,old,ret⟩ := inv.threads _ _ _ sch.ghost sch.get sch.active
    refine ⟨fun _ => ⟨⟨actor,?_⟩,returns ret⟩,fun _ h => by cases done.symm.trans h⟩
    rw [calls,saved]
    have safe := (curr done).2
    rw [saved] at safe
    exact f.saved (SoundnessEffect.savedView grow old) (fun _ m => ⟨pr.saved _ m,safe _ m⟩)
  rw [others j eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at th
  have sub := pr.peer j a eq gh
  refine ⟨?_,fun vs d wait => f.done sub gl (inv.completed _ _ _ vs gh th d wait)⟩
  intro active
  have prior := frames sch.ctx.valid gh th active sub
  obtain ⟨caps,vals,tail,ret⟩ := inv.threads _ _ _ gh th active
  exact ⟨⟨⟨f.caps caps prior.1 (curr active).1,fun _ _ _ hv hit => f.val (vals _ _ _ hv hit)⟩,
    f.saved tail (fun _ m => ⟨prior.2 _ m,(curr active).2 _ m⟩)⟩,ret⟩

private theorem history {ds : List ByteVal}
    (inv : Prov.ProvInv p types env s g bm zs)
    (wr : Ordinary p.wordWidth s t r l off bs s'.heap m)
    (real : RealizesBytes p.wordWidth s.heap.raw ds bs) :
    SoundnessEffect.BookStep p s s' g bm (Provenance.put bm l off ds) (ds :: zs) := by
  obtain ⟨stable,heap⟩ := Provenance.write inv.realHeap real wr.write
  have ch := writeChanges wr.write
  have len := Provenance.length real
  refine SoundnessEffect.BookStep.mk heap ?_ ⟨inv.static.checked,?_⟩ ?_ ?_
  · rw [wr.hist]
    exact ⟨by dsimp only; rw [wr.payload]; exact stable.bytes real,stable.msgs inv.realMsgs⟩
  · obtain ⟨_,_,inst,tags⟩ := inv.static.installed
    rw [ch.1]
    refine ⟨_,_,inst,?_⟩
    rintro k j d get ⟨blk,found,st⟩
    have prev := SoundnessEffect.staticBack ch found st
    have ne : k ≠ l := by
      intro eq
      rw [eq] at prev
      have write := wr.write
      rw [RawHeap.writeBytes,prev] at write
      dsimp only at write
      split at write
      · rename_i good; cases st.symm.trans good.2.1
      cases write
    exact (Provenance.outside (.inl ne)).trans (tags _ _ _ get ⟨_,prev,st⟩)
  · have ordered := wr.consistent.ordered
    rw [wr.hist] at ordered ⊢
    rw [← wr.loc,← wr.offset]
    have size := len.trans (congrArg List.length wr.payload.symm)
    refine Placement.ByteTagWf.latestPush inv.latest ordered size rfl (fun _ _ h => h) ?_ ?_
    · intro j d get
      exact (Provenance.inside _ (List.getElem?_eq_some_iff.mp get).1).trans get
    intro k j _ out prev
    exact (SoundnessEffect.outsidePut size (fun h => out (MemMsg.covers_iff.mpr h))).trans prev
  intro k a hit j msg get obj
  rw [wr.hist] at get
  cases j with
  | zero => cases get; cases wr.kind.symm.trans (Bool.and_eq_true_iff.mp obj).1
  | succ j =>
    change s.heap.msgs[j]? = some msg at get
    have old := SoundnessEffect.priorMsg inv hit get obj
    exact old

private theorem Move.rebuild {zs' : MsgMap}
    (f : Move p s s' g g' bm bm' rest)
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (post : ConcGhost.Valid p types s' env g')
    (locs : s'.heap.raw.staticLocs = s.heap.raw.staticLocs)
    (book : SoundnessEffect.BookStep p s s' g bm bm' zs')
    (th : ∀ j a b, g'.threads.find? j = some a → s'.threads.find? j = some b →
      (b.completed = none → Prov.RunningProvWithRet p s' g' bm' j b a) ∧
      ∀ vs, b.completed = some vs → b.joined = false → Prov.CompletedProv p s' g' bm' j b a vs) :
    Prov.ProvInv p types env s' g' bm' zs' := by
  obtain ⟨heap,msgs,st,latest,prior⟩ := book
  refine ⟨heap,msgs,st,?_,latest,?_,?_,?_,?_⟩
  · intro a l et mem loc res
    rw [locs] at loc
    exact f.static (inv.staticElems _ _ _ mem loc res)
  · intro j a b gh hit ready
    obtain ⟨⟨⟨caps,vals⟩,saved⟩,ret⟩ := (th _ _ _ gh hit).1 ready
    exact ⟨caps,vals,saved,ret⟩
  · intro j a b vs gh hit
    exact (th _ _ _ gh hit).2 vs
  · intro k b hit
    obtain ⟨msg,mem,obj,mx,read⟩ := (post.heap _ (packLogExt_refl _) post.history).atomic.latest _ _ hit
    obtain ⟨j,get⟩ := (SoundnessEffect.at_index).mp mem
    rw [f.atoms] at hit
    obtain ⟨ds,labels,tags⟩ := prior _ _ hit _ _ get obj
    have now := f.msg tags
    obtain ⟨loc,off,len,_⟩ := SoundnessEffect.match_info obj
    refine ⟨_,ds,read,?_,SoundnessEffect.MsgTags.atom now (fun _ _ _ _ _ _ _ _ _ _ bad => bad.elim),?_⟩
    · rw [← loc,← off]
      exact SoundnessEffect.latestRange latest msgs get labels (by rw [loc,off,len]; exact mx)
    intro pid ps ty
    obtain ⟨_,_,_,_,get,sat,id,dom,enc,eq,_,tag⟩ := now.1 _ _ ty
    exact ⟨_,_,_,_,get,sat,id,enc,eq,msg,mem,obj,mx,dom,tag⟩
  intro k b hit j msg get obj
  have old := hit
  rw [f.atoms] at old
  obtain ⟨ds,labels,tags⟩ := prior _ _ old _ _ get obj
  have now := f.msg tags
  refine ⟨ds,labels,SoundnessEffect.MsgTags.atom now ?_,now.1⟩
  intro pid ps ty e pd arm sat id dom own
  rw [← id] at ty
  exact Prov.targetLive sch.wf.verified sch.ctx.index post hit ty dom sat own

private theorem writeResult
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},u,.ordStore l off n m.ts))
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m) (len : bs.length = n)
    (step : Prov.StepEncoding p types t enc) (encoded : Encoded p.wordWidth s.heap.raw s.heap.raw enc bs bs)
    (flow : Flow s (.ordStore l off n m.ts) D)
    (access : AccessDelta s g c ⟨c.tid,.ordStore l off n m.ts⟩)
    (post : PostAt p types env g s c tg h s.nextAddr u D g' ag)
    (f : Move p s (install s h c.tid u) g g' bm (Provenance.put bm l off (enc.labels p.wordWidth bs)) rest)
    (pr : Protected g c.tid tg rem rest)
    (saved : ag.saved = tg.saved) (calls : u.callStack = t.callStack) (grow : t.curView.le u.curView)
    (actor : Prov.ActivationProv p (install s h c.tid u) g' (Provenance.put bm l off (enc.labels p.wordWidth bs))
      c.tid u.frameId u.curView u.effView u.regs ag.toActivation) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  have write : s.heap.raw.writeBytes m.loc m.off m.bytes = some h.raw := by
    rw [wr.loc,wr.offset,wr.payload]; exact wr.write
  refine ⟨_,_,_,_,run,post.ghost sch (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
    flow access ?_,fun _ => ⟨.write m.loc m.off (enc.labels p.wordWidth m.bytes),?_,
      .write sch.get step ⟨wr.kind,wr.loc.symm,wr.offset.symm,((congrArg List.length wr.payload).trans len).symm⟩
        (by rw [wr.payload]; exact encoded) write wr.hist⟩⟩
  · intro g' log
    refine ⟨?_,Nat.le_refl _,log,wr.consistent.ordered,.inr (.inr (.inr (.inl
      ⟨m,write,wr.hist,wr.kind,wr.loc,wr.offset,(congrArg List.length wr.payload).trans len⟩)))⟩
    change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    have eq := wr.write
    unfold RawHeap.writeBytes at eq
    split at eq
    · cases eq
    split at eq
    · have same := congrArg RawHeap.nextLoc (Option.some.inj eq)
      exact Nat.le_of_eq same
    cases eq
  rw [wr.loc,wr.offset,wr.payload]
  exact f.rebuild sch inv post.1 (writeChanges wr.write).1
    (history inv wr encoded.realize.1) (f.threads sch inv post pr saved calls grow actor)

variable {vs ts : List Nat} {feat tok : Option Nat} {ty : E} {owner : Owner PoolRef}
  {et : ElemTy Nat} {inner : WorldPerm} {one cap j k : Nat}

/-- Retain the package and its tagged resources selected by the input slots. -/
private inductive Leaf (p : Prog) (s : ConcState) (g : ConcGhost) (bm : ByteMap)
    (t : ThreadState) : ElemTy Nat → WorldPerm → Encoding → List UInt8 → Prop where
  | bits {b a bs} : Leaf p s g bm t (.bits b a) .empty .plain bs
  | pack {rs idx e pd arm bs} :
      listGet g.log idx = some e → ConcEntrySat p s.heap.raw g.pools g.log e pd arm →
      StoredDisc rs pd.disc → rs.length = pd.slotCount →
      s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some bs →
      OwnedEntry p s.heap g.pools g.atoms g.log t.curView e →
      Prov.EntryValProv p s g bm t.curView e →
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld →
      Leaf p s g bm t (.pack e.pid e.pools rs) e.innerWorld (.slots rs e.slotVals) bs

private theorem Leaf.encoded (leaf : Leaf p s g bm t et inner enc bs) :
    Encoded p.wordWidth s.heap.raw s.heap.raw enc bs bs := by
  cases leaf with
  | bits => exact .plain _
  | pack _ _ _ _ bytes => exact .slots bytes bytes

private theorem Leaf.written (leaf : Leaf p s g bm t et inner enc bs)
    (wr : Ordinary p.wordWidth s t r l off bs h m) (size : et.byteSize? p.wordWidth p.schema = some bs.length) :
    Written p g s t h l off et inner := by
  intro pools R v tid frame exact _ carry
  have read := RawHeap.readBytes_writeBytes wr.write
  cases leaf with
  | bits =>
    rw [← Option.some.inj size] at read
    exact .bits read
  | pack get sat disc count bytes own _ caps =>
    obtain ⟨sat',own',caps'⟩ := carry _ _ _ (by
      intro cp
      change (p.packs.lookup? _).any PackDecl.isCopy = true at cp
      rw [sat.decl,Option.any_some] at cp
      exact cp) sat own caps.toCapListVis
    rw [← Option.some.inj size] at read
    exact .pack get sat' (DomPoolsAt.refl ..) (fun _ _ => rfl) disc count
      ((writeChanges wr.write).geometry.slots bytes) read caps' own'

private theorem packTags {ps reps}
    (ctx : Context p types env ft g s t a w) (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (same : ∀ k, x.val k = a.ctx.val k)
    (old : ∀ c v, x.cap c = some (.packCap k ps v) → a.ctx.cap c = some (.packCap k ps v))
    (inp : dataIn env x (.pack k ps reps) vs tok = some y) :
    ∃ pv e pd arm, LogRef g.log a.inst k ps pv e ∧
      OwnedEntry p s.heap g.pools g.atoms g.log t.curView e ∧
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧
      Prov.EntryValProv p s g bm t.curView e ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView e.armInst (e.caps arm) e.innerWorld ∧
      vs.mapM t.regs.find? = some e.slotVals ∧ Spent a x y e k ps pv tok := by
  cases vs with
  | nil => cases inp
  | cons d ds =>
    obtain ⟨v,_,run⟩ := option_bind_some inp
    cases v <;> try contradiction
    rename_i _ _ pv _ _ _
    obtain ⟨pd,get,run⟩ := option_bind_some run
    obtain ⟨⟨deps,o,mid⟩,use,run⟩ := option_bind_some run
    obtain ⟨_,gd,eq⟩ := option_bind_some run; cases eq
    obtain ⟨own,clear⟩ := Bool.and_eq_true_iff.mp (guarded gd)
    cases of_decide_eq_true own
    obtain ⟨e,ref,vis,len,regs,spent⟩ := packedRegs ctx same use clear
    obtain ⟨decl,arm,sat,_⟩ := vis.unfold
    have ⟨_,_,_,key,_⟩ := ref
    rw [← key, index_packs ctx.index,sat.decl] at get
    cases get
    refine ⟨_,e,pd,arm,ref,vis,sat,?_⟩
    have args := regs (len.trans sat.count.symm)
    cases tok with
    | none =>
      have map := (Opening.slotCheck use).1
      unfold Opening.slotDeps at map
      obtain ⟨b,atB,run⟩ := (mapM_inv map).2 _ _ (zipAt (show (d::ds)[0]? = some d from rfl))
      obtain ⟨val,hv,run⟩ := option_bind_some run
      obtain ⟨_,check,eq⟩ := option_bind_some run; cases eq
      have dep : val.isDep = false := by
        cases hd : val.isDep
        · rfl
        rw [hd] at atB
        have bad := (any_true (f := id)).mpr ⟨true,List.mem_of_getElem? atB,rfl⟩
        rw [bad] at clear; cases clear
      have eq := of_decide_eq_true (guarded check)
      rw [dep] at eq
      rw [same,eq] at hv
      obtain ⟨z,hr,_⟩ := ctx.act.regsSat _ _ hv
      obtain ⟨idx,id,hit,_⟩ := ref
      have entry : Prov.EntryValProv p s g bm t.curView e := tags.2 _ _ _ hv hr idx e id hit
      refine ⟨entry,?_,args,spent.1,sat.cartesian spent.2⟩
      have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
      rw [sat.cartesian spent.2,PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp spent.2 arm mem)]
      exact .nil
    | some c =>
      have hit := old c _ (Ctx.take_inv spent).1
      obtain ⟨_,res,_⟩ := tags.1.mem (SoundnessEffect.cap_mem hit)
      cases res with
      | other _ _ _ bad => cases bad
      | pack other sat' _ caps _ entry =>
        cases Phi.sameEntry ref other rfl
        cases sat'.decl.symm.trans sat.decl
        cases sat'.arm.symm.trans sat.arm
        exact ⟨entry,caps,args,spent,hit⟩

private theorem dataWrite (ctx : Context p types env ft g s t a w)
    (verified : verifyProg p = .ok ()) (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (atR : Site p ft g s t a r ty owner lo hi l off n) (dst : Writable s l off n)
    (auth : authorities env a.ctx ty ts = true)
    (same : ∀ k, x.val k = a.ctx.val k)
    (old : ∀ c k ps v, x.cap c = some (.packCap k ps v) → a.ctx.cap c = some (.packCap k ps v))
    (inp : dataIn env x ty vs tok = some y) :
    ∃ h m, ∃ bs : List UInt8, ∃ et inner vals, bs.length = n ∧ Ordinary p.wordWidth s t r l off bs h m ∧
      WriteRun p.wordWidth ft s t r vs h m l off n ∧ resolveElem a.inst.poolId ty = some et ∧
      Consumption g a x y inner tok ∧ (ty.isCopy p.schema p.packs = true → inner = .empty) ∧
      vs.mapM t.regs.find? = some vals ∧ Leaf p s g bm t et inner (Encoding.memory ty vals) bs := by
  have canonical := Rows.pointers ctx verified _ _ _ _ _ atR.reg
  cases ty with
  | data => cases inp
  | bits rep unaligned =>
    obtain ⟨eq,h,m,bs,len,wr,_,run⟩ := writeBits ctx atR dst same inp
    obtain ⟨_,gd,_⟩ := option_bind_some inp
    have args := (Bool.and_eq_true_iff.mp (guarded gd)).2
    have size := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp args).1
    cases vs with
    | nil => cases size
    | cons d ds =>
      cases ds <;> try cases size
      obtain ⟨_,get,reg⟩ := argAt args (j := 0) rfl
      cases get
      rw [same] at reg
      obtain ⟨z,hz,_⟩ := ctx.act.regsSat _ _ reg
      refine ⟨h,m,bs,_,.empty,[z],len,wr,run,rfl,?_,fun _ => rfl,by rw [mapM_cons,hz]; rfl,.bits⟩
      cases tok with
      | none => exact ⟨eq,rfl⟩
      | some => cases (Bool.and_eq_true_iff.mp (guarded gd)).1
  | pack k ps reps =>
    obtain ⟨row,get,rfl⟩ := canonical
    obtain ⟨pv,e,pd,arm,ref,own,sat,entry,caps,args,spent⟩ :=
      packTags ctx tags same (fun d => old d k ps) inp
    have ⟨j,key,hit,id,ids⟩ := ref
    subst k
    obtain ⟨disc,count,bs,encode,len,_⟩ := codec ctx (checkedPacks ctx.index verified)
      ids get auth sat own caps.toCapListVis
    have size : (row.toList.map Slot.rep).length * p.wordWidth.byteWidth = n := Option.some.inj atR.size
    subst n
    obtain ⟨h,m,wr,_,run⟩ := writeAt ctx atR dst args encode len
    refine ⟨h,m,bs,.pack e.pid e.pools (row.toList.map Slot.rep),e.innerWorld,e.slotVals,
      len,wr,run,?_,?_,?_,args,.pack hit sat disc count encode own entry caps⟩
    · rw [resolveElem,ids]; rfl
    · cases tok with
      | none => exact spent
      | some d => exact ⟨_,_,_,e,rfl,spent.1,spent.2,ref⟩
    intro cp
    change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
    rw [sat.decl,Option.any_some] at cp
    exact sat.cartesian cp

private theorem labels {ds : List ByteVal} :
    (Prov.Book (Provenance.put bm l off ds) []).range l off ds :=
  fun _ _ get => (Provenance.inside _ (List.getElem?_eq_some_iff.mp get).1).trans get

private theorem slotCover {raw : RawHeap} :
    ∀ k, off ≤ k → k < off+n →
      Prov.ByteIn raw (slotRange l off (off+n) (.share .one)) l k := by
  intro k lo hi
  right
  rw [slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left (And.intro lo hi)]
  rfl

private theorem Leaf.tag {cover : Loc → Nat → Prop} {ex : Bool} {R : View → PackEntry → Prop}
    (leaf : Leaf p s g bm t et inner enc bs)
    (wr : Ordinary p.wordWidth s t r l off bs s'.heap m)
    (sz : et.byteSize? p.wordWidth p.schema = some bs.length) (log : g'.log = g.log)
    (cov : ∀ k, off ≤ k → k < off+bs.length → cover l k)
    (fac : Factor inner g'.globalWorld)
    (carry : ∀ e (pd : PackDecl) arm, (et.isCopy p.schema p.packs = true → pd.isCopy = true) →
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm →
      OwnedEntry p s.heap g.pools g.atoms g.log t.curView e →
      Prov.EntryValProv p s g bm t.curView e →
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView e.armInst (e.caps arm) inner →
      ConcEntrySat p s'.heap.raw g'.pools g'.log e pd arm ∧
      OwnedEntry p s'.heap g'.pools g'.atoms g'.log v e ∧ R v e ∧
      Prov.TagCapListWith p s' g' (Provenance.put bm l off (enc.labels p.wordWidth bs)) R
        tid fr v e.armInst (e.caps arm) inner) :
    Prov.TagElemWith p s' g' (Provenance.put bm l off (enc.labels p.wordWidth bs)) R tid fr v ex cover l off et inner := by
  have read := RawHeap.readBytes_writeBytes wr.write
  cases leaf with
  | bits =>
    rw [← Option.some.inj sz] at read cov
    exact .bits cov ⟨_,read,labels⟩
  | pack get sat disc count bytes own entry caps =>
    obtain ⟨sat',own',entry',caps'⟩ := carry _ _ _ (by
      intro cp
      change (p.packs.lookup? _).any PackDecl.isCopy = true at cp
      rw [sat.decl,Option.any_some] at cp
      exact cp) sat own entry caps
    rw [← Option.some.inj sz] at read cov
    exact .pack cov (by rw [log]; exact get) sat' (DomPoolsAt.refl ..) (fun _ _ => rfl)
      disc count ((writeChanges wr.write).geometry.slots bytes) read labels fac own' entry' caps'

/-- A cell write keeps the pools fixed. Intersect the untouched world with
the new global world so every nested package still has its global factor. -/
private theorem cellMove (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs) (valid : ConcGhost.Valid p types s' env g')
    (log : g'.log = g.log) (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs s'.heap m)
    (encoded : Encoded p.wordWidth s.heap.raw s.heap.raw enc bs bs) :
    Move p s s' g g' bm (Provenance.put bm l off (enc.labels p.wordWidth bs)) rest := by
  have old := sch.ctx.valid
  have f := hole.frame sch.ctx wr
  have sub : Factor (Prov.poolsW g) rest := by
    rw [Prov.poolsW,old.separated.pools]; exact hole.pool
  have safe {W k j} (fac : Factor W rest) (hit : Prov.ByteIn s.heap.raw W k j) :
      Outside l off bs.length k j := by
    rcases hit with ⟨_,get,st⟩ | rd
    · exact f.staticBlock _ _ get st _
    exact f.slot _ fac _ _ (.inl rd)
  let P := fun W => Factor W rest ∧ Factor W g'.globalWorld
  have tr : Prov.Transport p s s' g g' bm (Provenance.put bm l off (enc.labels p.wordWidth bs)) P True := by
    refine ⟨⟨env,sch.ctx.index,sch.ctx.schema⟩,old.history,by rw [log]; exact packLogExt_refl _,
      pools,old.separated.pools,⟨sub,by
        have pf := SoundnessEffect.poolFactor valid
        unfold Prov.poolsW at pf ⊢
        rw [pools] at pf; exact pf⟩,
      Prov.roOwnedFactor old,Prov.rwCovered old,Prov.uniqueDeposits old,
      fun fac ok => ⟨Factor.trans fac ok.1,Factor.trans fac ok.2⟩,fun ok _ => ok.2,
      (Provenance.write inv.realHeap encoded.realize.1 wr.write).1,?_,?_,?_,?_,?_⟩
    · intro W k j fac hit
      refine ⟨?_,?_⟩
      · rcases hit with ⟨_,get,st⟩ | rd
        · exact .inl ⟨_,RawHeap.static_preserved get st (.inl wr.write),st⟩
        exact .inr rd
      have out := safe fac.1 hit
      rw [← wr.loc,← wr.offset,← wr.payload] at out
      rw [← wr.loc,← wr.offset]
      exact SoundnessEffect.outsidePut ((Provenance.length encoded.realize.1).trans
        (congrArg List.length wr.payload.symm)) out
    · intro W k j n xs fac _ cover rd
      exact (f.read k j n (fun _ lo hi => safe fac.1 (cover _ lo hi))).trans rd
    · intro v e own
      rw [pools,atoms,log]; exact f.owned own
    · intro W fac tid fr v i cs caps
      unfold Prov.Decoding.Resources
      rw [pools,atoms,log]; exact f.caps caps fac.1
    intro w k j fac slot
    apply Nat.le_of_eq
    apply f.maxTs
    rcases slot with hit | un
    · exact safe (Factor.trans fac sub) hit
    exact f.slot _ (Factor.trans fac sub) _ _ (.inr un)
  refine ⟨atoms,?_,?_,fun h => tr.val tr.live h (.inl log),
    fun caps fac gl => tr.capList tr.live caps ⟨fac,gl⟩,
    fun tags => Prov.Transport.poolRange tr tr.live (.inl ⟨rfl,rfl⟩) tags,fun h => tr.entry (.inl log) h,?_⟩
  · intro i ty z sat
    rw [pools,log]; exact f.value sat
  · intro i v eff ty z vis
    rw [pools,atoms,log]; exact f.visible vis
  intro b msg ds tags
  refine ⟨?_,tags.2⟩
  intro pid ps ty
  obtain ⟨j,e,pd,arm,get,sat,id,dom,bytes,ds,own,entry⟩ := tags.1 _ _ ty
  exact ⟨j,e,pd,arm,by rw [log]; exact get,by rw [pools,log]; exact f.entry sat,id,
    by rw [pools]; exact dom,f.slots bytes,ds,tr.owned _ _ own,tr.entry (.inl log) entry⟩

private theorem cellResult
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (pr : Protected g c.tid tg rem rest) (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},Shared.advanced t next r m,.ordStore l off n m.ts))
    (len : bs.length = n)
    (step : Prov.StepEncoding p types t enc) (encoded : Encoded p.wordWidth s.heap.raw s.heap.raw enc bs bs)
    (access : AccessDelta s g c ⟨c.tid,.ordStore l off n m.ts⟩)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (edit : EditOk tg.ctx y) (closed : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (res : Resources p g h t.tid t.frameId (Shared.advanced t next r m).curView
      tg.inst (y.liveCaps.map Prod.snd) fw)
    (tags : ∀ s' g', s'.heap = h → g'.log = g.log → g'.pools = g.pools →
      Move p s s' g g' bm (Provenance.put bm l off (enc.labels p.wordWidth bs)) rest →
      Factor fw g'.globalWorld →
      Prov.TagCapListLive p s' g' (Provenance.put bm l off (enc.labels p.wordWidth bs)) t.tid t.frameId
        (Shared.advanced t next r m).curView tg.inst (y.liveCaps.map Prod.snd) fw) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  obtain ⟨g',ag,post,log,pools,atoms,ctx,inst,world,saved⟩ :=
    commitWriteExact sch pr hole wr safe fits edit closed res
  let u := Shared.advanced t next r m
  have move := cellMove (s' := install s h c.tid u) sch inv post.1 log pools atoms hole wr encoded
  have grow := grown (resumed t next) m.stamp
  refine writeResult sch inv run wr len step encoded (Safe.flow ..) access post move pr saved rfl grow.cur ?_
  have hit := post.2.2.1
  have gl := (frames post.1 hit (show (install s h c.tid u).threads.find? c.tid = some u from
    SortedMap.find?_insert_same ..) post.2.1 (SoundnessEffect.thread_fac post.1 hit)).1
  rw [world] at gl
  unfold Prov.ActivationProv
  rw [ctx,inst,world]
  have caps := tags _ _ rfl log pools move gl
  rw [sch.identity] at caps
  refine ⟨caps,?_⟩
  intro rv ty val hv get
  unfold Ctx.val at hv
  rw [edit.vs] at hv
  exact move.val (Prov.ValProv.mono_view ((sch.tags inv).2 _ _ _ hv get) grow.cur (grow.eff _))

private theorem cellData {cell : Nat} {cs : List (Nat × C)} {tail : WorldPerm}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (pr : Protected g c.tid tg rem rest) (hole : Hole g l off bs.length rest)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (run : Conc.memory p ft limit c s (resumed t next) op =
      some ({s with heap := h},Shared.advanced t next r m,.ordStore l off bs.length m.ts))
    (step : Prov.StepEncoding p types t enc)
    (leaf : Leaf p s g bm (resumed t next) et inner enc bs)
    (access : AccessDelta s g c ⟨c.tid,.ordStore l off bs.length m.ts⟩)
    (safe : Safe tg.frameWorld fw) (fits : PCM.FPU tg.frameWorld fw)
    (edit : EditOk tg.ctx y) (closed : ∀ k cap, y.cap k = some cap → cap.closedIn tg.ctx.names = true)
    (sp : Span p s.heap.raw tg.inst ty cell lo hi ⟨l,off,off+bs.length⟩ et)
    (size : et.byteSize? p.wordWidth p.schema = some bs.length) (pos : 0 < bs.length)
    (copy : ty.isCopy p.schema p.packs = true → inner = .empty)
    (perm : y.liveCaps.Perm ((j,CapTy.mem ty cell lo hi full)::cs))
    (tl : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView tg.inst (cs.map Prod.snd) tail)
    (join : PCM.op inner tail = some rem)
    (sum : PCM.op (slotRange l off (off+bs.length) (.share .one)) rem = some fw) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  have fr := hole.frame sch.ctx wr
  have parts := pr.localPart.parts join
  let v := (Shared.advanced t next r m).curView
  have le : t.curView.le v := View.left _ _
  refine cellResult sch inv pr hole wr run rfl step leaf.encoded access safe fits edit closed ?_ ?_
  · apply CapListVis_perm (projectCaps perm.symm)
    rw [List.map_cons]
    have tail := (fr.caps tl.toCapListVis parts.2).map_R le (fun _ z => z.mono le)
    have post := leaf.written wr size
    cases cp : ty.isCopy p.schema p.packs with
    | false =>
      obtain ⟨_,inside,final⟩ := PCM.op_assoc_left join sum
      exact .cons (.own (fr.span sp) cp (singleRange size pos (post.cell fr parts.1 le true)) inside) tail final
    | true =>
      have els := singleRange size pos (post.cell fr parts.1 le false)
      rw [copy cp] at els join
      cases (PCM.op_unit_left _).symm.trans join
      exact .cons (.copy (fr.span sp) cp (fullRead _ _ _ pos) els) tail sum
  intro s' g' heap log pools move gl
  have glob := (gl.parts sum).2.parts join
  have tail' := (move.caps tl parts.2 glob.2).mono_view le (fun _ _ _ h z => z.mono_view h)
  have write : Ordinary p.wordWidth s (resumed t next) r l off bs s'.heap m := by rw [heap]; exact wr
  have sp' : Span p s'.heap.raw tg.inst ty cell lo hi ⟨l,off,off+bs.length⟩ et := by
    rw [heap]; exact fr.span sp
  have els (ex : Bool) : Prov.TagRangeLive p s' g' (Provenance.put bm l off (enc.labels p.wordWidth bs))
      t.tid t.frameId v ex (Prov.ByteIn s'.heap.raw (slotRange l off (off+bs.length) (.share .one)))
      ⟨l,off,off+bs.length⟩ et inner := by
    refine .cons size pos (leaf.tag write size log slotCover glob.1 ?_) .nil (PCM.op_unit_right _)
    intro e pd arm _ sat own entry caps
    refine ⟨?_,?_,move.entry (entry.mono_view le),
      (move.caps caps parts.1 glob.1).mono_view le (fun _ _ _ h z => z.mono_view h)⟩
    · rw [heap,pools,log]; exact fr.entry sat
    rw [heap,pools,log,move.atoms]; exact (fr.owned own).mono le
  apply Prov.TagCapListWith.of_perm _ (projectCaps perm.symm)
  rw [List.map_cons]
  cases cp : ty.isCopy p.schema p.packs with
  | false =>
    obtain ⟨_,inside,final⟩ := PCM.op_assoc_left join sum
    exact .cons (.memOwn sp' cp (els true) inside) tail' final
  | true =>
    have e := els false
    rw [copy cp] at e join
    cases (PCM.op_unit_left _).symm.trans join
    exact .cons (.memCopy sp' cp (fullRead _ _ _ pos) e) tail' sum

private theorem separateTags {c : Nat} (wf : CtxWf z)
    (bind : z.bindC j (.mem ty c lo hi full) = some x)
    (spent : Consumption g a x y inner tok)
    (tail : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (z.liveCaps.map Prod.snd) rest) :
    ∃ cs rem, y.liveCaps.Perm ((j,CapTy.mem ty c lo hi full)::cs) ∧
      Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (cs.map Prod.snd) rem ∧
      PCM.op inner rem = some rest ∧ EditOk z y := by
  have edit := EditOk.bind wf bind True.intro
  have eq := Ctx.bindC_liveCaps bind wf.floor
  cases tok with
  | none =>
    obtain ⟨rfl,rfl⟩ := spent
    rw [eq]
    exact ⟨_,_,.refl _,tail,PCM.op_unit_left _,edit⟩
  | some d =>
    obtain ⟨k,ps,pv,e,rfl,tk,_,ref⟩ := spent
    have old := (from_bind wf bind (Ctx.take_inv tk).1).resolve_left (by intro bad; cases bad)
    obtain ⟨cs,perm⟩ := removeOne (Ctx.mem_liveCaps.mpr old)
    have order := Ctx.take_liveCaps tk
    rw [eq] at order
    have next := ((order.symm.trans (.cons _ perm)).trans (.swap ..)).cons_inv
    cases tail.of_perm (projectCaps perm) with
    | cons hd tl op =>
      cases hd with
      | other _ _ _ bad => cases bad
      | pack other =>
        cases Phi.sameEntry ref other rfl
        exact ⟨cs,_,next,tl,op,edit.trans (.take tk True.intro)⟩

private theorem putProv
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx (.put r one cap j ts feat vs tok) = some y)
    (expr : t.expr = .step (.mem (.put r one cap j ts feat vs tok)) next) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.put r one cap j ts feat vs tok) := by
  have ctx := sch.ctx
  obtain ⟨⟨ty,dep,po,x⟩,accessed,inp⟩ := option_bind_some edge
  obtain ⟨rfl,rfl,auth,cell,lo,hi,l,off,n,z,atR,tk,bind⟩ := mutate ctx accessed
  obtain ⟨dst,et,_,sp,_⟩ := putSite ctx (frameFactor sch) atR tk
  have wf := Ctx.take_wf ctx.act.context tk
  have same (k) : x.val k = tg.ctx.val k := by
    rw [Ctx.val,(Ctx.bindC_inv bind).2.2.1,Ctx.take_preserves_vs tk]; rfl
  have old : ∀ d k ps v, x.cap d = some (.packCap k ps v) → tg.ctx.cap d = some (.packCap k ps v) :=
    fun _ _ _ _ hit => takeOld tk ((from_bind wf bind hit).resolve_left (by intro bad; cases bad))
  have tags := sch.tags inv
  obtain ⟨h,m,bs,et',inner,vals,len,wr,run,res,spent,copy,args,leaf⟩ :=
    dataWrite ctx sch.wf.verified tags atR dst auth same old inp
  cases sp.2.1.symm.trans res
  subst n
  obtain ⟨_,rest,hd,tail,op⟩ := extractTag tk tags.1
  cases hd with
  | other den =>
    cases Option.some.inj (den.symm.trans (uninit sp.1 atR.pos ty _ _))
    obtain ⟨cs,rem,perm,tail',join,edit⟩ := separateTags wf bind spent tail
    obtain ⟨_,pr,hole⟩ := protect sch Perm.exclusive_uninit (fun _ _ h => nomatch h) op
    obtain ⟨fw,sum,fpu⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _) op
    have safe : Safe tg.frameWorld fw := Safe.frame (safe_range (fun _ => ChangeAt.init)) op sum
    refine cellData sch inv pr hole wr run ?_ leaf (cellAccess sch atR.pos (.inr rfl) ⟨_,op⟩)
      safe fpu ((EditOk.take tk True.intro).trans edit) ?_ sp
      ((resolvedSize sp.2.1 p.schema).trans atR.size) atR.pos copy perm tail' join sum
    · unfold Prov.StepEncoding
      rw [expr]
      exact ⟨ft,ty,vals,ctx.func,⟨_,_,_,atR.table⟩,args,rfl⟩
    intro d v hit
    have oldCap : x.cap d = some v := by
      cases tok with
      | none => rw [spent.1]; exact hit
      | some =>
        obtain ⟨_,_,_,_,_,use,_⟩ := spent
        exact takeOld use hit
    rcases from_bind wf bind oldCap with rfl|prior
    · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
      exact cl
    exact ctx.act.capsClosed _ _ (takeOld tk prior)

private theorem storeCellProv {cell}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (inv : Prov.ProvInv p types env s g bm zs)
    (atR : Site p ft g s (resumed t next) tg.toActivation r ty (.cell cell) lo hi l off bs.length)
    (cp : ty.isCopy p.schema p.packs = true)
    (get : tg.ctx.cap cap = some (.mem ty cell lo hi full))
    (resolve : resolveElem tg.inst.poolId ty = some et)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (run : WriteRun p.wordWidth ft s (resumed t next) r vs h m l off bs.length)
    (step : Prov.StepEncoding p types t enc)
    (leaf : Leaf p s g bm (resumed t next) et .empty enc bs) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.store r one cap ts feat vs) := by
  obtain ⟨cs,perm⟩ := removeOne (Ctx.mem_liveCaps.mpr get)
  cases (sch.tags inv).1.of_perm (projectCaps perm) with
  | cons hd tail op =>
    cases hd with
    | other _ _ _ bad => cases bad
    | memOwn _ lin => cases lin.symm.trans cp
    | memCopy sp _ rd _ =>
      cases Option.some.inj (sp.1.symm.trans (atR.cell _ rfl))
      cases Option.some.inj (sp.2.1.symm.trans resolve)
      cases Option.some.inj (rd.symm.trans (fullRead _ _ _ atR.pos))
      obtain ⟨_,pr,hole⟩ := protect sch Perm.exclusive_share_one (fun _ _ h => nomatch h) op
      exact cellData sch inv pr hole wr run step leaf (cellAccess sch atR.pos (.inl rfl) ⟨_,op⟩)
        (fun _ => ChangeAt.same) (PCM.fpu_refl _) ⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩
        sch.ctx.act.capsClosed sp ((resolvedSize sp.2.1 p.schema).trans atR.size)
        atR.pos (fun _ => rfl) perm tail (PCM.op_unit_left _) op

private theorem putTagProv {arm src dst}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx (.putTag k arm r one src dst) = some y)
    (expr : t.expr = .step (.mem (.putTag k arm r one src dst)) next) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.putTag k arm r one src dst) := by
  have ctx := sch.ctx
  obtain ⟨h,u,ev,cl,l,start,off,n,cap,old,new,_,z,run,tag,_,_,live,res,_,_,_,
    ⟨cell,lo,hi,tk,rfl,bind,stop,br⟩,rfl,rfl⟩ := putTagAt ctx (frameFactor sch) edge
  have wf := Ctx.take_wf ctx.act.context tk
  have edit := (EditOk.take tk True.intro).trans (EditOk.bind wf bind True.intro)
  have closed : ∀ j v, y.cap j = some v → v.closedIn tg.ctx.names = true := by
    intro j v hit
    rcases from_bind wf bind hit with rfl|prior
    · have cl := ctx.act.capsClosed _ _ (Ctx.take_inv tk).1
      exact cl
    exact ctx.act.capsClosed _ _ (takeOld tk prior)
  obtain ⟨_,rest,hd,tail,op⟩ := extractTag tk (sch.tags inv).1
  cases hd with
  | other den =>
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨_,_,out⟩ := option_bind_some den
    rcases tag with ⟨rfl,_,_,rfl,rfl,rfl⟩ | ⟨pos,_,m,wr,rfl,rfl⟩
    · cases out
      have tags : Tags p s g bm (resumed t next) tg.frameWorld (resumed t next) y tg.inst := by
        refine ⟨?_,?_⟩
        · rw [live,List.map_cons]
          cases res with
          | flat den sat link =>
            refine .cons (.tag den sat link br ?_ ?_) tail op
            · intro _ a b; exact False.elim (Nat.not_lt_of_ge a b)
            intro bad; cases bad
        unfold Ctx.val; rw [edit.vs]; exact (sch.tags inv).2
      have up := finishRead edit (beginRead ctx edit closed tags.1.toCapListVis)
      have ins := installSame sch up rfl ⟨ctx.views.release,ctx.views.current,ctx.views.acquire⟩
      refine keepResult sch (run limit c) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
        (Flow.identical ..)
        ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,?_,
          (by rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e),by intros; contradiction⟩
        (sameResult sch inv ins rfl up.same tags)
      rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
    have ne : ¬ (n == 0) = true := fun eq => Nat.ne_of_gt pos (Nat.beq_eq.mp eq)
    rw [ite_eq_right ne] at res out
    cases out
    have len := encodeBytesNat_length n arm
    rw [← len] at op
    obtain ⟨_,pr,hole⟩ := protect sch Perm.exclusive_uninit (fun _ _ h => nomatch h) op
    have fr := hole.frame ctx wr
    rw [len] at op
    obtain ⟨fw,sum,fpu⟩ := PCM.fpu_frame (WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _) op
    have safe : Safe tg.frameWorld fw := Safe.frame (safe_range (fun _ => ChangeAt.init)) op sum
    refine cellResult sch inv pr hole wr (run limit c) len ?_ (.plain _)
      (cellAccess sch pos (.inr rfl) ⟨_,op⟩) safe fpu edit closed ?_ ?_
    · unfold Prov.StepEncoding; rw [expr]
    · rw [live,List.map_cons]
      exact .cons res ((fr.caps tail.toCapListVis pr.localPart).map_R (View.left _ _)
        (fun _ z => z.mono (View.left _ _))) sum
    intro s' g' heap log pools move gl
    rw [live,List.map_cons]
    refine .cons ?_ ((move.caps tail pr.localPart (gl.parts sum).2).mono_view (View.left _ _)
      (fun _ _ _ h z => z.mono_view h)) sum
    cases res with
    | flat den sat =>
      refine .tag den (by rw [heap]; exact sat) trivial br slotCover ?_
      intro _
      have rd := RawHeap.readBytes_writeBytes wr.write
      rw [len] at rd
      exact ⟨_,by rw [heap]; exact rd,labels⟩

/- The visibility plan remembers the arm after a write. For labels we also
need the disjointness of its discriminant, and evidence that reinterpretation
of plain data can only overlap another plain write. -/
open Shared
namespace Pool

variable {src : ElemTy Nat} {h' : ViewHeap} {b : PoolTable} {o loc pos pid q : Nat}
  {stamp : View} {d : ByteRange} {pe : PoolEntry}
  {ps : List Nat} {cl : ContainerLayout} {arm : ArmLayout}

private abbrev Plain (p : Prog) (u : ElemTy Nat) := SoundnessPureGhost.Plain p.schema u

private def DiscClear (ww : WordWidth) (l o n loc pos : Nat) (cl : ContainerLayout) (tag : Nat) :=
  let d := discRange ww cl.disc tag
  0 < d.2 → Clear (Outside l o n) loc (pos+d.1) (pos+d.1+d.2)

private inductive Track (p : Prog) (h : ViewHeap) (l o n : Nat) (src : ElemTy Nat) :
    Nat → Nat → ElemTy Nat → Prop where
  | clear {x j : Nat} {et : ElemTy Nat} : SafeElem p (Outside l o n) x j et → Track p h l o n src x j et
  | plain {x j : Nat} {et : ElemTy Nat} : Plain p src → Plain p et → Track p h l o n src x j et
  | replace : Track p h l o n src l o src
  | data {x j k : Nat} {ps : List Nat} {cl : ContainerLayout} {tag : Nat} {arm : ArmLayout} :
      p.schema.lookup? k = some cl →
      h.raw.discArm p.wordWidth x j cl.disc = some tag → listGet cl.arms tag = some arm →
      (Plain p (.data k ps) → Plain p src) → DiscClear p.wordWidth l o n x j cl tag →
      (∀ f ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        Track p h l o n src x (j+f.off) u) →
      Track p h l o n src x j (.data k ps)

private def Tracks (p : Prog) (h : ViewHeap) (l o n : Nat) (src : ElemTy Nat)
    (d : ByteRange) (u : ElemTy Nat) :=
  ∀ s, u.byteSize? p.wordWidth p.schema = some s → 0 < s → ∀ j, d.lo ≤ j → j+s ≤ d.hi →
    s ∣ j-d.lo → Track p h l o n src d.loc j u

private theorem plainField {tag} {f : FieldLayout}
    (pl : Plain p (.data k ps)) (get : p.schema.lookup? k = some cl)
    (disc : h.raw.discArm p.wordWidth loc pos cl.disc = some tag) (sel : listGet cl.arms tag = some arm)
    (mem : f ∈ arm.fields) (res : resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some et) :
    Plain p et := by
  cases pl with
  | data look unit one _ fields =>
    cases get.symm.trans look
    rw [unit,RawHeap.discArm] at disc
    cases disc
    rw [one] at sel
    cases sel
    have sub := fields _ mem
    generalize f.ty = ft at res sub
    cases sub with
    | bits => cases res; exact SoundnessPureGhost.Plain.bits
    | data look unit arms pads sub =>
      obtain ⟨_,_,eq⟩ := option_bind_some res
      cases eq
      exact SoundnessPureGhost.Plain.data look unit arms pads sub

private theorem clearDisc {tag} (idx : index p = some env) (lay : layout env cl = true) (sel : listGet cl.arms tag = some arm)
    (safe : Clear (Outside l o n) loc pos (pos+cl.byteSize)) : DiscClear p.wordWidth l o n loc pos cl tag := by
  intro nz
  have eq : discRange p.wordWidth cl.disc 0 = discRange p.wordWidth cl.disc tag := by
    cases hd : cl.disc <;> try rfl
    rw [hd,discRange] at nz
    split at nz
    · rename_i h; rw [Nat.beq_eq.mp h]
    cases nz
  have bd := SoundnessEffect.disc_bound lay sel (by rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]; exact eq) (Nat.ne_of_gt nz)
  exact SoundnessEffect.Clear.sub safe (Nat.le_add_right ..)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left bd _)

private theorem Track.down (tr : Track p h l o n src loc pos (.data k ps))
    (e : Edit p g h h' b l o n src stamp) {tag} (get : p.schema.lookup? k = some cl)
    (disc : h.raw.discArm p.wordWidth loc pos cl.disc = some tag) (sel : listGet cl.arms tag = some arm) :
    DiscClear p.wordWidth l o n loc pos cl tag ∧ ∀ f ∈ arm.fields, ∀ u,
      resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        Track p h l o n src loc (pos+f.off) u := by
  cases tr with
  | replace => exact False.elim (e.leaf _ _ rfl)
  | clear safe =>
    obtain ⟨env,idx,lay⟩ := e.layout _ _ get
    have ok := safe cl.byteSize (by rw [ElemTy.byteSize?,get]; rfl)
    exact ⟨clearDisc idx lay sel ok,fun f m u res =>
      .clear (SoundnessEffect.fields_safe idx lay sel ok f m u res)⟩
  | data look old hit _ clear kids =>
    cases get.symm.trans look
    cases disc.symm.trans old
    cases sel.symm.trans hit
    exact ⟨clear,kids⟩
  | plain srcPl pl =>
    refine ⟨?_,fun _ mem _ res => .plain srcPl (plainField pl get disc sel mem res)⟩
    cases pl with
    | data look unit =>
      cases get.symm.trans look
      dsimp only [DiscClear]; rw [unit]; intro bad; cases bad

private theorem singleTrack {s} (sz : et.byteSize? p.wordWidth p.schema = some s)
    (tr : Track p h l o n src loc j et) : Tracks p h l o n src ⟨loc,j,j+s⟩ et := by
  intro t size _ a lo hi _
  cases sz.symm.trans size
  have eq := Nat.le_antisymm lo (Nat.le_of_add_le_add_right hi)
  change j = a at eq
  subst a
  exact tr

private theorem trackExtend {s} {r : ByteRange} (sz : et.byteSize? p.wordWidth p.schema = some s) (pos : 0 < s)
    (loc : r.loc = d.loc) (lo : d.lo ≤ r.lo) (ord : r.lo ≤ r.hi)
    (start : (r.lo-d.lo)%s = 0) (len : (r.hi-r.lo)%s = 0)
    (inc : Contains l o n r) (sub : Tracks p h l o n src r et) :
    Tracks p h l o n src d et := by
  intro m size _ j left _ dv
  cases sz.symm.trans size
  have a := Nat.dvd_of_mod_eq_zero start
  have z := addDvd lo ord a (Nat.dvd_of_mod_eq_zero len)
  rcases Nat.lt_or_ge j r.lo with low | low
  · have bd := grid dv a left low
    refine .clear ?_
    intro m eq; cases sz.symm.trans eq
    exact fun _ _ hi bad => Nat.not_lt_of_ge
      (Nat.le_trans bd (Nat.le_trans inc.2.1 bad.2.1)) hi
  rcases Nat.lt_or_ge j r.hi with high | high
  · have rest := Nat.dvd_sub dv a
    rw [minus lo] at rest
    rw [← loc]; exact sub _ sz pos j low (grid dv z left high) rest
  refine .clear ?_
  intro m eq; cases sz.symm.trans eq
  exact fun _ le _ bad => Nat.not_lt_of_ge (Nat.le_trans inc.2.2 (Nat.le_trans high le)) bad.2.2

private theorem field {tag s} {f : FieldLayout}
    (e : Edit p g h h' b l o n src stamp)
    (look : p.schema.lookup? k = some cl) (disc : h.raw.discArm p.wordWidth loc j cl.disc = some tag)
    (sel : listGet cl.arms tag = some arm) (mem : f ∈ arm.fields)
    (res : resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some et)
    (sz : et.byteSize? p.wordWidth p.schema = some s)
    (inc : Contains l o n ⟨loc,j+f.off,j+f.off+s⟩)
    (tr : Track p h l o n src loc (j+f.off) et) : Track p h l o n src loc j (.data k ps) := by
  obtain ⟨env,idx,lay⟩ := e.layout _ _ look
  obtain ⟨_,len,atF,part⟩ := geometry_sound (layout_arm lay sel).1
  obtain ⟨rfl,_⟩ := SoundnessPureGhost.fields_index idx len atF
  have pw : (arm.fields.map (spanOf p) ++
      (arm.pads ++ discPieces (discRange p.wordWidth cl.disc tag))).Pairwise Apart := by
    rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]
    exact part.disjoint
  obtain ⟨sep,cross⟩ := separate pw
  refine .data look disc sel ?_ ?_ ?_
  · intro pl
    have sub := plainField pl look disc sel mem res
    cases tr with
    | clear safe =>
      exact False.elim (safe _ sz o inc.2.1 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right e.pos)
        inc.2.2) ⟨inc.1.symm,Nat.le_refl _,Nat.lt_add_of_pos_right e.pos⟩)
    | plain srcPl => exact srcPl
    | replace => exact sub
    | data _ _ _ up => exact up sub
  · intro nz
    have dis := cross (spanOf p f) (mem_map_of_mem _ mem) (discRange p.wordWidth cl.disc tag)
      (List.mem_append.mpr (.inr (by rw [discPieces,ite_eq_right (Nat.ne_of_gt nz)]; exact .head _)))
    rw [spanEq res sz] at dis
    exact untouched inc dis
  intro a ma u ru
  rcases apart sep mem ma with eq | dis
  · subst a
    cases res.symm.trans ru
    exact tr
  refine .clear ?_
  intro z size
  rw [spanEq res sz,spanEq ru size] at dis
  exact untouched inc dis

private theorem ascend (e : Edit p g h h' b l o n src stamp) {r u}
    (der : RwDerived p h.raw d et r u) (inc : Contains l o n r)
    (sub : Tracks p h l o n src r u ∧ (Plain p u → Plain p src)) :
    Tracks p h l o n src d et ∧ (Plain p et → Plain p src) := by
  induction der with
  | refl => exact sub
  | subrange sz pos loc lo ord _ start len =>
    exact ⟨trackExtend sz pos loc lo ord start len inc sub.1,sub.2⟩
  | trans _ second left right => exact left (contains second inc) (right inc sub)
  | pod pod pod' _ _ _ _ _ _ _ _ _ =>
    have plain := sub.2 (SoundnessPureGhost.plain_of_pod pod').1
    exact ⟨fun _ _ _ _ _ _ _ => .plain plain (SoundnessPureGhost.plain_of_pod pod).1,fun _ => plain⟩
  | @field R r t ps cl tag arm f u s look ar size disc sel mem res sz pos bound eq =>
    subst r
    have root : (ElemTy.data t ps).byteSize? p.wordWidth p.schema = some cl.byteSize :=
      by rw [ElemTy.byteSize?,look]; rfl
    have plan := sub.1 _ sz pos _ (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.sub_self]; exact Nat.dvd_zero _)
    have rebuilt := field e look disc sel mem res sz inc plan
    have eq : R = ⟨R.loc,R.lo,R.lo+cl.byteSize⟩ := by rw [← size]
    exact ⟨eq.symm ▸ singleTrack root rebuilt,fun pl => sub.2 (plainField pl look disc sel mem res)⟩

private def Trace (p : Prog) (h : ViewHeap) (l o n : Nat) (src : ElemTy Nat)
    (d : ByteRange) (u : ElemTy Nat) :=
  Tracks p h l o n src d u ∧
  (Plain p u → Plain p src ∨ Clear (Outside l o n) d.loc d.lo d.hi)

private theorem roots (e : Edit p g h h' b l o n src stamp)
    (tab : PoolTableWf p h g.log g.pools g.atoms g.globalWorld)
    (get : g.pools.find? pid = some pe) (md : pe.mode = .rw) (on : pe.alive = true)
    (back : PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,o,o+n⟩ src v) :
    ∀ r ∈ pe.rwSlices, Trace p h l o n src r.toByteRange r.ty := by
  have entries := tab.entries _ _ get
  have dyn := back.dynamic pe get on
  rw [md] at entries dyn
  obtain ⟨z,mem,path⟩ := dyn.2.1 (Nat.lt_add_of_pos_right e.pos)
  have inc : Contains l o n ⟨l,o,o+n⟩ := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  have bound := contains path inc
  intro r mr
  have sub := (ascend e path inc ⟨singleTrack e.size .replace,id⟩)
  by_cases overlap : r.loc = l ∧ r.lo < o+n ∧ o < r.hi ∧ r.lo < r.hi
  · have same := poolRoot entries.2.2.1 mem mr (x := l) (j := max o r.lo)
      ⟨bound.1,Nat.le_trans bound.2.1 (Nat.le_max_left ..),Nat.lt_of_lt_of_le
        (Nat.max_lt.mpr ⟨Nat.lt_add_of_pos_right e.pos,overlap.2.1⟩) bound.2.2⟩
      ⟨overlap.1,Nat.le_max_right ..,Nat.max_lt.mpr ⟨overlap.2.2.1,overlap.2.2.2⟩⟩
    subst r; exact ⟨sub.1,fun pl => .inl (sub.2 pl)⟩
  have clear : Clear (Outside l o n) r.loc r.lo r.hi := by
    intro i left right bad
    exact overlap ⟨bad.1.symm,Nat.lt_of_le_of_lt left bad.2.2,
      Nat.lt_of_le_of_lt bad.2.1 right,Nat.lt_of_le_of_lt left right⟩
  refine ⟨?_,fun _ => .inr clear⟩
  intro s sz _ j lo hi _
  refine .clear ?_
  intro m size; cases sz.symm.trans size
  exact SoundnessEffect.Clear.sub clear lo hi

private theorem Track.raw (tr : Track p h l o n src loc pos et) (pl : Plain p et) :
    Plain p src ∨ SafeElem p (Outside l o n) loc pos et := by
  cases tr with
  | clear safe => exact .inr safe
  | plain srcPl => exact .inl srcPl
  | replace => exact .inl pl
  | data _ _ _ up => exact .inl (up pl)

private theorem descend (e : Edit p g h h' b l o n src stamp) {r u}
    (der : RwDerived p h.raw d et r u) (tr : Trace p h l o n src d et) :
    Trace p h l o n src r u := by
  induction der with
  | refl => exact tr
  | @subrange R r u s sz pos loc lo lt hi start len =>
    refine ⟨?_,fun pl => (tr.2 pl).imp_right (fun clear => by rw [loc]; exact SoundnessEffect.Clear.sub clear lo hi)⟩
    intro m size _ a left right dv
    cases sz.symm.trans size
    rw [loc]
    exact tr.1 _ sz pos a (Nat.le_trans lo left) (Nat.le_trans right hi)
      (addDvd lo left (Nat.dvd_of_mod_eq_zero start) dv)
  | pod cp cp' loc lo lt hi al mod sz pos len =>
    rcases tr.2 (SoundnessPureGhost.plain_of_pod cp).1 with raw | clear
    · exact ⟨fun _ _ _ _ _ _ _ => .plain raw (SoundnessPureGhost.plain_of_pod cp').1,fun _ => .inl raw⟩
    refine ⟨?_,fun _ => .inr (by rw [loc]; exact SoundnessEffect.Clear.sub clear lo hi)⟩
    intro m size _ a left right _
    rw [loc]
    refine .clear ?_
    intro z eq; cases size.symm.trans eq
    exact SoundnessEffect.Clear.sub clear (Nat.le_trans lo left) (Nat.le_trans right hi)
  | @field R r t ps cl tag arm f u s decl ar size disc sel mem res sz pos bound eq =>
    have positive : 0 < cl.byteSize :=
      Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_left _ _) bound)
    have root := tr.1 cl.byteSize (by rw [ElemTy.byteSize?,decl]; rfl) positive R.lo
      (Nat.le_refl _) (Nat.le_of_eq size.symm) (by rw [Nat.sub_self]; exact Nat.dvd_zero _)
    have child := (root.down e decl disc sel).2 f mem u res
    subst r
    exact ⟨singleTrack sz child,fun pl => (child.raw pl).imp_right (fun safe => safe s sz)⟩
  | trans _ _ left right => exact right (left tr)

private def Route (p : Prog) (h h' : ViewHeap) (l o n : Nat) (src : ElemTy Nat)
    (stamp v : View) (loc pos : Nat) (et : ElemTy Nat) :=
  SafeElem p (Outside l o n) loc pos et ∨
    stamp.le v ∧ et.isCopy p.schema p.packs = true ∧
    Plan p h h' l o n src loc pos et ∧ Track p h l o n src loc pos et

private def Routes (p : Prog) (h h' : ViewHeap) (l o n : Nat) (src : ElemTy Nat)
    (stamp v : View) (d : ByteRange) (et : ElemTy Nat) :=
  ∀ s, et.byteSize? p.wordWidth p.schema = some s → 0 < s → ∀ j, d.lo ≤ j → j+s ≤ d.hi →
    s ∣ j-d.lo → Route p h h' l o n src stamp v d.loc j et

private theorem clearRoutes (clear : Clear (Outside l o n) d.loc d.lo d.hi) :
    Routes p h h' l o n src stamp v d et := by
  intro s sz _ a lo hi _
  refine .inl ?_
  intro z eq; cases sz.symm.trans eq
  exact SoundnessEffect.Clear.sub clear lo hi

private theorem Route.raw (rt : Route p h h' l o n src stamp v loc pos et) (pl : Plain p et) :
    Plain p src ∨ SafeElem p (Outside l o n) loc pos et :=
  rt.elim Or.inr (fun a => a.2.2.2.raw pl)

private theorem Route.down (rt : Route p h h' l o n src stamp v loc pos (.data k ps))
    (e : Edit p g h h' b l o n src stamp) {tag} (get : p.schema.lookup? k = some cl)
    (disc : h.raw.discArm p.wordWidth loc pos cl.disc = some tag) (sel : listGet cl.arms tag = some arm) :
    h'.raw.discArm p.wordWidth loc pos cl.disc = some tag ∧ DiscClear p.wordWidth l o n loc pos cl tag ∧
    ∀ f ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
      Route p h h' l o n src stamp v loc (pos+f.off) u := by
  rcases rt with safe | ⟨le,cp,plan,tr⟩
  · obtain ⟨env,idx,lay⟩ := e.layout _ _ get
    have ok := safe cl.byteSize (by rw [ElemTy.byteSize?,get]; rfl)
    exact ⟨(e.disc idx lay sel ok).trans disc,clearDisc idx lay sel ok,fun f m u res =>
      .inl (SoundnessEffect.fields_safe idx lay sel ok f m u res)⟩
  obtain ⟨after,kids⟩ := plan.down e get disc sel
  obtain ⟨clear,more⟩ := tr.down e get disc sel
  exact ⟨after,clear,fun f mem u res => .inr ⟨le,
    copyField cp get (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) mem res,
    kids f mem u res,more f mem u res⟩⟩

private structure Shift (p : Prog) (s s' : ConcState) (g : ConcGhost) (bm bm' : ByteMap)
    (rest : WorldPerm) (pid l o n : Nat) (src : ElemTy Nat) (stamp : View) : Prop
    extends Shared.Frame p g s.heap s'.heap rest pid l o n src stamp where
  nonzero : pid ≠ 0
  trace : ∀ pe, g.pools.find? pid = some pe → ∀ r ∈ pe.rwSlices, Trace p s.heap l o n src r.toByteRange r.ty
  heapTags : RealizesHeap p.wordWidth s'.heap.raw bm'
  outside : ∀ x j, Outside l o n x j → bm'.find? (x,j) = bm.find? (x,j)
  inside : Plain p src → ∀ j, o ≤ j → j < o+n → ∃ d, bm'.find? (l,j) = some (.raw d)
  new : ∀ tid fr v ex cover, stamp.le v → (∀ j, o ≤ j → j < o+n → cover l j) →
    Prov.TagElemWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
      tid fr v ex cover l o src .empty

variable (f : Shift p s s' g bm bm' rest pid l o n src stamp)
include f

private theorem Shift.plain {len}
    (pl : PlainAt (Prov.Book bm []) s.heap.raw loc pos len)
    (safe : Plain p src ∨ Clear (Outside l o n) loc pos (pos+len)) :
    PlainAt (Prov.Book bm' []) s'.heap.raw loc pos len := by
  obtain ⟨xs,read,tags⟩ := pl
  obtain ⟨ys,rd⟩ := f.edit.defined _ _ _ _ read
  refine ⟨ys,rd,?_⟩
  intro j d atD
  have lt := (List.getElem?_eq_some_iff.mp atD).1
  rw [List.length_map,Provenance.readSize rd] at lt
  have raw : ∃ x, bm'.find? (loc,pos+j) = some (.raw x) := by
    by_cases ov : l = loc ∧ o ≤ pos+j ∧ pos+j < o+n
    · rcases safe with plain | clear
      · rw [← ov.1]; exact f.inside plain _ ov.2.1 ov.2.2
      exact False.elim (clear _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt pos) ov)
    have bound : j < xs.length := by rw [Provenance.readSize read]; exact lt
    refine ⟨xs[j],(f.outside _ _ ov).trans (tags j _ ?_)⟩
    rw [List.getElem?_map,List.getElem?_eq_getElem bound]; rfl
  obtain ⟨x,hit⟩ := raw
  have rel := f.heapTags loc (pos+j)
  rw [hit,Placement.Provenance.readCell rd j lt] at rel
  rw [List.getElem?_map] at atD
  generalize ys[j]? = oy at rel atD
  cases rel with
  | some ok => cases ok; cases atD; exact hit

private theorem Shift.labels {ds : List ByteVal}
    (safe : Clear (Outside l o n) loc pos (pos+ds.length))
    (tags : (Prov.Book bm []).range loc pos ds) : (Prov.Book bm' []).range loc pos ds := by
  intro j d atD
  have lt := (List.getElem?_eq_some_iff.mp atD).1
  exact (f.outside _ _ (safe _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt pos))).trans (tags _ _ atD)

private theorem Shift.byte {k} (hit : Prov.ByteIn s.heap.raw w loc k) :
    Prov.ByteIn s'.heap.raw w loc k := by
  rcases hit with ⟨_,get,st⟩ | rd
  · obtain ⟨b,hb,eq⟩ := f.patch.block _ _ get
    exact .inl ⟨b,hb,eq.static.trans st⟩
  exact .inr rd

private theorem Shift.slot {k} (keep : Keep rest pid stamp v w)
    (hit : Prov.ByteIn s.heap.raw w loc k) : Outside l o n loc k := by
  rcases hit with ⟨_,get,st⟩ | rd
  · exact f.patch.staticBlock _ _ get st _
  exact f.patch.slot _ keep.fac _ _ (.inl rd)

private theorem Shift.pack {ex cover idx e pd a rs xs}
    (bytes : ∀ k, pos ≤ k → k < pos + rs.length * p.wordWidth.byteWidth → cover loc k)
    (hit : listGet g.log idx = some e) (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd a)
    (dom : DomPoolsAt g.pools v ps e.pools)
    (eq : ex = true → pd.isCopy = false → ps = e.pools)
    (disc : StoredDisc rs pd.disc) (count : rs.length = pd.slotCount)
    (slots : s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some xs)
    (read : s.heap.raw.readBytes loc pos (rs.length * p.wordWidth.byteWidth) = some xs)
    (tags : (Prov.Book bm []).range loc pos (Provenance.slotData p.wordWidth rs e.slotVals))
    (glob : Prov.Factor e.innerWorld g.globalWorld)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (entry : Prov.EntryValProv p s g bm v e)
    (caps : Keep rest pid stamp v e.innerWorld →
      Prov.TagCapListWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
        tid fr v e.armInst (e.caps a) e.innerWorld)
    (keep : Keep rest pid stamp v e.innerWorld)
    (rt : Route p s.heap s'.heap l o n src stamp v loc pos (.pack e.pid ps rs)) :
    Prov.TagElemWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
      tid fr v ex cover loc pos (.pack e.pid ps rs) e.innerWorld := by
  have clear (safe : SafeElem p (Outside l o n) loc pos (.pack e.pid ps rs)) :
      Prov.TagElemWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
        tid fr v ex cover loc pos (.pack e.pid ps rs) e.innerWorld := by
    have out := safe _ rfl
    refine .pack bytes hit ((f.patch.entry sat).mono_pools (fun _ _ => Shared.dom))
      (by rw [dom.eq]; exact DomPoolsAt.refl ..) eq disc count (f.patch.slots slots)
      ((f.patch.read _ _ _ out).trans read) (f.labels ?_ tags) glob (f.owned own) entry (caps keep)
    rw [Provenance.length (Provenance.slotBytes slots),Provenance.readSize read]
    exact out
  rcases rt with safe | ⟨seen,cp,_,tr⟩
  · exact clear safe
  cases tr with
  | clear safe => exact clear safe
  | plain _ bad => cases bad
  | replace =>
    change (p.packs.lookup? e.pid).any PackDecl.isCopy = true at cp
    rw [sat.decl,Option.any_some] at cp
    have sz : rs.length * p.wordWidth.byteWidth = n := Option.some.inj f.edit.size
    rw [sz] at bytes
    rw [sat.cartesian cp]
    exact f.new _ _ _ _ _ seen bytes

omit f in
private theorem Routes.tail {len hi}
    (rt : Routes p h h' l o n src stamp v ⟨loc,pos,hi⟩ et) (size : et.byteSize? p.wordWidth p.schema = some len) :
    Routes p h h' l o n src stamp v ⟨loc,pos+len,hi⟩ et := by
  intro u sz nz j lo bound dv
  cases size.symm.trans sz
  exact rt _ size nz j (Nat.le_trans (Nat.le_add_right ..) lo) bound
    (addDvd (Nat.le_add_right ..) lo (by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_refl _) dv)

/-- Traverse capabilities and their element trees with the old payload
relation. Only pool ranges can supply a route through the edited bytes. -/
private theorem Shift.transport :
    (∀ i cs w, Prov.TagCapListLive p s g bm tid fr v i cs w → Keep rest pid stamp v w →
      Prov.TagCapListWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm) tid fr v i cs w) ∧
    (∀ {ex cover} d u w, Prov.TagRangeLive p s g bm tid fr v ex cover d u w →
      Keep rest pid stamp v w → Routes p s.heap s'.heap l o n src stamp v d u →
      Prov.TagRangeWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
        tid fr v ex cover d u w) := by
  let G := Shared.update g pid stamp
  let R := Prov.EntryValProv p s g bm
  let K := Keep rest pid stamp v
  let one := Route p s.heap s'.heap l o n src stamp v
  let many := Routes p s.heap s'.heap l o n src stamp v
  let caps := fun i c w (_ : Prov.TagCapLive p s g bm tid fr v i c w) =>
    K w → Prov.TagCapWith p s' G bm' R tid fr v i c w
  let lists := fun i cs w (_ : Prov.TagCapListLive p s g bm tid fr v i cs w) =>
    K w → Prov.TagCapListWith p s' G bm' R tid fr v i cs w
  let ranges := fun ex cov d u w (_ : Prov.TagRangeLive p s g bm tid fr v ex cov d u w) =>
    K w → many d u → Prov.TagRangeWith p s' G bm' R tid fr v ex cov d u w
  let owned := fun cov pe d u es w (_ : Prov.TagRoOwnedRange p s g bm R tid fr v cov pe d u es w) =>
    K w → many d u → Prov.TagRoOwnedRange p s' G bm' R tid fr v cov pe d u es w
  let fields := fun ex cov x j ps fs w (_ : Prov.TagFieldsWith p s g bm R tid fr v ex cov x j ps fs w) =>
    K w → (∀ a ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) a.ty = some u →
      one x (j+a.off) u) → Prov.TagFieldsWith p s' G bm' R tid fr v ex cov x j ps fs w
  let elem := fun ex cov x j u w (_ : Prov.TagElemLive p s g bm tid fr v ex cov x j u w) =>
    K w → one x j u → Prov.TagElemWith p s' G bm' R tid fr v ex cov x j u w
  constructor
  all_goals
    first
    | intro _ _ _ tags
      apply Prov.TagCapListWith.rec (motive_1 := caps) (motive_2 := lists) (motive_3 := ranges)
        (motive_4 := owned) (motive_5 := fields) (motive_6 := elem)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tags
    | intro _ _ _ _ _ tags
      apply Prov.TagRangeWith.rec (motive_1 := caps) (motive_2 := lists) (motive_3 := ranges)
        (motive_4 := owned) (motive_5 := fields) (motive_6 := elem)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tags

    · intro i k j c lo hi a n q d w den sat link br bytes pl keep
      exact .tag den (f.patch.flat keep.fac den sat) (f.linked keep den link) br
        (fun k lo hi => f.byte (bytes _ lo hi))
        (fun nz => f.plain (pl nz) (.inr (fun k lo hi => f.slot keep (bytes _ lo hi))))
    · intro i c w den sat link ok keep
      exact .other den (f.patch.flat keep.fac den sat) (f.linked keep den link) ok
    · intro i ty c lo hi q d u w sp cp rd _ ih keep
      exact .memCopy (f.patch.span sp) cp rd
        ((ih Keep.unit (clearRoutes (f.patch.copy keep.fac rd))).mapCover (fun _ _ => f.byte))
    · intro i ty c lo hi d u inner w sp lin _ op ih keep
      exact .memOwn (f.patch.span sp) lin
        ((ih (keep.parts op).2 (clearRoutes (f.patch.range (keep.parts op).1.fac (.inl rfl)))).mapCover
          (fun _ _ => f.byte)) op
    · intro i pr ty c lo hi q d u pid pe sync w den id get md sp cp _ rv disj ih keep
      have safe := f.clearRead keep den id get md sp.1
      exact .reclaimCopy den id (unchanged get (f.other get md) _) md (f.patch.span sp) cp
        (ih Keep.unit (clearRoutes safe)) (f.patch.seen safe rv) disj
    · intro i pr ty c lo hi d u pid pe sync es inner w den id get md sp lin rr rv wv ih keep
      have safe := f.clearRead keep den id get md sp.1
      have sub := f.ro get md rr.toRoOwnedRange
      exact .reclaimOwn den id (unchanged get (f.other get md) _) md (f.patch.span sp) lin
        (ih sub (clearRoutes safe)) (f.patch.seen safe rv) (f.worldVis sub wv)
    · intro i k ps pv e pd a ref sat lin _ own entry ih keep
      exact .pack ref ((f.patch.entry sat).mono_pools (fun _ _ => Shared.dom)) lin (ih keep) (f.owned own) entry
    · intros; exact fun _ => .nil
    · intro i c cs a b w _ _ op ih it keep
      exact .cons (ih (keep.parts op).1) (it (keep.parts op).2) op
    · intros; exact fun _ _ => .nil
    · intro ex cov x j hi u len a b w sz pos _ tl op ih it keep rt
      exact .cons sz pos (ih (keep.parts op).1 (rt len sz pos j (Nat.le_refl _) tl.ordered
        (by rw [Nat.sub_self]; exact Nat.dvd_zero _))) (it (keep.parts op).2 (Routes.tail rt sz)) op
    · intros; exact fun _ _ => .nil
    · intro cov pe x j hi u len e es b w sz pos mem eq iv _ tl op ih it keep rt
      exact .cons sz pos mem eq iv (ih (keep.parts op).1 (rt len sz pos j (Nat.le_refl _) tl.toRange.ordered
        (by rw [Nat.sub_self]; exact Nat.dvd_zero _))) (it (keep.parts op).2 (Routes.tail rt sz)) op
    · intros; exact fun _ _ => .nil
    · intro ex cov x j ps a fs u xw yw w res _ _ op ih it keep kids
      exact .cons res (ih (keep.parts op).1 (kids _ (.head _) _ res))
        (it (keep.parts op).2 (fun _ m => kids _ (.tail _ m))) op
    · intro ex cov x j b a bytes pl _ rt
      exact .bits bytes (f.plain pl ((Route.raw rt SoundnessPureGhost.Plain.bits).imp_right (fun h => h _ rfl)))
    · intro ex cov x j ps rs idx e pd a xs bytes get sat dom eq disc count slots read marks gl own entry _ ih keep rt
      exact f.pack bytes get sat dom eq disc count slots read marks gl own entry ih keep rt
    · intro ex cov x j k ps cl tag arm inner decl len bytes pod disc sel pl _ ih keep rt
      obtain ⟨after,clear,kids⟩ := Route.down rt f.edit decl disc sel
      exact .data decl len bytes (fun cp => f.plain (pod cp)
        ((Route.raw rt (SoundnessPureGhost.plain_of_pod cp).1).imp_right
          (fun h => h _ (by rw [ElemTy.byteSize?,decl]; rfl))))
        after sel (fun nz => f.plain (pl nz) (.inr (clear nz))) (ih keep kids)

private theorem Shift.poolByte {k} (hit : Prov.PoolByteIn s.heap.raw g.pools q loc k) :
    Prov.PoolByteIn s'.heap.raw (publish g.pools pid stamp) q loc k := by
  have move (old : ∃ blk, s.heap.raw.getBlock loc = some blk ∧ blk.isStatic = true) :
      ∃ blk, s'.heap.raw.getBlock loc = some blk ∧ blk.isStatic = true := by
    obtain ⟨_,get,st⟩ := old
    obtain ⟨b,hb,eq⟩ := f.patch.block _ _ get
    exact ⟨b,hb,eq.static.trans st⟩
  rcases hit with ⟨zero,st⟩ | ⟨pe,get,on,rd⟩
  · exact .inl ⟨zero,move st⟩
  refine .inr ⟨_,published get _ _,on,?_⟩
  rw [show (adjust pid stamp q pe).mode = pe.mode from rfl]
  cases md : pe.mode <;> rw [md] at rd
  · exact rd
  rcases rd with st | ⟨z,owner,path,found,alive,rights⟩
  · exact .inl (move st)
  exact .inr ⟨z,_,Shared.dom path,published found _ _,alive,rights⟩

private theorem Shift.remoteByte {k} (ne : q ≠ pid)
    (hit : Prov.PoolByteIn s.heap.raw g.pools q loc k) : Outside l o n loc k := by
  rcases hit with ⟨_,_,get,st⟩ | ⟨pe,get,on,rd⟩
  · exact f.patch.staticBlock _ _ get st _
  cases md : pe.mode <;> rw [md] at rd
  · exact f.patch.slot _ (f.rw get md ne) _ _ (.inl (by rw [rd]; rfl))
  rcases rd with ⟨_,gb,st⟩ | ⟨z,owner,path,found,_,owned⟩
  · exact f.patch.staticBlock _ _ gb st _
  have other : z ≠ pid := by
    rcases (f.follow path (.inr ⟨_,get,on⟩) ne).2 with zero|other
    · exact fun eq => f.nonzero (eq.symm.trans zero)
    exact other
  rcases owned with ⟨rw,slot⟩ | ⟨w,mem,read⟩
  · exact f.patch.slot _ (f.rw found rw other) _ _ (.inl (by rw [slot]; rfl))
  exact f.patch.slot _ (f.world (v := .empty) found other mem).fac _ _ (.inl read)

private theorem Shift.keepInner (old : Prov.PoolInner g.pools q inner) :
    Prov.PoolInner (publish g.pools pid stamp) q inner ∧ Keep rest pid stamp v inner := by
  rcases old with ⟨eq,rfl⟩ | ⟨pe,get,on,fr⟩
  · exact ⟨.inl ⟨eq,rfl⟩,Keep.unit⟩
  have eq : (adjust pid stamp q pe).mode = pe.mode := rfl
  cases md : pe.mode <;> rw [md] at fr
  · rw [fr]
    exact ⟨.inr ⟨_,published get _ _,on,by rw [eq,md]⟩,Keep.unit⟩
  exact ⟨.inr ⟨_,published get _ _,on,by rw [eq,md]; exact Shared.frozen fr⟩,f.hidden fr⟩

private theorem Shift.der (old : Prov.PoolRwDerived p s.heap.raw g.pools q d et) :
    Prov.PoolRwDerived p s'.heap.raw (publish g.pools pid stamp) q d et := by
  intro nz pe' found on md lt
  obtain ⟨pe,get,rfl⟩ := Shared.prior found
  obtain ⟨z,mem,path⟩ := old nz pe get on md lt
  refine ⟨z,mem,?_⟩
  by_cases ne : q = pid
  · subst q; exact (f.edit.descend path ((f.writer _ get).2.2.2 z mem)).1
  have sat := f.root get md on mem
  exact (f.patch.derived path (fun k lo hi => f.patch.slot _ (f.rw get md ne)
    _ _ (.inl (by rw [sat.covered k lo hi]; rfl)))).1

private theorem Shift.remoteRange (ne : q ≠ pid) (fac : Prov.PoolInner g.pools q inner)
    (tags : Prov.TagRangeLive p s g bm 0 0 v false (Prov.PoolByteIn s.heap.raw g.pools q) d et inner) :
    Prov.TagRangeWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
      0 0 v false (Prov.PoolByteIn s'.heap.raw (publish g.pools pid stamp) q) d et inner := by
  have safe : Clear (Outside l o n) d.loc d.lo d.hi :=
    fun k lo hi => f.remoteByte ne (tags.covered _ lo hi)
  exact (f.transport.2 _ _ _ tags (f.keepInner fac).2 (clearRoutes safe)).mapCover (fun _ _ => f.poolByte)

private theorem Shift.writerRange
    (get : g.pools.find? pid = some pe)
    (le : stamp.le v)
    (der : Prov.PoolRwDerived p s.heap.raw g.pools pid d et)
    (tags : Prov.TagRangeLive p s g bm 0 0 v false (Prov.PoolByteIn s.heap.raw g.pools pid) d et inner)
    (keep : Keep rest pid stamp v inner) :
    Prov.TagRangeWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
      0 0 v false (Prov.PoolByteIn s'.heap.raw (publish g.pools pid stamp) pid) d et inner := by
  suffices Routes p s.heap s'.heap l o n src stamp v d et from
    (f.transport.2 _ _ _ tags keep this).mapCover (fun _ _ => f.poolByte)
  intro z sz pos j lo hi dv
  obtain ⟨md,on,_,plans⟩ := f.writer _ get
  have lt := Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) hi)
  obtain ⟨a,mem,path⟩ := der f.nonzero pe get on md lt
  have tr := descend f.edit path (f.trace _ get a mem)
  exact .inr ⟨le,derivedCopy path (f.root get md on mem).copy,
    (f.edit.descend path (plans a mem)).2 z sz pos j lo hi dv,tr.1 z sz pos j lo hi dv⟩

private theorem Shift.pool
    (fac : Prov.PoolInner g.pools q inner) (wv : WorldVisible s.heap inner v)
    (rv : RangeVisible s.heap d (Prov.poolView g.pools q v))
    (der : Prov.PoolRwDerived p s.heap.raw g.pools q d et)
    (tags : Prov.TagRangeLive p s g bm 0 0 (Prov.poolView g.pools q v) false
      (Prov.PoolByteIn s.heap.raw g.pools q) d et inner) :
    Prov.PoolInner (publish g.pools pid stamp) q inner ∧ WorldVisible s'.heap inner v ∧
    RangeVisible s'.heap d (Prov.poolView (publish g.pools pid stamp) q v) ∧
    Prov.PoolRwDerived p s'.heap.raw (publish g.pools pid stamp) q d et ∧
    Prov.TagRangeWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm)
      0 0 (Prov.poolView (publish g.pools pid stamp) q v) false
      (Prov.PoolByteIn s'.heap.raw (publish g.pools pid stamp) q) d et inner := by
  refine ⟨(f.keepInner (v := v) fac).1,f.worldVis (f.keepInner fac).2 wv,?_⟩
  by_cases eq : q = pid
  · subst q
    obtain ⟨pe,get⟩ : ∃ pe, g.pools.find? pid = some pe := by
      rcases fac with ⟨bad,_⟩ | ⟨pe,get,_⟩
      · exact False.elim (f.nonzero bad)
      exact ⟨pe,get⟩
    obtain ⟨md,_,prev,_⟩ := f.writer _ get
    have nz : ¬ (pid == 0) = true := fun z => f.nonzero (Nat.beq_eq.mp z)
    have before : Prov.poolView g.pools pid v = pe.lastWriteView.join v := by
      unfold Prov.poolView; rw [ite_eq_right nz,get]; dsimp only; rw [md]
    have after : Prov.poolView (publish g.pools pid stamp) pid v = stamp.join v := by
      unfold Prov.poolView
      rw [ite_eq_right nz,published get,adjust,ite_eq_left rfl]; dsimp only; rw [md]
    rw [before] at tags rv
    rw [after]
    have le := View.join_mono_left prev v
    exact ⟨f.after rv le (View.left _ _),f.der der,
      f.writerRange get (View.left _ _) der (tags.mono_view le (fun _ _ _ h z => z.mono_view h))
        (f.keepInner fac).2⟩
  have view : Prov.poolView (publish g.pools pid stamp) q v = Prov.poolView g.pools q v := by
    rcases fac with ⟨rfl,_⟩ | ⟨_,get,_⟩
    · rfl
    unfold Prov.poolView; rw [unchanged get eq,get]
  rw [view]
  exact ⟨f.patch.seen (fun k lo hi => f.remoteByte eq (tags.covered _ lo hi)) rv,
    f.der der,f.remoteRange eq fac tags⟩

private theorem Shift.frozenPack {e}
    (old : Prov.FrozenPackProv p s g bm v q e) :
    Prov.FrozenPackProvWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm) v q e := by
  obtain ⟨_,_,decl,arm,frz,wv,entry,caps⟩ := old
  exact ⟨_,_,decl,arm,Shared.frozen frz,f.worldVis (f.hidden frz) wv,entry,
    f.transport.1 _ _ _ caps (f.hidden frz)⟩

private theorem Shift.valueStep {cur eff ty z}
    (old : Prov.ValProv p s g bm i cur eff ty z) :
    Prov.ValProvWith p s' (Shared.update g pid stamp) bm' (Prov.EntryValProv p s g bm) i cur eff ty z := by
  cases ty with
  | ptr _ owner _ _ =>
    cases owner <;> cases z <;> try exact True.intro
    intro q lo hi u key live a b eq
    obtain ⟨same,_,fac,wv,rv,der,tags⟩ := old q lo hi u key (wasLive live) a b eq
    exact ⟨same,_,f.pool fac wv rv der tags⟩
  | closure =>
    cases z <;> try exact True.intro
    intro q key live
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,wv,rv,der,tags⟩ :=
      old q key (wasLive live)
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,f.pool fac wv rv der tags⟩
  | packTag _ _ _ owner =>
    cases owner <;> cases z <;> try exact old
    exact fun q j en key live id get => f.frozenPack (old q j en key (wasLive live) id get)
  | packSlot _ _ _ _ _ owner =>
    cases owner
    · exact old
    exact fun q j en key live id get => f.frozenPack (old q j en key (wasLive live) id get)
  | _ => exact True.intro

/-- The newly stored package already belongs to the old relation. Using
that relation as a post-fixed point also covers cycles through this pool. -/
private theorem Shift.entryTag {e} (old : Prov.EntryValProv p s g bm v e) :
    Prov.EntryValProv p s' (Shared.update g pid stamp) bm' v e := by
  refine ⟨Prov.EntryValProv p s g bm,?_,old⟩
  intro u en mem
  obtain ⟨pd,a,decl,arm,payload⟩ := mem.unfold
  refine ⟨pd,a,decl,arm,?_⟩
  clear mem
  generalize a.valTypes.map (ValTy.mapPool en.ref) = ts at payload ⊢
  generalize en.slotVals = vs at payload ⊢
  induction payload with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (f.valueStep hd) ih

private theorem Shift.capsTag {cs}
    (old : Prov.TagCapListLive p s g bm tid fr v i cs w) (keep : Keep rest pid stamp v w) :
    Prov.TagCapListLive p s' (Shared.update g pid stamp) bm' tid fr v i cs w :=
  (f.transport.1 _ _ _ old keep).map_R (fun _ z => f.entryTag z)

private theorem Shift.move {tail} (free : TicketFree rest pid tail) :
    Move p s s' g (Shared.update g pid stamp) bm bm' tail := by
  refine ⟨rfl,fun sat => (f.patch.value sat).mono_pools (fun _ _ => Shared.dom),
    fun vis => f.visible vis,?_,fun caps fac _ => f.capsTag caps (free.part fac).keep,
    ?_,fun z => f.entryTag z,?_⟩
  · intro i v eff ty z old
    exact (f.valueStep old).map_R (View.refl _) (View.refl _)
      (fun _ _ _ le z => f.entryTag (z.mono_view le))
  · intro x n et tags
    exact (f.remoteRange (Ne.symm f.nonzero) (.inl ⟨rfl,rfl⟩) tags).map_R (fun _ z => f.entryTag z)
  intro obj msg ds tags
  refine ⟨?_,tags.2⟩
  intro id ps ty
  obtain ⟨j,e,pd,a,get,sat,id,dom,bytes,ds,own,entry⟩ := tags.1 _ _ ty
  exact ⟨j,e,pd,a,get,(f.patch.entry sat).mono_pools (fun _ _ => Shared.dom),id,
    by rw [dom.eq]; exact DomPoolsAt.refl ..,f.patch.slots bytes,ds,f.owned own,f.entryTag entry⟩

omit f in
private theorem rawLeaf
    (leaf : Leaf p s g bm t et inner enc bs) (plain : Plain p et) :
    enc.labels p.wordWidth bs = bs.map .raw := by
  cases leaf with
  | bits => rfl
  | pack => cases plain

omit f in
private theorem makeShift
    (fr : Shared.Frame p g s.heap s'.heap rest pid l o bs.length et stamp)
    (inv : Prov.ProvInv p types env s g bm zs)
    (wr : Ordinary p.wordWidth s t r l o bs s'.heap m)
    (leaf : Leaf p s g bm t et .empty enc bs)
    (copy : et.isCopy p.schema p.packs = true)
    (grow : t.curView.le stamp)
    (get : g.pools.find? pid = some pe)
    (back : PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,o,o+bs.length⟩ et v) :
    Shift p s s' g bm (Provenance.put bm l o (enc.labels p.wordWidth bs)) rest pid l o bs.length et stamp := by
  have real := leaf.encoded.realize.1
  refine ⟨fr,?_,?_,(Provenance.write inv.realHeap real wr.write).2,?_,?_,?_⟩
  · intro eq; rw [eq,fr.prior.static] at get; cases get
  · intro a hit
    cases get.symm.trans hit
    obtain ⟨md,on,_⟩ := fr.writer _ get
    exact roots fr.edit fr.prior get md on back
  · intro x j out
    rw [← wr.loc,← wr.offset,← wr.payload] at out
    rw [← wr.loc,← wr.offset]
    exact SoundnessEffect.outsidePut ((Provenance.length real).trans (congrArg List.length wr.payload.symm)) out
  · intro pl j lo hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    have lt := Nat.lt_of_add_lt_add_left hi
    rw [rawLeaf leaf pl]
    refine ⟨bs[k],labels k _ ?_⟩
    rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  intro tid frame v ex cov le bytes
  refine leaf.tag wr fr.edit.size rfl bytes ⟨_,PCM.op_unit_left _⟩ ?_
  intro e pd arm cp sat own entry _
  have cart := cp copy
  have seen := View.trans grow le
  refine ⟨(fr.patch.entry sat).mono_pools (fun _ _ => Shared.dom),
    (fr.owned own).mono seen,entry.mono_view seen,?_⟩
  have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
  rw [PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp cart arm ma)]
  exact .nil

end Pool

private theorem notData (leaf : Leaf p s g bm t et inner enc bs) : ∀ k ps, et ≠ .data k ps := by
  cases leaf <;> intro k ps eq <;> cases eq

private theorem storePoolProv {pr dep}
    (sch : Scheduled p types env ft g s c t tg next tg.ctx)
    (inv : Prov.ProvInv p types env s g bm zs)
    (atR : Site p ft g s (resumed t next) tg.toActivation r ty (.pool pr dep) lo hi l off bs.length)
    (cp : ty.isCopy p.schema p.packs = true)
    (auth : Authority g tg.ctx tg.inst tg.frameWorld cap l off bs.length ty lo hi (.pool pr dep))
    (resolve : resolveElem tg.inst.poolId ty = some et)
    (wr : Ordinary p.wordWidth s (resumed t next) r l off bs h m)
    (run : WriteRun p.wordWidth ft s (resumed t next) r vs h m l off bs.length)
    (step : Prov.StepEncoding p types t enc)
    (leaf : Leaf p s g bm (resumed t next) et .empty enc bs) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.store r one cap ts feat vs) := by
  have size := (resolvedSize resolve p.schema).trans atR.size
  obtain ⟨⟨pid,pe,rest,rem,tail,get,⟨_,back⟩,fr,pr,free,fac,noAtom⟩,access⟩ :=
    Shared.storePoolFrame sch atR cp auth resolve rfl wr (leaf.written wr size) (notData leaf)
  let u := advanced t next r m
  have post := fr.commitAt sch wr pr free fac noAtom
  have grow := grown (resumed t next) m.stamp
  have f := Pool.makeShift (s' := install s h c.tid u) fr inv wr leaf
    ((ElemTy.isCopy_resolveElem _ _ resolve).trans cp) grow.cur get back
  have move := f.move free
  refine writeResult sch inv run wr rfl step leaf.encoded (Flow.identical ..) access post move pr
    rfl rfl grow.cur ?_
  obtain ⟨caps,vals,_⟩ := inv.threads _ _ _ sch.ghost sch.get sch.active
  obtain ⟨_,_,thread,_⟩ := ConcStateWf.thread_disjoint_world sch.ctx.valid sch.ghost
  have sub := sch.frame.trans (Factor.trans ⟨_,thread⟩ fac)
  exact ⟨f.capsTag (caps.mono_view grow.cur (fun _ _ _ le z => z.mono_view le))
    ⟨sub,fun _ => View.refl _⟩,fun _ _ _ hv hit =>
      move.val (Prov.ValProv.mono_view (vals _ _ _ hv hit) grow.cur (grow.eff _))⟩

private theorem storeProv
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx (.store r one cap ts feat vs) = some y)
    (expr : t.expr = .step (.mem (.store r one cap ts feat vs)) next) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit (.store r one cap ts feat vs) := by
  obtain ⟨⟨ty,dep,po,x⟩,accessed,inp⟩ := option_bind_some edge
  obtain ⟨rfl,auth,cp,owner,lo,hi,l,off,n,atR,dst,permit⟩ := storeSite sch.ctx (frameFactor sch) accessed
  obtain ⟨h,m,bs,et,inner,vals,len,wr,run,res,spent,_,args,leaf⟩ :=
    dataWrite sch.ctx sch.wf.verified (sch.tags inv) atR dst auth (fun _ => rfl) (fun _ _ _ _ => id) inp
  obtain ⟨rfl,rfl⟩ := spent
  subst n
  have step : Prov.StepEncoding p types t (Encoding.memory ty vals) := by
    unfold Prov.StepEncoding
    rw [expr]
    exact ⟨ft,ty,vals,sch.ctx.func,⟨_,_,_,atR.table⟩,args,rfl⟩
  cases owner with
  | cell => exact storeCellProv sch inv atR cp permit.1 res wr run step leaf
  | pool => exact storePoolProv sch inv atR cp permit res wr run step leaf
end Writes

section Assembly
open Transfer
variable {tg : ThreadGhost} {c : SchedChoice} {next : Expr} {limit : Nat} {op : MemOp}

private theorem executeProv {bm : Placement.ByteMap} {zs : Placement.MsgMap}
    (sch : Scheduled p types env ft g s c t tg next y)
    (inv : Prov.ProvInv p types env s g bm zs)
    (edge : memory env tg.ctx op = some y)
    (choice : AdmissibleChoice p s c) (expr : t.expr = .step (.mem op) next) :
    ProvWitness p types env g s bm zs c (resumed t next) ft limit op := by
  cases op <;> try exact registerStepProv sch inv edge rfl
  case load => exact loadProv sch (by rw [expr]; rfl) inv edge
  case take => exact takeProv sch inv edge
  case put => exact Writes.putProv sch inv edge expr
  case putTag => exact Writes.putTagProv sch inv edge expr
  case store => exact Writes.storeProv sch inv edge expr
  case mkPack => exact mkPackProv sch inv edge
  case openPack => exact openPackProv sch inv edge
  case freeCell => exact freeStepProv sch inv edge
  case popStack => exact popStepProv sch inv edge
  case pushStack =>
    obtain ⟨_,_,hit,_,_,_,alloc⟩ := choice
    rw [sch.get] at hit; cases hit
    rw [expr] at alloc
    exact pushStepProv sch inv edge alloc

private theorem executeGhost (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx op = some y)
    (choice : AdmissibleChoice p s c) (expr : t.expr = .step (.mem op) next) :
    Witness p types env g s c (resumed t next) ft limit op := by
  cases op <;> try exact registerStepGhost sch edge rfl
  case load => exact loadGhost sch (by rw [expr]; rfl) edge
  case take => exact takeGhost sch edge
  case put => exact putStepGhost sch edge
  case putTag => exact putTagStepGhost sch edge
  case mkPack => exact mkPackStepGhost sch edge
  case store =>
    obtain ⟨rfl,ty,owner,lo,hi,l,off,n,h,m,bs,et,site,cp,auth,res,run,len,wr,_,post,leaf⟩ :=
      store sch.ctx sch.wf.verified (frameFactor sch) (Rows.pointers sch.ctx sch.wf.verified) edge
    cases owner with
    | cell => exact storeCellGhost sch site cp auth.1 res (run limit c) len wr post
    | pool pr d =>
      obtain ⟨ok,access⟩ := Shared.storePoolPost sch site cp auth res len wr post leaf
      exact finishWrite sch (run limit c) wr len (Flow.identical ..) access ok
  case openPack => exact openPackStepGhost sch edge
  case freeCell => exact ReleaseFrame.freeStepGhost sch edge
  case popStack => exact ReleaseFrame.popStepGhost sch edge
  case pushStack =>
    obtain ⟨_,_,hit,_,_,_,alloc⟩ := choice
    rw [sch.get] at hit; cases hit
    rw [expr] at alloc
    exact pushStepGhost sch edge alloc

theorem execute (sch : Scheduled p types env ft g s c t tg next y)
    (edge : memory env tg.ctx op = some y)
    (choice : AdmissibleChoice p s c) (expr : t.expr = .step (.mem op) next) :
    Result p types s c (resumed t next) ft limit op :=
  Witness.result sch (executeGhost sch edge choice expr)

end Assembly

end LambekSpec.SoundnessMemPack

namespace LambekSpec

/-- A memory step carries the given ghost forward, including the byte-level
access witness and the changes to the heap and permissions. -/
theorem step_mem_ghost {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : MemOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.mem op) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  have wf : ConcStateWf p types s := ⟨ver,col,(by rw [choice.1]; intro bad; cases bad),
    fun _ => ⟨env,g,idx,valid⟩⟩
  suffices ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧
      ∃ g', GhostStep p types s env g c s' g' ev by
    obtain ⟨s',ev,step,g',ghost⟩ := this
    exact ⟨s',ev,g',step,ghost⟩
  refine SoundnessMemPack.dispatchAt idx valid wf choice get expr ?_
  intro ft tg y sch edge
  obtain ⟨b,u,ev,g',step,ghost⟩ := SoundnessMemPack.executeGhost (limit := limit) sch edge choice expr
  exact ⟨b,u,ev,step,g',ghost⟩

/-- A scheduled memory step preserves provenance on every running successor,
with a single edit shared by the heap and message labels. -/
theorem step_mem_prov {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap} {c : SchedChoice}
    {t : ThreadState} {op : MemOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.mem op) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (s'.status = .running → ∃ ed,
        Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
        Prov.UnaryEdit p types s s' m ev ed) := by
  have wf : ConcStateWf p types s := ⟨ver,col,(by rw [choice.1]; intro bad; cases bad),
    fun _ => ⟨env,g,idx,valid⟩⟩
  suffices ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧
      ∃ g', GhostStep p types s env g c s' g' ev ∧
        (s'.status = .running → ∃ ed,
          Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
          Prov.UnaryEdit p types s s' m ev ed) by
    obtain ⟨s',ev,step,g',ghost,prov⟩ := this
    exact ⟨s',ev,g',step,ghost,prov⟩
  refine SoundnessMemPack.dispatchAt idx valid wf choice get expr ?_
  intro ft tg y sch edge
  obtain ⟨b,u,ev,g',step,ghost,prov⟩ :=
    SoundnessMemPack.executeProv (limit := limit) sch inv edge choice expr
  exact ⟨b,u,ev,step,g',ghost,prov⟩

/-- A scheduled memory instruction preserves the concrete machine invariant,
including both resource-limit traps of stack allocation. -/
theorem step_mem_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {t : ThreadState} {op : MemOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.mem op) next) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨s',ev,_,step,ghost⟩ :=
    step_mem_ghost (mmio := mmio) (ext := ext) (limit := limit)
      wf.verified wf.collected idx valid choice get expr
  exact ⟨s',ev,step,ghost.toStateWf wf.verified wf.collected idx⟩

end LambekSpec
