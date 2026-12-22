import LambekSpec.ConcHB
import LambekSpec.ConcDRF
import LambekSpec.ConcProgress
import LambekSpec.PlacementIndep

/-! Fork/join determinism with typed pointer bytes and fresh-name permutations. -/
namespace LambekSpec
open Conc

def DetClosed (p : Prog) (limit : Nat) : Prop :=
  DetProg p ∧ Prog.noTrapAt limit p = true ∧
    ∃ f, p.lookupFunc? p.main = some f ∧ f.paramVals = [] ∧
      (f.paramCaps = [] ∨ f.paramCaps = [(0, .effect .sync)])

namespace Det

def worker : Func := {
  id := 1, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }

def parentNext : Expr :=
  .step (.pure (.const .u64 7) [] 1) (.threadJoin 0 2 [] [] {} (.ret [] [0] {}))

def parent : Func := { worker with
  id := 0, paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync]
  numCaps := 3, numVals := 2
  body := .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [
    parentNext, .ret [] [0] {}] }

def forkJoin : Prog :=
  { funcs := [parent,worker], main := 0, schema := [], packs := [], sigs := [],
    externs := [], statics := [] }

end Det

theorem detClosed_spawning_witness :
    DetClosed Det.forkJoin 1 ∧ Det.forkJoin.usesThreads = true ∧
    Det.parent.paramCaps = [(0,.effect .sync)] ∧
    Det.parent.body = .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [
      Det.parentNext, .ret [] [0] {}] := by
  refine ⟨⟨⟨?_,⟨Det.parent,rfl,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,
    Det.parent,rfl,rfl,.inr rfl⟩,rfl,rfl,rfl⟩
  · rfl
  · intro c mem
    cases List.mem_singleton.mp mem
    intro _ _ _ h
    cases h
  · intro v mem
    cases mem
  · rfl

namespace Det

def start : ThreadState := { tid := 0, funcId := 0, expr := parent.body }
private def table : List (FuncId × PhysAddr) := [(0,8),(1,16)]
def initial : ConcState := {
  heap := {raw := {codeAddrs := table}},
  threads := SortedMap.empty.insert 0 start, nextAddr := 4096}

theorem init_fork : initConcState forkJoin [] table 4096 = some initial := by
  have heap : ViewHeap.initStatic forkJoin table 4096 = some {raw := {codeAddrs := table}} := rfl
  have entry : forkJoin.lookupFunc? forkJoin.main = some parent := rfl
  have beginThread : startThread 0 parent [] = some start := rfl
  unfold initConcState
  rw [entry,heap]
  change (startThread 0 parent []).bind (fun t => some {initial with
    threads := SortedMap.empty.insert 0 t}) = _
  rw [beginThread]
  exact congrArg some (Eq.refl initial)

def child : ThreadState := {tid := 1, funcId := 1, expr := worker.body}
def nextParent : ThreadState := {start.number 0 1 with expr := parentNext}
def forked : ConcState := {initial with
  nextTid := 2, threads := (initial.threads.insert 1 child).insert 0 nextParent}

private theorem fork_transition (ft : FuncTypes) :
    transition forkJoin ft zeroMmio noExtern 1 initial start {} =
      some ({initial with threads := initial.threads.insert 1 child, nextTid := 2},
        nextParent,.spawn 1) := by
  have room : 1 < WordWidth.w64.maxAddr := by decide
  have no : ¬ (!true || decide (1 ≥ WordWidth.w64.maxAddr)) = true := by
    rw [decide_eq_false (Nat.not_le_of_lt room)]
    intro h; cases h
  have arm : Conc.narrow forkJoin ft {} initial start (.brSpawn 1 [] [] 0 0 0 2 {}) =
      some (0,{initial with threads := initial.threads.insert 1 child, nextTid := 2},
        start.number 0 1,.spawn 1) := by
    unfold Conc.narrow
    dsimp only [initial]
    split
    · rename_i h; exact False.elim (no h)
    · rfl
  unfold transition
  rw [show start.expr = .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [parentNext,.ret [] [0] {}] from rfl]
  dsimp only
  rw [arm]
  rfl

theorem forks {types : ProgTypes} {ft} (typed : types.get 0 = some ft) :
    stepConc forkJoin types zeroMmio noExtern 1 initial {} = .ok forked ⟨0,.spawn 1⟩ := by
  have get : initial.threads.find? (SchedChoice.tid {}) = some start :=
    SortedMap.find?_insert_same ..
  unfold stepConc
  rw [get, show initial.status = .running from rfl]
  dsimp only
  rw [show start.funcId = 0 from rfl,typed]
  dsimp only
  rw [fork_transition]
  rw [ite_eq_right (by intro h; cases h)]
  exact congrArg (fun z => StepResult.ok z ⟨0,.spawn 1⟩) (Eq.refl forked)

private theorem fork_step {types : ProgTypes} {s : ConcState} {k : Nat}
    {t : ThreadState} {ft u a}
    (running : s.status = .running) (get : s.threads.find? k = some t)
    (live : (t.completed.isSome || t.joined || t.tid != k) = false)
    (typed : types.get t.funcId = some ft)
    (tr : transition forkJoin ft zeroMmio noExtern 1 s t {tid := k} = some (s,u,a)) :
    stepConc forkJoin types zeroMmio noExtern 1 s {tid := k} =
      .ok {s with threads := s.threads.insert k u} ⟨k,a⟩ := by
  unfold stepConc
  dsimp only
  conv => lhs; rw [running,get]
  dsimp only
  rw [live,typed]
  dsimp only
  rw [tr]
  exact congrArg (fun z => StepResult.ok z ⟨k,a⟩) (Eq.refl _)

def waiting : ThreadState :=
  {nextParent.derived 1 (.word 7) [] with expr := .threadJoin 0 2 [] [] {} (.ret [] [0] {})}
def finished : ThreadState := {child with completed := some []}
def parentFirst := {forked with threads := forked.threads.insert 0 waiting}
def childFirst := {forked with threads := forked.threads.insert 1 finished}
def both := {parentFirst with threads := parentFirst.threads.insert 1 finished}

theorem parent_step {types : ProgTypes} {ft} (typed : types.get 0 = some ft)
    {s : ConcState} (run : s.status = .running) (get : s.threads.find? 0 = some nextParent) :
    stepConc forkJoin types zeroMmio noExtern 1 s {tid := 0} =
      .ok {s with threads := s.threads.insert 0 waiting} ⟨0,.pure⟩ := by
  apply fork_step run get rfl typed
  rfl

theorem child_step {types : ProgTypes} {ft} (typed : types.get 1 = some ft)
    {s : ConcState} (run : s.status = .running) (get : s.threads.find? 1 = some child) :
    stepConc forkJoin types zeroMmio noExtern 1 s {tid := 1} =
      .ok {s with threads := s.threads.insert 1 finished} ⟨1,.ret⟩ := by
  apply fork_step run get rfl typed
  cases s
  cases run
  rfl

end Det

/-- Both parent and child are schedulable immediately after the concrete
spawn. The parent still has a pure instruction before the blocking join. -/
theorem det_spawning_enabled :
    ∃ types s u x y z, collectProgTypes Det.forkJoin = some types ∧
      initConcState Det.forkJoin [] [(0,8),(1,16)] 4096 = some s ∧
      stepConc Det.forkJoin types zeroMmio noExtern 1 s {} = .ok u ⟨0,.spawn 1⟩ ∧
      AdmissibleChoice Det.forkJoin u {tid := 0} ∧ AdmissibleChoice Det.forkJoin u {tid := 1} ∧
      stepConc Det.forkJoin types zeroMmio noExtern 1 u {tid := 0} = .ok x ⟨0,.pure⟩ ∧
      stepConc Det.forkJoin types zeroMmio noExtern 1 u {tid := 1} = .ok y ⟨1,.ret⟩ ∧
      stepConc Det.forkJoin types zeroMmio noExtern 1 x {tid := 1} = .ok z ⟨1,.ret⟩ ∧
      stepConc Det.forkJoin types zeroMmio noExtern 1 y {tid := 0} = .ok z ⟨0,.pure⟩ := by
  have ok := detClosed_spawning_witness.1.1.1
  obtain ⟨types,col⟩ := verifyProg_collectProgTypes ok
  have idx : ∃ env, Verify.index Det.forkJoin = some env := by
    cases e : Verify.index Det.forkJoin with
    | none => unfold verifyProg at ok; rw [e] at ok; cases ok
    | some env => exact ⟨env,rfl⟩
  obtain ⟨_,idx⟩ := idx
  obtain ⟨_,_,typed,_⟩ := verifyProg_entry_agrees ok col idx (f := Det.parent) (.head _)
  obtain ⟨_,_,work,_⟩ := verifyProg_entry_agrees ok col idx (f := Det.worker) (.tail _ (.head _))
  have par : Det.forked.threads.find? 0 = some Det.nextParent := SortedMap.find?_insert_same ..
  have ch : Det.forked.threads.find? 1 = some Det.child :=
    (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans (SortedMap.find?_insert_same ..)
  have par' : Det.childFirst.threads.find? 0 = some Det.nextParent :=
    (SortedMap.find?_insert_ne _ _ (Nat.zero_ne_one)).trans par
  have ch' : Det.parentFirst.threads.find? 1 = some Det.child :=
    (SortedMap.find?_insert_ne _ _ (Nat.succ_ne_zero 0)).trans ch
  exact ⟨types,Det.initial,Det.forked,Det.parentFirst,Det.childFirst,Det.both,
    col,Det.init_fork,Det.forks typed,⟨rfl,_,par,rfl,rfl,rfl,trivial⟩,
    ⟨rfl,_,ch,rfl,rfl,rfl,trivial⟩,Det.parent_step typed rfl par,Det.child_step work rfl ch,
    Det.child_step work rfl ch',Det.parent_step typed rfl par'⟩


def NoExit (g : ConcGhost) := g.globalWorld.lookup (.effect .exit 0) = .empty

namespace Det
open Verify

variable {p : Prog} {types : ProgTypes} {limit : Nat} {s : ConcState} {t : ThreadState}

theorem entry_noExit {f h log i w₀ w} (closed : DetClosed p limit)
    (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f [] h log i w₀ w) :
    w.lookup (.effect .exit 0) = .empty := by
  obtain ⟨_,_,a,get,_,caps⟩ := closed
  cases Option.some.inj (get.symm.trans main)
  have res := entry.resources
  have empty : w₀.lookup (.effect .exit 0) = .empty := by
    rcases caps with nil | sync
    · rw [nil,List.map_nil] at res
      cases res
      rfl
    rw [sync,List.map_cons,List.map_nil] at res
    cases res with
    | cons hd tl op =>
      cases tl
      cases hd with
      | flat den =>
        change some (WorldPerm.effectPerm .sync 0) = _ at den
        cases den
        cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
        exact SortedFinMap.lookup_singleton_ne (by intro h; cases h) _
  have both := SortedFinMap.op_lookup entry.join (.effect .exit 0)
  rw [empty,Perm.op_empty_right] at both
  exact (Option.some.inj both).symm.trans
    (SortedFinMap.lookup_singleton_ne (by intro h; cases h) _)

private theorem share {a b w : WorldPerm} {k d}
    (op : PCM.op a b = some w) (hit : a.lookup k = .share d) :
    ∃ q, w.lookup k = .share q := by
  have atKey := SortedFinMap.op_lookup op k
  rw [hit] at atKey
  exact perm_op_share_left atKey

private theorem exit_held {h pools atoms log R tid frame v i cs w}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w)
    (mem : CapTy.effect .exit ∈ cs) : ∃ q, w.lookup (.effect .exit 0) = .share q := by
  induction cs generalizing w with
  | nil => cases mem
  | cons cap cs ih =>
    cases vis with
    | cons hd tl op =>
      cases mem with
      | head =>
        cases hd with
        | flat den =>
          change some (WorldPerm.effectPerm .exit 0) = _ at den
          cases den
          exact share op (SortedFinMap.lookup_singleton_eq _ _)
      | tail _ m =>
        obtain ⟨_,hit⟩ := ih tl m
        exact share ((PCM.op_comm _ _).trans op) hit

private theorem mapped {α β} (f : α → β) {a xs} (mem : a ∈ xs) :
    f a ∈ List.map f xs := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem noExit_pc {env k r cap}
    (valid : ConcGhost.Valid p types s env g) (empty : NoExit g)
    (get : s.threads.find? k = some t) (live : t.completed = none) :
    t.expr ≠ .exit r cap := by
  intro pc
  have rel := valid.threads _ (packLogExt_refl _) k
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases found : g.threads.find? k <;> rw [found] at rel
  · cases rel
  cases rel with
  | some info =>
    obtain ⟨tid,_,th,_⟩ := info
    have body := th.body
    unfold ThreadBodyWf at body
    rw [live] at body
    obtain ⟨_,act,⟨_,_,_,_,tr⟩,_,_,_,prod⟩ := body
    rw [pc,verifyExpr] at tr
    obtain ⟨_,_,take⟩ := option_bind_some tr
    have cap := (Ctx.take_inv (Ctx.useC_iff.mp take)).1
    obtain ⟨_,held⟩ := exit_held act.resources (mapped Prod.snd (Ctx.mem_liveCaps.mpr cap))
    obtain ⟨_,_,op⟩ := option_bind_some prod
    obtain ⟨_,whole⟩ := share op held
    obtain ⟨_,_,_,_,total⟩ := ConcStateWf.thread_disjoint_world valid found
    obtain ⟨_,present⟩ := share total whole
    cases present.symm.trans empty

end Det

namespace Det

variable {p : Prog} {types : ProgTypes} {limit : Nat} {s u : ConcState}
  {c d : SchedChoice} {ev : ConcEvent} {t : ThreadState} {ft : FuncTypes}

/-- Only atomic instructions consult the two remaining choice fields. -/
private theorem choice_irrel (safe : Safe t.expr) (a : DetChoice c) (b : DetChoice d) :
    transition p ft zeroMmio noExtern limit s t c =
    transition p ft zeroMmio noExtern limit s t d := by
  obtain ⟨io,mmio,atom,_⟩ := safe
  cases c; cases d
  obtain ⟨rfl,rfl,rfl⟩ := a
  obtain ⟨rfl,rfl,rfl⟩ := b
  unfold transition
  cases pc : t.expr <;> try rfl
  · rw [pc] at io mmio atom
    rename_i instr next
    cases instr with
    | effect op => cases op <;> first | cases io | cases mmio | cases atom
    | mem op => cases op <;> rfl
    | _ => rfl

theorem same_actor (safe : Control.Table s.threads)
    (a : DetChoice c) (b : DetChoice d) (eq : c.tid = d.tid) :
    Run p types limit s c = Run p types limit s d := by
  unfold Run stepConc
  rw [← eq]
  cases s.status <;> try rfl
  cases get : s.threads.find? c.tid <;> try rfl
  rename_i t
  dsimp only
  cases types.get t.funcId <;> try rfl
  rename_i ft
  dsimp only
  rw [choice_irrel (p := p) (ft := ft) (limit := limit) (s := s) (safe _ _ get).1 a b]

end Det

variable {p : Prog} {types : ProgTypes} {limit : Nat}

open Placement

namespace Placement.ByteVal

/-- Renaming acts on the source pointer, never on a byte of its address. -/
def rename (η : Naming) : ByteVal → ByteVal
  | .raw b => .raw b
  | .ptrByte v i => .ptrByte (η.mapVal v) i

theorem rename_id (v : ByteVal) : rename .id v = v := by
  cases v with
  | raw => rfl
  | ptrByte v i => exact congrArg (fun w => ptrByte w i) (Naming.mapVal_id v)

theorem rename_inv (η : Naming) (v : ByteVal) : rename η.symm (rename η v) = v := by
  cases v with
  | raw => rfl
  | ptrByte v i => exact congrArg (fun w => ptrByte w i) (η.mapVal_inv v)

theorem rename_comp (θ η : Naming) (v : ByteVal) :
    rename (θ.comp η) v = rename θ (rename η v) := by
  cases v with
  | raw => rfl
  | ptrByte v i => exact congrArg (fun w => ptrByte w i) (θ.mapVal_comp η v)

end Placement.ByteVal

namespace Det.Ren

def byte : Ren ByteVal where
  rel η x y := x.rename η = y
  refl := ByteVal.rename_id
  symm := by rintro η x _ rfl; exact ByteVal.rename_inv η x
  comp := by rintro η θ x _ _ rfl rfl; exact ByteVal.rename_comp θ η x

/-- Pair a message with its labels before projecting the history onto a
byte. Disjoint messages can change order without moving their labels. -/
def labelledMessage : Ren (MemMsg × List ByteVal) :=
  both (key false (·.1.loc)) <| both (key true (·.1.tid)) <|
  both (pull (·.1.relView) view) <|
  both (fixed fun m => (m.1.off,m.1.ts,m.1.isAtomic,m.1.phaseId)) (pull Prod.snd byte.seq)

abbrev Labels := ByteMap × MsgMap

def labelledHeap : Ren (ViewHeap × Labels) :=
  each fun i =>
    both (table false (fun h l => h.2.1.find? (l,i)) byte.opt)
      (table false (fun h l => (h.1.msgs.zip h.2.2).filter (fun m => m.1.covers l i))
        labelledMessage.seq)

open Placement.Provenance

private theorem raw_eq {η : Naming} {xs ys : List UInt8}
    (eq : (xs.map ByteVal.raw).map (ByteVal.rename η) = ys.map ByteVal.raw) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      rw [ByteVal.raw.inj head,ih tail]

variable {ww : WordWidth}

private theorem slot_size (r : SlotRep) (x : RawVal) : (slot ww r x).length = ww.byteWidth := by
  cases r <;> cases x <;> first
    | exact (List.length_map _).trans (encodeWidth_length ww.intWidth _)
    | exact (List.length_map _).trans List.length_range

private theorem word_eq {η : Naming} {x y : UInt64}
    (hx : x.toNat < ww.maxAddr) (hy : y.toNat < ww.maxAddr)
    (eq : ((encodeWidth ww.intWidth x).map ByteVal.raw).map (ByteVal.rename η) =
      (encodeWidth ww.intWidth y).map ByteVal.raw) :
    η.mapVal (.word x) = .word y := by
  have words := congrArg (decodeWidth ww.intWidth) (raw_eq eq)
  rw [decodeWidth_encodeWidth,decodeWidth_encodeWidth,WordWidth.trunc64_word hx,WordWidth.trunc64_word hy] at words
  exact congrArg RawVal.word (Option.some.inj words)

private theorem ptr_eq {η : Naming} {x y : RawVal}
    (eq : (pointer ww x).map (ByteVal.rename η) = pointer ww y) : η.mapVal x = y := by
  have head : ByteVal.ptrByte (η.mapVal x) 0 = .ptrByte y 0 := by
    cases ww <;> exact (List.cons.inj eq).1
  exact (ByteVal.ptrByte.inj head).1

private theorem slot_eq {η : Naming} {r : SlotRep} {x y}
    {h g : RawHeap} {a b} (left : h.slotWord ww r x = some a) (right : g.slotWord ww r y = some b)
    (eq : (slot ww r x).map (ByteVal.rename η) = slot ww r y) : η.mapVal x = y := by
  have small {u : RawHeap} {v z} {rep : SlotRep} (hit : u.slotWord ww rep (.word v) = some z) :
      v.toNat < ww.maxAddr := by
    have le := RawHeap.slotWord_bound hit
    cases rep <;> rw [RawHeap.slotWord] at hit <;> try contradiction
    all_goals split at hit <;> cases hit <;> exact le
  cases r <;> cases x <;> cases y <;> first
    | exact ptr_eq eq
    | exact word_eq (small left) (small right) eq
    | cases ww <;> cases (List.cons.inj eq).1

/-- Slot provenance determines the entire logical vector, including the
distinction between a null optional pointer and a relocated pointer. -/
theorem slotData_eq {η : Naming} {h g : RawHeap} {rs vs ws xs ys}
    (left : h.slotBytes ww rs vs = some xs) (right : g.slotBytes ww rs ws = some ys)
    (eq : (slotData ww rs vs).map (ByteVal.rename η) = slotData ww rs ws) :
    vs.map η.mapVal = ws := by
  induction rs generalizing vs ws xs ys with
  | nil => cases vs <;> cases ws <;> first | rfl | contradiction
  | cons r rs ih =>
    cases vs with
    | nil => cases left
    | cons x vs =>
      cases ws with
      | nil => cases right
      | cons y ws =>
        obtain ⟨_,sx,left⟩ := option_bind_some left
        obtain ⟨_,enc,_⟩ := option_bind_some left
        obtain ⟨_,sy,right⟩ := option_bind_some right
        obtain ⟨_,enc',_⟩ := option_bind_some right
        rw [slotData,slotData,List.map_append] at eq
        have len : ((slot ww r x).map (ByteVal.rename η)).length = (slot ww r y).length := by
          rw [List.length_map,slot_size,slot_size]
        rw [List.map_cons,slot_eq sx sy (List.append_inj_left eq len),
          ih enc enc' (List.append_inj_right eq len)]

private theorem range_eq {η : Naming} {h g : ViewHeap} {x y : Labels}
    {B C : TagBook} {l o ds es}
    (rel : labelledHeap.rel η (h,x) (g,y))
    (left : B.Realized x.1 x.2) (right : C.Realized y.1 y.2)
    (a : B.range l o ds) (b : C.range (η.locIso.fwd l) o es)
    (length : ds.length = es.length) : ds.map (ByteVal.rename η) = es := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases lt : i < ds.length
  · have hi := List.getElem?_eq_getElem lt
    have hj := List.getElem?_eq_getElem (show i < es.length by rw [← length]; exact lt)
    have cmp : Option.Rel (byte.rel η) (x.1.find? (l,o+i))
        (y.1.find? (η.locIso.fwd l,o+i)) := (rel (o+i)).1 l
    rw [left.byte _ _ _ (a _ _ hi),right.byte _ _ _ (b _ _ hj)] at cmp
    rw [hi,hj]
    cases cmp with | some e => exact congrArg some e
  have le := Nat.le_of_not_lt lt
  rw [List.getElem?_eq_none le,List.getElem?_eq_none (length ▸ le)]
  rfl

private theorem tag_size {h : RawHeap} {ty : Verify.E} {live xs ds}
    (tag : ElemTags ww h ty live xs ds) : ds.length = xs.length := by
  cases ty with
  | pack =>
    obtain ⟨_,enc,rfl,_⟩ := tag
    exact Provenance.length (Provenance.slotBytes enc)
  | _ =>
    change ds = xs.map ByteVal.raw at tag
    rw [tag,List.length_map]

/-- At two authorized loans of the same type, related heap labels transport
the actual view reads. Neither base addresses nor encoded pointer bytes
are assumed equal. -/
theorem labelled_read {η : Naming} {h g : ViewHeap} {x y : Labels}
    {B C : TagBook} {l o n ty v w live live' vs}
    (rel : labelledHeap.rel η (h,x) (g,y))
    (left : B.Realized x.1 x.2) (right : C.Realized y.1 y.2)
    (a : Loan ww B h v l o n ty live) (b : Loan ww C g w (η.locIso.fwd l) o n ty live')
    (auth : live) (auth' : live') (wh : h.Consistent ww) (wg : g.Consistent ww)
    (read : (h.readBytesAtView v l o n >>= decode ww h.raw ty) = some vs) :
    (g.readBytesAtView w (η.locIso.fwd l) o n >>= decode ww g.raw ty) = some (vs.map η.mapVal) := by
  obtain ⟨xs,ds,rx,dx,tx⟩ := a.bytes
  obtain ⟨ys,es,ry,dy,ty'⟩ := b.bytes
  have len : ds.length = es.length := by
    rw [tag_size tx,tag_size ty',readSize rx,readSize ry]
  have eq := range_eq rel left right dx dy len
  have hx : h.readBytesAtView v l o n = some xs :=
    (a.caught.read wh (Nat.le_refl _) (Nat.le_refl _)).trans rx
  have hy : g.readBytesAtView w (η.locIso.fwd l) o n = some ys :=
    (b.caught.read wg (Nat.le_refl _) (Nat.le_refl _)).trans ry
  rw [hx] at read
  rw [hy]
  change decode ww h.raw ty xs = some vs at read
  change decode ww g.raw ty ys = _
  cases ty with
  | data => cases read
  | pack =>
    obtain ⟨as,enc,rfl,good⟩ := tx
    obtain ⟨bs,enc',rfl,good'⟩ := ty'
    have dec := Slots.decode wh.geometry (good auth) enc
    cases Option.some.inj (dec.symm.trans read)
    rw [slotData_eq enc enc' eq]
    exact Slots.decode wg.geometry (good' auth') enc'
  | bits rep =>
    change ds = xs.map ByteVal.raw at tx
    change es = ys.map ByteVal.raw at ty'
    rw [tx,ty'] at eq
    cases raw_eq eq
    cases rep <;> unfold decode at read ⊢
    all_goals
      have original := read
      obtain ⟨_,_,res⟩ := option_bind_some read
      cases res
      exact original

def layout : Ren ViewHeap :=
  both (fixed fun h => (h.raw.codeAddrs,h.raw.nextLoc,h.phases,h.ioLog,h.mmioLog)) <|
  both (each fun id => pull (fun h => h.raw.staticLocs.lookup id) (key false (fun l => l)).opt) <|
  both (table false (·.raw.getBlock)
    (both (key false (·.loc)) (fixed fun b =>
      (b.size,b.align,b.isStatic,b.isStack,b.alive))).opt) <|
  both (pull (·.scFenceView) view) <|
  both (pull (·.scLoc) view) <|
  each fun i => both (table false (fun h l => h.sliceInit.find? (l,i)) view.opt)
    (table false (fun h l => h.fieldOrigins.find? (l,i)) origin.opt)

def returned : ConcStatus → List RawVal
  | .halted vs => vs
  | _ => []

end Det.Ren

/-- Competing allocations request the same logical name. Their physical
addresses, sizes and stack flags can differ. -/
def BothAlloc (a b : ConcAction) : Prop :=
  ∃ l x n i y m j, a = .alloc l x n i ∧ b = .alloc l y m j

def BothSpawn (a b : ConcAction) : Prop :=
  ∃ k, a = .spawn k ∧ b = .spawn k

def DetCompeting (a b : ConcEvent) : Prop :=
  a.tid ≠ b.tid ∧ (IndependentEvents a b ∨ BothAlloc a.action b.action ∨ BothSpawn a.action b.action)



namespace Det

/-! A local instruction certificate uses a finite list of operands. Its
interpretation has no access to the scheduler, bump address or thread table.
The same operand convention is used for views and labelled message histories. -/

inductive Place where
  | thread (k : Nat)
  | block (l : Loc)
  | byte (l : Loc) (i : Nat)
deriving DecidableEq

def Place.atName (η : Naming) : Place → Place
  | .thread k => .thread (η.tidIso.fwd k)
  | .block l => .block (η.locIso.fwd l)
  | .byte l i => .byte (η.locIso.fwd l) i

theorem Place.back (η : Naming) (i : Place) : atName η.symm (atName η i) = i := by
  cases i with
  | thread => exact congrArg thread (η.tidIso.left_inv _)
  | block => exact congrArg block (η.locIso.left_inv _)
  | byte _ j => exact congrArg (fun l => byte l j) (η.locIso.left_inv _)

abbrev Shape := Nat × Nat × Bool × Bool × Bool
abbrev History := List (MemMsg × List ByteVal)

structure Cell where
  thread : Option ThreadState := none
  block : Option Shape := none
  byte : Option ByteVal := none
  history : History := []

def Ren.cell (p : Prog) (types : ProgTypes) : Ren Cell :=
  both (pull Cell.thread (thread p types).opt) <|
  both (fixed Cell.block) <|
  both (pull Cell.byte byte.opt) (pull Cell.history labelledMessage.seq)

def readCell (s : ConcState) (x : Ren.Labels) : Place → Cell
  | .thread k => { thread := s.threads.find? k }
  | .block l => { block := (s.heap.raw.getBlock l).map fun b =>
      (b.size,b.align,b.isStatic,b.isStack,b.alive) }
  | .byte l i => { byte := x.1.find? (l,i)
                   history := (s.heap.msgs.zip x.2).filter (fun m => m.1.covers l i) }

def ReadsAs (p : Prog) (types : ProgTypes) (η : Naming) (s : ConcState)
    (x : Ren.Labels) (k : Place) (v : Cell) :=
  (Ren.cell p types).rel η v (readCell s x (Place.atName η k))

def Operands (p : Prog) (types : ProgTypes) (η : Naming) (s : ConcState)
    (x : Ren.Labels) (ks : List Place) (vs : List Cell) :=
  ListMatches (ReadsAs p types η s x) ks vs

theorem operands_id (p types s x ks) :
    Operands p types .id s x ks (ks.map (readCell s x)) := by
  induction ks with
  | nil => trivial
  | cons k ks ih =>
    refine ⟨?_,ih⟩
    cases k <;> exact (Ren.cell p types).refl _

/-- An ordinary operation reads finitely many local operands. Each
destination has either a new value or a frame instruction. -/
structure Ordinary where
  inputs : List Place
  output : List Cell → Place → Option Cell
  stop : List Cell → Option (List RawVal)

inductive Command where
  | ordinary (op : Ordinary)
  | alloc (size align : Nat) (stack : Bool) (result : Loc → ThreadState)
  | spawn (result child : Nat → ThreadState)

structure Decoder where
  staticLimit : Nat
  instruction : ThreadState → Command

instance : CoeFun Decoder (fun _ => ThreadState → Command) := ⟨Decoder.instruction⟩

def Command.inputs : Command → List Place
  | .ordinary op => op.inputs
  | _ => []

def Command.output (actor loc tid : Nat) (vs : List Cell) : Command → Place → Option Cell
  | .ordinary op => op.output vs
  | .alloc n al stack f => fun k =>
    if k = .thread actor then some {thread := some (f loc)}
    else if k = .block loc then some {block := some (n,al,false,stack,true)} else none
  | .spawn f g => fun k =>
    if k = .thread actor then some {thread := some (f tid)}
    else if k = .thread tid then some {thread := some (g tid)} else none

def Command.stop (vs : List Cell) : Command → Option (List RawVal)
  | .ordinary op => op.stop vs
  | _ => none

def Command.Kind (s : ConcState) (a : ConcAction) : Command → Prop
  | .alloc n _ stack _ => ∃ addr, a = .alloc s.heap.raw.nextLoc addr n stack
  | .spawn .. => a = .spawn s.nextTid
  | .ordinary _ => (∀ l d n i, a ≠ .alloc l d n i) ∧ (∀ k, a ≠ .spawn k)

def Command.dLoc : Command → Nat
  | .alloc .. => 1
  | _ => 0

def Command.dTid : Command → Nat
  | .spawn .. => 1
  | _ => 0

def stopStatus (η : Naming) : Option (List RawVal) → ConcStatus
  | some vs => .halted (vs.map η.mapVal)
  | none => .running

structure Image where
  st : ConcState
  labels : Ren.Labels

def Image.get (s : Image) := readCell s.st s.labels

/-- The check for a single instruction in arbitrary logical coordinates.
A frame leaves the concrete projection unchanged. Only a fresh instruction
gets to use the corresponding name supply. -/
structure Record (p : Prog) (types : ProgTypes) (s u : Image) (η : Naming)
    (actor : Nat) (cmd : Command) (vs : List Cell) : Prop where
  status : u.st.status = stopStatus η (cmd.stop vs)
  cells : ∀ i, match cmd.output actor (η.locIso.inv s.st.heap.raw.nextLoc)
      (η.tidIso.inv s.st.nextTid) vs i with
    | none => u.get (i.atName η) = s.get (i.atName η)
    | some v => ReadsAs p types η u.st u.labels i v

/-- The event records a call without its target. Recover the code-word
read from the actor before the step, for both kinds of closure entry. -/
def closurePtr (t : ThreadState) : Option (Loc × Nat) :=
  match t.expr with
  | .call (.closure r) .. | .tailCall (.closure r) .. => t.ptr r
  | _ => none

def footprint (ww : WordWidth) (t : ThreadState) (a : ConcEvent) : Footprint :=
  let f := Footprint.ofAction a.action
  let extra := match closurePtr t with
    | some (l,o) => [(l,o,ww.byteWidth)]
    | none => []
  {f with reads := f.reads ++ extra}

def Touch (ww : WordWidth) (s : ConcState) (a : ConcEvent) (t : ThreadState) (write : Bool) : Place → Prop
  | .thread k => Slot s a k
  | .block l => (Footprint.ofAction a.action).ChangesLifetime l
  | .byte l i => if write then (Footprint.ofAction a.action).Writes l i
                  else (footprint ww t a).Accesses l i

def patch (code : Decoder) (s : Image) (t : ThreadState) :=
  (code t).output t.tid s.st.heap.raw.nextLoc s.st.nextTid ((code t).inputs.map s.get)

/-- A fresh result has one name slot. The rest of the record, including
saved frames, operands, and views, mentions only old names. -/
def Old (p : Prog) (types : ProgTypes) (s : ConcState) (t : ThreadState) :=
  ∀ η : Naming, (∀ l, l < s.heap.raw.nextLoc → η.locIso.fwd l = l) →
    (∀ i, i < s.nextTid → η.tidIso.fwd i = i) → (Ren.thread p types).rel η t t

def bindName (t : ThreadState) (dst : Nat) (v : RawVal) :=
  {t with regs := t.regs.insert dst v}

def bindBlock (t : ThreadState) (dst n al : Nat) (stack : Bool) (l : Loc) :=
  {bindName t dst (.ptr l 0) with
    hwStack := if stack then (l,paddedStackBytes n al) :: t.hwStack else t.hwStack}

def Templates (p : Prog) (types : ProgTypes) (s : ConcState) : Command → Prop
  | .ordinary _ => True
  | .alloc n al stack f => ∃ t dst, Old p types s t ∧
      ∀ l, f l = bindBlock t dst n al stack l
  | .spawn f g => ∃ t u dst, Old p types s t ∧ Old p types s u ∧
      ((types.get t.funcId).bind (·.valTy dst)).any ValTy.isThreadId = true ∧
      (∀ k, f k = bindName t dst (.word (UInt64.ofNat k))) ∧
      (∀ k, g k = {u with tid := k})

structure Execution (p : Prog) (types : ProgTypes) (code : Decoder)
    (s u : Image) (a : ConcEvent) (t : ThreadState) : Prop where
  templates : Templates p types s.st (code t)
  fit : (code t).dTid = 1 → s.st.nextTid < p.wordWidth.maxAddr
  reads : ∀ i ∈ (code t).inputs, Touch p.wordWidth s.st a t false i
  writes : ∀ i v, patch code s t i = some v → Touch p.wordWidth s.st a t true i
  kind : (code t).Kind s.st a.action
  loc : u.st.heap.raw.nextLoc = s.st.heap.raw.nextLoc + (code t).dLoc
  tid : u.st.nextTid = s.st.nextTid + (code t).dTid
  eval : ∀ η : Naming, η.tidIso.fwd 0 = 0 →
    (∀ i, i < code.staticLimit → η.locIso.fwd i = i) →
    η.locIso.fwd s.st.heap.raw.nextLoc = s.st.heap.raw.nextLoc →
    η.tidIso.fwd s.st.nextTid = s.st.nextTid →
    ∀ r, (Ren.thread p types).rel η r t →
    ∀ vs, Operands p types η s.st s.labels (code r).inputs vs →
      (code r).dLoc = (code t).dLoc ∧ (code r).dTid = (code t).dTid ∧
      Record p types s u η r.tid (code r) vs

/-- In particular, provenance is fixed by the writer, independently of
placement or of any other thread's records. -/
def edit (writer : ThreadState → List ByteVal) (t : ThreadState) : ConcAction → TagEdit
  | .ordStore l o .. => .write l o (writer t)
  | _ => .keep

def update (writer : ThreadState → List ByteVal) (x : Ren.Labels)
    (t : ThreadState) (a : ConcAction) : Ren.Labels :=
  let e := edit writer t a
  (e.bytes x.1,e.messages x.2)

structure Rights (ww : WordWidth) (s : ConcState) (g : ConcGhost) (a : ConcEvent) (t : ThreadState) : Prop where
  closure : ∀ l o, closurePtr t = some (l,o) →
    l < s.heap.raw.nextLoc ∧ ∀ b, o ≤ b → b < o+ww.byteWidth → CanRead s.heap.raw g a.tid l b
  access : ∀ l b k, actionTouchesByte a.action l b k →
    l < s.heap.raw.nextLoc ∧ AccessAllowed s.heap.raw g a l b k
  load : ∀ l o n, a.action = .ordLoad l o n → 0 < n
  store : ∀ l o n ts, a.action = .ordStore l o n ts → 0 < n
  join : ∀ k, a.action = .join k → k < s.nextTid ∧
    ∃ tg, g.threads.find? a.tid = some tg ∧
      tg.threadWorld.lookup (.threadHandle k) = .share .one

variable {s u : Image} {a b : ConcEvent} {c : SchedChoice}
  {code : Decoder} {writer : ThreadState → List ByteVal}

structure Certified (p : Prog) (types : ProgTypes) (limit : Nat) (code : Decoder)
    (writer : ThreadState → List ByteVal) (s : Image) : Prop where
  staticLimit : code.staticLimit ≤ s.st.heap.raw.nextLoc
  model : Model p types limit s.st
  tags : RealizesHeap p.wordWidth s.st.heap.raw s.labels.1 ∧ RealizesMsgs p.wordWidth s.st.heap.raw s.labels.2 s.st.heap.msgs
  support : ∀ η : Naming, (∀ l, l < s.st.heap.raw.nextLoc → η.locIso.fwd l = l) →
    (∀ i, i < s.st.nextTid → η.tidIso.fwd i = i) →
    ∀ k, ReadsAs p types η s.st s.labels k (s.get k)
  room : ∀ c, DetChoice c → AdmissibleChoice p s.st c →
    (∀ t, s.st.threads.find? c.tid = some t → AllocFit p.wordWidth s.st t) ∧ StepAddrFits p.wordWidth s.st c
  active : s.st.status = .running →
    ∃ env g, Verify.index p = some env ∧ ConcGhost.Valid p types s.st env g ∧
      HandleTree s.st g ∧ NoExit g ∧
      ∀ c t z a, Enabled p s.st c → s.st.threads.find? c.tid = some t →
        Run p types limit s.st c = .ok z a →
        Rights p.wordWidth s.st g a t ∧ Execution p types code s
          ⟨z,update writer s.labels t a.action⟩ a t

inductive Walk (p : Prog) (types : ProgTypes) (limit : Nat)
    (writer : ThreadState → List ByteVal) (s : Image) : Image → Prop
  | here : Walk p types limit writer s s
  | next {x t c y e} : Walk p types limit writer s x → Enabled p x.st c →
      x.st.threads.find? c.tid = some t → Run p types limit x.st c = .ok y e →
      Walk p types limit writer s ⟨y,update writer x.labels t e.action⟩

end Det

open Det

structure DetRunState (p : Prog) (types : ProgTypes) (limit : Nat) where
  img : Det.Image
  code : Decoder
  writer : ThreadState → List ByteVal
  closed : DetClosed p limit
  collected : collectProgTypes p = some types
  control : Control.Table img.st.threads
  stack : StackBoundWf p limit img.st
  returned : MainReturn p img.st
  invariant : ∀ y, Walk p types limit writer img y → Certified p types limit code writer y

namespace DetRunState

variable (s : DetRunState p types limit)

abbrev state := s.img.st

theorem cert : Certified p types limit s.code s.writer s.img := s.invariant _ .here

def base : DetState p types where
  state := s.state
  limit := limit
  program := s.closed.1
  collected := s.collected
  returned := s.returned
  invariant y path := by
    suffices ∃ x, Walk p types limit s.writer s.img ⟨y,x⟩ by
      obtain ⟨_,h⟩ := this
      exact (s.invariant _ h).model
    induction path with
    | here => exact ⟨_,.here⟩
    | next _ en run ih =>
      obtain ⟨_,path⟩ := ih
      obtain ⟨_,get,_⟩ := en.2.1.2
      exact ⟨_,.next path en get run⟩

theorem wf : ConcStateWf p types s.state := by
  obtain ⟨_,_,idx,ok,_⟩ := s.cert.model.valid
  exact ⟨s.closed.1.1,s.collected,s.cert.model.status,fun _ => ⟨_,_,idx,ok⟩⟩

def advance {t c z a} (en : Enabled p s.state c) (get : s.state.threads.find? c.tid = some t)
    (run : Run p types limit s.state c = .ok z a) : DetRunState p types limit where
  img := ⟨z,update s.writer s.img.labels t a.action⟩
  code := s.code
  writer := s.writer
  closed := s.closed
  collected := s.collected
  control := s.control.step s.closed.1 run
  stack := s.stack.step s.closed.2.1 s.closed.1.2.2.2.2.2.2.1 s.wf run
  returned := mainReturn_of_step s.base en run
  invariant y path := by
    apply s.invariant
    induction path with
    | here => exact .next .here en get run
    | next _ e g r ih => exact .next ih e g r

end DetRunState

def DetRunStep (p : Prog) (types : ProgTypes) (limit : Nat)
    (s : DetRunState p types limit) (ev : ConcEvent) (u : DetRunState p types limit) :=
  ∃ c t, Shot s.base c ev u.base ∧ s.state.threads.find? c.tid = some t ∧
    u.img.labels = update s.writer s.img.labels t ev.action ∧ u.code = s.code ∧ u.writer = s.writer


variable {s t u v x y : DetRunState p types limit} {a b : ConcEvent} {η θ : Naming}
  {c d : SchedChoice}

namespace DetRunStep

theorem actor (h : DetRunStep p types limit s a u) :
    ∃ c t, Shot s.base c a u.base ∧ s.state.threads.find? c.tid = some t ∧
      Execution p types s.code s.img u.img a t ∧ u.code = s.code ∧ u.writer = s.writer := by
  obtain ⟨c,t,f,get,labels,code,writer⟩ := h
  obtain ⟨_,_,_,_,_,_,check⟩ := s.cert.active f.enabled.2.1.1
  refine ⟨c,t,f,get,?_,code,writer⟩
  have ex := (check c t u.state a f.enabled get f.run).2
  rw [← labels] at ex
  exact ex

theorem take (en : Enabled p s.state c) :
    ∃ e x, DetRunStep p types limit s e x ∧ Shot s.base c e x.base := by
  obtain ⟨z,e,run,_⟩ := s.cert.model.progress c en
  obtain ⟨t,get,_⟩ := en.2.1.2
  exact ⟨e,s.advance en get run,⟨c,t,⟨rfl,en,run⟩,get,rfl,rfl,rfl⟩,rfl,en,run⟩

theorem clean (h : DetRunStep p types limit s a u) : CleanStep u.state a := by
  obtain ⟨_,_,f,_⟩ := h
  exact conc_trap_free_step s.closed.2.1 s.closed.1.2.2.2.2.2.2.1 s.wf s.stack
    f.enabled.2.1 (s.cert.room _ f.enabled.1 f.enabled.2.1).2 f.run

theorem unique (l : DetRunStep p types limit s a x)
    (r : DetRunStep p types limit s b y) (eq : a.tid = b.tid) : x = y := by
  obtain ⟨c,t,f,get,h,i,j⟩ := l
  obtain ⟨d,w,g,get',h',i',j'⟩ := r
  have ids := f.actor.1.symm.trans (eq.trans g.actor.1)
  have same := same_actor (p := p) (types := types) (limit := limit) s.control
    f.enabled.1 g.enabled.1 ids
  obtain ⟨states,events⟩ := StepResult.ok.inj (f.run.symm.trans (same.trans g.run))
  rw [ids] at get
  cases Option.some.inj (get.symm.trans get')
  cases events
  have images : x.img = y.img := (congrArg (fun z => Det.Image.mk z x.img.labels) states).trans
    (congrArg (Det.Image.mk y.state) (h.trans h'.symm))
  cases x; cases y
  cases images
  cases i.trans i'.symm
  cases j.trans j'.symm
  rfl

end DetRunStep

structure DetNamedSim (p : Prog) (types : ProgTypes) (limit : Nat) (η : Naming)
    (s t : DetRunState p types limit) : Prop where
  main : η.tidIso.fwd 0 = 0
  code : s.code = t.code
  permanent : ∀ i, i < s.code.staticLimit → η.locIso.fwd i = i
  control : Ren.control s.state.status = Ren.control t.state.status
  returned : Ren.val.seq.rel η (Ren.returned s.state.status) (Ren.returned t.state.status)
  loc : s.state.heap.raw.nextLoc = t.state.heap.raw.nextLoc
  tid : s.state.nextTid = t.state.nextTid
  freshL : ∀ i, s.state.heap.raw.nextLoc ≤ i → η.locIso.fwd i = i
  freshT : ∀ i, s.state.nextTid ≤ i → η.tidIso.fwd i = i
  cells : ∀ i, ReadsAs p types η t.state t.img.labels i (s.img.get i)

namespace DetNamedSim

theorem labelledHeap (h : DetNamedSim p types limit η s t) :
    Ren.labelledHeap.rel η (s.state.heap,s.img.labels) (t.state.heap,t.img.labels) :=
  fun i => ⟨fun l => (h.cells (.byte l i)).2.2.1,fun l => (h.cells (.byte l i)).2.2.2⟩

open Placement.Provenance in
theorem labelled_read (h : DetNamedSim p types limit η s t)
    {B C : TagBook} {l o n ty v w live live' vs}
    (left : B.Realized s.img.labels.1 s.img.labels.2)
    (right : C.Realized t.img.labels.1 t.img.labels.2)
    (a : Loan p.wordWidth B s.state.heap v l o n ty live)
    (b : Loan p.wordWidth C t.state.heap w (η.locIso.fwd l) o n ty live')
    (auth : live) (auth' : live')
    (read : (s.state.heap.readBytesAtView v l o n >>= decode p.wordWidth s.state.heap.raw ty) = some vs) :
    (t.state.heap.readBytesAtView w (η.locIso.fwd l) o n >>= decode p.wordWidth t.state.heap.raw ty) =
      some (vs.map η.mapVal) :=
  Ren.labelled_read h.labelledHeap left right a b auth auth' s.cert.model.ok t.cert.model.ok read

theorem threads (h : DetNamedSim p types limit η s t) (k) :
    Option.Rel ((Ren.thread p types).rel η) (s.state.threads.find? k)
      (t.state.threads.find? (η.tidIso.fwd k)) := (h.cells (.thread k)).1

theorem refl (s : DetRunState p types limit) : DetNamedSim p types limit .id s s :=
  ⟨rfl,rfl,fun _ _ => rfl,rfl,Ren.val.seq.refl _,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,
    by intro i; cases i <;> exact (Ren.cell p types).refl _⟩

theorem symm (h : DetNamedSim p types limit η s t) : DetNamedSim p types limit η.symm t s := by
  refine ⟨(congrArg η.tidIso.inv h.main.symm).trans (η.tidIso.left_inv _),
    h.code.symm,?_,h.control.symm,Ren.val.seq.symm h.returned,h.loc.symm,h.tid.symm,?_,?_,?_⟩
  · intro i hi
    rw [← h.code] at hi
    exact (congrArg η.locIso.inv (h.permanent i hi).symm).trans (η.locIso.left_inv _)
  · intro i hi
    exact (congrArg η.locIso.inv (h.freshL i (h.loc.symm ▸ hi)).symm).trans (η.locIso.left_inv _)
  · intro i hi
    exact (congrArg η.tidIso.inv (h.freshT i (h.tid.symm ▸ hi)).symm).trans (η.tidIso.left_inv _)
  · intro i
    have r := (Ren.cell p types).symm (h.cells (i.atName η.symm))
    rw [show Place.atName η (i.atName η.symm) = i from Place.back η.symm i] at r
    exact r

theorem comp (h : DetNamedSim p types limit η s t) (g : DetNamedSim p types limit θ t u) :
    DetNamedSim p types limit (θ.comp η) s u := by
  refine ⟨(congrArg θ.tidIso.fwd h.main).trans g.main,h.code.trans g.code,?_,h.control.trans g.control,
    Ren.val.seq.comp h.returned g.returned,h.loc.trans g.loc,h.tid.trans g.tid,?_,?_,?_⟩
  · intro i hi
    exact (congrArg θ.locIso.fwd (h.permanent i hi)).trans (g.permanent i (h.code ▸ hi))
  · intro i hi
    exact (congrArg θ.locIso.fwd (h.freshL i hi)).trans (g.freshL i (h.loc ▸ hi))
  · intro i hi
    exact (congrArg θ.tidIso.fwd (h.freshT i hi)).trans (g.freshT i (h.tid ▸ hi))
  · intro i
    have r := (Ren.cell p types).comp (h.cells i) (g.cells (i.atName η))
    cases i <;> exact r

theorem operands (h : DetNamedSim p types limit η s t) (ks) :
    Operands p types η t.state t.img.labels ks (ks.map s.img.get) := by
  induction ks with
  | nil => trivial
  | cons i _ ih => exact ⟨h.cells i,ih⟩

private theorem completion {r w} (rel : (Ren.thread p types).rel η r w) :
    r.completed.isSome = w.completed.isSome := by
  have fid : r.funcId = w.funcId := congrArg Prod.fst rel.2.1
  have pair := rel.1 r.funcId
  dsimp only [Ren.pull] at pair
  rw [ite_eq_left rfl,ite_eq_left fid.symm] at pair
  generalize r.completed = a at pair ⊢
  generalize w.completed = b at pair ⊢
  cases pair <;> rfl

private theorem join_type {r i cap ds cs q next k}
    (get : s.state.threads.find? k = some r) (live : r.completed = none)
    (pc : r.expr = .threadJoin i cap ds cs q next) :
    ((types.get r.funcId).bind (·.valTy i)).any ValTy.isThreadId = true := by
  obtain ⟨_,g,_,valid,_⟩ := s.cert.model.valid
  have atK := valid.threads _ (packLogExt_refl _) k
  unfold ConcGhost.ThreadAt at atK
  rw [get] at atK
  generalize g.threads.find? k = opt at atK
  cases atK with
  | some h =>
    have body := h.2.2.1.body
    unfold ThreadBodyWf at body
    rw [live] at body
    obtain ⟨_,act,⟨ft,hit,tr,_⟩,_⟩ := body
    rw [pc] at tr
    obtain ⟨v,_,_,z,_,_,take,ty,_⟩ := tr.threadJoin_inv
    have value := of_decide_eq_true ty
    unfold Verify.Ctx.val at value
    rw [Verify.Ctx.take_preserves_vs take] at value
    rw [hit]
    exact (by rw [Option.bind_some,tr.agrees.values _ _ value]; rfl)

end DetNamedSim

namespace DetNamedSim

private theorem joined {r w} (rel : (Ren.thread p types).rel η r w) :
    r.joined = w.joined :=
  congrArg (fun z => z.2.2.2.2.2.2.2.2) rel.2.1

private theorem join_number {r w i k} (rel : (Ren.thread p types).rel η r w)
    (ty : ((types.get r.funcId).bind (·.valTy i)).any ValTy.isThreadId = true)
    (num : r.nat i = some k) : w.nat i = some (η.tidIso.fwd k) := by
  have fid : r.funcId = w.funcId := congrArg Prod.fst rel.2.1
  have regs := rel.2.2.2.1 r.funcId i
  dsimp only [Ren.pull] at regs
  rw [ite_eq_left rfl,ite_eq_left fid.symm,ty] at regs
  unfold ThreadState.nat ThreadState.word at num ⊢
  cases h : r.regs.find? i <;> rw [h] at regs num <;> try contradiction
  cases h' : w.regs.find? i <;> rw [h'] at regs
  · cases regs
  cases regs with
  | some eq =>
    rename_i x y
    cases x <;> try cases num
    cases y <;> try cases eq
    exact congrArg some (Eq.symm eq)

theorem enabled (sim : DetNamedSim p types limit η s t) (en : Enabled p s.state c) :
    Enabled p t.state (rename η c) := by
  have det : DetChoice (rename η c) := en.1
  suffices adm : AdmissibleChoice p t.state (rename η c) from
    ⟨det,adm,(t.cert.room _ det adm).1⟩
  obtain ⟨running,r,get,tid,live,alive,ok⟩ := en.2.1
  have run := sim.control
  rw [running] at run
  have status : t.state.status = .running := by
    cases k : t.state.status <;> rw [k] at run <;> first | rfl | cases run
  have cmp := sim.threads c.tid
  rw [get] at cmp
  cases hx : t.state.threads.find? (η.tidIso.fwd c.tid) <;> rw [hx] at cmp
  · cases cmp
  rename_i w
  cases cmp with
  | some rel =>
    have active := completion rel
    rw [live] at active
    have same : η.tidIso.fwd r.tid = w.tid := rel.2.2.1
    rw [tid] at same
    have pc : r.expr = w.expr := congrArg (fun z => z.2.2.2.1) rel.2.1
    refine ⟨status,w,hx,same.symm,?_,(joined rel).symm.trans alive,?_⟩
    · cases e : w.completed <;> rw [e] at active <;> first | rfl | cases active
    have atom := (s.control _ _ get).1.2.2.1
    rw [← pc]
    cases h : r.expr <;> rw [h] at ok atom <;> try trivial
    case step i next =>
      cases i <;> try trivial
      case mem op =>
        cases op <;> try trivial
        intro addr eq
        rw [det.1] at eq
        contradiction
      case effect op =>
        cases op <;> first | trivial | cases atom
    case threadJoin =>
      obtain ⟨k,child,vs,num,ne,find,done,free⟩ := ok
      have number := join_number rel (join_type (s := s) get live h) num
      have pair := sim.threads k
      rw [find] at pair
      cases hy : t.state.threads.find? (η.tidIso.fwd k) <;> rw [hy] at pair
      · cases pair
      cases pair with
      | some related =>
        have complete := completion related
        rw [done] at complete
        have present {α} {x : Option α} (e : x.isSome = true) : ∃ v, x = some v := by
          cases x with
          | none => cases e
          | some v => exact ⟨v,rfl⟩
        obtain ⟨_,complete⟩ := present complete.symm
        exact ⟨_,_,_,number,fun eq => ne (η.tidIso.injective (eq.trans rel.2.2.1.symm)),
          hy,complete,(joined related).symm.trans free⟩

private theorem vals (η : Naming) (vs) : Ren.val.seq.rel η vs (vs.map η.mapVal) := by
  induction vs with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl,ih⟩

private theorem records {cmd : Command} {vs i}
    (sim : DetNamedSim p types limit η s t)
    (first : Record p types s.img u.img .id i cmd vs)
    (second : Record p types t.img v.img η i cmd vs)
    (base : u.code = s.code) (code : u.code = v.code)
    (lo : u.state.heap.raw.nextLoc = v.state.heap.raw.nextLoc)
    (ti : u.state.nextTid = v.state.nextTid)
    (l : s.state.heap.raw.nextLoc ≤ u.state.heap.raw.nextLoc)
    (k : s.state.nextTid ≤ u.state.nextTid) : DetNamedSim p types limit η u v := by
  refine ⟨sim.main,code,by rw [base]; exact sim.permanent,?_,?_,lo,ti,fun j h => sim.freshL _ (Nat.le_trans l h),
    fun j h => sim.freshT _ (Nat.le_trans k h),?_⟩
  · rw [first.status,second.status]
    cases cmd.stop vs <;> rfl
  · rw [first.status,second.status]
    cases cmd.stop vs with
    | none => trivial
    | some xs => exact Ren.val.seq.comp (Ren.val.seq.symm (vals .id xs)) (vals η xs)
  intro j
  have a := first.cells j
  have b := second.cells j
  have loc : η.locIso.inv t.state.heap.raw.nextLoc = s.state.heap.raw.nextLoc := by
    rw [← sim.loc]
    exact (congrArg η.locIso.inv (sim.freshL _ (Nat.le_refl _)).symm).trans (η.locIso.left_inv _)
  have tid : η.tidIso.inv t.state.nextTid = s.state.nextTid := by
    rw [← sim.tid]
    exact (congrArg η.tidIso.inv (sim.freshT _ (Nat.le_refl _)).symm).trans (η.tidIso.left_inv _)
  rw [loc,tid] at b
  dsimp only [Naming.id,Bijection.id] at a
  split at b <;> rename_i eq <;> rw [eq] at a
  · have id : j.atName .id = j := by cases j <;> rfl
    change u.img.get (j.atName .id) = s.img.get (j.atName .id) at a
    rw [id] at a
    change (Ren.cell p types).rel η _ (v.img.get _)
    rw [a,b]
    exact sim.cells j
  · change ReadsAs p types .id u.state u.img.labels j _ at a
    unfold ReadsAs at a
    rw [show j.atName .id = j by cases j <;> rfl] at a
    exact (Ren.cell p types).comp ((Ren.cell p types).symm a) b

end DetNamedSim

theorem detNamedSim_simulation (p types limit) :
    Simulation (DetRunStep p types limit) (DetNamedSim p types limit) where
  refl := DetNamedSim.refl
  symm := by intro _ _ _ h; exact h.symm
  comp := by intro _ _ _ _ _ h g; exact h.comp g
  transfer := by
    intro η s t a x h left
    obtain ⟨c,r,f,get,ex,cx,_⟩ := left.actor
    obtain ⟨b,y,right,shot⟩ := DetRunStep.take (s := t) (h.enabled f.enabled)
    obtain ⟨d,w,g,get',ey,cy,_⟩ := right.actor
    have eq := g.actor.1.symm.trans shot.actor.1
    change d.tid = η.tidIso.fwd c.tid at eq
    have cmp := h.threads c.tid
    rw [get,← eq,get'] at cmp
    cases cmp with
    | some rel =>
      refine ⟨b,y,η,right,?_⟩
      have l := (ex.eval .id rfl (fun _ _ => rfl) rfl rfl r ((Ren.thread p types).refl _) _ (operands_id ..)).2.2
      rw [← h.code] at ey
      obtain ⟨el,et,k⟩ := ey.eval η h.main h.permanent
        (h.loc ▸ h.freshL _ (Nat.le_refl _)) (h.tid ▸ h.freshT _ (Nat.le_refl _)) r rel _ (h.operands _)
      apply h.records l k cx (cx.trans (h.code.trans cy.symm))
      · rw [ex.loc,ey.loc,h.loc,el]
      · rw [ex.tid,ey.tid,h.tid,et]
      · rw [ex.loc]; exact Nat.le_add_right _ _
      · rw [ex.tid]; exact Nat.le_add_right _ _

private theorem returned_map {η : Naming} {xs ys}
    (h : Det.Ren.val.seq.rel η xs ys) : xs.map η.mapVal = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys => rw [List.map_cons,show η.mapVal x = y from h.1,ih h.2]

theorem detNamedSim_observations (p types limit) :
    TerminalObservations (DetRunStep p types limit) (DetNamedSim p types limit)
      (fun st => st.state.outcome) where
  terminal := by
    rintro s o e t obs ⟨_,_,edge,_⟩
    unfold ConcState.outcome at obs
    rw [show s.state.status = .running from edge.enabled.2.1.1] at obs
    contradiction
  respects := by
    intro η s t a b sim left right
    have ctrl : Det.Ren.control s.state.status = Det.Ren.control t.state.status := sim.control
    have vals : (Det.Ren.returned s.state.status).map η.mapVal = Det.Ren.returned t.state.status :=
      returned_map sim.returned
    have logs : (s.state.heap.ioLog,s.state.heap.mmioLog) =
        (t.state.heap.ioLog,t.state.heap.mmioLog) :=
      by rw [s.cert.model.io,t.cert.model.io,s.cert.model.mmio,t.cert.model.mmio]
    unfold ConcState.outcome at left right
    rw [(Prod.mk.inj logs).1,(Prod.mk.inj logs).2] at left
    cases l : s.state.status <;> rw [l] at ctrl vals left <;> try contradiction
    all_goals
      cases r : t.state.status <;> rw [r] at ctrl vals right <;> try contradiction
    all_goals
      cases Option.some.inj left
      cases Option.some.inj right
      first
      | exact congrArg (fun vs => ConcOutcome.halted vs _ _) vals
      | cases ctrl; rfl

namespace Det

variable {s : ConcState} {t : ThreadState} {ft : FuncTypes}

private def Preserves {α : Type} (P : α → Prop) (x : Option α) := ∀ v, x = some v → P v

private theorem argument {α β} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (k : ∀ a, Preserves Q (f a)) : Preserves Q (o >>= f) := by
  intro b hit
  obtain ⟨a,_,run⟩ := option_bind_some hit
  exact k a b run

private theorem result {α} {P : α → Prop} {a} (h : P a) : Preserves P (some a) :=
  fun _ e => Option.some.inj e ▸ h

private theorem fail {α} {P : α → Prop} : Preserves P none := fun _ e => nomatch e

private def Allowed (ch : Change) := (Footprint.ofAction ch.2.2).isEffect = false ∨
    ch.2.2 = .stackOverflow ∨ ch.2.2 = .trap

local macro "detArg" : tactic => `(tactic| (refine argument ?_; intro))
local macro "detEnd" : tactic => `(tactic| (first | exact result (.inl rfl) | exact result (.inr (.inl rfl)) | exact result (.inr (.inr rfl)) | exact fail))

private theorem memory_allowed (op : MemOp) :
    Preserves (Allowed) (memory p ft limit c s t op) := by
  cases op <;> unfold memory
  case load | take =>
    detArg; split <;> try exact fail
    iterate 5 detArg
    detEnd
  case put | store =>
    detArg; split <;> try exact fail
    iterate 4 detArg
    detEnd
  case putTag =>
    detArg; dsimp; split
    · detEnd
    detArg; detArg; detEnd
  case pushStack =>
    dsimp; split
    · detEnd
    detArg; detEnd
  case popStack | freeCell =>
    detArg; split <;> try exact fail
    iterate 3 detArg
    try detEnd
    all_goals dsimp; split <;> try exact fail
    all_goals detArg; detEnd
  all_goals repeat first | detEnd | detArg

private theorem branch_allowed (op : NarrowCond) :
    Preserves (fun a => Allowed a.2) (narrow p ft c s t op) := by
  cases op <;> unfold narrow <;> dsimp
  case brSpawn =>
    split
    · detEnd
    intro z h
    obtain ⟨_,hs,h⟩ := option_bind_some h
    unfold Conc.spawn at hs
    obtain ⟨_,_,hs⟩ := option_bind_some hs
    obtain ⟨_,_,hs⟩ := option_bind_some hs
    obtain ⟨_,_,hs⟩ := option_bind_some hs
    cases hs; cases h
    exact .inl rfl
  case brMatch _ _ _ _ specs =>
    detArg; split <;> try exact fail
    iterate 6 detArg
    rename_i owner _ _ _ _ _ _ _ _
    cases owner <;> cases specs <;> try exact fail
    · detArg; detEnd
    · detArg; detArg; detEnd
  case brAllocCell =>
    detArg; split
    · detEnd
    detArg; split
    · rename_i hit
      obtain ⟨_,_,hit⟩ := option_bind_some hit
      cases hit; detEnd
    · detEnd
  case brNz =>
    detArg; detArg; split <;> try exact fail
    · detArg; split <;> detEnd
    · split <;> detEnd
  case brLtIdx =>
    iterate 3 detArg
    split <;> detEnd
  case brPoolCastPod =>
    iterate 3 detArg
    split
    case' isFalse => detArg
    all_goals detArg; split <;> detEnd
  case brUnconsLen => detArg; split <;> detEnd
  all_goals repeat first | detEnd | detArg | (split <;> detEnd)

theorem allowed (safe : Safe t.expr)
    (nx : ∀ r k, t.expr ≠ .exit r k) :
    Preserves (Allowed) (transition p ft zeroMmio noExtern limit s t c) := by
  obtain ⟨io,mmio,atom,_⟩ := safe
  unfold transition
  cases pc : t.expr
  case step instr next =>
    rw [pc] at io mmio atom
    cases instr with
    | effect op => cases op <;> first | cases io | cases mmio | cases atom
    | mem => exact memory_allowed _
    | ghost op =>
      cases op <;> try cases atom
      all_goals repeat first | detEnd | detArg
    | pure => detArg; detEnd
  case branch op arms =>
    intro ch step
    obtain ⟨⟨i,a,b,act⟩,narrowed,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    exact branch_allowed op _ narrowed
  case exit => exact False.elim (nx _ _ pc)
  case call =>
    unfold call
    dsimp; split
    · detEnd
    split
    · detArg; detArg; split
      · detEnd
      detArg; exact fail
    · detArg; detEnd
  case ret =>
    detArg; detArg; split
    · detEnd
    · detArg; detEnd
  all_goals repeat first | detEnd | detArg


end Det

theorem DetRunStep.localAction (h : DetRunStep p types limit s a u) :
    (Footprint.ofAction a.action).isEffect = false := by
  have clean := h.clean
  obtain ⟨_,_,f,get,_⟩ := h
  obtain ⟨_,_,_,valid,_,empty,_⟩ := s.cert.active f.enabled.2.1.1
  obtain ⟨_,hit,_,live,_⟩ := f.enabled.2.1.2
  cases Option.some.inj (hit.symm.trans get)
  obtain ⟨_,_,_,_,tr,_⟩ := f.unpack hit
  exact (Det.allowed (s.control _ _ hit).1 (fun _ _ => noExit_pc valid empty hit live) _ tr).resolve_right
    (fun z => z.elim clean.2.2 clean.2.1)

namespace Det

variable {ww : WordWidth}

variable {st : ConcState} {g : ConcGhost} {l i : Nat}

theorem footprint.accesses (r : ThreadState) (h : (Footprint.ofAction a.action).Accesses l i) :
    (footprint ww r a).Accesses l i := by
  rcases h with ⟨o,n,m,lo,hi⟩ | write
  · exact .inl ⟨o,n,List.mem_append_left _ m,lo,hi⟩
  exact .inr write

theorem footprint.uses (r : ThreadState) (h : (Footprint.ofAction a.action).Uses l) :
    (footprint ww r a).Uses l := by
  rcases h with life | ⟨o,n,read|write⟩
  · exact .inl life
  · exact .inr ⟨o,n,.inl (List.mem_append_left _ read)⟩
  exact .inr ⟨o,n,.inr write⟩

variable {ta tb : ThreadState}

theorem Rights.write (h : Rights ww st g a ta) (w : (Footprint.ofAction a.action).Writes l i) :
    l < st.heap.raw.nextLoc ∧ HasWrite g a.tid l i := by
  suffices actionTouchesByte a.action l i .write by
    obtain ⟨le,ok⟩ := h.access _ _ _ this
    exact ⟨le,ok.write⟩
  generalize a.action = act at w ⊢
  rcases w with ⟨_,_,mem,lo,hi⟩ | mem
  · cases act <;> try solve | cases mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,lo,hi,rfl⟩
  cases act <;> try solve | cases mem
  exact ⟨(List.mem_singleton.mp mem).symm,rfl⟩

theorem Rights.readRange (h : Rights ww st g a ta) {o n}
    (mem : (l,o,n) ∈ (footprint ww ta a).reads) :
    0 < n ∧ ∀ i, o ≤ i → i < o+n →
      l < st.heap.raw.nextLoc ∧ CanRead st.heap.raw g a.tid l i := by
  rcases List.mem_append.mp mem with ordinary | extra
  · cases eq : a.action <;> rw [eq] at ordinary <;> try solve | cases ordinary
    cases List.mem_singleton.mp ordinary
    refine ⟨h.load _ _ _ eq, fun i lo hi => h.access _ _ .read ?_⟩
    rw [eq]
    exact ⟨rfl,lo,hi,rfl⟩
  cases ptr : closurePtr ta with
  | none => rw [ptr] at extra; cases extra
  | some p =>
    obtain ⟨k,j⟩ := p
    rw [ptr] at extra
    cases List.mem_singleton.mp extra
    obtain ⟨old,read⟩ := h.closure _ _ ptr
    exact ⟨ww.byteWidth_pos, fun i lo hi => ⟨old,read i lo hi⟩⟩

theorem Rights.read (h : Rights ww st g a ta) (read : Footprint.Covers (footprint ww ta a).reads l i) :
    l < st.heap.raw.nextLoc ∧ CanRead st.heap.raw g a.tid l i := by
  obtain ⟨_,_,mem,lo,hi⟩ := read
  exact (h.readRange mem).2 i lo hi

theorem Rights.apart (h : Rights ww st g a ta) (k : Rights ww st g b tb) (sep : g.Separated)
    (ne : a.tid ≠ b.tid) (w : (Footprint.ofAction a.action).Writes l i) :
    ¬ (footprint ww tb b).Accesses l i := by
  intro r
  have wr := (h.write w).2
  rcases r with r | r
  · exact ne (wr.separated sep (k.read r).2)
  exact ne (wr.unique sep (k.write r).2)

theorem Rights.uses (h : Rights ww st g a ta) (u : (footprint ww ta a).Uses l) :
    l ∈ (Footprint.ofAction a.action).allocs ∨
    ∃ i, (footprint ww ta a).Accesses l i := by
  rcases u with (free|new) | ⟨o,n,r|w⟩
  · exact .inr ⟨0,.inr (.inr free)⟩
  · exact .inl new
  · have pos := (h.readRange r).1
    exact .inr ⟨o,.inl ⟨o,n,r,Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩⟩
  · have pos : 0 < n := by
      change (l,o,n) ∈ (Footprint.ofAction a.action).writes at w
      cases eq : a.action <;> rw [eq] at w <;> try solve | cases w
      cases List.mem_singleton.mp w
      exact h.store _ _ _ _ eq
    exact .inr ⟨o,.inr (.inl ⟨o,n,w,Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩)⟩

theorem Rights.old (h : Rights ww st g a ta) (access : (footprint ww ta a).Accesses l i) :
    l < st.heap.raw.nextLoc := access.elim (fun h' => (h.read h').1) (fun h' => (h.write h').1)

theorem alloc_mem (m : l ∈ (Footprint.ofAction a.action).allocs) :
    ∃ d n i, a.action = .alloc l d n i := by
  cases e : a.action <;> rw [e] at m <;> try solve | cases m
  cases List.mem_singleton.mp m
  exact ⟨_,_,_,rfl⟩

theorem spawn_mem (m : i ∈ (Footprint.ofAction a.action).spawns) : a.action = .spawn i := by
  cases e : a.action <;> rw [e] at m <;> try solve | cases m
  cases List.mem_singleton.mp m
  rfl

theorem join_mem (m : i ∈ (Footprint.ofAction a.action).joins) : a.action = .join i := by
  cases e : a.action <;> rw [e] at m <;> try solve | cases m
  cases List.mem_singleton.mp m
  rfl

theorem Rights.life (h : Rights ww st g a ta) (k : Rights ww st g b tb) (sep : g.Separated)
    (ne : a.tid ≠ b.tid) (no : ¬ BothAlloc a.action b.action)
    (fresh : ∀ l ∈ (Footprint.ofAction a.action).allocs, l = st.heap.raw.nextLoc)
    (fresh' : ∀ l ∈ (Footprint.ofAction b.action).allocs, l = st.heap.raw.nextLoc)
    (change : (Footprint.ofAction a.action).ChangesLifetime l)
    (use : (footprint ww tb b).Uses l) : False := by
  rcases k.uses use with m | ⟨i,r⟩
  · rcases change with free | new
    · exact Nat.ne_of_lt (h.write (i := 0) (.inr free)).1 (fresh' l m)
    obtain ⟨_,_,_,eq⟩ := alloc_mem new
    obtain ⟨_,_,_,eq'⟩ := alloc_mem m
    exact no ⟨_,_,_,_,_,_,_,eq,eq'⟩
  rcases change with free | new
  · exact h.apart k sep ne (.inr free) r
  exact Nat.ne_of_lt (k.old r) (fresh _ new)

theorem Rights.children (h : Rights ww st g a ta) (k : Rights ww st g b tb) (sep : g.Separated)
    (ne : a.tid ≠ b.tid) (no : ¬ BothSpawn a.action b.action)
    (fresh : ∀ i ∈ (Footprint.ofAction a.action).spawns, i = st.nextTid)
    (fresh' : ∀ i ∈ (Footprint.ofAction b.action).spawns, i = st.nextTid)
    (left : (Footprint.ofAction a.action).Child i)
    (right : (Footprint.ofAction b.action).Child i) : False := by
  rcases left with m|m <;> rcases right with n|n
  · exact no ⟨i,spawn_mem m,spawn_mem n⟩
  · exact Nat.ne_of_lt (k.join i (join_mem n)).1 (fresh _ m)
  · exact Nat.ne_of_lt (h.join i (join_mem m)).1 (fresh' _ n)
  obtain ⟨_,_,hit,full⟩ := h.join i (join_mem m)
  obtain ⟨_,_,hit',held⟩ := k.join i (join_mem n)
  exact ne (LambekSpec.thread_unique (key := .threadHandle i) sep hit hit'
    (by rw [full]; exact Perm.exclusive_share_one) (by rw [held]; intro h; cases h))

end Det

theorem DetRunStep.fresh (step : DetRunStep p types limit s a u) :
    (∀ l ∈ (Footprint.ofAction a.action).allocs, l = s.state.heap.raw.nextLoc) ∧
    (∀ i ∈ (Footprint.ofAction a.action).spawns, i = s.state.nextTid) := by
  obtain ⟨_,t,_,_,ex,_⟩ := step.actor
  have kind := ex.kind
  generalize s.code t = cmd at kind
  cases cmd with
  | ordinary =>
    constructor
    · intro l m
      obtain ⟨_,_,_,e⟩ := alloc_mem m
      exact False.elim (kind.1 _ _ _ _ e)
    · exact fun _ m => False.elim (kind.2 _ (spawn_mem m))
  | alloc =>
    obtain ⟨d,e⟩ := kind
    rw [e]
    exact ⟨fun _ h => List.mem_singleton.mp h,fun _ h => nomatch h⟩
  | spawn =>
    change a.action = .spawn _ at kind
    rw [kind]
    exact ⟨fun _ h => (nomatch h),fun _ h => List.mem_singleton.mp h⟩

theorem det_peak_coverage (p types limit) :
    PeakCoverage (DetRunStep p types limit) (DetNamedSim p types limit) DetCompeting := by
  intro s x y a b left right
  by_cases eq : a.tid = b.tid
  · cases left.unique right eq
    exact .inl ⟨.id,.refl _⟩
  refine .inr ⟨eq,?_⟩
  have member : ∀ (k : Nat) (ks : List Nat), Decidable (k ∈ ks) := by
    intro k ks
    induction ks with
    | nil => exact isFalse (fun h => nomatch h)
    | cons j js ih =>
      by_cases eq : k = j
      · subst j; exact isTrue (.head _)
      cases ih with
      | isTrue yes => exact isTrue (.tail _ yes)
      | isFalse no => exact isFalse (fun h => (List.mem_cons.mp h).elim eq no)
  have noAlloc : Decidable (BothAlloc a.action b.action) := by
    letI := member s.state.heap.raw.nextLoc (Footprint.ofAction a.action).allocs
    letI := member s.state.heap.raw.nextLoc (Footprint.ofAction b.action).allocs
    by_cases h : s.state.heap.raw.nextLoc ∈ (Footprint.ofAction a.action).allocs ∧
        s.state.heap.raw.nextLoc ∈ (Footprint.ofAction b.action).allocs
    · apply isTrue
      obtain ⟨_,_,_,x⟩ := alloc_mem h.1
      obtain ⟨_,_,_,y⟩ := alloc_mem h.2
      exact ⟨_,_,_,_,_,_,_,x,y⟩
    apply isFalse
    rintro ⟨l,_,_,_,_,_,_,ha,hb⟩
    have old := left.fresh.1 l (by rw [ha]; exact .head _)
    apply h
    rw [← old,ha,hb]
    exact ⟨.head _,.head _⟩
  have noSpawn : Decidable (BothSpawn a.action b.action) := by
    by_cases h : a.action = .spawn s.state.nextTid ∧ b.action = .spawn s.state.nextTid
    · exact .isTrue ⟨_,h⟩
    apply isFalse
    rintro ⟨k,ha,hb⟩
    have old := left.fresh.2 k (by rw [ha]; exact .head _)
    exact h (old ▸ (And.intro ha hb))
  cases noAlloc with
  | isTrue yes => exact .inr (.inl yes)
  | isFalse no =>
    cases noSpawn with
    | isTrue yes => exact .inr (.inr yes)
    | isFalse ns =>
      have ⟨fl,ft⟩ := left.fresh
      have ⟨gl,gt⟩ := right.fresh
      have al := left.localAction
      have bl := right.localAction
      obtain ⟨c,r,h,get,_⟩ := left
      obtain ⟨d,w,k,get',_⟩ := right
      obtain ⟨_,_,_,valid,_,_,check⟩ := s.cert.active h.enabled.2.1.1
      have l := (check c r x.state a h.enabled get h.run).1
      have rgt := (check d w y.state b k.enabled get' k.run).1
      have rev : ¬ BothAlloc b.action a.action := by
        rintro ⟨_,_,_,_,_,_,_,a,b⟩
        exact no ⟨_,_,_,_,_,_,_,b,a⟩
      exact .inl ⟨eq,fun _ _ wr rd => l.apart rgt valid.separated eq wr (footprint.accesses w rd),
        fun _ _ wr rd => rgt.apart l valid.separated (Ne.symm eq) wr (footprint.accesses r rd),
        fun _ ch use => l.life rgt valid.separated eq no fl gl ch (footprint.uses w use),
        fun _ ch use => rgt.life l valid.separated (Ne.symm eq) rev gl fl ch (footprint.uses r use),
        fun _ => l.children rgt valid.separated eq ns ft gt,al,bl⟩

namespace Det

abbrev Patch := Place → Option Cell

def ApplyAt (p : Prog) (types : ProgTypes) (η : Naming)
    (s x : Image) (f : Patch) (i : Place) :=
  match f i with
  | none => x.get (i.atName η) = s.get (i.atName η)
  | some v => ReadsAs p types η x.st x.labels i v

theorem swapAt {s x y u v : Image} {i : Place} {f g : Patch}
    (old : ReadsAs p types η s.st s.labels i (s.get i))
    (sx : ApplyAt p types .id s x f i) (xu : ApplyAt p types .id x u g i)
    (sy : ApplyAt p types η s y g i) (yv : ApplyAt p types η y v f i)
    (sep : ∀ a b, f i = some a → g i = some b → False) :
    ReadsAs p types η v.st v.labels i (u.get i) := by
  have id : i.atName .id = i := by cases i <;> rfl
  unfold ApplyAt at sx xu sy yv
  unfold ReadsAs Image.get at *
  rw [id] at sx xu
  cases e : f i <;> rw [e] at sx yv <;>
    cases k : g i <;> rw [k] at xu sy
  · rw [xu,sx,yv,sy]
    exact old
  · rw [yv]
    exact (Ren.cell p types).comp ((Ren.cell p types).symm xu) sy
  · rw [xu]
    exact (Ren.cell p types).comp ((Ren.cell p types).symm sx) yv
  · exact False.elim (sep _ _ e k)

variable {ww : WordWidth}

theorem Touch.apart {st : ConcState} {i t u} (act : Active st a.tid) (act' : Active st b.tid)
    (sep : IndependentEvents a b)
    (apart : ∀ l j, (Footprint.ofAction a.action).Writes l j → ¬ (footprint ww u b).Accesses l j)
    (w : Touch ww st a t true i) (flag) (r : Touch ww st b u flag i) : False := by
  cases i with
  | thread => exact Slot.disjoint act act' sep w r
  | block => exact sep.2.leftLife _ w (.inl r)
  | byte =>
    apply apart _ _ w
    cases flag
    · exact r
    · exact .inr r

theorem Execution.patchAt {s x : Image} {code t}
    (ex : Execution p types code s x a t) (i) :
    ApplyAt p types .id s x (patch code s t) i :=
  (ex.eval .id rfl (fun _ _ => rfl) rfl rfl t ((Ren.thread p types).refl _) _ (operands_id ..)).2.2.cells i

theorem Execution.frame {s x : Image} {code t i} (ex : Execution p types code s x a t)
    (outside : ¬Touch p.wordWidth s.st a t true i) : x.get i = s.get i := by
  have h := ex.patchAt i
  unfold ApplyAt at h
  cases e : patch code s t i <;> rw [e] at h
  · rw [show i.atName .id = i by cases i <;> rfl] at h
    exact h
  exact False.elim (outside (ex.writes i _ e))

theorem Execution.unchanged {s x y : Image} {code t w}
    (ex : Execution p types code s x a t) (ey : Execution p types code s y b w)
    (act : Active s.st a.tid) (act' : Active s.st b.tid)
    (sep : IndependentEvents a b)
    (apart : ∀ l j, (Footprint.ofAction a.action).Writes l j → ¬ (footprint p.wordWidth w b).Accesses l j)
    (gate : Gate s.st x.st b.action) (i : Place) :
    patch code x w i = patch code s w i := by
  have inputs : (code w).inputs.map x.get = (code w).inputs.map s.get := by
    have same := ey.reads
    generalize (code w).inputs = ks at same ⊢
    induction ks with
    | nil => rfl
    | cons j js ih =>
      have eq := ex.frame (i := j) fun h =>
        Touch.apart act act' sep apart h false (same _ (.head _))
      rw [List.map_cons,List.map_cons,eq,ih (fun _ m => same _ (.tail _ m))]
  unfold patch
  rw [inputs]
  have kind := ey.kind
  generalize code w = cmd at kind ⊢
  cases cmd with
  | ordinary => rfl
  | alloc =>
    obtain ⟨_,e⟩ := kind
    rw [e] at gate
    rw [← (gate rfl).2]
    rfl
  | spawn =>
    change b.action = .spawn _ at kind
    rw [kind] at gate
    rw [← gate rfl]
    rfl

theorem Shot.other {t} (f : Shot s.base c a x.base) (g : Shot s.base d b y.base)
    (get : s.state.threads.find? d.tid = some t)
    (ne : a.tid ≠ b.tid) : x.state.threads.find? d.tid = some t := by
  have eq := (f.update.threads b.tid).frame (fun h => h.elim (Ne.symm ne)
    (fun z => z.2 g.actor.2))
  rw [g.actor.1] at eq
  exact eq.symm.trans get

theorem Shot.running (f : Shot s.base c a x.base) (g : Shot s.base d b y.base)
    (ne : a.tid ≠ b.tid) (localAct : (Footprint.ofAction a.action).isEffect = false) :
    x.state.status = .running :=
  f.update.localRun localAct ⟨_,Ne.symm ne,g.actor.2⟩

theorem shot_step {w} (f : Shot s.base c a x.base) (g : Shot s.base d b y.base)
    (get : s.state.threads.find? d.tid = some w) (ne : a.tid ≠ b.tid)
    {z} (r : Shot x.base d b z) :
    ∃ u, DetRunStep p types limit x b u ∧ u.state = z.state ∧
      Execution p types x.code x.img u.img b w ∧ u.code = x.code := by
  have atX := f.other g get ne
  let u := x.advance r.enabled atX r.run
  obtain ⟨_,_,_,_,_,_,check⟩ := x.cert.active r.enabled.2.1.1
  exact ⟨u,⟨d,w,⟨rfl,r.enabled,r.run⟩,atX,rfl,rfl,rfl⟩,rfl,
    (check _ _ _ _ r.enabled atX r.run).2,rfl⟩

end Det

/-- The two residuals and the concrete equality are the construction
underlying stepConc_footprints. Retain the choices to propagate tags. -/
theorem det_independent (left : DetRunStep p types limit s a x)
    (right : DetRunStep p types limit s b y) (sep : IndependentEvents a b) :
    ∃ u v, DetRunStep p types limit x b u ∧ DetRunStep p types limit y a v ∧
      DetNamedSim p types limit .id u v := by
  obtain ⟨c,t,f,get,ex,cx,_⟩ := left.actor
  obtain ⟨d,w,g,get',ey,cy,_⟩ := right.actor
  obtain ⟨_,_,_,valid,_,_,check⟩ := s.cert.active f.enabled.2.1.1
  have l := (check c t x.state a f.enabled get f.run).1
  have r := (check d w y.state b g.enabled get' g.run).1
  have ab := fun i j => l.apart (l := i) (i := j) r valid.separated sep.1
  have ba := fun i j => r.apart (l := i) (i := j) l valid.separated sep.symm.1
  obtain ⟨z,down,h⟩ := residual f g sep
  obtain ⟨z',across,k⟩ := residual g f sep.symm
  have same := update_swap (s := s.base) (x := x.base) (y := y.base) (u := z) (v := z')
    f.actor.2 g.actor.2 sep k h
  obtain ⟨u,bu,uz,eu,cu⟩ := shot_step f g get' sep.1 down
  obtain ⟨v,av,vz,ev,cv⟩ := shot_step g f get sep.symm.1 across
  have st : u.state.status = v.state.status := by rw [uz,vz,same.status]
  refine ⟨u,v,bu,av,rfl,(cu.trans cx).trans (cv.trans cy).symm,
    fun _ _ => rfl,congrArg Ren.control st,?_,?_,?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · rw [st]; exact Ren.val.seq.refl _
  · rw [uz,vz,same.next]
  · rw [uz,vz,same.tid]
  intro i
  rw [cx] at eu
  rw [cy] at ev
  have xu := eu.patchAt i
  have yv := ev.patchAt i
  unfold ApplyAt at xu yv
  rw [ex.unchanged ey f.actor.2 g.actor.2 sep ab (gate_of_sep f sep) i] at xu
  rw [ey.unchanged ex g.actor.2 f.actor.2 sep.symm ba (gate_of_sep g sep.symm) i] at yv
  apply swapAt (s.cert.support .id (fun _ _ => rfl) (fun _ _ => rfl) i)
    (ex.patchAt i) xu (ey.patchAt i) yv
  exact fun _ _ e e' => Touch.apart f.actor.2 g.actor.2 sep ab (ex.writes _ _ e) true (ey.writes _ _ e')


namespace Det

inductive Fresh : Command → Bool → Prop
  | alloc {n a stack f} : Fresh (.alloc n a stack f) false
  | spawn {f g} : Fresh (.spawn f g) true

def incL (tid : Bool) : Nat := if tid then 0 else 1
def incT (tid : Bool) : Nat := if tid then 1 else 0

def NewEvent (tid : Bool) (a : ConcAction) : Prop :=
  if tid then ∃ k, a = .spawn k else ∃ l d n i, a = .alloc l d n i

variable {cmd : Command} {tid : Bool} {r w : ThreadState}

theorem fresh_cmd {st} (k : cmd.Kind st a.action) (e : NewEvent tid a.action) : Fresh cmd tid := by
  cases tid
  · obtain ⟨_,_,_,_,eq⟩ := e
    rw [eq] at k
    cases cmd with
    | alloc => exact .alloc
    | spawn => cases k
    | ordinary => exact False.elim (k.1 _ _ _ _ rfl)
  obtain ⟨_,eq⟩ := e
  rw [eq] at k
  cases cmd with
  | alloc => obtain ⟨_,h⟩ := k; cases h
  | spawn => exact .spawn
  | ordinary => exact False.elim (k.2 _ rfl)

theorem Fresh.counts (f : Fresh cmd tid) : cmd.dLoc = incL tid ∧ cmd.dTid = incT tid := by
  cases f <;> exact ⟨rfl,rfl⟩

theorem Fresh.blank (f : Fresh cmd tid) : cmd.inputs = [] ∧ cmd.stop [] = none := by
  cases f <;> exact ⟨rfl,rfl⟩

theorem fresh_residual (f : Shot s.base c a x.base) (g : Shot s.base d b y.base)
    (get : s.state.threads.find? d.tid = some w) (ne : a.tid ≠ b.tid)
    (localAct : (Footprint.ofAction a.action).isEffect = false)
    (new : NewEvent tid b.action) :
    ∃ b' u, DetRunStep p types limit x b' u ∧ Execution p types x.code x.img u.img b' w ∧
      u.code = x.code := by
  have after := f.other g get ne
  have adm : AdmissibleChoice p x.state d := by
    obtain ⟨z,hit,id,active,live,choice⟩ := g.enabled.2.1.2
    cases Option.some.inj (hit.symm.trans get)
    refine ⟨f.running g ne localAct,w,after,id,active,live,?_⟩
    have atom := (s.control _ _ hit).1.2.2.1
    cases pc : w.expr <;> rw [pc] at atom <;> try trivial
    case step i next =>
      cases i <;> try trivial
      case mem op =>
        cases op <;> try trivial
        intro addr eq
        rw [g.enabled.1.1] at eq
        contradiction
      case effect op => cases op <;> first | trivial | cases atom
    case threadJoin =>
      obtain ⟨_,_,_,_,tr,_⟩ := g.unpack hit
      unfold transition at tr
      rw [pc] at tr
      iterate 5 obtain ⟨_,_,tr⟩ := option_bind_some tr
      cases tid
      · obtain ⟨_,_,_,_,eq⟩ := new
        rw [eq] at tr; cases tr
      obtain ⟨_,eq⟩ := new
      rw [eq] at tr; cases tr
  have en : Enabled p x.state d := ⟨g.enabled.1,adm,(x.cert.room d g.enabled.1 adm).1⟩
  obtain ⟨z,e,run,_⟩ := x.cert.model.progress _ en
  obtain ⟨_,_,_,_,_,_,check⟩ := x.cert.active adm.1
  exact ⟨e,x.advance en after run,⟨d,w,⟨rfl,en,run⟩,after,rfl,rfl,rfl⟩,
    (check _ _ _ _ en after run).2,rfl⟩

theorem Execution.fresh {code : Decoder} {s x : Image}
    (h : Execution p types code s x a r) (f : Fresh (code r) tid) :
    Record p types s x .id r.tid (code r) [] :=
  (h.eval .id rfl (fun _ _ => rfl) rfl rfl r ((Ren.thread p types).refl _) [] (by rw [f.blank.1]; trivial)).2.2

private theorem bind_rel {t : ThreadState} {dst : Nat} {v w : RawVal}
    (stable : (Ren.thread p types).rel η t t)
    (value : (if ((types.get t.funcId).bind (·.valTy dst)).any ValTy.isThreadId
      then Ren.word else Ren.val).rel η v w) :
    (Ren.thread p types).rel η (bindName t dst v) (bindName t dst w) := by
  refine ⟨stable.1,stable.2.1,stable.2.2.1,?_,stable.2.2.2.2⟩
  intro fn j
  have old := stable.2.2.2.1 fn j
  dsimp only [Ren.pull,bindName] at old ⊢
  by_cases fid : t.funcId = fn
  · subst fn
    rw [ite_eq_left rfl] at old
    rw [ite_eq_left rfl,ite_eq_left rfl]
    by_cases eq : j = dst
    · subst j
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      exact .some value
    rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
    exact old
  rw [ite_eq_right fid,ite_eq_right fid]
  exact .none

private theorem bind_block_rel {t : ThreadState} (stable : (Ren.thread p types).rel η t t)
    (dst n al stack l) :
    (Ren.thread p types).rel η (bindBlock t dst n al stack (η.locIso.inv l))
      (bindBlock t dst n al stack l) := by
  have b := bind_rel (dst := dst) (v := .ptr (η.locIso.inv l) 0) (w := .ptr l 0) stable (by
    split <;> exact congrArg (fun k => RawVal.ptr k 0) (η.locIso.right_inv l))
  refine ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,?_,b.2.2.2.2.2⟩
  cases stack
  · exact stable.2.2.2.2.1
  exact ⟨⟨η.locIso.right_inv _,rfl⟩,stable.2.2.2.2.1⟩

private theorem bind_tid_rel {t : ThreadState} {dst i}
    (stable : (Ren.thread p types).rel η t t)
    (ty : ((types.get t.funcId).bind (·.valTy dst)).any ValTy.isThreadId = true)
    (small : i < p.wordWidth.maxAddr) (small' : η.tidIso.inv i < p.wordWidth.maxAddr) :
    (Ren.thread p types).rel η (bindName t dst (.word (UInt64.ofNat (η.tidIso.inv i))))
      (bindName t dst (.word (UInt64.ofNat i))) := by
  apply bind_rel stable
  rw [ite_eq_left ty]
  change η.tidIso.fwd (UInt64.ofNat (η.tidIso.inv i)).toNat = (UInt64.ofNat i).toNat
  rw [show (UInt64.ofNat i).toNat = i from UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le small p.wordWidth.maxAddr_le_u64),
    show (UInt64.ofNat (η.tidIso.inv i)).toNat = _ from UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le small' p.wordWidth.maxAddr_le_u64),
    η.tidIso.right_inv]

private theorem thread_cell {t u} (rel : (Ren.thread p types).rel η t u) :
    (Ren.cell p types).rel η {thread := some t} {thread := some u} :=
  ⟨.some rel,rfl,.none,trivial⟩

private theorem swapped_output {st : ConcState} {actor l k}
    (oldL : ∀ i, i < st.heap.raw.nextLoc → η.locIso.fwd i = i)
    (oldT : ∀ i, i < st.nextTid → η.tidIso.fwd i = i)
    (old : actor < st.nextTid)
    (templates : Templates p types st cmd) (fresh : Fresh cmd tid)
    (bound : cmd.dTid = 1 → k < p.wordWidth.maxAddr)
    (other : cmd.dTid = 1 → η.tidIso.inv k < p.wordWidth.maxAddr) (i : Place) :
    Option.Rel ((Ren.cell p types).rel η)
      (cmd.output actor (η.locIso.inv l) (η.tidIso.inv k) [] i)
      (cmd.output actor l k [] (i.atName η)) := by
  have actorEq : i.atName η = .thread actor ↔ i = .thread actor := by
    have stays : Place.atName η (.thread actor) = .thread actor :=
      congrArg Place.thread (oldT actor old)
    constructor
    · intro eq
      have back := congrArg (Place.atName η.symm) (eq.trans stays.symm)
      rw [Place.back,Place.back] at back
      exact back
    · rintro rfl; exact stays
  cases fresh with
  | @alloc n al stack f =>
    obtain ⟨t,d,stable,result⟩ := templates
    have blockEq : i.atName η = .block l ↔ i = .block (η.locIso.inv l) := by
      constructor
      · intro eq
        exact (Place.back η i).symm.trans (congrArg (Place.atName η.symm) eq)
      · rintro rfl
        exact congrArg Place.block (η.locIso.right_inv l)
    dsimp only [Command.output]
    simp only [actorEq,blockEq,result]
    split
    · exact .some (thread_cell (bind_block_rel (stable η oldL oldT) _ _ _ _ _))
    split
    · exact .some ⟨.none,rfl,.none,trivial⟩
    exact .none
  | @spawn f g =>
    obtain ⟨t,u,d,stable,child,ty,result,start⟩ := templates
    have childEq : i.atName η = .thread k ↔ i = .thread (η.tidIso.inv k) := by
      constructor
      · intro eq
        exact (Place.back η i).symm.trans (congrArg (Place.atName η.symm) eq)
      · rintro rfl
        exact congrArg Place.thread (η.tidIso.right_inv k)
    dsimp only [Command.output]
    simp only [actorEq,childEq,result,start]
    split
    · exact .some (thread_cell (bind_tid_rel (stable η oldL oldT) ty (bound rfl) (other rfl)))
    split
    · have h := child η oldL oldT
      exact .some (thread_cell ⟨h.1,h.2.1,η.tidIso.right_inv _,h.2.2.2⟩)
    exact .none

theorem swap_record {st : ConcState} {z z' : Image} {code : Decoder}
    (oldL : ∀ i, i < st.heap.raw.nextLoc → η.locIso.fwd i = i)
    (oldT : ∀ i, i < st.nextTid → η.tidIso.fwd i = i)
    (old : r.tid < st.nextTid) (templates : Templates p types st (code r))
    (fresh : Fresh (code r) tid) (edge : Execution p types code z z' a r)
    (other : (code r).dTid = 1 → η.tidIso.inv z.st.nextTid < p.wordWidth.maxAddr) :
    Record p types z z' η r.tid (code r) [] := by
  have h := edge.fresh fresh
  constructor
  · rw [h.status,fresh.blank.2]; rfl
  intro i
  have original := h.cells (i.atName η)
  have rel := swapped_output (l := z.st.heap.raw.nextLoc) oldL oldT old templates fresh edge.fit other i
  unfold ReadsAs at original
  rw [show (i.atName η).atName .id = i.atName η by cases i <;> rfl] at original
  dsimp only [Naming.id,Bijection.id] at original
  generalize (code r).output r.tid z.st.heap.raw.nextLoc z.st.nextTid [] (i.atName η) = x
    at rel original
  generalize (code r).output r.tid (η.locIso.inv z.st.heap.raw.nextLoc)
    (η.tidIso.inv z.st.nextTid) [] i = y at rel ⊢
  cases rel with
  | none => exact original
  | some pair => exact (Ren.cell p types).comp pair original

theorem Fresh.disjoint {cmd' : Command} {i : Place} {l k t w : Nat} {a b : Cell}
    (f : Fresh cmd tid) (g : Fresh cmd' tid) (ne : t ≠ w)
    (lt : t < k) (lw : w < k)
    (left : cmd.output t l k [] i = some a)
    (right : cmd'.output w (l + incL tid) (k + incT tid) [] i = some b) : False := by
  cases f <;> cases g
  · rw [Command.output] at left
    rw [Command.output,show incL false = 1 from rfl] at right
    dsimp only at left right
    split at left
    · rename_i eq
      subst i
      rw [ite_eq_right (fun h => ne (Place.thread.inj h)),ite_eq_right (by intro h; cases h)] at right
      contradiction
    split at left <;> try contradiction
    rename_i eq
    subst i
    rw [ite_eq_right (by intro h; cases h),
      ite_eq_right (fun h => (show l ≠ l+1 from Nat.ne_of_lt (Nat.lt_succ_self l)) (Place.block.inj h))] at right
    contradiction
  rw [Command.output] at left
  rw [Command.output,show incT true = 1 from rfl] at right
  dsimp only at left right
  split at left
  · rename_i eq
    subst i
    rw [ite_eq_right (fun h => ne (Place.thread.inj h)),
      ite_eq_right (fun h => (show t ≠ k+1 from Nat.ne_of_lt (Nat.lt_succ_of_lt lt)) (Place.thread.inj h))] at right
    contradiction
  split at left <;> try contradiction
  rename_i eq
  subst i
  rw [ite_eq_right (fun h => Nat.ne_of_gt lw (Place.thread.inj h)),
    ite_eq_right (fun h => (show k ≠ k+1 from Nat.ne_of_lt (Nat.lt_succ_self k)) (Place.thread.inj h))] at right
  contradiction

def exchange (s : ConcState) (tid : Bool) :=
  if tid then Naming.swapTid s.nextTid (s.nextTid+1)
  else Naming.swapLoc s.heap.raw.nextLoc (s.heap.raw.nextLoc+1)

private theorem swap_other {n k : Nat} (h : k ≠ n) (h' : k ≠ n+1) :
    (Bijection.swap n (n+1)).fwd k = k := by
  change (if k = n then n+1 else if k = n+1 then n else k) = k
  rw [ite_eq_right h,ite_eq_right h']

private theorem swap_last (n : Nat) : (Bijection.swap n (n+1)).inv (n+1) = n := by
  change (if n+1 = n then n+1 else if n+1 = n+1 then n else n+1) = n
  rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_self _)),ite_eq_left rfl]

private theorem swap_first (n : Nat) : (Bijection.swap n (n+1)).inv n = n+1 := by
  change (if n = n then n+1 else if n = n+1 then n else n) = n+1
  rw [ite_eq_left rfl]

structure Swap (s : ConcState) (tid : Bool) (η : Naming) : Prop where
  oldL : ∀ i, i < s.heap.raw.nextLoc → η.locIso.fwd i = i
  oldT : ∀ i, i < s.nextTid → η.tidIso.fwd i = i
  newL : ∀ i, s.heap.raw.nextLoc + incL tid + incL tid ≤ i → η.locIso.fwd i = i
  newT : ∀ i, s.nextTid + incT tid + incT tid ≤ i → η.tidIso.fwd i = i
  firstL : η.locIso.inv s.heap.raw.nextLoc = s.heap.raw.nextLoc + incL tid
  firstT : η.tidIso.inv s.nextTid = s.nextTid + incT tid
  lastL : η.locIso.inv (s.heap.raw.nextLoc + incL tid) = s.heap.raw.nextLoc
  lastT : η.tidIso.inv (s.nextTid + incT tid) = s.nextTid

theorem exchange_swap (s : ConcState) (tid : Bool) : Swap s tid (exchange s tid) := by
  have old {n i} (lt : i < n) := swap_other (Nat.ne_of_lt lt) (Nat.ne_of_lt (Nat.lt_succ_of_lt lt))
  have new {n i} (le : n+1+1 ≤ i) := swap_other (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self n) le))
    (Nat.ne_of_gt le)
  cases tid
  · exact ⟨fun _ h => old h,fun _ _ => rfl,fun _ h => new h,fun _ _ => rfl,
      swap_first _,rfl,swap_last _,rfl⟩
  exact ⟨fun _ _ => rfl,fun _ h => old h,fun _ _ => rfl,fun _ h => new h,
    rfl,swap_first _,rfl,swap_last _⟩

end Det


/-- Both counters are read in the coordinates of the left schedule.
On the right the first instruction gets the second name and conversely. -/
theorem det_fresh {tid : Bool} (left : DetRunStep p types limit s a x)
    (right : DetRunStep p types limit s b y) (ne : a.tid ≠ b.tid)
    (first : NewEvent tid a.action) (second : NewEvent tid b.action) :
    ∃ b' a' u v, DetRunStep p types limit x b' u ∧ DetRunStep p types limit y a' v ∧
      DetNamedSim p types limit (exchange s.state tid) u v := by
  obtain ⟨c,r,f,get,ex,cx,_⟩ := left.actor
  obtain ⟨d,w,g,get',ey,cy,_⟩ := right.actor
  have fa := fresh_cmd ex.kind first
  have fb := fresh_cmd ey.kind second
  obtain ⟨b',u,bu,eu,cu⟩ := fresh_residual f g get' ne left.localAction second
  obtain ⟨a',v,av,ev,cv⟩ := fresh_residual g f get (Ne.symm ne) right.localAction first
  rw [cx] at eu
  rw [cy] at ev
  have sw := exchange_swap s.state tid
  obtain ⟨ar,hr,_⟩ := s.cert.model.thread get
  obtain ⟨aw,hw,_⟩ := s.cert.model.thread get'
  have main := sw.oldT 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)
  have sx := ex.fresh fa
  have xu := eu.fresh fb
  have lx := ex.loc.trans (congrArg (s.state.heap.raw.nextLoc + ·) fa.counts.1)
  have ly := ey.loc.trans (congrArg (s.state.heap.raw.nextLoc + ·) fb.counts.1)
  have tx := ex.tid.trans (congrArg (s.state.nextTid + ·) fa.counts.2)
  have ty := ey.tid.trans (congrArg (s.state.nextTid + ·) fb.counts.2)
  have sy := swap_record sw.oldL sw.oldT (by rw [aw]; exact hw) ey.templates fb ey (by
    intro inc
    rw [sw.firstT,← tx]
    exact eu.fit inc)
  have yv := swap_record sw.oldL sw.oldT (by rw [ar]; exact hr) ex.templates fa ev (by
    intro inc
    rw [ty,sw.lastT]
    exact ex.fit inc)
  have lu := eu.loc
  have tu := eu.tid
  rw [lx,fb.counts.1] at lu
  rw [tx,fb.counts.2] at tu
  have running : u.state.status = .running := by rw [xu.status,fb.blank.2]; rfl
  have running' : v.state.status = .running := by rw [yv.status,fa.blank.2]; rfl
  refine ⟨b',a',u,v,bu,av,main,(cu.trans cx).trans (cv.trans cy).symm,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cu,cx]
    exact fun _ le => sw.oldL _ (Nat.lt_of_lt_of_le le s.cert.staticLimit)
  · rw [running,running']
  · rw [running,running']; trivial
  · rw [lu,ev.loc,ly,fa.counts.1]
  · rw [tu,ev.tid,ty,fa.counts.2]
  · rw [lu]; exact sw.newL
  · rw [tu]; exact sw.newT
  intro i
  have h := xu.cells i
  have j := sy.cells i
  have k := yv.cells i
  rw [lx,tx] at h
  rw [sw.firstL,sw.firstT] at j
  rw [ly,ty,sw.lastL,sw.lastT] at k
  apply swapAt (s.cert.support _ sw.oldL sw.oldT i)
    (f := (s.code r).output r.tid s.state.heap.raw.nextLoc s.state.nextTid [])
    (g := (s.code w).output w.tid (s.state.heap.raw.nextLoc + incL tid)
      (s.state.nextTid + incT tid) []) (sx.cells i) h j k
  rw [ar,aw]
  exact fun _ _ => fa.disjoint fb (fun eq => ne (f.actor.1.trans (eq.trans g.actor.1.symm))) hr hw

theorem det_both_alloc (left : DetRunStep p types limit s a x)
    (right : DetRunStep p types limit s b y) (ne : a.tid ≠ b.tid)
    (pair : BothAlloc a.action b.action) :
    ∃ b' a' u v, DetRunStep p types limit x b' u ∧ DetRunStep p types limit y a' v ∧
      DetNamedSim p types limit
        (.swapLoc s.state.heap.raw.nextLoc (s.state.heap.raw.nextLoc+1)) u v := by
  obtain ⟨_,_,_,_,_,_,_,l,r⟩ := pair
  exact det_fresh (tid := false) left right ne ⟨_,_,_,_,l⟩ ⟨_,_,_,_,r⟩

theorem det_both_spawn (left : DetRunStep p types limit s a x)
    (right : DetRunStep p types limit s b y) (ne : a.tid ≠ b.tid)
    (pair : BothSpawn a.action b.action) :
    ∃ b' a' u v, DetRunStep p types limit x b' u ∧ DetRunStep p types limit y a' v ∧
      DetNamedSim p types limit (.swapTid s.state.nextTid (s.state.nextTid+1)) u v := by
  obtain ⟨_,l,r⟩ := pair
  exact det_fresh (tid := true) left right ne ⟨_,l⟩ ⟨_,r⟩

theorem det_local_diamond (p types limit) :
    LocalDiamond (DetRunStep p types limit) (DetNamedSim p types limit) DetCompeting := by
  intro s x y a b left right competing
  rcases competing with ⟨ne,ind|alloc|spawn⟩
  · obtain ⟨u,v,b',a',h⟩ := det_independent left right ind
    exact ⟨b,a,u,v,.id,b',a',h⟩
  · obtain ⟨b',a',u,v,l,r,h⟩ := det_both_alloc left right ne alloc
    exact ⟨b',a',u,v,_,l,r,h⟩
  obtain ⟨b',a',u,v,l,r,h⟩ := det_both_spawn left right ne spawn
  exact ⟨b',a',u,v,_,l,r,h⟩



namespace Det.Local

/-! Local reference semantics for the unary checks. The static image
supplies only the immutable code and static symbol tables. The ordinary
interpreter consumes the indicated projection of the heap, including the
old per-byte histories for a store. Physical addresses never enter it. -/

def span (l o n : Nat) : List Place := (List.range n).map (fun i => .byte l (o+i))

def storeData (ww : WordWidth) (ft : FuncTypes) (t : ThreadState) (r : Nat) (rs : List Nat) :
    Option (List ByteVal) := do
  let .ptr ty .. ← ft.valTy r | none
  let vs ← rs.mapM t.regs.find?
  match ty with
  | .pack _ _ reps => return Provenance.slotData ww reps vs
  | _ => return (← encode ww {} ty vs).map .raw

def payload (p : Prog) (types : ProgTypes) (t : ThreadState) : Option (List ByteVal) := do
  let ft ← types.get t.funcId
  match t.expr with
  | .step (.mem (.put r _ _ _ _ _ rs _)) _
  | .step (.mem (.store r _ _ _ _ rs)) _ => storeData p.wordWidth ft t r rs
  | .step (.mem (.putTag k i ..)) _ =>
    let (_,n) := Verify.discRange p.wordWidth (← p.schema.lookup? k).disc i
    return (encodeBytesNat n i).map .raw
  | _ => none

def writer (p : Prog) (types : ProgTypes) (t : ThreadState) := (payload p types t).getD []

def actor (t : ThreadState) (i : Place) : Option Cell :=
  if i = .thread t.tid then some {thread := some t} else none

def simple (u : ThreadState) (stop : Option (List RawVal) := none) : Command :=
  .ordinary ⟨[],fun _ => actor u,fun _ => stop⟩

def takeBytes (vs : List Cell) := vs.mapM Cell.byte

def raw : ByteVal → Option UInt8
  | .raw b => some b
  | _ => none

def slots (ww : WordWidth) : List SlotRep → List ByteVal → Option (List RawVal)
  | [], ds => do guard ds.isEmpty; return []
  | rep::rs, ds => do
    let val ← match rep,ds with
      | .ptr,.ptrByte v 0 :: _ | .optPtr,.ptrByte v 0 :: _ => some v
      | _,_ => do pure (RawVal.word (← decodeWidth ww.intWidth (← (ds.take ww.byteWidth).mapM raw)))
    return val :: (← slots ww rs (ds.drop ww.byteWidth))

def loadResult (ww : WordWidth) (t : ThreadState) (ty : Verify.E) (ptr : Nat) (ds : List Nat)
    (vs : List Cell) : Option ThreadState := do
  let bs ← takeBytes vs
  let values ← match ty with
    | .pack _ _ reps => slots ww reps bs
    | _ => do decode ww {} ty (← bs.mapM raw)
  let u ← t.bindVals ds values
  return ds.foldl (fun w d => attach w d (t.deps.get ptr)) u

def loadOp (ww : WordWidth) (t : ThreadState) (ft : FuncTypes) (ptr : Nat) (ds : List Nat) :
    Option Command := do
  let .ptr ty .. ← ft.valTy ptr | none
  let (l,o) ← t.ptr ptr
  let n ← ty.byteSize? ww []
  return .ordinary ⟨span l o n,
    fun vs i => (loadResult ww t ty ptr ds vs).bind (fun u => actor u i),fun _ => none⟩

def stamp (vs : List Cell) :=
  vs.foldl (fun n v => v.history.foldl (fun m h => max m h.1.ts) n) 0

/-- Only the length of the physical image is used by a logical message.
Its byte payload travels separately as the second component. -/
def storeOp (t : ThreadState) (ptr delta : Nat) (bs : List ByteVal) : Option Command := do
  let (l,base) ← t.ptr ptr
  let o := base + delta
  let image := bs.map (fun d => (raw d).getD 0)
  if pos : 0 < image.length then
    let output := fun (vs : List Cell) (i : Place) =>
      let m : MemMsg := ⟨l,o,image,pos,stamp vs + 1,Nat.zero_lt_succ _,.empty,false,0,t.tid⟩
      match i with
      | .byte k j => do
        guard (m.covers k j)
        let old ← vs[j-o]?
        return {byte := bs[j-o]?,history := (m,bs)::old.history}
      | _ => actor (t.wrote m.stamp) i
    return .ordinary ⟨span l o bs.length,output,fun _ => none⟩
  else none

def freeOp (t : ThreadState) (ptr : Nat) (stack : Bool) : Option Command := do
  let (l,_) ← t.ptr ptr
  let u ← if stack then do
      let (_,n)::rest := t.hwStack | none
      pure {t with hwStack := rest, stackUsed := t.stackUsed-n}
    else some t
  return .ordinary ⟨[.block l],fun vs i =>
    if i = .block l then do
      let (sz,al,st,sk,_) ← (← vs.head?).block
      return {block := some (sz,al,st,sk,false)}
    else actor u i,fun _ => none⟩

def allocateOp (t : ThreadState) (n al len ptr align : Nat) (stack : Bool) : Command :=
  let u := ((t.number len n).set ptr .zeroSlot).set align .zeroSlot
  let u := if stack then {u with stackUsed := u.stackUsed+paddedStackBytes n al} else u
  .alloc n al stack (bindBlock u ptr n al stack)

def spawnOp (p : Prog) (t : ThreadState) (fn : FuncId) (rs : List Nat) (dst : Nat)
    (arms : List Expr) : Option Command := do
  let f ← p.lookupFunc? fn
  let child ← startThread 0 f (← rs.mapM t.regs.find?)
  let u := {t with expr := ← arms.head?}
  let v := {child with storeView := .empty, storeBound := View.bot _, curView := t.curView, acqView := t.curView, deps := .empty}
  return .spawn (fun k => u.number dst k) (fun k => {v with tid := k})

def joinOp (t : ThreadState) (id : Nat) (ds : List Nat) (next : Expr) : Option Command := do
  let k ← t.nat id
  return .ordinary ⟨[.thread k],fun vs i => do
    let child ← (← vs.head?).thread
    if i = .thread k then return {thread := some {child with joined := true}}
    let u ← (t.advance child.curView).bindVals ds (← child.completed)
    actor {u with expr := next} i,fun _ => none⟩

def matchResult (ww : WordWidth) (t : ThreadState) (cl : ContainerLayout) (l o ptr : Nat)
    (specs : MatchArmSpecs) (arms : List Expr) (vs : List Cell) : Option ThreadState := do
  let bs ← takeBytes vs
  let i ← match cl.disc,bs with
    | .nicheZero _,.ptrByte (.ptr ..) _ :: _ => some 1
    | _,_ => do discArm ww cl.disc (← bs.mapM raw)
  let arm ← listGet cl.arms i
  let u ← match specs with
    | .cell _ => some t
    | .pool ss => do
      let ds ← listGet ss i
      pure ((ds.zip arm.fields).foldl (fun u ((d,one),f) => u.field l o ptr d one f) t)
  return {u with expr := ← listGet arms i}

/-- Mirror the closure branch of `Conc.enter`. Only the code table comes
from the initial image. The code bytes come from the current operands. -/
def enterClosure (p : Prog) (initial : RawHeap) (t : ThreadState) (r : VReg)
    (rs : List VReg) (vs : List Cell) : Option ThreadState := do
  let bs ← takeBytes vs
  let w ← decodeWidth p.wordWidth.intWidth (← bs.mapM raw)
  let f ← p.lookupFunc? (← codeId initial w)
  let d::_::ds := f.paramVals.map Prod.fst | none
  let args ← rs.mapM t.regs.find?
  let u ← startThread t.tid f ((← t.regs.find? r) :: .zeroSlot :: args)
  return {u with
    frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1,
    callStack := t.callStack, stackUsed := t.stackUsed, curView := t.curView,
    acqView := t.acqView, deps := t.deps.jump (d::ds) (r::rs), relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}

def callClosureOp (p : Prog) (initial : RawHeap) (limit : Nat) (t : ThreadState)
    (r : VReg) (rs ds : List VReg) (next : Expr) : Option Command := do
  let used := t.stackUsed + callFrameOverhead p.wordWidth
  guard (used ≤ limit)
  let (l,o) ← t.ptr r
  let frame : ConcFrame := ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,
    t.loopTarget,t.hwStack,ds,next⟩
  return .ordinary ⟨span l o p.wordWidth.byteWidth,fun vs i => do
    let u ← enterClosure p initial t r rs vs
    actor {u with callStack := frame::t.callStack, stackUsed := used} i,fun _ => none⟩

def tailClosureOp (p : Prog) (initial : RawHeap) (t : ThreadState)
    (r : VReg) (rs : List VReg) : Option Command := do
  guard t.hwStack.isEmpty
  let (l,o) ← t.ptr r
  return .ordinary ⟨span l o p.wordWidth.byteWidth,fun vs i => do
    let u ← enterClosure p initial t r rs vs
    actor u i,fun _ => none⟩

def instruction (p : Prog) (types : ProgTypes) (limit : Nat) (initial : RawHeap)
    (t : ThreadState) : Option Command := do
  let ft ← types.get t.funcId
  match t.expr with
  | .call (.closure r) rs _ ds _ _ _ next => callClosureOp p initial limit t r rs ds next
  | .tailCall (.closure r) rs .. => tailClosureOp p initial t r rs
  | .branch (.brSpawn fn rs _ _ _ d ..) arms => spawnOp p t fn rs d arms
  | .branch (.brAllocCell size ar minA _ _ _ len ptr al ..) arms =>
    let a ← t.nat ar
    if !Verify.pow2 a || a < minA then return simple {t with expr := ← listGet arms 1}
    return allocateOp {t with expr := ← arms.head?} (← t.nat size) a len ptr al false
  | .branch (.brMatch k ptr _ _ specs) arms =>
    let cl ← p.schema.lookup? k
    let (l,o) ← t.ptr ptr
    let (delta,n) := Verify.discRange p.wordWidth cl.disc 0
    return .ordinary ⟨span l (o+delta) n,fun vs i =>
      (matchResult p.wordWidth t cl l o ptr specs arms vs).bind (fun u => actor u i),fun _ => none⟩
  | .threadJoin id _ ds _ _ next => joinOp t id ds next
  | .step (.mem (.pushStack n a _ _ _ _ len ptr al ..)) next =>
    return allocateOp {t with expr := next} n a len ptr al true
  | .step (.mem (.popStack ptr ..)) next => freeOp {t with expr := next} ptr true
  | .step (.mem (.freeCell ptr ..)) next => freeOp {t with expr := next} ptr false
  | .step (.mem (.load ptr _ _ _ _ ds _)) next
  | .step (.mem (.take ptr _ _ _ _ _ ds _)) next => loadOp p.wordWidth {t with expr := next} ft ptr ds
  | .step (.mem (.put ptr ..)) next | .step (.mem (.store ptr ..)) next =>
    storeOp {t with expr := next} ptr 0 (← payload p types t)
  | .step (.mem (.putTag k i ptr ..)) next =>
    let (delta,n) := Verify.discRange p.wordWidth (← p.schema.lookup? k).disc i
    if n == 0 then return simple {t with expr := next}
    storeOp {t with expr := next} ptr delta (← payload p types t)
  | _ =>
    let raw : RawHeap := {staticLocs := initial.staticLocs, codeAddrs := initial.codeAddrs}
    let isolated : ConcState := {heap := {raw}, threads := .empty, nextAddr := 1}
    let (z,u,_) ← transition p ft zeroMmio noExtern limit isolated t {tid := t.tid}
    return simple u (match z.status with | .halted vs => some vs | _ => none)

def decoder (p : Prog) (types : ProgTypes) (limit : Nat) (h : RawHeap) : Decoder :=
  ⟨h.nextLoc,fun t => (instruction p types limit h t).getD (simple t)⟩

end Det.Local

/-- A schedule only supplies choices while the machine is running.
The instruction evidence is shared by all schedulings from the entry. -/
inductive DetTraceWf (p : Prog) (types : ProgTypes) (limit : Nat) :
    ConcState → List SchedChoice → Prop
  | nil {s : ConcState} : DetTraceWf p types limit s []
  | stopped {s : ConcState} {c : SchedChoice} {cs} : s.status ≠ .running → DetTraceWf p types limit s (c::cs)
  | cons {s u : ConcState} {c : SchedChoice} {ev cs} : DetChoice c → AdmissibleChoice p s c →
      Run p types limit s c = .ok u ev → DetTraceWf p types limit u cs →
      DetTraceWf p types limit s (c::cs)

def DetRunWf (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState)
    (cs : List SchedChoice) : Prop :=
  DetTraceWf p types limit s cs ∧
  ∃ labels, ∀ y, Walk p types limit (Local.writer p types) ⟨s,labels⟩ y →
    Certified p types limit (Local.decoder p types limit s.heap.raw) (Local.writer p types) y

theorem DetTraceWf.steps {st cs} (trace : DetTraceWf p types limit st cs)
    (s : DetRunState p types limit) (start : s.state = st) :
    ∃ n x, Steps (DetRunStep p types limit) n s x ∧
      x.state = runSteps p types zeroMmio noExtern limit st cs := by
  induction trace generalizing s with
  | nil => exact ⟨0,_,.nil,start⟩
  | @stopped st c cs stop =>
    refine ⟨0,_,.nil,?_⟩
    rw [start,runSteps]
    cases status : st.status <;> first | rfl | exact False.elim (stop status)
  | @cons st u c ev cs det adm run _ ih =>
    subst st
    obtain ⟨t,get,_⟩ := adm.2
    have en : Enabled p s.state c := ⟨det,adm,(s.cert.room _ det adm).1⟩
    obtain ⟨n,x,steps,last⟩ := ih (s.advance en get run) rfl
    have edge : DetRunStep p types limit s ev (s.advance en get run) :=
      ⟨c,t,⟨rfl,en,run⟩,get,rfl,rfl,rfl⟩
    refine ⟨n+1,x,.cons edge steps,?_⟩
    unfold Det.Run at run
    rw [runSteps,adm.1,run]
    exact last

/-- Two terminal schedules from a common certified entry, modulo the
names of allocated locations and spawned threads. -/
theorem par_drf_deterministic_verified_wf {p : Prog} {types : ProgTypes} {limit : Nat}
    {s : ConcState} {code start cs ds} {o₁ o₂ : ConcOutcome}
    (closed : DetClosed p limit) (collected : collectProgTypes p = some types)
    (init : initConcState p [] code start = some s)
    (left : DetRunWf p types limit s cs) (right : DetRunWf p types limit s ds)
    (out₁ : (runSteps p types zeroMmio noExtern limit s cs).outcome = some o₁)
    (out₂ : (runSteps p types zeroMmio noExtern limit s ds).outcome = some o₂) :
    Conc.NamingEquiv o₁ o₂ := by
  obtain ⟨trace,labels,cert⟩ := left
  let decoder := Local.decoder p types limit s.heap.raw
  let writer := Local.writer p types
  have running : s.status = .running := by
    iterate 4 obtain ⟨_,_,init⟩ := option_bind_some init
    cases init; rfl
  have ret : MainReturn p s := by intro vs h; rw [running] at h; cases h
  let root : DetRunState p types limit :=
    ⟨⟨s,labels⟩,decoder,writer,closed,collected,Control.Table.init closed.1 init,
      StackBoundWf.init closed.2.1 init,ret,cert⟩
  obtain ⟨_,_,xs,hx⟩ := trace.steps root rfl
  obtain ⟨_,_,ys,hy⟩ := right.1.steps root rfl
  have laws := detNamedSim_simulation p types limit
  exact Conc.diamond_confluence laws (det_peak_coverage p types limit)
    (det_local_diamond p types limit) (detNamedSim_observations p types limit)
    (laws.refl _) xs ys ((congrArg ConcState.outcome hx).trans out₁)
    ((congrArg ConcState.outcome hy).trans out₂)

end LambekSpec
