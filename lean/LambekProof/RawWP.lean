import LambekSpec.RawMachine

/-! Predicate transformers for the Solo machine. A fuel unit is one actual
allocation choice. Intermediate assertions can mention the entire control
stack, so a cut may be placed at a join, loop header or caller resumption. -/

namespace LambekProof
open LambekSpec RawMachine

structure Machine where
  prog : Prog
  types : RawProgTypes
  mmio : RawMmioOracle
  ext : RawExternOracle
  limit : Nat

abbrev Fuel := List RawChoice
abbrev Assertion := RawState → Prop

def Machine.run (m : Machine) := runRaw m.prog m.types m.mmio m.ext m.limit

def WP (m : Machine) (cs : Fuel) (s : RawState) (Q : Assertion) : Prop :=
  Q (m.run cs s)

def RawHoare (m : Machine) (cs : Fuel) (P Q : Assertion) : Prop :=
  ∀ s, P s → WP m cs s Q

/-- Only successful returns and explicit exits count as completion. -/
def Done (post : RawOutcome → RawHeap → Prop) (s : RawState) : Prop :=
  match s.status with
  | .halted vs => post (.halted vs s.ioLog s.mmioLog) s.heap
  | .exited v => post (.exited v s.ioLog s.mmioLog) s.heap
  | _ => False

def PartialPost (Q : Assertion) (s : RawState) : Prop :=
  s.status = .running ∨ Done (fun _ _ => Q s) s

variable {m : Machine} {cs ds : Fuel} {s y : RawState} {P Q R : Assertion}
  {t : RawFuncTypes} {c : RawChoice}

theorem weakest : RawHoare m cs P Q ↔ ∀ s, P s → WP m cs s Q := Iff.rfl

theorem WP.mono (h : WP m cs s P) (k : ∀ u, P u → Q u) : WP m cs s Q :=
  k _ h

theorem WP.pair (h : WP m cs s P) (g : WP m cs s Q) :
    WP m cs s (fun u => P u ∧ Q u) := ⟨h,g⟩

theorem WP.rel {m' : Machine} {u : RawState} {A : RawState → RawState → Prop}
    (h : WP m cs s P) (k : ∀ a, P a → WP m' ds u (A a)) :
    A (m.run cs s) (m'.run ds u) := k _ h

theorem run_append : m.run (cs ++ ds) s = m.run ds (m.run cs s) := by
  unfold Machine.run
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, runRaw, runRaw]
    cases hs : s.status <;> try (solve | cases ds <;> simp only [runRaw, hs])
    cases stepRaw m.prog m.types m.mmio m.ext m.limit c s with
    | ok => exact ih
    | stuck => cases ds <;> rfl

theorem WP.seq (h : WP m cs s P) (k : RawHoare m ds P Q) :
    WP m (cs ++ ds) s Q := by
  unfold WP
  rw [run_append]
  exact k _ h

theorem WP.frame (h : WP m cs s Q) (keep : RawHoare m cs R R) (hr : R s) :
    WP m cs s (fun u => Q u ∧ R u) := h.pair (keep _ hr)

theorem WP.nil (post : Q s) : WP m [] s Q := post

theorem WP.step (run : s.status = .running)
    (go : transition m.prog m.types m.mmio m.ext m.limit c s = some y)
    (k : WP m cs y Q) : WP m (c::cs) s Q := by
  unfold WP Machine.run
  rw [runRaw, run, stepRaw, run, go]
  exact k

namespace WP
variable {e : Expr}

theorem pureStep (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .step (.pure op args d) e)
    (ev : evalPure m.prog.wordWidth t s op args = some v)
    (k : WP m cs {put s d v with expr := e} Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ev]
  rfl

theorem ghostStep (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .step (.ghost op) e) (ev : ghost s op = some y)
    (k : WP m cs {y with expr := e} Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ev]
  rfl

theorem memStep (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .step (.mem op) e)
    (ev : memory m.prog t m.limit c s op = some y)
    (k : WP m cs {y with expr := e} Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ev]
  rfl

theorem effectStep (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .step (.effect op) e) (ev : effect m.mmio s op = some y)
    (k : WP m cs {y with expr := e} Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ev]
  rfl

theorem ioEmit (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .step (.effect (.ioEmit r cap)) e) (val : word s r = some w)
    (k : WP m cs {s with expr := e, ioLog := s.ioLog ++ [w]} Q) : WP m (c::cs) s Q := by
  refine effectStep (y := {s with ioLog := s.ioLog ++ [w]}) run ty atE ?_ k
  rw [effect,val]; rfl

theorem ret (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .ret rs caps wit) (args : values s rs = some vs)
    (back : resume m.prog.wordWidth s vs = some y) (k : WP m cs y Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [args]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [back]

theorem halt (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .ret rs caps wit) (args : values s rs = some vs)
    (empty : s.hwStack = []) (main : s.callStack = [])
    (post : Q {s with status := .halted vs}) : WP m (c::cs) s Q := by
  refine ret (y := {s with status := .halted vs}) run ty atE args ?_ ?_
  · rw [resume,empty,main]; rfl
  · cases cs <;> exact post

theorem exit (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .exit r cap) (val : word s r = some w)
    (post : Q {s with status := .exited w}) : WP m (c::cs) s Q := by
  refine step (y := {s with status := .exited w}) run ?_ ?_
  · rw [transition,ty,atE]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [val]
    rfl
  · cases cs <;> exact post

theorem trap (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .trap cap) (post : Q {s with status := .trapped}) :
    WP m (c::cs) s Q := by
  refine step (y := {s with status := .trapped}) run ?_ ?_
  · rw [transition,ty,atE]
    rfl
  · cases cs <;> exact post

theorem threadJoin (run : s.status = .running)
    (atE : s.expr = .threadJoin tid h vs caps q e) :
    WP m (c::cs) s Q ↔ Q {s with status := .stuck} := by
  unfold WP Machine.run
  rw [runRaw, run, stepRaw, run, transition, atE]
  cases m.types.get s.funcId <;> rfl

theorem jp (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .jp j vs caps q body e)
    (k : WP m cs {s with joins := s.joins.insert j (vs.map Prod.fst,body), joinLoops := s.joinLoops.insert j s.loopTarget, expr := e} Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  rfl

theorem jmp (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .jmp j rs caps wit) (found : s.joins.find? j = some dest)
    (go : jump {s with loopTarget := (s.joinLoops.find? j).getD none} dest rs = some y)
    (k : WP m cs y Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [found]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← atE]; exact go

theorem branch (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .branch testOp arms) (test : narrow m.prog t c s testOp = some (i,y))
    (arm : listGet arms i = some e) (k : WP m cs {y with expr := e} Q) :
    WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [test]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [arm]
  rfl

theorem loop (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .loop rs caps wit vs outs q e)
    (go : jump {s with loopTarget := some (vs.map Prod.fst,e)} (vs.map Prod.fst,e) rs = some y)
    (k : WP m cs y Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← atE]; exact go

theorem contLoop (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .contLoop rs caps wit) (target : s.loopTarget = some dest)
    (go : jump s dest rs = some y) (k : WP m cs y Q) : WP m (c::cs) s Q := by
  refine step run ?_ k
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [target]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [go]

/-- At each header the back edge can use the invariant at *any* shorter
schedule. An exhausted prefix may still be running, but may never be stuck. -/
theorem loopPartial (I : Assertion) (running : ∀ u, I u → u.status = .running)
    (body : ∀ u, I u → ∀ a tail,
      (∀ v, I v → ∀ rest : Fuel, rest.length ≤ tail.length → WP m rest v (PartialPost Q)) →
      WP m (a::tail) u (PartialPost Q)) (init : I s) : WP m cs s (PartialPost Q) := by
  suffices ∀ n, ∀ xs : Fuel, xs.length ≤ n → ∀ u, I u → WP m xs u (PartialPost Q) from
    this cs.length cs (Nat.le_refl _) s init
  intro n
  induction n with
  | zero =>
    intro xs len u hu
    cases xs with
    | nil => exact WP.nil (.inl (running u hu))
    | cons => exact False.elim (Nat.not_succ_le_zero _ len)
  | succ n ih =>
    intro xs len u hu
    cases xs with
    | nil => exact WP.nil (.inl (running u hu))
    | cons a tail =>
      exact body u hu a tail fun v hv rest le =>
        ih rest (Nat.le_trans le (Nat.le_of_succ_le_succ len)) v hv

/-- A natural variant indexes the invariant and an explicit schedule.
The recursive hypothesis is available only at strictly smaller variants. -/
theorem loopVariant (I : Nat → Assertion) (fuel : Nat → Fuel)
    (body : ∀ n u, I n u →
      (∀ k, k < n → ∀ v, I k v → WP m (fuel k) v Q) → WP m (fuel n) u Q)
    (n : Nat) (init : I n s) : WP m (fuel n) s Q := by
  suffices ∀ j k, k ≤ j → ∀ v, I k v → WP m (fuel k) v Q from this n n (Nat.le_refl _) s init
  intro j
  induction j with
  | zero =>
    intro k le v h
    exact body k v h fun i lt => False.elim (Nat.not_lt_zero i (Nat.lt_of_lt_of_le lt le))
  | succ j ih =>
    intro k le v h
    exact body k v h fun i lt => ih i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le))

/-- The callee contract ends after resume, before the caller's continuation. -/
theorem call (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .call target rs caps outs outCaps sub q e)
    (enterFn : RawMachine.call m.prog m.ext m.limit s target rs outs e = some y)
    (callee : RawHoare m cs P R) (pre : P y) (k : RawHoare m ds R Q) :
    WP m (c :: (cs ++ ds)) s Q := by
  refine step run ?_ ((callee y pre).seq k)
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [enterFn]

theorem tailCall (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (atE : s.expr = .tailCall target rs caps sub wit) (empty : s.hwStack = [])
    (args : values s rs = some vs) (go : enter m.prog s target vs = some y)
    (callee : RawHoare m cs P Q) (pre : P y) : WP m (c::cs) s Q := by
  refine step run ?_ (callee y pre)
  rw [transition,ty,atE]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [empty,args]
  exact go

end WP

/-! Evaluation rules discharge the local premise of each instruction rule.
No extra evaluator or relation between two machines is needed. -/
namespace Eval
variable {ww : WordWidth}

theorem const : evalPure ww t s (.const w v) [] = some (.word (w.trunc64 v)) := rfl

theorem toWord (h : word s r = some w) : evalPure ww t s .toWord [r] = some (.word w) := by
  rw [evalPure,h]; rfl

theorem unop (h : word s r = some w) :
    evalPure ww t s (.unop op) [r] = some (.word (evalUnOp ww op w)) := by
  rw [evalPure,h]; rfl

theorem alu (ty : t.valTy r = some (.bits (.int w))) (x : word s r = some a)
    (y' : word s u = some b) :
    evalPure ww t s (.alu op) [r,u] = some (.word (evalAluOp op w a b)) := by
  rw [evalPure,ty,x,y']; rfl

theorem divNz (x : word s r = some a) (d : word s u = some b) (nz : b.toNat ≠ 0) :
    evalPure ww t s (.divNz rem sign) [r,u] = some (.word (evalDivNz ww rem sign a b)) := by
  rw [evalPure,d,x]
  rw [Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left nz]
  rfl

/-- Ghost casts, deposits and alignment witnesses may bind registers.
Every other component (including heap, stack and both traces) is identical. -/
theorem ghostFrame (h : ghost s op = some y) : y = {s with regs := y.regs} := by
  unfold ghost at h
  split at h <;> try contradiction <;> try (cases h; rfl)
  all_goals try (cases h; rfl)
  all_goals
    obtain ⟨_,_,eq⟩ := option_bind_some h
    cases eq
    rfl

theorem ghostHeap (h : ghost s op = some y) : y.heap = s.heap :=
  by have eq := congrArg RawState.heap (ghostFrame h); exact eq

variable {p : Prog} {lim : Nat}

theorem read (ty : t.valTy r = some (.ptr elem owner lo hi)) (a : ptr s r = some (l,o))
    (size : elem.byteSize? ww [] = some n) (bytes : s.heap.readBytes l o n = some bs)
    (decode : decodeElem ww s.heap elem bs = some vs) (out : bindVals s.regs ds' vs = some regs) :
    access ww t s r ds' false = some {s with regs} := by
  rw [access,ty,a]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_right Bool.false_ne_true,size,Option.bind_some,bytes,Option.bind_some,decode,
    Option.bind_some,RawMachine.bind,out]
  rfl

theorem load (h : access p.wordWidth t s r dst false = some y) :
    memory p t lim c s (.load r one cap pools feat dst pk) = some y := h

theorem take (h : access p.wordWidth t s r dst false = some y) :
    memory p t lim c s (.take r one cap newCap pools feat dst pk) = some y := h

/-- Includes both dynamic PoolRo and the immortal static pool. Even a
multi-slot read can only extend the Cartesian register environment. -/
theorem readFrame (h : access ww t s r dst false = some y) : y = {s with regs := y.regs} := by
  unfold access at h
  cases ty : t.valTy r with
  | none => rw [ty] at h; cases h
  | some v =>
    rw [ty] at h
    cases v <;> try contradiction
    rename_i elem owner lo hi
    cases a : ptr s r with
    | none => rw [a] at h; cases h
    | some pos =>
      cases pos
      rw [a] at h
      dsimp only [Option.bind_eq_bind,Option.bind_some] at h
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,_,h⟩ := option_bind_some h
      unfold RawMachine.bind at h
      obtain ⟨_,_,eq⟩ := option_bind_some h
      cases eq
      rfl

theorem poolRo (h : access ww t s r dst false = some y) : y.heap = s.heap :=
  by have eq := congrArg RawState.heap (readFrame h); exact eq

theorem write (ty : t.valTy r = some (.ptr elem owner lo hi)) (a : ptr s r = some (l,o))
    (args : values s rs = some vs) (enc : encodeElem ww s.heap elem vs = some bs)
    (pos : 0 < bs.length) (update : s.heap.writeBytes l o bs = some heap) :
    access ww t s r rs true = some {s with heap} := by
  rw [access,ty,a,args]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left rfl,enc,Option.bind_some,guard,ite_eq_left pos,update]
  rfl

theorem store (h : access p.wordWidth t s r rs true = some y) :
    memory p t lim c s (.store r one cap pools feat rs) = some y := h

theorem putCell (h : access p.wordWidth t s r rs true = some y) :
    memory p t lim c s (.put r one cap newCap pools feat rs pk) = some y := h

theorem splitCut (x : word s i = some a) (len : word s n = some b) :
    memory p t lim c s (.splitCut u v mid i n) =
      some (put (put s u (.word a)) v (num (b.toNat-a.toNat))) := by
  rw [memory,x,len]; rfl

theorem lenJoin (x : word s i = some a) (z : word s j = some b) :
    memory p t lim c s (.lenJoin d i j) = some (put s d (num (a.toNat+b.toNat))) := by
  rw [memory,x,z]; rfl

theorem oneLen : memory p t lim c s (.oneLen d r) = some (put s d (.word 1)) := rfl

theorem ptrSplit (a : ptr s r = some (l,o)) (len : word s n = some w) :
    memory p t lim c s (.ptrSplit u v stride r n k) =
      some (put (put s u (.ptr l o)) v (.ptr l (o + stride*w.toNat))) := by
  rw [memory,a,len]; rfl

theorem ptrJoin (a : s.regs.find? r = some v) :
    memory p t lim c s (.ptrJoin d r other) = some (put s d v) := by
  rw [memory,a]; rfl

theorem staticPtr (decl : p.lookupStatic? sid = some st) (loc : s.heap.staticLocs.lookup sid = some l)
    (size : st.elemTy.byteSize? p.wordWidth p.schema = some stride) (pos : stride > 0) :
    memory p t lim c s (.staticPtr r len lo hi sid) =
      some (put (put s r (.ptr l 0)) len (num (st.bytes.length / stride))) := by
  rw [memory,decl,loc]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [size,Option.bind_some,guard,ite_eq_left pos]
  rfl

theorem openPack (get : values s (slots.take dst.length) = some vs)
    (out : bindVals s.regs (dst ++ zeros) (vs ++ List.replicate zeros.length .zeroSlot) = some regs) :
    memory p t lim c s (.openPack pid pools pv q slots cap dst zeros caps) =
      some {s with regs} := by
  rw [memory,unpack,get]
  change RawMachine.bind _ _ _ = _
  rw [RawMachine.bind,out]; rfl

theorem brSwitch (v : word s r = some w) :
    narrow p t c s (.brSwitch r n) = some (min w.toNat n,s) := by
  rw [narrow,v]; rfl

theorem brNz (v : word s r = some w) (ty : t.valTy r = some (.bits (.int width))) :
    narrow p t c s (.brNz r d) = binary s (w.toNat != 0) d (.word w) := by
  rw [narrow,v,ty]; rfl

theorem brNzLen (v : word s r = some w) (ty : t.valTy r = some (.len stride lo hi)) :
    narrow p t c s (.brNz r d) = binary s (w.toNat != 0) d .zeroSlot := by
  rw [narrow,v,ty]; rfl

theorem brLt (v : word s r = some w) (len : word s n = some b) :
    narrow p t c s (.brLt r n d) = binary s (w.toNat < b.toNat) d (.word w) := by
  rw [narrow,v,len]; rfl

theorem brLe (v : word s r = some w) (len : word s n = some b) :
    narrow p t c s (.brLe r n d) = binary s (w.toNat ≤ b.toNat) d (.word w) := by
  rw [narrow,v,len]; rfl

theorem brUnconsLen (v : word s r = some w) :
    narrow p t c s (.brUnconsLen r mid eqReg one tail) =
      some (if w.toNat == 0 then (0,put s eqReg .zeroSlot)
            else (1,put (put s one .zeroSlot) tail (num (w.toNat-1)))) := by
  rw [narrow,v]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  split <;> rfl

theorem brTakeBytes (v : word s r = some w) :
    narrow p t c s (.brTakeBytes r n mid one tail) =
      some (if n ≤ w.toNat then (0,put (put s one .zeroSlot) tail (num (w.toNat-n)))
            else (1,s)) := by
  rw [narrow,v]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  split <;> rfl

theorem brAllocCell (a : word s ar = some w) (size : word s r = some b) :
    narrow p t c s (.brAllocCell r ar minA cell lo hi len dst al memCap baseCap) =
      some (if !c.allocSuccess || !Verify.pow2 w.toNat || w.toNat < minA then (1,s)
        else match allocate p.wordWidth s (c.allocAddr.getD (rawPaddedStackBytes s.nextAddr w.toNat))
                    b.toNat w.toNat false len dst al with
          | none => (1,s)
          | some u => (0,u)) := by
  rw [narrow,a,size]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  split
  · rfl
  · cases allocate p.wordWidth s (c.allocAddr.getD (rawPaddedStackBytes s.nextAddr w.toNat)) b.toNat w.toNat false len dst al <;> rfl

theorem brMatch (pick : matchArm p t s tid r specs = some (i,y)) :
    narrow p t c s (.brMatch tid r one cap specs) = some (i,y) := pick

theorem brOpenPack {specs : List OpenPackArmSpec} (decl : p.packs.lookup? pid = some pd)
    (pick : packArm s tag slots pd.disc = some i) (arm : listGet specs i = some spec)
    (out : unpack s slots spec.valDsts spec.zeroWitDsts = some y) :
    narrow p t c s (.brOpenPack pid pools pv tag slots cap specs) = some (i,y) := by
  rw [narrow,decl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [pick,Option.bind_some,arm,Option.bind_some,out]
  rfl

end Eval

/-- A read continuation only has to account for the destination registers. -/
theorem WP.load (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (pc : s.expr = .step (.mem (.load r one cap pools feat dst pk)) e)
    (read : access m.prog.wordWidth t s r dst false = some y)
    (next : WP m cs {s with regs := y.regs, expr := e} Q) : WP m (c::cs) s Q := by
  refine WP.memStep run ty pc (Eval.load read) ?_
  rw [Eval.readFrame read]
  exact next

/-- Frame an arbitrary collection of blocks. A protected dynamic pool is
specified by its locations. Static blocks are protected unconditionally. -/
def Preserves (F : Loc → Prop) (h g : RawHeap) : Prop :=
  g.staticLocs = h.staticLocs ∧ ∀ k b, h.getBlock k = some b →
    F k ∨ b.isStatic = true → g.getBlock k = some b

namespace Preserves
variable {F : Loc → Prop} {h g u : RawHeap}

theorem refl : Preserves F h h := ⟨rfl,fun _ _ get _ => get⟩

theorem trans (a : Preserves F h g) (b : Preserves F g u) : Preserves F h u :=
  ⟨b.1.trans a.1,fun k x get ok => b.2 k x (a.2 k x get ok) ok⟩

theorem update (offFrame : ¬ F l)
    (edit : h.writeBytes l o bs = some g ∨ h.freeBlock l = some g) : Preserves F h g := by
  constructor
  · rcases edit with hw | hf
    · unfold RawHeap.writeBytes at hw
      split at hw <;> try contradiction
      split at hw <;> cases hw; rfl
    · unfold RawHeap.freeBlock at hf
      split at hf <;> try contradiction
      split at hf <;> cases hf; rfl
  intro k b get ok
  rcases ok with protectedBlock | staticBlock
  · have ne : l ≠ k := fun e => offFrame (e.symm ▸ protectedBlock)
    rcases edit with hw | hf
    · unfold RawHeap.writeBytes at hw
      split at hw <;> try contradiction
      rename_i a ha
      split at hw <;> try contradiction
      cases hw
      exact (RawHeap.find_other (b := {a with bytes := RawHeap.patch a.bytes o bs})
        (fun eq => ne ((RawHeap.loc_of_find ha).symm.trans eq)) h.blocks).trans get
    · unfold RawHeap.freeBlock at hf
      split at hf <;> try contradiction
      rename_i a ha
      split at hf <;> try contradiction
      cases hf
      exact (RawHeap.find_other (b := {a with alive := false})
        (fun eq => ne ((RawHeap.loc_of_find ha).symm.trans eq)) h.blocks).trans get
  · exact RawHeap.static_preserved get staticBlock edit

theorem alloc {ww : WordWidth} (a : h.allocBlock ww baseAddr size align stack = some (l,g)) : Preserves F h g := by
  refine ⟨?_,fun _ _ get _ => RawHeap.alloc_preserves a get⟩
  unfold RawHeap.allocBlock at a
  split at a <;> cases a; rfl

end Preserves
end LambekProof
