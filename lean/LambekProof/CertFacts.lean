import LambekProof.ConcDeadBranch

/-! Value facts are assertions at the input of an SSA instruction or terminator.
The empty erasure plan supplies occurrence counters on both source machines. -/
namespace LambekProof
open LambekSpec

inductive ArithWrapKind where
  | nuw | nsw | both
deriving DecidableEq, Repr

inductive CertFactSite where
  | noWrap (funcId : FuncId) (path : BranchPath) (dst : VReg) (kind : ArithWrapKind)
  | align (funcId : FuncId) (path : BranchPath) (reg : VReg) (alignPow2 : Nat)
  | range (funcId : FuncId) (path : BranchPath) (reg : VReg) (lo hi : Nat)
deriving DecidableEq, Repr

abbrev CertFactPlan := List CertFactSite

namespace CertFactSite

def funcId : CertFactSite → FuncId
  | .noWrap f .. | .align f .. | .range f .. => f

def path : CertFactSite → BranchPath
  | .noWrap _ p .. | .align _ p .. | .range _ p .. => p

section
open Verify

/-- Walk with the verifier's lexical context. In particular, names reserved
by a sibling arm cannot be used even though they have global table entries. -/
private def contextAt (p : Env) (f : Func) (x : Ctx) (e : Expr) :
    BranchPath → Option (Ctx × Expr)
  | [] => some (x,e)
  | i::rest => do
    let (y,k) ← match e,i with
      | .step op k,0 => pure (← step p x op,k)
      | .call t vs cs ds es σ q k,0 => pure (← caller p x t vs cs ds es σ q,k)
      | .threadJoin r c vs cs q k,0 => do
        let (.threadHandle h fn σ,y) ← x.take c | none
        guard (y.isV r (.threadId h))
        pure (← outputs y (← child p fn) vs cs σ q,k)
      | .branch test arms,j => do
        let (base,specs) ← narrow p x arms.length test
        let reserved ← specs.foldlM reserve base
        let before ← verifyArms p f reserved (arms.take j) (specs.take j)
        pure (← activate before (← listGet specs j),← listGet arms j)
      | .jp j vs cs q b k,n => do
        let tc := if x.names.stackCells.isEmpty then [] else q.cells
        let tp := if x.stackPos.isEmpty then [] else q.pos
        let y ← bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []}
          vs cs q tc tp
        if n == 0 then return (y,b)
        guard (n == 1)
        let joins := x.joins.put j (ports vs cs q tc tp)
        pure ((← verifyExpr p f y b).unwind {x.toScope with joins} x.undo,k)
      | .loop vs cs w ds es q k,0 => do
        let tc := w.cells.filterMap fun (a,c) => if x.names.stackCells.contains c then some a else none
        let tp := w.pos.filterMap fun (a,l) => if x.stackPos.contains l.baseVar then some a else none
        let t := ports ds es q tc tp
        let y ← complete x t vs cs w
        pure (← bindPorts p {y with loop := some t} ds es q tc tp,k)
      | _,_ => none
    contextAt p f y k rest

private def scalar : Option V → Bool
  | some (.bits (.int _)) | some .nz | some (.len ..) | some (.idx ..) | some (.cut ..) => true
  | _ => false

def validIn (p : Env) (a : CertFactSite) : Bool := Option.isSome do
  let f ← p.functions.get a.funcId
  let s ← f.quant.scope?
  let x ← bindPorts p {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
    f.paramVals f.paramCaps {}
  let (x,e) ← contextAt p f (← x.bindC x.cs.size (.stackTop 0 0)) f.body a.path
  match a with
  | .noWrap _ _ dst _ =>
    let .step (.pure (.alu op) [u,v] d) _ := e | none
    guard (dst == d && x.isV u p.word && x.isV v p.word &&
      (op matches .add | .sub | .mul | .shl))
  | .align _ _ r n =>
    guard (decide (0 < n ∧ n &&& (n-1) = 0) &&
      (scalar (x.val r) || (x.val r matches some (.ptr ..))))
  | .range _ _ r l h =>
    guard (scalar (x.val r) && decide (l ≤ h ∧ h < p.wordWidth.maxAddr))

end

def signed (w : WordWidth) (n : Nat) : Int :=
  if n < w.halfAddr then Int.ofNat n else Int.ofNat n - Int.ofNat w.maxAddr

/-- The effective shift count agrees with evalAluOp. The lowering must
retain its count mask even when attaching a no-wrap flag. -/
def arithmetic (w : WordWidth) (op : AluOp) (x y : Int) (count : Nat) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .shl => x * 2 ^ (count % w.bitWidth)
  | _ => 0

def NoWrap (w : WordWidth) (op : AluOp) (kind : ArithWrapKind) (x y : Nat) : Prop :=
  let u := arithmetic w op x y y
  let s := arithmetic w op (signed w x) (signed w y) y
  let unsignedOk := 0 ≤ u ∧ u < Int.ofNat w.maxAddr
  let signedOk := -Int.ofNat w.halfAddr ≤ s ∧ s < Int.ofNat w.halfAddr
  x < w.maxAddr ∧ y < w.maxAddr ∧ (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl) ∧
    match kind with
    | .nuw => unsignedOk
    | .nsw => signedOk
    | .both => unsignedOk ∧ signedOk

def address (h : RawHeap) (regs : RegEnv) (r : VReg) : Option Nat := do
  match ← regs.find? r with
  | .word v => some v.toNat
  | .ptr l off =>
    let b ← h.getBlock l
    guard (off ≤ b.size)
    return b.baseAddr + off
  | _ => none

def Holds (w : WordWidth) (heap : RawHeap) (regs : RegEnv) (e : Expr) : CertFactSite → Prop
  | .noWrap _ _ d k => ∃ op u v next x y,
    e = .step (.pure (.alu op) [u,v] d) next ∧
    regs.find? u = some (.word x) ∧ regs.find? v = some (.word y) ∧ NoWrap w op k x.toNat y.toNat
  | .align _ _ r n => 0 < n ∧ n &&& (n-1) = 0 ∧
    ∃ v, address heap regs r = some v ∧ v < w.maxAddr ∧ v % n = 0
  | .range _ _ r l h => ∃ v, regs.find? r = some (.word v) ∧ l ≤ v.toNat ∧ v.toNat ≤ h ∧ h < w.maxAddr

def RawAt (m : Machine) (a : CertFactSite) : Prop :=
  ∀ z, Reached m (EntryCaps m) z → z.raw.status = .running →
    z.raw.funcId = a.funcId → z.pc.path = a.path →
    a.Holds m.prog.wordWidth z.raw.heap z.raw.regs z.raw.expr

def ConcAt (m : ConcMachine) (a : CertFactSite) : Prop :=
  ∀ z, ConcReached m (ConcEntryCaps m) z → z.conc.status = .running →
    ∀ c t, z.conc.threads.find? c.tid = some t → EnabledThread c t →
    t.funcId = a.funcId → (z.pc c.tid).path = a.path →
    a.Holds m.prog.wordWidth z.conc.heap.raw t.regs t.expr

end CertFactSite

def checkFactSites (p : Prog) (facts : CertFactPlan) : Bool :=
  (Verify.index p).any fun env => facts.all (CertFactSite.validIn env)

structure CertFactsSound (p : Prog) (facts : CertFactPlan) : Prop where
  valid : checkFactSites p facts = true
  raw : ∀ ts, RawProgTypes.build p = some ts → ∀ mm limit a, a ∈ facts →
    CertFactSite.RawAt ⟨p,ts,mm,noRawExtern,limit⟩ a
  conc : ∀ ts, collectProgTypes p = some ts → ∀ mm limit a, a ∈ facts →
    CertFactSite.ConcAt ⟨p,ts,mm,noConcExtern,limit⟩ a

/-- Binding target for a closed program. Both source machines must have
an entry and a successfully reconstructed type table. -/
structure ClosedCertFactBundle (p : Prog) (facts : CertFactPlan) : Prop where
  verified : verifyProg p = .ok ()
  closed : p.hasExtern = false
  entry : ∃ args code start r s, initRawState p args code start = some r ∧
    initConcState p args code start = some s
  sound : CertFactsSound p facts

theorem ClosedCertFactBundle.verifyProg (b : ClosedCertFactBundle p facts) :
    LambekSpec.verifyProg p = .ok () := b.verified

theorem ClosedCertFactBundle.ofTables {p facts rt ct}
    (ok : LambekSpec.verifyProg p = .ok ()) (closed : p.hasExtern = false)
    (entry : ∃ args code start r s, initRawState p args code start = some r ∧
      initConcState p args code start = some s)
    (sites : checkFactSites p facts = true)
    (raw : RawProgTypes.build p = some rt) (conc : collectProgTypes p = some ct)
    (left : ∀ mm limit a, a ∈ facts → CertFactSite.RawAt ⟨p,rt,mm,noRawExtern,limit⟩ a)
    (right : ∀ mm limit a, a ∈ facts → CertFactSite.ConcAt ⟨p,ct,mm,noConcExtern,limit⟩ a) :
    ClosedCertFactBundle p facts := by
  refine ⟨ok,closed,entry,sites,?_,?_⟩
  · intro ts eq; cases raw.symm.trans eq; exact left
  · intro ts eq; cases conc.symm.trans eq; exact right

namespace CertFactsExample
open Examples Examples.Replay

def sum := Expr.step (.pure (.alu .add) [0,0] 1) (.ret [1] [] {})
def fn := mainFn (.step (.pure (.const .u64 8) [] 0) sum) 2 1
def program := singleton fn
def facts : CertFactPlan := [.noWrap 0 [0] 1 .nuw,.align 0 [0] 0 8,.range 0 [0] 0 7 9]
def slots : RawFuncTypes := ⟨#[.bits (.int .u64),.bits (.int .u64)],#[top]⟩

theorem replay : verifyProg program = .ok () ∧ RawProgTypes.build program = some (table slots) := by
  let before := add initial 0
  let after := add before 1
  have check : Checked (envOf fn) fn initial {} fn.body after after slots := by
    refine instr (a := before) (v := ⟨#[],#[top]⟩) rfl rfl ?_
    refine instr (a := after) (v := ⟨#[.bits (.int .u64)],#[top]⟩) rfl rfl ?_
    exact ⟨rfl,rfl⟩
  exact Erasure.replaySingleton (s := {}) (a := emptyCtx)
    rfl rfl rfl rfl rfl rfl rfl check rfl rfl rfl rfl

private theorem atSum {a} (mem : a ∈ facts) (h : RawHeap) (regs : RegEnv)
    (read : regs.find? 0 = some (.word 8)) :
    a.path = [0] ∧ a.Holds .w64 h regs sum := by
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨rfl,.add,0,0,.ret [1] [] {},8,8,rfl,read,read,by decide,by decide,
      .inl rfl,by decide,by decide⟩
  · refine ⟨rfl,by decide,rfl,8,?_,by decide,rfl⟩
    unfold CertFactSite.address
    rw [read]; rfl
  · exact ⟨rfl,8,read,by decide,by decide,by decide⟩

def start (heap : RawHeap) (addr : Nat) (caps : IsaFeat → Bool) : RawState :=
  {heap,funcId := 0,expr := fn.body,nextAddr := addr,caps}

theorem raw (mm limit a) (mem : a ∈ facts) :
    CertFactSite.RawAt ⟨program,table slots,mm,noRawExtern,limit⟩ a := by
  rintro _ ⟨s,cs,⟨args,code,addr,caps,h⟩,rfl⟩ run _ path
  cases init : initRawState program args code addr <;> rw [init] at h <;> cases h
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨f,get,init⟩ := option_bind_some init
  change some fn = some f at get
  cases get
  obtain ⟨heap,_,init⟩ := option_bind_some init
  obtain ⟨regs,bind,init⟩ := option_bind_some init
  cases args with
  | cons => cases bind
  | nil =>
    cases bind; cases init
    have hit := atSum mem heap (.insert .empty 0 (.word 8)) rfl
    rw [hit.1] at path
    match cs with
    | [] => contradiction
    | [_] => exact hit.2
    | [_,_] => change [0,0] = [0] at path; cases path
    | _::_::_::rest => rw [run_empty] at run; cases rest <;> contradiction

def mainThread : ThreadState := {tid := 0,funcId := 0,expr := fn.body}
def entry (heap : ViewHeap) (addr : Nat) (caps : IsaFeat → Bool) : ConcState :=
  {heap,nextAddr := addr,caps,threads := .insert .empty 0 mainThread}

private theorem running {m : ConcMachine} {cs z}
    (run : (runErasedConc m [] cs z).conc.status = .running) : z.conc.status = .running := by
  rw [runErasedConc_empty] at run
  cases cs with
  | nil => exact run
  | cons =>
    unfold ConcMachine.run at run
    rw [runSteps] at run
    cases st : z.conc.status <;> rw [st] at run <;> first | rfl | exact st.symm.trans run

private theorem onlyMain {m : ConcMachine} {cs z c t}
    (run : (runErasedConc m [] (c::cs) z).conc.status = .running)
    (threads : z.conc.threads = .insert .empty 0 t) : c.tid = 0 := by
  by_cases eq : c.tid = 0
  · exact eq
  have st := running run
  rw [runErasedConc] at run
  have h := running run
  rw [stepErasedConc,st,threads,SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_empty] at h
  contradiction

theorem conc {ts} (agree : TypesAgree ts (table slots)) (mm limit a) (mem : a ∈ facts) :
    CertFactSite.ConcAt ⟨program,ts,mm,noConcExtern,limit⟩ a := by
  rintro _ ⟨s,cs,⟨args,code,addr,caps,h⟩,rfl⟩ run c t found _ _ path
  cases init : initConcState program args code addr <;> rw [init] at h <;> cases h
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨f,get,init⟩ := option_bind_some init
  change some fn = some f at get
  cases get
  obtain ⟨heap,_,init⟩ := option_bind_some init
  obtain ⟨u,bind,init⟩ := option_bind_some init
  cases args with
  | cons => cases bind
  | nil =>
    have eq : u = mainThread := Option.some.inj (bind.symm.trans rfl)
    subst u; cases init
    let m : ConcMachine := ⟨program,ts,mm,noConcExtern,limit⟩
    let z := ErasedConcMachine.ofConc (entry heap (Conc.highWater heap.raw addr) caps)
    let v := {mainThread.derived 0 (.word 8) [] with expr := sum}
    let z₁ := z.commit 0 fn.body 0 (z.conc,v,.pure)
    let w := {v.derived 1 (.word 16) [0,0] with expr := .ret [1] [] {}}
    let z₂ := z₁.commit 0 sum 0 (z₁.conc,w,.pure)
    have ty := MultiReplay.concLookup agree (fid := 0) (ft := slots) rfl
    have hit := atSum mem heap.raw v.regs rfl
    rw [hit.1] at path
    cases cs with
    | nil => contradiction
    | cons b cs =>
      have tid := onlyMain (t := mainThread) run rfl
      have step : stepErasedConc m [] b z = z₁ := by
        apply stepErasedConc_of_transition (t := mainThread) rfl (by rw [tid]; rfl)
          (by unfold EnabledThread; rw [tid]; rfl) ty
        unfold transitionErasedConc
        dsimp only [mainThread,fn,mainFn]
        rw [tid]; rfl
      change (runErasedConc m [] (b::cs) z).conc.status = .running at run
      change ((runErasedConc m [] (b::cs) z).pc c.tid).path = [0] at path
      change (runErasedConc m [] (b::cs) z).conc.threads.find? c.tid = some t at found
      change a.Holds .w64 (runErasedConc m [] (b::cs) z).conc.heap.raw t.regs t.expr
      rw [runErasedConc,step] at run path found ⊢
      cases cs with
      | nil =>
        change (SortedMap.empty.insert 0 v).find? c.tid = some t at found
        by_cases same : c.tid = 0
        · rw [same,SortedMap.find?_insert_same] at found
          exact (Option.some.inj found) ▸ hit.2
        rw [SortedMap.find?_insert_ne _ _ same] at found; contradiction
      | cons d cs =>
        have tid' := onlyMain (t := v) run rfl
        have step' : stepErasedConc m [] d z₁ = z₂ := by
          apply stepErasedConc_of_transition (t := v) rfl (by rw [tid']; rfl)
            (by unfold EnabledThread; rw [tid']; rfl) ty
          unfold transitionErasedConc
          dsimp only [v,sum]
          rw [tid']; rfl
        rw [runErasedConc,step'] at run path
        cases cs with
        | nil =>
          change (z₂.pc c.tid).path = [0] at path
          by_cases same : c.tid = 0
          · rw [same] at path; change [0,0] = [0] at path; cases path
          change (((SortedMap.empty.insert 0 (({} : ThreadPath).child 0 |>.child 0)).find? c.tid).getD {}).path = [0] at path
          rw [SortedMap.find?_insert_ne _ _ same] at path; contradiction
        | cons e cs =>
          have tid'' := onlyMain (t := w) run rfl
          rw [runErasedConc] at run
          have bad := running run
          change (stepErasedConc m [] e z₂).conc.status = .running at bad
          have lookup : m.types.get w.funcId = some ⟨slots.vs,slots.cs⟩ := ty
          unfold stepErasedConc at bad
          rw [tid'',show z₂.conc.status = .running from rfl,show z₂.conc.threads.find? 0 = some w from rfl] at bad
          dsimp only at bad
          rw [lookup] at bad
          have halt : ((transitionErasedConc m [] e z₂ w ⟨slots.vs,slots.cs⟩).getD z₂.stuck).conc.status = .halted [.word 16] := by
            unfold transitionErasedConc
            dsimp only [w]
            rw [tid'']; rfl
          change ((transitionErasedConc m [] e z₂ w ⟨slots.vs,slots.cs⟩).getD z₂.stuck).conc.status = .running at bad
          rw [halt] at bad
          contradiction

theorem bundle : ClosedCertFactBundle program facts := by
  obtain ⟨_,col,agree⟩ := MultiReplay.collectConc replay.2
  exact ClosedCertFactBundle.ofTables replay.1 rfl
    ⟨[],[],4096,start {} 4096 (fun _ => false),entry {raw := {}} 4096 (fun _ => false),rfl,rfl⟩
    rfl replay.2 col raw (conc agree)

/-- The arithmetic site is actually executed at the first continuation. -/
theorem reached (mm limit) :
    let m : Machine := ⟨program,table slots,mm,noRawExtern,limit⟩
    ∃ z, Reached m (EntryCaps m) z ∧ z.raw.status = .running ∧
      z.raw.funcId = 0 ∧ z.pc.path = [0] ∧ z.raw.expr = sum := by
  intro m
  let s := start {} 4096 (fun _ => false)
  have init : initRawState program = some s := rfl
  exact ⟨runErased m [] [{}] {raw := s},
    ⟨s,[{}],EntryCaps.of_initRawState (m := m) init,rfl⟩,rfl,rfl,rfl,rfl⟩

#guard !checkFactSites program [.noWrap 0 [0] 0 .both]
#guard !checkFactSites program [.noWrap 0 [] 0 .nuw]
#guard !checkFactSites program [.align 0 [0] 0 3]
#guard !checkFactSites program [.align 0 [0] 0 0]
#guard !checkFactSites program [.range 0 [] 0 0 1]
#guard !checkFactSites program [.range 0 [0] 1 0 8]
#guard !checkFactSites program [.range 0 [0] 0 9 8]
#guard !checkFactSites program [.range 0 [0] 0 0 (2^64)]
#guard !checkFactSites program [.range 1 [0] 0 7 9]
#guard !checkFactSites program [.range 0 [1] 0 7 9]

end CertFactsExample
end LambekProof
