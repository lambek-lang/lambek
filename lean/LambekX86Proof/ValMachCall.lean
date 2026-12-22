import LambekX86Proof.ValMachOriginPort
import LambekX86Proof.ValMachInvoke
import LambekX86Proof.ValMachJump

/-! The selected call target, the self port, and ABI argument transfer. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSACore}
  {m : MSSAProg} {f : Func} {g : MSSAFunc} {xs ys : List VReg}
  {args vs : List RawVal} {k h : CallTarget} {rs : RegEnv}
  {v : Values} {c : Ctx} {abi : CallABI}

def hidden : CallTarget → List VReg
  | .closure i => [i]
  | _ => []

structure CallOK (c : Ctx) (k : CallTarget) (xs : List VReg)
    (h : CallTarget) (ys : List VReg) : Prop where
  internal : SoundnessControl.Entry.Internal k
  target : h = k
  args : ys = hidden k ++ c.live xs
  ready : c.available (RegAlloc.targetRegs k ++ ys) = true

theorem callOK (ok : c.callOK k xs h ys abi = true) : CallOK c k xs h ys := by
  unfold Ctx.callOK at ok
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  cases k with
  | extern => contradiction
  | direct =>
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,eq,ok⟩ := option_bind_some ok
    cases eq
    dsimp only at ok
    have chk := guarded ok
    simp only [Bool.and_eq_true,beq_iff_eq] at chk
    exact ⟨(by intro n eq; cases eq),chk.1.1.1,chk.1.1.2,chk.1.2⟩
  | indirect | closure =>
    obtain ⟨ty,_,ok⟩ := option_bind_some ok
    cases ty <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,eq,ok⟩ := option_bind_some ok
    cases eq
    dsimp only at ok
    have chk := guarded ok
    simp only [Bool.and_eq_true,beq_iff_eq] at chk
    exact ⟨(by intro n eq; cases eq),chk.1.1.1,chk.1.1.2,chk.1.2⟩

theorem Safe.geometry (safe : Safe p types r) : r.heap.wellFormed p.wordWidth = true := by
  obtain ⟨_,_,_,ss,proj,_⟩ := safe
  obtain ⟨_,get,live,_⟩ := ss.thread
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  exact live.consistent.geometry

theorem representsArgs (words : WordEnv r v) (aliases : Aliases c r)
    (live : LiveArgs c r xs) : Represents c v r xs := by
  intro j mem a hit
  rcases words j _ hit with bits|rfl
  · have nz : a ≠ .zeroSlot := by intro eq; rw [eq] at bits; cases bits
    simp [represents,live j mem a hit nz,words.alias aliases,bits]
  simp [represents,aliases.proof j hit]

theorem Route.project {id} (path : Route p r args k id vs)
    (words : WordEnv r v) (rep : Represents c v r xs)
    (get : RawMachine.values r xs = some args) :
    (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some ((hidden k ++ c.live xs).map v) := by
  have eq := projected rep get
  cases path with
  | direct | indirect => exact eq
  | closure hit _ _ _ =>
    have bits := (words _ _ hit).resolve_right (by intro eq; cases eq)
    rw [List.filter_cons_of_pos (by simp),List.filter_cons_of_neg (by decide),
      List.mapM_cons,bits,eq]
    rfl

def callee (s : MSSACore) (f : Func) (g : MSSAFunc) (regs : RegEnv) : MSSACore :=
  { s with funcId := f.id, expr := g.body, regs, joins := .empty,
           loopTarget := none, stackSlots := [] }

theorem Route.enter {ws ts} (path : Route p r args k f.id vs)
    (width : p.wordWidth = .w64) (wf : r.heap.wellFormed p.wordWidth = true)
    (heap : s.heap = r.heap) (words : WordEnv r v)
    (inputs : Inputs v s (RegAlloc.targetRegs k))
    (lookup : m.funcs.find? (·.id == f.id) = some g)
    (read : s.values ys = some ws)
    (bind : RawMachine.bindVals .empty (g.params.map Prod.fst) ws = some ts) :
    s.enter m k ys = some (callee s f g ts) := by
  rw [width] at wf
  cases path with
  | direct =>
    simp only [MSSACore.enter,Option.bind_eq_bind,Option.bind_some,lookup,read,bind]
    rfl
  | @indirect _ i w hit addr =>
    have reg : s.word i = some w := (inputs i (.head _)).trans (congrArg some (words.read hit))
    rw [← heap] at addr
    simp only [MSSACore.enter,Option.bind_eq_bind,Option.bind_some,Option.pure_def,reg,addr,lookup,read,bind]
    rfl
  | @closure _ i l o bs w hit bytes decode addr =>
    have bits := (words _ _ hit).resolve_right (by intro eq; cases eq)
    rw [width] at bytes decode
    rw [← heap] at bytes bits wf addr
    have code := load (s := s) (w := .u64) wf bytes bits decode
    have reg := inputs i (.head _)
    simp only [MSSACore.enter,Option.bind_eq_bind,Option.bind_some,Option.pure_def,reg,code,addr,lookup,read,bind]
    rfl

theorem Route.matching {id x ws} (path : Route p r args k id vs)
    (origin : Known x c r s) (al : Aliases c r) (rep : Represents c v r xs)
    (get : RawMachine.values r xs = some args)
    (ready : ∀ i ∈ hidden k ++ c.live xs, c.ready.get i = some ())
    (read : s.values (hidden k ++ c.live xs) = some ws) :
    Matching (vs.filter (· != .zeroSlot)) ws := by
  cases path with
  | direct | indirect => exact origin.project al rep get ready read
  | @closure _ i _ _ _ _ hit _ _ _ =>
    change List.mapM s.regs.find? (i::c.live xs) = some ws at read
    rw [List.mapM_cons] at read
    obtain ⟨w,one,read⟩ := option_bind_some read
    obtain ⟨more,tail,read⟩ := option_bind_some read
    cases read
    rw [List.filter_cons_of_pos (by simp),List.filter_cons_of_neg (by decide)]
    exact ⟨origin.read (ready _ (.head _)) hit one,origin.project al rep get
      (fun j m => ready j (.tail _ m)) tail⟩

theorem CallOK.execute {x} (ok : CallOK c k xs h ys) (called : Called p r k xs f rs)
    (width : p.wordWidth = .w64) (wf : r.heap.wellFormed p.wordWidth = true)
    (heap : s.heap = r.heap) (words : WordEnv r v) (aliases : Aliases c r)
    (live : LiveArgs c r xs) (av : Available c v s) (origin : Known x c r s)
    (lookup : m.funcs.find? (·.id == f.id) = some g) (params : g.params = ports f.paramVals) :
    ∃ vs ws bs ts, RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some rs ∧
      Fits f.paramVals vs ∧ (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bs ∧
      ws.mapM (mssaBits s.heap) = some bs ∧ Matching (vs.filter (· != .zeroSlot)) ws ∧
      RawMachine.bindVals .empty ((ports f.paramVals).map Prod.fst) ws = some ts ∧
      s.enter m h ys = some (callee s f g ts) := by
  obtain ⟨args,vs,get,path,bind⟩ := called.args
  have paired := av.read ok.ready
  have target : Inputs v s (RegAlloc.targetRegs k) := fun j mem =>
    paired j (List.mem_append_left _ mem)
  have read : Inputs v s ys := fun j mem => paired j (List.mem_append_right _ mem)
  obtain ⟨ws,read,bits⟩ := values read
  have raw := path.project words (representsArgs words aliases live) get
  rw [← ok.args] at raw
  have fit := called.fit vs bind
  have len := fit.length.trans ((mappedLength raw).trans (mappedLength bits).symm)
  obtain ⟨ts,written⟩ := bindExists (rs := .empty) len
  have pair := path.matching origin aliases (representsArgs words aliases live) get
    (by rw [← ok.args]; exact fun j m => materialized ok.ready _ (List.mem_append_right _ m))
    (by rw [← ok.args]; exact read : s.values (hidden k ++ c.live xs) = some ws)
  refine ⟨vs,ws,_,ts,bind,fit,raw,bits,pair,written,?_⟩
  rw [ok.target]
  exact path.enter width wf heap words target lookup read (by rw [params]; exact written)

end LambekX86Proof.ValMach
