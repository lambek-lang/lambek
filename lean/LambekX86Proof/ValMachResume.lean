import LambekX86Proof.ValMachRestore
import LambekX86Proof.ValMachLayout
import LambekX86Proof.ValMachCurrent

/-! Return to the top-level observer or resume a suspended continuation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr ports)

variable {c : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {x y : Verify.Ctx}
  {env : Verify.Env} {plan : CertLivePlan} {lp : Labels} {f : Func}
  {R : RawState → MSSAState → Prop} {u z : Cursor}
  {xs cs : List Nat} {w : ExistsWits}

structure AtReturn (p : Prog) (types : RawProgTypes) (r : RawState) (s : MSSAState) (c : Ctx) : Prop where
  safe : Safe p types r
  table : types.get r.funcId = some c.ft
  raw : r.status = .running
  run : s.status = .running
  mmio : r.mmioLog = []
  quiet : s.mmioLog = []
  caps : r.caps = s.caps
  aliases : Aliases c r
  origin : ∃ x, Known x c r s.toMSSACore
  words : ∃ v, WordEnv r v ∧ Available c v s.toMSSACore

theorem AtReturn.resumeEdge
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (now : AtReturn p types r s c) (stored : Storage c.frames.size r s.toMSSACore)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (trace : Traced env f c x r.expr)
    (io : r.ioLog = s.ioLog)
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (pc : r.expr = .ret xs cs w)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (done : s.expr = .ret (c.live xs) c.abi)
    (empty : c.frames.size = 0) (ready : c.available (c.live xs) = true) :
    Replay (source p types a.stackLimit) a R r s 0 := by
  obtain ⟨v,hv,regs⟩ := now.words
  obtain ⟨_,_,_,typed⟩ := now.safe.typed now.raw now.table
  have rep := hv.ret typed pc now.aliases
  have storage : Storage 0 r s.toMSSACore := empty ▸ stored
  unfold Stack at stack
  generalize rawFrames : r.callStack = rs at stack
  generalize machineFrames : s.callStack = ms at stack
  generalize returns : lp.callers = pcs at stack
  cases stack with
  | nil =>
    exact topReturn terminal regs stored empty rawFrames machineFrames ready rep pc done now.table
      width closed now.safe now.run io now.mmio now.quiet
  | push l tag h back slots st mem rest =>
    obtain ⟨_,transition,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
      (by unfold Placement; rw [pc]; trivial)
    have go := transition
    rw [RawMachine.transition,pc,now.table] at go
    dsimp only [Option.bind_eq_bind,Option.bind_some] at go
    obtain ⟨vs,read,go⟩ := option_bind_some go
    have fit := returnFits trace hv now.aliases rep pc valid read slots
    rw [width,RawMachine.resume,storage.empty.1,rawFrames] at go
    simp only [List.isEmpty_nil,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Header.rawFrame] at go
    obtain ⟨rs,bind,out⟩ := option_bind_some go
    cases out
    have bits := projected rep read
    obtain ⟨ws,vals,bits'⟩ := values (regs.read ready)
    obtain ⟨_,known⟩ := now.origin
    have pair := known.project now.aliases rep read (materialized ready) vals
    obtain ⟨ts,write⟩ := bindExists (rs := l.mach.regs)
      (fit.length.trans ((mappedLength bits).trans (mappedLength bits').symm))
    have step : MSSAStep a s (l.machResume s ts) := by
      rw [MSSAStep,stepMSSA,now.run]
      simp only [MSSACore.transition,done,MSSACore.control,
        MSSACore.resume,storage.empty.2,machineFrames,List.isEmpty_nil,guard,↓reduceIte,
        Option.bind_eq_bind,Option.bind_some,vals,Header.machineFrame,write,Option.pure_def,
        Option.map_some,List.append_nil]
      rfl
    refine .edge (running now.raw now.run io now.mmio) (c := {}) ⟨now.raw,transition,now.mmio,
      List.prefix_refl _⟩ step (active _ _ (h.restored tag back st mem rest storage now.run
        io now.mmio now.quiet now.caps safe bind fit pair bits bits' write ?_))
    obtain ⟨path,here⟩ := loc
    have hit := here.reached.step {}
    rw [LambekProof.stepErased] at hit
    simp only [now.raw,LambekProof.transitionErased,pc,
      source,transition,Option.map_some,Option.getD_some,LambekProof.follow,returns] at hit
    simpa only [CursorAt,source,Header.rawResume,now.raw,Header.returnPc] using hit

theorem Current.atReturn {low high} (cur : Current p types a r s c x low high) :
    AtReturn p types r s c := by
  obtain ⟨v,hv,real⟩ := cur.model
  exact ⟨cur.safe,cur.table,cur.raw,cur.run,cur.mmio,cur.quiet,cur.caps,cur.aliases,⟨x,cur.routed.known⟩,v,hv,real.available⟩

theorem Current.resume {low}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x low u.tmp)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env f r s lp)
    (trace : Traced env f c x r.expr)
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (pc : r.expr = .ret xs cs w)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨t,check,empty,ready⟩ := returnChecked chk
  obtain ⟨m,path,done,log,site,_,_,_,calls,_,_,_,stored,reset⟩ := now.flush check
  have cur : Current p types a r m t x low u.tmp := reset m.expr
  have here : Located p types a.stackLimit plan r t lp := by
    obtain ⟨path,l⟩ := loc
    refine ⟨path,l.reached,site.fid.trans l.fid,?_,?_,l.lookup,cur.table,site.image.trans l.image⟩
    · rw [site.plan,site.fid,l.sites]
    · rw [site.plan,site.path]; exact l.path
  obtain ⟨ft,eq,tr⟩ := trace
  exact trail.zip path.star io cur.run now.raw
    (cur.atReturn.resumeEdge width closed stored here (stack.change (.refl _) rfl calls rfl rfl)
      ⟨ft,eq.trans site.ft.symm,tr⟩ log terminal active pc valid done empty ready)

end LambekX86Proof.ValMach
