import LambekX86Proof.ValMachAllocBank
import LambekX86Proof.ValMachArmCursor
import LambekX86Proof.ValMachRefine

/-! Enter either arm at a cleared scheduling boundary. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {r out : RawState} {s : MSSAState} {t : MSSACore}
  {c d : Ctx} {x y : Verify.Ctx} {low high len ptr al k j : Nat} {n : UInt64}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {e : Expr}
  {align minA cell lo hi mem base : Nat} {u z : Cursor}

theorem Attempt.atExpr {depth} (att : Attempt depth r s.toMSSACore len ptr al k n out t)
    (m : MSSAExpr) : Attempt depth r s.toMSSACore len ptr al k n out {t with expr := m} :=
  ⟨{att.storage with},att.heap,att.next,att.test,att.other,att.log,att.control,att.raw,att.mach,att.result⟩

theorem Current.cellEntry (h : Current p types a r s c x low high)
    (att : Attempt c.frames.size r s.toMSSACore len ptr al k n out t)
    (st : Storage c.frames.size r s.toMSSACore) (io : r.ioLog = s.ioLog)
    (fresh : c.ready.get ptr = none) (bound : y.vs.size ≤ low)
    (grow : x.vs.size ≤ y.vs.size)
    (birth : k = 0 → ∃ z, Segment x z [len,ptr,al] ∧ z.vs.size ≤ y.vs.size ∧ c.runtime al = false)
    (clean : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (read : RawMachine.word r j = some n) (live : j < x.vs.size)
    (entry : c.entry u (.brAllocCell j align minA cell lo hi len ptr al mem base) k false = some (d,z))
    (safe : Safe p types {out with expr := e}) :
    let m : MSSAState := ⟨t,s.ioLog,s.mmioLog⟩
    Current p types a {out with expr := e} m d y low high ∧
      Captures x c r y d {out with expr := e} ∧ Retains c s m ∧
      SameSite c d ∧ marks d = marks c ∧ z = u := by
  let m : MSSAState := ⟨t,s.ioLog,s.mmioLog⟩
  have hold : Retains c s m := by
    obtain ⟨v,_,real⟩ := h.model
    exact fun i hit => (att.preserve st fresh real.available i hit).trans (real.available i hit).symm
  have log := att.log.trans io
  have bank : Local a out m d y low high ∧ Captures x c r y d out ∧ RawRange out low ∧
      SameSite c d ∧ marks d = marks c ∧ d.frames = c.frames ∧ z = u := by
    rcases att.result with ⟨rfl,rfl⟩ | ⟨rfl,l,w,regs,bits,hit⟩
    · cases entry
      have stored : Storage c.frames.size out m.toMSSACore := att.storage
      exact ⟨(att.declined st fresh h.bank grow bound).localState clean stored log,
        ⟨rfl,grow,fun _ _ => rfl,.refl _,fun _ hit => hit⟩,h.range,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    cases entry
    obtain ⟨_,seg,le,zero⟩ := birth rfl
    obtain ⟨localOk,cap,range⟩ := att.granted (a := a) st fresh h.bank bound seg le zero log clean
      read live regs bits hit h.range
    let op := MSSAInstr.movReg (c.reg j) len
    exact ⟨localOk,cap,range,SameSite.trans (t := c.bind [ptr]) ⟨rfl,rfl,rfl,rfl,rfl⟩ (sameAdd _ op),
      addTag (c.bind [ptr]) op,addFrames (c.bind [ptr]) op,rfl⟩
  obtain ⟨⟨al,bd,words,rt,sup⟩,cap,range,same,tag,frames,cursor⟩ := bank
  refine ⟨?_,{cap with},hold,same,tag,cursor⟩
  have caps : t.caps = s.caps := by have eq := congrArg MSSACore.caps att.mach; exact eq
  have mem : Storage d.frames.size out t := by rw [frames]; exact att.storage
  refine ⟨⟨al.change rfl rfl rfl,bd,words,rt.stay rfl rfl,sup.fits,sup.room,?_⟩,safe,?_,?_,?_,h.quiet,
    {mem.lag with},h.roots.extend frames cap.ready,range,?_⟩
  · intro v hv
    obtain ⟨w,fill,real⟩ := sup.realize v hv
    exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩
  · change types.get out.funcId = _
    rw [att.control,h.table,same.ft]
  · have eq := congrArg RawState.status att.raw
    exact mem.status.trans (eq.trans h.raw)
  · have eq := congrArg RawState.mmioLog att.raw
    exact eq.trans h.mmio
  · have eq := congrArg RawState.caps att.raw
    exact eq.trans (h.caps.trans caps.symm)

end LambekX86Proof.ValMach
