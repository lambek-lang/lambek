import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachJump

/-! Binding ports at an edge preserves both the source register range
and the private machine register contents of the destination header. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {x y z : Verify.Ctx} {c t : Ctx} {r old next : RawState} {s m : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {ps : ValPorts}
  {xs : List VReg} {vs : List RawVal}
  {low high finishAt : Nat}

theorem RawRange.bindVals {rs} (h : RawRange r low)
    (lim : ∀ i ∈ xs, i < low) (bind : RawMachine.bindVals r.regs xs vs = some rs) :
    RawRange {r with regs := rs} low := by
  induction xs generalizing r vs with
  | nil => cases vs <;> cases bind; exact h
  | cons i xs ih =>
    cases vs with
    | nil => contradiction
    | cons val vs =>
      exact ih (r := RawMachine.put r i val) (vs := vs) (h.put (lim _ (.head _)))
        (fun j m => lim j (.tail _ m)) bind

theorem RawRange.params {rs} (h : RawRange r low) (params : Parameters c x ps y)
    (lim : y.vs.size ≤ low) (bind : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some rs) :
    RawRange {r with regs := rs} low := by
  apply h.bindVals _ bind
  obtain ⟨_,_,_,eq,fold,_⟩ := params
  intro i hit
  apply Nat.lt_of_lt_of_le _ lim
  rw [← eq]
  exact (portBounds fold).2 _ hit

theorem Bank.child (h : Bank x c r s.toMSSACore low high) (k) :
    Bank x (c.child k) r s.toMSSACore low high := by
  rcases ValMach.child c k with same|same <;> rw [same]
  · exact h
  refine ⟨{h.aliases with},h.bound,h.words,h.fits,h.room,h.origin,?_⟩
  intro v hv
  obtain ⟨w,fill,tr,facts,av⟩ := h.known v hv
  exact ⟨w,fill,tr.replace rfl rfl rfl (.refl _),{facts with},av⟩

theorem Bank.retag (h : Bank x c r s.toMSSACore low high) (tag) :
    Bank x {c with loopFrames := tag} r s.toMSSACore low high := by
  refine ⟨{h.aliases with},h.bound,h.words,h.fits,h.room,h.origin,?_⟩
  intro v hv
  obtain ⟨w,fill,tr,facts,av⟩ := h.known v hv
  exact ⟨w,fill,tr.replace rfl rfl rfl (.refl _),{facts with},av⟩

theorem rebindBank {env f rs} {w : ExistsWits}
    (saved : Bank x c old m.toMSSACore low high) (keep : Captures x c old y t r)
    (now : Current p types a r s t y low finishAt) (roots : t.frames = c.frames)
    (pres : Retains c m s) (readyRoots : ReadyRoots c) (lim : z.vs.size ≤ low)
    (params : Parameters c x ps z) (trace : Traced env f t y r.expr)
    (input : y.args xs ((ps.map Prod.snd).map w.substVal) = true)
    (live : LiveArgs t r xs) (ready : t.available (t.live xs) = true)
    (read : RawMachine.values r xs = some vs)
    (raw : RawMachine.bindVals r.regs (ps.map Prod.fst) vs = some rs) :
    ∃ ws ts, s.values (t.live xs) = some ws ∧
      RawMachine.bindVals s.regs ((ports ps).map Prod.fst) ws = some ts ∧
      Bank z (c.bind ((ports ps).map Prod.fst)) {r with regs := rs}
        {s.toMSSACore with regs := ts} low high := by
  obtain ⟨v,hv,real⟩ := now.model
  obtain ⟨fit,rep⟩ := transferFits trace hv now.aliases live input read
  have av := real.available
  obtain ⟨ws,vals,bits⟩ := values (av.read ready)
  have bits' := projected rep read
  have len := fit.length.trans ((mappedLength bits').trans (mappedLength bits).symm)
  obtain ⟨ts,bind⟩ := bindExists (rs := s.regs) len
  exact ⟨_,_,vals,bind,(saved.restore now.toLocal.bank keep pres (.inl readyRoots) roots).bind params lim fit
    (now.routed.known.project now.aliases rep read (materialized ready) vals) bits bits' raw bind⟩

end LambekX86Proof.ValMach
