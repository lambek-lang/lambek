import LambekX86Proof.ValMachFlow

/-! Address bits suffice at loads, but free also observes a retained
location. A machine pointer on a raw pointer wire has to be that very
pointer. A machine word on the same wire is resolved by the heap. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def Compatible (raw mach : RawVal) :=
  ∀ l o j i, raw = .ptr l o → mach = .ptr j i → l = j ∧ o = i

def Origin (r : RawState) (x : Verify.Ctx) (i : Nat) (val : RawVal) :=
  ∀ j k, val = .ptr j k → i < x.vs.size ∧
    ∀ a, r.regs.find? i = some a → Compatible a val

def Known (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSACore) :=
  ∀ i, c.ready.get i = some () → ∀ val, s.regs.find? i = some val → Origin r x i val

def Moves (op : MSSAInstr) (i d : Nat) :=
  op = .movReg i d ∨ op = .slotCast i d ∨ ∃ w, op = .unop (.trunc w) i d

def CopyRule (x : Verify.Ctx) (r : RawState) (op : MSSAInstr) :=
  ∀ i d, Moves op i d → d < x.vs.size ∧
    ∀ l o, r.regs.find? d = some (.ptr l o) → i < x.vs.size ∧ r.regs.find? i = some (.ptr l o)

structure Routed (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSACore) : Prop where
  known : Known x c r s
  pending : ∀ i k op, c.pending.get i = some (k,op) → CopyRule x r op
  effects : ∀ op ∈ c.effects, CopyRule x r op

variable {x y : Verify.Ctx} {r out : RawState} {s m : MSSACore} {c t : Ctx}
  {val : RawVal} {i d : Nat} {op : MSSAInstr}

theorem Compatible.refl (val : RawVal) : Compatible val val := by
  rintro l o j k rfl eq
  cases eq
  exact ⟨rfl,rfl⟩

theorem Origin.word {w} : Origin r x i (.word w) := by intro _ _ eq; cases eq

theorem Origin.transport (h : Origin r x i val) (grow : x.vs.size ≤ y.vs.size)
    (keep : ∀ j, j < x.vs.size → out.regs.find? j = r.regs.find? j) :
    Origin out y i val := by
  intro l o eq
  obtain ⟨lt,compat⟩ := h l o eq
  exact ⟨Nat.lt_of_lt_of_le lt grow,fun a get => compat a ((keep _ lt).symm.trans get)⟩

theorem CopyRule.transport (h : CopyRule x r op) (grow : x.vs.size ≤ y.vs.size)
    (keep : ∀ j, j < x.vs.size → out.regs.find? j = r.regs.find? j) :
    CopyRule y out op := by
  intro i d mov
  obtain ⟨lt,copy⟩ := h i d mov
  refine ⟨Nat.lt_of_lt_of_le lt grow,?_⟩
  intro l o get
  obtain ⟨le,source⟩ := copy l o ((keep _ lt).symm.trans get)
  exact ⟨Nat.lt_of_lt_of_le le grow,(keep _ le).trans source⟩

theorem Known.change (h : Known x c r s) (grow : x.vs.size ≤ y.vs.size)
    (keep : ∀ j, j < x.vs.size → out.regs.find? j = r.regs.find? j)
    (ready : t.ready = c.ready) (regs : m.regs = s.regs) : Known y t out m := by
  intro j hit a get
  rw [ready] at hit
  rw [regs] at get
  exact (h _ hit _ get).transport grow keep

theorem Routed.change (h : Routed x c r s) (grow : x.vs.size ≤ y.vs.size)
    (keep : ∀ j, j < x.vs.size → out.regs.find? j = r.regs.find? j)
    (ready : t.ready = c.ready) (pending : t.pending = c.pending)
    (effects : t.effects = c.effects) (regs : m.regs = s.regs) : Routed y t out m := by
  refine ⟨h.known.change grow keep ready regs,?_,?_⟩
  · intro j k ins get
    rw [pending] at get
    exact (h.pending _ _ _ get).transport grow keep
  intro ins mem
  rw [effects] at mem
  exact (h.effects ins mem).transport grow keep

theorem Routed.stay (h : Routed x c r s) (raw : out.regs = r.regs)
    (regs : m.regs = s.regs) : Routed x c out m :=
  h.change (Nat.le_refl _) (by rw [raw]; exact fun _ _ => rfl) rfl rfl rfl regs

theorem Routed.reset (known : Known x c r s)
    (clear : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0) : Routed x c r s := by
  refine ⟨known,?_,?_⟩
  · intro i k ins get
    rw [clear.1,tableNil] at get
    contradiction
  rw [clear.2.1]
  simp

theorem CopyRule.move (route : CopyRule x r op) (mov : Moves op i d) (old : Origin r x i val) :
    Origin r x d val := by
  intro j k eq
  obtain ⟨lt,copy⟩ := route _ _ mov
  refine ⟨lt,?_⟩
  rintro a get l o u v rfl addr
  exact (old _ _ eq).2 _ (copy l o get).2 l o u v rfl addr

theorem CopyRule.no (h : ∀ i d, ¬Moves op i d) : CopyRule x r op :=
  fun i d m => False.elim (h i d m)

theorem CopyRule.noDefs (h : op.defs = []) : CopyRule x r op := by
  apply CopyRule.no
  rintro i d (rfl|rfl|⟨_,rfl⟩) <;> contradiction

theorem Routed.requireOp (h : Routed x c r s) (act : CopyRule x r op) :
    Routed x (c.requireOp op) r s := by
  refine ⟨h.known,h.pending,?_⟩
  intro a mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact act
  exact h.effects a m

theorem Routed.add (h : Routed x c r s) (act : CopyRule x r op) :
    Routed x (c.add op) r s := by
  unfold Ctx.add
  dsimp only
  generalize op.defs = ds
  have place (j k) : Routed x {c with pending := c.pending.put j (k,op)} r s := by
    refine ⟨h.known,?_,h.effects⟩
    intro i n instr get
    by_cases id : i = j
    · subst i
      rw [Verify.Table.get_put_same] at get
      cases get
      exact act
    rw [Verify.Table.get_put_ne _ _ id] at get
    exact h.pending _ _ _ get
  match ds with
  | [] | _::_::_ =>
    split
    · exact (h.requireOp act).requireOp (.noDefs rfl)
    exact h.requireOp act
  | [d] =>
    let t := {c with facts := c.facts.put d (c.fact op)}
    have ok : Routed x t r s := {h with}
    dsimp only
    split <;> split
    · exact (show Routed x {t with pending := t.pending.put d (t.epoch,op)} r s from
        {(place d c.epoch) with}).requireOp (.noDefs rfl)
    · exact (ok.requireOp act).requireOp (.noDefs rfl)
    · exact {(place d c.epoch) with}
    exact ok.requireOp act

end LambekX86Proof.ValMach
