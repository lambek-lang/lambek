import LambekX86Proof.ValFlatAnchoredStorage

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {low stop stage limit captures : Nat} {s d t u : HomeSlot} {live next : Prop}
  {a b : IntRegs} {v y : V} {sp w z : U64} {ρ σ : Values} {fp : Footprint}
  {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {xs : NativeLower.Code}
  {c : Ctx} {Q : Post} {ms : List HomeMove}

def File (fp : Footprint) (sp : U64) (a : IntRegs) (v : V)
    (low stop stage : Nat) (ρ : Values) :=
  ∀ x, Normal low stop x → ∀ w, ρ x w → Contains fp sp a v w (cell stage x)

structure Claim (fp : Footprint) (sp : U64) (a : IntRegs) (v : V)
    (low stop stage limit : Nat) (ρ : Values) (t : HomeSlot) (live : Prop) : Prop where
  file : File fp sp a v low stop stage ρ
  tmp : live → Place low limit (cell stage t) ∧
    ∀ w, ρ .temp w → Contains fp sp a v w (cell stage t)

def Source (low stop : Nat) (s t : HomeSlot) (live : Prop) :=
  Normal low stop s ∨ s = .temp ∧ live ∧ Spare t

theorem Source.physical (h : Source low stop s t live) :
    Normal low stop (use t s) ∨ Spare (use t s) := by
  rcases h with good|⟨rfl,_,spare⟩
  · rw [use,ite_eq_right good.ne]; exact .inl good
  rw [use,ite_eq_left rfl]; exact .inr spare

theorem Claim.read (old : Claim fp sp a v low stop stage limit ρ t live)
    (range : Range low stop stage limit) (src : Source low stop s t live) :
    Place low limit (cell stage (use t s)) ∧
    ∀ w, ρ s w → Contains fp sp a v w (cell stage (use t s)) := by
  rcases src with h|⟨rfl,active,_⟩
  · rw [use,ite_eq_right h.ne]
    exact ⟨h.place range,old.file s h⟩
  rw [use,ite_eq_left rfl]
  exact old.tmp active

theorem unique {ctx : Alu.Context} {u : Cell}
    (left : Contains ctx.fp sp a v w u) (right : Contains ctx.fp sp a v z u) : w = z := by
  cases u with
  | cpu => exact Eq.trans (Eq.symm left) right
  | stack => exact uniqueWord (c := ctx) left right

def Keeps (fp : Footprint) (sp : U64) (limit : Nat) (a b : IntRegs) (v y : V)
    (src dst : Cell) :=
  ∀ u z, Mem.Fits limit u → Clear src dst u → Contains fp sp a v z u → Contains fp sp b y z u

theorem Claim.move (old : Claim fp sp a v low stop stage limit ρ t live)
    (range : Range low stop stage limit) (dst : Normal low stop d)
    (nextLive : next → live ∧ Spare t ∧ (t = r11 → OnStack d = false))
    (result : ∀ w, ρ s w → Contains fp sp b y w (cell stage d))
    (keep : Keeps fp sp limit a b v y (cell stage (use t s)) (cell stage d)) :
    Claim fp sp b y low stop stage limit (Copies.write s d ρ) t next := by
  constructor
  · intro x norm w hyp
    rw [Copies.write] at hyp
    split at hyp
    · rename_i eq; subst x; exact result w hyp
    rename_i ne
    exact keep _ _ (norm.place range).1 (norm.clear dst ne _) (old.file x norm w hyp)
  intro h
  obtain ⟨active,spare,no⟩ := nextLive h
  obtain ⟨fit,held⟩ := old.tmp active
  refine ⟨fit,fun w hit => ?_⟩
  rw [Copies.write,ite_eq_right (Ne.symm dst.ne)] at hit
  exact keep _ _ fit.1 (spare.clear dst range no _) (held w hit)

theorem Claim.save (old : Claim fp sp a v low stop stage limit ρ t live)
    (range : Range low stop stage limit) (src : Normal low stop s)
    (room : Place low limit (cell stage (temp s)))
    (result : ∀ w, ρ s w → Contains fp sp b y w (cell stage (temp s)))
    (keep : Keeps fp sp limit a b v y (cell stage s) (cell stage (temp s))) :
    Claim fp sp b y low stop stage limit (Copies.write s .temp ρ) (temp s) True := by
  refine ⟨?_,fun _ => ⟨room,?_⟩⟩
  · intro x norm w hyp
    rw [Copies.write,ite_eq_right norm.ne] at hyp
    exact keep _ _ (norm.place range).1 (norm.preserve src.spare.1 range _) (old.file x norm w hyp)
  rw [Copies.write,ite_eq_left rfl]
  exact result

theorem Keeps.bp {src dst : Cell} (keep : Keeps fp sp limit a b v y src dst)
    (fresh : Mem.Distinct (.cpu .rbp) dst) :
    b.gpr.get .rbp = a.gpr.get .rbp :=
  keep (.cpu .rbp) _ (by change reg .rbp ≠ .rsp; decide)
    ⟨fresh,fun _ _ _ _ => by change reg .rbp ≠ .r11; decide⟩ rfl

theorem bp (h : Normal low stop d ∨ Spare d) :
    Mem.Distinct (.cpu .rbp) (cell stage d) := by
  rcases h with norm|rfl|rfl
  · cases d with
    | reg r =>
      obtain ⟨x,rfl,_,ne⟩ := norm
      exact mt Alu.reg_inj.mp (Ne.symm ne)
    | mem => trivial
    | _ => contradiction
  · trivial
  change reg .rbp ≠ .r11
  decide

end LambekX86Proof.Flat.Stitch.Copy
