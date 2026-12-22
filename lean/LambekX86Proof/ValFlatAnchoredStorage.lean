import LambekX86Proof.ValFlatAnchoredTrace
import LambekX86Proof.ValFlatAnchoredOperation

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {low stop stage limit captures : Nat} {s d t u : HomeSlot} {live next : Prop}
  {a b : IntRegs} {v y : V} {sp w z : U64} {ρ σ : Values} {fp : Footprint}
  {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {xs : NativeLower.Code}
  {c : Ctx} {Q : Post} {ms : List HomeMove}

def cell (stage : Nat) : HomeSlot → Cell
  | .reg (.x86Gpr r) => .cpu r
  | .mem n => .stack n
  | _ => .stack stage

structure Range (low stop stage limit : Nat) : Prop where
  le : low ≤ stop
  sep : stop ≤ stage
  aligned : stage % 8 = 0
  hi : stop ≤ limit

theorem Normal.form (h : Normal low stop s) :
    (∃ x, s = .reg (.x86Gpr x) ∧ Alu.Usable x) ∨
    (∃ n, s = .mem n ∧ low ≤ n ∧ n % 8 = 0 ∧ n+8 ≤ stop) := by
  cases s with
  | reg r =>
    obtain ⟨x,rfl,good,_⟩ := h
    exact .inl ⟨x,rfl,good⟩
  | mem n => exact .inr ⟨n,rfl,h⟩
  | _ => contradiction

theorem Normal.place (h : Normal low stop s) (range : Range low stop stage limit) :
    Place low limit (cell stage s) := by
  rcases h.form with ⟨x,rfl,hx⟩|⟨n,rfl,lo,pad,hi⟩
  · exact ⟨mt (Alu.reg_inj (y := .rsp)).mp hx.1,fun _ e => nomatch e⟩
  exact ⟨⟨pad,Nat.le_trans hi range.hi⟩,fun i e => by cases e; exact lo⟩

theorem Spare.place (h : Spare t) (range : Range low stop stage limit)
    (room : t = .temp → stage+8 ≤ limit) : Place low limit (cell stage t) := by
  rcases h with rfl|rfl
  · exact ⟨⟨range.aligned,room rfl⟩,fun i e => by cases e; exact Nat.le_trans range.le range.sep⟩
  exact ⟨by change reg .r11 ≠ .rsp; decide,fun _ e => nomatch e⟩

theorem physicalCell (h : Normal low stop s ∨ Spare s) :
    physical stage captures s = some (cell stage s) := by
  rcases h with n|rfl|rfl
  · rcases n.form with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  all_goals rfl

theorem Normal.clear (h : Normal low stop u) (dest : Normal low stop d)
    (ne : u ≠ d) (source : Cell) :
    Clear source (cell stage d) (cell stage u) := by
  constructor
  · rcases h.form with ⟨x,rfl,_⟩|⟨n,rfl,_⟩ <;>
      rcases dest.form with ⟨z,rfl,_⟩|⟨k,rfl,_⟩
    · exact mt Alu.reg_inj.mp (fun eq => ne (by rw [eq]))
    · trivial
    · trivial
    exact fun eq => ne (by rw [eq])
  intro _ _ _ _
  rcases h.form with ⟨x,rfl,hx⟩|⟨_,rfl,_⟩
  · exact mt Alu.reg_inj.mp hx.2.2
  trivial

theorem Normal.preserve (h : Normal low stop u) (dest : Spare d)
    (range : Range low stop stage limit) (source : Cell) :
    Clear source (cell stage d) (cell stage u) := by
  have scratch : Mem.Distinct (cell stage u) (.cpu .r11) := by
    rcases h.form with ⟨_,rfl,hx⟩|⟨_,rfl,_⟩
    · exact mt Alu.reg_inj.mp hx.2.2
    trivial
  refine ⟨?_,fun _ _ _ _ => scratch⟩
  rcases dest with rfl|rfl
  · rcases h.form with ⟨_,rfl,_⟩|⟨n,rfl,_,_,hi⟩
    · trivial
    change n ≠ stage
    have := range.sep
    omega
  exact scratch

theorem Spare.clear (h : Spare t) (dest : Normal low stop d)
    (range : Range low stop stage limit) (no : t = r11 → OnStack d = false) (source : Cell) :
    Clear source (cell stage d) (cell stage t) := by
  rcases h with rfl|rfl
  · refine ⟨?_,fun _ _ _ _ => True.intro⟩
    rcases dest.form with ⟨_,rfl,_⟩|⟨n,rfl,_,_,hi⟩
    · trivial
    change stage ≠ n
    have := range.sep
    omega
  rcases dest.form with ⟨_,rfl,hx⟩|⟨_,rfl,_⟩
  · exact ⟨mt Alu.reg_inj.mp (Ne.symm hx.2.2),fun _ _ _ e => nomatch e⟩
  cases no rfl

end LambekX86Proof.Flat.Stitch.Copy
