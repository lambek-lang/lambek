import LambekX86Proof.ValMachOrigin
import LambekX86Proof.ValMachTransfer

/-! A pointer passed through a physical port is either its flat address
or the same location and offset. Proof slots disappear on the way. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {s : MSSACore} {x y : Verify.Ctx} {c : Ctx}
  {i d : Nat} {xs : List Nat} {v : Values} {val a : RawVal}
  {vs ws : List RawVal}

def Matching : List RawVal → List RawVal → Prop
  | [],[] => True
  | u::us,w::ws => Compatible u w ∧ Matching us ws
  | _,_ => False

theorem Known.read (h : Known x c r s) (hit : c.ready.get i = some ())
    (raw : r.regs.find? i = some val) (target : s.regs.find? i = some a) : Compatible val a := by
  intro l o j k src dst
  exact (h i hit a target j k dst).2 val raw l o j k src dst

theorem Known.alias (h : Known x c r s) (al : Aliases c r)
    (hit : c.ready.get (c.reg i) = some ())
    (raw : r.regs.find? i = some val) (target : s.regs.find? (c.reg i) = some a) :
    Compatible val a := by
  rcases al.copy i with eq|⟨_,word,_⟩
  · rw [eq] at hit target
    exact h.read hit raw target
  rw [raw] at word
  cases word
  intro l o j k src
  cases src

theorem Known.project (h : Known x c r s) (al : Aliases c r)
    (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs)
    (ready : ∀ i ∈ c.live xs, c.ready.get i = some ())
    (bind : s.values (c.live xs) = some ws) : Matching (vs.filter (· != .zeroSlot)) ws := by
  unfold RawMachine.values at get
  unfold MSSACore.values at bind
  induction xs generalizing vs ws with
  | nil => cases get; cases bind; exact True.intro
  | cons i xs ih =>
    rw [List.mapM_cons] at get
    obtain ⟨u,hit,rest⟩ := option_bind_some get
    obtain ⟨us,tail,out⟩ := option_bind_some rest
    cases out
    have head := rep i (.head _) u hit
    have next {ws} := ih (ws := ws) (fun j m => rep j (.tail _ m)) tail
    unfold represents at head
    split at head
    · rename_i live
      have nz : u ≠ .zeroSlot := by intro eq; rw [eq] at head; cases head
      have names : c.live (i::xs) = c.reg i :: c.live xs := by
        simp [Ctx.live,live]
      rw [names,List.mapM_cons] at bind
      rw [names] at ready
      obtain ⟨w,read,bind⟩ := option_bind_some bind
      obtain ⟨_,more,bind⟩ := option_bind_some bind
      cases bind
      rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr nz)]
      exact ⟨h.alias al (ready _ (.head _)) hit read,next (fun j m => ready j (.tail _ m)) more⟩
    rename_i ghost
    have names : c.live (i::xs) = c.live xs := by simp [Ctx.live,ghost]
    rw [names] at bind ready
    subst u
    rw [List.filter_cons_of_neg (by decide)]
    exact next ready bind

theorem Known.install (h : Known x c r s)
    (fresh : x.vs.size ≤ d) (lt : d < y.vs.size) (same : Compatible val a)
    (raw : out.regs = r.regs.insert d val) :
    Known y (c.bind [d]) out (s.put d a) := by
  have grow := Nat.le_trans fresh (Nat.le_of_lt lt)
  have old : Known y c out s := h.change grow (fun j bound => by
    rw [raw,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le bound fresh))]) rfl rfl
  intro i hit b get
  change (c.ready.put d ()).get i = _ at hit
  change (s.regs.insert d a).find? i = _ at get
  by_cases eq : i = d
  · subst i
    rw [SortedMap.find?_insert_same] at get
    cases get
    refine fun _ _ _ => ⟨lt,?_⟩
    intro w get
    rw [raw,SortedMap.find?_insert_same] at get
    cases get
    exact same
  rw [SortedMap.find?_insert_ne _ _ eq] at get
  rw [Verify.Table.get_put_ne _ _ eq] at hit
  exact old _ hit _ get

theorem materialized (ok : c.available xs = true) (i) (mem : i ∈ xs) :
    c.ready.get i = some () := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok i mem)
  exact hit

end LambekX86Proof.ValMach
