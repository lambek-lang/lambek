import LambekX86Proof.ValFlatTemplatesCtrlCond

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n : Nat} {a : IntRegs} {r : X86Reg}

structure Plan where
  fn : FuncId
  links : Flow.Links
  fuel : Nat
  next : Option BlockId

def Plan.dest (p : Plan) := Flow.follow p.links p.fuel
def Plan.map (p : Plan) (xs : NativeLower.Code) := xs.map (Flow.redirect p.fn p.links p.fuel)
def Plan.finish (p : Plan) (xs : NativeLower.Code) :=
  match p.next with
  | none => p.map xs
  | some k => Flow.fallthrough p.fn k (p.map xs)

def StableEnd (p : Plan) (xs : NativeLower.Code) :=
  ∀ pre, p.finish (pre ++ xs) = p.map pre ++ p.finish xs

def Keeps (t u : FileRegs) := ∀ g, g ≠ Gpr.r10 → g ≠ Gpr.r11 → u.get g = t.get g
theorem Keeps.refl (t) : Keeps t t := fun _ _ _ => rfl
theorem Keeps.trans {z} (h : Keeps t u) (k : Keeps u z) : Keeps t z :=
  fun g a b => (k g a b).trans (h g a b)

inductive Changes (top : U64) : V → V → Prop
  | refl (v : V) : Changes top v v
  | push {v : V} (word : U64) (n : Nat) (size : n = 8 ∨ n = 16) :
      Changes top v (storeAt v (top - BitVec.ofNat 64 n) word)
  | trans {v y z : V} : Changes top v y → Changes top y z → Changes top v z

structure Room (c : Context) (top : U64) (v : V) : Prop where
  code : Code c.view c.base c.fp v
  apart : v.kernel.space.Apart
  enough : 16 ≤ top.toNat
  slot : ∀ n : Nat, n = 8 ∨ n = 16 → ∃ old, Slot c.fp v (top - BitVec.ofNat 64 n) old
  tables : ∀ off len ts, FlatSite.mk off len (.rel (.lea .r11) (.jmpTable ts)) ∈ c.fn.sites →
    ∃ base bs, c.layout.tables.lookup off = some base ∧ tableBytes c.view c.fn base ts = some bs ∧
      (c.base+base) % 4 = 0 ∧ c.base+base+bs.length < 2^47 ∧
      PointsTo v.kernel.space c.fp v.mem .read (c.base+base) bs

structure Layout (c : Context) (p : Plan) (j : Nat) : Prop where
  owner : p.fn = c.fn.native.id
  pad : ∀ d off, p.next = some d → Target c d off →
    ∃ n, Slice c.text c.fn.sites j (Flat.pad n) ∧ off = j+n

variable {p : Plan} {xs ys : NativeLower.Code} {id y z : Nat} {cc : CondCode}

def Label (c : Context) (p : Plan) (id : Nat) := ∃ off, Target c (p.dest id) off

def Reaches (c : Context) (p : Plan) (xs : NativeLower.Code) (t : FileRegs)
    (f : Flags) (id : Nat) : Prop :=
  ∀ ⦃i j : Nat⦄ ⦃v : V⦄ ⦃Q : Post⦄, Layout c p j → AtCode c i j (p.finish xs) →
    (∀ y, Changes (t.get .rsp) v y → Room c (t.get .rsp) y) →
    (∀ off u f' y, Target c (p.dest id) off → Keeps t u → Changes (t.get .rsp) v y →
      c.wp Q ⟨u,c.pcAt off,f'⟩ y) → c.wp Q ⟨t,c.pcAt i,f⟩ v

theorem fall {d off} (l : Layout c p j) (next : p.next = some d)
    (target : Target c d off) (code : Code c.view c.base c.fp v)
    (k : c.wp Q ⟨t,c.pcAt off,f⟩ v) : c.wp Q ⟨t,c.pcAt j,f⟩ v := by
  obtain ⟨_,pad,rfl⟩ := l.pad _ _ next target
  exact pad_block pad code rfl k

theorem go (label : Label c p id) :
    Reaches c p [.x (.jmp (p.fn,id))] t f id := by
  intro i j v Q l span room k
  obtain ⟨off,d⟩ := label
  have code := (room v (.refl _)).code
  specialize k off t f v d (.refl _) (.refl _)
  simp only [Plan.finish,Plan.map,List.map_cons,List.map_nil,Flow.jump_to] at span
  cases h : p.next with
  | none =>
    rw [h] at span
    change AtCode c i j [.x (.jmp (p.fn,p.dest id))] at span
    rw [l.owner] at span
    exact jump_block span code rfl d k
  | some b =>
    have localEdge : Flow.localJump p.fn (.x (.jmp (p.fn,Flow.follow p.links p.fuel id))) =
        some (Flow.follow p.links p.fuel id) := by
      change (if p.fn == p.fn then some _ else none) = _
      simp
    simp only [h,Flow.fall_eq,localEdge,List.getLast?_singleton,Option.bind_eq_bind,
      Option.bind_some] at span
    by_cases eq : p.dest id = b
    · subst b
      simp [Plan.dest] at span
      rw [← span.empty]
      exact fall l h d code k
    · change Flow.follow p.links p.fuel id ≠ b at eq
      simp [eq] at span
      rw [l.owner] at span
      exact jump_block span code rfl d k

def pair (p : Plan) (cc : CondCode) (y z : Nat) : NativeLower.Code :=
  [.x (.jcc cc (p.fn,y)),.x (.jmp (p.fn,z))]

theorem pair_stable (p cc y z) : StableEnd p (pair p cc y z) := by
  intro pre
  simp only [Plan.finish,Plan.map,List.map_append,pair,List.map_cons,List.map_nil,
    Flow.jump_to,Flow.branch_to]
  cases p.next with
  | none => rfl
  | some b =>
    dsimp only
    rw [Flow.fall_branch, show Flow.fallthrough p.fn b
      [NativeInstr.x (.jcc cc (p.fn,Flow.follow p.links p.fuel y)),.x (.jmp (p.fn,Flow.follow p.links p.fuel z))] =
      _ from Flow.fall_branch p.fn b (Flow.follow p.links p.fuel y) (Flow.follow p.links p.fuel z) [] cc]
    split <;> first | rfl | split <;> rfl

theorem pair_block (yes : Label c p y) (no : Label c p z) :
    Reaches c p (pair p cc y z) t f (if (cond cc).holds f then y else z) := by
  intro i j v Q l span room k
  obtain ⟨a,da⟩ := yes
  obtain ⟨b,db⟩ := no
  have code := (room v (.refl _)).code
  have left (h : (cond cc).holds f ≠ false) : c.wp Q ⟨t,c.pcAt a,f⟩ v := by
    rw [ite_eq_left (by simpa using h)] at k
    exact k _ _ _ _ da (.refl _) (.refl _)
  have right (h : (cond cc).holds f = false) : c.wp Q ⟨t,c.pcAt b,f⟩ v := by
    rw [h] at k
    exact k _ _ _ _ db (.refl _) (.refl _)
  have normal (h : AtCode c i j (pair p cc (p.dest y) (p.dest z))) : c.wp Q ⟨t,c.pcAt i,f⟩ v := by
    unfold pair at h
    rw [l.owner] at h
    obtain ⟨_,br,jmp⟩ := cut (xs := [.x (.jcc cc (c.fn.native.id,p.dest y))])
      (ys := [.x (.jmp (c.fn.native.id,p.dest z))]) h
    apply branch_block (inv := false) (cc := cc) br code rfl da rfl
    change c.wp Q ⟨t,c.pcAt (if (cond cc).holds f = false then _ else _),f⟩ v
    split
    · exact jump_block jmp code rfl db (right (by assumption))
    · exact left (by assumption)
  simp only [Plan.finish,Plan.map,pair,List.map_cons,List.map_nil,Flow.jump_to,Flow.branch_to] at span
  cases h : p.next with
  | none => rw [h] at span; exact normal span
  | some d =>
    rw [h] at span
    change AtCode c i j (Flow.fallthrough p.fn d
      ([] ++ [NativeInstr.x (.jcc cc (p.fn,p.dest y)),.x (.jmp (p.fn,p.dest z))])) at span
    rw [Flow.fall_branch] at span
    split at span
    · rename_i eq
      subst d
      rw [l.owner] at span
      apply branch_block (inv := false) (cc := cc) span code rfl da rfl
      split
      · exact fall l h db code (right (by assumption))
      · exact left (by assumption)
    · split at span
      · rename_i eq
        subst d
        rw [l.owner] at span
        apply branch_block (inv := true) (cc := cc) span code rfl db rfl
        split
        · exact fall l h da code (left (by simp_all))
        · exact right (by simp_all)
      · exact normal span

theorem StableEnd.append (h : StableEnd p ys) (xs) : StableEnd p (xs ++ ys) := by
  intro pre
  rw [← List.append_assoc,h,h xs]
  simp [Plan.map]

def Produces (p : Plan) (xs : NativeLower.Code) (t : FileRegs) (P : Flags → Prop) : Prop :=
  ∀ ⦃c : Context⦄ ⦃i j : Nat⦄ ⦃v : V⦄ ⦃Q : Post⦄ ⦃f : Flags⦄, AtCode c i j (p.map xs) →
    (∀ y, Changes (t.get .rsp) v y → Room c (t.get .rsp) y) →
    (∀ u f' y, P f' → Keeps t u → Changes (t.get .rsp) v y →
      c.wp Q ⟨u,c.pcAt j,f'⟩ y) → c.wp Q ⟨t,c.pcAt i,f⟩ v

variable {P : Flags → Prop}

theorem produces_run (run : ∀ f, Run (native (p.map xs)) t u f P)
    (keep : Keeps t u) : Produces p xs t P :=
  fun _ _ _ v _ f span room k => run f span (room v (.refl _)).code fun f' h =>
    k u f' v h keep (.refl _)

theorem prepend (stable : StableEnd p ys) (run : Produces p xs t P)
    (tail : ∀ u f', P f' → Keeps t u → Reaches c p ys u f' id) :
    Reaches c p (xs ++ ys) t f id := by
  intro i j v Q l span room k
  rw [stable] at span
  obtain ⟨_,pre,post⟩ := cut span
  refine run pre room fun u f' y h keep mem => tail u f' h keep l post ?_ ?_
  · rw [keep .rsp (by decide) (by decide)]
    exact fun z m => room z (.trans mem m)
  · intro off z flags w d same m
    rw [keep .rsp (by decide) (by decide)] at m
    exact k _ _ _ _ d (keep.trans same) (.trans mem m)

theorem early (stable : StableEnd p ys) (hit : Label c p y)
    (take : (cond cc).holds f = true → id = y)
    (skip : (cond cc).holds f = false → Reaches c p ys t f id) :
    Reaches c p ([.x (.jcc cc (p.fn,y))] ++ ys) t f id := by
  intro i j v Q l span room k
  rw [stable] at span
  obtain ⟨_,br,post⟩ := cut span
  obtain ⟨off,d⟩ := hit
  simp only [Plan.map,List.map_cons,List.map_nil,Flow.branch_to,l.owner] at br
  apply branch_block (inv := false) (cc := cc) br (room _ (.refl _)).code rfl d rfl
  change c.wp Q ⟨t,c.pcAt (if (cond cc).holds f = false then _ else _),f⟩ v
  split
  · exact skip (by assumption) l post room k
  · rw [take (by simpa using ‹(cond cc).holds f ≠ false›)] at k
    exact k _ _ _ _ d (.refl _) (.refl _)

theorem binary {test : Bool} (run : Produces p xs t (fun f => (cond cc).holds f = !test))
    (yes : Label c p y) (no : Label c p z) :
    Reaches c p (xs ++ pair p cc z y) t f (if test then y else z) := by
  apply prepend (pair_stable p cc z y) run
  intro u f' h _
  have same := pair_block (cc := cc) (t := u) (f := f') no yes
  rw [h] at same
  cases test <;> exact same

theorem Produces.imp {R : Flags → Prop} (run : Produces p xs t P) (h : ∀ f, P f → R f) :
    Produces p xs t R := by
  intro c i j v Q f s room k
  exact run s room fun u g y pr => k u g y (h _ pr)

end Ctrl
end LambekX86Proof.Flat
