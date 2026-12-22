import LambekX86Proof.ValFlatAnchoredParallel
import LambekX86Proof.ValFlatAnchoredDrain

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor lo hi base n x : Nat}
  {a b : IntRegs} {v y : V} {src : X86Reg} {word : U64} {Q : Post}
  {c : NativeLower.Ctx} {addr : NativeLower.Base} {code : NativeLower.Code}
  {fp : Footprint} {first top : Nat}
variable {h : RawHeap} {vals : List RawVal} {ws : List U64} {s : CallSlot} {w : U64}
  {core : MSSACore} {start low stop : Nat} {d : X86Reg} {z : V} {u : IntRegs}
variable {pre post mid : NativeLower.Code} {ms : Mem.Moves}
  {p q : X86Reg} {j' : Nat}


theorem free {q : X86Reg} (ok : Hint.Allowed (.x86Gpr q)) : Alu.Usable q ∧ q ≠ .rbp := by
  obtain ⟨_,eq,rest⟩ := ok
  cases eq
  exact rest

theorem different {g : X86Reg}
    (ok : Apart (.reg (.x86Gpr g) .gpr) (.reg (.x86Gpr q) .gpr)) : g ≠ q := by
  intro eq
  cases eq
  exact ok.elim (fun h => h rfl) (fun h => h rfl)

abbrev dest (e : NativeReg × NativeReg × SimdWidth) := e.2.1

theorem Scatter.destinations (plan : Scatter r f a v lo hi base ss ws pre ms post)
    (apart : ss.Pairwise Apart) :
    (ms.map dest).Nodup ∧ ∀ g ∈ ms.map dest, .reg g .gpr ∈ ss ∧ Hint.Allowed g := by
  induction plan with
  | nil => exact ⟨.nil,fun _ h => nomatch h⟩
  | early _ _ _ ih | late _ _ _ ih =>
    obtain ⟨nd,all⟩ := ih (List.pairwise_cons.mp apart).2
    exact ⟨nd,fun _ hit => ⟨.tail _ (all _ hit).1,(all _ hit).2⟩⟩
  | @perm p q w ss ws pre ms post safe read valid tail ih =>
    obtain ⟨miss,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨nd,all⟩ := ih rest
    rw [List.map_append,List.map_singleton]
    refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_⟩
    · rintro g hit u mem rfl
      have eq : g = .x86Gpr q := List.mem_singleton.mp mem
      subst g
      exact different (miss _ (all _ hit).1) rfl
    intro g hit
    rcases List.mem_append.mp hit with left|right
    · exact ⟨.tail _ (all _ left).1,(all _ left).2⟩
    rw [List.mem_singleton.mp right]
    exact ⟨.head _,valid⟩

def Moved (a b : IntRegs) (ms : Mem.Moves) :=
  ∀ p q, (.x86Gpr p,.x86Gpr q,.v128) ∈ ms → b.gpr.get (reg q) = a.gpr.get (reg p)

def Outside (a b : IntRegs) (ss : List CallSlot) :=
  ∀ g, g ≠ .r11 → .reg (.x86Gpr g) .gpr ∉ ss → b.gpr.get (reg g) = a.gpr.get (reg g)

theorem Scatter.permute (plan : Scatter r f a v lo hi base ss ws pre ms post)
    (apart : ss.Pairwise Apart) (same : Still a b)
    (lower : NativeLower.shuffle .x86_64 n ms = .ok mid)
    (text : Code view r.base r.fp y)
    (span : AtCode (r.context f mem) i j mid) (ip : b.rip = pc view r.base i)
    (k : ∀ u, u.rip = pc view r.base j → Moved a u ms → Stable a u →
      Outside a u ss → r.block Q u y) : r.block Q b y := by
  obtain ⟨nd,all⟩ := plan.destinations apart
  have sub : ((Mem.edges ms).map Prod.snd).Sublist (ms.map dest) := by
    unfold Mem.edges
    rw [List.map_map]
    exact (List.filter_sublist ..).map dest
  have fresh : NativeReg.x86Gpr .r11 ∉ (Mem.edges ms).map Prod.snd :=
    fun h => (free (all _ (sub.subset h)).2).1.2.2 rfl
  refine (LinuxBlock.ofBlock (Mem.shuffle r.ready text ip plan.linear.2.1
    (nd.sublist sub) fresh lower (Ctrl.window span) (Q := r.block Q) ?_)).seq fun _ _ h => h
  intro t rip moved keep
  have read (g) (hg : g ≠ .r11) (skip : NativeReg.x86Gpr g ∉ (Mem.edges ms).map Prod.snd) :
      t.gpr.get (reg g) = a.gpr.get (reg g) :=
    (keep g hg skip).trans (same _ (mt (Alu.reg_inj (y := .r11)).mp hg))
  refine .done (k t rip ?_ ⟨read .rsp (by decide) ?_, read .rbp (by decide) ?_⟩
    (fun g hg miss => read g hg (fun hit => miss (all _ (sub.subset hit)).1)))
  · intro p q hit
    by_cases eq : p = q
    · subst p
      refine read q (free (all _ (List.mem_map_of_mem (f := dest) hit)).2).1.2.2 ?_
      intro h
      rw [Mem.edges,List.map_map] at h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      obtain ⟨mem,changed⟩ := List.mem_filter.mp he
      cases Copy.sameOfNodup nd mem hit eq
      simp at changed
    have edge : (NativeReg.x86Gpr p,NativeReg.x86Gpr q) ∈ Mem.edges ms := by
      apply List.mem_map.mpr
      exact ⟨_,List.mem_filter.mpr ⟨hit,by simp [eq,NativeReg.bank]⟩,rfl⟩
    have src : p ≠ .r11 := by
      clear edge moved read keep fresh sub nd all apart lower k
      induction plan with
      | nil => contradiction
      | early _ _ _ ih | late _ _ _ ih => exact ih hit
      | perm safe _ _ _ ih =>
        rcases List.mem_append.mp hit with l|h
        · exact ih l
        cases List.mem_singleton.mp h
        exact safe
    exact (show t.gpr.get (reg q) = b.gpr.get (reg p) from moved _ edge).trans
      (same _ (mt (Alu.reg_inj (y := .r11)).mp src))
  · exact fun h => (free (all _ (sub.subset h)).2).1.1 rfl
  exact fun h => (free (all _ (sub.subset h)).2).2 rfl

end LambekX86Proof.Flat.Stitch.Abi
