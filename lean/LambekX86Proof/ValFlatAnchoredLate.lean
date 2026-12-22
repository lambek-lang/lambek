import LambekX86Proof.ValFlatAnchoredCommands
import LambekX86Proof.ValFlatAnchoredLineMemory

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp w : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {b : IntRegs} {u : V}
  {Q : Post} {src : X86Reg} {rs : RegEnv}

structure Recipe (c : Ctx) (core : MSSACore) (x : Nat) (w : U64) : Prop where
  data : ∃ q, c.h[x]?.join = some (.remat q) ∧ immutableRemat q = true ∧
    (recipe core q).map UInt64.toBitVec = some w

theorem Recipe.linear (val : Recipe c core x w)
    (lower : reloadCode c x (.x86Gpr src) = .ok out) : Listing.Linear out := by
  obtain ⟨q,h,imm,_⟩ := val.data
  rw [reloadCode,h] at lower
  cases q <;> try contradiction
  · cases lower; exact Listing.Linear.literal ..
  · cases lower; rfl
  exact Listing.Linear.addr lower

theorem Recipe.store (val : Recipe c core x w) (arch : c.arch = .x86_64)
    (lower : toMem c x .sp n .gpr = .ok out) :
    ∃ pre, reloadCode c x (.x86Gpr .r11) = .ok pre ∧
      out = pre ++ Mem.writeSlot .r11 .sp n := by
  obtain ⟨q,h,imm,_⟩ := val.data
  exact (Mem.toMemCode arch h (.inr (.inr ⟨_,rfl,imm⟩)) lower).resolve_left
    (by rintro ⟨_,e,_⟩; cases e)

theorem Delayed.linear (late : Delayed c x d out) (normal : Normal low stop d)
    (val : Recipe c core x w) (arch : c.arch = .x86_64) : Listing.Linear out := by
  cases late with
  | reg lower =>
    obtain ⟨_,rfl,_⟩ := normal
    exact val.linear lower
  | mem lower =>
    obtain ⟨_,reload,rfl⟩ := val.store arch lower
    exact (val.linear reload).append rfl

theorem Recipe.load (val : Recipe c core x w)
    (room : Space r state a v sp cursor low limit)
    (syms : Mem.Symbols view l f r.base core)
    (bounds : Spill.Bounds c.f c.fr start low limit)
    (hi : sp.toNat+c.fr.spec.bytes ≤ 2^47)
    (lower : reloadCode c x (.x86Gpr src) = .ok out)
    (span : AtCode (r.context f mem) i j out)
    (ip : a.rip = pc view r.base i)
    (finish : ∀ flags, r.block Q {a.set (reg src) w with rip := pc view r.base j,flags} v) :
    r.block Q a v := by
  obtain ⟨q,h,imm,read⟩ := val.data
  have slots := Spill.addresses (a := a) bounds (by rw [room.fixed]; exact hi)
    (by rw [room.fixed]; exact room.aligned)
  exact (LinuxBlock.ofBlock (Spill.reloadOne r.ready room.code ip h
    (y := w) read (fun _ eq => by cases eq; exact imm) syms slots lower
      (Ctrl.window span) (Q := r.block Q) (fun flags => .done (finish flags)))).seq
        fun _ _ h => h

theorem newReg {g : X86Reg} {h : Mem.Cell} {pc' : U64} {flags : _root_.X86.Flags}
    (read : Mem.Contains fp sp a v z h) (ne : Mem.Distinct h (.cpu g)) :
    Mem.Contains fp sp {a.set (reg g) w with rip := pc',flags} v z h := by
  have kept := read.set (r := g) (y := w) (pc' := pc') ne
  cases h <;> exact kept

theorem Delayed.execute (late : Delayed c x d out) (normal : Normal low stop d)
    (val : Recipe c core x w) (arch : c.arch = .x86_64)
    (path : Reached view l m r.base state) (room : Space r state a v sp cursor low limit)
    (syms : Mem.Symbols view l f r.base core)
    (bounds : Spill.Bounds c.f c.fr start low limit)
    (range : Range low stop c.fr.stage limit)
    (hi : sp.toNat+c.fr.spec.bytes ≤ 2^47)
    (span : AtCode (r.context f mem) i j out)
    (ip : a.rip = pc view r.base i)
    (finish : ∀ b y, b.rip = pc view r.base j → b.gpr.get .rsp = sp →
      b.gpr.get .rbp = a.gpr.get .rbp →
      Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      Mem.Contains r.fp sp b y w (cell c.fr.stage d) →
      (∀ s, Normal low stop s → s ≠ d → ∀ z, Mem.Contains r.fp sp a v z (cell c.fr.stage s) →
        Mem.Contains r.fp sp b y z (cell c.fr.stage s)) → r.block Q b y) : r.block Q a v := by
  cases late with
  | reg lower =>
    obtain ⟨g,rfl,good,ne⟩ := (show Hint.Allowed _ from normal)
    refine val.load room syms bounds hi lower span ip fun flags =>
      finish _ _ rfl ?_ ?_ .refl (Table.get_set_self ..) ?_
    · exact (Alu.read_other (x := .rsp) (Ne.symm good.1) _ _).trans room.fixed
    · exact Alu.read_other (x := .rbp) (Ne.symm ne) _ _
    intro s h diff z read
    exact newReg read (h.clear normal diff (.cpu .r11)).1
  | @mem n _ lower =>
    obtain ⟨_,reload,rfl⟩ := val.store arch lower
    obtain ⟨mid,hd,tl⟩ := cut span
    refine val.load room syms bounds hi reload hd ip ?_
    intro flags
    let p := {a.set .r11 w with rip := pc view r.base mid,flags}
    have fixed : p.gpr.get .rsp = sp :=
      (Alu.read_other (x := .rsp) (d := .r11) (by decide) _ _).trans room.fixed
    have rbp : p.gpr.get .rbp = a.gpr.get .rbp :=
      Alu.read_other (x := .rbp) (d := .r11) (by decide) _ _
    refine (room.next fixed .refl).write (s := .r11) (n := n) path (normal.place range) tl rfl ?_
    intro y stores held keep
    erw [show p.gpr.get .r11 = w from Table.get_set_self ..] at held
    refine finish _ _ rfl fixed rbp stores held ?_
    intro s h diff z read
    have cl := h.clear (stage := c.fr.stage) normal diff (.stack 0)
    exact keep _ _ (h.place range).1 cl.1 (newReg (g := .r11) read (cl.2 0 n rfl rfl))

end LambekX86Proof.Flat.Stitch.Copy
