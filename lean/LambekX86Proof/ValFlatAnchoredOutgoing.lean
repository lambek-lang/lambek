import LambekX86Proof.ValFlatAnchoredDistribute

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

variable {xs ds : List Nat} {sp : Nat} {val : RawVal} {loc : AllocLoc}

structure Sending (r : Run view l m) (f : FlatFunc) (c : NativeLower.Ctx)
    (core : MSSACore) (a : IntRegs) (v : V) (lo hi sp : Nat) : Prop where
  ok : checkFlatX86 view m = true
  member : c.f ∈ m.funcs
  cfg : Copy.Setup c
  arch : c.arch = .x86_64
  syms : Mem.Symbols view l f r.base core
  rsp : (a.gpr.get .rsp).toNat = sp
  pad : sp%8 = 0
  high : sp+c.fr.spec.bytes ≤ 2^47
  spill : ∃ start low stop, Spill.Bounds c.f c.fr start low stop ∧
    (sp+stop ≤ lo ∨ hi ≤ sp+low)

inductive Source (r : Run view l m) (f : FlatFunc) (c : NativeLower.Ctx)
    (a : IntRegs) (v : V) (lo hi x : Nat) (w : U64) : Prop where
  | reg {g : X86Reg} (get : regAt c.h x = some (.x86Gpr g)) (safe : g ≠ .r11)
      (read : a.gpr.get (reg g) = w) : Source r f c a v lo hi x w
  | load (get : regAt c.h x = none) (direct : NativeLower.stages c.h x = false)
      (reload : ∀ g out, NativeLower.reloadCode c x (.x86Gpr g) = .ok out →
        Material r f a v lo hi g w out)
      (store : ∀ addr n out, NativeLower.toMem c x addr n .gpr = .ok out →
        ∃ pre, NativeLower.reloadCode c x (.x86Gpr .r11) = .ok pre ∧
          out = pre ++ Mem.writeSlot .r11 addr n) : Source r f c a v lo hi x w

theorem Sending.source (ctx : Sending r f c core a v lo hi sp)
    (hw : (homes c.f)[x]?.join = some loc) (read : HomeRel r.fp v a core c.fr sp w loc) :
    Source r f c a v lo hi x w := by
  obtain ⟨start,low,stop,bounds,sep⟩ := ctx.spill
  have hit : c.h[x]?.join = some loc := by rw [ctx.cfg.home,hw]
  cases loc with
  | reg g =>
    have get : regAt (homes c.f) x = some g := by rw [regAt,hw]
    obtain ⟨g,rfl,good,_⟩ := Hint.located ctx.ok ctx.member get
    exact .reg (ctx.cfg.home ▸ get) good.2.2 read
  | spill k bank width =>
    cases ctx.cfg.bank _ _ _ _ hit
    refine .load (by rw [regAt,hit]) (by rw [NativeLower.stages,hit]) ?_ ?_
    · intro g out lower
      obtain ⟨off,slot,held⟩ := read
      rw [NativeLower.reloadCode,hit] at lower
      obtain ⟨n,found,done⟩ := Mem.bindOk lower
      cases done
      cases Option.some.inj (slot.symm.trans (Copy.spill found))
      obtain ⟨left,pad,right⟩ := bounds.bank.word _ _ slot
      have := bounds.hi
      have := ctx.high
      have := ctx.pad
      exact .read (addr := .sp) (base := sp) (n := off) (.inl rfl) ⟨ctx.rsp⟩
        (by omega) (by omega) (by omega) held
    intro addr n out lower
    exact (Mem.toMemCode ctx.arch hit (.inr (.inl ⟨_,_,rfl⟩)) lower).resolve_left
      (by rintro ⟨_,e,_⟩; cases e)
  | remat q =>
    have imm := scalarHome ctx.ok ctx.member hw
    refine .load (by rw [regAt,hit]) (by simp [NativeLower.stages,hit,ctx.cfg.imm _ _ hit]) ?_ ?_
    · exact fun g out lower => .replay (c := c) (x := x) ⟨q,hit,imm,read⟩ ctx.syms bounds
        (by rw [ctx.rsp]; exact ctx.pad) (by rw [ctx.rsp]; exact ctx.high) lower
    intro addr n out lower
    exact (Mem.toMemCode ctx.arch hit (.inr (.inr ⟨_,rfl,imm⟩)) lower).resolve_left
      (by rintro ⟨_,e,_⟩; cases e)

end LambekX86Proof.Flat.Stitch.Abi
