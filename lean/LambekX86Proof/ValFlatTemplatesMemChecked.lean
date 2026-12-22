import LambekX86Proof.ValFlatTemplatesMemEdge
import LambekX86Proof.ValFlatTemplatesMemRoute

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

open NativeLower (HomeMove HomeSlot)
variable {sp : U64} {size : Nat} {pre post : Sites} {ms : List HomeMove}
  {c : NativeLower.Ctx} {after : NativeLower.Code} {P : Post} {ρ : Values}

theorem checkedHomes
    (ar : Arena view base fp sp size a v)
    (ok : checkHomes size c ms post = some pre)
    (unique : ((pairs ms).map Prod.snd).Nodup)
    (fresh : .temp ∉ (pairs ms).map Prod.snd)
    (initial : Represents fp sp a v ρ (known pre))
    (finish : ∀ b y, Arena view base fp sp size b y →
      (∀ m ∈ ms, ∀ u, (m.2.1,u) ∈ post → Contains fp sp b y (ρ m.1) u) →
      (∀ h u, (h,u) ∈ post → h ≠ .temp → h ∉ (pairs ms).map Prod.snd →
        Contains fp sp b y (ρ h) u) →
      copyWP view l f base fp P after b y) :
    BeforeHomes view l f base fp P c sp size ms after a v := by
  refine ⟨ar,known pre,known post,ρ,checkHomes_sound ok,unique,fresh,initial,?_⟩
  intro b y σ room image correct
  refine finish b y room ?_ ?_
  · intro m hit u observe
    have assigned : σ m.2.1 = ρ m.1 := correct.1 (m.1,m.2.1) (List.mem_map.mpr ⟨m,hit,rfl⟩)
    rw [← assigned]
    exact image _ _ observe
  intro h u observe ne skip
  rw [← correct.2 h ne skip]
  exact image _ _ observe

/-- A spill swap saves one word at the stage offset, leaving R11
available for all three transfers. -/
theorem spillSwap :
    let ms : List HomeMove := [(.mem 0,.mem 8,.gpr),(.mem 8,.mem 0,.gpr)]
    let code := NativeLower.scheduleHomes ms
    let captures := 16 + NativeLower.cycleBytes .w64 code
    captures = 24 ∧
    (verifyRoute 24 16 captures [(.mem 0,.stack 0),(.mem 8,.stack 8)]
      (Copies.schedule .temp (homePairs ms).length (homePairs ms)) code).isSome = true :=
  ⟨rfl,rfl⟩

/-- A mixed ring and a simultaneous register swap exercise both kinds
of temporary in one schedule. -/
theorem mixedCycles :
    let r := fun r => HomeSlot.reg (.x86Gpr r)
    let ms : List HomeMove := [(r .rax,r .rcx,.gpr),(r .rcx,r .rax,.gpr),
      (.mem 8,r .r8,.gpr),(r .r8,.mem 0,.gpr),(.mem 0,.mem 8,.gpr)]
    let code := NativeLower.scheduleHomes ms
    let captures := 16 + NativeLower.cycleBytes .w64 code
    captures = 24 ∧
    (verifyRoute 24 16 captures [(r .rax,.cpu .rax),(r .rcx,.cpu .rcx),
        (r .r8,.cpu .r8),(.mem 0,.stack 0),(.mem 8,.stack 8)]
      (Copies.schedule .temp (homePairs ms).length (homePairs ms)) code).isSome = true :=
  ⟨rfl,rfl⟩

end LambekX86Proof.Flat.Mem
