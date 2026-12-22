import LambekX86Proof.ValFlatTemplatesMemEmit

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

open NativeLower (HomeSlot HomeMove)
variable {sp : U64} {size captures : Nat} {c : NativeLower.Ctx} {xs : NativeLower.Code}

abbrev Places := HomeSlot → Cell → Prop
abbrev Values := HomeSlot → U64

def Represents (fp : Footprint) (sp : U64) (a : IntRegs) (v : V)
    (ρ : Values) (atHome : Places) :=
  ∀ h u, atHome h u → Contains fp sp a v (ρ h) u

/-- Static obligations for reusing a physical temporary. A live logical
home other than the destination must survive both writes of a memory
copy. In particular R11 cannot carry a cycle through a memory copy. -/
inductive Route (size stage captures : Nat) :
    Copies.Moves HomeSlot → List HomeMove → Places → Places → Prop where
  | nil {pre} : Route size stage captures [] [] pre pre
  | cons {r t src dst s d todo ms} {pre mid post : Places}
      (read : physical stage captures src = some s)
      (write : physical stage captures dst = some d)
      (fs : Fits size s) (fd : Fits size d) (here : pre r s)
      (target : ∀ u, mid t u → u = d)
      (keep : ∀ h u, h ≠ t → mid h u → pre h u ∧ Fits size u ∧ Clear s d u)
      (rest : Route size stage captures todo ms mid post) :
      Route size stage captures ((r,t)::todo) ((src,dst,.gpr)::ms) pre post

def homePairs (ms : List HomeMove) : Copies.Moves HomeSlot :=
  let edges := ms.filter fun (s,d,_) => s != d
  let (mem,regs) := edges.partition fun (_,d,_) => match d with
    | .mem _ => true | _ => false
  (mem ++ regs).map fun (s,d,_) => (s,d)

def captureStart (c : NativeLower.Ctx) (ms : List HomeMove) :=
  c.fr.stage + NativeLower.cycleBytes c.arch.wordWidth (NativeLower.scheduleHomes ms)

variable {todo : Copies.Moves HomeSlot} {ms : List HomeMove} {pre post : Places} {ρ : Values}
variable (ready : ReadyHost e h .any launch W) (ar : Arena view base fp sp size a v)
    (rip : a.rip = pc view base i) (arch : c.arch = .x86_64)
include ready ar rip arch

theorem routeBlock (route : Route size c.fr.stage captures todo ms pre post)
    (initial : Represents fp sp a v ρ pre)
    (lower : NativeLower.concat ms (NativeLower.emitHome c captures) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ (b : IntRegs) (y : V), b.rip = pc view base j →
      Arena view base fp sp size b y → Represents fp sp b y (Copies.run todo ρ) post →
      Block h.config fp W goal Q b y) : Block h.config fp W goal Q a v := by
  induction route generalizing a v ρ i xs with
  | nil =>
    cases lower
    exact k a v (win.empty ▸ rip) ar initial
  | @cons r t src dst s d todo ms pre mid post rd wr fs fd here target keep rest ih =>
    obtain ⟨_,_,op,more,rfl⟩ := concatCons lower
    obtain ⟨_,head,tail⟩ := win.split
    refine emitHome ready ar rip arch rd wr fs fd (initial _ _ here) op head
      fun b y back room assigned preserved => ih room back (ρ := Copies.write r t ρ) ?_ more tail k
    intro h u hit
    unfold Copies.write
    by_cases same : h = t
    · subst h
      rw [target u hit,ite_eq_left rfl]
      exact assigned
    obtain ⟨before,fit,clear⟩ := keep h u same hit
    rw [ite_eq_right same]
    exact preserved u _ fit clear (initial _ _ before)

theorem scheduleHomes
    (route : Route size c.fr.stage (captureStart c ms)
      (Copies.schedule .temp (homePairs ms).length (homePairs ms))
      (NativeLower.scheduleHomes ms) pre post)
    (unique : ((homePairs ms).map Prod.snd).Nodup)
    (fresh : .temp ∉ (homePairs ms).map Prod.snd)
    (initial : Represents fp sp a v ρ pre)
    (lower : NativeLower.concat (NativeLower.scheduleHomes ms)
      (NativeLower.emitHome c (captureStart c ms)) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ (b : IntRegs) (y : V) (σ : Values), b.rip = pc view base j →
      Arena view base fp sp size b y → Represents fp sp b y σ post →
      Copies.Correct .temp (homePairs ms) ρ σ → Block h.config fp W goal Q b y) :
    Block h.config fp W goal Q a v :=
  routeBlock ready ar rip arch route initial lower win fun b y back room image =>
    k b y _ back room image (Copies.schedule_sound _ _ _ unique fresh)

end LambekX86Proof.Flat.Mem
