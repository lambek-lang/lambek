import LambekX86Proof.ValFlatTemplatesMemParallel
import LambekX86Proof.ValFlatTemplatesMemAbi

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {ps : MPorts} {sp : U64} {size : Nat}

def BeforeHomes (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (P : Post) (c : NativeLower.Ctx) (sp : U64) (size : Nat)
    (ms : List NativeLower.HomeMove) (after : NativeLower.Code) : Post :=
  fun a v => Arena view base fp sp size a v ∧
    ∃ pre post ρ, Route size c.fr.stage (captureStart c ms)
      (Copies.schedule .temp (homePairs ms).length (homePairs ms))
      (NativeLower.scheduleHomes ms) pre post ∧
    ((pairs ms).map Prod.snd).Nodup ∧ NativeLower.HomeSlot.temp ∉ (pairs ms).map Prod.snd ∧
    Represents fp sp a v ρ pre ∧
    ∀ b y σ, Arena view base fp sp size b y → Represents fp sp b y σ post →
      Copies.Correct .temp (pairs ms) ρ σ → copyWP view l f base fp P after b y

def EdgeWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (P : Post) (c : NativeLower.Ctx) (sp : U64) (size : Nat)
    (a : IntRegs) (v : V) (vs : List Nat) (slots : List CallSlot) :=
  ∀ pre ms after save, edgePlan c vs slots = .ok (pre,ms,after) →
    NativeLower.concat pre (capture c ms) = .ok save →
    copyWP view l f base fp (BeforeHomes view l f base fp P c sp size ms after) save a v

def destinations (c : NativeLower.Ctx) (ps : MPorts) : NativeLower.Result (List CallSlot) :=
  ps.mapM fun (x,cl) => do
    match c.h[x]?.join with
    | some (.reg r) => return CallSlot.reg r cl
    | some (.spill k ..) => return CallSlot.mem (← c.spill k) cl
    | _ => throw "invalid edge destination"

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
    (arch : c.arch = .x86_64)
    (win : Window view p l f i j xs)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y)
include ready code apart rip arch win k

theorem sendEdge (lower : NativeLower.sendEdge c vs slots = .ok xs)
    (pre : EdgeWP view l f base fp P c sp size a v vs slots) :
    Block h.config fp W goal Q a v := by
  obtain ⟨caps,ms,after,save,mid,plan,first,middle,rfl⟩ := edgeParts lower
  obtain ⟨_,init,last⟩ := win.split
  obtain ⟨pos,start,moves⟩ := init.split
  refine copyBlock ready code apart rip start (pre _ _ _ _ plan first) fun t y _ _ before => ?_
  obtain ⟨ar,pre,post,ρ,route,unique,fresh,values,done⟩ := before
  have room : Arena view base fp sp size {t with rip := pc view base pos} y :=
    {ar with fixed := ar.fixed}
  have input : Represents fp sp {t with rip := pc view base pos} y ρ pre := by
    intro h u hit
    have old := values h u hit
    cases u <;> exact old
  exact scheduleHomes ready room rfl arch route (pairsNodup unique) (fun hit => fresh (pairsSubset hit)) input middle moves
    fun b z σ back ok image correct =>
      copyBlock ready ok.text ok.apart back last (done b z σ ok image (parallel unique fresh correct)) k

theorem sendOverlap (lower : NativeLower.sendValues c vs slots .sp true = .ok xs)
    (pre : EdgeWP view l f base fp P c sp size a v vs slots) :
    Block h.config fp W goal Q a v := by
  have hit : NativeLower.sendEdge c vs slots = .ok xs := by
    rw [NativeLower.sendValues,ite_eq_left rfl] at lower
    exact lower
  exact sendEdge ready code apart rip arch win k hit pre

theorem edgeMoves (lower : NativeLower.edgeMoves c vs ps = .ok xs)
    (pre : ∀ slots, destinations c ps = .ok slots →
      EdgeWP view l f base fp P c sp size a v vs slots) :
    Block h.config fp W goal Q a v := by
  rw [NativeLower.edgeMoves] at lower
  obtain ⟨slots,hit,more⟩ := bindOk lower
  exact sendOverlap ready code apart rip arch win k more (pre slots hit)

end LambekX86Proof.Flat.Mem
