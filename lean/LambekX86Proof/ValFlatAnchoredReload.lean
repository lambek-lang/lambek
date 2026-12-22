import LambekX86Proof.ValFlatAnchoredSpill
import LambekX86Proof.ValFlatTemplatesMemReload

/-! Adapt Mem.reloadList to pending frames. Only live spill sources
require PointsTo. Other colours may not have been written yet. -/
namespace LambekX86Proof.Flat.Stitch.Spill
open LambekBackend RegAlloc Mem
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {s : MSSACore} {c : NativeLower.Ctx} {r b : X86Reg} {x : MVReg}
    {xs : NativeLower.Code} {y : U64} {off : Nat} {loc : AllocLoc}

def Addresses (a : IntRegs) (fr : NativeLower.Frame) :=
  ∀ k off : Nat, fr.spills[k]? = some off →
    (plus a .rsp off).toNat = (a.gpr.get .rsp).toNat + off ∧ Legal .u64 (plus a .rsp off)

theorem addresses {fr : NativeLower.Frame} {fn : MSSAFunc} {start low stop : Nat}
    (bounds : Bounds fn fr start low stop)
    (room : (a.gpr.get .rsp).toNat + fr.spec.bytes ≤ 2^47)
    (pad : (a.gpr.get .rsp).toNat % 8 = 0) : Addresses a fr := by
  intro k off hit
  obtain ⟨al,fit⟩ := bounds.word hit
  have eq : (plus a .rsp off).toNat = (a.gpr.get .rsp).toNat + off := by
    rw [plus,Bits.toNat,Bits.ofInt,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((a.gpr.get .rsp).toNat + off%2^64)%2^64 = _
    omega
  refine ⟨eq,?_,?_⟩
  · rw [eq]; omega
  rw [eq]; change _ % 8 = 0; omega

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem reloadOne (home : c.h[x]?.join = some loc)
    (source : HomeRel fp v a s c.fr (a.gpr.get .rsp).toNat y loc)
    (imm : ∀ q, loc = .remat q → immutableRemat q = true)
    (syms : Symbols view l f base s) (slots : Addresses a c.fr)
    (lower : NativeLower.reloadCode c x (.x86Gpr r) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ flags, Block h.config fp W goal Q
      {a.set (reg r) y with rip := pc view base j,flags} v) : Block h.config fp W goal Q a v := by
  rw [NativeLower.reloadCode,home] at lower
  cases loc with
  | reg src =>
    cases src <;> try contradiction
    rename_i b
    change a.gpr.get (reg b) = y at source
    subst y
    exact mov ready code rip lower win (k _)
  | spill slot bank w =>
    cases bank <;> try contradiction
    obtain ⟨off,hit,held⟩ := source
    obtain ⟨eq,room⟩ := slots _ _ hit
    have find : c.spill slot = .ok off := by rw [NativeLower.Ctx.spill,hit]; rfl
    simp only [find,bindPure,pure] at lower
    cases lower
    exact loadWord ready code rip (r := r) (b := .rsp) (off := off) win
      room (y := y) (by rw [eq]; exact held) (k _)
  | remat q =>
    have valid := imm q rfl
    cases q with
    | imm z =>
      cases lower
      change some z.toBitVec = some y at source
      cases source
      apply literal ready code rip win
      rw [show Bits.ofNat 64 z.toNat = z.toBitVec from (BitVec.ofNat_toNat 64 z.toBitVec).trans (BitVec.setWidth_eq _)]
      exact k
    | fnAddr id =>
      obtain ⟨_,hit,rfl⟩ := syms (.fnAddr id) y source (.func id) (.inl ⟨_,rfl,rfl⟩)
      cases lower
      exact leaRip ready code rip win (r := r) rfl (hit i) (k _)
    | staticAddr id d =>
      obtain ⟨_,hit,rfl⟩ := syms (.staticAddr id d) y source (.static id d) (.inr ⟨_,_,rfl,rfl⟩)
      cases lower
      exact leaRip ready code rip win (r := r) rfl (hit i) (k _)
    | _ => contradiction

theorem loadHints {hs : Hints} (syms : Symbols view l f base s)
    (slots : Addresses a c.fr) (inputs : Inputs fp v a s c hs)
    (nd : (hs.map Prod.snd).Nodup)
    (lower : NativeLower.concat hs (fun (x,r) => NativeLower.reloadCode c x r) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Loaded s hs a t → Block h.config fp W goal Q t v) :
    Block h.config fp W goal Q a v := by
  induction hs generalizing i a xs with
  | nil =>
    cases lower
    exact k a (win.empty ▸ rip) ⟨by simp,fun _ _ => rfl⟩
  | cons m hs ih =>
    obtain ⟨x,dst⟩ := m
    obtain ⟨r,y,loc,rfl,ne,val,home,imm,_,source⟩ := inputs x dst (.head _)
    obtain ⟨left,right,first,rest,rfl⟩ := concatCons lower
    obtain ⟨mid,hd,tl⟩ := win.split
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    refine reloadOne ready code rip home source imm syms slots first hd fun flags => ?_
    let b := {a.set (reg r) y.toBitVec with rip := pc view base mid,flags}
    have sp : b.gpr.get .rsp = a.gpr.get .rsp :=
      (Table.get_set' ..).trans (ite_eq_right (Ne.symm ne))
    have same : Addresses b c.fr := by
      intro id off hit
      have ep : plus b .rsp off = plus a .rsp off := congrArg (· + _) sp
      rw [ep,sp]; exact slots id off hit
    have more : Inputs fp v b s c hs := by
      intro u d hit
      obtain ⟨z,w,l,hr,hz,read,get,imm,nr,ok⟩ := inputs u d (.tail _ hit)
      refine ⟨z,w,l,hr,hz,read,get,imm,nr,?_⟩
      rw [sp]
      cases l with
      | reg g => exact False.elim (nr g rfl)
      | spill _ bank _ => cases bank <;> exact ok
      | remat => exact ok
    apply ih rfl same more nd rest tl
    intro t next post
    refine k t next ⟨?_,?_⟩
    · intro u z hit
      rcases List.mem_cons.mp hit with eq|tail
      · cases eq
        refine ⟨_,val,(post.2 _ ?_).trans (Table.get_set_self ..)⟩
        intro x' r' mem eq
        have := toX86Gpr_injective eq
        subst r'
        exact fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
      exact post.1 _ _ tail
    · intro g absent
      exact (post.2 g (fun x z hit => absent x z (.tail _ hit))).trans
        ((Table.get_set' ..).trans (ite_eq_right (absent x r (.head _))))

theorem reloads (syms : Symbols view l f base s) (slots : Addresses a c.fr)
    (inputs : Inputs fp v a s c c.ins) (nd : (c.ins.map Prod.snd).Nodup)
    (lower : NativeLower.reloads c = .ok xs) (win : Window view p l f i j xs)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Loaded s c.ins a t →
      Block h.config fp W goal Q t v) : Block h.config fp W goal Q a v :=
  loadHints ready code rip syms slots inputs nd lower win k

end LambekX86Proof.Flat.Stitch.Spill
