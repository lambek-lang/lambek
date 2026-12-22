import LambekX86Proof.ValFlatTemplatesMemShuffle

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {s : MSSACore} {c : NativeLower.Ctx} {r b : X86Reg} {x : MVReg}
    {xs : NativeLower.Code} {y : U64} {off : Nat} {loc : AllocLoc}

def plus (a : IntRegs) (b : X86Reg) (off : Nat) :=
  a.gpr.get (reg b) + Bits.ofInt 64 (↑off)

def Spills (fp : Footprint) (v : V) (a : IntRegs) (fr : NativeLower.Frame) : Prop :=
  ∀ k off : Nat, fr.spills[k]? = some off →
    (plus a .rsp off).toNat = (a.gpr.get .rsp).toNat + off ∧
    ∃ old, Slot fp v (plus a .rsp off) old

theorem spillSlots {fn : MSSAFunc} {pt fr entry target}
    (frame : FrameRel p fp v s.heap fn pt fr s.stackSlots entry a target)
    (aligned : (a.gpr.get .rsp).toNat % 8 = 0) : Spills fp v a fr := by
  intro k off hit
  obtain ⟨al,sz⟩ := frame.spillSlots k off hit
  have bound : (a.gpr.get .rsp).toNat + off + 8 < 2^47 := by
    cases link : fr.link with
    | false => have := (frame.leaf link).1; omega
    | true =>
      obtain ⟨bp,_,_,_,_,stop⟩ := frame.linked link
      have := frame.ret.low
      omega
  have eq : (plus a .rsp off).toNat = (a.gpr.get .rsp).toNat + off := by
    rw [plus,Bits.toNat,Bits.ofInt,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((a.gpr.get .rsp).toNat + off%2^64)%2^64 = _
    omega
  obtain ⟨bs,len,rd,wr⟩ := frame.frame.slotBytes (j := (a.gpr.get .rsp).toNat+off)
    8 (by omega) (by omega)
  exact ⟨eq,bs,by constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega⟩

def Symbols (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat) (s : MSSACore) :=
  ∀ (q : RematRecipe) (w : U64), (recipe s q).map UInt64.toBitVec = some w →
    ∀ target, (∃ id, q = .fnAddr id ∧ target = RelocTarget.func id) ∨
      (∃ id d, q = .staticAddr id d ∧ target = RelocTarget.static id d) →
      ∃ dst, (∀ i, address view l f i target = some dst) ∧
        w = BitVec.ofNat 64 base + Bits.ofInt 64 dst

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem loadWord (win : Window view p l f i j [.x (.loadMem .u64 r b (↑off))])
    (legal : Legal .u64 (plus a b off))
    (held : PointsTo v.kernel.space fp v.mem .read (plus a b off).toNat y.toBytes)
    (k : Block h.config fp W goal Q {a.set (reg r) y with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,ins,rfl⟩ := plainOp (write := false) (r := r) (b := b) (off := ↑off) (w := .u64) win
  exact read ready code rip ins (baseEq a _ _) legal (y := y) held rfl k

theorem saveWord {old} (win : Window view p l f i j [.x (.storeMem .u64 b (↑off) r)])
    (slot : Slot fp v (plus a b off) old)
    (k : Block h.config fp W goal Q {a with rip := pc view base j}
      (storeAt v (plus a b off) (a.gpr.get (reg r)))) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,ins,rfl⟩ := plainOp (write := true) (r := r) (b := b) (off := ↑off) (w := .u64) win
  exact writeMem ready code rip ins (baseEq a _ _) ⟨slot.low,slot.aligned⟩
    ⟨_,slot.size,slot.write⟩ rfl k

theorem reloadCode (home : c.h[x]?.join = some loc)
    (source : HomeRel fp v a s c.fr (a.gpr.get .rsp).toNat y loc)
    (imm : ∀ q, loc = .remat q → immutableRemat q = true)
    (syms : Symbols view l f base s) (slots : Spills fp v a c.fr)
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
    obtain ⟨eq,_,room⟩ := slots _ _ hit
    have find : c.spill slot = .ok off := by rw [NativeLower.Ctx.spill,hit]; rfl
    simp only [find,bindPure,pure] at lower
    cases lower
    exact loadWord ready code rip (r := r) (b := .rsp) (off := off) win
      ⟨room.low,room.aligned⟩ (y := y) (by rw [eq]; exact held) (k _)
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

theorem saveCode (home : c.h[x]?.join = some loc)
    (scalar : (∃ b, loc = .reg (.x86Gpr b)) ∨ (∃ l w, loc = .spill l .gpr w) ∨
      (∃ q, loc = .remat q ∧ (recipe s q).map UInt64.toBitVec = some y))
    (val : a.gpr.get (reg r) = y) (slots : Spills fp v a c.fr)
    (apart : v.kernel.space.Apart)
    (lower : NativeLower.saveCode c x (.x86Gpr r) = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ t z, WriteHome v a t z c.fr (a.gpr.get .rsp).toNat y loc →
      HomeRel fp z t s c.fr (a.gpr.get .rsp).toNat y loc →
      Block h.config fp W goal Q {t with rip := pc view base j} z) : Block h.config fp W goal Q a v := by
  rw [NativeLower.saveCode,home] at lower
  subst y
  rcases scalar with ⟨b,rfl⟩|⟨l,w,rfl⟩|⟨q,rfl,matchVal⟩
  · exact mov ready code rip lower win (k _ _ ⟨rfl,rfl⟩ (Table.get_set_self ..))
  · obtain ⟨off,find,more⟩ := bindOk lower
    cases more
    have hit : c.fr.spills[l]? = some off := by
      unfold NativeLower.Ctx.spill at find
      split at find <;> cases find; assumption
    obtain ⟨eq,_,room⟩ := slots _ _ hit
    refine saveWord ready code rip (r := r) (b := .rsp) (off := off) win room
      (k a _ ⟨rfl,off,hit,?_⟩ ⟨off,hit,?_⟩)
    · unfold storeAt; rw [eq]
    · rw [← eq]; exact room.saved apart _
  · cases lower
    rw [win.empty] at rip
    have post := k a v ⟨rfl,rfl⟩ matchVal
    rw [← rip] at post
    exact post

end LambekX86Proof.Flat.Mem
