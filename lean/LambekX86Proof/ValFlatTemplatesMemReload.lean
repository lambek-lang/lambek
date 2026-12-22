import LambekX86Proof.ValFlatTemplatesMemSpill

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {s : MSSACore} {c : NativeLower.Ctx} {xs : NativeLower.Code}

theorem symbols {img : ImageOffsets} (image : AddressRel view base img s.heap)
    (ro : view.roRange = l.roRange)
    (data : ∀ id n, img.data.lookup id = some n → ∃ q t, l.heap.staticLocs.lookup id = some q ∧
      l.heap.getBlock q = some t ∧ t.baseAddr = l.roAddr + n)
    (text : ∀ id n, s.heap.codeAddrs.lookup id = some n →
      ∃ off, l.heap.codeAddrs.lookup id = some off ∧ n = base + off) :
    Symbols view l f base s := by
  intro q w eq target hit
  rcases hit with ⟨id,rfl,rfl⟩|⟨id,d,rfl,rfl⟩
  · rw [recipe] at eq
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨_,lookup,rfl⟩ := Option.map_eq_some_iff.mp get
    obtain ⟨off,hit,rfl⟩ := text id _ lookup
    refine ⟨Int.ofNat off,fun i => ?_,?_⟩
    · rw [address,hit]; rfl
    rw [UInt64.toBitVec_ofNat',BitVec.ofNat_add,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
  · rw [recipe,evalAddr] at eq
    obtain ⟨_,val,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨loc,lookup,more⟩ := Option.bind_eq_some_iff.mp val
    obtain ⟨b,n,file,addr,bs,find,range,live,_,bp,_⟩ := image.statics id loc lookup
    obtain ⟨q,t,get,atLoc,atBase⟩ := data id n find
    rw [ro,FlatLayout.roRange] at range
    split at range <;> try contradiction
    cases range
    simp only [mssaBits,live.1,bind,Option.bind_some,Nat.zero_le,guard,↓reduceIte,pure,
      Nat.add_zero,Option.some.injEq] at more
    refine ⟨Int.ofNat t.baseAddr + d,fun i => ?_,?_⟩
    · simp only [address,get,atLoc,bind,Option.bind_some,pure]
    rw [← more,bp,atBase,UInt64.toBitVec_add,UInt64.toBitVec_ofNat',bitDisp]
    simp only [Bits.ofInt,BitVec.ofInt_add,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
      BitVec.ofNat_add,BitVec.add_assoc]

/-- Every hint for an evicted input names a distinct register. -/
def Inputs (fp : Footprint) (v : V) (a : IntRegs) (s : MSSACore)
    (c : NativeLower.Ctx) (hs : Hints) : Prop :=
  ∀ x dst, (x,dst) ∈ hs → ∃ r y loc, dst = NativeReg.x86Gpr r ∧ reg r ≠ .rsp ∧
    s.word x = some y ∧ c.h[x]?.join = some loc ∧
    (∀ q, loc = .remat q → immutableRemat q = true) ∧
    (∀ g, loc ≠ .reg g) ∧ HomeRel fp v a s c.fr (a.gpr.get .rsp).toNat y.toBitVec loc

def Loaded (s : MSSACore) (hs : Hints) (a b : IntRegs) : Prop :=
  (∀ x r, (x,NativeReg.x86Gpr r) ∈ hs →
    ∃ y, s.word x = some y ∧ b.gpr.get (reg r) = y.toBitVec) ∧
  ∀ g, (∀ x r, (x,NativeReg.x86Gpr r) ∈ hs → g ≠ reg r) → b.gpr.get g = a.gpr.get g

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem reloadList {hs : Hints} (syms : Symbols view l f base s)
    (slots : Spills fp v a c.fr) (inputs : Inputs fp v a s c hs)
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
    refine reloadCode ready code rip home source imm syms slots first hd fun flags => ?_
    let b := {a.set (reg r) y.toBitVec with rip := pc view base mid,flags}
    have sp : b.gpr.get .rsp = a.gpr.get .rsp :=
      (Table.get_set' ..).trans (ite_eq_right (Ne.symm ne))
    have same : Spills fp v b c.fr := by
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

theorem reloads (syms : Symbols view l f base s) (slots : Spills fp v a c.fr)
    (inputs : Inputs fp v a s c c.ins) (nd : (c.ins.map Prod.snd).Nodup)
    (lower : NativeLower.reloads c = .ok xs) (win : Window view p l f i j xs)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Loaded s c.ins a t →
      Block h.config fp W goal Q t v) : Block h.config fp W goal Q a v :=
  reloadList ready code rip syms slots inputs nd lower win k

end LambekX86Proof.Flat.Mem
