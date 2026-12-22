import LambekX86Proof.ValFlatAnchoredSent
import LambekX86Proof.ValFlatAnchoredBypass
import LambekX86Proof.ValFlatAnchoredFill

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
open NativeLower
variable {before after : Array NativeLower.Code} {moves : Mem.Moves}
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}

inductive Targets (c : Ctx) : List Nat → List CallSlot → Prop where
  | nil : Targets c [] []
  | cons {x ds t ts : _} (cl : t.cls = VClass.gpr) (home : Copy.Home c.f c.fr x (Copy.slot t))
      (rest : Targets c ds ts) : Targets c (x::ds) (t::ts)

theorem Targets.hit (dest : Targets c ds ts) (mem : s ∈ ts) :
    ∃ x ∈ ds, s.cls = .gpr ∧ Copy.Home c.f c.fr x (Copy.slot s) := by
  induction dest with
  | nil => contradiction
  | cons cl home rest ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,.head _,cl,home⟩
    obtain ⟨x,h,info⟩ := ih later
    exact ⟨x,.tail _ h,info⟩

theorem Targets.apart (dest : Targets c ds ts) (out : Copy.Outputs c low stop ds) :
    ts.Pairwise Apart := by
  induction dest with
  | nil => exact .nil
  | @cons x ds t ts cl home rest ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih out.tail⟩
    intro s hit
    obtain ⟨y,h,cls,dst⟩ := rest.hit hit
    have ne := out.first home _ h _ dst
    have l := out.norm x (.head _) _ home
    have r := out.tail.norm y h _ dst
    cases t with
    | reg g b =>
      cases s with
      | reg g' => exact .inl (show g ≠ g' from fun e => ne (by rw [e]; rfl))
      | mem => exact .inl trivial
    | mem n b =>
      cases s with
      | reg => exact .inl trivial
      | mem k b' =>
        change b = .gpr at cl
        change b' = .gpr at cls
        subst b b'
        have nd : n ≠ k := fun e => ne (by rw [e])
        have := (show low ≤ n ∧ n%8 = 0 ∧ n+8 ≤ stop from l).2.1
        have := (show low ≤ k ∧ k%8 = 0 ∧ k+8 ≤ stop from r).2.1
        change n+8 ≤ k ∨ k+8 ≤ n
        omega

theorem Targets.regs (dest : Targets c ds ts) (nd : ds.Nodup)
    (bound : RawMachine.bindVals initial ds vals = some core.regs)
    (words : Words core.heap vals ws) (packet : Packet fp v a sp ts ws) :
    RegsRel fp v a core c.f c.fr sp ds := by
  induction dest generalizing initial vals ws with
  | nil => exact fun _ h => nomatch h
  | @cons x ds t ts cl home rest ih =>
    cases packet with
    | cons hd tail =>
      cases words with
      | cons val more =>
        obtain ⟨miss,unq⟩ := List.nodup_cons.mp nd
        rw [RawMachine.bindVals] at bound
        intro y h
        rcases List.mem_cons.mp h with rfl|later
        · have get := (Copy.untouched bound miss).trans (SortedMap.find?_insert_same ..)
          cases t with
          | reg g b =>
            change b = .gpr at cl
            subst b
            cases g <;> try contradiction
            simp only [Copy.slot] at home
            cases home with
            | reg hw => exact ⟨_,_,_,get,val,hw,hd⟩
          | mem n b =>
            change b = .gpr at cl
            subst b
            simp only [Copy.slot] at home
            cases home with
            | mem hw slot => exact ⟨_,_,_,get,val,hw,n,slot,hd⟩
        exact ih unq bound more tail y later

theorem Targets.bypass (dest : Targets c ds ts) (outputs : Copy.Outputs c low stop ds) (st : Stable a b) (out : Outside a b ts)
    (hi : ptr.toNat+stop ≤ 2^47)
    (keep : ∀ p, ApartWord ptr.toNat p ts → ∀ w, Word fp v p w → Word fp y p w) :
    Copy.Bypass c fp ptr a b v y low stop ds := by
  refine ⟨st.rbp,?_⟩
  intro s normal avoid z held
  cases s with
  | capture | temp => contradiction
  | reg g =>
    obtain ⟨g,rfl,good,_⟩ := normal
    refine (out g good.2.2 ?_).trans held
    intro h
    obtain ⟨x,hx,_,home⟩ := dest.hit h
    exact avoid _ hx _ home rfl
  | mem n =>
    change Word fp y (Mem.cellAddr ptr n).toNat z
    change Word fp v (Mem.cellAddr ptr n).toNat z at held
    rw [Mem.cellNat hi normal.2] at held ⊢
    refine keep _ ?_ z held
    intro k hit
    obtain ⟨x,hx,_,home⟩ := dest.hit hit
    have ne : n ≠ k := fun eq => avoid _ hx _ home (by rw [eq]; rfl)
    have pad := normal.2.1
    have padK : k%8 = 0 := (outputs.norm _ hx _ home).2.1
    omega

end LambekX86Proof.Flat.Stitch.Abi
