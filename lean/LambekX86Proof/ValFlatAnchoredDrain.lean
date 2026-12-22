import LambekX86Proof.ValFlatAnchoredScatter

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

def DoneMem (fp : Footprint) (v : V) (base : Nat) (ss : List CallSlot) (ws : List U64) :=
  ∀ n w, (CallSlot.mem n .gpr,w) ∈ ss.zip ws → Word fp v (base+n) w

def Apart (x y : CallSlot) :=
  CallSlot.Separate .w64 x y ∨ CallSlot.Separate .w64 y x

theorem Slots.disjoint (slots : Slots limit ss) : ss.Pairwise Apart :=
  slots.apart.imp (fun h => Or.inl h)

def ApartWord (base p : Nat) (ss : List CallSlot) :=
  ∀ n, CallSlot.mem n .gpr ∈ ss → p+8 ≤ base+n ∨ base+n+8 ≤ p

theorem Scatter.drain (plan : Scatter r f a v lo hi base ss ws pre ms post)
    (apart : ss.Pairwise Apart)
    (path : Reached view l m r.base state)
    (room : Region r state cursor lo hi y)
    (same : Still a b) (prior : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (span : AtCode (r.context f mem) i j pre) (ip : b.rip = pc view r.base i)
    (k : ∀ u z, u.rip = pc view r.base j → Still a u →
      Stores r.fp r.x.frames r.x.rsp cursor lo hi v z →
      DoneMem r.fp z base ss ws →
      (∀ p, ApartWord base p ss → ∀ w, Word r.fp y p w → Word r.fp z p w) → r.block Q u z) : r.block Q b y := by
  induction plan generalizing b y i with
  | nil =>
    exact k b y (by rw [span.empty]; exact ip) same prior
      (fun _ _ h => nomatch h) (fun _ _ _ h => h)
  | perm _ _ _ _ ih | late _ _ _ ih =>
    refine ih (List.pairwise_cons.mp apart).2 room same prior span ip ?_
    intro u z rip stable writes done keep
    refine k u z rip stable writes ?_ (fun p all => keep p (fun n hit => all n (.tail _ hit)))
    intro off x hit
    exact done off x ((List.mem_cons.mp hit).resolve_left (by intro e; cases e))
  | @early addr n src code w ss ws pre ms post dst value tail ih =>
    obtain ⟨mid,hd,tl⟩ := cut span
    obtain ⟨pos,load,save⟩ := cut hd
    refine value.get same prior room.code load ip ?_
    intro d back stable result
    have same' := same.trans stable
    have atBase := dst.here.preserve (same' _ dst.safe)
    have mapped' := fun ne => Nat.le_trans (mapped prior) (dst.mapped ne)
    refine store (src := src) path room atBase mapped' dst.left dst.right dst.pad save back ?_
    intro z write eq
    have lo' := dst.left
    have hi' := dst.right
    have one : Stores r.fp r.x.frames r.x.rsp cursor lo hi y z :=
      .cons (by rw [eq]; exact lo') (by rw [eq]; exact hi') write .refl
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    refine ih (b := {d with rip := pc view r.base mid}) rest (room.advance one) same'
      (prior.trans one) tl rfl ?_
    intro u z' rip final more done keep
    refine k u z' rip final more ?_ ?_
    · intro m x hit
      rcases List.mem_cons.mp hit with pair|later
      · cases pair
        have before : ApartWord base (base+n) ss := by
          intro k mem
          have le : n+8 ≤ k ∨ k+8 ≤ n := first _ mem
          omega
        have held : Word r.fp z (base+n) w := by rw [← eq,← result]; exact write.held
        exact keep _ before _ held
      exact done _ _ later
    intro p all w held
    apply keep p (fun j h => all j (.tail _ h))
    rcases all _ (.head _) with left|right
    · exact write.below (by rw [eq,toBytes8]; exact left) held
    exact write.above (by rw [eq]; exact right) held

end LambekX86Proof.Flat.Stitch.Abi
