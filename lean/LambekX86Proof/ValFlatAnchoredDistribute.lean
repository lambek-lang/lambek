import LambekX86Proof.ValFlatAnchoredPermute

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


theorem Scatter.finish (plan : Scatter r f a v lo hi base ss ws pre ms post)
    (apart : ss.Pairwise Apart) (text : Code view r.base r.fp y)
    (writes : Stores r.fp r.x.frames r.x.rsp cursor lo hi v y)
    (same : Stable a b) (done : DoneMem r.fp y base ss ws) (moved : Moved a b ms)
    (span : AtCode (r.context f mem) i j post) (ip : b.rip = pc view r.base i)
    (k : ∀ u, u.rip = pc view r.base j → Packet r.fp y u base ss ws →
      Stable b u → Outside b u ss → r.block Q u y) : r.block Q b y := by
  induction plan generalizing b i with
  | nil => exact k b (by rw [span.empty]; exact ip) .nil (.refl _) (fun _ _ _ => rfl)
  | early _ _ _ ih =>
    refine ih (List.pairwise_cons.mp apart).2 same
      (fun _ _ h => done _ _ (.tail _ h)) moved span ip ?_
    exact fun u rip packet st out => k _ rip (.cons (done _ _ (.head _)) packet) st
      (fun _ ne miss => out _ ne (fun hit => miss (.tail _ hit)))
  | @perm p q w ss ws pre ms post safe read valid tail ih =>
    obtain ⟨avoid,rest⟩ := List.pairwise_cons.mp apart
    refine ih rest same (fun _ _ h => done _ _ (.tail _ h))
      (fun _ _ h => moved _ _ (List.mem_append_left _ h)) span ip ?_
    intro u rip packet st out
    have unchanged := out q (free valid).1.2.2 (fun hit => different (avoid _ hit) rfl)
    exact k _ rip (.cons (unchanged.trans ((moved p q (List.mem_append_right _ (.head _))).trans read))
      packet) st (fun _ ne miss => out _ ne (fun hit => miss (.tail _ hit)))
  | @late q w ss ws pre ms code post valid get tail ih =>
    obtain ⟨avoid,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨pos,hd,tl⟩ := cut span
    refine get.load same writes text hd ip ?_
    intro flags
    let d := {b.set (reg q) w with rip := pc view r.base pos, flags}
    have keep (g) (ne : g ≠ q) : d.gpr.get (reg g) = b.gpr.get (reg g) :=
      Alu.read_other ne _ _
    have st : Stable b d :=
      ⟨keep .rsp (Ne.symm (free valid).1.1),keep .rbp (Ne.symm (free valid).2)⟩
    refine ih (b := d) rest (same.trans st) (fun _ _ h => done _ _ (.tail _ h)) ?_ tl rfl ?_
    · intro p g h
      have hit : CallSlot.reg (.x86Gpr g) .gpr ∈ ss :=
        ((tail.destinations rest).2 _ (List.mem_map_of_mem (f := dest) h)).1
      exact (keep g (Ne.symm (different (avoid _ hit)))).trans (moved _ _ h)
    intro u rip packet stable out
    have unchanged := out q (free valid).1.2.2 (fun hit => different (avoid _ hit) rfl)
    refine k _ rip (.cons (unchanged.trans (Table.get_set_self ..)) packet) (st.trans stable) ?_
    intro g ne miss
    exact (out g ne (fun hit => miss (.tail _ hit))).trans
      (keep g (fun eq => miss (by rw [eq]; exact .head _)))

structure Schedule (r : Run view l m) (f : FlatFunc) (a : IntRegs) (v : V)
    (lo hi base : Nat) (ss : List CallSlot) (ws : List U64) (code : NativeLower.Code) : Prop where
  apart : ss.Pairwise Apart
  plan : ∃ pre ms post mid n, Scatter r f a v lo hi base ss ws pre ms post ∧
    NativeLower.shuffle .x86_64 n ms = .ok mid ∧ code = pre ++ mid ++ post

theorem Schedule.linear (ok : Schedule r f a v lo hi base ss ws code) :
    Listing.Linear code := by
  obtain ⟨pre,ms,post,mid,n,plan,lower,rfl⟩ := ok.plan
  obtain ⟨left,scalar,right⟩ := plan.linear
  exact (left.append (Listing.Linear.shuffle scalar lower)).append right

theorem Schedule.execute (ok : Schedule r f a v lo hi base ss ws code)
    (path : Reached view l m r.base state) (room : Region r state cursor lo hi v)
    (span : AtCode (r.context f mem) i j code) (ip : a.rip = pc view r.base i)
    (k : ∀ b y, b.rip = pc view r.base j → Packet r.fp y b base ss ws →
      Stable a b → Outside a b ss → Stores r.fp r.x.frames r.x.rsp cursor lo hi v y →
      (∀ p, ApartWord base p ss → ∀ w, Word r.fp v p w → Word r.fp y p w) →
      r.block Q b y) : r.block Q a v := by
  obtain ⟨pre,ms,post,mid,n,plan,lower,rfl⟩ := ok.plan
  obtain ⟨_,hd,tl⟩ := cut span
  obtain ⟨_,before,perm⟩ := cut hd
  refine plan.drain ok.apart path room (fun _ _ => rfl) .refl before ip ?_
  intro b y rip same writes done keep
  have text := (room.advance writes).code
  refine plan.permute ok.apart same lower text perm rip ?_
  intro t permuted sent stable preserve
  refine plan.finish ok.apart text writes stable done sent tl permuted ?_
  intro d endPC packet st out
  exact k d y endPC packet (stable.trans st)
    (fun g ne miss => (out g ne miss).trans (preserve g ne miss)) writes keep

end LambekX86Proof.Flat.Stitch.Abi
