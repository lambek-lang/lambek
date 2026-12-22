import LambekX86Proof.ValFlatAnchoredHome

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}

inductive Delayed (c : Ctx) (x : Nat) : HomeSlot → Code → Prop where
  | reg {r out : _} (lower : reloadCode c x r = .ok out) : Delayed c x (.reg r) out
  | mem {n out : _} (lower : toMem c x .sp n .gpr = .ok out) : Delayed c x (.mem n) out

inductive Commands (c : Ctx) : List Nat → MPorts → List HomeMove → Code → Prop where
  | nil : Commands c [] [] [] []
  | move {x y xs ps s d ms out : _}
      (src : Home c.f c.fr x s) (dst : Home c.f c.fr y d)
      (rest : Commands c xs ps ms out) :
      Commands c (x::xs) ((y,.gpr)::ps) ((s,d,.gpr)::ms) out
  | late {x y xs ps q d ms out pre : _}
      (src : c.h[x]?.join = some (.remat q)) (dst : Home c.f c.fr y d)
      (write : Delayed c x d pre) (rest : Commands c xs ps ms out) :
      Commands c (x::xs) ((y,.gpr)::ps) ms (pre ++ out)

def slot : CallSlot → HomeSlot
  | .reg g _ => .reg g
  | .mem n _ => .mem n

structure Setup (c : Ctx) : Prop where
  home : c.h = homes c.f
  imm : ∀ (x : Nat) q, c.h[x]?.join = some (.remat q) → q.bases.isEmpty = true
  bank : ∀ (x k : Nat) b w, c.h[x]?.join = some (.spill k b w) → b = .gpr

theorem setup (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (home : c.h = homes c.f) : Setup c := by
  refine ⟨home,?_,fun _ _ _ _ h => Hint.scalarSpill ok member (home ▸ h)⟩
  intro x q hit
  rw [home] at hit
  have check := scalarHome ok member hit
  cases q <;> first | rfl | contradiction

theorem Setup.head (cfg : Setup c)
    (lower : Mem.destinations c ((x,.gpr)::ps) = .ok slots) :
    ∃ a as', slots = a::as' ∧ a.cls = .gpr ∧ Home c.f c.fr x (slot a) ∧
      Mem.destinations c ps = .ok as' := by
  rw [Mem.destinations,List.mapM_cons] at lower
  obtain ⟨a,step,tail⟩ := Mem.bindOk lower
  obtain ⟨as',more,done⟩ := Mem.bindOk tail
  cases done
  refine ⟨a,as',rfl,?_,?_,more⟩
  all_goals
    dsimp only at step
    split at step
    · cases step
      first | rfl | exact .reg (cfg.home ▸ (by assumption : c.h[x]?.join = some _))
    · rename_i k b w hit
      obtain ⟨n,get,last⟩ := Mem.bindOk step
      cases last
      cases cfg.bank x k b w hit
      first | rfl | exact .mem (cfg.home ▸ hit) (spill get)
    contradiction

abbrev Batch := Array (Nat × Nat × VClass) × List HomeMove × Array Code × Nat × List CallSlot

def gather (c : Ctx) (x : Nat) (batch : Batch) : NativeLower.Result (ForInStep Batch) := do
  let pre := batch.1
  let moves := batch.2.1
  let after := batch.2.2.1
  let pos := batch.2.2.2.1
  let ss := batch.2.2.2.2
  match Std.Stream.next? ss with
  | none => pure (.done (pre,moves,after,pos,ss))
  | some (a,tail) => do
    let d := match a with
      | .reg r _ => HomeSlot.reg r
      | .mem n _ => .mem n
    let cl := a.cls
    match c.h[x]?.join with
    | some (.reg r) => return .yield (pre,(.reg r,d,cl)::moves,after,pos,tail)
    | some (.spill k ..) =>
      return .yield (pre,(.mem (← c.spill k),d,cl)::moves,after,pos,tail)
    | some (.remat q) =>
      if q.bases.isEmpty then
        match a with
        | .reg r _ => return .yield (pre,moves,after.push (← reloadCode c x r),pos,tail)
        | .mem n _ => return .yield (pre,moves,after.push (← toMem c x .sp n cl),pos,tail)
      else return .yield (pre.push (x,pos,cl),(.capture pos,d,cl)::moves,after,
        pos + cl.abiBytes c.arch.wordWidth,tail)
    | none =>
      throw s!"unallocated edge source {x}"
      return .yield (pre,moves,after,pos,tail)

theorem gatherPlan {pre} (run : Mem.edgePlan c xs slots = .ok (pre,ms,out)) :
    ∃ b : Batch, forIn xs (#[],[],#[],0,slots) (gather c) = .ok b ∧
      b.1.toList = pre ∧ b.2.1.reverse = ms ∧ b.2.2.1.toList.flatten = out := by
  rw [Mem.edgePlan] at run
  dsimp only at run
  obtain ⟨b,scan,last⟩ := Mem.bindOk run
  cases last
  exact ⟨_,scan,rfl,rfl,rfl⟩

end LambekX86Proof.Flat.Stitch.Copy
