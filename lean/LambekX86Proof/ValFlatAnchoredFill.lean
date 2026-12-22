import LambekX86Proof.ValFlatAnchoredBatch

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp w : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {b : IntRegs} {u : V}
  {Q : Post} {src : X86Reg} {rs : RegEnv}
variable {ρ σ : Values} {vals : List RawVal} {initial : RegEnv}

theorem untouched (bound : RawMachine.bindVals initial ys vals = some rs)
    (miss : x ∉ ys) : rs.find? x = initial.find? x := by
  induction ys generalizing initial vals with
  | nil => cases vals <;> cases bound; rfl
  | cons y ys ih =>
    cases vals with
    | nil => contradiction
    | cons val vals =>
      rw [ih bound (fun h => miss (.tail _ h))]
      exact SortedMap.find?_insert_ne _ _ (fun h => miss (List.mem_cons.mpr (.inl h)))

inductive Correspond (core : MSSACore) (rs : RegEnv) : List Nat → List Nat → Prop where
  | nil : Correspond core rs [] []
  | cons {x y xs ys : _} (head : rs.find? y = core.regs.find? x)
      (rest : Correspond core rs xs ys) : Correspond core rs (x::xs) (y::ys)

theorem correspond (values : core.values xs = some vals)
    (bound : RawMachine.bindVals initial ys vals = some rs) (nd : ys.Nodup) :
    Correspond core rs xs ys := by
  induction xs generalizing initial vals ys with
  | nil =>
    cases values
    cases ys <;> try contradiction
    exact .nil
  | cons x xs ih =>
    rw [MSSACore.values,List.mapM_cons] at values
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at values
    obtain ⟨val,get,vals,rest,rfl⟩ := values
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
      rw [RawMachine.bindVals] at bound
      exact .cons ((untouched bound miss).trans ((SortedMap.find?_insert_same ..).trans get.symm))
        (ih rest bound tail)

def Filled (c : Ctx) (core : MSSACore) (ρ : Values) (ys : List Nat) :=
  ∀ y ∈ ys, ∃ val w d, core.regs.find? y = some val ∧ ValRel core.heap val w ∧
    Home c.f c.fr y d ∧ ρ d w

def Assigned (ms : List HomeMove) (ρ σ : Values) :=
  ∀ p ∈ Mem.pairs ms, ∀ w, ρ p.1 w → σ p.2 w

theorem assigned (ready : Ready low stop ms ρ)
    (correct : Copies.Correct .temp (Mem.pairs ms) ρ σ)
    (file : File fp sp a v low stop c.fr.stage σ) :
    Assigned ms ρ (original fp sp a v c.fr.stage) := by
  intro p h w get
  exact file _ (ready.dst _ h) w (by rw [correct.1 _ h]; exact get)

theorem commandLinear (cmd : Commands c xs ps ms out)
    (args : Inputs c core ρ low stop xs)
    (dests : Outputs c low stop (ps.map Prod.fst)) (arch : c.arch = .x86_64) :
    Listing.Linear out := by
  induction cmd with
  | nil => rfl
  | move _ _ _ ih => exact ih args.tail dests.tail
  | late src dst write _ ih =>
    obtain ⟨_,_,_,_,_,h⟩ := args.read _ (.head _)
    exact (write.linear (dests.norm _ (.head _) _ dst) (h _ src) arch).append
      (ih args.tail dests.tail)

theorem Filled.regs (filled : Filled c core (original fp sp a v c.fr.stage) ys)
    (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (bank : Spill.Bank low stop c.fr.spills) (hi : sp.toNat + stop ≤ 2^47) :
    RegsRel fp v a core c.f c.fr sp.toNat ys := by
  intro y hit
  obtain ⟨val,w,d,get,rel,home,held⟩ := filled y hit
  have some : ∃ loc, (homes c.f)[y]?.join = some loc := by
    cases home with
    | reg h | mem h _ => exact ⟨_,h⟩
  obtain ⟨loc,found⟩ := some
  exact ⟨_,_,_,get,rel,found,(home.relate ok member bank hi found).mpr held⟩

end LambekX86Proof.Flat.Stitch.Copy
