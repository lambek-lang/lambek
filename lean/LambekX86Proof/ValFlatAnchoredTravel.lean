import LambekX86Proof.ValFlatAnchoredTables

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend Flow Ctrl Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {bs tail front : List NativeBlock} {i j k l off rank hops dest : Nat}
  {xs pre : NativeLower.Code} {v : V} {a : IntRegs} {ls : List Nat} {arm : Nat}
  {view : ElfView} {layout : FlatLayout} {m : MSSAProg} {r : Run view layout m}
  {active : MSSAState → Post} {t : MSSAState} {f : FlatFunc} {mem : f ∈ layout.funcs}
  {sp : Nat}

theorem execute (here : Spot (r.context f mem) bs l pre off i rank hops)
    (seq : bs = front ++ ⟨l,pre ++ xs⟩ :: tail)
    (labels : ls ⊆ bs.map NativeBlock.id)
    (chosen : Chosen (Current.site r t sp f mem) (planFor f.native.id bs tail) xs a.gpr ls arm)
    (ip : a.rip = pc view r.base i) (room : (Current.site r t sp f mem).space v a.gpr)
    (tables : ∀ y, Writes (Current.site r t sp f mem) a.gpr v y →
      Tables (Current.site r t sp f mem) y)
    (paid : ∀ id, ls[arm]? = some id → ∀ dest n h, Trail (r.context f mem) bs id dest n h →
      ∀ u g y, Keeps a.gpr u → Writes (Current.site r t sp f mem) a.gpr v y →
      r.block (r.resume active t) ⟨u,pc view r.base dest,g⟩ y)
    (silent : ∀ id, ls[arm]? = some id → ∀ dest n h, Trail (r.context f mem) bs id dest n h →
      Earlier rank hops n h → r.Fragment active t {a with rip := pc view r.base dest} v) :
    r.Fragment active t a v := by
  obtain ⟨id,pick,go⟩ := chosen
  have member := labels (List.mem_of_getElem? pick)
  rcases go with rfl | ⟨ends,travel⟩
  · exact here.jump seq member room.code ip
      (fun _ _ _ trail => paid _ pick _ _ _ trail _ _ _ (.refl _) .refl) (silent _ pick)
  cases hops with
  | succ hops =>
    obtain ⟨_,_,op,k,rfl,jump,_⟩ := here.skipped seq
    rcases ends.more with h|⟨r,ts,h⟩
    · simp at h
    cases (List.cons.inj h).1
    contradiction
  | zero =>
    let p := planFor f.native.id bs tail
    obtain ⟨_,j,span,layout⟩ := here.path.kept here.book seq
    change AtCode (r.context f mem) off j (p.finish (pre ++ xs)) at span
    rw [ends.stable,Plan.map,here.plain.map] at span
    obtain ⟨_,start,last⟩ := cut span
    cases uniqueEnd here.span start
    obtain ⟨dest,n,h,target,path⟩ := here.book.entry room.code member
    have result := travel a.flags (active := active) (s := t) layout last room tables
    have init : a = ⟨a.gpr,pc view r.base i,a.flags⟩ := by rw [← ip]
    conv => arg 4; rw [init]
    apply result
    intro other u g y hit keep changes
    cases Option.some.inj (target.1.symm.trans hit.1)
    exact paid _ pick _ _ _ path _ _ _ keep changes

end LambekX86Proof.Flat.Stitch.Branch
