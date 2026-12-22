import LambekX86Proof.ValFlatAnchoredTailSite
import LambekX86Proof.ValFlatAnchoredReceived

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}
variable {calleeFn : MSSAFunc} {kind : MCallTarget} {ctx : NativeLower.Ctx}
  {ds : List Nat} {scope : NativeLower.Scope} {dest : Nat}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}



theorem commonStatics (one : Reached view l m r.base s) (two : Reached view l m r.base t) :
    t.heap.staticLocs = s.heap.staticLocs := by
  obtain ⟨x,⟨_,ix⟩,sx⟩ := one.fixed
  obtain ⟨y,⟨_,iy⟩,sy⟩ := two.fixed
  rw [(KeepsImage.star sx).statics,(KeepsImage.star sy).statics]
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ix iy
  obtain ⟨_,_,_,_,_,hx,_,_,rfl⟩ := ix
  obtain ⟨_,_,_,_,_,hy,_,_,rfl⟩ := iy
  cases Option.some.inj (hx.symm.trans hy)
  rfl

theorem commonRecipe (one : Reached view l m r.base s) (two : Reached view l m r.base t)
    (old : Current r fn fr sp map s v) (cur : Current r fn fr sp updated t y)
    (bits : KeepsBits s.heap t.heap) {q : RematRecipe} (imm : immutableRemat q = true) :
    recipe t.toMSSACore q = recipe s.toMSSACore q := by
  cases q with
  | imm => rfl
  | fnAddr => simp only [recipe,cur.image.code,old.image.code]
  | staticAddr i d =>
    simp only [recipe,evalAddr,commonStatics (r := r) one two]
    cases h : s.heap.staticLocs.lookup i with
    | none => rfl
    | some l =>
      obtain ⟨b,_,_,_,_,_,_,⟨get,_⟩,_⟩ := old.image.statics i l h
      obtain ⟨c,hc,base,size⟩ := bits l b get
      simp only [bind,Option.bind_some,mssaBits,get,hc,base,size]
  | roLoad | roLoadVec => contradiction

theorem crossSaved {u : X86Reg} (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (site : pt ∈ liveness m.arch fn) (cross : pt.cross = true)
    (live : i ∈ pt.through) (home : regAt (homes fn) i = some (.x86Gpr u)) :
    CalleeSaved (reg u) := by
  have saved := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).2 pt site cross i live _ home
  rw [(checkFlatX86_iff.mp ok).1] at saved
  change NativeReg.x86Gpr u ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List X86Reg).map
    NativeReg.x86Gpr at saved
  simp only [List.map_cons,List.map_nil,List.mem_cons,NativeReg.x86Gpr.injEq,
    List.not_mem_nil,or_false] at saved
  rcases saved with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [reg,CalleeSaved,
    X86Reg.encoding,Gpr.ofNumber,Gpr.ofBits]

theorem afterPop : PreservesCallee a (returnedRegs a caller target) := by
  intro g cs
  have ne : g ≠ .rsp := by rintro rfl; simp [CalleeSaved] at cs
  simp only [returnedRegs,IntRegs.set,Table.get_set',ite_eq_right ne]

variable {start low stop : Nat}
theorem FrameAt.crossing (old : FrameAt r fn fr sp entry map rs pt.liveIn s a v)
    (one : Reached view l m r.base s) (two : Reached view l m r.base t)
    (cur : Current r fn fr sp updated t y)
    (site : pt ∈ liveness m.arch fn) (cross : pt.cross = true)
    (bound : RawMachine.bindVals s.regs pt.defs vals = some t.regs)
    (bits : KeepsBits s.heap t.heap) (keep : PreservesCallee a d)
    (rsp : (d.gpr.get .rsp).toNat = sp)
    (bounds : Spill.Bounds fn fr start low stop)
    (frame : Interval r.fp v y (sp+min start fr.hidden) (sp+stop)) :
    FrameAt r fn fr sp entry updated rs pt.through t d y := by
  have le := bounds.bank.le
  have se := bounds.saves.bank.le
  refine ⟨cur,old.abi,rsp,?_,?_,?_⟩
  · intro g cs
    have saved := old.saved g cs
    split at saved
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨off,get,read⟩ := saved
      obtain ⟨lo,_,hi⟩ := bounds.saves.bank.word _ _ get
      exact ⟨off,get,frame (by omega) (by rw [toBytes8]; omega) read⟩
    rename_i h
    rw [ite_eq_right h]
    exact (keep _ cs).trans saved
  · intro eq
    have pos : 0 < fn.abi.sretBytes := by
      rcases old.abi with h|h|h <;> first | exact h.2 | rw [eq] at h; contradiction
    have := (bounds.saves.hidden pos).2
    exact frame (by omega) (by rw [toBytes8]; omega) (old.hidden eq)
  intro x hit
  obtain ⟨val,w,loc,get,rel,home,held⟩ := old.regs x (Hint.live hit)
  refine ⟨val,w,loc,(Copy.untouched bound (Live.memThrough.mp hit).2).trans get,
    bits.val _ _ rel,home,?_⟩
  cases loc with
  | reg g =>
    cases g <;> try contradiction
    exact (keep _ (crossSaved r.valid old.current.area.member site cross hit
      (by rw [regAt,home]))).trans held
  | spill i bank size =>
    cases bank <;> try contradiction
    obtain ⟨n,find,word⟩ := held
    obtain ⟨lo,_,hi⟩ := bounds.bank.word _ _ find
    exact ⟨n,find,frame (by omega) (by rw [toBytes8]; omega) word⟩
  | remat q =>
    rw [HomeRel,commonRecipe one two old.current cur bits
      (scalarHome r.valid old.current.area.member home)]
    exact held

end LambekX86Proof.Flat.Stitch
