import LambekX86Proof.ValFlatAnchoredPush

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

variable {child : IntRegs} {start stop : Nat} {base : V}


variable {b : IntRegs} {jump : NativeLower.Code}

theorem Abi.ReadyArgs.fly
    (ready : Abi.ReadyArgs r.fp y s.toMSSACore kind abi a b sp vals (Mem.plus a .rsp ctx.fr.result))
    (enters : Enters r) (path : Reached view l m r.base s)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target s v)
    (old : AtPoint r ctx pt sp entry map pt.liveIn s a v)
    (cur : Current r ctx.f ctx.fr sp map s y)
    (send : Above r.fp v y (sp+min start ctx.fr.hidden))
    (layout : Abi.StageFor m ctx start low stop limit)
    (inside : Inside (.call kind args pt.defs abi e) ctx.f.body)
    (budget : Budget m ctx.f labels (.call kind args pt.defs abi e))
    (src : (suspend s.toMSSACore pt.defs e).enter m kind args = some dst)
    (edge : Edge m ⟨dst,s.ioLog,s.mmioLog⟩ s) (values : s.values args = some vals)
    (site : pt ∈ liveness m.arch ctx.f) (cross : pt.cross = true)
    (arch : ctx.arch = .x86_64) (home : ctx.h = homes ctx.f) (defs : Defs.Bound ctx.f pt.defs [])
    (lower : NativeLower.callCode ctx kind false = .ok jump)
    (span : AtCode (r.context f mem) i j jump) (ip : b.rip = pc view r.base i)
    (recv : NativeLower.receive ctx pt.defs
      (abi.rets.map (NativeLower.adjust (Abi.offsetOf ctx.fr abi))) .sp = .ok xs)
    (later : Following r f mem ctx pt sp caller entry target s e j xs) :
    r.Fragment (activeAt r) s b y := by
  have area := cur.area
  obtain ⟨sig,_,len⟩ := Abi.call r.valid area.member inside
  obtain ⟨g,member,id,_,_,abiEq,vs,read,bound,form⟩ :=
    enteredABI (c := r.context f mem) area.member (.inl inside) src
  cases Option.some.inj (read.symm.trans values)
  have prepared : Prepared (suspend s.toMSSACore pt.defs e) b kind := by
    cases kind <;> exact ready.prepared
  obtain ⟨user,hit,label,link,small⟩ := flight (r := r) (mem := mem)
    src id member cur.image cur.code prepared
  have cpu := (checkFlatX86_iff.mp r.valid).1
  have pad := run.act.calls (callLink cpu area.plan inside rfl)
  refine cur.pushCall path (by rw [ready.rsp]; exact old.rsp) arch lower span ip link small ?_
  intro p z stub
  let child := called (r.context f mem) b p user.start
  have addr := stub.addr
  obtain ⟨_,out,size,_⟩ := budget.call
  obtain ⟨place,buffer⟩ := placement (child := child) cur old.rsp layout sig out size addr
    (fun h => ready.ptrEq h)
  have all : Above r.fp v z (sp+min start ctx.fr.hidden) :=
    fun lo h => stub.write.above (by omega) (send lo h)
  have cs : PreservesCallee a child := by
    apply ready.preserve.trans
    exact PreservesCallee.set_caller (a := b) (g := .rsp) (by unfold CalleeSaved; decide) p
  have resume : Resume r (parked s pt.defs e) s.callStack (continuation r s.callStack) child abi (pc view r.base j) s.heap z := place.resume layout run old site cross path all cs arch home defs sig len recv later
  have moved := place.link layout run old.current buffer stub.slot resume
  refine (enters (path.step edge) (fn := g) (map := map) (target := pc view r.base j) ?_).seq
    fun _ _ back => Run.Fragment.again edge back
  obtain ⟨ws,words,packet⟩ := ready.data
  rw [form]
  refine ⟨run.live,rfl,rfl,rfl,rfl,?_,?_,member,⟨user,hit,label,rfl⟩,stub.boundary,?_,?_,
    vals,ws,bound,words,?_⟩
  · change s.stackUsed + rawCallFrameOverhead .w64 = savedCost (parked s pt.defs e::s.callStack)
    rw [area.used]
    simp only [savedCost,List.map_cons,List.sum_cons,parked]
    omega
  · exact savedCost.cons (c := parked s pt.defs e) (cs := s.callStack) (area.usage cpu).bound addr
  · change p.toNat%16 = 8; omega
  · rw [abiEq]; exact moved
  rw [abiEq]
  exact stub.packet (mem := mem) (dest := user.start) sig packet

end LambekX86Proof.Flat.Stitch
