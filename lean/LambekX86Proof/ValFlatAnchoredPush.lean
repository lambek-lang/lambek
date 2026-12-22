import LambekX86Proof.ValFlatAnchoredResume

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


variable {jump : NativeLower.Code}

theorem Current.pushCall (cur : Current r fn fr sp map s v)
    (path : Reached view l m r.base s)
    (rsp : (a.gpr.get .rsp).toNat = sp)
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind false = .ok jump)
    (span : AtCode (r.context f mem) i j jump) (ip : a.rip = pc view r.base i)
    (link : Internal (r.context f mem) a dest kind) (small : (pc view r.base dest).toNat < 2^47)
    (k : ∀ p y, Stub r fn fr s map sp j v y p →
      r.block (r.resume (activeAt r) s) (called (r.context f mem) a p dest) y) :
    r.Fragment (activeAt r) s a v := by
  obtain ⟨p,add,eq,lo,hi,al⟩ := cur.slot rsp
  have reserve := cur.ambient.reservation
  have probe := reserve.probe lo hi al
  refine internalCall arch lower span cur.code ip link small reserve.pages probe
    (Nat.le_trans cur.text lo) add (path.abort cur.ambient.trace) ?_
  intro z done
  have write := done.write a reserve lo hi
  have seq : Stores r.fp r.x.frames r.x.rsp (sp-headroom) (sp-headroom) sp v z :=
    .cons lo (Nat.le_of_eq eq) write .refl
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid cur.area.member cur.area.plan
  exact k p z ⟨cur.privateStores bounds seq (Nat.le_refl _) (Nat.le_add_right ..),
    eq,done.slot,write⟩

theorem Stub.boundary (stub : Stub r fn fr s map sp j v y p) :
    Boundary r s.heap s.nextAddr s.ioLog map p.toNat y := by
  have eq := stub.addr
  have cur := stub.current
  apply cur.boundary stub.write.accessed (by have := cur.area.hi; omega)
  rw [eq]
  intro i b live stack
  have part := cur.part i b live
  rw [ite_eq_left stack] at part
  exact .inl part.2.1

theorem Stub.packet (stub : Stub r fn fr s map sp j v y p) (sig : Abi.Signature abi)
    (pkt : Abi.Packet r.fp v a sp abi.args ws) :
    Abi.Packet r.fp y (called (r.context f mem) a p dest) (p.toNat+8) abi.args ws := by
  rw [stub.addr]
  refine pkt.preserve ?_ ?_
  · intro x hit
    have ne : reg x ≠ .rsp := mt (Alu.reg_inj (y := .rsp)).mp (sig.args.reg hit).free.1.1
    simp only [called,IntRegs.set,Table.get_set',ite_eq_right ne]
  exact fun n _ _ h => stub.write.above (by have := stub.addr; omega) h

theorem Placement.link (place : Placement ctx.fr sp start stop limit child abi)
    (layout : Abi.StageFor m ctx start low stop limit)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target s v)
    (cur : Current r ctx.f ctx.fr sp map s v)
    (buf : Abi.Buffer r.x.rsp child abi)
    (slot : ReturnSlot r.fp y (child.gpr.get .rsp) returnAddr)
    (wake : Resume r (parked s ds e) s.callStack (continuation r s.callStack)
      child abi returnAddr s.heap y) :
    Link r (continuation r (parked s ds e::s.callStack)) child abi returnAddr s.heap y := by
  have := layout.full.hi
  have := layout.full.bank.le
  have := layout.full.saves.bank.le
  have := place.args
  have := place.upper
  have := cur.area.hi
  have := run.act.geom.hi
  rw [continuation]
  refine ⟨⟨_,_,_,_,wake,.refl _ _,.refl _ _,.refl _ _ _ _ _⟩,slot,buf,by omega,?_⟩
  exact (run.cover.privateRange cur.area.locals layout.full.locals (by omega)).sub
    (Nat.le_refl _) (by omega)

end LambekX86Proof.Flat.Stitch
