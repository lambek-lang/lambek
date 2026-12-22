import LambekX86Proof.ValFlatAnchoredArea
import LambekX86Proof.ValFlatTemplatesMemSimple

/-! Synchronize individual native address and memory operations with the
corresponding virtual edge. The postcondition is before destination spills. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {f : FlatFunc}
  {a : IntRegs} {v : V} {s : MSSAState} {map : HeapMap} {fn : MSSAFunc}
  {c : NativeLower.Ctx} {xs : NativeLower.Code} {dst : X86Reg}
  {k n al d i j cursor : Nat} {next : MSSAExpr} {Q : Post}
  {w : IntWidth} {mode : AddrMode} {info : AccessInfo} {ro dep : Bool}

variable (path : Reached view l m r.base s) (live : s.status = .running)
  (area : Area m fn c.fr (a.gpr.get .rsp).toNat cursor r.x.rsp r.fp v map s)
  (code : Code view r.base r.fp v) (rip : a.rip = pc view r.base i)
  (win : Window view m l f i j xs)
include path live area code rip win

theorem localStep (expr : s.expr = .step (.stackAlloc k n al d) next)
    (inside : Inside (.step (.stackAlloc k n al d) next) fn.body)
    (rd : c.reg d true = .ok (.x86Gpr dst))
    (lower : NativeLower.simple c (.stackAlloc k n al d) = .ok xs)
    (tail : ∀ p g, c.fr.stack.lookup k = some p →
      let addr := (a.gpr.get .rsp).toNat+p
      let u := after s (pushed s.toMSSACore k n al d addr g) next []
      s.heap.allocBlock .w64 addr n al true = some (s.heap.nextLoc,g) →
      Edge m u s → Area m fn c.fr (a.gpr.get .rsp).toNat cursor r.x.rsp r.fp v map u →
      ValRel g (.ptr s.heap.nextLoc 0) (Bits.ofNat 64 addr) →
      Q {a.set (reg dst) (Bits.ofNat 64 addr) with rip := pc view r.base j} v) :
    Step r.h.config r.fp r.W r.spec a v Q := by
  obtain ⟨p,g,get,alloc,edge,post,ptr⟩ := area.alloc path r.safe r.valid live expr inside
  rw [simpleStackAlloc rd get] at lower
  cases lower
  obtain ⟨_,ins,rfl⟩ := win.plain (z := .mem .lea .u64 dst .rsp p) rfl
    (ins := .move (.lea .b64 (reg dst) (memory .rsp none (Bits.ofInt 64 p)))) rfl
  refine .compute (ins.fetch code rip r.ready rfl) fun _ _ _ _ _ => .leaBase ?_
  have eq : a.gpr.get (reg .rsp) + Bits.ofInt 64 (↑p) =
      Bits.ofNat 64 ((a.gpr.get .rsp).toNat+p) := by
    simp only [Bits.ofInt,BitVec.ofInt_natCast,Bits.ofNat,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl
  have result := tail p g get alloc edge post ptr
  dsimp only at result
  rw [← eq] at result
  exact result

theorem loadStep (expr : s.expr = .step (.load w mode d ro dep info) next)
    (arch : c.arch = .x86_64) (src : Sources view l r.base s.toMSSACore a c mode)
    (rd : c.reg d true = .ok (.x86Gpr dst))
    (lower : NativeLower.simple c (.load w mode d ro dep info) = .ok xs)
    (tail : ∀ x y, evalAddr s.toMSSACore mode = some x → s.load w x = some y →
      let u := after s (s.put d (.word y)) next []
      Edge m u s → Area m fn c.fr (a.gpr.get .rsp).toNat cursor r.x.rsp r.fp v map u →
      ∀ t : IntRegs, t.rip = pc view r.base j → Kept a t →
      Q (t.set (reg dst) y.toBitVec) v) :
    Block r.h.config r.fp r.W r.spec Q a v := by
  obtain ⟨_,_,step,edge⟩ := path.ordinary r.safe live expr (fun h => h)
  simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨x,addr,y,load,rfl,rfl⟩ := step
  rw [simpleLoad rd] at lower
  refine PendingHeapRel.loadAny (limit := WordWidth.w64.maxAddr) (d := d) (ro := ro)
    (dep := dep) (info := info) r.ready code rip arch src lower win area.heap area.index.indexed
    addr (area.index.loadLow load) load ?_
  exact fun t ip keep _ => .done (tail x y addr load edge {area with } t ip keep)

theorem storeStep (expr : s.expr = .step (.store w mode d info) next)
    (arch : c.arch = .x86_64) (src : Sources view l r.base s.toMSSACore a c mode)
    (rd : c.reg d = .ok (.x86Gpr dst)) (safe : reg dst ≠ .r10 ∧ reg dst ≠ .r11)
    (val : ∀ y, s.word d = some y → a.gpr.get (reg dst) = y.toBitVec)
    (lower : NativeLower.simple c (.store w mode d info) = .ok xs)
    (res : Reservation r.fp v r.x.frames r.x.rsp cursor) (guarded : StackGuard v)
    (ready : HeapReady v) (trace : TraceRel v s.ioLog)
    (tail : ∀ x y loc off g, evalAddr s.toMSSACore mode = some x →
      resolvePtr s.heap x = some (.ptr loc off) → s.word d = some y →
      s.heap.writeBytes loc off (encodeWidth w y) = some g →
      let u := after s {s.toMSSACore with heap := g} next []
      Edge m u s → ∀ (t : IntRegs) z, t.rip = pc view r.base j → Kept a t →
      WriteResult r.fp v r.x.frames r.x.rsp cursor g map w x y t t z →
      Area m fn c.fr (a.gpr.get .rsp).toNat cursor r.x.rsp r.fp z map u →
      r.block Q t z) : LinuxAttempt r.h.config r.fp r.W r.spec a v (r.block Q) := by
  obtain ⟨_,_,step,edge⟩ := path.ordinary r.safe live expr (fun h => h)
  simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff] at step
  obtain ⟨x,addr,p,ptr,more⟩ := step
  cases p <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
  obtain ⟨y,read,g,write,rfl,rfl⟩ := more
  rw [simpleStore rd] at lower
  refine PendingHeapRel.storeAny (limit := WordWidth.w64.maxAddr) (info := info) r.ready
    code rip arch src lower win area.heap area.index.indexed res guarded ready (path.abort trace)
    addr (area.index.storeLow ptr write) ptr read (val y read) safe write ?_
  exact fun t z ip keep _ post => tail _ _ _ _ _ addr ptr read write edge t z ip keep post
    (area.write write post.2.1)

end LambekX86Proof.Flat.Stitch.Run
