import LambekX86Proof.ValFlatBodyLeaf
import LambekX86Proof.ValFlatBodyAlu

/-! Regression for the allocation point of a return. The only reachable
virtual result is 42. A certificate for the suffix alone also admits
the entry point, where no argument is live. -/
namespace LambekX86Proof.Flat.Stitch.ReturnExample
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

def abi := callABI .x86_64 .fast [] [.gpr]
def result := MSSAExpr.ret [0] abi

def fn : MSSAFunc :=
  let e := MSSAExpr.step (.movImm 42 0) result
  let f : MSSAFunc := {
    id := 0, cc := .fast, abi, params := [], classes := #[some .gpr],
    numVals := 1, depRegs := [], body := e, spilledExpr := e, roRemat := e.recipes,
    alloc := [(0,.reg (.x86Gpr .rax))] }
  { f with spilledExpr := spillExpr .x86_64 f (homes f) }

def prog : MSSAProg := ⟨.x86_64,[fn],[],[],0,[]⟩

private def accepted : Bool := (Option.isSome do
  let p ← (lowerProg prog).toOption
  let fs ← (p.funcs.mapM Phys.xfunc).toOption
  let elf ← (LambekOracles.emitNativeProg p.main [] fs).toOption
  let view ← checkElfLayout (elf.data.toList.map UInt8.toBitVec)
  guard (checkFlatX86 view prog))

#guard accepted

def fr : NativeLower.Frame := ⟨⟨0,16,[],false⟩,#[],[],[],0,0,0,0,0,0,false,0,none⟩

def literal : NativeInstr := .xv (.movImm32 .rax 42)
def blocks : List NativeBlock := [⟨0,[literal,.x .ret]⟩]

private theorem plan :
    NativeLower.frame prog.arch fn (requirements prog fn) = .ok fr := by rfl

private theorem nativeShape {f : FlatFunc}
    (ok : NativeLower.function prog (NativeLower.plan prog).2 fn
      (requirements prog fn) = .ok f.native) :
    f.native = ⟨0,fr.spec,blocks⟩ := by
  unfold NativeLower.function at ok
  rw [plan] at ok
  obtain ⟨g,eq,rest⟩ := bindResult ok
  cases Except.ok.inj eq
  obtain ⟨⟨c,s⟩,enter,rest⟩ := bindResult rest
  have pair : (initialCtx prog fn fr,({site := 1} : NativeLower.Out)) = (c,s) :=
    Except.ok.inj enter
  cases pair
  obtain ⟨args,recv,rest⟩ := bindResult rest
  have empty : ([] : NativeLower.Code) = args := Except.ok.inj recv
  subst args
  obtain ⟨out,run,last⟩ := bindResult rest
  change NativeLower.expr (initialCtx prog fn fr) {} {site := 1} fn.body = .ok out at run
  rw [show fn.body = MSSAExpr.step (.movImm 42 0) result by rfl,NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,first,run⟩ := bindResult run
  have pair : (initialCtx prog fn fr,({site := 2} : NativeLower.Out)) = (d,u) :=
    Except.ok.inj first
  cases pair
  obtain ⟨w,step,tail⟩ := bindResult run
  have written : ({rev := [literal],site := 2} : NativeLower.Out) = w := Except.ok.inj step
  subst w
  have finish : ({rev := [.x .ret,literal],site := 3} : NativeLower.Out) = out :=
    Except.ok.inj tail
  subst out
  exact (Except.ok.inj last).symm

def site : Point := { regions := [0] }
def before : NativeLower.Out := { rev := [literal] }
def enteredSite : NativeLower.Out := { before with site := 1 }
def done : NativeLower.Out := { enteredSite with rev := [.x .ret,literal] }

private theorem lowerRet :
    NativeLower.expr (initialCtx prog fn fr) {} before result = .ok done := by rfl

private theorem entryPoint :
    NativeLower.enter (initialCtx prog fn fr) before =
      .ok (initialCtx prog fn fr,enteredSite) := by rfl

def returned (t : MSSAState) := after t (t.put 0 (.word 42)) result []

variable {view : ElfView} {l : FlatLayout} {r : Run view l prog}
  {t : MSSAState} {b : IntRegs} {y : V}

theorem returnStep (main : r.Main fn t) :
    Edge prog (returned t) t ∧ (returned t).word 0 = some 42 := by
  constructor
  · exact Edge.instr (i := .movImm 42 0) (next := result) main.running main.expr rfl
      (fun h => h.elim)
  · change ((t.regs.insert 0 (.word 42)).find? 0 >>= mssaBits t.heap) = some 42
    rw [LambekSpec.SortedMap.find?_insert_same]
    rfl

private theorem atReturn {f : FlatFunc} {mem : f ∈ l.funcs}
    (native : f.native = ⟨0,fr.spec,blocks⟩) {d : IntRegs}
    (live : t.status = .running)
    (physical : r.Physical fn site fr ⟨textOffsets prog l,[]⟩
      (pc view r.base 63) (fun _ => none) (returned t) d y)
    (ip : d.rip = pc view r.base (f.start+5)) :
    r.BodyCut (returned t) d y := by
  have placement := ((flatLayout_placed r.layout).choose_spec.2.1.lookup mem).2
  have label := (entryLabel placement).2
  refine Run.BodyCut.of_lower (f := f) (mem := mem) (bs := blocks) (avx := false)
    (s := before) (start := enteredSite) (u := done) (tail := []) (suffix := [.x .ret])
    live physical (by rw [native] <;> rfl) (by rw [native] <;> rfl) (.step .here)
    lowerRet (.inl rfl) entryPoint rfl rfl (by rw [native] <;> rfl) rfl ?_ ?_
  · intro pre
    change (planFor fn.id blocks []).map _ = _
    exact List.map_append
  · intro i j loc span
    have same : i = f.start := Option.some.inj (loc.symm.trans label)
    have len : j = i+5 := (Alu.Span.one (n := 5) (ins := RuntimeWP.imm .rax 42#32) span).2
    rw [len,same,ip]

private def retPoint : Point :=
  { uses := [0], prefs := hints [0] abi.rets, terminal := true, site := 2, regions := [0] }

private theorem synchronized {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {v : V}
    (native : f.native = ⟨0,fr.spec,blocks⟩) (main : r.Main fn t)
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (here : Body (r.context f mem) r.x.frames r.x.rsp a v b y)
    (trace : TraceRel y t.ioLog) (sp : d.gpr.get .rsp = b.gpr.get .rsp)
    (ip : d.rip = pc view r.base (f.start+5)) (rax : d.gpr.get .rax = 42#64) :
    r.SiteCut (returned t) d y := by
  have leaf : linked f.native = false := by rw [native]; rfl
  have pt : (liveness prog.arch fn)[2]? = some retPoint := by rfl
  have pos : Position prog.arch fn (.step (.movImm 42 0) result) 1 :=
    Position.first prog.arch fn
  obtain ⟨_,_,_,_,hit,_⟩ := pos.point
  have physical := main.leaf (s := returned t) (fr := fr) (pt := retPoint)
    rfl entry here leaf sp plan rfl rfl rfl rfl (List.mem_of_getElem? pt)
    rfl rfl rfl rfl rfl rfl (by simpa only [returned,after,List.append_nil] using trace)
    (by
      intro x h
      have eq : x = 0 := List.mem_singleton.mp h
      subst x
      exact ⟨.word 42,42#64,.reg (.x86Gpr .rax),
        LambekSpec.SortedMap.find?_insert_same ..,rfl,rfl,rax⟩)
  have placement := ((flatLayout_placed r.layout).choose_spec.2.1.lookup mem).2
  have label := (entryLabel placement).2
  refine Run.SiteCut.of_lower (f := f) (mem := mem) (bs := blocks) (avx := false)
    (s := {before with site := 2}) (start := {before with site := 3})
    (u := {done with site := 3}) (tail := []) (suffix := [.x .ret])
    (env := {}) (d := initialCtx prog fn fr)
    main.running physical (by rw [native] <;> rfl) (by rw [native] <;> rfl) (.step .here)
    (pos.step hit).2.2.2 rfl (.inl rfl) rfl rfl rfl (by rw [native] <;> rfl) rfl ?_ ?_
  · intro pre
    change (planFor fn.id blocks []).map _ = _
    exact List.map_append
  · intro i j loc span
    have same : i = f.start := Option.some.inj (loc.symm.trans label)
    have len : j = i+5 := (Alu.Span.one (n := 5) (ins := RuntimeWP.imm .rax 42#32) span).2
    rw [len,same,ip]

/-- At the actual RET address the virtual execution has already put
42 in v0. The entry site still passes every field of BodyCut for any RAX. -/
theorem arbitraryRax (direct : r.Direct t b y) (word : U64) :
    ∃ d : IntRegs, Reached view l prog r.base (returned t) ∧
      (returned t).word 0 = some 42 ∧ (returned t).expr = result ∧
      (returned t).callStack = [] ∧ r.BodyCut (returned t) d y ∧
      d.gpr.get .rax = word ∧ d.rip = pc view r.base (l.mainOff+5) ∧
      d.gpr.get .rsp = stackAt r.x.rsp 8 ∧
      ReturnSlot r.fp y (stackAt r.x.rsp 8) (pc view r.base 63) ∧
      At view (l.mainOff+5) 1 ret.2 ∧
      (word = 42#64 → r.SiteCut (returned t) d y) := by
  obtain ⟨g,f,mem,a,v,main,id,start,_,_,_,trace,entry,here,_⟩ := direct
  have same : fn = g := Option.some.inj (show some fn = some g from main.found)
  subst g
  have native := nativeShape (lowerFunction r.layout (fn := fn) (.head _) mem id)
  have leaf : linked f.native = false := by rw [native]; rfl
  let d := {b.set .rax word with rip := pc view r.base (f.start+5)}
  have sp : d.gpr.get .rsp = b.gpr.get .rsp := rfl
  obtain ⟨step,value⟩ := returnStep main
  have physical := main.leaf (s := returned t) (fr := fr) (pt := site) rfl entry here leaf sp
    plan rfl rfl rfl rfl (.head _) rfl rfl rfl rfl rfl rfl
    (by simpa only [returned,after,List.append_nil] using trace)
    (by intro x h; cases h)
  refine ⟨d,(Reached.initial main.init).step step,value,rfl,main.root,
    atReturn (mem := mem) native main.running physical rfl,rfl,?_,?_,here.2.2.2.2.2.2.1,?_,
    synchronized native main entry here trace sp rfl⟩
  · rw [← start]
  · rw [sp,here.1]
    simp only [entered,show (entryFrame (r.context f mem).fn.native).link = false from leaf,
      Bool.false_eq_true,↓reduceIte]
    exact entry.2.1
  · obtain ⟨head,tail,k,seq,_,span⟩ := entryCode (r.context f mem)
    change f.native.blocks = _ at seq
    rw [native] at seq
    have eq : head = ⟨0,[literal,.x .ret]⟩ := (List.cons.inj seq).1.symm
    rw [eq] at span
    obtain ⟨j,mov,last⟩ := cut (xs := [literal]) (ys := [.x .ret]) span
    have len : j = f.start+5 :=
      (Alu.Span.one (n := 5) (ins := RuntimeWP.imm .rax 42#32) mov).2
    rw [← start,← len]
    exact (Alu.Span.one (n := 1) (ins := ret.2) last).1

/-- Composing the actual instructions preserves the result. The terminal
fragment uses the register file produced by the MOV. -/
theorem direct {active : MSSAState → Post} (entryCut : r.Direct t b y) :
    r.Fragment active t b y := by
  obtain ⟨g,f,mem,a,v,main,id,_,_,_,_,trace,entry,here,_⟩ := entryCut
  have same : fn = g := Option.some.inj (show some fn = some g from main.found)
  subst g
  have native := nativeShape (lowerFunction r.layout (fn := fn) (.head _) mem id)
  have leaf : linked f.native = false := by rw [native]; rfl
  have sp : b.gpr.get .rsp = stackAt r.x.rsp 8 := by
    rw [here.1]
    simp only [entered,show (entryFrame (r.context f mem).fn.native).link = false from leaf,
      Bool.false_eq_true,↓reduceIte]
    exact entry.2.1
  obtain ⟨_,_,_,stack,_,_,slot,blk,tail,rest,i,j,seq,_,code,ip,span⟩ := here
  change f.native.blocks = _ at seq
  rw [native] at seq
  have eq : ⟨0,[literal,.x .ret]⟩ = blk := (List.cons.inj seq).1
  have off : NativeLower.prologue .x86_64 (entryFrame (r.context f mem).fn.native) = [] := by
    simp only [NativeLower.prologue,entryFrame,
      show linked (r.context f mem).fn.native = false from leaf,Bool.not_false,↓reduceIte]
  rw [← eq,off,List.nil_append] at code
  rw [← code] at span
  rw [← sp] at slot
  exact Run.Fragment.literalReturn (Reached.initial main.init) main.running
    (x := 0) (xs := []) (abi := abi) (word := 42) main.expr main.root trace
    span stack.code ip (by rw [sp]; exact stack.up 0 (by decide)) slot

theorem sound (ok : checkFlatX86 view prog = true) : FlatSim view prog := by
  refine checkFlatX86_sound_of_linuxBlocks ok (fun l eq => linuxBlocks ok eq fun r =>
    ⟨fun _ _ _ => False, Run.preserved_of_entries (fun _ _ _ _ h => direct h) ?_
      (fun _ _ _ _ h => h.elim) (fun _ _ _ h => h.elim)⟩)
  rintro _ _ _ _ ⟨g,_,_,_,_,_,_,_,main,_,_,_,_,_,_,_,size,_⟩
  have same : fn = g := Option.some.inj (show some fn = some g from main.found)
  subst g
  exact False.elim ((by decide : ¬8 ≤ fn.abi.sretBytes) size)

end LambekX86Proof.Flat.Stitch.ReturnExample
