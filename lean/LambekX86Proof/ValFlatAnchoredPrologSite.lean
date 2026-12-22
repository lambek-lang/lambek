import LambekX86Proof.ValFlatAnchoredBind
import LambekX86Proof.ValFlatAnchoredOpening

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



open NativeLower Listing
variable {saves recv : NativeLower.Code} {out : Out}

theorem Dock.site (dock : Dock r fn f mem map target s a v bp d y)
    (link : linked f.native = fr.link)
    (spec : f.native.frame = fr.spec)
    (save : NativeLower.protect (initialCtx m fn fr) 0 true = .ok saves)
    (lower : NativeLower.expr (initialCtx m fn fr) {} ((firstOut fr fn saves).emit recv)
      fn.body = .ok out)
    (blocks : f.native.blocks = forwardJumps fn.id (completed out)) :
    ∃ i j rank, d.rip = pc view r.base i ∧
      AtCode (r.context f mem) i j (saves ++ hiddenSlot fn fr) ∧
      Cursor (r.context f mem) (completed out) (firstOut fr fn saves) f.start j rank 0 := by
  obtain ⟨rank,initial⟩ := opening (r := r) (mem := mem) dock.member dock.name
    ⟨rfl,rfl,rfl⟩ lower blocks
  have abi := (Abi.function r.valid dock.member).1.scalarResult
  have cal := Shrink.atSite (checkFlatX86_sw r.valid) (checkFlatX86_iff.mp r.valid).1 dock.member 0
  have saved := (Straight.saves cal (fr := fr) (xs := saves) save).append (Straight.hidden (fr := fr) abi)
  have plain := (Straight.prologue fr).append saved
  have more := Keeps.expression (scalarFunc r.valid dock.member).2.2.2 lower
  obtain ⟨j,span,here⟩ := Cursor.advance (t := firstOut fr fn saves) initial plain rfl rfl
    (by simp only [firstOut,List.reverseAux_eq,List.append_nil,List.append_assoc])
    ((Keeps.emit _ _).trans more) (.inl rfl)
  obtain ⟨i,pre,body⟩ := cut span
  obtain ⟨k,start,rip⟩ := dock.anchor
  have same : NativeLower.prologue .x86_64 (entryFrame (r.context f mem).fn.native) = NativeLower.prologue .x86_64 fr := by
    change NativeLower.prologue .x86_64 (entryFrame f.native) = _
    simp only [NativeLower.prologue,entryFrame,spec,link]
  rw [same] at start
  cases uniqueEnd pre start
  exact ⟨_,_,_,rip,body,here⟩

theorem Dock.execute (dock : Dock r fn f mem map target s a v bp d y)
    (path : Reached view l m r.base s)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (spec : f.native.frame = fr.spec) (link : linked f.native = fr.link)
    (ok : ContextOK m fn fr ctx)
    (save : NativeLower.protect (initialCtx m fn fr) 0 true = .ok saves)
    (receive : NativeLower.receive ctx (fn.params.map Prod.fst) fn.abi.args .incoming = .ok recv)
    (lower : NativeLower.expr (initialCtx m fn fr) {} ((firstOut fr fn saves).emit recv)
      fn.body = .ok out)
    (blocks : f.native.blocks = forwardJumps fn.id (completed out)) :
    r.block (activeAt r s) d y := by
  cases ok.func
  cases ok.frame
  obtain ⟨run,cur⟩ := dock.run plan spec link
  obtain ⟨i,j,rank,ip,span,here⟩ := dock.site link spec save lower blocks
  obtain ⟨start,low,stop,bounds,_⟩ := Spill.checked r.valid dock.member plan
  have abi := (Abi.function r.valid dock.member).1.scalarResult
  let sp := (d.gpr.get .rsp).toNat
  let entry := a.set .rbp (d.gpr.get .rbp)
  refine Run.saveEntry path cur.ambient cur.guard cur.code cur.area.lo cur.area.hi
    (Nat.le_trans cur.text cur.area.lo) cur.aligned bounds.saves dock.member abi
    (dock.prologue.unsaved ctx.fr) save span ip rfl ?_
  intro z writes saved hidden
  have moved := cur.privateStores bounds writes cur.area.lo (Nat.add_le_add_left bounds.bank.le _)
  have above : Above r.fp y z (sp+ctx.fr.spec.bytes) :=
    fun h => writes.above (Nat.le_trans (Nat.add_le_add_left bounds.saves.hi _) h)
  let pt := Shrink.binder m.arch ctx.f
  have frame : AtPoint r ctx pt sp entry map pt.through s {d with rip := pc view r.base j} z := by
    refine ⟨moved,abi,rfl,?_,?_,fun _ h => (closedThrough r.valid dock.member h).elim⟩
    · simpa only [SW.savedAt,pt,Shrink.binder,List.reverse_singleton,List.flatMap_cons,
        List.flatMap_nil,List.append_nil] using! saved
    change Hidden _ _ _ _ _ (a.gpr.get .r10)
    rw [← dock.prologue.hidden]
    exact hidden
  have now := run.above above
  obtain ⟨linear,wp⟩ := dock.bind now frame rfl rfl above ok receive
  obtain ⟨k,part,after⟩ := Script.advance here (scalarFunc r.valid dock.member).2.2.2
    ⟨out,lower,.inl rfl⟩ linear.straight
  refine wp (mem := mem) path part rfl ?_
  rintro b w rip ⟨final,keep⟩
  exact .done (beginActive (now.above keep) dock.expr dock.back dock.name spec rfl lower after final rip)

end LambekX86Proof.Flat.Stitch
