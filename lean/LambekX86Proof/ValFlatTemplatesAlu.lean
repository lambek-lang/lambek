import LambekX86Proof.ValFlatTemplatesAluFrame

/-! Composition boundary for pure scalar instructions after source reloads
and before spilling the destination. The flag file is existential at exit.
Only the scratch registers and explicit division clobbers are unobservable. -/
namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

variable {c : Context} {i j : Nat} {t : FileRegs} {f : Flags} {v : V} {Q : Post}
  {ctx : NativeLower.Ctx} {machine : MSSAMachine} {s s' : MSSACore}
  {op : MSSAInstr} {e : MSSAExpr} {xs : NativeLower.Code} {log : List UInt64} {map : HeapMap}

structure PurePost (c : Context) (ctx : NativeLower.Ctx) (op : MSSAInstr)
    (s s' : MSSACore) (log : List UInt64) (map : HeapMap) (t u : FileRegs) (v y : V) : Prop where
  silent : log = []
  same : s'.heap = s.heap
  assigned : Assigned ctx op s' t u
  rsp : u.get .rsp = t.get .rsp
  code : RuntimeWP.Code c.view c.base c.fp y
  kernel : y.kernel = v.kernel
  heap : HeapRel c.fp y s'.heap map
  saved : SavedSlots c.fp v y ctx.fr (t.get .rsp).toNat
  writes : dirty (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y

/-- A checked fragment runs from offset i to its exact end j. Span records
the flattened template, its Slice and j = startOf c.text i template. -/
theorem stepPureInstr_block (family : PureInstr op) (env : Setup c v t ctx s)
    (input : Inputs ctx t s op) (output : Outputs ctx op)
    (heap : HeapRel c.fp v s.heap map)
    (room : StackRoom c.fp v s.heap map (t.get .rsp).toNat)
    (sep : needsTemp op = true → ∀ l b, Live s.heap l b → ∀ n, HeapMap.holds b (map l) n →
      n < (t.get .rsp).toNat + ctx.fr.temp ∨ (t.get .rsp).toNat + ctx.fr.temp + 8 ≤ n)
    (lower : NativeLower.simple ctx op = .ok xs) (span : Span c (native xs) i j)
    (path : Inside (.step op e) ctx.f.body)
    (step : stepMSSAInstr machine s op = some (s',log))
    (next : ∀ u y flags, PurePost c ctx op s s' log map t u v y →
      c.wp Q ⟨u,c.pcAt j,flags⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  have protectedMem : Protection c v t ctx s op map := by
    refine ⟨heap,room,?_,?_,sep⟩
    · intro h
      obtain ⟨size,align,_⟩ := env.tempBounds path h
      exact env.tempOfLayout size align
    · intro h r off found
      exact Or.inr ((env.tempBounds path h).2.2 r off found)
  obtain ⟨same,silent,run⟩ := dispatch family env input output lower span path protectedMem.temp step
  apply run
  rintro u y flags code ⟨assigned,writes⟩
  obtain ⟨kernel,heap,saved⟩ := protectedMem.preserved env.room.apart writes
  exact next u y flags ⟨silent,same,assigned,assigned.sp output,code,kernel,same.symm ▸ heap,saved,writes⟩

/-- Specialization to the live homes of the current allocation point. -/
theorem stepPureInstr_flat {state : MSSAState} {pt : RegAlloc.Point} {root : U64}
    {img : ImageOffsets} {a : IntRegs}
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map state a v)
    (raw : AddressRel c.view 0 img c.layout.heap)
    (arch : ctx.arch = .x86_64) (caps : state.caps = fun _ => false)
    (sp : t.get .rsp = a.gpr.get .rsp)
    (align : (t.get .rsp).toNat % 8 = 0)
    (below : c.base + c.view.baseVaddr + c.view.textBytes.length + headroom ≤ (t.get .rsp).toNat)
    (family : PureInstr op) (path : Inside (.step op e) ctx.f.body)
    (uses : ∀ x ∈ args op, x ∈ pt.liveIn)
    (placed : ∀ x ∈ args op, ∀ loc w, (RegAlloc.homes ctx.f)[x]?.join = some loc →
      HomeRel c.fp v a state.toMSSACore ctx.fr (a.gpr.get .rsp).toNat w loc →
      ∃ r, ctx.reg x = .ok (.x86Gpr r) ∧ Usable r ∧ t.get (reg r) = w)
    (output : Outputs ctx op)
    (sep : needsTemp op = true → ∀ l b, Live state.heap l b → ∀ n, HeapMap.holds b (map l) n →
      n < (t.get .rsp).toNat + ctx.fr.temp ∨ (t.get .rsp).toNat + ctx.fr.temp + 8 ≤ n)
    (lower : NativeLower.simple ctx op = .ok xs) (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine state.toMSSACore op = some (s',log))
    (next : ∀ u y flags, PurePost c ctx op state.toMSSACore s' log map t u v y →
      c.wp Q ⟨u,c.pcAt j,flags⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  have room := rel.room
  rw [← sp] at room
  have env : Setup c v t ctx state.toMSSACore :=
    ⟨arch,⟨rel.code,rel.apart,room.low,align,below,room.pushes⟩,⟨img,raw,rel.image⟩,
      ⟨pt,a,root,rel.stack,sp.symm⟩,caps⟩
  exact stepPureInstr_block family env (Inputs.ofRegsRel rel.regs uses placed) output
    rel.heap room sep lower span path step next

end LambekX86Proof.Flat
