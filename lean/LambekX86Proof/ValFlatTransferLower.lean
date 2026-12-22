import LambekX86Proof.ValFlatTransferLayout

namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend RegAlloc NativeLower

private theorem splitOK {α β} {x : Except String α} {k : α → Except String β} {b : β}
    (ok : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private def fr : Frame := ⟨⟨0,16,[],false⟩,#[],[],[],0,0,0,0,0,0,false,0,none⟩
private def req := needs prog.arch fn.classes (homes fn) {} fn.body
private def ctx : Ctx :=
  ⟨prog.arch,fn,targetABI prog.arch fn.cc,fr,homes fn,(liveness prog.arch fn).toArray,
    [],[],[],[],[],false,[],false⟩
private def literal : NativeInstr := .xv (.movImm32 .rax 252)
private def jump : NativeInstr := .x (.jmp (0,1))
private def armStart : Out := {blocks := #[⟨0,[jump]⟩],label := 1,fresh := 2,site := 2}
private def finish : Out := {armStart with rev := [.x .ret,literal],site := 4}

private theorem arm {out}
    (ok : expr ctx {} armStart (.step (.movImm 252 0) (.ret [0] abi)) = .ok out) :
    finish = out := by
  rw [expr] at ok
  obtain ⟨⟨c,s⟩,first,run⟩ := splitOK ok
  have pair : (ctx,{armStart with site := 3}) = (c,s) := Except.ok.inj first
  cases pair
  obtain ⟨w,step,tail⟩ := splitOK run
  have written : ({armStart with rev := [literal],site := 3} : Out) = w := Except.ok.inj step
  subst w
  exact Except.ok.inj tail

private theorem branch {out}
    (ok : expr ctx {} {site := 1} fn.body = .ok out) : finish = out := by
  rw [show fn.body = MSSAExpr.branch .always [.step (.movImm 252 0) (.ret [0] abi)]
    by rfl,expr] at ok
  obtain ⟨⟨c,s⟩,first,run⟩ := splitOK ok
  have pair : (ctx,({site := 2} : Out)) = (c,s) := Except.ok.inj first
  cases pair
  obtain ⟨xs,dispatch,run⟩ := splitOK run
  have jumps : [jump] = xs := Except.ok.inj dispatch
  subst xs
  obtain ⟨ys,loads,run⟩ := splitOK run
  have empty : ([] : Code) = ys := Except.ok.inj loads
  subst ys
  change arms ctx {} {rev := [jump],site := 2,fresh := 2} [1]
    [.step (.movImm 252 0) (.ret [0] abi)] = .ok out at run
  rw [arms] at run
  obtain ⟨u,work,last⟩ := splitOK run
  have eq : u = out := Except.ok.inj last
  exact (arm work).trans eq

private theorem lower {g} (h : function prog [] fn req = .ok g) : lowered = g := by
  unfold function at h
  rw [show frame prog.arch fn req = .ok fr by rfl] at h
  obtain ⟨f,eq,rest⟩ := splitOK h
  cases Except.ok.inj eq
  obtain ⟨⟨c,s⟩,entry,rest⟩ := splitOK rest
  have pair : (ctx,({site := 1} : Out)) = (c,s) := Except.ok.inj entry
  cases pair
  obtain ⟨args,recv,rest⟩ := splitOK rest
  have empty : ([] : Code) = args := Except.ok.inj recv
  subst args
  obtain ⟨out,run,last⟩ := splitOK rest
  cases branch run
  exact Except.ok.inj last

theorem shape {view : ElfView} {l : FlatLayout} {f : FlatFunc}
    (layout : flatLayout view prog = some l) (member : f ∈ l.funcs) :
    f.native = lowered := by
  obtain ⟨p,eq,placed,_⟩ := flatLayout_placed layout
  have hit := (placed.lookup member).1
  unfold lowerProg at eq
  rw [show plan prog = ([req],[]) by rfl] at eq
  obtain ⟨gs,mapped,rest⟩ := splitOK eq
  simp only [show prog.funcs = [fn] from rfl,List.zip_cons_cons,List.zip_nil_left] at mapped
  rw [List.mapM_cons] at mapped
  obtain ⟨g,head,tail⟩ := splitOK mapped
  cases lower head
  have eq : [lowered] = gs := Except.ok.inj tail
  subst gs
  have result : (⟨.x86_64,[lowered],[],[],0,none⟩ : NativeProg) = p := Except.ok.inj rest
  subst p
  exact List.mem_singleton.mp hit

end LambekX86Proof.Flat.Stitch.EmptyEntry
