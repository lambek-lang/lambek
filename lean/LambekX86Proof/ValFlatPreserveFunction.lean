import LambekX86Proof.ValFlatStitchLink

/-! Relate the function selected by the machine PC to the corresponding
lowering invocation. The generated wrapper is outside the zip of user
functions with their resource plans. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {fn : MSSAFunc}
  {f : FlatFunc}

def requirements (m : MSSAProg) (fn : MSSAFunc) :=
  needs m.arch fn.classes (homes fn) {} fn.body

private theorem splitOK {α β} {x : Except String α} {k : α → Except String β} {b : β}
    (ok : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem select {fs : List MSSAFunc} {gs tail : List NativeFunc}
    {ids : List LambekSpec.FuncId} {g : NativeFunc}
    (mapped : (fs.zip (fs.map (requirements m))).mapM
      (fun (src,req) => function m (plan m).2 src req) = .ok gs)
    (order : (gs ++ tail).map NativeFunc.id = fs.map MSSAFunc.id ++ ids)
    (unique : ((gs ++ tail).map NativeFunc.id).Nodup)
    (src : fn ∈ fs) (dst : g ∈ gs ++ tail) (id : g.id = fn.id) :
    function m (plan m).2 fn (requirements m fn) = .ok g := by
  induction fs generalizing gs with
  | nil => contradiction
  | cons a fs ih =>
    rw [List.map_cons,List.zip_cons_cons,List.mapM_cons] at mapped
    obtain ⟨x,hit,more⟩ := splitOK mapped
    obtain ⟨xs,rest,endEq⟩ := splitOK more
    cases Except.ok.inj endEq
    simp only [List.cons_append,List.map_cons,List.cons.injEq] at order
    obtain ⟨head,order⟩ := order
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp src with rfl|later
    · rcases List.mem_cons.mp dst with rfl|mem
      · exact hit
      exact False.elim (fresh (List.mem_map.mpr ⟨_,mem,id.trans head.symm⟩))
    rcases List.mem_cons.mp dst with rfl|mem
    · change g.id ∉ (xs ++ tail).map NativeFunc.id at fresh
      rw [order,id] at fresh
      exact False.elim (fresh (List.mem_append_left _ (List.mem_map.mpr ⟨_,later,rfl⟩)))
    exact ih rest order nd later mem

theorem lowerFunction (layout : flatLayout view m = some l)
    (src : fn ∈ m.funcs) (dst : f ∈ l.funcs) (id : f.native.id = fn.id) :
    function m (plan m).2 fn (requirements m fn) = .ok f.native := by
  obtain ⟨p,fs,lower,laid,linked⟩ := flatLayout_lower layout
  have same := (link_sound linked).1
  subst fs
  have member := ((layoutFrom_placed laid).lookup dst).1
  simp only [Flat.link,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at linked
  obtain ⟨⟨⟨⟨⟨order,unique⟩,_⟩,_⟩,_⟩,_⟩ := linked
  have nd : (p.funcs.map NativeFunc.id).Nodup := by
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp unique
    simpa [Function.comp_def] using LambekSpec.Verify.Table.make_keys_unique hit
  unfold lowerProg at lower
  obtain ⟨gs,mapped,more⟩ := splitOK lower
  obtain ⟨ws,_,finish⟩ := splitOK more
  have suffix : ∃ tail, p.funcs = gs ++ tail := by
    split at finish
    · split at finish
      · obtain ⟨start,_,last⟩ := splitOK finish
        cases Except.ok.inj last
        exact ⟨ws ++ [start],List.append_assoc ..⟩
      cases Except.ok.inj finish
      exact ⟨ws,rfl⟩
    contradiction
  obtain ⟨tail,shape⟩ := suffix
  rw [shape] at order nd member
  exact select mapped order nd src member id

def initialCtx (m : MSSAProg) (fn : MSSAFunc) (fr : Frame) : Ctx :=
  ⟨m.arch,fn,targetABI m.arch fn.cc,fr,homes fn,(liveness m.arch fn).toArray,
    m.externs,(plan m).2,[],[],[],wideSlots fn.abi.args,[],false⟩

def hiddenSlot (fn : MSSAFunc) (fr : Frame) : Code :=
  match fn.abi.returnABI with
  | .sret reg => slot true reg fr.hidden
  | _ => []

def completed (o : Out) := (o.blocks.push ⟨o.label,o.rev.reverse⟩).toList

/-- Decompose the single-version lowering. In particular, keep the actual
context used for the argument moves distinct from the original context
that enters the body at the following allocation point. -/
theorem singleVersion (lower : function m (plan m).2 fn (requirements m fn) = .ok f.native)
    (arch : m.arch = .x86_64)
    (bmi : (requirements m fn).dispatchBmi2 m.arch fn = false)
    (vnni : (requirements m fn).dispatchVnni = false)
    (scalar : f.native.frame.usesAvx2 = false) :
    ∃ fr c s entry out,
      frame m.arch fn (requirements m fn) = .ok fr ∧
      f.native.frame = fr.spec ∧
      NativeLower.enter (initialCtx m fn fr) (Out.emit {} (prologue m.arch fr)) = .ok (c,s) ∧
      receive c (fn.params.map Prod.fst) fn.abi.args .incoming = .ok entry ∧
      NativeLower.expr (initialCtx m fn fr) {} (s.emit (hiddenSlot fn fr ++ entry)) fn.body =
        .ok out ∧
      out.site = (initialCtx m fn fr).points.size ∧
      f.native.blocks = forwardJumps fn.id (completed out) := by
  unfold function at lower
  obtain ⟨fr,frameEq,rest⟩ := splitOK lower
  obtain ⟨⟨c,s⟩,entered,more⟩ := splitOK rest
  obtain ⟨entry,args,versions⟩ := splitOK more
  simp only [bmi,vnni,Bool.false_eq_true,↓reduceIte] at versions
  obtain ⟨out,run,last⟩ := splitOK versions
  split at last
  · contradiction
  rename_i sites
  rw [arch] at last
  obtain ⟨blocks,processed,result⟩ := splitOK last
  have eq := (Except.ok.inj result).symm
  have spec : f.native.frame = fr.spec := congrArg NativeFunc.frame eq
  refine ⟨fr,c,s,entry,out,frameEq,spec,entered,args,?_,?_,?_⟩
  · exact run
  · simpa only [initialCtx,bne_iff_ne,Decidable.not_not] using sites
  · rw [spec] at scalar
    rw [scalar] at processed
    cases Except.ok.inj processed
    exact congrArg NativeFunc.blocks eq

end LambekX86Proof.Flat.Stitch
