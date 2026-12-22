import LambekX86Proof.ValFlatStitchWrapper

/-! The code map installed in both heaps includes precisely the program
functions. The fresh startup wrapper has no MSSA function pointer. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {h g : RawHeap} {w : WordWidth} {ss : List StaticDecl} {start : Nat}

private theorem reserveCode (run : RawHeap.reserve w h start ss = some g) :
    g.codeAddrs = h.codeAddrs := by
  induction ss generalizing h start with
  | nil => cases run; rfl
  | cons _ _ ih =>
    simp only [RawHeap.reserve,bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,_,_,rest⟩ := run
    have same := ih rest
    exact same

private theorem installCode (run : RawHeap.install w h ss = some g) :
    g.codeAddrs = h.codeAddrs := by
  induction ss generalizing h with
  | nil => cases run; rfl
  | cons _ _ ih =>
    simp only [RawHeap.install,bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,_,_,_,_,rest⟩ := run
    have same := ih rest
    exact same

theorem initCode {p : LambekSpec.Prog} {code}
    (init : RawHeap.initStaticHeap p code start = some h) : h.codeAddrs = code := by
  unfold RawHeap.initStaticHeap at init
  split at init
  · contradiction
  rename_i g run
  split at init
  · cases init
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp run
    exact (installCode b).trans (reserveCode a)
  contradiction

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {c : Context} {v : V} {fn : MSSAFunc}

def textOffsets (m : MSSAProg) (l : FlatLayout) :=
  (l.funcs.take m.funcs.length).map fun f => (f.native.id,f.start)

theorem initialCode {t : MSSAState} (init : Initial view l m base t) :
    t.heap.codeAddrs = (textOffsets m l).map fun (id,off) =>
      (id,base + view.baseVaddr + (view.entryOff + off)) := by
  obtain ⟨_,run⟩ := init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,_,_,_,_,heap,_,_,rfl⟩ := run
  exact (initCode heap).trans (by simp [textOffsets,codeMap,origin,Function.comp_def,Nat.add_assoc])

private theorem placedIds {text off fs gs} (placed : Placed view text off fs gs) :
    gs.map (fun f => f.native.id) = fs.map NativeFunc.id := by
  induction placed with
  | done => rfl
  | next here _ ih =>
    simp only [List.map_cons,ih]
    unfold layoutFunc at here
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at here
    obtain ⟨_,_,_,_,_,_,rfl⟩ := here
    rfl

theorem textIds (eq : flatLayout view m = some l) :
    (textOffsets m l).map Prod.fst = m.funcs.map MSSAFunc.id ∧
      (m.funcs.map MSSAFunc.id).Nodup := by
  obtain ⟨p,fs,_,layout,link⟩ := flatLayout_lower eq
  have ids := placedIds (layoutFrom_placed layout)
  have same := (link_sound link).1
  subst fs
  simp only [Flat.link,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at link
  obtain ⟨⟨⟨⟨⟨order,unique⟩,_⟩,_⟩,_⟩,_⟩ := link
  have nd : (p.funcs.map NativeFunc.id).Nodup := by
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp unique
    simpa [Function.comp_def] using Verify.Table.make_keys_unique hit
  rw [order,List.nodup_append] at nd
  refine ⟨?_,nd.1⟩
  unfold textOffsets
  rw [List.map_map,List.map_take]
  change (l.funcs.map fun f => f.native.id).take _ = _
  rw [ids,order,← List.length_map (f := MSSAFunc.id) (as := m.funcs),List.take_left]

theorem functionTarget (c : Context) (code : Code c.view c.base c.fp v)
    (member : fn ∈ c.prog.funcs) {img : ImageOffsets}
    (text : img.text = textOffsets c.prog c.layout) : Linked c img fn.id := by
  obtain ⟨keys,nd⟩ := textIds c.placed
  constructor
  · have mem : fn.id ∈ (textOffsets c.prog c.layout).map Prod.fst := by
      rw [keys]; exact List.mem_map.mpr ⟨_,member,rfl⟩
    obtain ⟨⟨id,off⟩,inside,same⟩ := List.mem_map.mp mem
    change id = fn.id at same
    subst id
    refine ⟨off,text.symm ▸ inside,?_⟩
    have heap := initCode (checkFlatX86_data c.valid c.placed).1
    rw [heap]
    apply Link.lookup
    · rw [← keys] at nd
      simp only [textOffsets,List.map_map,Function.comp_def] at nd ⊢
      exact nd
    obtain ⟨f,mem,eq⟩ := List.mem_map.mp inside
    exact List.mem_map.mpr ⟨f,mem,congrArg (fun p : Nat × Nat => (p.1,origin c.view+p.2)) eq⟩
  · intro off mem
    rw [text] at mem
    obtain ⟨f,member,eq⟩ := List.mem_map.mp mem
    have inside : f ∈ c.layout.funcs := List.mem_of_mem_take member
    have layout := (flatLayout_placed c.placed).choose_spec.2.1
    have label := (entryLabel (layout.lookup inside).2).2
    rw [← (Prod.mk.inj eq).2]
    exact label_low (c := {c with fn := f,member := inside}) code label

end LambekX86Proof.Flat.Stitch
