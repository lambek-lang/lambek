import LambekX86Proof.ValMachMatchFields
import LambekX86Proof.ValMachArmSlots

/-! The selected field pairs occupy a contiguous part of the interval
reserved for the sibling alternatives. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekSpec.Verify
open LambekSpec.SoundnessBranch (zipIndex)
open LambekBackend.ValMach (Cursor)

variable {env : Env} {x y mid last : Ctx} {p : Prog} {r : RawState}
  {c t dst : LambekBackend.ValMach.Ctx} {f : Func} {es : List Expr} {e : Expr}
  {q : NarrowCond} {arms : List Arm} {k l o ptr tid one cap : Nat} {b : AllocBlock}

theorem armZero {arm : Arm} (trace : Traced env f c x (.branch q es))
    (shape : ∀ a ∈ es, ScalarTree a) (test : narrow env x es.length q = some (mid,arms))
    (full : ∀ a ∈ arms, a.shared = false) (fold : arms.foldlM reserve mid = some last)
    (pick : listGet es k = some e) (hit : listGet arms k = some arm) :
    ∀ kv ∈ arm.vs, kv.2.isZeroSlot = true → c.runtime kv.1 = false := by
  rintro ⟨i,w⟩ port z
  obtain ⟨ft,ty,checked⟩ := trace
  obtain ⟨_,_,u,atArm,act,bound,child⟩ := armContext (branchTrace test fold checked) pick shape
  rw [hit] at atArm
  cases atArm
  obtain ⟨fresh,size⟩ := reserved fold full
  have nd : (arms.flatMap (fun t => t.vs.map Prod.fst)).Nodup := by
    rw [fresh]; exact List.nodup_range' ..
  have upper : i < u.vs.size := by
    have inside : i ∈ arms.flatMap (fun t => t.vs.map Prod.fst) :=
      List.mem_flatMap.mpr ⟨arm,memOfGet hit,List.mem_map.mpr ⟨_,port,rfl⟩⟩
    rw [fresh] at inside
    obtain ⟨d,lt,eq⟩ := List.mem_range'.mp inside
    simp only [Nat.one_mul] at eq
    rw [size] at bound
    rw [eq]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) bound
  have declared := child.agrees.values _ _ (activateMember act port upper (armUnique hit nd))
  change w.isZeroSlot = true at z
  simp [LambekBackend.ValMach.Ctx.runtime,← ty,FuncTypes.toRaw_valTy,declared,z]

theorem poolEntry {ps owner lo ss ds cl arm} {u z : Cursor} {drop : Bool}
    (trace : Traced env f c x (.branch (.brMatch tid ptr one cap (.pool ss)) es))
    (shape : ∀ a ∈ es, ScalarTree a)
    (test : narrow env x es.length (.brMatch tid ptr one cap (.pool ss)) = some (mid,arms))
    (frame : Frame x mid) (fold : arms.foldlM reserve mid = some last)
    (pick : listGet es k = some e) (lim : last.vs.size ≤ y.vs.size)
    (layout : p.schema.lookup? tid = some cl) (valid : Verify.layout env cl = true)
    (map : (ss.zip cl.arms).mapM (poolArms env ps owner lo) = some arms)
    (atArm : listGet cl.arms k = some arm) (atD : listGet ss k = some ds)
    (live : ptr < x.vs.size) (raw : r.regs.find? ptr = some (.ptr l o))
    (get : r.heap.getBlock l = some b) (le : o + cl.byteSize ≤ b.size)
    (base : ArmBase x y t) (img : t.p = p) (site : SameSite c t)
    (entry : t.entry u (.brMatch tid ptr one cap (.pool ss)) k drop = some (dst,z)) :
    z = u ∧ Batch x t r y dst (rawFields r l o (ds.zip arm.fields)) := by
  rw [listGet_eq] at atArm atD
  have eq : some (projectFields t ptr (ds.zip arm.fields),u) = some (dst,z) := by
    cases drop <;> simpa only [LambekBackend.ValMach.Ctx.entry,projectFields,img,layout,atArm,atD,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,↓reduceIte,Bool.false_eq_true] using entry
  cases eq
  obtain ⟨_,hit,run⟩ := (mapM_inv map).2 _ _ (zipIndex atD atArm)
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨rows,proj,eq⟩ := option_bind_some run
  cases eq
  rw [← listGet_eq] at hit
  have full := poolFull map
  have zero := armZero trace shape test full fold pick hit
  obtain ⟨n,start,stop,seg,_⟩ := armInterval hit full fold
    (ds := rows.flatten.map Prod.fst) (zs := []) (List.append_nil _).symm
  rw [frame.vs] at start
  have grow : x.vs.size ≤ (frontier n).vs.size := by rw [frontier_size]; exact start
  refine ⟨rfl,(Batch.grow r t grow).trans ?_⟩
  have base' : ArmBase (frontier n) y t := ⟨base.bound.change rfl grow,
    fun j lo => base.fresh _ (Nat.le_trans grow lo)⟩
  apply Batch.fields base' (Nat.lt_of_lt_of_le live grow) raw get _ proj
  · have eq := seg.names
    rw [List.length_map] at eq
    exact eq
  · simp only [List.length_map,List.length_nil,Nat.add_zero] at stop
    rw [frontier_size]
    exact Nat.le_trans stop lim
  · intro kv mem erased
    unfold LambekBackend.ValMach.Ctx.runtime
    rw [site.ft]
    exact zero kv mem erased
  intro kv mem
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp (List.of_mem_zip mem).2
  obtain ⟨_,_,_,endF⟩ := SoundnessMemPack.fieldGeometry
    (layout_arm valid ((listGet_eq ..).trans atArm)).1 ((listGet_eq ..).trans atJ)
  omega

end LambekX86Proof.ValMach
