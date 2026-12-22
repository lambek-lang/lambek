import LambekX86Proof.ValFlatPreserveExpr

/-! A block ending with a return or trap cannot be forwarded. Recover
a checked span for its last instruction after forwarding and relaxation. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower Alu Ctrl

variable {bs : List NativeBlock} {t : Out} {c : Context}
  {op : PhysInstr} {xs : NativeLower.Code}

theorem Committed.intel (done : Committed t bs) (last : t.rev = .x op :: xs) :
    ∃ tail, bs = t.blocks.toList ++ ⟨t.label,xs.reverse ++ [.x op]⟩ :: tail := by
  rcases done with rfl | ⟨l,tail,eq⟩
  · exact ⟨[],by simp [completed,last]⟩
  exact ⟨tail,by rw [← eq]; simp [Out.start,last]⟩

private theorem notLinked {fn k n : Nat}
    (noJump : ∀ i, NativeBlock.mk k [i] ∈ bs → Flow.localJump fn i = none) :
    (bs.foldr (Flow.link fn n) (LambekSpec.Verify.Table.nil : Flow.Links)).get k = none := by
  induction bs with
  | nil => unfold LambekSpec.Verify.Table.get; cases (k+1).log2 <;> rfl
  | cons b bs ih =>
    have rest := ih fun i h => noJump i (.tail _ h)
    rw [List.foldr_cons,Flow.link]
    split <;> try exact rest
    rename_i op code
    split <;> try exact rest
    rename_i target jump
    dsimp only
    split <;> try exact rest
    have ne : k ≠ b.id := by
      intro eq
      have empty := noJump op (by rw [eq,← code]; exact .head _)
      rw [jump] at empty
      contradiction
    rw [LambekSpec.Verify.Table.get_put_ne _ _ ne]
    exact rest

private theorem uniqueBlock {b d : NativeBlock} (nd : (bs.map NativeBlock.id).Nodup)
    (left : b ∈ bs) (right : d ∈ bs) (id : b.id = d.id) : b = d := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp left with rfl|laterL <;> rcases List.mem_cons.mp right with rfl|laterR
    · rfl
    · exact (fresh (List.mem_map.mpr ⟨_,laterR,id.symm⟩)).elim
    · exact (fresh (List.mem_map.mpr ⟨_,laterL,id⟩)).elim
    exact ih nd laterL laterR

private theorem keepLast {p : Plan}
    (stable : Flow.redirect p.fn p.links p.fuel (.x op) = .x op)
    (stop : Flow.localJump p.fn (.x op) = none) :
    p.finish (xs ++ [.x op]) = p.map xs ++ [.x op] := by
  have map : p.map (xs ++ [.x op]) = p.map xs ++ [.x op] := by
    simp [Plan.map,stable]
  unfold Plan.finish
  rw [map]
  split
  · rfl
  have final : ((p.map xs ++ [NativeInstr.x op]).getLast? >>= Flow.localJump p.fn) = none := by
    rw [List.getLast?_append]; exact stop
  rw [Flow.fall_eq,final]

theorem Committed.terminal (done : Committed t bs) (last : t.rev = .x op :: xs)
    (nd : (bs.map NativeBlock.id).Nodup)
    (out : c.fn.native.blocks = forwardJumps c.fn.native.id bs)
    (stable : ∀ links n, Flow.redirect c.fn.native.id links n (.x op) = .x op)
    (stop : Flow.localJump c.fn.native.id (.x op) = none) :
    ∃ tail i k, let p := planFor c.fn.native.id bs tail
      c.fn.labels.lookup t.label = some i ∧ AtCode c i k (p.map xs.reverse ++ [.x op]) ∧ Layout c p k := by
  obtain ⟨tail,seq⟩ := done.intel last
  have keep : (Flow.links c.fn.native.id bs).get t.label = none := by
    apply notLinked
    intro x h
    have mem : NativeBlock.mk t.label (xs.reverse ++ [.x op]) ∈ bs := by
      rw [seq]; exact List.mem_append_right _ (.head _)
    have code := congrArg NativeBlock.code (uniqueBlock nd h mem rfl)
    change [x] = xs.reverse ++ [.x op] at code
    have final := congrArg List.getLast? code
    rw [List.getLast?_append] at final
    have eq : x = .x op := Option.some.inj final
    rw [eq]; exact stop
  obtain ⟨i,k,label,span,layout⟩ := forward_layout (c := c) seq out keep
  rw [keepLast (p := planFor c.fn.native.id bs tail) (stable _ _) stop] at span

  exact ⟨tail,i,k,label,span,layout⟩

variable {ctx : Ctx}

private theorem enterArch {d s} (ok : NativeLower.enter ctx s = .ok (d,t)) :
    d.arch = ctx.arch := by
  obtain ⟨pt,_,hit,index,temps,_⟩ := enterPoint ok
  simp only [NativeLower.enter,hit,index,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    temps] at ok
  obtain ⟨_,_,endEq⟩ := bindResult ok
  exact congrArg (fun p : Ctx × Out => p.1.arch) (Except.ok.inj endEq).symm

theorem Emitted.ret {args abi} (lower : Emitted ctx bs (.ret args abi))
    (arch : ctx.arch = .x86_64)
    (nd : (bs.map NativeBlock.id).Nodup)
    (out : c.fn.native.blocks = forwardJumps c.fn.native.id bs) :
    ∃ label tail pre i j k, let p := planFor c.fn.native.id bs tail
      c.fn.labels.lookup label = some i ∧ AtCode c i j (p.map pre) ∧
      AtCode c j k (retCode .x86_64) ∧ Layout c p k := by
  obtain ⟨avx,env,s,t,ok,done⟩ := lower
  rw [NativeLower.expr] at ok
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
  obtain ⟨_,_,run⟩ := bindResult run
  obtain ⟨_,_,run⟩ := bindResult run
  have x86 : d.arch = .x86_64 := (enterArch atSite).trans arch
  cases Except.ok.inj run
  simp only [x86,retCode,Out.emit,List.reverseAux_eq,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at done
  obtain ⟨tail,i,k,label,whole,layout⟩ :=
    done.terminal (c := c) (op := .ret) rfl
      nd out (fun _ _ => rfl) rfl
  obtain ⟨j,pre,span⟩ := cut whole
  exact ⟨_,tail,_,i,j,k,label,pre,span,layout⟩

theorem Emitted.exit {arg} (lower : Emitted ctx bs (.exit arg))
    (arch : ctx.arch = .x86_64)
    (nd : (bs.map NativeBlock.id).Nodup)
    (out : c.fn.native.blocks = forwardJumps c.fn.native.id bs) :
    ∃ label tail pre i j k, let p := planFor c.fn.native.id bs tail
      c.fn.labels.lookup label = some i ∧ AtCode c i j (p.map pre) ∧
      AtCode c j k (rt .x86_64 "rt_exit" ++ trap .x86_64) ∧ Layout c p k := by
  obtain ⟨avx,env,s,t,ok,done⟩ := lower
  rw [NativeLower.expr] at ok
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
  obtain ⟨_,_,run⟩ := bindResult run
  obtain ⟨args,_,run⟩ := bindResult run
  obtain ⟨loads,_,run⟩ := bindResult run
  obtain ⟨protects,_,run⟩ := bindResult run
  have x86 : d.arch = .x86_64 := (enterArch atSite).trans arch
  cases Except.ok.inj run
  simp only [runtime,x86,rt,trap,Out.emit,List.reverseAux_eq,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at done
  obtain ⟨tail,i,k,label,whole,layout⟩ :=
    done.terminal (c := c) (op := .trap) rfl nd out (fun _ _ => rfl) rfl
  rw [List.reverse_cons,Plan.map,List.map_append,List.append_assoc] at whole
  obtain ⟨mid,before,call⟩ := cut whole
  exact ⟨_,tail,_,i,mid,k,label,before,call,layout⟩

end LambekX86Proof.Flat.Stitch
