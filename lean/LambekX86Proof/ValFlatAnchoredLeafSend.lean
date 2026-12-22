import LambekX86Proof.ValFlatAnchoredLeaf

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec Ctrl

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {r : Run view l m}
  {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs} {pt : Point}
  {c d : Ctx} {xs ys zs : Code} {s t u : Out} {i j k n off low stop : Nat}
  {args ds : List Nat} {ps : MPorts} {labels : Scope} {env : RegAlloc.Env}
  {e b : MSSAExpr} {seed : Live.Seed} {prior : List Nat} {kind : MCallTarget}
  {abi : CallABI} {reg' : X86Reg} {rs : List NativeReg} {cl : VClass}
  {ss : List CallSlot} {addr : Base} {bs : List NativeBlock}


variable {ms : Mem.Moves} {before after pre : Array Code} {batch : Abi.SBatch}
  {pos : Nat} {g : NativeReg}

theorem Leaf.source (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (home : c.h = homes c.f)
    (lower : reloadCode c i (.x86Gpr reg') = .ok xs) : Linear xs := by
  rw [reloadCode,home] at lower
  split at lower
  · rename_i r get
    obtain ⟨_,rfl,_⟩ := Hint.located (x := i) (g := r) ok h.member (by simp [regAt,get])
    exact Linear.mov lower
  · obtain ⟨_,_,lower⟩ := bindResult lower
    cases lower; rfl
  · rename_i q get
    have imm := scalarHome ok h.member get
    cases q <;> try contradiction
    · cases lower; exact Linear.literal ..
    · cases lower; rfl
    exact Linear.addr lower
  contradiction

theorem Leaf.scan (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (home : c.h = homes c.f) (slots : Abi.Slots 0 ss)
    (lower : forIn args (pre,before,ms,after,pos,ss) (Abi.sending c addr) = .ok batch)
    (init : Linear (pre.toList.flatten ++ before.toList.flatten))
    (moves : Mem.Scalar ms) (tail : Linear after.toList.flatten) :
    Linear (batch.1.toList.flatten ++ batch.2.1.toList.flatten) ∧
    Mem.Scalar batch.2.2.1 ∧ Linear batch.2.2.2.1.toList.flatten := by
  induction args generalizing ms after ss with
  | nil => rw [List.forIn_nil] at lower; cases lower; exact ⟨init,moves,tail⟩
  | cons x args ih =>
    rw [List.forIn_cons] at lower
    obtain ⟨st,step,next⟩ := bindResult lower
    rw [Abi.sending] at step
    cases ss with
    | nil =>
      cases step; cases next; exact ⟨init,moves,tail⟩
    | cons s ss =>
      have valid := slots.valid _ (.head _)
      cases s with
      | mem n cl =>
        cases cl <;> try contradiction
        have := (slots.stack (n := n) (.head _)).2
        omega
      | reg g cl =>
        cases cl <;> try contradiction
        obtain ⟨z,rfl,_⟩ := (show Abi.Volatile g from valid)
        simp only [show Std.Stream.next? (CallSlot.reg (.x86Gpr z) .gpr::ss) =
          some (.reg (.x86Gpr z) .gpr,ss) from rfl] at step
        cases get : regAt c.h x with
        | some g =>
          rw [get] at step
          rw [home] at get
          obtain ⟨g,rfl,_⟩ := Hint.located ok h.member get
          cases step
          refine ih slots.tail next ?_ tail
          intro pair hit
          rcases List.mem_cons.mp hit with rfl|later
          · exact ⟨_,_,_,rfl⟩
          exact moves _ later
        | none =>
          have off : stages c.h x = false := by
            unfold stages
            split
            · rename_i q hit
              rw [(Copy.setup (c := c) ok h.member home).imm _ q hit]; rfl
            rfl
          rw [get] at step
          simp only [off,Bool.false_eq_true,↓reduceIte] at step
          obtain ⟨code,load,done⟩ := bindResult step
          cases done
          refine ih slots.tail next moves ?_
          simpa only [Array.toList_push,List.flatten_append,List.flatten_cons,List.flatten_nil,
            List.append_nil] using! tail.append (h.source ok home load)

theorem Leaf.send (h : Leaf m c.f c.fr) (ok : checkFlatX86 view m = true)
    (arch : c.arch = .x86_64) (home : c.h = homes c.f) (slots : Abi.Slots 0 ss)
    (lower : sendValues c args ss addr false = .ok xs) : Linear xs := by
  obtain ⟨_,_,_,_,run,shuffle,rfl⟩ := Mem.sendParts lower
  obtain ⟨_,scan,rfl,rfl,rfl⟩ := Abi.sent run
  obtain ⟨left,permutation,right⟩ := h.scan ok home slots scan rfl (fun _ m => nomatch m) rfl
  rw [arch] at shuffle
  exact (left.append (Linear.shuffle permutation shuffle)).append right

end LambekX86Proof.Flat.Stitch.Listing
