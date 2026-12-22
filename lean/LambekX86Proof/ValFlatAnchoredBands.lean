import LambekX86Proof.ValFlatAnchoredSaved
import LambekX86Proof.ValFlatTemplatesAluFrame

/-! The private part of a frame starts with the outgoing argument area,
indirect target, division temporary and hidden result pointer. -/
namespace LambekX86Proof.Flat.Stitch.Spill
open LambekBackend NativeLower Alu

structure Front (req : Needs) (out indirect mask hidden limit : Nat) : Prop where
  outgoing : out ≤ indirect
  target : req.indirect = true → indirect % 8 = 0 ∧ indirect+8 ≤ mask ∧ indirect+8 ≤ limit
  temp : 8 ≤ req.temp → mask % 8 = 0 ∧ mask+8 ≤ hidden ∧ mask+8 ≤ limit
  before : out ≤ mask ∧ out ≤ hidden ∧ out ≤ limit
  prior : req.indirect = true → indirect+8 ≤ hidden

theorem place (b : NativeFrame) (n a : Nat) (nz : a ≠ 0) :
    b.bytes ≤ (reserve b n a).2 ∧ b.bytes ≤ (reserve b n a).1.bytes ∧
    (n ≠ 0 → (reserve b n a).2 + n = (reserve b n a).1.bytes) ∧
    (reserve b n a).2 % a = 0 := by
  have high := align_ge b.bytes a nz
  have len := reserve_ge b n a (fun h => False.elim (nz h))
  refine ⟨?_,len,?_,?_⟩
  · unfold reserve; split <;> exact high
  · intro hn; simp [reserve,hn]
  unfold reserve; split <;> simp [alignUp]

theorem front (req : Needs) (b : NativeFrame) (room : req.outgoing ≤ b.bytes)
    (bytes hidden : Nat) (mask : 8 ≤ req.temp → 8 ≤ bytes) :
    let a := reserve b (if req.indirect then 8 else 0) 8
    let d := reserve a.1 bytes 16
    let e := reserve d.1 hidden 8
    Front req req.outgoing a.2 d.2 e.2 (reserve e.1 0 8).1.bytes := by
  let a := reserve b (if req.indirect then 8 else 0) 8
  let d := reserve a.1 bytes 16
  let e := reserve d.1 hidden 8
  obtain ⟨a1,a2,a3,a4⟩ := place b (if req.indirect then 8 else 0) 8 (by decide)
  obtain ⟨d1,d2,d3,d4⟩ := place a.1 bytes 16 (by decide)
  obtain ⟨e1,e2,_⟩ := place d.1 hidden 8 (by decide)
  have last := (place e.1 0 8 (by decide)).2.1
  have target : req.indirect = true → a.2+8 = a.1.bytes := by
    intro h
    have := a3 (by simp [h])
    simpa only [a,h,↓reduceIte] using this
  refine ⟨Nat.le_trans room a1,?_,?_,?_,?_⟩
  · intro h
    rw [target h]
    exact ⟨a4,d1,Nat.le_trans d2 (Nat.le_trans e2 last)⟩
  · intro h
    have size := mask h
    have := d3 (by omega)
    dsimp only [a,d,e] at *
    omega
  · dsimp only [a,d,e] at *
    omega
  intro h
  rw [target h]
  exact Nat.le_trans d2 e1

theorem initial (req : Needs) (avx : Bool) :
    req.outgoing ≤ (reserve ⟨0,16,[],avx⟩ req.outgoing (max 16 req.outAlign)).1.bytes := by
  unfold reserve
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    exact Nat.zero_le _
  exact Nat.le_add_left ..

theorem large (req : Needs) (fn : MSSAFunc) (vec : Bool) (barrier : Nat)
    (h : 8 ≤ req.temp) :
    let bytes := if req.temp < 64 then req.temp else
      fn.alloc.foldl (fun n (x,_) => max n (4 * (RegAlloc.cls fn.classes x).bytes
        ArchId.x86_64.wordWidth)) req.temp
    8 ≤ max barrier (if vec then max 64 bytes else bytes) := by
  have ok := tempSize req fn h
  cases vec
  · exact Nat.le_trans ok (Nat.le_max_right ..)
  exact Nat.le_trans (Nat.le_trans ok (Nat.le_max_right _ _)) (Nat.le_max_right ..)
end LambekX86Proof.Flat.Stitch.Spill
