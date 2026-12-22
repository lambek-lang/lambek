import LambekX86Proof.ValFlatAnchoredCount
import LambekX86Proof.ValFlatAnchoredSuccessor

/-! The two subtrees of a join are numbered in emission order. The
continuation precedes the binder, whose site precedes the join body. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {a : Seed} {m : MSSAProg} {f : MSSAFunc} {prior : List Nat} {site j : Nat}
  {env : RegAlloc.Env} {body next : MSSAExpr} {ps : MPorts} {b n : RegAlloc.Tree}

def joinEnv (env : RegAlloc.Env) (j : Nat) (ps : MPorts) (body : MSSAExpr) : RegAlloc.Env :=
  {env with joins := env.joins.put j ⟨ps,(binder ps (analyze env body)).input⟩}

def joinPoint (n : RegAlloc.Tree) : Point := { liveOut := n.input, closed := true }

def Seed.cont (a : Seed) (n : RegAlloc.Tree) :=
  {a.child (joinPoint n) with locked := true}

def Seed.bind (a : Seed) (n : RegAlloc.Tree) :=
  {a.cont n with acc := (a.cont n).number n}

theorem Seed.At.splitJoin (loc : a.At m f (.node (joinPoint n) [n,b]) prior site) :
    (a.cont n).At m f n a.regions (site+1) ∧
    (a.bind n).At m f b a.regions (site+1+size n) := by
  have pre := loc.pre
  rw [Seed.number,numberTree.eq_def] at pre
  simp only [joinPoint,Bool.or_true,Bool.not_true,Bool.false_and] at pre
  change (numberArms a.caps a.regions true false a.depth (a.cont n).acc [n,b]).toList <+:
    liveness m.arch f at pre
  rw [numberArms,numberArms,numberArms] at pre
  have first : (a.cont n).acc.size = site+1 := by simp [Seed.cont,Seed.child,loc.index]
  have second : (a.bind n).acc.size = site+1+size n := by
    change ((a.cont n).number n).size = _
    rw [Seed.number,Live.number,first]
  refine ⟨⟨loc.clear,loc.bounds.2.1,first,loc.earlier,.inl rfl,?_⟩,
    ⟨loc.clear,loc.bounds.2.2.1,second,?_,.inl rfl,pre⟩⟩
  · exact List.IsPrefix.trans (tree a.caps a.regions true a.depth (a.bind n).acc b).1 pre
  intro i hit
  exact Nat.lt_of_lt_of_le (loc.earlier _ hit) (Nat.le_add_right ..)

def binderPt (ps : MPorts) (b : RegAlloc.Tree) : Point :=
  {defs := ps.map Prod.fst,liveOut := b.input}

theorem Here.join (pos : Here a m f env (.jp j ps body next) prior site)
    (ok : checkScalarExpr m next = true) :
    let b := analyze env body
    let extended := joinEnv env j ps body
    let n := analyze extended next
    let bp := binderPt ps b
    a.At m f (.node (joinPoint n) [n,binder ps b]) prior site ∧
    Here (a.cont n) m f extended next a.regions (site+1) ∧
    (a.bind n).At m f (.node bp [b]) a.regions (site+1+count next) ∧
    Here ((a.bind n).child bp) m f env body a.regions (site+1+count next+1) := by
  have loc := pos.toAt
  rw [analyze.eq_def] at loc
  let extended := joinEnv env j ps body
  let n := analyze extended next
  let b := analyze env body
  change a.At m f (.node (joinPoint n) [n,binder ps b]) prior site at loc
  obtain ⟨left,right⟩ := loc.splitJoin
  rw [show size n = count next from analysis extended next ok] at right
  change (a.bind n).At m f (.node (binderPt ps b) [b]) a.regions _ at right
  exact ⟨loc,⟨left,pos.arch,pos.cold,pos.bound⟩,right,
    right.child rfl rfl,pos.arch,pos.cold,pos.bound⟩

end LambekX86Proof.Flat.Stitch.Live
