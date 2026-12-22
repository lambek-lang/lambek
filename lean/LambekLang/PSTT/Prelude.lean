import LambekLang.PSTT.CheckBase

namespace LambekLang.PSTT

/-- A closed statement with only Set parameters. The Lean name is fixed by
    the table, never supplied by a proof or resolved in the user's module. -/
structure PreludeEntry where
  name : String
  leanName : String
  typeParams : List String
  statement : PropExpr

def PreludeEntry.header (d : PreludeEntry) : Ast.GhostHeader :=
  ⟨true, d.name, d.typeParams.map fun x => (x, some "Set")⟩

namespace Prelude

private def mfName (n : String) := "LambekKexp.MfInitBase." ++ n

private def initEntry (n : String) (ps : Params) (p : Term) : PreludeEntry :=
  ⟨n, n, [], close ps [] p⟩

private def mfEntry (n : String) (ps : Params) (p : Term) : PreludeEntry :=
  ⟨n, mfName n, [], close ps [] p⟩

private def lit (n : Nat) : Term := .mk (.lit n) (.val .nat) []
private def bin (op : String) (x y : Term) := Term.prim op x.kind [x,y]
private def add (x y : Term) := bin "+" x y
private def sub (x y : Term) := bin "-" x y
private def mul (x y : Term) := bin "*" x y
private def div (x y : Term) := bin "/" x y
private def le (x y : Term) := form "<=" x y
private def lt (x y : Term) := form "<" x y
private def imp (x y : Term) := form "->" x y

private def order : List PreludeEntry :=
  let a := Term.var "a" .nat
  let b := Term.var "b" .nat
  let c := Term.var "c" .nat
  let one : Params := [("a",.nat)]
  let two := one ++ [("b",.nat)]
  let three := two ++ [("c",.nat)]
  let succ := Term.mk (.ctor "succ") (.val .nat) [a]
  [initEntry "Nat.le_refl" one (le a a),
   initEntry "Nat.zero_le" one (le (lit 0) a),
   initEntry "Nat.le_trans" three (imp (le a b) (imp (le b c) (le a c))),
   initEntry "Nat.lt_trans" three (imp (lt a b) (imp (lt b c) (lt a c))),
   initEntry "Nat.lt_of_le_of_lt" three (imp (le a b) (imp (lt b c) (lt a c))),
   initEntry "Nat.lt_of_lt_of_le" three (imp (lt a b) (imp (le b c) (lt a c))),
   mfEntry "Nat.le_of_lt" two (imp (lt a b) (le a b)),
   mfEntry "Nat.succ_le_of_lt" two (imp (lt a b) (le (add a (lit 1)) b)),
   initEntry "Nat.lt_of_succ_le" two (imp (le succ b) (lt a b)),
   mfEntry "Nat.lt_irrefl" one (neg (lt a a)),
   mfEntry "Nat.not_lt_of_le" two (imp (le b a) (neg (lt a b))),
   initEntry "Nat.not_lt_zero" one (neg (lt a (lit 0))),
   initEntry "Nat.zero_lt_succ" one (lt (lit 0) succ),
   mfEntry "Nat.eq_of_le_of_le" two (imp (le a b) (imp (le b a) (eqn a b))),
   initEntry "Nat.le_add_right" two (le a (add a b)),
   initEntry "Nat.le_add_left" two (le a (add b a)),
   mfEntry "Nat.lt_add_right" three (imp (lt a b) (lt a (add b c)))]

private def arithmetic : List PreludeEntry :=
  let a := Term.var "a" .nat
  let b := Term.var "b" .nat
  let c := Term.var "c" .nat
  let two : Params := [("a",.nat),("b",.nat)]
  let three := two ++ [("c",.nat)]
  -- In Init these four lemmas take the inequality before the addend.
  [initEntry "Nat.add_le_add_left" two
     (imp (le a b) (forallVar "c" .nat (le (add c a) (add c b)))),
   initEntry "Nat.add_le_add_right" two
     (imp (le a b) (forallVar "c" .nat (le (add a c) (add b c)))),
   initEntry "Nat.add_lt_add_left" two
     (imp (lt a b) (forallVar "c" .nat (lt (add c a) (add c b)))),
   initEntry "Nat.add_lt_add_right" two
     (imp (lt a b) (forallVar "c" .nat (lt (add a c) (add b c)))),
   initEntry "Nat.sub_le" two (le (sub a b) a),
   initEntry "Nat.add_comm" two (eqn (add a b) (add b a)),
   initEntry "Nat.add_assoc" three (eqn (add (add a b) c) (add a (add b c))),
   initEntry "Nat.mul_comm" two (eqn (mul a b) (mul b a)),
   initEntry "Nat.mul_add" three (eqn (mul a (add b c)) (add (mul a b) (mul a c))),
   mfEntry "Nat.add_sub_cancel" two (eqn (sub (add a b) b) a),
   mfEntry "Nat.sub_add_cancel" two (imp (le b a) (eqn (add (sub a b) b) a)),
   mfEntry "Nat.div_le_self" two (le (div a b) a),
   mfEntry "Nat.div_lt_of_lt" three (imp (lt a b) (lt (div a c) b)),
   mfEntry "Nat.div_lt_self" two (imp (lt (lit 0) a) (imp (lt (lit 1) b) (lt (div a b) a))),
   mfEntry "Nat.bsearch_mid" two (imp (lt a b) (lt (add a (div (sub b a) (lit 2))) b)),
   mfEntry "Nat.mod_le" two (le (bin "%" a b) a),
   mfEntry "Nat.mod_lt" two (imp (lt (lit 0) b) (lt (bin "%" a b) b))]

-- CheckExpr canonicalizes both nat and toNat to the primitive Nat.
private def toNat (x : Term) := Term.prim "Nat" (.val .nat) [x]

private def word (t : Ty) (name cast : String) (limit : Nat) : List PreludeEntry :=
  let a := Term.var "a" t
  let b := Term.var "b" t
  let n := Term.var "n" .nat
  let back := toNat (.prim cast (.val t) [n])
  let pair : Params := [("a",t),("b",t)]
  [mfEntry (name ++ ".toNat_lt") [("a",t)] (lt (toNat a) (lit limit)),
   mfEntry (name ++ ".toNat_ofNat_le") [("n",.nat)] (le back n),
   mfEntry (name ++ ".toNat_ofNat_eq") [("n",.nat)] (imp (lt n (lit limit)) (eqn back n)),
   mfEntry (name ++ ".shr_toNat_le") pair (le (toNat (bin ">>" a b)) (toNat a)),
   mfEntry (name ++ ".div_toNat_le") pair (le (toNat (div a b)) (toNat a))]

private def shrOne : PreludeEntry :=
  let a := Term.var "a" .u64
  let one := Term.prim "U64" (.val .u64) [lit 1]
  mfEntry "UInt64.shr_one_eq" [("a",.u64)] (eqn (toNat (bin ">>" a one)) (div (toNat a) (lit 2)))

private def wordCasts : List PreludeEntry :=
  let x := Term.var "x" .u64
  let y := Term.var "x" .u32
  let narrow := toNat (.prim "U32" (.val .u32) [x])
  let widen := toNat (.prim "U64" (.val .u64) [y])
  [mfEntry "UInt32.toNat_ofUInt64_le" [("x",.u64)] (le narrow (toNat x)),
   mfEntry "UInt32.toNat_ofUInt64_eq" [("x",.u64)] (imp (lt (toNat x) (lit 4294967296)) (eqn narrow (toNat x))),
   mfEntry "UInt64.toNat_ofUInt32_eq" [("x",.u32)] (eqn widen (toNat y))]

private def len (xs : Term) := Term.prim "len" (.val .nat) [xs]
private def append (x y : Term) := bin "append" x y
private def write (xs i v : Term) := Term.prim "set" xs.kind [xs,i,v]

private def generic (name : String) (ps : Params) (p : Term) : PreludeEntry :=
  ⟨name, mfName name, ["T"], close ps [] p⟩

private def sequences : List PreludeEntry :=
  let t := Ty.tvar "T"
  let s := Ty.seq t
  let xs := Term.var "xs" s
  let ys := Term.var "ys" s
  let zs := Term.var "zs" s
  let nil := Term.mk (.ctor "nil") (.val s) []
  let i := Term.var "i" .nat
  let j := Term.var "j" .nat
  let v := Term.var "v" t
  let updated := write xs i v
  let opt := Kind.val (.opt t)
  let pair : Params := [("xs",s),("ys",s)]
  let atI : Params := [("xs",s),("i",.nat),("v",t)]
  [generic "Seq.nil_append" [("xs",s)] (eqn (append nil xs) xs),
   generic "Seq.append_nil" [("xs",s)] (eqn (append xs nil) xs),
   generic "Seq.append_assoc" (pair ++ [("zs",s)])
     (eqn (append (append xs ys) zs) (append xs (append ys zs))),
   generic "Seq.length_append" pair (eqn (len (append xs ys)) (add (len xs) (len ys))),
   generic "Seq.length_set" atI (eqn (len updated) (len xs)),
   generic "Seq.getElem?_set_eq" atI (imp (lt i (len xs))
     (eqn (.prim "get?" opt [updated,i]) (.mk (.ctor "Some") opt [v]))),
   generic "Seq.getElem?_set_ne" [("xs",s),("i",.nat),("j",.nat),("v",t)] (imp (neg (eqn i j))
     (eqn (.prim "get?" opt [updated,j]) (.prim "get?" opt [xs,j])))]

-- Scalar index specializes getD at the element type and its zero default.
private def indices (t : Ty) (suffix : String) : List PreludeEntry :=
  let s := Ty.seq t
  let xs := Term.var "xs" s
  let i := Term.var "i" .nat
  let j := Term.var "j" .nat
  let v := Term.var "v" t
  let updated := write xs i v
  [⟨"Seq.index_set_eq_" ++ suffix, mfName "Seq.getD_set_eq", [],
     close [("xs",s),("i",.nat),("v",t)] [] (imp (lt i (len xs))
       (eqn (.prim "index" (.val t) [updated,i]) v))⟩,
   ⟨"Seq.index_set_ne_" ++ suffix, mfName "Seq.getD_set_ne", [],
     close [("xs",s),("i",.nat),("j",.nat),("v",t)] [] (imp (neg (eqn i j))
       (eqn (.prim "index" (.val t) [updated,j]) (.prim "index" (.val t) [xs,j])))⟩]

def entries : List PreludeEntry :=
  order ++ arithmetic ++ word .u32 "UInt32" "U32" 4294967296 ++
  word .u64 "UInt64" "U64" 18446744073709551616 ++ [shrOne] ++ wordCasts ++ sequences ++
  indices .nat "nat" ++ indices .u32 "u32" ++ indices .u64 "u64"

def lookup (name : String) : Option PreludeEntry := entries.find? (·.name == name)

end Prelude
end LambekLang.PSTT
