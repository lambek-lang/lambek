import LambekLang.PSTT.DischargerFacts

namespace LambekLang.PSTT.Discharger

private def wordLitVal : Term → Option Nat
  | .mk (.lit k) (.val .u64) [] => if k < 18446744073709551616 then some k else none
  | .mk (.lit k) (.val .u32) [] => if k < 4294967296 then some k else none
  | .mk (.prim "U64") (.val .u64) [.mk (.lit k) (.val .nat) []] =>
    if k < 18446744073709551616 then some k else none
  | .mk (.prim "U32") (.val .u32) [.mk (.lit k) (.val .nat) []] =>
    if k < 4294967296 then some k else none
  | _ => none

private def wordRules (fuel : Nat) (db : DB) (x : Term) : Res DB := do
  match fuel with
  | 0 => return db
  | f + 1 =>
    let .val t := x.kind | return db
    unless t == .u32 || t == .u64 do return db
    let name := if t == .u32 then "UInt32." else "UInt64."
    let mut out ← insert db (← useLemma (name ++ "toNat_lt") [x])
    if let some k := wordLitVal x then
      out ← insert out (prove (eqn (nat x) (lit k)) .byDecide)
    match x with
    | .mk (.prim "+") _ [a, b] =>
      out ← wordRules f out a
      out ← wordRules f out b
      out ← insert out (← useLemma (name ++ "add_toNat_eq") [a, b])
      if let some k := wordLitVal b then
        let eqB := prove (eqn (nat b) (lit k)) .byDecide
        let fn := Term.mk (.lam .nat) (.val (.arrow .nat .nat))
          [Term.prim "+" (.val .nat) [nat a, .mk (.bound 0) (.val .nat) []]]
        let lhs := Term.prim "+" (.val .nat) [nat a, nat b]
        let rhs := Term.prim "+" (.val .nat) [nat a, lit k]
        out ← insert out (prove (eqn lhs rhs) (.congrArg fn) [eqB])
    | .mk (.prim "-") _ [a, b] =>
      out ← wordRules f out a
      out ← wordRules f out b
      out ← insert out (← useLemma (name ++ "sub_toNat_eq") [a, b])
      if let some k := wordLitVal b then
        let eqB := prove (eqn (nat b) (lit k)) .byDecide
        let fn := Term.mk (.lam .nat) (.val (.arrow .nat .nat))
          [Term.prim "-" (.val .nat) [nat a, .mk (.bound 0) (.val .nat) []]]
        let lhs := Term.prim "-" (.val .nat) [nat a, nat b]
        let rhs := Term.prim "-" (.val .nat) [nat a, lit k]
        out ← insert out (prove (eqn lhs rhs) (.congrArg fn) [eqB])
    | .mk (.prim ">>") _ [a, b] =>
      out ← wordRules f out a
      out ← insert out (← useLemma (name ++ "shr_toNat_le") [a, b])
      if t == .u64 then
        let one := Term.prim "U64" (.val .u64) [lit 1]
        if b == one || b == .mk (.lit 1) (.val .u64) [] then
          let h ← useLemma "UInt64.shr_one_eq" [a]
          if let .mk (.prim "-") _ [hi, lo] := a then
            out ← insert out (← useLemma "Nat.bsearch_mid" [nat lo, nat hi])
          if b == one then return ← insert out h
          let .mk (.prim "==") _ [_, rhs] ← Check.conclusion h | throw "bad shift signature"
          let shift := Term.prim ">>" a.kind [a, .mk (.bound 0) a.kind []]
          let fn := Term.mk (.lam .u64) (.val (.arrow .u64 .nat)) [nat shift]
          let cast := prove (eqn (nat x) (nat (.prim ">>" a.kind [a, one])))
            (.congrArg fn) [prove (eqn b one) .byDecide]
          out ← insert out (prove (eqn (nat x) rhs) .eqTrans [cast, h])
    | .mk (.prim "/") _ [a, b] =>
      out ← wordRules f out a
      out ← insert out (← useLemma (name ++ "div_toNat_le") [a, b])
    | .mk (.prim _) _ [a] =>
      if a.kind == .val .nat then
        out ← insert out (← useLemma (name ++ "toNat_ofNat_le") [a])
        out ← insert out (← useLemma (name ++ "toNat_ofNat_eq") [a])
      if t == .u32 && a.kind == .val .u64 then
        out ← wordRules f out a
        out ← insert out (← useLemma "UInt32.toNat_ofUInt64_le" [a])
        out ← insert out (← useLemma "UInt32.toNat_ofUInt64_eq" [a])
      if t == .u64 && a.kind == .val .u32 then
        out ← wordRules f out a
        out ← insert out (← useLemma "UInt64.toNat_ofUInt32_eq" [a])
    | _ => pure ()
    return out

private def seqRules (db : DB) (e : Term) : Res DB := do
  let .val (.seq t) := e.kind | return db
  let mut out := db
  match e with
  | .mk (.prim "set") _ [xs,i,v] =>
    out ← insert out (← useLemma "Seq.length_set" [xs,i,v] [] [t])
  | .mk (.prim "append") _ [xs,ys] =>
    out ← insert out (← useLemma "Seq.length_append" [xs,ys] [] [t])
    if xs matches .mk (.ctor "nil") .. then
      out ← insert out (← useLemma "Seq.nil_append" [ys] [] [t])
    if ys matches .mk (.ctor "nil") .. then
      out ← insert out (← useLemma "Seq.append_nil" [xs] [] [t])
    if let .mk (.prim "append") _ [a,b] := xs then
      out ← insert out (← useLemma "Seq.append_assoc" [a,b,ys] [] [t])
  | _ => pure ()
  return out

private def natRules (db : DB) (e : Term) : Res DB := do
  let mut out := db
  match e with
  | .mk (.prim "/") _ [a,b] =>
    out ← insert out (← useLemma "Nat.div_le_self" [a,b])
    out ← insert out (← useLemma "Nat.div_lt_self" [a,b])
    if let .mk (.prim "-") _ [hi, lo] := a then
      if b == lit 2 then out ← insert out (← useLemma "Nat.bsearch_mid" [lo, hi])
  | .mk (.prim "%") _ [a,b] =>
    out ← insert out (← useLemma "Nat.mod_le" [a,b])
    out ← insert out (← useLemma "Nat.mod_lt" [a,b])
  | .mk (.prim "-") _ [a,b] =>
    out ← insert out (← useLemma "Nat.sub_le" [a,b])
    if b == lit 1 then out ← insert out (← useLemma "Nat.sub_one_lt" [a])
    if let .mk (.prim "+") _ [x,y] := a then
      if y == b then out ← insert out (← useLemma "Nat.add_sub_cancel" [x,b])
  | .mk (.prim "+") _ [a,b] =>
    out ← insert out (← useLemma "Nat.le_add_right" [a,b])
    out ← insert out (← useLemma "Nat.le_add_left" [b,a])
    if b == lit 1 then out ← insert out (← useLemma "Nat.lt_add_one" [a])
    if let .mk (.prim "-") _ [x,y] := a then
      if y == b then out ← insert out (← useLemma "Nat.sub_add_cancel" [x,b])
    if let .mk (.prim "/") _ [.mk (.prim "-") _ [hi,lo],k] := b then
      if lo == a && k == lit 2 then out ← insert out (← useLemma "Nat.bsearch_mid" [a,hi])
  | .mk (.ctor "succ") _ [a] => out ← insert out (← useLemma "Nat.zero_lt_succ" [a])
  | _ => pure ()
  return out

private def wordNeZero (db : DB) (a b : Term) (h : Proof) (flip : Bool) : Res DB := do
  let .val t := a.kind | return db
  unless (t == .u64 || t == .u32) && wordLitVal b == some 0 do return db
  let cast := if t == .u64 then "U64" else "U32"
  let name := if t == .u64 then "UInt64.ne_zero_pos" else "UInt32.ne_zero_pos"
  let zeroW := Term.prim cast a.kind [lit 0]
  let mut neZero := h
  if flip then
    let p := eqn a b
    let x := "#nz0"
    neZero := prove (neg p) (.lam x) [prove (truth false) (.app none)
      [h, prove (eqn b a) .eqSymm [prove p (.var x)]]]
  if b != zeroW then
    let eqZ := prove (eqn b zeroW) .byDecide
    neZero := prove (neg (eqn a zeroW)) (.eqSubst true) [eqZ, neZero]
  insert db (← useLemma name [a] [neZero])

/-- Seed conditional rules as implications, leaving their guards to forward chaining. -/
def rules (db : DB) (ts : Array Term) : Res DB := do
  let mut out := db
  for (p, h) in db do
    if let .mk (.prim "->") _ [.mk (.prim "==") _ [a, b], .mk (.prim "false") _ []] := p then
      out ← wordNeZero out a b h false
      out ← wordNeZero out b a h true
  for e in ts do
    if e.kind == .val .nat then out ← natRules out e
    out ← seqRules out e
    match e with
    | .mk (.lit n) (.val .nat) [] =>
      for other in ts do
        if let .mk (.lit m) (.val .nat) [] := other then
          if n < m then out ← insert out (prove (lt e other) .byDecide)
    | .mk (.prim "Nat") _ [x] =>
      out ← wordRules 8 out x
    | .mk (.prim "<=") _ [a,b] =>
      if a.kind == .val .nat then
        if a == b then out ← insert out (← useLemma "Nat.le_refl" [a])
        out ← insert out (← useLemma "Nat.zero_le" [b])
    | .mk (.prim "<") _ [a, b] =>
      if a.kind == .val .nat then
        out ← insert out (← useLemma "Nat.zero_le" [a])
        if let .mk (.prim "/") (.val .nat) [x, k] := a then
          out ← insert out (← useLemma "Nat.div_lt_of_lt" [x, b, k])
    | _ => pure ()
  return out

private def offsets (db : DB) (ts : Array Term) : Res DB := do
  let mut out := db
  for (p, h) in db do
    if let .mk (.prim "<") _ [x, y] := p then
      if x == lit 0 && y.kind == .val .nat && (find out (le (lit 1) y)).isNone then
        let step ← useLemma "Nat.succ_le_of_lt" [lit 0, y] [h]
        let oneEq := prove (eqn (lit 1) (Term.prim "+" (.val .nat) [lit 0, lit 1])) .byDecide
        out ← insert out (prove (le (lit 1) y) .trans [oneEq, step])
  for e in ts do
    if let .mk (.prim "-") (.val .nat) [m, n] := e then
      if n == lit 1 then
        for (p, h) in db do
          if let .mk (.prim "<") _ [x, y] := p then
            if y == m && (find out (le x e)).isNone then
              out ← insert out (← useLemma "Nat.le_sub_one_of_lt" [x, y] [h])
      for other in ts do
        let .mk (.prim "-") (.val .nat) [m', n'] := other | continue
        if e == other || (find out (lt e other)).isSome then continue
        if m == m' then
          if let (some h1, some h2) := (find db (lt n' m), find db (lt n' n)) then
            out ← insert out (← useLemma "Nat.sub_lt_sub_left" [n', m, n] [h1, h2])
        else if n == n' then
          if let (some h1, some h2) := (find db (le n m), find db (lt m m')) then
            out ← insert out (← useLemma "Nat.sub_lt_sub_right" [n, m, m'] [h1, h2])
        else
          if let (some hLe, some hBase, some hLt) :=
              (find db (le n' n), find db (le n' m), find db (lt m m')) then
            let s1 ← useLemma "Nat.sub_le_sub_left" [m, n', n] [hLe]
            let s2 ← useLemma "Nat.sub_lt_sub_right" [n', m, m'] [hBase, hLt]
            out ← insert out (prove (lt e other) .trans [s1, s2])
          else if let (some hLe, some h1, some h2) :=
              (find db (le m m'), find db (lt n' m'), find db (lt n' n)) then
            let s1 ← useLemma "Nat.sub_le_sub_right" [n, m, m'] [hLe]
            let s2 ← useLemma "Nat.sub_lt_sub_left" [n', m', n] [h1, h2]
            out ← insert out (prove (lt e other) .trans [s1, s2])
      continue
    let .mk (.prim "+") (.val .nat) [a,b] := e | continue
    if b == lit 1 then
      for (p,h) in db do
        if let .mk (.prim "<") _ [x,y] := p then
          if x == a && (find out (le e y)).isNone then
            out ← insert out (← useLemma "Nat.succ_le_of_lt" [x,y] [h])
    for other in ts do
      let .mk (.prim "+") (.val .nat) [x,y] := other | continue
      if a != x && b != y then
        -- The intermediate x + b need not occur in the input.
        let strictL := find db (lt a x)
        let strictR := find db (lt b y)
        let some l := strictL.or (find db (le a x)) | continue
        let some r := strictR.or (find db (le b y)) | continue
        let strict := strictL.isSome || strictR.isSome
        let target := if strict then lt e other else le e other
        if (find out target).isSome then continue
        let left := if strictL.isSome then "Nat.add_lt_add_right" else "Nat.add_le_add_right"
        let right := if strictR.isSome then "Nat.add_lt_add_left" else "Nat.add_le_add_left"
        let h ← specializeProof (← useLemma left [a,x] [l]) b
        let k ← specializeProof (← useLemma right [b,y] [r]) x
        out ← insert out (prove target .trans [h,k])
        continue
      let (l,r,c,side) := if a == x then (b,y,a,"left") else (a,x,b,"right")
      for op in ["<","<="] do
        if (find out (form op e other)).isSome then continue
        if let some h := find db (form op l r) then
          let name := if op == "<" then "Nat.add_lt_add_" else "Nat.add_le_add_"
          out ← insert out (← specializeProof (← useLemma (name ++ side) [l,r] [h]) c)
  return out

/-- Congruence for one argument at a time. Abstract exactly that slot, even
    when the same term occurs in other slots of the application. -/
def congr (db : DB) (a b : Term) : Option Proof := do
  let .mk op (.val u) xs := a | none
  let .mk op' _ ys := b
  if op != op' || op.depth != 0 || a.kind != b.kind || xs.length != ys.length then none
  let mut args := xs
  let mut prev := a
  let mut h := prove (eqn a a) .eqRefl
  for x in xs, y in ys, i in [:xs.length] do
    if x == y then continue
    let k ← find db (eqn x y)
    let t ← x.ty.toOption
    if t.sortOf != .type then none
    let body := Term.mk op a.kind (args.set i (.mk (.bound 0) x.kind []))
    let fn := Term.mk (.lam t) (.val (.arrow t u)) [body]
    args := args.set i y
    let next := Term.mk op a.kind args
    let step := prove (eqn prev next) (.congrArg fn) [k]
    h := if prev == a then step else prove (eqn a next) .eqTrans [h,step]
    prev := next
  return h

def saturate (bits : Nat) (db : DB) (ts : Array Term) (goal : Term) : Res DB := do
  let mut out ← rules db ts
  let ts ← match terms out goal with
    | .ok expanded => pure expanded
    | .error _ => pure ts
  out ← rules out ts
  let mut start := 0
  for _ in [:24] do
    let endIdx := out.size
    out ← propagate bits start out ts
    out ← offsets out ts
    if (find out goal).isSome || (← contradiction out).isSome then break
    if out.any (fun (p,_) => p matches .mk (.prim "==") ..) then
      for a in ts do
        let .mk op _ (_::_) := a | continue
        for b in ts do
          let .mk op' _ _ := b
          if op != op' || a == b || (find out (eqn a b)).isSome then continue
          if let some h := congr out a b then out ← insert out h
    if out.size == endIdx then break
    start := endIdx
  return out

end LambekLang.PSTT.Discharger
