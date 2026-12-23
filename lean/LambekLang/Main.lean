import LambekLang.Lower
import LambekLang.PSTT.Discharger
import LambekLang.PSTT.EmitDeadArmKexp
import LambekLang.PSTT.EmitVC
import LambekLang.PSTT.FuncVC
import LambekLang.PSTT.ToKexp
import LambekText.PrintLirt
import LambekSpec.CodecBin

open LambekLang LambekSpec

private def usage := "lambek_lang FILE [--entry FN] [--emit lirt|lirb] [-o FILE] [--emit-plan FILE]
  [--fmt expand|clean] [--check-erasure] [--opt] [--check-spec] [--emit-vc DIR]
  [--emit-kexp FILE [--base-kexp FILE] [--import-kexp FILE]...]
  [--emit-dead-arm-kexp FILE --proof-base-kexp BASE_FILE [--cert-decl NAME]]
--cert-decl defaults to LbkSelfCert.cert.
--opt folds arithmetic literals before path construction. Consume plans with lambek build --no-opt."

private def flags : List String → Result (List (String × String))
  | [] => pure []
  | k :: rest => do
    let repeatable := ["--import-kexp"]
    let (v, xs) ← if ["--check-erasure", "--check-spec", "--opt"].contains k then do pure ("", ← flags rest) else do
      unless ["--entry", "--emit", "-o", "--emit-plan", "--fmt", "--emit-kexp", "--base-kexp",
          "--import-kexp", "--emit-vc", "--emit-dead-arm-kexp", "--proof-base-kexp",
          "--cert-decl"].contains k do
        throw usage
      let v :: tail := rest | throw s!"missing value for {k}"
      if v.isEmpty || v.startsWith "--" || v == "-o" then throw s!"missing value for {k}"
      pure (v, ← flags tail)
    if !repeatable.contains k && (xs.lookup k).isSome then throw s!"duplicate {k}"
    return (k, v) :: xs

private def planText (plan : Plan) : String :=
  String.join (plan.map fun (id, path, arm) =>
    let steps := if path.isEmpty then "-" else String.intercalate "," (path.map toString)
    s!"{id} {steps} {arm}\n")

-- Snapshot inference skips some runtime expressions. Check references under lexical binders.
private partial def ghostRef (gs env : List String) : Ast.Expr → Bool
  | .var x => gs.contains x && !env.contains x
  | .get p i => ghostRef gs env (.var p) || ghostRef gs env (.var i)
  | .unary _ a => ghostRef gs env a
  | .call f args => gs.contains f || args.any (ghostRef gs env)
  | .bin _ a b => ghostRef gs env a || ghostRef gs env b
  | _ => false

private partial def leaks (gs env : List String) (ss : List Ast.Stmt) : Bool := Id.run do
  let mut scope := env
  for .node cmd _ body in ss do
    let (es, locals) : List Ast.Expr × List String := match cmd with
      | .bind (x, _) e => ([e], [x])
      | .store p i e => ([.get p i, e], [])
      | .eval e | .ret (some e) | .test e | .inspect e => ([e], [])
      | .next es => (es, [])
      | .loop xs => (xs.map Prod.snd, xs.map (·.1.1))
      | .narrow (x, _) e p => ([e, .var p], [x])
      | .arm (some x) => ([], [x])
      | _ => ([], [])
    if es.any (ghostRef gs scope) || leaks gs (locals ++ scope) body then return true
    if cmd matches .bind .. then scope := locals ++ scope
  return false

private def distinctPaths (inputs outputs : List String) : IO Unit := do
  let keys ← (inputs ++ outputs).mapM fun s => do
    let p := System.FilePath.mk s
    if (← p.symlinkMetadata.toBaseIO).isOk then
      if outputs.contains s && (← p.metadata).numLinks > 1 then throw (IO.userError "hard-linked output")
      return ← IO.FS.realPath p
    return (← IO.FS.realPath (p.parent.getD ".")) / p.fileName.getD ""
  if keys.eraseDups.length != keys.length then throw (IO.userError "input and output paths must be distinct")

def main (args : List String) : IO Unit := do
  let file :: rest := args | throw (IO.userError usage)
  if file == "--help" then IO.println usage; return
  let opts ← IO.ofExcept (flags rest)
  let (out, plan) := (opts.lookup "-o", opts.lookup "--emit-plan")
  let (fmt, emit) := (opts.lookup "--fmt", opts.lookup "--emit")
  let (kexp, base) := (opts.lookup "--emit-kexp", opts.lookup "--base-kexp")
  let importFiles := opts.filterMap fun (k, v) => if k == "--import-kexp" then some v else none
  let (dead, proofBase) := (opts.lookup "--emit-dead-arm-kexp", opts.lookup "--proof-base-kexp")
  let certDecl := opts.lookup "--cert-decl"
  let (vc, entry) := (opts.lookup "--emit-vc", opts.lookup "--entry")
  let opt := (opts.lookup "--opt").isSome
  if base.isSome && kexp.isNone then throw (IO.userError "--base-kexp requires --emit-kexp")
  if !importFiles.isEmpty && (kexp.isNone || base.isNone) then
    throw (IO.userError "--import-kexp requires --emit-kexp and --base-kexp")
  if dead.isSome && proofBase.isNone then throw (IO.userError "--emit-dead-arm-kexp requires --proof-base-kexp")
  if proofBase.isSome && dead.isNone then throw (IO.userError "--proof-base-kexp requires --emit-dead-arm-kexp")
  if certDecl.isSome && dead.isNone then throw (IO.userError "--cert-decl requires --emit-dead-arm-kexp")
  if emit.any (!["lirt", "lirb"].contains ·) || fmt.any (!["expand", "clean"].contains ·) ||
      (fmt.isSome && (plan.isSome || emit.isSome)) then throw (IO.userError usage)
  let src ← IO.FS.readFile file
  let m ← IO.ofExcept (parse src (file.endsWith ".lbkc"))
  if file.endsWith ".lbkc" && (← IO.ofExcept (parse (formatExpand m))) != m then
    throw (IO.userError "expected explicit types and rails in .lbkc")
  if (opts.lookup "--check-erasure").isSome then
    IO.ofExcept (checkErasure src)
    if opts.length == 1 then IO.println "PASS"; return
  let inputs := file :: ([base, proofBase].filterMap id ++ importFiles)
  let outputs := [out, plan, kexp, dead].filterMap id
  if vc.isNone then distinctPaths inputs outputs
  let mut certified := none
  if (opts.lookup "--check-spec").isSome || kexp.isSome || vc.isSome || dead.isSome then
    let checked ← IO.ofExcept (PSTT.checkModule m >>= PSTT.Discharger.dischargeModule)
    let gs := (checked.specs.map (·.header.name) ++ checked.proofs.map (·.header.name) ++
               checked.quots.map (·.header.name)).removeAll (m.funcs.map (·.name))
    if m.funcs.any (fun f => leaks gs (f.params.map Prod.fst) f.body) then
      throw (IO.userError "ghost reference at runtime")
    let funcAudit ← IO.ofExcept (PSTT.FuncVC.verifyModule m checked)
    let pending := checked.proofs.countP (·.pending) + funcAudit.pending
    if kexp.isSome && importFiles.isEmpty && pending != 0 then
      throw (IO.userError "unresolved proof obligations")
    let mut files := []
    if let some dir := vc then
      let (lean, hol) ← IO.ofExcept (PSTT.emitAllVCs checked)
      let pkg := if m.pkg.isEmpty then "Lambek" else m.pkg.replace "." "_"
      let stem := (if pkg.startsWith "_" then "Pkg" else "") ++ pkg ++ "_VC"
      IO.FS.createDirAll dir
      files := [("lean", lean), ("thy", hol)].filterMap fun (ext, s) =>
        s.map fun text => (System.FilePath.mk dir / (stem ++ "." ++ ext), text)
      distinctPaths (dir :: inputs) (outputs ++ files.map (·.1.toString))
    if let (some path, some b) := (dead, proofBase) then
      let baseBytes ← IO.FS.readBinFile b
      let cert ← IO.ofExcept (PSTT.EmitDeadArmKexp.emitDeadArmKexp baseBytes m (entry.getD "main")
        (certDecl.getD "LbkSelfCert.cert") opt)
      certified := some (cert.prog, cert.names, cert.plan)
      IO.FS.writeBinFile path cert.kexp
    for (p, s) in files do IO.FS.writeFile p s
    if let some path := kexp then
      let (bytes, _) ← match base with
        | some b => do
          let baseBytes ← IO.FS.readBinFile b
          if importFiles.isEmpty then
            IO.ofExcept (PSTT.ToKexp.emitStandalone baseBytes checked)
          else
            let impBytes ← importFiles.mapM fun f => IO.FS.readBinFile (System.FilePath.mk f)
            IO.ofExcept (PSTT.ToKexp.emitStandaloneWithImports baseBytes impBytes checked)
        | none => IO.ofExcept (PSTT.ToKexp.emitDelta checked)
      IO.FS.writeBinFile path bytes
    if [emit, out, plan, fmt].all Option.isNone then
      if kexp.isNone && vc.isNone && dead.isNone then
        let floor := (checked.proofs.foldl (fun f p => f.join p.floor) PSTT.PolicyFloor.none).join
          ((checked.specs.foldl (fun f s => f.join s.floor) PSTT.PolicyFloor.none).join funcAudit.floor)
        let policy := match floor with | .none => "none" | .propext => "propext" | .constructive => "constructive" | .std => "std"
        IO.println s!"PASS (policy={policy}, pending={pending})"
      return
  let write := fun s => match out with | some p => IO.FS.writeFile p s | none => IO.print s
  if let some mode := fmt then
    let s := if mode == "expand" then formatExpand m else formatClean m
    IO.ofExcept (checkErasure s)
    write s
    return
  let (p, names, sites) ← match certified with
    | some result => pure result
    | none => IO.ofExcept (lower m (entry.getD "main") opt)
  if emit == some "lirb" then
    let bs := CodecBin.encodeProg p
    if let some path := out then IO.FS.writeBinFile path bs else (← IO.getStdout).write bs
  else write (LambekText.printLirt p names)
  if let some path := plan then IO.FS.writeFile path (planText sites)
