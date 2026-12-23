import LambekBackend.EmitWasm
import LambekBackend.SeedX86
import LambekBackend.SeedAArch64
import LambekLang.Lower
import LambekLang.PSTT.FuncVC
import LambekOracles.ParCompile
import LambekExtract.Emit
import LambekTool.CertQuote
import LambekSpec.Passes.CertMemOpt
import LambekSpec.CodecBin
import LambekText.PrintLirt
import LambekText.ReadProg
import LambekTool.SpecHash

namespace LambekTool
open LambekSpec LambekBackend LambekOracles System

private def usage := String.intercalate "\n" [
  "Usage: lambek <command> ...",
  "  build ((--module M | --file F.lean) --entry M.f | --lbk F.lbk [--entry FN] [--check-spec] | --ir F.lirt|F.lirb) -o FILE",
  "        [--backend native|llvm|wasm|seed] [--target x86_64|aarch64|arm64-darwin|armv6|thumbv8m|riscv32|wasm32]",
  "        [--board mps2-an505|qemu-virt-rv32|rp2350] [--uf2]",
  "        [--opt|--no-opt] [--no-symtab] [--arena]",
  "        [-j N|--jobs N]  (native, wasm, llvm, default 1)",
  "        [--dead-arms FILE] [--emit-obj]  (native only)",
  "        [--save-lirb FILE] [--lean-path DIR]...",
  "        [--cert-plan FILE --cert-decl NAME [--cert-conc] [--cert-mem-opt]]",
  "        [--cert-facts FILE --cert-facts-decl NAME]",
  "        [--kernel-bin FILE (--cert-mod MODULE [--olean-path DIR]... | --cert-kexp FILE)",
  "         [--cert-policy none|propext|constructive|std] [--kernel-threads 1|2|4|8]]",
  "  Both certificate modes require a kernel and one proof source.",
  "  Certificates cover the selected program after --opt or --no-opt (native, llvm, wasm).",
  "  --cert-conc permits threads and atomics. Facts cover the result of --cert-mem-opt.",
  "  Defaults for certificates are std and 1 thread. --dead-arms is incompatible.",
  "        [--emit-ll] [--opt-level O2|O3] [--runtime-dir DIR]  (LLVM / arm64-darwin)",
  "  verify F.lirt|F.lirb",
  "  print F.lirt|F.lirb [-o FILE]",
  "  convert F.lirt|F.lirb -o FILE [--to lirt|lirb]",
  "  audit MODULE --kernel-bin FILE [--policy std|propext|constructive|none|allow-all]",
  "        [--threads 1|2|4|8] [--olean-path DIR]...",
  "Defaults: native, x86_64 (wasm32 for wasm), --opt, LLVM O3.",
  "LLVM runtime lookup: --runtime-dir, LAMBEK_RUNTIME_DIR, package runtime/."
]

private abbrev Flags := List (String × String)

private def parseFlags (values switches : List String) (repeatable : List String := [])
    (args : List String) : Except String Flags := go [] args
where
  go (acc : Flags) : List String → Except String Flags
    | [] => pure acc.reverse
    | flag :: rest => do
      let flag := if flag == "-j" then "--jobs" else flag
      if !repeatable.contains flag && (acc.lookup flag).isSome then throw s!"duplicate {flag}"
      if switches.contains flag then go ((flag, "") :: acc) rest
      else
        unless values.contains flag do throw s!"unknown argument {flag}"
        let value :: tail := rest | throw s!"missing value for {flag}"
        if value.isEmpty || value.startsWith "-" then throw s!"missing value for {flag}"
        go ((flag, value) :: acc) tail

private def required (flags : Flags) (key : String) : Except String String := do
  let some value := flags.lookup key | throw s!"missing {key}"
  return value

private def readVerified (path : FilePath) : IO Prog := do
  let p ← LambekText.readProgFile path
  IO.ofExcept (verifyProg p)
  return p

private def writeExecutable (out : FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.writeBinFile out bytes
  IO.setAccessRights out {
    user := { read := true, write := true, execution := true }
    group := { read := true, execution := true }
    other := { read := true, execution := true } }

private def verify (path : FilePath) : IO Unit := do
  let p ← readVerified path
  let solo := !p.usesThreads && !p.usesAtomics
  IO.println s!"OK: {p.funcs.length} funcs, {p.statics.length} statics, solo={solo}"

private def printCmd (src : FilePath) (args : List String) : IO Unit := do
  let flags ← IO.ofExcept (parseFlags ["-o"] [] [] args)
  let p ← readVerified src
  let text := LambekText.printLirt p
  match flags.lookup "-o" with
  | some out =>
    if src == FilePath.mk out then throw (IO.userError "input and output paths coincide")
    IO.FS.writeFile out text
  | none => IO.print text

private def convert (src : FilePath) (args : List String) : IO Unit := do
  let flags ← IO.ofExcept (parseFlags ["-o", "--to"] [] [] args)
  let out : FilePath ← IO.ofExcept (required flags "-o")
  if src == out then throw (IO.userError "input and output paths coincide")
  let p ← readVerified src
  match flags.lookup "--to" <|> out.extension with
  | some "lirt" => IO.FS.writeFile out (LambekText.printLirt p)
  | some "lirb" => IO.FS.writeBinFile out (CodecBin.encodeProg p)
  | _ => throw (IO.userError "expected .lirt or .lirb output, or --to lirt|lirb")

private inductive Source where
  | ir (path : FilePath)
  | lbk (path : FilePath) (entry : String) (checkSpec : Bool) (opt : Bool)
  | mod (name entry : Lean.Name) (paths : SearchPath) (arena : Bool)
  | file (path : FilePath) (entry : Lean.Name) (paths : SearchPath) (arena : Bool)

private def parseSource (flags : Flags) : Except String Source := do
  let paths := flags.filterMap fun (k, v) => if k == "--lean-path" then some (FilePath.mk v) else none
  let entry := flags.lookup "--entry"
  let arena := (flags.lookup "--arena").isSome
  let checkSpec := (flags.lookup "--check-spec").isSome
  let opt := (flags.lookup "--no-opt").isNone
  if checkSpec && (flags.lookup "--lbk").isNone then
    throw "--check-spec requires --lbk"
  match flags.lookup "--ir", flags.lookup "--lbk", flags.lookup "--module", flags.lookup "--file" with
  | some path, none, none, none =>
    if entry.isSome || !paths.isEmpty || arena then
      throw "--entry, --lean-path and --arena require Lean or .lbk input"
    return .ir path
  | none, some path, none, none =>
    if !paths.isEmpty || arena then
      throw "--lean-path and --arena require Lean input"
    return .lbk path (entry.getD "main") checkSpec opt
  | none, none, some m, none => return .mod m.toName (← required flags "--entry").toName paths arena
  | none, none, none, some path => return .file path (← required flags "--entry").toName paths arena
  | _, _, _, _ => throw "choose exactly one of --module, --file, --lbk and --ir"

private def Source.load : Source → IO Prog
  | .ir path => readVerified path
  | .lbk path entry checkSpec opt => do
    let src ← IO.FS.readFile path
    IO.ofExcept (LambekLang.checkErasure src)
    let m ← IO.ofExcept (LambekLang.parse src (path.toString.endsWith ".lbkc"))
    IO.ofExcept (LambekLang.PSTT.Check.runtimeBoundary m)
    if checkSpec then
      let checked ← IO.ofExcept (LambekLang.PSTT.checkModule m >>= LambekLang.PSTT.Discharger.dischargeModule)
      discard <| IO.ofExcept (LambekLang.PSTT.FuncVC.verifyModule m checked)
    let (p, _, _) ← IO.ofExcept (LambekLang.lower m entry opt)
    return p
  | .mod name entry paths arena => do
    IO.ofExcept (← LambekExtract.loadModule name paths (LambekExtract.extractProg entry false arena))
  | .file path entry paths arena => do
    IO.ofExcept (← LambekExtract.loadFile path paths (LambekExtract.extractProg entry false arena))

private inductive Backend where
  | native (arch : ArchId) (jobs : Nat) (symtab : Bool) (dead : Option FilePath)
      (board : Option BoardConfig) (uf2 : Bool)
  | nativeDarwinA64 (jobs : Nat) (symtab : Bool) (dead : Option FilePath)
      (runtimeDir : Option FilePath) (emitObj : Bool)
  | seed (arch : ArchId) (symtab : Bool)
  | wasm (jobs : Nat)
  | llvm (arch : LambekEmit.TargetArch) (jobs : Nat) (level : String)
      (runtimeDir : Option FilePath) (emitLL : Bool)

private def parseBackend (flags : Flags) : Except String Backend := do
  let backend := (flags.lookup "--backend").getD "native"
  let target := (flags.lookup "--target").getD (if backend == "wasm" then "wasm32" else "x86_64")
  let board := flags.lookup "--board"
  let uf2 := (flags.lookup "--uf2").isSome
  if (board.isSome || uf2) && (backend != "native" || !["thumbv8m","riscv32"].contains target) then
    throw "--board and --uf2 require a bare-metal native target"
  let level := flags.lookup "--opt-level"
  let dir := flags.lookup "--runtime-dir"
  let emitLL := (flags.lookup "--emit-ll").isSome
  let emitObj := (flags.lookup "--emit-obj").isSome
  let count := flags.lookup "--jobs"
  let dead := (flags.lookup "--dead-arms").map FilePath.mk
  let symtab := (flags.lookup "--no-symtab").isNone
  if backend == "seed" && count.isSome then
    throw "--jobs requires --backend native, wasm or llvm"
  if backend != "native" && (dead.isSome || emitObj) then
    throw "--dead-arms and --emit-obj require --backend native"
  if backend != "native" && backend != "seed" && !symtab then
    throw "--no-symtab requires --backend native or --backend seed"
  let jobs ← ParCompile.parseJobs (count.getD "1")
  if backend != "llvm" && (level.isSome || emitLL) then
    throw "--emit-ll and --opt-level require --backend llvm"
  if backend != "llvm" && !(backend == "native" && (target == "arm64-darwin" || target == "aarch64-darwin")) && dir.isSome then
    throw "--runtime-dir requires --backend llvm or --target arm64-darwin"
  match backend, target with
  | "wasm", "wasm32" => return .wasm jobs
  | "native", "x86_64" => return .native .x86_64 jobs symtab dead none false
  | "native", "aarch64" => return .native .aarch64 jobs symtab dead none false
  | "native", "armv6" => return .native .armv6 jobs symtab dead none false
  | "native", "thumbv8m" | "native", "riscv32" =>
    let arch := if target == "thumbv8m" then ArchId.thumbv8m else .riscv32
    return .native arch jobs symtab dead (← ParCompile.parseBoard arch board uf2) uf2
  | "native", "arm64-darwin" | "native", "aarch64-darwin" =>
    return .nativeDarwinA64 jobs symtab dead (dir.map FilePath.mk) emitObj
  | "seed", "x86_64" => return .seed .x86_64 symtab
  | "seed", "aarch64" => return .seed .aarch64 symtab
  | "llvm", "x86_64" | "llvm", "aarch64" | "llvm", "arm64-darwin" | "llvm", "aarch64-darwin" =>
    let level := level.getD "O3"
    unless level == "O2" || level == "O3" do throw "expected --opt-level O2|O3"
    let arch := match target with
      | "x86_64" => LambekEmit.TargetArch.x86_64
      | "aarch64" => .aarch64
      | _ => .aarch64Darwin
    return .llvm arch jobs level (dir.map FilePath.mk) emitLL
  | _, _ => throw s!"unsupported backend/target: {backend}/{target}"

private def runtimeFile (arch : LambekEmit.TargetArch) (dir : Option FilePath) : IO FilePath := do
  let name := match arch with
    | .x86_64 => "llvm_rt_x86_64.s"
    | .aarch64 => "llvm_rt_aarch64.s"
    | .aarch64Darwin => "llvm_rt_darwin_arm64.c"
  let override := dir <|> (← IO.getEnv "LAMBEK_RUNTIME_DIR").map FilePath.mk
  -- Lake builds dependency executables in the dependency's .lake/build/bin.
  let bin ← IO.appDir
  let dirs := match override with
    | some path => [path]
    | none => [bin / "../../.." / "runtime", bin / ".." / "runtime"]
  for root in dirs do
    let path := root / name
    if ← path.pathExists then return ← IO.FS.realPath path
  throw (IO.userError s!"cannot find {name} in {dirs}, use --runtime-dir")

private def buildLLVM (p : Prog) (arch : LambekEmit.TargetArch) (level : String)
    (dir : Option FilePath) (emitLL : Bool) (out : FilePath)
    (certLive : LambekEmit.CertLivePlan := []) (certFacts : RichFacts.CertProgFacts := []) :
    IO Unit := do
  let ir ← IO.ofExcept (LambekEmit.emitLLVM p arch certLive certFacts)
  if emitLL then
    IO.FS.writeFile out ir
    return
  let runtime ← runtimeFile arch dir
  IO.FS.withTempDir fun tmp => do
    let ll := tmp / "program.ll"
    IO.FS.writeFile ll ir
    let (cmd, args) ← if arch.isDarwin then
      pure ("clang", #[s!"--target={arch.triple}", "-Wno-override-module", s!"-{level}",
        "-mcpu=apple-m1", ll.toString, runtime.toString, "-o", out.toString])
    else do
      let lld := (← Lean.findSysroot) / "bin" / "ld.lld"
      let linker := if ← lld.pathExists then s!"--ld-path={lld}" else "-fuse-ld=lld"
      let flags := match arch with
        | .x86_64 => #["-mcx16"]
        | .aarch64 => #["-march=armv8-a", "-mno-outline-atomics",
                        "-Wl,-z,max-page-size=0x10000,-z,common-page-size=0x10000"]
        | .aarch64Darwin => #[]
      pure ("clang", #[s!"--target={arch.triple}", s!"-{level}", "-static", "-nostdlib", linker] ++
        flags ++ #[ll.toString, runtime.toString, "-o", out.toString])
    let code ← (← IO.Process.spawn { cmd, args }).wait
    if code != 0 then throw (IO.userError s!"{cmd} exited with code {code}")

private def buildNativeDarwinA64 (obj : ByteArray) (dir : Option FilePath) (emitObj : Bool)
    (out : FilePath) : IO Unit := do
  if emitObj then
    IO.FS.writeBinFile out obj
    return
  let runtime ← runtimeFile .aarch64Darwin dir
  IO.FS.withTempDir fun tmp => do
    let objFile := tmp / "program.o"
    IO.FS.writeBinFile objFile obj
    let args := #["-O2", objFile.toString, runtime.toString, "-o", out.toString]
    let code ← (← IO.Process.spawn { cmd := "cc", args }).wait
    if code != 0 then throw (IO.userError s!"cc exited with code {code}")

private def parseDead (s : String) : Except String DeadSites := do
  let mut out := #[]
  for (line, i) in (s.splitOn "\n").zipIdx do
    let row := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty)
    if row.isEmpty then continue
    let [some f, some b, some a] := row.map String.toNat?
      | throw s!"invalid dead arm on line {i + 1}"
    out := out.push (f, b, a)
  return out.toList

private def parsePath (path : String) : Option (List Nat) :=
  if path == "-" then some [] else (path.splitOn ",").mapM String.toNat?

private def parseCert (s : String) : Except String CertLivePlan := do
  let mut out := #[]
  for (line, i) in (s.splitOn "\n").zipIdx do
    let row := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty)
    if row.isEmpty then continue
    let err := s!"invalid certificate site on line {i + 1}"
    let [fn, path, arm] := row | throw err
    let some f := fn.toNat? | throw err
    let some a := arm.toNat? | throw err
    let some steps := parsePath path | throw err
    out := out.push (f, steps, a)
  return out.toList

private def parseFact : List String → Option LambekProof.CertFactSite
  | tag :: fn :: path :: reg :: args => do
    let f ← fn.toNat?
    let steps ← parsePath path
    let r ← reg.toNat?
    match tag, args with
    | "nowrap", [kind] =>
      let k : LambekProof.ArithWrapKind ← match kind with
        | "nuw" => some .nuw
        | "nsw" => some .nsw
        | "both" => some .both
        | _ => none
      return .noWrap f steps r k
    | "align", [n] => return .align f steps r (← n.toNat?)
    | "range", [lo, hi] => return .range f steps r (← lo.toNat?) (← hi.toNat?)
    | _, _ => none
  | _ => none

private def parseCertFacts (s : String) : Except String LambekProof.CertFactPlan := do
  let mut out := #[]
  for (line, i) in (s.splitOn "\n").zipIdx do
    let row := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty)
    if row.isEmpty then continue
    let some site := parseFact row | throw s!"invalid certificate fact on line {i + 1}"
    out := out.push site
  return out.toList

private def kernelPaths (flags : Flags) : Array String :=
  let paths := flags.filterMap fun (k, v) => if k == "--olean-path" then some v else none
  if paths.isEmpty then #[] else #["--olean-path", String.intercalate ":" paths]

private def certificateSource (flags : Flags) : Except String (Array String) := do
  match flags.lookup "--cert-mod", flags.lookup "--cert-kexp" with
  | some mod, none => return (kernelPaths flags).push mod
  | none, some file =>
    if (flags.lookup "--olean-path").isSome then throw "--olean-path requires --cert-mod"
    return #["--kexp", file]
  | _, _ => throw "choose exactly one of --cert-mod and --cert-kexp"

private structure CertifiedInput where
  prog : Prog
  plan : CertLivePlan := []
  facts : RichFacts.CertProgFacts := []
  runOpt : Bool := false

/-- Only ordinary builds defer optimization to the backend. Even empty plans
and fact lists must bind to the exact program at the point of use. -/
private def certifiedPlan (flags : Flags) (backend : Backend) (p : Prog) (opt : Bool) :
    IO CertifiedInput := do
  let planFile := flags.lookup "--cert-plan"
  let factFile := flags.lookup "--cert-facts"
  let conc := (flags.lookup "--cert-conc").isSome
  let memOpt := (flags.lookup "--cert-mem-opt").isSome
  if planFile.isNone && (conc || memOpt || (flags.lookup "--cert-decl").isSome) then
    throw (IO.userError "branch certificate flags require --cert-plan")
  if factFile.isNone && (flags.lookup "--cert-facts-decl").isSome then
    throw (IO.userError "--cert-facts-decl requires --cert-facts")
  if planFile.isNone && factFile.isNone then
    if flags.any (fun (k, _) => k.startsWith "--cert-" || k.startsWith "--kernel-" || k == "--olean-path") then
      throw (IO.userError "certificate flags require --cert-plan or --cert-facts")
    return {prog := p, runOpt := opt}
  let mode := if planFile.isSome then "--cert-plan" else "--cert-facts"
  if let .seed .. := backend then
    throw (IO.userError s!"{mode} requires --backend native, llvm, or wasm")
  if (flags.lookup "--dead-arms").isSome then
    throw (IO.userError s!"cannot combine --dead-arms with {mode}")
  let source ← IO.ofExcept (certificateSource flags)
  let arms ← planFile.mapM fun file => do
    pure (file, ← IO.ofExcept (required flags "--cert-decl"))
  let values ← factFile.mapM fun file => do
    pure (file, ← IO.ofExcept (required flags "--cert-facts-decl"))
  let bin ← IO.ofExcept (required flags "--kernel-bin")
  let policy := (flags.lookup "--cert-policy").getD "std"
  let policyId ← match policy with
    | "none" => pure LambekKernel.Kexp.policyNoAxioms
    | "propext" => pure LambekKernel.Kexp.policyStrictPropext
    | "constructive" => pure LambekKernel.Kexp.policyConstructive
    | "std" => pure LambekKernel.Kexp.policyStdAxioms
    | _ => throw (IO.userError "expected --cert-policy none|propext|constructive|std")
  let threads := (flags.lookup "--kernel-threads").getD "1"
  unless ["1", "2", "4", "8"].contains threads do
    throw (IO.userError "expected --kernel-threads 1|2|4|8")
  IO.ofExcept (verifyProg p)
  if planFile.isSome && !conc && (p.usesThreads || p.usesAtomics || p.hasExtern) then
    throw (IO.userError "--cert-plan requires a closed Solo program without threads, atomics or externs")
  if p.hasExtern then throw (IO.userError s!"{mode} requires a closed program without externs")
  let auditBundle := fun (specRoot : Option String) (specHash : String) (decl : String)
      (bytes : ByteArray) => IO.FS.withTempDir fun tmp => do
    let expect := tmp / "expect.kexp"
    IO.FS.writeBinFile expect bytes
    let rootArgs := match specRoot with
      | none => #[]
      | some r => #["--spec-root", r]
    let args := #["--policy", policy, "--threads", threads, "--cert-decl", decl,
      "--cert-expect", expect.toString, "--spec-hash", specHash] ++ rootArgs ++ source
    let result ← IO.Process.output { cmd := bin, args }
    if result.exitCode != 0 then
      let detail := if result.stderr.isEmpty then "" else s!"\n{result.stderr.trimAscii}"
      throw (IO.userError s!"kernel rejected {decl} (exit {result.exitCode}){detail}")
  let q := if opt then Passes.fullOptProg p else p
  let (q, plan) ← match arms with
    | none => pure (q, [])
    | some (file, decl) => do
      let plan ← IO.ofExcept (parseCert (← IO.FS.readFile file))
      if conc then
        auditBundle (some "LambekProof.ConcDeadArmBundle") SpecHash.expectedConcSpecHash decl
          (← IO.ofExcept (LambekKexp.encodeConcDeadArmBundleExpect q plan policyId))
      else
        auditBundle none SpecHash.expectedSpecHash decl
          (← IO.ofExcept (LambekKexp.encodeClosedDeadArmBundleExpect q plan policyId))
      pure (if memOpt then Passes.certMemOptWithPlan q plan else (q, plan))
  -- Memory replay transports branch paths only. Bind facts independently
  -- to the final SSA program so no stale path or register can be reused.
  let some (file, decl) := values | return {prog := q, plan}
  let facts ← IO.ofExcept (parseCertFacts (← IO.FS.readFile file))
  auditBundle (some "LambekProof.ClosedCertFactBundle") SpecHash.expectedFactsSpecHash decl
    (← IO.ofExcept (LambekKexp.encodeClosedCertFactBundleExpect q facts policyId))
  let some (_, rows) := RichFacts.extractCertProgFacts q facts
    | throw (IO.userError "invalid certificate fact sites")
  return {prog := q, plan, facts := rows}

private def build (args : List String) : IO Unit := do
  let flags ← IO.ofExcept (parseFlags ["--ir", "--lbk", "--module", "--file", "--entry", "--lean-path",
    "--backend", "--target", "--board", "-o", "--save-lirb", "--opt-level", "--runtime-dir", "--jobs",
    "--dead-arms", "--cert-plan", "--cert-mod", "--cert-kexp", "--cert-decl", "--kernel-bin",
    "--cert-policy", "--kernel-threads", "--olean-path", "--cert-facts", "--cert-facts-decl"]
    ["--opt", "--no-opt", "--uf2", "--no-symtab", "--arena", "--emit-ll", "--emit-obj",
     "--cert-conc", "--cert-mem-opt", "--check-spec"] ["--lean-path", "--olean-path"] args)
  let src ← IO.ofExcept (parseSource flags)
  let backend ← IO.ofExcept (parseBackend flags)
  let out : FilePath ← IO.ofExcept (required flags "-o")
  let save := (flags.lookup "--save-lirb").map FilePath.mk
  let opt := (flags.lookup "--no-opt").isNone
  if !opt && (flags.lookup "--opt").isSome then throw (IO.userError "conflicting optimization flags")
  if save == some out then throw (IO.userError "--save-lirb and -o paths coincide")
  match src with
  | .file path .. | .ir path | .lbk path .. =>
    if path == out || save == some path then throw (IO.userError "input and output paths coincide")
  | .mod .. => pure ()
  let nativeArch := match backend with
    | .native arch .. => some arch
    | .nativeDarwinA64 .. => some ArchId.aarch64
    | _ => none
  let source ← match src with
    | .ir path =>
      -- Certified builds verify below. ParCompile verifies before optimization or lowering.
      let verifiesInBackend := match backend with
        | .seed .. => false
        | .wasm .. | .llvm .. => opt
        | _ => true
      if (flags.lookup "--cert-plan").isSome || (flags.lookup "--cert-facts").isSome ||
          (verifiesInBackend && save.isNone) then
        LambekText.readProgFile path
      else readVerified path
    | _ => src.load
  if let some arch := nativeArch then
    unless source.wordWidth == arch.wordWidth do
      throw (IO.userError "program word width does not match target")
  let ⟨p, certLive, certFacts, runOpt⟩ ← certifiedPlan flags backend source opt
  -- Save the verified source before backend-specific optimization, so it can be replayed.
  if let some path := save then IO.FS.writeBinFile path (CodecBin.encodeProg source)
  let optimize := fun (jobs : Nat) =>
    if runOpt then IO.ofExcept (ParCompile.optimize jobs p certLive) else pure (p, certLive)
  match backend with
  | .native arch jobs symtab deadFile board uf2 =>
    let dead ← match deadFile with
      | none => pure []
      | some path => do IO.ofExcept (parseDead (← IO.FS.readFile path))
    let bytes ← IO.ofExcept (ParCompile.image jobs arch p dead runOpt symtab certLive board uf2)
    if uf2 then IO.FS.writeBinFile out bytes else writeExecutable out bytes
  | .nativeDarwinA64 jobs symtab deadFile dir emitObj =>
    let dead ← match deadFile with
      | none => pure []
      | some path => do IO.ofExcept (parseDead (← IO.FS.readFile path))
    let obj ← IO.ofExcept (ParCompile.imageDarwinA64 jobs p dead runOpt symtab certLive)
    buildNativeDarwinA64 obj dir emitObj out
  | .seed arch symtab =>
    let bytes ← IO.ofExcept <| match arch with
      | .x86_64 => do emitElf64 (← lowerSeedX86 p) symtab
      | .aarch64 => do emitElf64A64 (← lowerSeedAArch64 p) symtab
      | .thumbv8m | .riscv32 | .armv6 => .error "seed backend supports only x86_64 and aarch64"
    writeExecutable out bytes
  | .wasm jobs =>
    let (q, cert) ← optimize jobs
    let bytes ← IO.ofExcept (emitWasmBytes q cert)
    IO.FS.writeBinFile out bytes
  | .llvm arch jobs level dir emitLL =>
    let (q, cert) ← optimize jobs
    buildLLVM q arch level dir emitLL out cert certFacts

private def audit (mod : String) (args : List String) : IO Unit := do
  let flags ← IO.ofExcept (parseFlags ["--policy", "--kernel-bin", "--threads", "--olean-path"]
    [] ["--olean-path"] args)
  let pol := (flags.lookup "--policy").getD "std"
  unless ["std", "propext", "constructive", "none", "allow-all"].contains pol do
    throw (IO.userError s!"unknown policy {pol}")
  let threads := (flags.lookup "--threads").getD "1"
  unless ["1", "2", "4", "8"].contains threads do
    throw (IO.userError "expected --threads 1|2|4|8")
  let bin ← IO.ofExcept (required flags "--kernel-bin")
  let kargs := (#["--policy", pol, "--threads", threads, "--bench"] ++ kernelPaths flags).push mod
  let out ← IO.Process.output { cmd := bin, args := kargs }
  if out.exitCode != 0 then
    throw (IO.userError s!"kernel rejected {mod} (exit {out.exitCode})")
  let lines := out.stdout.trimAscii.toString.splitOn "\n" |>.filter (!·.isEmpty)
  let [nanos, decls] := lines
    | throw (IO.userError s!"unexpected kernel output: {out.stdout}")
  IO.println s!"OK: {mod} ({pol}, {threads}T), {decls} decls, {nanos} ns"

def run : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | "build" :: args => build args
  | ["verify", src] => verify src
  | "print" :: src :: args => printCmd src args
  | "convert" :: src :: args => convert src args
  | "audit" :: mod :: args => audit mod args
  | _ => throw (IO.userError usage)

end LambekTool

def main (args : List String) : IO UInt32 := do
  try
    LambekTool.run args
    return 0
  catch err =>
    IO.eprintln s!"lambek: {err}"
    return 1
