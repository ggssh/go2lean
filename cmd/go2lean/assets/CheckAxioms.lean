/-
Fail if a theorem in the checked modules uses `sorry` or an axiom other than
the three standard axioms of Lean, or if a contract `F.spec` has no theorem
`F.correct`.

Run: lake env lean --run CheckAxioms.lean [module or file…]

It also lists the models of the library that the proofs reach and that are not
exact: a havoc (an unknown value) or an assumption (one behaviour that Go
permits, or a bound), by the registry `internal/libstatus/status.tsv` (issue
#558). That report does not fail the check: a proof holds under these. A
library helper that no translation uses yet ("not yet") is listed apart. The
registry is read from `internal/libstatus/status.tsv` under the current
directory or its parent, or the file named by `--status FILE`. `--all-status`
lists every row (by default at most 25 of each kind).

An argument that ends in `.lean` is a file, relative to the project root: the
module of `examples/abs/abs_gen.lean` is `examples.abs.abs_gen`. Another
argument is a module name, such as `Go2Lean`. The script imports them and
checks the declarations of these modules and of their submodules. With no
argument, it checks the files that go2lean makes next to the Go code: each
`*_gen.lean` and `*_proofs.lean` under the current directory, but not in a
directory whose name starts with a dot or is `vendor` or `testdata`.
-/
import Lean

open Lean

/-- The axioms that a proof can use. `bv_decide` and `native_decide` proofs add
native axioms; they are not in this list. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module of a file: one name part for each part of its path, without `.lean`. -/
def moduleOfFile (path : System.FilePath) : Name :=
  let parts := (path.withExtension "").components.filter (fun c => c != "." && c != "")
  parts.foldl Name.mkStr .anonymous

/-- The files that go2lean makes, under dir. -/
partial def go2leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if e.fileName.startsWith "." || e.fileName == "vendor" || e.fileName == "testdata" then
      continue
    if ← e.path.isDir then
      out := out ++ (← go2leanFiles e.path)
    else if e.fileName.endsWith "_gen.lean" || e.fileName.endsWith "_proofs.lean" then
      out := out.push e.path
  return out

/-- A row of the registry of the models of the library. -/
structure StatusRow where
  key : String
  status : String
  fidelity : String
  /-- The module of the Lean file: `State.lean` is `Go2Lean.State`. -/
  module : Name
  symbol : String
  reason : String
  deriving Inhabited

/-- Read the registry: tab separated key, status, fidelity, `File.lean:symbol` and
reason; `#` starts a comment. A rejected row has no model and is left out. -/
def parseStatus (text : String) : Array StatusRow := Id.run do
  let mut rows := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [key, status, fidelity, model, reason] =>
      match model.splitOn ":" with
      | [file, symbol] =>
        let path : String := String.ofList ((if file.endsWith ".lean" then file.toList.take (file.length - 5) else file.toList))
        let module := (path.splitOn "/").foldl Name.mkStr `Go2Lean
        rows := rows.push { key, status, fidelity, module, symbol, reason }
      | _ => pure ()
    | _ => pure ()
  return rows

/-- The file of the registry: the argument of `--status`, or the file under the
current directory (the root of the repository) or its parent (`lean/`). -/
def findStatus (explicit : Option String) : IO (Option System.FilePath) := do
  match explicit with
  | some f => return some f
  | none =>
    for c in ["internal/libstatus/status.tsv", "../internal/libstatus/status.tsv"] do
      if ← System.FilePath.pathExists c then return some c
    return none

/-- Does the constant `n` of module `m` have the name of the symbol? The symbol
is the last part of the name, with the namespaces that the file opens before it
(`Go2Lean.Std.bufferGrowIO` for `bufferGrowIO`). -/
def isSymbol (n : Name) (symbol : String) : Bool :=
  let s := n.toString
  s == symbol || s.endsWith ("." ++ symbol)

/-- The constants that a constant uses, in the modules of the library and of the
generated code only: a constant of Lean itself cannot use a model. -/
def libraryUses (env : Environment) (ci : ConstantInfo) : Array Name :=
  (ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]).filter fun c =>
    match env.getModuleIdxFor? c with
    | some i =>
      let root := (env.header.moduleNames[i.toNat]!).getRoot
      !(root == `Init || root == `Std || root == `Lean || root == `Lake)
    | none => false

/-- The constants of the models in `watch` that the constant `n` reaches. -/
partial def reachModels (env : Environment) (watch : NameMap Nat) (n : Name) : Array Nat := Id.run do
  let mut seen : NameHashSet := {}
  let mut stack := #[n]
  let mut out : Array Nat := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := watch.find? c then
      out := out.push i
    if let some ci := env.find? c then
      stack := stack ++ libraryUses env ci
  return out

def main (args : List String) : IO UInt32 := do
  let mut statusFile : Option String := none
  let mut allStatus := false
  let mut rest : List String := []
  let mut it := args
  while !it.isEmpty do
    match it with
    | "--status" :: f :: tl => statusFile := some f; it := tl
    | "--all-status" :: tl => allStatus := true; it := tl
    | a :: tl => rest := rest ++ [a]; it := tl
    | [] => pure ()
  let args := rest
  let roots ← if args.isEmpty then
      pure ((← go2leanFiles ".").toList.map moduleOfFile)
    else
      pure (args.map fun a => if a.endsWith ".lean" then moduleOfFile a else a.toName)
  if roots.isEmpty then
    IO.eprintln "no modules to check"
    return 1
  initSearchPath (← findSysroot)
  let imports : Array Import := (roots.map fun r => ({ module := r } : Import)).toArray
  let env ← importModules imports {} (trustLevel := 1024)
  -- A declaration is checked if its module is one of the roots or a submodule.
  let checked : Name → Bool := fun n =>
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      roots.any (·.isPrefixOf m)
    | none => false
  let isThm : ConstantInfo → Bool
    | .thmInfo _ => true
    | _ => false
  let thms := env.constants.toList.filterMap fun (n, ci) =>
    if isThm ci && !n.isInternalDetail && checked n then some n else none
  let mut bad := 0
  let mut trusted : Array Name := #[]
  for n in thms do
    let axs ← (collectAxioms n : CoreM (Array Name)).toIO'
      { fileName := "CheckAxioms", fileMap := default } { env }
    -- A trusted contract (//lean:trusted) is an axiom F.trusted. It is
    -- permitted, and listed below.
    for a in axs do
      if a.isStr && a.getString! == "trusted" && !trusted.contains a then
        trusted := trusted.push a
    let extra := axs.filter fun a => !allowedAxioms.contains a && !(a.isStr && a.getString! == "trusted")
    unless extra.isEmpty do
      IO.eprintln s!"{n} uses {extra.toList}"
      bad := bad + 1
  -- Each generated contract F.spec needs a proof F.correct.
  let specs := env.constants.toList.filterMap fun (n, ci) =>
    match ci with
    | .defnInfo _ =>
      if n.isStr && n.getString! == "spec" && checked n then some n else none
    | _ => none
  let mut unproved := 0
  for n in specs do
    let c := n.getPrefix ++ `correct
    -- A trusted contract has the axiom F.trusted instead of a proof.
    unless env.contains c || env.contains (n.getPrefix ++ `trusted) do
      IO.eprintln s!"{n} has no proof {c}"
      unproved := unproved + 1
  IO.println s!"checked {thms.length} theorems, {bad} with sorry or other axioms"
  -- The models of the library that the proofs reach (issue #558).
  match ← findStatus statusFile with
  | none => IO.println "no internal/libstatus/status.tsv: the models that the proofs reach are not listed"
  | some f =>
    let rows := parseStatus (← IO.FS.readFile f)
    let mut watch : NameMap Nat := {}
    for (n, ci) in env.constants.toList do
      match env.getModuleIdxFor? n with
      | some mi =>
        let m := env.header.moduleNames[mi.toNat]!
        if n.isInternalDetail || ci.isUnsafe then continue
        for h : i in [0:rows.size] do
          let r := rows[i]
          if r.module == m && isSymbol n r.symbol && r.fidelity != "exact" then
            watch := watch.insert n i
      | none => pure ()
    let mut theoremsOf : Array Nat := Array.replicate rows.size 0
    for n in thms do
      for i in (reachModels env watch n).toList.eraseDups do
        theoremsOf := theoremsOf.modify i (· + 1)
    -- One row can have several constants (a type and its helpers): count the
    -- theorems that reach any of them once.
    let report (title : String) (pick : StatusRow → Bool) : IO Unit := do
      let hit := (List.range rows.size).filter fun i => theoremsOf[i]! > 0 && pick rows[i]!
      unless hit.isEmpty do
        IO.println s!"{title}: {hit.length}"
        let shown := if allStatus then hit else hit.take 25
        for i in shown do
          let r := rows[i]!
          IO.println s!"  {r.key} ({theoremsOf[i]!} theorems): {r.reason}"
        if shown.length < hit.length then
          IO.println s!"  and {hit.length - shown.length} more (--all-status lists them)"
    report "the proofs rest on these havoc models (the value is unknown)" fun r => r.fidelity == "havoc"
    report "the proofs rest on these assumptions about Go" fun r => r.fidelity == "assumption" && r.status != "not yet"
    report "the proofs use these library helpers that no translation dispatches to yet (not a supported call)" fun r => r.status == "not yet"
  unless trusted.isEmpty do
    IO.println s!"the proofs trust these contracts (//lean:trusted): {trusted.toList}"
  IO.println s!"checked {specs.length} contracts, {unproved} without a proof"
  return if bad == 0 && unproved == 0 then 0 else 1
