import Lean
open Lean

/-- Reads identifiers from the standard input, one per line, and prints those
that Lean reads as a constant or a namespace of the environment of a generated model (`import
Go2Lean`, `open Go2Lean Std.WP`, no namespace). The test of
`LeanReservedNames` (cmd/go2lean/leanreserved_test.go) uses it: a name that a
generated model writes without a qualifier and that resolves here is hidden by
a Go declaration of the same name in `namespace p`. -/
unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{ module := `Go2Lean }] {} (loadExts := true)
  let opens := [OpenDecl.simple `Go2Lean [], OpenDecl.simple `Std.WP []]
  let stdin ← IO.getStdin
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    let l := l.trimAscii.toString
    if l.isEmpty then continue
    let n := l.toName
    let isNs := env.isNamespace n || env.isNamespace (`Go2Lean ++ n) || env.isNamespace (`Std.WP ++ n)
    if isNs || !(ResolveName.resolveGlobalName env {} Name.anonymous opens n).isEmpty then
      IO.println l
