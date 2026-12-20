import Lean
open Lean Parser

/-- Prints every token of the Lean parser in the environment of the modules
named on the command line (default: Go2Lean), one per line. The translator
escapes each Go name that is one of these tokens that reads like an
identifier (internal/translate/leankeywords.go). -/
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← Lean.findSysroot)
  let mods := if args.isEmpty then ["Go2Lean"] else args
  let env ← importModules (mods.toArray.map fun m => ({module := m.toName} : Import)) {} (loadExts := true)
  for s in ((getTokenTable env).findPrefix "").qsort (· < ·) do
    IO.println s
