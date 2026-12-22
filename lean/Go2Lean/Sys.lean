/-
Models of the output, process and synchronisation functions: `fmt.Print*`,
`fmt.Fprint*`, `log.*`, `io.Writer.Write`, `io.Copy`, `os.Exit`,
`os.Getenv`, `flag`, `time.Now`, and the methods of `sync.Mutex` and
`sync.RWMutex`.

| Go | Model |
|---|---|
| `fmt.Print(args...)`, `fmt.Println(args...)` | `Std.fmtPrint`, `Std.fmtPrintln` |
| `fmt.Printf(format, args...)` | `Std.fmtPrintf` |
| `fmt.Fprint(w, args...)`, `fmt.Fprintln(w, args...)` | `Std.fmtFprint`, `Std.fmtFprintln` |
| `fmt.Fprintf(w, format, args...)` | `Std.fmtFprintf` |
| `log.Print`, `log.Printf`, `log.Println` | `Std.logPrint`, `Std.logPrintf`, `Std.logPrintln` |
| `log.Fatal`, `log.Fatalf`, `log.Fatalln` | `Std.logFatal`, `Std.logFatalf`, `Std.logFatalln` |
| `os.Exit(code)` | `Std.osExit` |
| `os.Getenv(key)` | `Std.osGetenv` |
| `w.Write(p)` for an `io.Writer` or `*os.File` | `Std.writerWrite` |
| `io.Copy(w, r)` | `Std.ioCopy` |
| `flag.Parse()` | `Std.flagParse` |
| `flag.String`, `flag.Int`, `flag.Bool` | `Std.flagString`, `Std.flagInt`, `Std.flagBool` |
| `time.Now()` | `Std.timeNow` |
| `m.Lock()`, `m.Unlock()` on a `sync.Mutex` | `Std.mutexLock`, `Std.mutexUnlock` |
| `m.Lock()`, `m.Unlock()`, `m.RLock()`, `m.RUnlock()` on a `sync.RWMutex` | `Std.rwLock`, `Std.rwUnlock`, `Std.rwRLock`, `Std.rwRUnlock` |

The output operations here are the statement forms whose results are
discarded. Their status is assumption: the sink, source, logging and
formatting callbacks terminate normally, without changes visible through
other modeled values. Neither text nor errors are observed. For the
separate models of calls with observed results see `WriterResults.lean`.

`os.Exit` and `log.Fatal` end the program (`GoError.exit`). A contract permits
them with `//lean:may_panic`, as it permits a panic. No deferred call runs.

`os.Getenv`, `flag` values and `time.Now` are inputs that the model does not
know. Each is an opaque value (`opaque` with no definition that a proof can
open). The model gives the same value for the same key (or flag name), which is
true if the program does not change its environment (`Os.lean` has `os.Setenv`,
and the translator rejects a read after it in the same function). `time.Now()` is `nowTime`, a `Time`
that the model does not know (`Time.lean` has the methods of `Time`). It is an
input: `Std.timeNow` runs in `GoIO` (`Monad.lean`), and its value is `nowTime`
of a new tick, so two calls give two values that a proof cannot equate, as in
Go (issue #138).

Global flag models assume a fresh, previously unset registration name,
one successful parse of the default command line and reads only after
parsing. The model checks invalid name syntax, but cannot see duplicate
registrations, user callbacks or exits caused by command-line arguments.

A `Mutex` has no state. In code that is not a `//lean:system` function, there is
one goroutine, and a call of `Lock` or `Unlock` does nothing. But a `Lock` or an
`RLock` of a mutex in a struct that another goroutine can reach gives the struct a
value of a new tick of the world (`Std.lockShared` and `Std.lockSharedPtr` in
`Sync.lean`, issue #147): another goroutine can take the mutex between an
`Unlock` and the `Lock` and change the struct. The translator
rejects a second `Lock` of a locked mutex (a deadlock in Go) or an `Unlock` of
an unlocked one (a fatal error in Go) when one function does both
(`internal/translate/mutexuse.go`); through two functions the model does not
find them, and `//lean:system` does.
-/
import Go2Lean.Strings

open Std.WP

namespace Go2Lean

/-- An argument of a function that writes to the system, of a type that `fmtArg` has no case for.
The translator still evaluates it, because it can panic. It is the same `FmtArg` for each value, so
it is not sound where the program can read the text: for `fmt.Fprint*` to a `strings.Builder` or a
`bytes.Buffer` the translator rejects such an argument, and uses `fmtOpaque ()` only for a nil
constant (issue #790). -/
def fmtOpaque {α : Type} (_ : α) : FmtArg := .val "?" ""

/-- A sink that the program writes to: `os.Stdout`, `os.Stderr`, or an `io.Writer` parameter.
The model does not know what is written. -/
structure Writer where
  deriving DecidableEq, Repr, Inhabited

/-- A source that the program reads from: `os.Stdin`, or an `io.Reader` parameter. -/
structure Reader where
  deriving DecidableEq, Repr, Inhabited

/-- An `*os.File` that is not nil: `os.Stdin`, `os.Stdout` or `os.Stderr`, or a file that
`os.Open`, `os.Create` or `os.OpenFile` gave (`Os.lean`). -/
inductive File where
  | stdin
  | stdout
  | stderr
  | opened (name : GoString)
  deriving DecidableEq, Repr, Inhabited

/-- An `*os.File` as an `io.Writer`. -/
def File.writer (_ : File) : Writer := {}

/-- An `*os.File` as an `io.Reader`. -/
def File.reader (_ : File) : Reader := {}

/-- The zero `time.Time` (January 1, year 1, 00:00:00 UTC), in nanoseconds since the Unix epoch. -/
def zeroTimeNs : Int := -62135596800 * 1000000000

/-- A `time.Time`: an instant, in nanoseconds since the Unix epoch (`Time.lean`
has the operations). The value of `time.Now()` is not known: each
call of `Std.timeNow` consumes a fresh tick. -/
structure Time where
  ns : Int := zeroTimeNs
  deriving DecidableEq, Repr, Inhabited

/-- A `sync.Mutex`. It has no state (see above). -/
structure Mutex where
  deriving DecidableEq, Repr, Inhabited

/-- A `sync.RWMutex`. It has no state (see above). -/
structure RWMutex where
  deriving DecidableEq, Repr, Inhabited

instance : GoShow Mutex := ⟨fun _ => "{}"⟩
instance : GoShow RWMutex := ⟨fun _ => "{}"⟩

/-- An opaque input. The model does not know it. -/
opaque envText : GoString → GoString := fun a0 => placeholderOn "envText" a0 fun _ => default

/-- The value of the flag `name` after `flag.Parse()`. The model does not know it. -/
opaque flagText : GoString → GoString := fun a0 => placeholderOn "flagText" a0 fun _ => default

/-- The value of the integer flag `name`. The model does not know it. -/
opaque flagNumber : GoString → Int64 := fun a0 => placeholderOn "flagNumber" a0 fun _ => 0

/-- The value of the boolean flag `name`. The model does not know it. -/
opaque flagSwitch : GoString → Bool := fun a0 => placeholderOn "flagSwitch" a0 fun _ => false

/-- The value of `time.Now()` at the tick of the call (`World`). The model does not know it. -/
opaque nowTime : Nat → Time := fun k => placeholderAt "nowTime" k fun _ => {}

/-- Go checks the raw bytes, including in malformed UTF-8. An empty name is
valid. Registration also needs a fresh name in the global flag set.
[Go 1.24.11, src/flag/flag.go:1010–1037](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L1010-L1037) -/
def validFlagName (name : GoString) : Bool :=
  name.data.toList.head? != some 45 && !(name.data.toList.contains 61)

theorem validFlagName_iff (name : GoString) :
    validFlagName name = true ↔ name.data.toList.head? ≠ some 45 ∧ 61 ∉ name.data.toList := by
  simp [validFlagName]

@[go_simp] theorem validFlagName_ofList (l : List UInt8) (h : l.length < 2 ^ 63) :
    validFlagName (GoString.ofList l h) = true ↔ l.head? ≠ some 45 ∧ 61 ∉ l := by
  simp [validFlagName_iff, GoString.ofList]

/-- Delay reading the opaque flag value until the name check succeeds.
The panic records the category, omitting Go's quoted flag name. -/
def registerFlag {α : Type} (name : GoString) (v : Unit → α) : GoM α :=
  if validFlagName name then pure (v ()) else throw (.panic "invalid flag name")

theorem registerFlag_invalid {α : Type} (name : GoString) (v : Unit → α)
    (h : validFlagName name = false) :
    registerFlag name v = throw (.panic "invalid flag name") := by
  simp [registerFlag, h]

@[spec] theorem registerFlag_spec {α : Type} (name : GoString) (v : Unit → α) :
    ⦃ validFlagName name = true ⦄ registerFlag name v ⦃ fun r => r = v () ⦄ := by
  vcgen [registerFlag] <;> simp_all

namespace Std

/-- Go `os.Exit(code)`. It does not return. Status: exact.
[Go 1.24.11, src/os/proc.go:62–78](https://github.com/golang/go/blob/go1.24.11/src/os/proc.go#L62-L78) -/
def osExit (code : Int64) : GoM Unit := throw (.exit code.toInt)

@[spec] theorem osExit_spec (code : Int64) :
    ⦃ True ⦄ osExit code ⦃ fun _ => False; fun e => e = .exit code.toInt ⦄ := by
  vcgen [osExit]

/-- Go `fmt.Print(args...)`: writes to the standard output. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:271–273](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L271-L273) -/
def fmtPrint (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtPrint_spec (args : List FmtArg) : ⦃ True ⦄ fmtPrint args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtPrint]

/-- Go `fmt.Println(args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:313–315](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L313-L315) -/
def fmtPrintln (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtPrintln_spec (args : List FmtArg) : ⦃ True ⦄ fmtPrintln args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtPrintln]

/-- Go `fmt.Printf(format, args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:232–234](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L232-L234) -/
def fmtPrintf (_format : GoString) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtPrintf_spec (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ fmtPrintf format args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtPrintf]

/-- Go `fmt.Fprint(w, args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:260–266](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L260-L266) -/
def fmtFprint (_w : Writer) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtFprint_spec (w : Writer) (args : List FmtArg) :
    ⦃ True ⦄ fmtFprint w args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtFprint]

/-- Go `fmt.Fprintln(w, args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:302–308](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L302-L308) -/
def fmtFprintln (_w : Writer) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtFprintln_spec (w : Writer) (args : List FmtArg) :
    ⦃ True ⦄ fmtFprintln w args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtFprintln]

/-- Go `fmt.Fprintf(w, format, args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/fmt/print.go:222–228](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L222-L228) -/
def fmtFprintf (_w : Writer) (_format : GoString) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem fmtFprintf_spec (w : Writer) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ fmtFprintf w format args ⦃ fun r => r = () ⦄ := by
  vcgen [fmtFprintf]

/-- Go `log.Print(args...)`: writes to the standard error. Status: assumption (discarded output).
[Go 1.24.11, src/log/log.go:388–392](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L388-L392) -/
def logPrint (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem logPrint_spec (args : List FmtArg) : ⦃ True ⦄ logPrint args ⦃ fun r => r = () ⦄ := by
  vcgen [logPrint]

/-- Go `log.Println(args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/log/log.go:404–408](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L404-L408) -/
def logPrintln (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem logPrintln_spec (args : List FmtArg) : ⦃ True ⦄ logPrintln args ⦃ fun r => r = () ⦄ := by
  vcgen [logPrintln]

/-- Go `log.Printf(format, args...)`. Status: assumption (discarded output).
[Go 1.24.11, src/log/log.go:396–400](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L396-L400) -/
def logPrintf (_format : GoString) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem logPrintf_spec (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ logPrintf format args ⦃ fun r => r = () ⦄ := by
  vcgen [logPrintf]

/-- Go `log.Fatal(args...)`: writes, then `os.Exit(1)`. Status: exact exit under the output assumption.
[Go 1.24.11, src/log/log.go:411–414](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L411-L414) -/
def logFatal (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem logFatal_spec (args : List FmtArg) :
    ⦃ True ⦄ logFatal args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [logFatal, osExit]
  all_goals first | rfl | decide

/-- Go `log.Fatalln(args...)`. Status: exact exit under the output assumption.
[Go 1.24.11, src/log/log.go:423–426](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L423-L426) -/
def logFatalln (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem logFatalln_spec (args : List FmtArg) :
    ⦃ True ⦄ logFatalln args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [logFatalln, osExit]
  all_goals first | rfl | decide

/-- Go `log.Fatalf(format, args...)`. Status: exact exit under the output assumption.
[Go 1.24.11, src/log/log.go:417–420](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L417-L420) -/
def logFatalf (_format : GoString) (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem logFatalf_spec (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ logFatalf format args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [logFatalf, osExit]
  all_goals first | rfl | decide

/-- Go `os.Getenv(key)`. The model does not know the value. Status: havoc.
[Go 1.24.11, src/os/env.go:101–105](https://github.com/golang/go/blob/go1.24.11/src/os/env.go#L101-L105) -/
def osGetenv (key : GoString) : GoM GoString := pure (envText key)

@[spec] theorem osGetenv_spec (key : GoString) :
    ⦃ True ⦄ osGetenv key ⦃ fun r => r = envText key ⦄ := by
  vcgen [osGetenv]

/-- Go `w.Write(p)`. The count and the error are not available. Status: assumption (discarded output).
[Go 1.24.11, src/io/io.go:90–101](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L90-L101)
[Go 1.24.11, src/os/file.go:191–210](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L191-L210) -/
def writerWrite (_w : Writer) (_p : Slice UInt8) : GoM Unit := pure ()

@[spec] theorem writerWrite_spec (w : Writer) (p : Slice UInt8) :
    ⦃ True ⦄ writerWrite w p ⦃ fun r => r = () ⦄ := by
  vcgen [writerWrite]

/-- Go `io.Copy(w, r)`. The count and the error are not available. Status: assumption (discarded output).
[Go 1.24.11, src/io/io.go:387–456](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L387-L456) -/
def ioCopy (_w : Writer) (_r : Reader) : GoM Unit := pure ()

@[spec] theorem ioCopy_spec (w : Writer) (r : Reader) :
    ⦃ True ⦄ ioCopy w r ⦃ fun r => r = () ⦄ := by
  vcgen [ioCopy]

/-- Whether `flag.Parse()` exits the program (issue #527). Go exits with status 2
on an undefined flag or a bad value, and with status 0 on `-h` or `-help`, because
the command line has `ExitOnError`. The model does not know the arguments. -/
opaque flagParseExit : Option Int := placeholder "flagParseExit" fun _ => none

/-- Go `flag.Parse()`. It can end the program (`GoError.exit`), so a function
that calls it needs `//lean:may_panic`. Status: havoc (exit or return).
[Go 1.24.11, src/flag/flag.go:1153–1189](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L1153-L1189) -/
def flagParse : GoM Unit :=
  match flagParseExit with
  | some code => throw (.exit code)
  | none => pure ()

@[spec] theorem flagParse_spec :
    ⦃ True ⦄ flagParse ⦃ fun _ => True; fun e => ∃ code, e = .exit code ⦄ := by
  unfold flagParse
  cases flagParseExit <;> vcgen <;> exact ⟨_, rfl⟩

/-- Go `flag.String(name, value, usage)`: a pointer to the value of the flag. Status: havoc for the value under the registration assumptions.
[Go 1.24.11, src/flag/flag.go:898–900](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L898-L900) -/
def flagString (name : GoString) (_value _usage : GoString) : GoM (Option GoString) :=
  registerFlag name (fun _ => some (flagText name))

@[spec] theorem flagString_spec (name value usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagString name value usage ⦃ fun r => r = some (flagText name) ⦄ := by
  exact registerFlag_spec name (fun _ => some (flagText name))

/-- Go `flag.Int(name, value, usage)`. Status: havoc for the value under the registration assumptions.
[Go 1.24.11, src/flag/flag.go:794–796](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L794-L796) -/
def flagInt (name : GoString) (_value : Int64) (_usage : GoString) : GoM (Option Int64) :=
  registerFlag name (fun _ => some (flagNumber name))

@[spec] theorem flagInt_spec (name : GoString) (value : Int64) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagInt name value usage ⦃ fun r => r = some (flagNumber name) ⦄ := by
  exact registerFlag_spec name (fun _ => some (flagNumber name))

/-- Go `flag.Bool(name, value, usage)`. Status: havoc for the value under the registration assumptions.
[Go 1.24.11, src/flag/flag.go:768–770](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L768-L770) -/
def flagBool (name : GoString) (_value : Bool) (_usage : GoString) : GoM (Option Bool) :=
  registerFlag name (fun _ => some (flagSwitch name))

@[spec] theorem flagBool_spec (name : GoString) (value : Bool) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagBool name value usage ⦃ fun r => r = some (flagSwitch name) ⦄ := by
  exact registerFlag_spec name (fun _ => some (flagSwitch name))

/-- Go `time.Now()`. The value is `opaque`, so a proof cannot learn it (a definition that a
proof could open, such as the zero time, would let it prove `time.Now().Year() == 1`), and it
is a value of a new tick, so a proof cannot equate two calls (issue #138). Status: havoc.
[Go 1.24.11, src/time/time.go:1340–1354](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1340-L1354) -/
def timeNow : GoIO Time := do return nowTime (← World.fresh)

theorem timeNow_run (w : World) :
    timeNow.run w = .ok (nowTime w.tick, {tick := w.tick + 1}) := rfl

@[spec] theorem timeNow_spec :
    ⦃ fun _ => True ⦄ timeNow ⦃ fun r w => ∃ k, w.tick = k + 1 ∧ r = nowTime k ⦄ := by
  vcgen [timeNow, World.fresh]
  exact ⟨_, rfl, rfl⟩

/-- Go `m.Lock()` on a `sync.Mutex`. -/
def mutexLock (_m : Mutex) : GoM Unit := pure ()

@[spec] theorem mutexLock_spec (m : Mutex) : ⦃ True ⦄ mutexLock m ⦃ fun _ => True ⦄ := by
  vcgen [mutexLock]

/-- Go `m.Unlock()` on a `sync.Mutex`. -/
def mutexUnlock (_m : Mutex) : GoM Unit := pure ()

@[spec] theorem mutexUnlock_spec (m : Mutex) : ⦃ True ⦄ mutexUnlock m ⦃ fun _ => True ⦄ := by
  vcgen [mutexUnlock]

/-- Go `m.Lock()` on a `sync.RWMutex`. -/
def rwLock (_m : RWMutex) : GoM Unit := pure ()

@[spec] theorem rwLock_spec (m : RWMutex) : ⦃ True ⦄ rwLock m ⦃ fun _ => True ⦄ := by
  vcgen [rwLock]

/-- Go `m.Unlock()` on a `sync.RWMutex`. -/
def rwUnlock (_m : RWMutex) : GoM Unit := pure ()

@[spec] theorem rwUnlock_spec (m : RWMutex) : ⦃ True ⦄ rwUnlock m ⦃ fun _ => True ⦄ := by
  vcgen [rwUnlock]

/-- Go `m.RLock()` on a `sync.RWMutex`. -/
def rwRLock (_m : RWMutex) : GoM Unit := pure ()

@[spec] theorem rwRLock_spec (m : RWMutex) : ⦃ True ⦄ rwRLock m ⦃ fun _ => True ⦄ := by
  vcgen [rwRLock]

/-- Go `m.RUnlock()` on a `sync.RWMutex`. -/
def rwRUnlock (_m : RWMutex) : GoM Unit := pure ()

@[spec] theorem rwRUnlock_spec (m : RWMutex) : ⦃ True ⦄ rwRUnlock m ⦃ fun _ => True ⦄ := by
  vcgen [rwRUnlock]

end Std

end Go2Lean
