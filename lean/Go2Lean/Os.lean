/-
Models of the files, the environment, the flags, the logger and `sync.Once`
(issue #59, the part that stayed after `Sys.lean`).

Files, the environment and the flags are inputs and outputs that the model does
not know. A value that the program reads (the bytes of a file, the value of an
environment variable, `os.Args`) is an `opaque` value; an error of a call that
touches the system is an `opaque` error. The run equations specify which
input each call consumes and the resulting tick. The specs for automatic
verification give observable facts such as whether a FileInfo is nil.
Writes assume non-panicking sinks. Their effects are outside the model.
Global flags assume fresh registrations and a single parsed snapshot.
Invalid names panic even when the flag is fresh. The status table in
`internal/libstatus/status.tsv` lists the assumptions for each registration.

The calls on files and readers are inputs (issue #138): they run in `GoIO`
(`Monad.lean`), and their values are `opaque` functions of a new tick
(`World.fresh`) and the arguments. So two calls give two values that a proof
cannot equate: a second `os.Open` of a file can fail when the first did not,
`os.ReadFile` after `os.WriteFile` can give other bytes, and a second `Close`
gives an error in Go. The environment, the flags and `os.Args` are not
inputs: they have one value for the run (see below).

The reader helpers without a `Result` suffix assume the reader returns
normally. The `Result` variants cover opaque readers that can also panic
or exit (#593). Both assume termination, a count within the supplied
buffer and no observable mutations outside that buffer.

| Go | Model |
|---|---|
| `os.Open(name)`, `os.Create(name)`, `os.OpenFile(name, flag, perm)` | `Std.osOpen`, `osCreate`, `osOpenFile` |
| `f.Close()`, `f.Sync()` | `Std.fileClose`, `fileSync` |
| `f.Write(p)` (Sys.lean), `f.WriteString(s)`, `io.WriteString(w, s)` | `Std.writerWrite`, `writerWriteString` |
| `r.Read(p)` (an `*os.File` or an `io.Reader`; in-out for `p`) | `Std.readerRead`, `readerReadResult` |
| `io.ReadFull(r, p)` | `Std.readerReadFull`, `readerReadFullResult` |
| `io.ReadAll(r)`, `os.ReadFile(name)` | `Std.ioReadAll`, `ioReadAllResult`, `osReadFile` |
| `os.WriteFile(name, data, perm)` | `Std.osWriteFile` |
| `os.Stat(name)`, `fi.Name()`, `fi.Size()`, `fi.IsDir()` | `Std.osStat`, `fileInfoName`, `fileInfoSize`, `fileInfoIsDir` |
| `os.Remove(name)`, `os.Mkdir(name, perm)`, `os.MkdirAll(name, perm)` | `Std.osRemove`, `osMkdir`, `osMkdirAll` |
| `os.Getwd()`, `os.Environ()` | `Std.osGetwd`, `osEnviron` |
| `os.Getuid()`, `os.Getgid()` | `Std.osGetuid`, `osGetgid` |
| `os.LookupEnv(key)`, `os.Setenv(key, value)`, `os.Unsetenv(key)` | `Std.osLookupEnv`, `osSetenv`, `osUnsetenv` |
| `os.Args` | `Go2Lean.osArgs` |
| `flag.Args()`, `flag.Arg(i)`, `flag.NArg()` | `Std.flagArgs`, `flagArg`, `flagNArg` |
| `flag.Duration(name, value, usage)` | `Std.flagDuration` |
| `flag.StringVar(&x, …)`, `IntVar`, `BoolVar`, `DurationVar` | `Std.flagStringVar`, … (in-out for `x`) |
| `log.New(w, pfx, flags)`, `log.Default()` | `Std.logNew`, `logDefault` |
| `log.SetFlags(n)`, `log.SetPrefix(s)`, `log.SetOutput(w)` and the methods of `*log.Logger` | `Std.logSetFlags`, …, `loggerSetFlags`, … |
| `l.Print`, `Printf`, `Println`, `Fatal`, `Fatalf`, `Fatalln`, `Panic`, `Panicf`, `Panicln` | `Std.loggerPrint`, … |
| `log.Panic`, `log.Panicf`, `log.Panicln` | `Std.logPanic`, `logPanicf`, `logPanicln` |
| `once.Do(f)` | `Std.onceDo` (in-out for `once`) |

The environment has no state in the model: `os.Setenv` changes nothing that
`os.Getenv` gives. So the translator rejects a function that calls `os.Getenv`,
`os.LookupEnv` or `os.Environ` after `os.Setenv` or `os.Unsetenv` (see
`docs/trust.md` for a call in another function).

A `sync.Once` is a flag. `once.Do(f)` runs `f` the first time, and sets the flag
after it. Go sets the flag when `f` panics too; the model loses the new flag
when `f` panics, which a proof sees only if the program recovers the panic
and calls `Do` again.
-/
import Go2Lean.Sys
import Go2Lean.Errors
import Go2Lean.Time
import Go2Lean.Funcs

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

/-- A `*log.Logger` that is not nil. It does not know its pfx, its flags or its output:
a method that writes does nothing, as `fmt.Fprintf` does.
[Go 1.24.11, log/log.go:58–64](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L58-L64) -/
structure Logger where
  deriving DecidableEq, Repr, Inhabited

/-- A FileInfo interface. The zero value is nil. Only a successful Stat
makes its opaque fields accessible (see `statInfo`).
[Go 1.24.11, io/fs/fs.go:158–165](https://github.com/golang/go/blob/go1.24.11/src/io/fs/fs.go#L158-L165) -/
structure FileInfo where
  present : Bool := false
  name : GoString := default
  size : Int64 := 0
  isDir : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A `sync.Once`: whether `Do` has run its function. -/
structure Once where
  done : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : GoShow Once := ⟨fun _ => "{}"⟩

/-- The error of the call `op` with the argument `arg` (a path, or the name of a file).
The model does not know it. The witness is an error, which is the value that Go gives for
a file that does not exist: a program that opens a name that no file has gives the same
result in Go and in the model, which the differential test uses. -/
opaque ioError : Nat → GoString → GoString → Option Err :=
  fun k _ _ => placeholderAt "ioError" k fun _ => errorsNew (GoString.ofString "input/output error")

/-- The operation, key and value all affect the result. In particular,
Unix rejects a NUL in the value independently of the validity of the key.
[Go 1.24.11, syscall/env_unix.go:91–124](https://github.com/golang/go/blob/go1.24.11/src/syscall/env_unix.go#L91-L124) -/
opaque envError : GoString → GoString → GoString → Option Err :=
  fun a0 a1 a2 => placeholderOn "envError" (a0, a1, a2) fun _ => errorsNew (GoString.ofString "input/output error")

/-- The bytes of the file `name` at a tick. -/
opaque fileBytes : Nat → GoString → Slice UInt8 := fun k _ => placeholderAt "fileBytes" k fun _ => default

/-- The bytes that `io.ReadAll` reads from a reader at a tick. -/
opaque readerBytes : Nat → Reader → Slice UInt8 := fun k _ => placeholderAt "readerBytes" k fun _ => default

/-- The number of bytes that one `Read` at a tick gives, before it is cut to the size of
the buffer. -/
opaque readerCount : Nat → Reader → Nat := fun k _ => placeholderAt "readerCount" k fun _ => 0

/-- Byte `i` of the buffer after a read, including any scratch space. -/
opaque readerByte : Nat → Reader → Nat → UInt8 := fun k _ _ => placeholderAt "readerByte" k fun _ => 0

/-- The non-nil error that ends a short read. -/
opaque readerStop : Nat → Reader → Err :=
  fun k _ => placeholderAt "readerStop" k fun _ => .new (some "io.EOF") (GoString.ofString "EOF")

/-- The file information that `os.Stat(name)` gives at a tick. -/
opaque statInfo : Nat → GoString → FileInfo := fun k _ => placeholderAt "statInfo" k fun _ => default

/-- The directory that `os.Getwd()` gives at a tick. -/
opaque getwdText : Nat → GoString := fun k => placeholderAt "getwdText" k fun _ => default

/-- The caller's real user ID at a tick. -/
opaque uidAt : Nat → Int64 := fun k => placeholderAt "uidAt" k fun _ => -1

/-- The caller's real group ID at a tick. -/
opaque gidAt : Nat → Int64 := fun k => placeholderAt "gidAt" k fun _ => -1

/-- Whether the environment variable `key` is set. -/
opaque envSet : GoString → Bool := fun a0 => placeholderOn "envSet" a0 fun _ => false

/-- The variables of the environment, as `os.Environ()` gives them. -/
opaque environList : Slice GoString := placeholder "environList" fun _ => default

/-- `os.Args`.
[Go 1.24.11, os/proc.go:16](https://github.com/golang/go/blob/go1.24.11/src/os/proc.go#L16) -/
opaque osArgs : Slice GoString := placeholder "osArgs" fun _ => default

/-- `flag.Args()`: the arguments that are not flags, after `flag.Parse()`. -/
opaque flagArgList : Slice GoString := placeholder "flagArgList" fun _ => default

/-- The name that a file has in an error. -/
def File.name : File → GoString
  | .stdin => GoString.ofString "/dev/stdin"
  | .stdout => GoString.ofString "/dev/stdout"
  | .stderr => GoString.ofString "/dev/stderr"
  | .opened n => n

namespace Std

/-! ## Files -/

/-- Go `os.Open(name)`. The file is not nil in the model; in Go it is nil if the error is not.
[Go 1.24.11, os/file.go:369–371](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L369-L371) -/
def osOpen (name : GoString) : GoIO (File × Option Err) := do
  return (.opened name, ioError (← World.fresh) (GoString.ofString "open") name)

theorem osOpen_run (w : World) (name : GoString) :
    (osOpen name).run w =
      .ok ((.opened name, ioError w.tick (GoString.ofString "open") name), { tick := w.tick + 1 }) := rfl

@[spec] theorem osOpen_spec (name : GoString) : ⦃ fun _ => True ⦄ osOpen name ⦃ fun _ _ => True ⦄ := by
  vcgen [osOpen, World.fresh]

/-- Go `os.Create(name)`.
[Go 1.24.11, os/file.go:379–381](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L379-L381) -/
def osCreate (name : GoString) : GoIO (File × Option Err) := do
  return (.opened name, ioError (← World.fresh) (GoString.ofString "create") name)

theorem osCreate_run (w : World) (name : GoString) :
    (osCreate name).run w =
      .ok ((.opened name, ioError w.tick (GoString.ofString "create") name), { tick := w.tick + 1 }) := rfl

@[spec] theorem osCreate_spec (name : GoString) : ⦃ fun _ => True ⦄ osCreate name ⦃ fun _ _ => True ⦄ := by
  vcgen [osCreate, World.fresh]

/-- Go `os.OpenFile(name, flag, perm)`. The flag and the permissions do not change the model.
[Go 1.24.11, os/file.go:390–399](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L390-L399) -/
def osOpenFile (name : GoString) : GoIO (File × Option Err) := do
  return (.opened name, ioError (← World.fresh) (GoString.ofString "openfile") name)

theorem osOpenFile_run (w : World) (name : GoString) :
    (osOpenFile name).run w =
      .ok ((.opened name, ioError w.tick (GoString.ofString "openfile") name), { tick := w.tick + 1 }) := rfl

@[spec] theorem osOpenFile_spec (name : GoString) : ⦃ fun _ => True ⦄ osOpenFile name ⦃ fun _ _ => True ⦄ := by
  vcgen [osOpenFile, World.fresh]

/-- Go `f.Close()`.
[Go 1.24.11, os/file_posix.go:19–24](https://github.com/golang/go/blob/go1.24.11/src/os/file_posix.go#L19-L24) -/
def fileClose (f : File) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "close") f.name

theorem fileClose_run (w : World) (f : File) :
    (fileClose f).run w =
      .ok (ioError w.tick (GoString.ofString "close") f.name, { tick := w.tick + 1 }) := rfl

@[spec] theorem fileClose_spec (f : File) : ⦃ fun _ => True ⦄ fileClose f ⦃ fun _ _ => True ⦄ := by
  vcgen [fileClose, World.fresh]

/-- Go `f.Sync()`.
[Go 1.24.11, os/file_posix.go:162–170](https://github.com/golang/go/blob/go1.24.11/src/os/file_posix.go#L162-L170) -/
def fileSync (f : File) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "sync") f.name

theorem fileSync_run (w : World) (f : File) :
    (fileSync f).run w =
      .ok (ioError w.tick (GoString.ofString "sync") f.name, { tick := w.tick + 1 }) := rfl

@[spec] theorem fileSync_spec (f : File) : ⦃ fun _ => True ⦄ fileSync f ⦃ fun _ _ => True ⦄ := by
  vcgen [fileSync, World.fresh]

/-- Go `f.WriteString(s)` and `io.WriteString(w, s)`. The count and the error are not available.
[Go 1.24.11, os/file.go:299–301](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L299-L301)
[Go 1.24.11, io/io.go:314–319](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L314-L319) -/
def writerWriteString (_w : Writer) (_s : GoString) : GoM Unit := pure ()

@[spec] theorem writerWriteString_spec (w : Writer) (s : GoString) :
    ⦃ True ⦄ writerWriteString w s ⦃ fun r => r = () ⦄ := by
  vcgen [writerWriteString]

/-- Each byte of the returned buffer is an input, even on a short read. -/
def readBuffer (k : Nat) (r : Reader) (p : Slice UInt8) : Slice UInt8 :=
  ⟨p.data.mapIdx (fun i _ => readerByte k r i), by rw [Array.size_mapIdx]; exact p.size_lt⟩

/-- The result of one `Read` of `r` into `p` at the tick `k`. -/
def readAt (k : Nat) (r : Reader) (p : Slice UInt8) : Int64 × Option Err × Slice UInt8 :=
  let n := min (readerCount k r) p.data.size
  (Int64.ofNat n, ioError k (GoString.ofString "read") default, readBuffer k r p)

/-- Even past the returned count, each byte comes from the reader (#378). -/
theorem readAt_byte (k : Nat) (r : Reader) (p : Slice UInt8) (i : Nat) (h : i < p.data.size) :
    (readAt k r p).2.2.data[i]? = some (readerByte k r i) := by
  simp [readAt, readBuffer, h]

/-- Go [`io.Reader.Read`](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L55-L88).
Status: havoc. A reader may use all of `p` as scratch space even when it
returns zero bytes (#378). Each call gets a new tick. -/
def readerRead (r : Reader) (p : Slice UInt8) : GoIO (Int64 × Option Err × Slice UInt8) := do
  return readAt (← World.fresh) r p

theorem toInt_ofNat_small (n : Nat) (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = n := by
  simp only [Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem readerRead_run (w : World) (r : Reader) (p : Slice UInt8) :
    (readerRead r p).run w = .ok (readAt w.tick r p, { tick := w.tick + 1 }) := rfl

@[spec] theorem readerRead_spec (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerRead r p
    ⦃ fun (n, _, p') _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.data.size ∧ p'.data.size = p.data.size ⦄ := by
  vcgen [readerRead, World.fresh]
  rename_i w
  simp only [readAt, readBuffer]
  have hs := p.size_lt
  have hn : (Int64.ofNat (min (readerCount w.tick r) p.data.size)).toInt =
      (min (readerCount w.tick r) p.data.size : Nat) :=
    toInt_ofNat_small _ (by omega)
  rw [hn, Array.size_mapIdx]
  exact ⟨by omega, by exact_mod_cast Nat.min_le_right _ _, rfl⟩

/-- Final error of a terminating ReadFull. The input is the error at which
the reader stopped. A full buffer takes precedence over any error. -/
def readFullError (n size : Nat) (e : Err) : Option Err :=
  if n = size then none
  else if n > 0 ∧ Err.isSentinel (some e) "io.EOF" then Io.errUnexpectedEOF
  else some e

theorem readFullError_spec (n size : Nat) (e : Err) :
    (readFullError n size e = none ↔ n = size) ∧
    (Err.isSentinel (readFullError n size e) "io.EOF" = true → n = 0) := by
  unfold readFullError
  split
  · simp_all
  · split
    · simp_all [Io.errUnexpectedEOF, errorsSentinel, Err.isSentinel]
    · rename_i _ h
      refine ⟨by simp_all, fun he => ?_⟩
      exact Nat.eq_zero_of_not_pos fun hn => h ⟨hn, he⟩

/-- Go [`io.ReadFull`](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L321-L355).
Status: havoc. One tick represents all reads of the call, assuming it returns.
A short read can change the entire buffer. A zero-length buffer needs no input. -/
def readerReadFull (r : Reader) (p : Slice UInt8) : GoIO (Int64 × Option Err × Slice UInt8) := do
  if p.data.size = 0 then return (0, none, p)
  let k ← World.fresh
  let n := min (readerCount k r) p.data.size
  return (Int64.ofNat n, readFullError n p.data.size (readerStop k r), readBuffer k r p)

theorem readerReadFull_run (w : World) (r : Reader) (p : Slice UInt8) :
    (readerReadFull r p).run w =
      if p.data.size = 0 then .ok ((0, none, p), w)
      else
        let n := min (readerCount w.tick r) p.data.size
        .ok ((Int64.ofNat n, readFullError n p.data.size (readerStop w.tick r), readBuffer w.tick r p),
          { tick := w.tick + 1 }) := by
  unfold readerReadFull
  split <;> rfl

@[spec] theorem readerReadFull_spec (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerReadFull r p
    ⦃ fun (n, err, p') _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.data.size ∧ p'.data.size = p.data.size ∧
        (err = none ↔ n.toInt = p.data.size) ∧
        (Err.isSentinel err "io.EOF" = true → n.toInt = 0) ⦄ := by
  vcgen [readerReadFull, World.fresh]
  · simp_all
  · rename_i w _
    let n := min (readerCount w.tick r) p.data.size
    have hn : n ≤ p.data.size := Nat.min_le_right _ _
    rw [toInt_ofNat_small n (Nat.lt_of_le_of_lt hn p.size_lt)]
    have he := readFullError_spec n p.data.size (readerStop w.tick r)
    exact ⟨by omega, by exact_mod_cast hn, Array.size_mapIdx ..,
      by exact_mod_cast he.1, fun h => by exact_mod_cast he.2 h⟩

/-- Go `io.ReadAll(r)`.
[Go 1.24.11, io/io.go:709–726](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L709-L726) -/
def ioReadAll (r : Reader) : GoIO (Slice UInt8 × Option Err) := do
  let k ← World.fresh
  return (readerBytes k r, ioError k (GoString.ofString "readall") default)

theorem ioReadAll_run (w : World) (r : Reader) :
    (ioReadAll r).run w =
      .ok ((readerBytes w.tick r, ioError w.tick (GoString.ofString "readall") default), { tick := w.tick + 1 }) := rfl

@[spec] theorem ioReadAll_spec (r : Reader) : ⦃ fun _ => True ⦄ ioReadAll r ⦃ fun _ _ => True ⦄ := by
  vcgen [ioReadAll, World.fresh]

/-- A reader can panic or exit instead of returning an ordinary error.
The tick identifies the whole call, including any repeated reads. -/
opaque readerAbort : Nat → Reader → Option GoError :=
  fun k _ => placeholderAt "readerAbort" k fun _ => none

/-- Inspect the same tick that the normal read consumes. The caller must
only use this guard if a reader method will actually be invoked. -/
private def checkReader (r : Reader) : GoIO Unit := do
  match readerAbort (← get).tick r with
  | some e => throw e
  | none => pure ()

private theorem checkReader_run {α : Type} (w : World) (r : Reader) (x : GoIO α) :
    (do checkReader r; x : GoIO α).run w =
      match readerAbort w.tick r with
      | some e => .error e
      | none => x.run w := by
  change Except.bind ((match readerAbort w.tick r with
    | some e => throw e
    | none => pure () : GoIO Unit).run w) (fun a => x.run a.2) = _
  cases readerAbort w.tick r <;> rfl

/-- Go [Reader.Read](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L55-L88)
on an opaque reader (#593). Even an empty slice is passed to Read.
On return the reader may have used the whole buffer as scratch space. -/
def readerReadResult (r : Reader) (p : Slice UInt8) : GoIO (Int64 × Option Err × Slice UInt8) := do
  checkReader r
  readerRead r p

theorem readerReadResult_run (w : World) (r : Reader) (p : Slice UInt8) :
    (readerReadResult r p).run w =
      match readerAbort w.tick r with
      | some e => .error e
      | none => (readerRead r p).run w :=
  checkReader_run w r (readerRead r p)

@[spec] theorem readerReadResult_spec (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerReadResult r p
    ⦃ fun (n, _, p') _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.data.size ∧ p'.data.size = p.data.size;
      fun _ => True ⦄ := by
  vcgen [readerReadResult, checkReader]

/-- Go [io.ReadFull](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L321-L355)
on an opaque reader. For an empty destination Go returns before calling
Read, so neither a panic nor a fresh input is possible. -/
def readerReadFullResult (r : Reader) (p : Slice UInt8) : GoIO (Int64 × Option Err × Slice UInt8) := do
  if p.data.size = 0 then return (0, none, p)
  checkReader r
  readerReadFull r p

theorem readerReadFullResult_run (w : World) (r : Reader) (p : Slice UInt8) :
    (readerReadFullResult r p).run w =
      if p.data.size = 0 then .ok ((0, none, p), w)
      else
        match readerAbort w.tick r with
        | some e => .error e
        | none => (readerReadFull r p).run w := by
  unfold readerReadFullResult
  split
  · rfl
  · exact checkReader_run w r (readerReadFull r p)

@[spec] theorem readerReadFullResult_spec (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerReadFullResult r p
    ⦃ fun (n, err, p') _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.data.size ∧ p'.data.size = p.data.size ∧
        (err = none ↔ n.toInt = p.data.size) ∧
        (Err.isSentinel err "io.EOF" = true → n.toInt = 0); fun _ => p.data.size ≠ 0 ⦄ := by
  vcgen [readerReadFullResult, checkReader]
  all_goals simp_all

/-- Go [io.ReadAll](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L709-L726)
on an opaque reader. Any Read in the loop may panic or exit. -/
def ioReadAllResult (r : Reader) : GoIO (Slice UInt8 × Option Err) := do
  checkReader r
  ioReadAll r

theorem ioReadAllResult_run (w : World) (r : Reader) :
    (ioReadAllResult r).run w =
      match readerAbort w.tick r with
      | some e => .error e
      | none => (ioReadAll r).run w :=
  checkReader_run w r (ioReadAll r)

@[spec] theorem ioReadAllResult_spec (r : Reader) :
    ⦃ fun _ => True ⦄ ioReadAllResult r ⦃ fun _ _ => True; fun _ => True ⦄ := by
  vcgen [ioReadAllResult, checkReader]

/-- Go `os.ReadFile(name)`.
[Go 1.24.11, os/file.go:799–806](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L799-L806) -/
def osReadFile (name : GoString) : GoIO (Slice UInt8 × Option Err) := do
  let k ← World.fresh
  return (fileBytes k name, ioError k (GoString.ofString "readfile") name)

theorem osReadFile_run (w : World) (name : GoString) :
    (osReadFile name).run w =
      .ok ((fileBytes w.tick name, ioError w.tick (GoString.ofString "readfile") name), { tick := w.tick + 1 }) := rfl

@[spec] theorem osReadFile_spec (name : GoString) :
    ⦃ fun _ => True ⦄ osReadFile name ⦃ fun _ _ => True ⦄ := by
  vcgen [osReadFile, World.fresh]

/-- Go `os.WriteFile(name, data, perm)`: the data is output.
[Go 1.24.11, os/file.go:849–859](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L849-L859) -/
def osWriteFile (name : GoString) (_data : Slice UInt8) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "writefile") name

theorem osWriteFile_run (w : World) (name : GoString) (data : Slice UInt8) :
    (osWriteFile name data).run w =
      .ok (ioError w.tick (GoString.ofString "writefile") name, { tick := w.tick + 1 }) := rfl

@[spec] theorem osWriteFile_spec (name : GoString) (data : Slice UInt8) :
    ⦃ fun _ => True ⦄ osWriteFile name data ⦃ fun _ _ => True ⦄ := by
  vcgen [osWriteFile, World.fresh]

/-- Go `os.Stat(name)`. The returned interface is nil on failure.
[Go 1.24.11, os/stat_unix.go:29–39](https://github.com/golang/go/blob/go1.24.11/src/os/stat_unix.go#L29-L39)
[Go 1.24.11, os/stat.go:11–14](https://github.com/golang/go/blob/go1.24.11/src/os/stat.go#L11-L14) -/
def osStat (name : GoString) : GoIO (FileInfo × Option Err) := do
  let k ← World.fresh
  let err := ioError k (GoString.ofString "stat") name
  return ({ statInfo k name with present := err.isNone }, err)

theorem osStat_run (w : World) (name : GoString) :
    (osStat name).run w =
      let err := ioError w.tick (GoString.ofString "stat") name
      .ok (({ statInfo w.tick name with present := err.isNone }, err), { tick := w.tick + 1 }) := rfl

@[spec] theorem osStat_spec (name : GoString) :
    ⦃ fun _ => True ⦄ osStat name ⦃ fun (fi, err) _ => fi.present = err.isNone ⦄ := by
  vcgen [osStat, World.fresh]

/-- Go `fi.Name()`.
[Go 1.24.11, io/fs/fs.go:158–165](https://github.com/golang/go/blob/go1.24.11/src/io/fs/fs.go#L158-L165) -/
def fileInfoName (fi : FileInfo) : GoM GoString :=
  if fi.present then pure fi.name
  else throw (.panic "invalid memory address or nil pointer dereference")

@[spec] theorem fileInfoName_spec (fi : FileInfo) : ⦃ fi.present = true ⦄ fileInfoName fi ⦃ fun r => r = fi.name ⦄ := by
  vcgen [fileInfoName] <;> simp_all

/-- Go `fi.Size()`.
[Go 1.24.11, io/fs/fs.go:158–165](https://github.com/golang/go/blob/go1.24.11/src/io/fs/fs.go#L158-L165) -/
def fileInfoSize (fi : FileInfo) : GoM Int64 :=
  if fi.present then pure fi.size
  else throw (.panic "invalid memory address or nil pointer dereference")

@[spec] theorem fileInfoSize_spec (fi : FileInfo) : ⦃ fi.present = true ⦄ fileInfoSize fi ⦃ fun r => r = fi.size ⦄ := by
  vcgen [fileInfoSize] <;> simp_all

/-- Go `fi.IsDir()`.
[Go 1.24.11, io/fs/fs.go:158–165](https://github.com/golang/go/blob/go1.24.11/src/io/fs/fs.go#L158-L165) -/
def fileInfoIsDir (fi : FileInfo) : GoM Bool :=
  if fi.present then pure fi.isDir
  else throw (.panic "invalid memory address or nil pointer dereference")

@[spec] theorem fileInfoIsDir_spec (fi : FileInfo) : ⦃ fi.present = true ⦄ fileInfoIsDir fi ⦃ fun r => r = fi.isDir ⦄ := by
  vcgen [fileInfoIsDir] <;> simp_all

/-- None of the projections is safe on the nil interface from a failed Stat.
This holds even if the opaque snapshot happened to contain nonzero fields. -/
theorem fileInfo_nil (fi : FileInfo) (h : fi.present = false) :
    fileInfoName fi = .error (.panic "invalid memory address or nil pointer dereference") ∧
    fileInfoSize fi = .error (.panic "invalid memory address or nil pointer dereference") ∧
    fileInfoIsDir fi = .error (.panic "invalid memory address or nil pointer dereference") := by
  simp [fileInfoName, fileInfoSize, fileInfoIsDir, h]
  exact ⟨rfl, rfl, rfl⟩

/-- Go `os.Remove(name)`.
[Go 1.24.11, os/file_unix.go:375–406](https://github.com/golang/go/blob/go1.24.11/src/os/file_unix.go#L375-L406) -/
def osRemove (name : GoString) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "remove") name

theorem osRemove_run (w : World) (name : GoString) :
    (osRemove name).run w =
      .ok (ioError w.tick (GoString.ofString "remove") name, { tick := w.tick + 1 }) := rfl

@[spec] theorem osRemove_spec (name : GoString) : ⦃ fun _ => True ⦄ osRemove name ⦃ fun _ _ => True ⦄ := by
  vcgen [osRemove, World.fresh]

/-- Go `os.Mkdir(name, perm)`.
[Go 1.24.11, os/file.go:307–328](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L307-L328) -/
def osMkdir (name : GoString) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "mkdir") name

theorem osMkdir_run (w : World) (name : GoString) :
    (osMkdir name).run w =
      .ok (ioError w.tick (GoString.ofString "mkdir") name, { tick := w.tick + 1 }) := rfl

@[spec] theorem osMkdir_spec (name : GoString) : ⦃ fun _ => True ⦄ osMkdir name ⦃ fun _ _ => True ⦄ := by
  vcgen [osMkdir, World.fresh]

/-- Go `os.MkdirAll(name, perm)`.
[Go 1.24.11, os/path.go:19–66](https://github.com/golang/go/blob/go1.24.11/src/os/path.go#L19-L66) -/
def osMkdirAll (name : GoString) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "mkdirall") name

theorem osMkdirAll_run (w : World) (name : GoString) :
    (osMkdirAll name).run w =
      .ok (ioError w.tick (GoString.ofString "mkdirall") name, { tick := w.tick + 1 }) := rfl

@[spec] theorem osMkdirAll_spec (name : GoString) : ⦃ fun _ => True ⦄ osMkdirAll name ⦃ fun _ _ => True ⦄ := by
  vcgen [osMkdirAll, World.fresh]

/-- Go `os.Getwd()`.
[Go 1.24.11, os/getwd.go:26–149](https://github.com/golang/go/blob/go1.24.11/src/os/getwd.go#L26-L149) -/
def osGetwd : GoIO (GoString × Option Err) := do
  let k ← World.fresh
  return (getwdText k, ioError k (GoString.ofString "getwd") default)

theorem osGetwd_run (w : World) :
    osGetwd.run w = .ok ((getwdText w.tick, ioError w.tick (GoString.ofString "getwd") default),
      { tick := w.tick + 1 }) := rfl

@[spec] theorem osGetwd_spec : ⦃ fun _ => True ⦄ osGetwd ⦃ fun _ _ => True ⦄ := by
  vcgen [osGetwd, World.fresh]

/-! ## Process credentials

The caller's real user and group IDs are system inputs. A value of -1 is
possible on Windows. No proof may depend on the IDs being nonnegative or
on two calls reading the same credentials. -/

/-- Go [`os.Getuid`](https://github.com/golang/go/blob/go1.24.11/src/os/proc.go#L28-L31).
Status: havoc. The real user ID at the current tick. -/
def osGetuid : GoIO Int64 := do
  return uidAt (← World.fresh)

theorem osGetuid_run (w : World) :
    osGetuid.run w = .ok (uidAt w.tick, { tick := w.tick + 1 }) := rfl

@[spec] theorem osGetuid_spec : ⦃ fun _ => True ⦄ osGetuid ⦃ fun _ _ => True ⦄ := by
  vcgen [osGetuid, World.fresh]

/-- Go [`os.Getgid`](https://github.com/golang/go/blob/go1.24.11/src/os/proc.go#L38-L41).
Status: havoc. The real group ID at the current tick. -/
def osGetgid : GoIO Int64 := do
  return gidAt (← World.fresh)

theorem osGetgid_run (w : World) :
    osGetgid.run w = .ok (gidAt w.tick, { tick := w.tick + 1 }) := rfl

@[spec] theorem osGetgid_spec : ⦃ fun _ => True ⦄ osGetgid ⦃ fun _ _ => True ⦄ := by
  vcgen [osGetgid, World.fresh]

/-! ## The environment -/

/-- Go `os.LookupEnv(key)`. The model does not know the value (see `osGetenv`).
[Go 1.24.11, os/env.go:112–115](https://github.com/golang/go/blob/go1.24.11/src/os/env.go#L112-L115) -/
def osLookupEnv (key : GoString) : GoM (GoString × Bool) := pure (envText key, envSet key)

@[spec] theorem osLookupEnv_spec (key : GoString) :
    ⦃ True ⦄ osLookupEnv key ⦃ fun (v, ok) => v = envText key ∧ ok = envSet key ⦄ := by
  vcgen [osLookupEnv]

/-- Go `os.Setenv(key, value)`. The environment has no state: see the file comment.
[Go 1.24.11, os/env.go:119–125](https://github.com/golang/go/blob/go1.24.11/src/os/env.go#L119-L125) -/
def osSetenv (key value : GoString) : GoM (Option Err) :=
  pure (envError (GoString.ofString "setenv") key value)

@[spec] theorem osSetenv_spec (key value : GoString) : ⦃ True ⦄ osSetenv key value
    ⦃ fun e => e = envError (GoString.ofString "setenv") key value ⦄ := by
  vcgen [osSetenv]

/-- Go `os.Unsetenv(key)`.
[Go 1.24.11, os/env.go:128–130](https://github.com/golang/go/blob/go1.24.11/src/os/env.go#L128-L130) -/
def osUnsetenv (key : GoString) : GoM (Option Err) := pure (envError (GoString.ofString "unsetenv") key default)

@[spec] theorem osUnsetenv_spec (key : GoString) : ⦃ True ⦄ osUnsetenv key
    ⦃ fun e => e = envError (GoString.ofString "unsetenv") key default ⦄ := by
  vcgen [osUnsetenv]

/-- Go `os.Environ()`.
[Go 1.24.11, os/env.go:139–141](https://github.com/golang/go/blob/go1.24.11/src/os/env.go#L139-L141) -/
def osEnviron : GoM (Slice GoString) := pure environList

@[spec] theorem osEnviron_spec : ⦃ True ⦄ osEnviron ⦃ fun r => r = environList ⦄ := by
  vcgen [osEnviron]

/-! ## Flags -/

/-- Go `flag.Args()`.
[Go 1.24.11, flag/flag.go:744](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L744) -/
def flagArgs : GoM (Slice GoString) := pure flagArgList

@[spec] theorem flagArgs_spec : ⦃ True ⦄ flagArgs ⦃ fun r => r = flagArgList ⦄ := by
  vcgen [flagArgs]

/-- Go `flag.NArg()`.
[Go 1.24.11, flag/flag.go:738](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L738) -/
def flagNArg : GoM Int64 := pure (Int64.ofNat flagArgList.data.size)

@[spec] theorem flagNArg_spec :
    ⦃ True ⦄ flagNArg ⦃ fun r => r.toInt = (flagArgList.data.size : Int) ⦄ := by
  vcgen [flagNArg]
  have hs := flagArgList.size_lt
  exact toInt_ofNat_small _ (by omega)

/-- Go `flag.Arg(i)`: the empty string if `i` is out of range.
[Go 1.24.11, flag/flag.go:720–725](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L720-L725) -/
def flagArg (i : Int64) : GoM GoString :=
  if h : 0 ≤ i.toInt ∧ i.toInt < flagArgList.data.size then
    pure (flagArgList.data[i.toInt.toNat]'(by omega))
  else pure default

theorem flagArg_eq (i : Int64) :
    flagArg i = .ok (if h : 0 ≤ i.toInt ∧ i.toInt < flagArgList.data.size then
      flagArgList.data[i.toInt.toNat]'(by omega) else default) := by
  unfold flagArg
  split <;> rfl

@[spec] theorem flagArg_spec (i : Int64) :
    ⦃ True ⦄ flagArg i
    ⦃ fun r => ∀ h : 0 ≤ i.toInt ∧ i.toInt < flagArgList.data.size,
        r = flagArgList.data[i.toInt.toNat]'(by omega) ⦄ := by
  vcgen [flagArg]
  all_goals simp_all

/-- Go `flag.Duration(name, value, usage)`.
[Go 1.24.11, flag/flag.go:954–956](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L954-L956) -/
def flagDuration (name : GoString) (_value : Duration) (_usage : GoString) : GoM (Option Duration) :=
  registerFlag name (fun _ => some (flagNumber name))

@[spec] theorem flagDuration_spec (name : GoString) (value : Duration) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagDuration name value usage ⦃ fun r => r = some (flagNumber name) ⦄ := by
  vcgen [flagDuration] <;> assumption

/-- Go `flag.StringVar(&x, name, value, usage)`: the new value of `x`.
[Go 1.24.11, flag/flag.go:884–886](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L884-L886) -/
def flagStringVar (_x : GoString) (name : GoString) (_value _usage : GoString) : GoM GoString :=
  registerFlag name (fun _ => flagText name)

@[spec] theorem flagStringVar_spec (x name value usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagStringVar x name value usage ⦃ fun r => r = flagText name ⦄ := by
  vcgen [flagStringVar] <;> assumption

/-- Go `flag.IntVar(&x, name, value, usage)`.
[Go 1.24.11, flag/flag.go:780–782](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L780-L782) -/
def flagIntVar (_x : Int64) (name : GoString) (_value : Int64) (_usage : GoString) : GoM Int64 :=
  registerFlag name (fun _ => flagNumber name)

@[spec] theorem flagIntVar_spec (x : Int64) (name : GoString) (value : Int64) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagIntVar x name value usage ⦃ fun r => r = flagNumber name ⦄ := by
  vcgen [flagIntVar] <;> assumption

/-- Go `flag.BoolVar(&x, name, value, usage)`.
[Go 1.24.11, flag/flag.go:754–756](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L754-L756) -/
def flagBoolVar (_x : Bool) (name : GoString) (_value : Bool) (_usage : GoString) : GoM Bool :=
  registerFlag name (fun _ => flagSwitch name)

@[spec] theorem flagBoolVar_spec (x : Bool) (name : GoString) (value : Bool) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagBoolVar x name value usage ⦃ fun r => r = flagSwitch name ⦄ := by
  vcgen [flagBoolVar] <;> assumption

/-- Go `flag.DurationVar(&x, name, value, usage)`.
[Go 1.24.11, flag/flag.go:938–940](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L938-L940) -/
def flagDurationVar (_x : Duration) (name : GoString) (_value : Duration) (_usage : GoString) : GoM Duration :=
  registerFlag name (fun _ => flagNumber name)

@[spec] theorem flagDurationVar_spec (x : Duration) (name : GoString) (value : Duration) (usage : GoString) :
    ⦃ validFlagName name = true ⦄ flagDurationVar x name value usage ⦃ fun r => r = flagNumber name ⦄ := by
  vcgen [flagDurationVar] <;> assumption

/-! ## log -/

/-- Go `log.New(w, pfx, flags)`.
[Go 1.24.11, log/log.go:71–77](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L71-L77) -/
def logNew (_w : Writer) (_prefix : GoString) (_flags : Int64) : GoM Logger := pure {}

@[spec] theorem logNew_spec (w : Writer) (pfx : GoString) (flags : Int64) :
    ⦃ True ⦄ logNew w pfx flags ⦃ fun r => r = {} ⦄ := by
  vcgen [logNew]

/-- Go `log.Default()`.
[Go 1.24.11, log/log.go:90](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L90) -/
def logDefault : GoM Logger := pure {}

@[spec] theorem logDefault_spec : ⦃ True ⦄ logDefault ⦃ fun r => r = {} ⦄ := by
  vcgen [logDefault]

/-- Go `log.SetFlags(flags)`.
[Go 1.24.11, log/log.go:365–367](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L365-L367) -/
def logSetFlags (_flags : Int64) : GoM Unit := pure ()

@[spec] theorem logSetFlags_spec (flags : Int64) : ⦃ True ⦄ logSetFlags flags ⦃ fun r => r = () ⦄ := by
  vcgen [logSetFlags]

/-- Go `log.SetPrefix(pfx)`.
[Go 1.24.11, log/log.go:375–377](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L375-L377) -/
def logSetPrefix (_prefix : GoString) : GoM Unit := pure ()

@[spec] theorem logSetPrefix_spec (pfx : GoString) : ⦃ True ⦄ logSetPrefix pfx ⦃ fun r => r = () ⦄ := by
  vcgen [logSetPrefix]

/-- Go `log.SetOutput(w)`.
[Go 1.24.11, log/log.go:353–355](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L353-L355) -/
def logSetOutput (_w : Writer) : GoM Unit := pure ()

@[spec] theorem logSetOutput_spec (w : Writer) : ⦃ True ⦄ logSetOutput w ⦃ fun r => r = () ⦄ := by
  vcgen [logSetOutput]

/-- Go `l.SetFlags(flags)`.
[Go 1.24.11, log/log.go:328–330](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L328-L330) -/
def loggerSetFlags (_l : Logger) (_flags : Int64) : GoM Unit := pure ()

@[spec] theorem loggerSetFlags_spec (l : Logger) (flags : Int64) :
    ⦃ True ⦄ loggerSetFlags l flags ⦃ fun r => r = () ⦄ := by
  vcgen [loggerSetFlags]

/-- Go `l.SetPrefix(pfx)`.
[Go 1.24.11, log/log.go:341–343](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L341-L343) -/
def loggerSetPrefix (_l : Logger) (_prefix : GoString) : GoM Unit := pure ()

@[spec] theorem loggerSetPrefix_spec (l : Logger) (pfx : GoString) :
    ⦃ True ⦄ loggerSetPrefix l pfx ⦃ fun r => r = () ⦄ := by
  vcgen [loggerSetPrefix]

/-- Go `l.SetOutput(w)`.
[Go 1.24.11, log/log.go:80–85](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L80-L85) -/
def loggerSetOutput (_l : Logger) (_w : Writer) : GoM Unit := pure ()

@[spec] theorem loggerSetOutput_spec (l : Logger) (w : Writer) :
    ⦃ True ⦄ loggerSetOutput l w ⦃ fun r => r = () ⦄ := by
  vcgen [loggerSetOutput]

/-- Go `l.Print(args...)`.
[Go 1.24.11, log/log.go:259–263](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L259-L263) -/
def loggerPrint (_l : Logger) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem loggerPrint_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerPrint l args ⦃ fun r => r = () ⦄ := by
  vcgen [loggerPrint]

/-- Go `l.Println(args...)`.
[Go 1.24.11, log/log.go:275–279](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L275-L279) -/
def loggerPrintln (_l : Logger) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem loggerPrintln_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerPrintln l args ⦃ fun r => r = () ⦄ := by
  vcgen [loggerPrintln]

/-- Go `l.Printf(format, args...)`.
[Go 1.24.11, log/log.go:267–271](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L267-L271) -/
def loggerPrintf (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoM Unit := pure ()

@[spec] theorem loggerPrintf_spec (l : Logger) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ loggerPrintf l format args ⦃ fun r => r = () ⦄ := by
  vcgen [loggerPrintf]

/-- Go `l.Fatal(args...)`: writes, then `os.Exit(1)`.
[Go 1.24.11, log/log.go:282–285](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L282-L285) -/
def loggerFatal (_l : Logger) (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem loggerFatal_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerFatal l args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [loggerFatal, osExit]
  all_goals first | rfl | decide

/-- Go `l.Fatalln(args...)`.
[Go 1.24.11, log/log.go:294–297](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L294-L297) -/
def loggerFatalln (_l : Logger) (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem loggerFatalln_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerFatalln l args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [loggerFatalln, osExit]
  all_goals first | rfl | decide

/-- Go `l.Fatalf(format, args...)`.
[Go 1.24.11, log/log.go:288–291](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L288-L291) -/
def loggerFatalf (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoM Unit := osExit 1

@[spec] theorem loggerFatalf_spec (l : Logger) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ loggerFatalf l format args ⦃ fun _ => False; fun e => e = .exit 1 ⦄ := by
  vcgen [loggerFatalf, osExit]
  all_goals first | rfl | decide

/-- The message of the panic of `log.Panic`: the model does not know the text. -/
def logPanicMessage : String := "log.Panic"

/-- Go `log.Panic(args...)`: writes, then `panic(s)`.
[Go 1.24.11, log/log.go:429–433](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L429-L433) -/
def logPanic (_args : List FmtArg) : GoM Unit := throw (.panic logPanicMessage)

@[spec] theorem logPanic_spec (args : List FmtArg) :
    ⦃ True ⦄ logPanic args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [logPanic]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-- Go `log.Panicln(args...)`.
[Go 1.24.11, log/log.go:443–447](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L443-L447) -/
def logPanicln (_args : List FmtArg) : GoM Unit := throw (.panic logPanicMessage)

@[spec] theorem logPanicln_spec (args : List FmtArg) :
    ⦃ True ⦄ logPanicln args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [logPanicln]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-- Go `log.Panicf(format, args...)`.
[Go 1.24.11, log/log.go:436–440](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L436-L440) -/
def logPanicf (_format : GoString) (_args : List FmtArg) : GoM Unit := throw (.panic logPanicMessage)

@[spec] theorem logPanicf_spec (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ logPanicf format args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [logPanicf]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-- Go `l.Panic(args...)`.
[Go 1.24.11, log/log.go:300–304](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L300-L304) -/
def loggerPanic (_l : Logger) (_args : List FmtArg) : GoM Unit := throw (.panic logPanicMessage)

@[spec] theorem loggerPanic_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerPanic l args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [loggerPanic]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-- Go `l.Panicln(args...)`.
[Go 1.24.11, log/log.go:314–318](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L314-L318) -/
def loggerPanicln (_l : Logger) (_args : List FmtArg) : GoM Unit := throw (.panic logPanicMessage)

@[spec] theorem loggerPanicln_spec (l : Logger) (args : List FmtArg) :
    ⦃ True ⦄ loggerPanicln l args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [loggerPanicln]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-- Go `l.Panicf(format, args...)`.
[Go 1.24.11, log/log.go:307–311](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L307-L311) -/
def loggerPanicf (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoM Unit :=
  throw (.panic logPanicMessage)

@[spec] theorem loggerPanicf_spec (l : Logger) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ loggerPanicf l format args ⦃ fun _ => False; fun e => ∃ m, e = .panic m ⦄ := by
  vcgen [loggerPanicf]
  all_goals first | exact ⟨_, rfl⟩ | simp

/-! ## sync.Once -/

/-- Go `once.Do(f)`: runs `f` if `Do` has not run a function, and gives the new `Once`. -/
def onceDo (o : Once) (f : Unit → GoM Unit) : GoM Once :=
  if o.done then pure o else do
    f ()
    pure { done := true }

@[spec] theorem onceDo_spec (o : Once) (f : Unit → GoM Unit) :
    ⦃ o.done = true ∨ (f ()).Returns ⦄ onceDo o f ⦃ fun r => r.done = true ⦄ := by
  apply triple_of
  intro h
  unfold onceDo
  by_cases hd : o.done = true
  · exact ⟨o, by simp [hd], hd⟩
  · obtain ⟨v, hv⟩ : (f ()).Returns := by
      rcases h with h | h
      · exact absurd h hd
      · exact h
    exact ⟨{ done := true }, by simp [hd, hv], rfl⟩

end Std

end Go2Lean
