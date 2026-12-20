/-
Go os.IsNotExist for the error values represented by Go2Lean.Err (#543).

Input contract. The error is nil or has a faithfully represented dynamic
type and cause. A typed nil *fs.PathError, *os.LinkError or *os.SyscallError
is outside the domain: Go dereferences the pointer and panics, and Err.val
has no nil pointer case. In particular, none means a nil error interface.
A non-nil wrapper whose Err field is nil is supported.

Reserved Err.val encodings (slashes distinguish these from generated
package-local type names):

* "io/fs.PathError" (also os.PathError), "std/os.LinkError" and
  "std/os.SyscallError": ptr=true, string fields in declaration order,
  errs=[cause], unwrap=cause. The text and the strings do not affect the
  test. An Err.wrap represents a different type such as fmt.wrapError.
* "std/syscall.Errno": ptr=false, fields=[.uint64 code], errs=[], unwrap=none.
  This rule targets Linux amd64 and arm64. Do not dispatch on Errno values
  until the separate errors.Is model supports their Is method (#546).
  In particular, never encode ENOENT as the fs.ErrNotExist sentinel: Go
  distinguishes them with direct interface equality.

Opaque file errors must preserve these distinctions. An opaque ioError
by itself establishes neither a concrete cause nor whether the file is
missing. A source that erases dynamic types to messages, has ambiguous
wrapper tags, or can supply typed nil pointers must be rejected at dispatch.
-/
import Go2Lean.Errors

open Std.WP

namespace Go2Lean.NotExist

/-- The only pointer types that os.underlyingError inspects. The alias
os.PathError uses the same tag as fs.PathError.
[Go 1.24.11, src/os/error.go:45–56](https://github.com/golang/go/blob/go1.24.11/src/os/error.go#L45-L56)
[Go 1.24.11, src/io/fs/fs.go:251–259](https://github.com/golang/go/blob/go1.24.11/src/io/fs/fs.go#L251-L259)
[Go 1.24.11, src/os/file.go:102–115](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L102-L115) -/
def wrapper (ty : String) : Bool :=
  ty == "io/fs.PathError" || ty == "std/os.LinkError" || ty == "std/os.SyscallError"

/-- Take exactly one Err field. Never walk the error chain, and never
invoke an arbitrary Unwrap method.
[Go 1.24.11, src/os/error.go:130–141](https://github.com/golang/go/blob/go1.24.11/src/os/error.go#L130-L141) -/
def underlying (e : Option Err) : Option Err :=
  match e with
  | some (.val ty true _ [cause] _ _) => if wrapper ty then cause else e
  | _ => e

/-- The Unix syscallErrorType is syscall.Errno. Its Is method recognizes
ENOENT (2 on the specified targets), excluding ENOTDIR and EACCES.
[Go 1.24.11, src/os/error_errno.go:5–11](https://github.com/golang/go/blob/go1.24.11/src/os/error_errno.go#L5-L11)
[Go 1.24.11, src/syscall/syscall_unix.go:120–132](https://github.com/golang/go/blob/go1.24.11/src/syscall/syscall_unix.go#L120-L132)
[Go 1.24.11, src/syscall/zerrors_linux_amd64.go:1256](https://github.com/golang/go/blob/go1.24.11/src/syscall/zerrors_linux_amd64.go#L1256)
[Go 1.24.11, src/syscall/zerrors_linux_arm64.go:1532](https://github.com/golang/go/blob/go1.24.11/src/syscall/zerrors_linux_arm64.go#L1532) -/
def errno : Option Err → Option UInt64
  | some (.val ty false [.uint64 n] [] _ none) => if ty == "std/syscall.Errno" then some n else none
  | _ => none

/-- Compare the cause directly with the shared os and io/fs sentinel,
then test only the concrete syscall error. No custom Is method runs.
[Go 1.24.11, src/os/error.go:16–26](https://github.com/golang/go/blob/go1.24.11/src/os/error.go#L16-L26)
[Go 1.24.11, src/os/error.go:117–128](https://github.com/golang/go/blob/go1.24.11/src/os/error.go#L117-L128) -/
def matchesCause (cause : Option Err) : Bool :=
  Err.isSentinel cause "io/fs.ErrNotExist" || errno cause == some 2

def test (e : Option Err) : Bool := matchesCause (underlying e)

/-- Complete positive and negative characterization, independent of all
messages. The cause may itself be a wrapper, in which case it fails. -/
theorem test_iff (e : Option Err) :
    test e = true ↔ Err.isSentinel (underlying e) "io/fs.ErrNotExist" = true ∨
      errno (underlying e) = some 2 := by
  simp [test, matchesCause]

@[simp, go_simp] theorem test_nil : test none = false := rfl

@[simp, go_simp] theorem test_sentinel (id : String) (msg : GoString) :
    test (errorsSentinel id msg) = (id == "io/fs.ErrNotExist") := by
  simp [test, underlying, errorsSentinel, matchesCause, Err.isSentinel, errno]

@[simp, go_simp] theorem test_notExist : test Fs.errNotExist = true := rfl

@[simp, go_simp] theorem test_new (msg : GoString) : test (errorsNew msg) = false := rfl

@[simp, go_simp] theorem test_errorf (format : GoString) (args : List FmtArg) :
    test (errorf format args) = false := rfl

@[simp, go_simp] theorem test_errorfW (format : GoString) (args : List FmtArg) (cause : Option Err) :
    test (errorfW format args cause) = false := rfl

@[simp, go_simp] theorem test_errorfWs (format : GoString) (args : List FmtArg) (causes : List (Option Err)) :
    test (errorfWs format args causes) = false := rfl

@[simp, go_simp] theorem test_join (causes : List (Option Err)) :
    test (errorsJoin causes) = false := by
  unfold errorsJoin
  split <;> rfl

@[simp, go_simp] theorem test_errno (n : UInt64) (msg : GoString) :
    test (some (.val "std/syscall.Errno" false [.uint64 n] [] msg none)) = (n == 2) := by
  simp [test, underlying, matchesCause, Err.isSentinel, errno]

@[go_simp] theorem test_wrapper (ty : String) (fields : List ErrField)
    (msg : GoString) (cause : Option Err) (h : wrapper ty = true) :
    test (some (.val ty true fields [cause] msg cause)) = matchesCause cause := by
  simp [test, underlying, h]

theorem test_nested (outer inner : String) (fs gs : List ErrField)
    (msg text : GoString) (cause : Option Err) (h : wrapper outer = true) :
    let nested := some (Err.val inner true gs [cause] text cause)
    test (some (.val outer true fs [nested] msg nested)) = false := by
  intro nested
  rw [test_wrapper _ _ _ _ h]
  rfl

end Go2Lean.NotExist

namespace Go2Lean.Std

/-- Go os.IsNotExist(err). Status: exact on the represented non-typed-nil
inputs described above.
[Go 1.24.11, src/os/error.go:84–92](https://github.com/golang/go/blob/go1.24.11/src/os/error.go#L84-L92) -/
def osIsNotExist (err : Option Err) : GoM Bool := pure (NotExist.test err)

@[spec] theorem osIsNotExist_spec (err : Option Err) :
    ⦃ True ⦄ osIsNotExist err
    ⦃ fun r => r = NotExist.test err ∧
        (r = true ↔ Err.isSentinel (NotExist.underlying err) "io/fs.ErrNotExist" = true ∨
          NotExist.errno (NotExist.underlying err) = some 2) ⦄ := by
  vcgen [osIsNotExist]
  exact NotExist.test_iff err

end Go2Lean.Std
