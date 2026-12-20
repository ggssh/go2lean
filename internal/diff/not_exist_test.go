package diff

import (
	"errors"
	"fmt"
	"io/fs"
	"math/rand"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
)

// A user error can both unwrap and claim to match every target. Neither
// method should affect os.IsNotExist.
type notExistCustom struct{ cause error }

func (e notExistCustom) Error() string { return "file does not exist" }
func (e notExistCustom) Unwrap() error { return e.cause }
func (e notExistCustom) Is(error) bool { return true }

// TestOsIsNotExist compares Go's legacy single-layer test, including the
// nil interface and non-nil wrappers with nil Err. The messages of the OS
// wrappers are immaterial and can themselves panic when Err is nil.
func TestOsIsNotExist(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.NotExist
open Go2Lean

def path (e : Option Err) : Option Err :=
  some (.val "io/fs.PathError" true [.str default, .str default] [e] default e)

def link (e : Option Err) : Option Err :=
  some (.val "std/os.LinkError" true [.str default, .str default, .str default] [e] default e)

def syscallError (e : Option Err) : Option Err :=
  some (.val "std/os.SyscallError" true [.str default] [e] default e)

def custom (e : Option Err) : Option Err :=
  some (.val "diff.notExistCustom" true [] [e] (GoString.ofString "file does not exist") e)

def errno (n : UInt64) : Option Err :=
  some (.val "std/syscall.Errno" false [.uint64 n] [] default none)

def emit (e : Option Err) : IO Unit := do
  let .ok found := Std.osIsNotExist e | throw (IO.userError "unexpected failure")
  IO.println found

def check (e : Option Err) : IO Unit := do
  emit e
  emit (path e)
  emit (link e)
  emit (syscallError e)
  emit (path (link e))
  emit (syscallError (path e))
  emit (link (syscallError e))
  emit (custom e)
  emit (path (custom e))
  emit (errorsJoin [e, Fs.errNotExist])
  emit (some (.wrap default e))
  emit (some (.wrapList default ([e, Fs.errNotExist].filterMap id)))
  emit (errorsUnwrap (path e))

def main : IO Unit := do
`)
	var labels, want []string
	check := func(literal string, e error) {
		fmt.Fprintf(&src, "  check (%s)\n", literal)
		labels = append(labels, literal)
		path := func(err error) error { return &fs.PathError{Err: err} }
		link := func(err error) error { return &os.LinkError{Err: err} }
		syscallError := func(err error) error { return &os.SyscallError{Err: err} }
		custom := &notExistCustom{e}
		for _, candidate := range []error{
			e, path(e), link(e), syscallError(e),
			path(link(e)), syscallError(path(e)), link(syscallError(e)),
			custom, path(custom), errors.Join(e, os.ErrNotExist),
			fmt.Errorf("context: %w", e), fmt.Errorf("%w + %w", e, fs.ErrNotExist),
			errors.Unwrap(path(e)),
		} {
			want = append(want, strconv.FormatBool(os.IsNotExist(candidate)))
		}
	}
	check("none", nil)
	check("Fs.errNotExist", fs.ErrNotExist)
	check("Fs.errNotExist", os.ErrNotExist)
	check("Fs.errExist", os.ErrExist)
	check("Fs.errInvalid", os.ErrInvalid)
	check("Fs.errPermission", os.ErrPermission)
	check("Fs.errClosed", os.ErrClosed)
	check(`errorsNew (GoString.ofString "file does not exist")`, errors.New("file does not exist"))
	check("path Fs.errNotExist", &os.PathError{Err: os.ErrNotExist})
	check("link Fs.errNotExist", &os.LinkError{Err: fs.ErrNotExist})
	check("syscallError Fs.errNotExist", os.NewSyscallError("", os.ErrNotExist))
	check("some (.wrap default Fs.errNotExist)", fmt.Errorf("%w", os.ErrNotExist))
	check("errorsJoin [Fs.errNotExist]", errors.Join(os.ErrNotExist))
	rng := rand.New(rand.NewSource(543))
	for range 12 {
		b := make([]byte, rng.Intn(14))
		rng.Read(b)
		lit := strings.ReplaceAll(fmt.Sprint(b), " ", ", ")
		check("errorsNew (GoString.ofList "+lit+")", errors.New(string(b)))
	}
	// These direct fixtures pin the errno model. Translator dispatch on
	// syscall.Errno is a separate question from this model's result (#546).
	if runtime.GOOS == "linux" && (runtime.GOARCH == "amd64" || runtime.GOARCH == "arm64") {
		for _, n := range []syscall.Errno{0, syscall.ENOENT, syscall.ENOTDIR, syscall.EACCES, syscall.EEXIST, ^syscall.Errno(0)} {
			check(fmt.Sprintf("errno %d", n), n)
		}
		for range 12 {
			n := syscall.Errno(rng.Uint64())
			check(fmt.Sprintf("errno %d", n), n)
		}
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d results, want %d", len(got), len(want))
	}
	count := len(want) / len(labels)
	for i, v := range want {
		if got[i] != v {
			t.Fatalf("%s, check %d: Go %s, Lean %s", labels[i/count], i%count, v, got[i])
		}
	}
}

// These errors cannot be represented by none. Keep the exclusion from
// the call domain explicit, independently of the successful model tests.
func TestOsIsNotExistTypedNilBoundary(t *testing.T) {
	for _, e := range []error{(*os.PathError)(nil), (*os.LinkError)(nil), (*os.SyscallError)(nil)} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("expected Go to panic on typed nil %T", e)
				}
			}()
			_ = os.IsNotExist(e)
		}()
	}
}
