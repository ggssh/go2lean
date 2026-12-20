package diff

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// TestOSObservations checks observable properties with explicit snapshots.
// It never compares a concrete filesystem value to a placeholder witness.
func TestOSObservations(t *testing.T) {
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Os
open Go2Lean
def panicked {α : Type} : GoM α → Bool
  | .error (.panic _) => true
  | _ => false

-- The result depends on the value too. A key-only error input would
-- equate the results for the two calls below.
example (k v : GoString) :
    Std.osSetenv k v = .ok (envError (GoString.ofString "setenv") k v) := rfl
`)
	if runtime.GOOS != "plan9" {
		const key = "GO2LEAN_SETENV_TEST_VALUE"
		t.Setenv(key, "ok")
		if err := os.Setenv(key, "\x00"); err == nil {
			t.Fatal("expected a NUL value to fail")
		}
	}
	panics := func(f func()) (p bool) {
		defer func() { p = recover() != nil }()
		f()
		return false
	}
	lit := func(s string) string { return stringValue(s).leanLit }
	dir := t.TempDir()
	file := filepath.Join(dir, "data")
	if err := os.WriteFile(file, []byte("abc"), 0600); err != nil {
		t.Fatal(err)
	}
	for i, path := range []string{file, dir, filepath.Join(dir, "missing")} {
		fi, err := os.Stat(path)
		if (err == nil) != (fi != nil) {
			t.Fatal("unexpected FileInfo presence")
		}
		if err != nil {
			fmt.Fprintf(&src, "def fi%d : FileInfo := default\n", i)
		} else {
			fmt.Fprintf(&src, "def fi%d : FileInfo := { present := true, name := %s, size := %d, isDir := %t }\n",
				i, lit(fi.Name()), fi.Size(), fi.IsDir())
			fmt.Fprintf(&src, "#guard (Std.fileInfoName fi%d).toOption == some %s\n", i, lit(fi.Name()))
			fmt.Fprintf(&src, "#guard (Std.fileInfoSize fi%d).toOption == some (%d : Int64)\n", i, fi.Size())
			fmt.Fprintf(&src, "#guard (Std.fileInfoIsDir fi%d).toOption == some %t\n", i, fi.IsDir())
		}
		for _, op := range []struct {
			method string
			call   func()
		}{
			{"Name", func() { fi.Name() }},
			{"Size", func() { fi.Size() }},
			{"IsDir", func() { fi.IsDir() }},
		} {
			fmt.Fprintf(&src, "#guard panicked (Std.fileInfo%s fi%d) == %t\n", op.method, i, panics(op.call))
		}
	}

	// A full buffer takes priority. An early EOF is unexpected only
	// when at least one byte was read.
	for size := 0; size <= 5; size++ {
		for available := 0; available <= 5; available++ {
			n, err := io.ReadFull(bytes.NewReader(make([]byte, available)), make([]byte, size))
			fmt.Fprintf(&src, "def stop%d_%d := Std.readFullError %d %d (.new (some \"io.EOF\") (GoString.ofString \"EOF\"))\n", size, available, n, size)
			fmt.Fprintf(&src, "#guard stop%d_%d.isNone == %t\n", size, available, err == nil)
			fmt.Fprintf(&src, "#guard Err.isSentinel stop%d_%d \"io.EOF\" == %t\n", size, available, err == io.EOF)
			fmt.Fprintf(&src, "#guard Err.isSentinel stop%d_%d \"io.ErrUnexpectedEOF\" == %t\n", size, available, err == io.ErrUnexpectedEOF)
		}
	}

	// Use a fresh set for each registration. The global wrappers call
	// the corresponding method on CommandLine.
	for _, name := range []string{"", "x-y", "-bad", "a=b", "-", "=x", "\xff="} {
		for _, op := range []struct {
			model string
			call  func(*flag.FlagSet)
		}{
			{"flagDuration %s 0 default", func(f *flag.FlagSet) { f.Duration(name, 0, "") }},
			{"flagDurationVar 0 %s 0 default", func(f *flag.FlagSet) { f.DurationVar(new(time.Duration), name, 0, "") }},
			{"flagStringVar default %s default default", func(f *flag.FlagSet) { f.StringVar(new(string), name, "", "") }},
			{"flagIntVar 0 %s 0 default", func(f *flag.FlagSet) { f.IntVar(new(int), name, 0, "") }},
			{"flagBoolVar false %s false default", func(f *flag.FlagSet) { f.BoolVar(new(bool), name, false, "") }},
		} {
			f := flag.NewFlagSet("test", flag.ContinueOnError)
			f.SetOutput(io.Discard)
			bad := panics(func() { op.call(f) })
			fmt.Fprintf(&src, "#guard validFlagName %s == %t\n", lit(name), !bad)
			if bad {
				fmt.Fprintf(&src, "#guard panicked (Std.%s)\n", fmt.Sprintf(op.model, lit(name)))
			}
		}
	}
	l := log.New(io.Discard, "prefix", 0)
	for _, op := range []struct {
		model string
		call  func()
	}{
		{"Print {} []", func() { l.Print("a") }},
		{"Println {} []", func() { l.Println("a") }},
		{"Printf {} default []", func() { l.Printf("%d", 1) }},
		{"Panic {} []", func() { l.Panic("a") }},
		{"Panicln {} []", func() { l.Panicln("a") }},
		{"Panicf {} default []", func() { l.Panicf("%d", 1) }},
	} {
		fmt.Fprintf(&src, "#guard panicked (Std.logger%s) == %t\n", op.model, panics(op.call))
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("os observations: %v\n%s", err, out)
	}
}
