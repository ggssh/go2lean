package diff

import (
	"os"
	"path/filepath"
	"testing"
)

// fmt.Errorf wraps the operand of a %w verb with flags, a width or a
// precision, wraps each of several %w operands, and evaluates the operands
// once (issue #485). Go and the model must agree on each result.
const errorfWrapSrc = `package errorfwrapdiff

import (
	"errors"
	"fmt"
	"io"
)

var calls int

func bump() error {
	calls++
	return io.EOF
}

func Plain() bool  { return errors.Is(fmt.Errorf("%w", io.EOF), io.EOF) }
func Prec() bool   { return errors.Is(fmt.Errorf("%.2w", io.EOF), io.EOF) }
func Width() bool  { return errors.Is(fmt.Errorf("%5w", io.EOF), io.EOF) }
func Minus() bool  { return errors.Is(fmt.Errorf("%-w", io.EOF), io.EOF) }
func Plus() bool   { return errors.Is(fmt.Errorf("%+w", io.EOF), io.EOF) }
func Both() bool   { return errors.Is(fmt.Errorf("%5.2w", io.EOF), io.EOF) }
func Second() bool { return errors.Is(fmt.Errorf("%w %w", errors.New("a"), io.EOF), io.EOF) }
func Unwrap1() bool { return errors.Unwrap(fmt.Errorf("%.2w", io.EOF)) == io.EOF }
func Unwrap2() bool { return errors.Unwrap(fmt.Errorf("%w %w", io.EOF, io.EOF)) == nil }
func Percent() bool { return errors.Is(fmt.Errorf("%%w %w", io.EOF), io.EOF) }
func Prefix(n int) bool { return errors.Is(fmt.Errorf("%d: %w", n, io.EOF), io.EOF) }

func Once() int {
	calls = 0
	_ = fmt.Errorf("%w", bump())
	return calls
}

func Once3() int {
	calls = 0
	_ = fmt.Errorf("%v %w %v", bump(), bump(), bump())
	return calls
}
`

func TestErrorfWrap(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module errorfwrapdiff\n\ngo 1.24\n",
		"e.go":   errorfWrapSrc,
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 10, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Skipped) > 0 {
		t.Errorf("skipped: %v", rep.Skipped)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls", rep.Calls)
}
