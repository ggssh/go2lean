package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// A module with a go directive before 1.18 has no any (github.com/google/uuid
// has none, so it is Go 1.16), and the differential test of its functions
// must build. A named array of bytes with a String method, as uuid.UUID, is
// shown as its elements on the Go side, as the Lean side does.
var oldGoFiles = map[string]string{
	"go.mod": "module oldgo\n",
	"p/p.go": `package p

import (
	"database/sql/driver"
	"fmt"
)

type ID [4]byte

func (id ID) String() string { return fmt.Sprintf("%d-%d", id[0], id[1]) }

type IDs []uint8

func (s IDs) String() string { return "ids" }

func Make(b byte) ID { return ID{b, b + 1, 2, 3} }

func MakeIDs(b byte) IDs { return IDs{b, 7} }

func IsNil(x interface{}) bool { return x == nil }

func SQLValue(b byte) (driver.Value, error) {
	if b == 0 { return nil, nil }
	return fmt.Sprintf("id-%d", b), nil
}

func SQLValueString(v driver.Value) bool {
	s, ok := v.(string)
	return ok && s != ""
}

func SQLValueFromAny(x interface{}) bool {
	v, ok := x.(driver.Value)
	return ok && v != nil
}

func SQLValueFromError(x error) bool {
	v, ok := x.(driver.Value)
	return ok && v != nil
}
`,
}

func TestOldGoAndNamedArrays(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	for name, src := range oldGoFiles {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(filepath.Join(dir, "p"), Options{LeanDir: lean, Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{
		"Make", "MakeIDs", "IsNil", "SQLValue", "SQLValueString", "SQLValueFromAny", "SQLValueFromError",
	} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}
