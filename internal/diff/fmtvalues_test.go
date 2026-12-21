package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

func TestFmtValues(t *testing.T) {
	t.Parallel()
	const cases = 24
	r, err := Run(filepath.Join("testdata", "fmtvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Mismatches)+len(r.Failed)+len(r.Skipped)+len(r.Unknown) != 0 {
		t.Fatalf("expected exact formatting: %+v", r)
	}
	for _, name := range []string{"Std.fmtSprint", "Std.fmtSprintf"} {
		if c := r.Coverage[name]; c == nil || c.Compared != 3*cases {
			t.Errorf("%s: want %d comparisons, got %+v", name, 3*cases, c)
		}
	}
}

// A literal fallback must print its marker at each use, even with closed
// term extraction enabled. The intervening exact calls must print none.
func TestFmtPlaceholderCalls(t *testing.T) {
	t.Parallel()
	const src = `import Go2Lean.Strings
open Go2Lean

def main : IO Unit := do
  for i in [0, 1, 2] do
    IO.eprintln s!"GO2LEAN-CALL {i}"
    if i == 1 then
      IO.println (sprintfText (.ofString "%d") [.int "int" 1]).size
      IO.println (sprintText [.int "int" 1]).size
      IO.println (sprintlnText [.int "int" 1]).size
      IO.println (errorfText (.ofString "%d") [.int "int" 1]).size
    else
      IO.println (sprintfText (.ofString "%x") [.int "int" 1]).size
      IO.println (sprintText [.err none]).size
      IO.println (sprintlnText [.err none]).size
      IO.println (errorfText (.ofString "%x") [.int "int" 1]).size
`
	_, stderr, err := runLean(needLean(t), src)
	if err != nil {
		t.Fatal(err)
	}
	phs, _ := placeholdersByCall(stderr, 3)
	want := []string{"errorfOther", "sprintOther", "sprintfOther", "sprintlnOther"}
	for i, got := range phs {
		slices.Sort(got)
		if i == 1 && len(got) == 0 || i != 1 && slices.Equal(got, want) {
			continue
		}
		t.Fatalf("call %d: unexpected markers %v\n%s", i, got, stderr)
	}
}
