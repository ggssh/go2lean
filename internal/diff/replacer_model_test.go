package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestReplacerModel compares output bytes even for empty keys that insert
// between the bytes of a rune. Exercise all four Go replacement algorithms
// and both public panic paths.
func TestReplacerModel(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Replacer
open Go2Lean

def report (x : GoM GoString) : IO Unit := do
  match x with
  | .ok s => IO.println s.data.toList
  | .error (.panic msg) => IO.println ("panic " ++ msg)
  | _ => throw (IO.userError "unexpected exit")

def main : IO Unit := do
  report (Std.replacerReplace none default)
`)
	goResult := func(f func() string) (result string) {
		defer func() {
			if r := recover(); r != nil {
				result = "panic " + strings.TrimPrefix(fmt.Sprint(r), "runtime error: ")
			}
		}()
		return strings.ReplaceAll(fmt.Sprint([]byte(f())), " ", ", ")
	}
	var nilReplacer *strings.Replacer
	want := []string{goResult(func() string { return nilReplacer.Replace("") })}
	labels := []string{"nil receiver"}
	literal := func(s string) string {
		return "GoString.ofList " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	for _, tc := range []struct {
		args []string
		s    string
	}{
		{nil, "untouched\xff"},
		{[]string{"unpaired"}, ""},
		{[]string{"a", "b", "c"}, "a"},
		{[]string{"aa", "aaa"}, "aaaaa"},
		{[]string{"a", "b", "b", "a", "a", "x"}, "abba"},
		{[]string{"a", "", "a", "bad", "b", "aa"}, "aabba"},
		{[]string{"a", "1", "aa", "2"}, "aaa"},
		{[]string{"aa", "2", "a", "1"}, "aaa"},
		{[]string{"", "!"}, ""},
		{[]string{"", "!"}, "é\xff"},
		{[]string{"", "!", "ab", "A", "", "?"}, "ababx"},
		{[]string{"ab", "A", "", "!", "a", "B"}, "aba"},
		{[]string{"\xff\x00", "\x80", "\xff", "?", "\x00", ""}, "\xff\x00\xff"},
	} {
		var args []string
		for _, arg := range tc.args {
			args = append(args, literal(arg))
		}
		fmt.Fprintf(&src, "  report (Std.stringsNewReplacer (Slice.ofList [%s]) >>= fun r => Std.replacerReplace r (%s))\n",
			strings.Join(args, ", "), literal(tc.s))
		want = append(want, goResult(func() string { return strings.NewReplacer(tc.args...).Replace(tc.s) }))
		labels = append(labels, fmt.Sprintf("NewReplacer(%q).Replace(%q)", tc.args, tc.s))
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("expected %d results, got %q", len(want), got)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("%s: Go %q Lean %q", labels[i], w, got[i])
		}
	}
}
