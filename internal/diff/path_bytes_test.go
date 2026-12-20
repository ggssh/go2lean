package diff

import (
	"fmt"
	"math/rand"
	"path"
	"path/filepath"
	"strings"
	"testing"
)

// Compare the byte-level models with path and the Unix filepath functions.
// Include paths that differ in where Split, Ext and Base stop scanning.
func TestPathBytes(t *testing.T) {
	t.Parallel()
	if filepath.Separator != '/' {
		t.Skip("Unix paths only")
	}
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Path
open Go2Lean Go2Lean.Std

structure PathObs where
  clean : GoString
  dir : GoString
  base : GoString
  splitDir : GoString
  file : GoString
  ext : GoString
  absolute : Bool
  slashes : GoString
  joined : GoString
  fileJoined : GoString
  deriving DecidableEq, Repr

def observePath (s : GoString) (parts : Slice GoString) : GoM PathObs := do
  let (d, f) ← pathSplit s
  return ⟨← pathClean s, ← pathDir s, ← pathBase s, d, f, ← pathExt s, ← pathIsAbs s,
          ← filepathSlash s, ← pathJoin parts, ← filepathJoin parts⟩

def checkPath (i : Nat) (s : GoString) (parts : Slice GoString) (want : PathObs) : IO Unit := do
  match observePath s parts with
  | .ok got =>
    unless got == want do
      throw (IO.userError s!"path {i}: got {repr got}, want {repr want}")
  | .error err => throw (IO.userError s!"path {i}: {repr err}")

def main : IO Unit := do
`)
	paths := []string{
		"", "/", "///", ".", "..", "../..", "../../a/b/../..", "/../../a",
		"a/..//../b", "a//b/.", "d.ext/file", "d/.hidden", "a.b.c", "a..", ".dot/",
		"\\a\\b.c", "α/β.π", "\xff.\xfe", "x/\x00/.\xff", "a/..x/..",
	}
	joins := [][]string{
		nil, {""}, {"", "", ""}, {"", "/", "..", "x"},
		{"a", "", "/b", "..", "."}, {"..", "..", "a", "../b"}, {"//", "a", "../../.."},
	}
	rng := rand.New(rand.NewSource(491))
	alphabet := []byte("///...ab\\\x00\x80\xff")
	for range 16 {
		p := make([]byte, 1+rng.Intn(12))
		for i := range p {
			p[i] = alphabet[rng.Intn(len(alphabet))]
		}
		paths = append(paths, string(p))
	}
	lit := func(s string) string { return stringValue(s).leanLit }
	for i, p := range paths {
		var parts []string
		if i < len(joins) {
			parts = joins[i]
		} else {
			parts = []string{"", p, paths[rng.Intn(len(paths))], ""}
		}
		d, f := path.Split(p)
		fd, ff := filepath.Split(p)
		if d != fd || f != ff || path.Clean(p) != filepath.Clean(p) ||
			path.Dir(p) != filepath.Dir(p) || path.Base(p) != filepath.Base(p) ||
			path.Ext(p) != filepath.Ext(p) || path.IsAbs(p) != filepath.IsAbs(p) ||
			filepath.ToSlash(p) != filepath.FromSlash(p) {
			t.Fatalf("Unix filepath and path diverged on %q", p)
		}
		var elems []string
		for _, e := range parts {
			elems = append(elems, lit(e))
		}
		fmt.Fprintf(&src, "  checkPath %d %s (.ofList [%s]) ⟨%s,%s,%s,%s,%s,%s,%t,%s,%s,%s⟩\n",
			i, lit(p), strings.Join(elems, ", "),
			lit(path.Clean(p)), lit(path.Dir(p)), lit(path.Base(p)), lit(d), lit(f),
			lit(path.Ext(p)), path.IsAbs(p), lit(filepath.ToSlash(p)),
			lit(path.Join(parts...)), lit(filepath.Join(parts...)))
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
