package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestReadNotLost checks issue #141 where the model does not know the bytes
// that a read gives (an *os.File, an io.Reader), so that the differential
// test cannot compare them. Each caller in testdata/readlost gives the byte
// of its buffer after a function of the package read into it, and its
// contract says that the byte is still 0, which is false in Go. Before the
// fix, the function did not give the buffer back, and the proof below
// (vcgen, the steps of go_verify, then simp_all) proved each contract. Now
// it does not; go_verify still proves that each caller does not panic, so
// the failure is the contract and not the model.
func TestReadNotLost(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "readlost"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	// Each caller and the function that it calls.
	want := map[string]string{"Caller": "FillFile", "CallerReader": "FillReader"}
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	for _, fn := range res.Funcs {
		fill, found := want[fn.Name]
		if !found {
			continue
		}
		delete(want, fn.Name)
		if !fn.Input {
			t.Errorf("%s does not run in GoIO", fn.Name)
			continue
		}
		intro := "  intro " + strings.Join(fn.Params, " ") + "\n"
		binders := " " + strings.Join(fn.Params, " ")
		fmt.Fprintf(&ok, "\ntheorem %s.noPanic : ∀%s, ⦃ fun _ => True ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  go_verify [%s, %s]\n",
			fn.Name, binders, fn.Name, binders, intro, fn.Name, fill)
		src := res.Gen + fmt.Sprintf("\nnamespace %s\n\ntheorem %s.zero : %s.spec := by\n%s  vcgen [%s, %s]\n  all_goals (go_auto; try (simp_all <;> decide))\n\nend %s\n",
			res.Namespace, fn.Name, fn.Name, intro, fn.Name, fill, res.Namespace)
		out, err := runLeanFile(lean, src, false)
		if err == nil {
			t.Errorf("%s: Lean proved that the caller keeps its old byte:\n%s", fn.Name, out)
			continue
		}
		if !strings.Contains(out, "unsolved goals") {
			t.Errorf("%s: Lean failed, but not in the proof:\n%s", fn.Name, out)
		}
	}
	for name := range want {
		t.Errorf("no function %s", name)
	}
	fmt.Fprintf(&ok, "\nend %s\n", res.Namespace)
	if out, err := runLeanFile(lean, ok.String(), false); err != nil {
		t.Errorf("Lean did not prove that the callers do not panic: %v\n%s", err, out)
	}
}
