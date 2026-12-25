package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestInputsDiffer checks issue #138: the model of an input does not give the
// same value for two calls with the same arguments. Each function of
// testdata/inputs reads an input two times, and its contract says that the
// two values are the same, which is false in Go. Before the fix, GoM had no
// state, so the two calls were one Lean term and such a proof went through
// (two time.Now() were equal, and readerRead r1 p = readerRead r2 p by rfl).
// Now each function runs in GoIO, and go_verify with the models unfolded
// cannot prove the contract; it still proves that the function does not
// panic, so the failure is the contract and not the model.
func TestInputsDiffer(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "inputs"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models := "Std.timeNow, Std.timeSince, Std.readerRead, Std.readAt, Std.osReadFile, Std.osWriteFile, " +
		"Std.osOpen, Std.fileClose, Std.bufferWriteTo, Std.sliceIsNil, World.fresh, now"
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	want := map[string]bool{"SameNow": true, "SameSince": true, "SameRead": true, "SameFile": true, "SameClose": true, "SameNowCall": true, "SameWriteTo": true, "SameNil": true}
	for _, fn := range res.Funcs {
		if !want[fn.Name] {
			continue
		}
		delete(want, fn.Name)
		if !fn.Input {
			t.Errorf("%s does not run in GoIO", fn.Name)
			continue
		}
		intro := ""
		if len(fn.Params) > 0 {
			intro = "  intro " + strings.Join(fn.Params, " ") + "\n"
		}
		binders := ""
		for _, p := range fn.Params {
			binders += " " + p
		}
		quant := ""
		if binders != "" {
			quant = "∀" + binders + ", "
		}
		// The function does not panic, for each world.
		fmt.Fprintf(&ok, "\ntheorem %s.noPanic : %s⦃ fun _ => True ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  go_verify [%s, %s]\n",
			fn.Name, quant, fn.Name, binders, intro, fn.Name, models)
		// The contract (the two values are the same) has no proof.
		src := res.Gen + fmt.Sprintf("\nnamespace %s\n\ntheorem %s.same : %s.spec := by\n%s  go_verify [%s, %s]\n\nend %s\n",
			res.Namespace, fn.Name, fn.Name, intro, fn.Name, models, res.Namespace)
		out, err := runLeanFile(lean, src, false)
		if err == nil {
			t.Errorf("%s: Lean proved that the two inputs are the same:\n%s", fn.Name, out)
			continue
		}
		if !strings.Contains(out, "go_verify could not prove this condition") {
			t.Errorf("%s: Lean failed, but not in the proof:\n%s", fn.Name, out)
		}
	}
	for name := range want {
		t.Errorf("no function %s", name)
	}
	fmt.Fprintf(&ok, "\nend %s\n", res.Namespace)
	if out, err := runLeanFile(lean, ok.String(), false); err != nil {
		t.Errorf("Lean did not prove that the functions do not panic: %v\n%s", err, out)
	}
}
