package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestReadFullTail checks issue #381 and #378 at the level of proofs. The
// reader of the model is opaque, so the differential test cannot compare the
// bytes that io.ReadFull wrote into a named array; each function in
// testdata/readfulltail has a contract about the array after the read. The
// contract of Full, Short, Tail, Read and Field says that a byte that a
// reader could have written is still zero: it is false in Go (a Reader may
// use all of p as scratch space, even when it returns no bytes), so Lean
// must not prove it; if the model gave the tail back unchanged, or did not
// write the array back, a proof would go through. The contract of Outside
// is about bytes that no slice of the call reaches, and is true, so Lean
// must prove it: the check does not fail only because everything is lost.
// Every function must also be proved free of panics.
func TestReadFullTail(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "readfulltail"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	unprovable := map[string]bool{"Full": true, "Short": true, "Tail": true, "Read": true, "Field": true}
	provable := map[string]bool{"Outside": true}
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	for _, fn := range res.Funcs {
		if !unprovable[fn.Name] && !provable[fn.Name] {
			continue
		}
		delete(unprovable, fn.Name)
		delete(provable, fn.Name)
		intro := "  intro " + strings.Join(fn.Params, " ") + "\n"
		binders := " " + strings.Join(fn.Params, " ")
		fmt.Fprintf(&ok, "\ntheorem %s.noPanic : ∀%s, ⦃ fun _ => True ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  vcgen [%s]\n  all_goals (go_auto; try (simp_all <;> decide))\n",
			fn.Name, binders, fn.Name, binders, intro, fn.Name)
		proof := fmt.Sprintf("theorem %s.zero : %s.spec := by\n%s  vcgen [%s]\n  all_goals (go_auto; try (simp_all <;> decide))\n", fn.Name, fn.Name, intro, fn.Name)
		wantProof := fn.Name == "Outside"
		src := res.Gen + fmt.Sprintf("\nnamespace %s\n\n%s\nend %s\n", res.Namespace, proof, res.Namespace)
		out, err := runLeanFile(lean, src, false)
		switch {
		case wantProof && err != nil:
			t.Errorf("%s: Lean did not prove a contract about bytes that the read does not reach:\n%s", fn.Name, out)
		case !wantProof && err == nil:
			t.Errorf("%s: Lean proved a false claim about the bytes that the reader left in the array:\n%s", fn.Name, out)
		case !wantProof && !strings.Contains(out, "unsolved goals"):
			t.Errorf("%s: Lean failed, but not in the proof:\n%s", fn.Name, out)
		}
	}
	for name := range unprovable {
		t.Errorf("no function %s", name)
	}
	for name := range provable {
		t.Errorf("no function %s", name)
	}
	fmt.Fprintf(&ok, "\nend %s\n", res.Namespace)
	if out, err := runLeanFile(lean, ok.String(), false); err != nil {
		t.Errorf("Lean did not prove that the functions do not panic: %v\n%s", err, out)
	}
}
