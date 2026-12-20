package diff

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestHeapFrame checks that rebinding a package pointer after an allocation
// keeps every old cell, including any that another package variable aliases.
func TestHeapFrame(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	dir := filepath.Join("testdata", "heapframe")
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + fmt.Sprintf(`
namespace %[1]s

example (h0 : Mem) (v : Int64) :
    ⦃ fun h => h = h0 ⦄ Push v
    ⦃ fun _ h => Store.Extends h0.heapNode h.heapNode ∧ h.saved = h0.saved ∧
        (Heap.at! h h.top).Next = h0.top ⦄ := by
  vcgen [Push]
  all_goals go_mem
  all_goals simp [Heap.at!]

end %[1]s
`, res.Namespace)
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("Push allocation frame: %v\n%s", err, out)
	}
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 25, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 || len(rep.Skipped) > 0 || len(rep.Mismatches) > 0 {
		t.Fatalf("%d calls, skipped %v, mismatches %v", rep.Calls, rep.Skipped, rep.Mismatches)
	}
}
