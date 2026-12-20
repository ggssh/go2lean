package diff

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// A contract on a package variable refers to the heap at entry. Introducing
// that heap must preserve the exceptional postcondition (issue #626).
func TestHeapReaderContract(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "heapreader"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + fmt.Sprintf(`
namespace %[1]s

attribute [local go_simp] Slice.ofList_data_size List.length_replicate

theorem Set.correct : Set.spec := by
  intro r h0
  go_verify_heap [Set]
go_spec Set.correct

theorem ReadCount.correct : ReadCount.spec := by
  intro source h0
  go_verify_heap [ReadCount]
go_spec ReadCount.correct

-- Check a specific error condition as well as the unrestricted may_panic
-- contract above. No other panic or exit satisfies this condition.
example (h0 : Mem) (e : GoError) :
    ⦃ fun h => h = h0 ∧ True ⦄ (throw e : HeapM Mem Unit)
    ⦃ fun _ _ => False; fun e' => e' = e ⦄ := by
  apply Heap.triple_at
  intro _
  vcgen

end %[1]s
`, res.Namespace)
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("heap reader contracts: %v\n%s", err, out)
	}
}
