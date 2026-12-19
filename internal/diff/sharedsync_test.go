package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestSharedSync checks issue #70: an atomic or a sync.Map behind a pointer
// or in a slice is memory that another goroutine can change between two
// operations, so a proof must not equate two loads, nor a load and the
// value of the store before it. Each function of testdata/sharedsync has
// such a contract. Before the fix, the operations were the sequential ones
// on the value in the model, and go_verify proved each contract. Now each
// operation starts from a value of a new tick of the world (Std.syncShared,
// in GoIO), and go_verify with the models unfolded cannot prove the
// contract; it still proves that the function does not panic, so the
// failure is the contract and not the model.
func TestSharedSync(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "sharedsync"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models := "Std.syncShared, World.fresh, Std.atomicLoad, Std.atomicStore, Std.atomicAdd, Std.atomicCompareAndSwap, " +
		"Std.syncMapLoad"
	// For the contract, the models of the map are unfolded too. For no
	// panic, a Store needs the bound on the size that the spec of
	// Std.syncMapShared gives.
	all := models + ", Std.syncMapShared, Std.syncMapStore, Std.syncMapPut"
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	want := map[string]bool{"Counter.SameLoad": true, "Counter.StoreLoad": true, "Counter.AddAdd": true, "Counter.Claimed": true,
		"Plain": true, "Elems": true, "MapStoreLoad": true}
	for _, fn := range res.Funcs {
		if !want[fn.Name] {
			continue
		}
		delete(want, fn.Name)
		if !fn.Input {
			t.Errorf("%s does not run in GoIO", fn.Name)
			continue
		}
		intro := "  intro " + strings.Join(fn.Params, " ") + "\n"
		binders := " " + strings.Join(fn.Params, " ")
		// The function does not panic, for each world and each value of the
		// shared memory.
		fmt.Fprintf(&ok, "\ntheorem %s.noPanic : ∀%s, ⦃ fun _ => True ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  go_verify [%s, %s]\n",
			fn.Name, binders, fn.Name, binders, intro, fn.Name, models)
		// The contract has no proof.
		src := res.Gen + fmt.Sprintf("\nnamespace %s\n\ntheorem %s.same : %s.spec := by\n%s  go_verify [%s, %s]\n\nend %s\n",
			res.Namespace, fn.Name, fn.Name, intro, fn.Name, all, res.Namespace)
		out, err := runLeanFile(lean, src, false)
		if err == nil {
			t.Errorf("%s: Lean proved the contract, which is false in Go when another goroutine writes:\n%s", fn.Name, out)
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

// TestSharedSyncRuns runs the differential test on testdata/sharedsync: with
// one goroutine, the compiled model of Std.syncShared is the value that the
// goroutine knows, so the model gives what Go gives.
func TestSharedSyncRuns(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "sharedsync"), Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}
