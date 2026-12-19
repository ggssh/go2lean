package diff

import (
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
)

// TestGoldensBuild builds the Lean output of each golden test of the
// translator (internal/translate/testdata/*/expected.lean). TestGolden
// compares the output as text, so a golden whose output does not build
// went unseen: osmodels had `fmtArg "int" 1`, a Nat (issue #141).
func TestGoldensBuild(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	files, err := filepath.Glob(filepath.Join("..", "translate", "testdata", "*", "expected.lean"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no golden outputs")
	}
	sem := make(chan struct{}, runtime.NumCPU())
	var wg sync.WaitGroup
	for _, file := range files {
		src, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		name := filepath.Base(filepath.Dir(file))
		wg.Add(1)
		go func() {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			if out, err := runLeanFile(lean, string(src), false); err != nil {
				t.Errorf("%s: the output does not build: %v\n%s", name, err, out)
			}
		}()
	}
	wg.Wait()
}
