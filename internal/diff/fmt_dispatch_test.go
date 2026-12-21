package diff

import (
	"path/filepath"
	"testing"
)

// TestFmtErrorDispatch runs the calls of fmt.Sprintf that the translator
// sends to Std.fmtSprintfError and Std.fmtSprintfQuotedError (issue #640)
// in Go and in the model: every kind of error (nil, sentinels, wrapped,
// values and pointers of the types of the package, strconv and joined
// errors), and keys with quotes, control characters, invalid UTF-8 and
// non-ASCII text for %q. All must agree, with none unknown.
func TestFmtErrorDispatch(t *testing.T) {
	t.Parallel()
	const cases = 60
	rep, err := Run(filepath.Join("testdata", "fmterrors"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < 7*cases || len(rep.Failed)+len(rep.Unknown) != 0 {
		t.Errorf("%d calls, failed %v, unknown %v (skipped %v)", rep.Calls, rep.Failed, rep.Unknown, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
