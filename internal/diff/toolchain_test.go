package diff

import (
	"bytes"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestReportToolchainWarning(t *testing.T) {
	r := &Report{Unicode: []string{"Std.stringsToLower"}, Toolchain: translate.Toolchain{Go: "go1.24.7", Unicode: "15.0.0"}}
	var b bytes.Buffer
	r.Print(&b, "p")
	for _, want := range []string{"WARNING", "Std.stringsToLower", "Unicode 15.0.0", "not with Go " + translate.TargetGo} {
		if !strings.Contains(b.String(), want) {
			t.Errorf("no %q in\n%s", want, b.String())
		}
	}
	r.Mismatches = []Mismatch{{Call: "F(1)", Go: "a", Lean: "b"}}
	b.Reset()
	r.Print(&b, "p")
	if !strings.Contains(b.String(), "can come from the Unicode versions") {
		t.Errorf("a difference gets no caveat:\n%s", b.String())
	}
	// No warning for the target, or for a package that reads no tables.
	for _, r := range []*Report{
		{Unicode: []string{"x"}, Toolchain: translate.Toolchain{Unicode: translate.TargetUnicode}},
		{Toolchain: translate.Toolchain{Unicode: "15.0.0"}},
	} {
		b.Reset()
		r.Print(&b, "p")
		if strings.Contains(b.String(), "WARNING") {
			t.Errorf("warning without a cause:\n%s", b.String())
		}
	}
}

// TestRequireTargetGo: with the option, Run refuses before it runs
// anything if the go command has another Unicode version.
func TestRequireTargetGo(t *testing.T) {
	tc := translate.FindToolchain(".")
	if tc.Matches() {
		t.Skipf("this go is %s: the target", tc.Describe())
	}
	_, err := Run("../../examples/text", Options{RequireTargetGo: true})
	if err == nil || !strings.Contains(err.Error(), "depend on the Unicode tables") {
		t.Fatalf("got %v", err)
	}
}

// TestDynamicRegexpWarns: a package with regexp.Compile of a pattern that is
// not a constant gets the warning of run-diff, and -require-target-go refuses
// it, on a Go with another Unicode version (#561).
func TestDynamicRegexpWarns(t *testing.T) {
	tc := translate.FindToolchain(".")
	if tc.Matches() {
		t.Skipf("this go is %s: the target", tc.Describe())
	}
	_, err := Run("../translate/testdata/dynregexp", Options{RequireTargetGo: true})
	if err == nil || !strings.Contains(err.Error(), "Std.regexpCompile") {
		t.Fatalf("got %v", err)
	}
}
