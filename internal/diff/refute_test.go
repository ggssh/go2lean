package diff

import (
	"reflect"
	"testing"
)

// TestRefuteOutput reads the output of Lean that go2lean refute uses: the
// placeholders that the compiled model reached (issue #144) and the axioms
// of a proof.
func TestRefuteOutput(t *testing.T) {
	t.Parallel()
	out := "GO2LEAN-PLACEHOLDER parseDurationValue\nPRE true\nGO2LEAN-PLACEHOLDER parseDurationError\nGO2LEAN-PLACEHOLDER parseDurationValue\nRESULT 0\n"
	if got, want := placeholdersIn(out), []string{"parseDurationError", "parseDurationValue"}; !reflect.DeepEqual(got, want) {
		t.Errorf("placeholdersIn = %v, want %v", got, want)
	}
	if got := placeholdersIn("PRE true\nRESULT 1\n"); got != nil {
		t.Errorf("placeholdersIn of no placeholder = %v", got)
	}
	for _, tc := range []struct {
		out  string
		axs  []string
		read bool
	}{
		{"'m.F.refuted' depends on axioms: [propext,\n Classical.choice,\n Quot.sound,\n F.refuted._native.native_decide.ax_1_3]\n",
			[]string{"propext", "Classical.choice", "Quot.sound", "F.refuted._native.native_decide.ax_1_3"}, true},
		{"'m.F.refuted' does not depend on any axioms\n", []string{}, true},
		{"", nil, false},
	} {
		axs, ok := axiomsIn(tc.out)
		if ok != tc.read || !reflect.DeepEqual(axs, tc.axs) {
			t.Errorf("axiomsIn(%q) = %v, %v; want %v, %v", tc.out, axs, ok, tc.axs, tc.read)
		}
	}
}
