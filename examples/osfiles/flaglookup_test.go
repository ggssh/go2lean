package osfiles

import (
	"flag"
	"testing"
)

func TestFreshLookup(t *testing.T) {
	for _, key := range []string{"", "sample", "missing"} {
		if FreshLookup("sample", key) {
			t.Errorf("FreshLookup(%q, %q) = true, want false", "sample", key)
		}
	}
}

func TestFlagDetails(t *testing.T) {
	check := func(fs *flag.FlagSet, key, wantName, wantUsage, wantDefault string, wantFound bool) {
		t.Helper()
		name, usage, def, found := FlagDetails(fs, key)
		if name != wantName || usage != wantUsage || def != wantDefault || found != wantFound {
			t.Errorf("FlagDetails(fs, %q) = (%q, %q, %q, %t), want (%q, %q, %q, %t)",
				key, name, usage, def, found, wantName, wantUsage, wantDefault, wantFound)
		}
	}

	check(nil, "mode", "", "", "", false)
	fs := flag.NewFlagSet("sample", flag.ContinueOnError)
	check(fs, "mode", "", "", "", false)
	mode := fs.String("mode", "safe", "run mode")
	check(fs, "mode", "mode", "run mode", "safe", true)
	check(fs, "missing", "", "", "", false)

	if err := fs.Parse([]string{"-mode=fast"}); err != nil {
		t.Fatal(err)
	}
	if *mode != "fast" {
		t.Fatalf("parsed mode = %q, want fast", *mode)
	}
	check(fs, "mode", "mode", "run mode", "safe", true)

	// Changing the public field does not rekey the flag set's lookup table.
	fs.Lookup("mode").Name = "renamed"
	check(fs, "mode", "renamed", "run mode", "safe", true)
	check(fs, "renamed", "", "", "", false)
}
