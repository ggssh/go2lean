package osfiles

import (
	"flag"
	"testing"
)

func TestFreshFlags(t *testing.T) {
	for _, name := range []string{"", "sample"} {
		got, parsed, nflag, narg, arg, found := FreshFlags(name, 0)
		if got != name || parsed || nflag != 0 || narg != 0 || arg != "" || found {
			t.Errorf("FreshFlags(%q, 0) = (%q, %t, %d, %d, %q, %t)", name, got, parsed, nflag, narg, arg, found)
		}
	}
}

func TestFlagInfo(t *testing.T) {
	fs := flag.NewFlagSet("sample", flag.ContinueOnError)
	fs.Bool("debug", false, "enable debugging")
	fs.String("unset", "", "a registered flag left unset")
	if err := fs.Parse([]string{"-debug", "-debug=false", "first", "last"}); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name  string
		index int
		arg   string
		found bool
	}{
		{"debug", 0, "first", true},
		{"unset", 1, "last", true},
		{"missing", 0, "first", false},
		{"debug", -1, "", true},
		{"missing", 2, "", false},
	} {
		name, parsed, nflag, narg, arg, found := FlagInfo(fs, tc.name, tc.index)
		if name != "sample" || !parsed || nflag != 1 || narg != 2 || arg != tc.arg || found != tc.found {
			t.Errorf("FlagInfo(fs, %q, %d) = (%q, %t, %d, %d, %q, %t), want (%q, true, 1, 2, %q, %t)",
				tc.name, tc.index, name, parsed, nflag, narg, arg, found, "sample", tc.arg, tc.found)
		}
	}
	if n, size := FlagArgs(fs); n != 2 || size != 2 {
		t.Errorf("FlagArgs(fs) = (%d, %d), want (2, 2)", n, size)
	}
}

func TestEmptyFlagSets(t *testing.T) {
	for _, fs := range []*flag.FlagSet{nil, new(flag.FlagSet)} {
		name, parsed, nflag, narg, arg, found := FlagInfo(fs, "missing", 0)
		if name != "" || parsed || nflag != 0 || narg != 0 || arg != "" || found {
			t.Errorf("FlagInfo(%p, missing, 0) = (%q, %t, %d, %d, %q, %t)", fs, name, parsed, nflag, narg, arg, found)
		}
		if n, size := FlagArgs(fs); n != 0 || size != 0 {
			t.Errorf("FlagArgs(%p) = (%d, %d), want (0, 0)", fs, n, size)
		}
	}
}
