package libstatus

import "testing"

func TestRows(t *testing.T) {
	rows, err := Rows()
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, r := range rows {
		if seen[r.Key] {
			t.Errorf("%s twice", r.Key)
		}
		seen[r.Key] = true
		switch r.Fidelity {
		case Exact, Assumption, Havoc, Rejected, Unreviewed:
		default:
			t.Errorf("%s: fidelity %q", r.Key, r.Fidelity)
		}
		if (r.Fidelity == Rejected) != (r.Symbol == "") {
			t.Errorf("%s: model %s:%s with fidelity %s", r.Key, r.File, r.Symbol, r.Fidelity)
		}
		if r.Pending() && r.Fidelity != Unreviewed {
			t.Errorf("%s: pending with fidelity %s", r.Key, r.Fidelity)
		}
	}
	if !seen["bytes.Buffer.Grow"] {
		t.Error("bytes.Buffer.Grow has no row")
	}
}

func TestParseErrors(t *testing.T) {
	for _, in := range []string{"a\tb\tc\n", "a\tmodelled\texact\tnocolon\twhy\n"} {
		if _, err := Parse([]byte(in)); err == nil {
			t.Errorf("Parse(%q) has no error", in)
		}
	}
}
