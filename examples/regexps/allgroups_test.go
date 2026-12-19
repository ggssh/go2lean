package regexps

import (
	"reflect"
	"testing"
)

func TestAllGroups(t *testing.T) {
	for _, tc := range []struct {
		pattern, s string
		n          int
		want       [][]string
	}{
		{"(a)?(b)", "b ab", -1, [][]string{{"b", "", "b"}, {"ab", "a", "b"}}},
		{"(?P<x>é)", "éé", 1, [][]string{{"é", "é"}}},
		{"(a)", "aa", 0, nil},
		{"()", "é", -2, [][]string{{"", ""}, {"", ""}}},
		{"a*", "a", -1, [][]string{{"a"}}},
		{"(.)", "\xff", 2, [][]string{{"\xff", "\xff"}}},
		{"z", "a", -1, nil},
		{"(", "a", -1, nil},
	} {
		rows, count := AllGroups(tc.pattern, tc.s, tc.n)
		if !reflect.DeepEqual(rows, tc.want) || count != len(tc.want) {
			t.Errorf("AllGroups(%q, %q, %d) = %q, %d, want %q, %d", tc.pattern, tc.s, tc.n, rows, count, tc.want, len(tc.want))
		}
	}
}
