package regexps

import (
	"reflect"
	"testing"
)

func TestAllOffsets(t *testing.T) {
	for _, tc := range []struct {
		pattern, src string
		n            int
		groups       bool
		want         [][]int
	}{
		{"(a)?(b)", "b ab", -1, true, [][]int{{0, 1, -1, -1, 0, 1}, {2, 4, 2, 3, 3, 4}}},
		{"(a)?(b)", "b ab", -1, false, [][]int{{0, 1}, {2, 4}}},
		{"(?P<x>é)", "aéé", 1, true, [][]int{{1, 3, 1, 3}}},
		{"()", "é", -2, true, [][]int{{0, 0, 0, 0}, {2, 2, 2, 2}}},
		{"a*", "a", -1, false, [][]int{{0, 1}}},
		{"(.)", "\xffé", 2, true, [][]int{{0, 1, 0, 1}, {1, 3, 1, 3}}},
		{"a", "aa", 0, false, nil},
		{"z", "aa", -1, true, nil},
		{"(", "aa", -1, true, nil},
	} {
		a, b := AllOffsets(tc.pattern, []byte(tc.src), tc.n, tc.groups)
		if !reflect.DeepEqual(a, tc.want) || !reflect.DeepEqual(b, tc.want) {
			t.Errorf("AllOffsets(%q, %q, %d, %v) = %v, %v, want both %v", tc.pattern, tc.src, tc.n, tc.groups, a, b, tc.want)
		}
	}
}
