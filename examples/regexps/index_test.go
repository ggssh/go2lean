package regexps

import (
	"reflect"
	"testing"
)

func TestWhereBytes(t *testing.T) {
	for _, tc := range []struct {
		pattern string
		b       []byte
		want    []int
	}{
		{"^$", nil, []int{0, 0}},
		{"x", nil, nil},
		{"x", []byte("éx"), []int{2, 3}},
		{"é+", []byte("aéé"), []int{1, 5}},
		{"\uFFFD", []byte{'a', 0xff, 'b'}, []int{1, 2}},
		{"a|ab", []byte("xab"), []int{1, 2}},
		{"(", []byte("x"), nil},
	} {
		if got := WhereBytes(tc.pattern, tc.b); !reflect.DeepEqual(got, tc.want) {
			t.Errorf("WhereBytes(%q, %q) = %v, want %v", tc.pattern, tc.b, got, tc.want)
		}
	}
}

func TestGroupOffsets(t *testing.T) {
	for _, tc := range []struct {
		pattern string
		b       []byte
		groups  int
		want    []int
	}{
		{"a", []byte("ba"), 0, []int{1, 2}},
		{"(a)", nil, 1, nil},
		{"(a)?()", nil, 2, []int{0, 0, -1, -1, 0, 0}},
		{"(a)|(b)", []byte("éb"), 2, []int{2, 3, -1, -1, 2, 3}},
		{"((é)+)", []byte("aéé"), 2, []int{1, 5, 1, 5, 3, 5}},
		{"(\uFFFD)", []byte{'a', 0xff}, 1, []int{1, 2, 1, 2}},
		{"(x){0}", []byte("x"), 1, []int{0, 0, -1, -1}},
		{"(", nil, 0, nil},
	} {
		got, n := GroupOffsets(tc.pattern, tc.b)
		if n != tc.groups || !reflect.DeepEqual(got, tc.want) {
			t.Errorf("GroupOffsets(%q, %q) = %v, %d, want %v, %d", tc.pattern, tc.b, got, n, tc.want, tc.groups)
		}
	}
}
