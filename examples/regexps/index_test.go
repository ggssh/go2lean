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
