package regexps

import "testing"

func TestCaptureNames(t *testing.T) {
	for i, want := range []string{"", "", "x", "x", "tail"} {
		if name, index := DuplicateCapture(i); name != want || index != 2 {
			t.Errorf("DuplicateCapture(%d) = (%q, %d), want (%q, 2)", i, name, index, want)
		}
	}
	for _, tc := range []struct {
		pattern, key string
		i            int
		name         string
		index, count int
	}{
		{"", "", 0, "", -1, 1},
		{"(a)(?<b>b)", "", 2, "b", -1, 3},
		{"(?P<a>x)", "A", 1, "a", -1, 2},
		{"(?<1>x)", "1", -1, "", 1, 2},
		{"(?<x>a)?", "x", 2, "", 1, 2},
		{"(", "x", 0, "", -1, 0},
	} {
		if name, index := Capture(tc.pattern, tc.key, tc.i); name != tc.name || index != tc.index {
			t.Errorf("Capture(%q, %q, %d) = (%q, %d), want (%q, %d)", tc.pattern, tc.key, tc.i, name, index, tc.name, tc.index)
		}
		if count, n := NameCount(tc.pattern); count != tc.count || count != n+1 {
			t.Errorf("NameCount(%q) = (%d, %d), want (%d, %d)", tc.pattern, count, n, tc.count, tc.count-1)
		}
	}
}
