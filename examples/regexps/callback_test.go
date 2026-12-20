package regexps

import "testing"

func TestMarkRuns(t *testing.T) {
	for _, tc := range []struct{ input, want string }{
		{"", "|"},
		{"aaa", "$1"},
		{"baab", "|b$1b|"},
		{"é", "|é|"},
		{"a\xffa", "$1\xff$1"},
		{"\xff\x00", "|\xff|\x00|"},
	} {
		if got := MarkRuns(tc.input); got != tc.want {
			t.Errorf("MarkRuns(%q) = %q, want %q", tc.input, got, tc.want)
		}
	}
}
