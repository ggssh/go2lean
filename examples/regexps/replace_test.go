package regexps

import "testing"

func TestLiteralBytes(t *testing.T) {
	for _, tc := range []struct{ pattern, src, repl, want string }{
		{"(a)", "aba", "$1", "$1b$1"},
		{"(?P<x>a)", "aa", "${x}", "${x}${x}"},
		{"", "éa", "-", "-é-a-"},
		{"a*", "a", "x", "x"},
		{"x", "abc", "z", "abc"},
		{"b", "abc", "", "ac"},
		{"\uFFFD", "a\xffb", "\xfe\x00", "a\xfe\x00b"},
		{"(", "abc", "z", ""},
	} {
		got, text := LiteralBytes(tc.pattern, []byte(tc.src), []byte(tc.repl))
		if got != tc.want || text != tc.want {
			t.Errorf("LiteralBytes(%q, %q, %q) = %q, %q, want both %q", tc.pattern, tc.src, tc.repl, got, text, tc.want)
		}
	}
}
