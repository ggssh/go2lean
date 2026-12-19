package regexps

import (
	"reflect"
	"testing"
)

func TestRegexps(t *testing.T) {
	if !Valid("a(b)") || Valid("a(b") || Valid("*a") || Valid("a**") {
		t.Error("Valid")
	}
	if !Matches("^a+b$", "aab") || Matches("^a+b$", "abb") || !MatchesDirect("b", "abc") {
		t.Error("Matches")
	}
	if First(`\d+`, "ab 123 4") != "123" {
		t.Error("First")
	}
	if got := Groups(`(\w+)@(\w+)`, "x joe@home y"); !reflect.DeepEqual(got, []string{"joe@home", "joe", "home"}) {
		t.Errorf("Groups %q", got)
	}
	if GroupCount("(a)(?:b)(c)") != 2 || GroupCount("(") != -1 || !GroupsOK("(a)|b", "b") {
		t.Error("GroupCount")
	}
	if got := Where("b+", "abbc"); !reflect.DeepEqual(got, []int{1, 3}) {
		t.Errorf("Where %v", got)
	}
	if got := WhereGroups("(a)|(b)", "b"); !reflect.DeepEqual(got, []int{0, 1, -1, -1, 0, 1}) {
		t.Errorf("WhereGroups %v", got)
	}
	if got := All("a*", "baab", -1); !reflect.DeepEqual(got, []string{"", "aa", ""}) {
		t.Errorf("All %q", got)
	}
	if Replace("(a)b", "abab") != "<a><a>" || ReplaceBraces("(a)", "a") != "ax$" || ReplaceLiteral("a", "aa") != "$1$1" {
		t.Error("Replace")
	}
	if Quote("a.b") != `a\.b` || !QuotedMatches("a.b*") || Source("a+") != "a+" {
		t.Error("Quote")
	}
	if a, b, c, ok := Version("v1.20.3"); a != "1" || b != "20" || c != "3" || !ok {
		t.Error("Version")
	}
	if Named("k=12 z=") != "12:k :z" {
		t.Errorf("Named %q", Named("k=12 z="))
	}
	if len(Battery("abc 12.5 xo")) == 0 {
		t.Error("Battery")
	}
}

func TestLimits(t *testing.T) {
	want := []bool{true, false, true, false, true, false, false, true, false, false, true, false, false, true, true, false, false, false, true, true, true, false, true, false, true}
	if got := Limits(); !reflect.DeepEqual(got, want) {
		t.Errorf("Limits %v", got)
	}
	if got := Octal("a\nb ab \x00\x07 A"); got != "<a\nb> <ab> <\x00\x07> <A>" {
		t.Errorf("Octal %q", got)
	}
	if got := SameName("aab"); got != "<aa><b>" {
		t.Errorf("SameName %q", got)
	}
}

func TestSplit(t *testing.T) {
	for _, tc := range []struct {
		pattern, s string
		n          int
		want       []string
	}{
		{",", "a,b", 0, nil},
		{",", "a,b", 1, []string{"a,b"}},
		{",", "a,b,c", 2, []string{"a", "b,c"}},
		{",", ",a,,", -1, []string{"", "a", "", ""}},
		{"a*", "", -1, []string{""}},
		{"^|$", "abc", -1, []string{"abc"}},
		{"", "", -1, []string{}},
		{"", "éa\xff", -1, []string{"é", "a", "\xff"}},
	} {
		if got := Split(tc.pattern, tc.s, tc.n); !reflect.DeepEqual(got, tc.want) {
			t.Errorf("Split(%q, %q, %d) = %q, want %q", tc.pattern, tc.s, tc.n, got, tc.want)
		}
	}
}

func TestMatchBytes(t *testing.T) {
	for _, tc := range []struct {
		pattern string
		b       []byte
		want    bool
	}{
		{"^$", nil, true},
		{"^.$", []byte("é"), true},
		{"^.$", []byte("ab"), false},
		{"^\uFFFD$", []byte{0xff}, true},
		{"a.b", []byte{'a', 0, 'b'}, true},
		{"(", []byte("invalid pattern"), false},
	} {
		if got, text := MatchBytes(tc.pattern, tc.b); got != tc.want || text != tc.want {
			t.Errorf("MatchBytes(%q, %q) = %t, %t, want both %t", tc.pattern, tc.b, got, text, tc.want)
		}
	}
}
