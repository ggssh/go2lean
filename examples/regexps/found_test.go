package regexps

import (
	"reflect"
	"testing"
)

func TestFound(t *testing.T) {
	a, b := FoundBytes(`[[:alpha:]]+`, []byte("12 ab3"))
	if a != "ab" || b != "ab" {
		t.Errorf("FoundBytes = %q, %q", a, b)
	}
	if c, h, c2, h2 := FoundAllBytes(`[[:digit:]]+`, []byte("1 22 333"), 2); c != 2 || c2 != 2 || h != h2 || h == 0 {
		t.Errorf("FoundAllBytes = %d %d %d %d", c, h, c2, h2)
	}
	if c, h, c2, h2 := FoundSubmatchBytes(`(a)(b)?`, []byte("xa")); c != 3 || c2 != 3 || h != h2 {
		t.Errorf("FoundSubmatchBytes = %d %d %d %d", c, h, c2, h2)
	}
	if c, h, c2, h2 := FoundAllSubmatchBytes(`(\w)(\d)?`, []byte("a1 b"), -1); c != 2 || c2 != 2 || h != h2 {
		t.Errorf("FoundAllSubmatchBytes = %d %d %d %d", c, h, c2, h2)
	}
}

func TestLongest(t *testing.T) {
	first, groups := LongestMatch(`a(|b)`, "ab", false)
	if first != "a" || !reflect.DeepEqual(groups, []string{"a", ""}) {
		t.Errorf("first-match mode: %q %q", first, groups)
	}
	first, groups = LongestMatch(`a(|b)`, "ab", true)
	if first != "ab" || !reflect.DeepEqual(groups, []string{"ab", "b"}) {
		t.Errorf("longest mode: %q %q", first, groups)
	}
	if _, _, ok := LongestAll(`(`, "x"); ok {
		t.Error("a bad pattern matched")
	}
	a, i, b, j := LongestTable(0, "ab")
	if !reflect.DeepEqual(a, []string{"a"}) || !reflect.DeepEqual(i, []int{0, 1}) ||
		!reflect.DeepEqual(b, []string{"ab"}) || !reflect.DeepEqual(j, []int{0, 2}) {
		t.Errorf("LongestTable = %q %v %q %v", a, i, b, j)
	}
}

func TestPosixClasses(t *testing.T) {
	a, b := PosixClasses(14, "ab 1-2 c")
	if !reflect.DeepEqual(a, []string{" 1-2 "}) || !reflect.DeepEqual(b, a) {
		t.Errorf("PosixClasses = %q, %q", a, b)
	}
	if a, _ := PosixClasses(10, "a \v\tb"); !reflect.DeepEqual(a, []string{" \v\t"}) {
		t.Errorf("[:space:] has the vertical tab: %q", a)
	}
}
