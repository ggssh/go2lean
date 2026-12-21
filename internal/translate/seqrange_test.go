package translate

import (
	"strings"
	"testing"
)

func TestLocalBackwardIsNotAStandardIterator(t *testing.T) {
	src := []byte(`package slices
func Backward(a []int) func(func(int, int) bool) { return nil }
func Use(a []int) int {
	for range Backward(a) {
		return 1
	}
	return 0
}
`)
	_, err := Sources(map[string][]byte{"input.go": src}, Options{PkgPath: "slices", ModulePath: "slices"})
	if err == nil || !strings.Contains(err.Error(), "range over a function") {
		t.Fatalf("want a rejected range over a local iterator, got %v", err)
	}
}
