package translate

import (
	"strings"
	"testing"
)

// An error of a contract is reported at its function, in its file: the node
// of a contract is parsed apart and its position is an offset, not a place in
// a file (issue #764).
func TestContractErrorPosition(t *testing.T) {
	const a = `package p

// A is not related to the contract in b.go.
func A() int { return 1 }
`
	for name, fn := range map[string]string{
		"map index": `//lean:ensures r == 0 || m[k] == m[k]
func F(m map[string]K, k string) (r int) { return 0 }`,
		"function value call": `//lean:ensures r == 0 || f(k) == f(k)
func F(f func(string) K, k string) (r int) { return 0 }`,
	} {
		b := "package p\n\ntype K [2]chan int\n\n// F has a contract that the translator rejects.\n//\n" + fn + "\n"
		_, err := Sources(map[string][]byte{"a.go": []byte(a), "b.go": []byte(b)}, Options{})
		if err == nil {
			t.Errorf("%s: want an error", name)
			continue
		}
		msg := err.Error()
		if !strings.Contains(msg, "b.go:8:1: unsupported: zero value of chan int") {
			t.Errorf("%s: the error does not name F in b.go:\n%s", name, msg)
		}
		if strings.Contains(msg, "a.go") || strings.Contains(msg, "internal error") {
			t.Errorf("%s: the error names a.go or is a crash:\n%s", name, msg)
		}
	}
}
