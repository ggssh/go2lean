package translate

import (
	"strings"
	"testing"
)

func TestOwnedArrayChecks(t *testing.T) {
	tests := []struct {
		name, src, diagnostic string
	}{
		{"two results", `func F() ([]byte, []byte) {
			var a [4]byte
			return a[:], a[:]
		}`, "return of a slice expression shares memory"},
		{"spare capacity", `func F(a [4]byte) []byte { return a[:2] }`, "return of a slice expression shares memory"},
		{"address", `var saved *byte
		func F() []byte {
			var a [4]byte
			saved = &a[0]
			return a[:]
		}`, "return of a slice expression shares memory"},
		{"implicit address", `type A [4]byte
		var saved *A
		func (a *A) Save() { saved = a }
		func F(a A) []byte {
			a.Save()
			return a[:]
		}`, "return of a slice expression shares memory"},
		{"retaining call", `var saved []byte
		func retain(p []byte) { saved = p; p[0] = 1 }
		func F() []byte {
			var a [4]byte
			retain(a[:])
			return a[:]
		}`, "return of a slice expression shares memory"},
		{"deferred write", `func F() []byte {
			var a [4]byte
			defer func() { a[0]++ }()
			return a[:]
		}`, "return of a slice expression shares memory"},
		{"formatter", `import "fmt"
		type Version byte
		func (Version) Format(s fmt.State, verb rune) {}
		func F(v Version) string { return fmt.Sprintf("VERSION_%d", v) }`, "can be printed by the Format method"},
		{"non-decimal", `import "fmt"
		type Version byte
		func (Version) String() string { return "version" }
		func F(v Version) string { return fmt.Sprintf("%v", v) }`, "argument of fmt.Sprintf of type Version"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n" + tc.src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("want %q, got %v", tc.diagnostic, err)
			}
		})
	}
}
