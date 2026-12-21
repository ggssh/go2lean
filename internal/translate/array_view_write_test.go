package translate

import (
	"strings"
	"testing"
)

func TestArrayViewWrites(t *testing.T) {
	tests := []struct {
		name string
		body string
	}{
		{"element", "a[0] = 8"},
		{"whole array", "a = [2]byte{8, 2}"},
		{"pointer call", "Set(&a)"},
		{"transitive pointer call", "Forward(&a)"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			src := `package p
func Set(p *[2]byte) { (*p)[0] = 8 }
func Forward(p *[2]byte) { Set(p) }
func Read() byte {
	a := [2]byte{1, 2}
	s := a[:]
	` + tc.body + `
	return s[0]
}
`
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			const want = "the copy and the slice share memory"
			if err == nil || !strings.Contains(err.Error(), want) {
				t.Fatalf("want %q, got %v", want, err)
			}
		})
	}
}
