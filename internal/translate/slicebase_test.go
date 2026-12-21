package translate

import (
	"strings"
	"testing"
)

func TestPointerArrayViewEscape(t *testing.T) {
	src := []byte("package p\nfunc View(p *[2]byte) []byte { return p[:] }")
	_, err := Sources(map[string][]byte{"p.go": src}, Options{})
	if err == nil || !strings.Contains(err.Error(), "a slice of an array pointer") {
		t.Fatalf("expected unsupported pointer view, got %v", err)
	}
}
