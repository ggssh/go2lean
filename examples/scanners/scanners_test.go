package scanners

import (
	"strings"
	"testing"
)

func TestLines(t *testing.T) {
	if n, total := Lines("a\r\nbc\n\nd"); n != 4 || total != 4 {
		t.Errorf("Lines = %d, %d", n, total)
	}
	if h, ok := Header(""); ok || h != "" {
		t.Errorf("Header of nothing = %q, %v", h, ok)
	}
	if a, b := LineBytes("ab\nc"); a != b || a != 6 {
		t.Errorf("LineBytes = %d, %d", a, b)
	}
	if n := Blank("a\nb\n\nc"); n != 2 {
		t.Errorf("Blank = %d", n)
	}
	if n := Pairs("a\na\nb\nc\nc"); n != 1 {
		t.Errorf("Pairs = %d", n)
	}
}

func TestEveryOther(t *testing.T) {
	// The second Scan fails on the full buffer. A retry returns its prefix.
	if got := EveryOther("first\n" + strings.Repeat("x", 65536)); got != 2 {
		t.Errorf("EveryOther after ErrTooLong = %d, want 2", got)
	}
	if got := EveryOther("first\n"); got != 1 {
		t.Errorf("EveryOther after EOF = %d, want 1", got)
	}
}

func TestTooLong(t *testing.T) {
	if long, msg := TooLong(strings.Repeat("x", 70000) + "\nok"); !long || msg != "bufio.Scanner: token too long" {
		t.Errorf("TooLong = %v, %q", long, msg)
	}
	if long, _ := TooLong(strings.Repeat("x", 65535) + "\nok"); long {
		t.Error("a line that fits was too long")
	}
}

func TestNotExist(t *testing.T) {
	want := []bool{true, true, false, false, false, false, false}
	for i, w := range want {
		if got := NotExist(i); got != w {
			t.Errorf("NotExist(%d) = %v, want %v", i, got, w)
		}
	}
}
