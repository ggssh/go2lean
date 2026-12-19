package readers

import (
	"bytes"
	"io"
	"strings"
	"testing"
)

func TestReaders(t *testing.T) {
	if n, err := Total(strings.NewReader("hello")); n != 5 || err != nil {
		t.Errorf("Total = %d, %v", n, err)
	}
	if s, err := ReadAllString("abc"); s != "abc" || err != nil {
		t.Errorf("ReadAllString = %q, %v", s, err)
	}
	b := bytes.NewBufferString("abc")
	if n := Drain(b); n != 3 || b.Len() != 0 {
		t.Errorf("Drain = %d, left %d", n, b.Len())
	}
	if c, ok := Pop(bytes.NewBufferString("xy")); c != 'x' || !ok {
		t.Errorf("Pop = %c, %v", c, ok)
	}
	if _, ok := Pop(&bytes.Buffer{}); ok {
		t.Error("Pop of an empty buffer")
	}
	if a, rest := FirstLine("one\ntwo"); a != "one" || rest != "two" {
		t.Errorf("FirstLine = %q, %q", a, rest)
	}
	if a, rest := FirstLine("one"); a != "one" || rest != "" {
		t.Errorf("FirstLine without a newline = %q, %q", a, rest)
	}
	if head, rest := Take("hello", 3); head != "hel" || rest != "lo" {
		t.Errorf("Take = %q, %q", head, rest)
	}
	if head, rest := Take("hi", 5); head != "hi" || rest != "" {
		t.Errorf("Take beyond the end = %q, %q", head, rest)
	}
	tb := bytes.NewBufferString("hello")
	Cut(tb, 1)
	if tb.String() != "h" {
		t.Errorf("Cut left %q", tb.String())
	}
	if r, size := FirstRune("é!"); r != 'é' || size != 2 {
		t.Errorf("FirstRune = %c, %d", r, size)
	}
	if n := CountRunes("héllo"); n != 5 {
		t.Errorf("CountRunes = %d", n)
	}
	p := make([]byte, 2)
	sr := strings.NewReader("xyz")
	if n := Fill(sr, p); n != 2 || string(p) != "xy" {
		t.Errorf("Fill = %d, %q", n, p)
	}
	if l, size := Remaining(sr); l != 1 || size != 3 {
		t.Errorf("Remaining = %d, %d", l, size)
	}
	if Owned("abcd") != 4 {
		t.Error("Owned")
	}
	if data, err := Slurp(bytes.NewBufferString("rest")); string(data) != "rest" || err != nil {
		t.Errorf("Slurp = %q, %v", data, err)
	}
	var sink bytes.Buffer
	sb := bytes.NewBufferString("copy")
	if n, err := Send(&sink, sb); n != 4 || err != nil || sink.String() != "copy" || sb.Len() != 0 {
		t.Errorf("Send = %d, %v", n, err)
	}
	if n, err := SendTo(io.Discard, bytes.NewBufferString("zz")); n != 2 || err != nil {
		t.Errorf("SendTo = %d, %v", n, err)
	}
}

func TestUnread(t *testing.T) {
	if got, ok := Peek("abc"); got != "abc" || !ok {
		t.Errorf("Peek = %q, %v", got, ok)
	}
	for _, c := range []struct {
		s, ops, want string
		errs         int
	}{
		{"ab", "bu", "ab", 0},
		{"ab", "uU", "ab", 2},
		{"é!", "rU", "é!", 0},
		{"é!", "ru", "\xa9!", 0},
		{"a", "bwsu", "a", 1},
		{"a", "btsu", "", 1},
		{"a", "bxu", "x", 1},
		{"ab", "bUu", "ab", 1}, // a failed UnreadRune leaves lastRead as it is
	} {
		if got, errs := Replay(c.s, c.ops); got != c.want || errs != c.errs {
			t.Errorf("Replay(%q, %q) = %q, %d, want %q, %d", c.s, c.ops, got, errs, c.want, c.errs)
		}
	}
}
