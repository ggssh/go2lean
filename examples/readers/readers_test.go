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

// shortWriter writes at most max bytes a call, and then gives err.
type shortWriter struct {
	max int
	err error
}

func (w shortWriter) Write(p []byte) (int, error) {
	if len(p) <= w.max {
		return len(p), nil
	}
	return w.max, w.err
}

func TestFlush(t *testing.T) {
	for _, c := range []struct {
		w     io.Writer
		s     string
		n     int64
		left  int
		isErr error
	}{
		{io.Discard, "hello", 5, 0, nil},
		{shortWriter{2, io.ErrClosedPipe}, "hello", 2, 3, io.ErrClosedPipe},
		{shortWriter{0, nil}, "hello", 0, 5, io.ErrShortWrite},
		{shortWriter{0, nil}, "", 0, 0, nil},
	} {
		n, left, err := Flush(c.w, c.s)
		if n != c.n || left != c.left || err != c.isErr {
			t.Errorf("Flush(%v, %q) = %d, %d, %v", c.w, c.s, n, left, err)
		}
	}
}

func TestReplayReader(t *testing.T) {
	for _, c := range []struct {
		s, ops  string
		asBytes bool
		rest    string
		errs    int
		last    string
	}{
		{"héllo", "brU", false, "éllo", 0, ""},
		{"héllo", "brU", true, "éllo", 0, ""},
		{"ab", "u", false, "ab", 1, "strings.Reader.UnreadByte: at beginning of string"},
		{"ab", "u", true, "ab", 1, "bytes.Reader.UnreadByte: at beginning of slice"},
		{"ab", "bU", false, "b", 1, "strings.Reader.UnreadRune: previous operation was not ReadRune"},
		{"ab", "Puu", false, "", 0, ""},
		{"ab", "Puuu", false, "b", 0, ""},
		{"abc", "EC", false, "bc", 0, ""},
		{"ab", "WN", true, "ab", 2, "bytes.Reader.Seek: negative position"},
		{"ab", "W", false, "ab", 1, "strings.Reader.Seek: invalid whence"},
		{"abc", "bbSr", false, "bc", 0, ""},
	} {
		f := ReplayReader
		if c.asBytes {
			f = ReplayBytes
		}
		rest, errs, last := f(c.s, c.ops)
		if rest != c.rest || errs != c.errs || last != c.last {
			t.Errorf("Replay(%q, %q, %v) = %q, %d, %q", c.s, c.ops, c.asBytes, rest, errs, last)
		}
	}
}

func TestAt(t *testing.T) {
	for _, c := range []struct {
		s       string
		off     int64
		n       uint8
		asBytes bool
		got     string
		msg     string
	}{
		{"hello", 1, 3, false, "ell", ""},
		{"hello", 3, 3, true, "lo", "EOF"},
		{"hello", 5, 1, false, "", "EOF"},
		{"hello", -1, 1, false, "", "strings.Reader.ReadAt: negative offset"},
		{"hello", -1, 1, true, "", "bytes.Reader.ReadAt: negative offset"},
	} {
		got, left, msg := At(c.s, c.off, c.n, c.asBytes)
		if got != c.got || left != len(c.s) || msg != c.msg {
			t.Errorf("At(%q, %d, %d, %v) = %q, %d, %q", c.s, c.off, c.n, c.asBytes, got, left, msg)
		}
	}
}

func TestWindow(t *testing.T) {
	var out strings.Builder
	k, err, c, left := Window(&out, "hello", 1, 2, "abc")
	if k != 2 || err != nil || c != 5 || left != 3 || out.String() != "hello" {
		t.Errorf("Window = %d, %v, %d, %d, %q", k, err, c, left, out.String())
	}
	got, err, m := ReadAtBytes(&out, "hey", 2, 4)
	if string(got) != "y" || err != io.EOF || m != 3 {
		t.Errorf("ReadAtBytes = %q, %v, %d", got, err, m)
	}
}
