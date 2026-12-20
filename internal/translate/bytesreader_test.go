package translate

import (
	"strings"
	"testing"
)

func bytesReaderOut(t *testing.T, body string) (string, error) {
	t.Helper()
	src := "package p\n" + body
	out, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		return "", err
	}
	return out.Gen, nil
}

// The zero bytes.Reader words its errors as bytes.Reader (issue #528, #534): its Lean value has
// isBytes, and a ReadAt through a *bytes.Reader uses the entry that knows the type.
func TestBytesReaderZeroValueTag(t *testing.T) {
	out, err := bytesReaderOut(t, `import (
	"bytes"
	"strings"
)
func A() string {
	var r bytes.Reader
	e := r.UnreadByte()
	return e.Error()
}
func B() string {
	p := make([]byte, 1)
	r := new(bytes.Reader)
	_, e := r.ReadAt(p, -1)
	return e.Error()
}
func C() string {
	p := make([]byte, 1)
	r := &strings.Reader{}
	_, e := r.ReadAt(p, -1)
	return e.Error()
}
func D() string {
	p := make([]byte, 1)
	r := bytes.NewReader([]byte("ab"))
	_, e := r.ReadAt(p, -1)
	return e.Error()
}
`)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(out, "isBytes := true") != 2 { // A and B
		t.Errorf("no isBytes tag in:\n%s", out)
	}
	if strings.Count(out, "Std.bytesReaderReadAtP") != 2 {
		t.Errorf("want two Std.bytesReaderReadAtP (B, D) in:\n%s", out)
	}
	if strings.Count(out, "Std.strReaderReadAtP") != 1 {
		t.Errorf("want one Std.strReaderReadAtP (C) in:\n%s", out)
	}
}

// A struct with a bytes.Reader value in it has no zero value in the model that is a bytes.Reader.
func TestBytesReaderInStructRejected(t *testing.T) {
	_, err := bytesReaderOut(t, `import "bytes"
type S struct{ R bytes.Reader }
func F() string {
	var s S
	e := s.R.UnreadByte()
	return e.Error()
}
`)
	if err == nil || !strings.Contains(err.Error(), "bytes.Reader value inside") {
		t.Fatalf("want a rejection, got %v", err)
	}
}

func TestBytesReaderLiteralAndValueReadAt(t *testing.T) {
	out, err := bytesReaderOut(t, `import "bytes"
func E() string {
	p := make([]byte, 1)
	r := &bytes.Reader{}
	_, e := r.ReadAt(p, -1)
	return e.Error()
}
func F() string {
	p := make([]byte, 1)
	var r bytes.Reader
	_, e := r.ReadAt(p, -1)
	return e.Error()
}
`)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(out, "isBytes := true") != 2 {
		t.Errorf("want the tag at both zero values in:\n%s", out)
	}
}
