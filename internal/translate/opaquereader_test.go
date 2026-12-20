package translate

import (
	"io"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

type boomReader struct{}

func (boomReader) Read([]byte) (int, error) { panic("boom") }

func readFullOf(r io.Reader, buf []byte) (int, error) { return io.ReadFull(r, buf) }

// TestOpaqueReaderPanics is the regression of issue #593. In Go, a reader
// whose Read panics makes io.ReadFull, Read and io.ReadAll panic (an empty
// ReadFull never calls Read). The old model had every such call return
// normally, so Full.spec of testdata/readfull was provable and false. Until the
// outcome models are dispatched (#595) each call of an opaque reader is
// rejected, with its results dropped or not.
func TestOpaqueReaderPanics(t *testing.T) {
	t.Parallel()
	mustPanic := func(name string, f func()) {
		defer func() {
			if recover() == nil {
				t.Errorf("%s did not panic in Go", name)
			}
		}()
		f()
	}
	mustPanic("ReadFull", func() { readFullOf(boomReader{}, make([]byte, 1)) })
	mustPanic("Read", func() { boomReader{}.Read(make([]byte, 1)) })
	mustPanic("ReadAll", func() { io.ReadAll(boomReader{}) })
	if n, err := readFullOf(boomReader{}, nil); n != 0 || err != nil {
		t.Errorf("an empty ReadFull = %d, %v", n, err)
	}

	_, err := Dir(filepath.Join("testdata", "opaquereader"), Options{})
	if err == nil {
		t.Fatal("the opaque reads were translated")
	}
	msg := err.Error()
	for _, line := range []int{16, 20, 24, 28, 32, 36, 40, 45, 49} {
		if !strings.Contains(msg, "input.go:"+itoa(line)+":") {
			t.Errorf("no error at line %d:\n%s", line, msg)
		}
	}
	if strings.Contains(msg, "input.go:55") || strings.Contains(msg, "input.go:56") {
		t.Errorf("the read of a new strings.Reader was rejected:\n%s", msg)
	}
}

func itoa(n int) string { return strconv.Itoa(n) }
