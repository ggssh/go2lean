package translate

import (
	"io"
	"path/filepath"
	"strings"
	"testing"
)

type boomReader struct{}

func (boomReader) Read([]byte) (int, error) { panic("boom") }

func readFullOf(r io.Reader, buf []byte) (int, error) { return io.ReadFull(r, buf) }

// TestOpaqueReaderPanics is the regression of issue #593. In Go, a reader
// whose Read panics makes io.ReadFull, Read and io.ReadAll panic (an empty
// ReadFull never calls Read). The old model had every such call return
// normally, so Full.spec of testdata/readfull was provable and false. Now each
// call of an opaque reader, with its results dropped or not, is an outcome of
// Std.readerReadResult, readerReadFullResult or ioReadAllResult (#595).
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

	res, err := Dir(filepath.Join("testdata", "opaquereader"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	// Each call of the opaque reader, with its results dropped or not, is an
	// outcome of the model that can panic; the new strings.Reader is not.
	for fn, model := range map[string]string{
		"Full": "Std.readerReadFullResult", "Discarded": "Std.readerReadFullResult", "Blank": "Std.readerReadFullResult",
		"Read": "Std.readerReadResult", "ReadDiscarded": "Std.readerReadResult", "ReadBlank": "Std.readerReadResult",
		"All": "Std.ioReadAllResult", "AllDiscarded": "Std.ioReadAllResult", "AllBlank": "Std.ioReadAllResult",
	} {
		body := opaqueDef(res.Gen, fn)
		if !strings.Contains(body, model+" r") {
			t.Errorf("%s does not call %s:\n%s", fn, model, body)
		}
	}
	if body := opaqueDef(res.Gen, "Fresh"); strings.Contains(body, "Result") || !strings.Contains(body, "ReadAllFresh") {
		t.Errorf("Fresh must use the exact model of the new reader:\n%s", body)
	}
}

// opaqueDef gives the text of the definition of fn in the generated Lean.
func opaqueDef(gen, fn string) string {
	_, rest, _ := strings.Cut(gen, "\ndef "+fn+" ")
	body, _, _ := strings.Cut(rest, "\n/-- The contract")
	return body
}
