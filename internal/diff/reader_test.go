package diff

import (
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
)

// A legal io.Reader can use every byte as scratch space, even when n is zero.
type scratchReader struct {
	n   int
	err error
}

func (r scratchReader) Read(p []byte) (int, error) {
	for i := range p {
		p[i] = 2
	}
	return r.n, r.err
}

// TestReaderScratch checks #378 and the error handling of io.ReadFull.
// Supply the same count, bytes and terminal error to the opaque Lean inputs
// as the Go reader supplies to Read and ReadFull.
func TestReaderScratch(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("import Go2Lean.Os\nopen Go2Lean\n")
	buf := []byte{1}
	n, err := (scratchReader{0, io.EOF}).Read(buf)
	if n != 0 || err != io.EOF || buf[0] == 1 {
		t.Fatal("expected the reader to overwrite the byte after the count")
	}
	fmt.Fprintf(&src, `
example (r : Reader) (hn : readerCount 0 r = %d) (hb : readerByte 0 r 0 = %d) :
    let out := Std.readAt 0 r (Slice.ofList [1])
    out.1 = 0 ∧ out.2.2.data[0]? = some %d := by
  constructor
  · simp only [Std.readAt, hn, Nat.zero_min]
    rfl
  · rw [Std.readAt_byte _ _ _ _ (by decide), hb]
`, n, buf[0], buf[0])
	sentinel := map[error]string{nil: "none", io.EOF: "Io.eof", io.ErrUnexpectedEOF: "Io.errUnexpectedEOF", io.ErrClosedPipe: "Io.errClosedPipe"}
	for _, size := range []int{0, 1, 2, 16} {
		for n := 0; n <= size; n++ {
			for _, stop := range []error{io.EOF, io.ErrClosedPipe} {
				got, err := io.ReadFull(scratchReader{n, stop}, make([]byte, size))
				if got != n {
					t.Fatalf("read %d bytes, want %d", got, n)
				}
				fmt.Fprintf(&src, "example : Std.readFullError %d %d (%s.get (by rfl)) = %s := rfl\n", n, size, sentinel[stop], sentinel[err])
			}
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("checking Reader and ReadFull: %v\n%s", err, out)
	}
}
