package diff

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestBinaryEndian compares all 18 wrappers directly. Compare reads against
// independent data so reversed byte orders cannot cancel out in a round trip.
func TestBinaryEndian(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Binary
open Go2Lean

def emit {α : Type} [ToString α] (m : GoM α) : IO Unit := do
  match m with
  | .ok a => IO.println s!"ok {a}"
  | .error (.panic msg) => IO.println s!"panic {msg}"
  | .error _ => throw (IO.userError "unexpected error")

def checkBinary (b : Slice UInt8) (v : UInt64) : IO Unit := do
`)
	for _, order := range []string{"Big", "Little"} {
		for _, width := range []int{16, 32, 64} {
			value := "v"
			if width != 64 {
				value = fmt.Sprintf("v.toUInt%d", width)
			}
			fmt.Fprintf(&src, "  emit (Std.binary%sUint%d b)\n", order, width)
			fmt.Fprintf(&src, "  emit ((·.data.toList) <$> Std.binary%sPutUint%d b %s)\n", order, width, value)
			fmt.Fprintf(&src, "  emit ((·.data.toList) <$> Std.binary%sAppendUint%d b %s)\n", order, width, value)
		}
	}
	src.WriteString("\ndef main : IO Unit := do\n")
	var want []string
	check := func(b []byte, v uint64) {
		fmt.Fprintf(&src, "  checkBinary (Slice.ofList %s) %d\n", binaryLiteral(b), v)
		for _, order := range []interface {
			binary.ByteOrder
			binary.AppendByteOrder
		}{binary.BigEndian, binary.LittleEndian} {
			want = append(want, binaryResults(t, b, uint16(v), order.Uint16, order.PutUint16, order.AppendUint16)...)
			want = append(want, binaryResults(t, b, uint32(v), order.Uint32, order.PutUint32, order.AppendUint32)...)
			want = append(want, binaryResults(t, b, v, order.Uint64, order.PutUint64, order.AppendUint64)...)
		}
	}
	check(nil, 0)
	check([]byte{255, 255, 255, 255, 255, 255, 255, 255}, 0)
	check([]byte{255, 255, 255, 255, 255, 255, 255, 255}, ^uint64(0))
	check([]byte{0, 1, 2, 3, 4, 5, 6, 7, 8, 9}, 0x8070605040302010)
	check(make([]byte, 8), 0x8000000080008000)
	// Exercise all short lengths, each exact width and writes with a suffix.
	rng := rand.New(rand.NewSource(493))
	for n := 0; n <= 24; n++ {
		b := make([]byte, n)
		rng.Read(b)
		check(b, rng.Uint64())
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d lines, want %d", len(got), len(want))
	}
	for i, v := range want {
		if got[i] != v {
			t.Fatalf("case %d %s %sUint%d: Lean %q, Go %q", i/18, []string{"BigEndian", "LittleEndian"}[i%18/9], []string{"", "Put", "Append"}[i%3], 16<<(i%9/3), got[i], v)
		}
	}
}

func binaryLiteral(b []byte) string { return strings.ReplaceAll(fmt.Sprint(b), " ", ", ") }

func binaryResults[T uint16 | uint32 | uint64](t *testing.T, b []byte, v T,
	read func([]byte) T, put func([]byte, T), extend func([]byte, T) []byte) []string {
	t.Helper()
	// Put checks the last index before touching any byte. The model's panic
	// value omits the runtime's index and length.
	attempt := func(fn func([]byte) string) (result string) {
		dst := bytes.Clone(b)
		defer func() {
			if p := recover(); p != nil {
				err, ok := p.(runtime.Error)
				if !ok || !strings.Contains(err.Error(), "index out of range") {
					t.Fatalf("unexpected panic: %v", p)
				}
				if !bytes.Equal(dst, b) {
					t.Fatalf("short write changed %v to %v", b, dst)
				}
				result = "panic index out of range"
			}
		}()
		return "ok " + fn(dst)
	}
	return []string{
		attempt(func(dst []byte) string { return fmt.Sprint(read(dst)) }),
		attempt(func(dst []byte) string { put(dst, v); return binaryLiteral(dst) }),
		"ok " + binaryLiteral(extend(bytes.Clone(b), v)),
	}
}
