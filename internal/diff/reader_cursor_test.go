package diff

import (
	"bytes"
	"fmt"
	"io"
	"math"
	"path/filepath"
	"strings"
	"testing"
)

// TestReaderCursor checks the error text selected by the concrete receiver
// type, including the offset check that precedes a nil pointer dereference.
// ReadAt and Read at EOF preserve rune history, while even a failed Seek
// invalidates it.
func TestReaderCursor(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const src = `import Go2Lean.State
open Go2Lean

def checked {α : Type} (x : GoM α) : IO α := do
  match x with
  | .ok a => pure a
  | _ => throw (IO.userError "unexpected reader panic")

def msg (e : Option Err) := goShow (Err.textOf e)

def replay (asBytes : Bool) : IO Unit := do
  let atPtr := if asBytes then Std.bytesReaderReadAtP else Std.strReaderReadAtP
  let p : Slice UInt8 := Slice.ofList [8, 9]
  for i in [Int64.minValue, -1, 0] do
    match atPtr none p i with
    | .ok (n, e, none, d) => IO.println s!"{n} {goShow d} {msg e}"
    | .error (.panic _) => IO.println "panic"
    | _ => throw (IO.userError "invalid nil receiver result")
  let input := GoString.ofList [195, 169, 255]
  let some r ← checked (if asBytes then Std.bytesNewReader (GoString.toSlice input)
                        else Std.stringsNewReader input) | throw (IO.userError "nil reader")
  let (c, width, _, r) ← checked (Std.strReaderReadRune r)
  IO.println s!"{c} {width} {Std.strReaderLen r} {Std.strReaderSize r}"
  for i in [-1, 0, 2, 3] do
    let (n, e, _, d) ← checked (atPtr (some r) p i)
    IO.println s!"{n} {goShow d} {msg e}"
  let (e, r) ← checked (Std.strReaderUnreadRune r)
  IO.println s!"{Std.strReaderLen r} {msg e}"
  let (_, _, _, r) ← checked (Std.strReaderReadRune r)
  let (n, e, r) ← checked (Std.strReaderSeek r Int64.maxValue 1)
  IO.println s!"{n} {msg e}"
  let (e, r) ← checked (Std.strReaderUnreadRune r)
  IO.println (msg e)
  let (c, width, _, r) ← checked (Std.strReaderReadRune r)
  IO.println s!"{c} {width}"
  let (n, e, r, _) ← checked (Std.strReaderRead r default)
  IO.println s!"{n} {msg e}"
  let (e, r) ← checked (Std.strReaderUnreadRune r)
  IO.println s!"{Std.strReaderLen r} {msg e}"
  let (_, _, r) ← checked (Std.strReaderSeek r 1 2)
  let (_, r) ← checked (Std.strReaderUnreadByte r)
  let (c, e, r) ← checked (Std.strReaderReadByte r)
  IO.println s!"{c} {msg e}"
  let ((n, e, r), _) ← checked ((Std.strReaderWriteTo r default).run {})
  IO.println s!"{n} {msg e}"
  let r ← checked (Std.strReaderReset r p)
  let (e, _) ← checked (Std.strReaderUnreadByte r)
  IO.println s!"{Std.strReaderLen r} {Std.strReaderSize r} {msg e}"

def main : IO Unit := do
  replay false
  replay true
`
	var want strings.Builder
	msg := func(err error) string {
		if err == nil {
			return ""
		}
		return err.Error()
	}
	readAt := func(r io.ReaderAt, off int64) {
		defer func() {
			if recover() != nil {
				fmt.Fprintln(&want, "panic")
			}
		}()
		p := []byte{8, 9}
		n, err := r.ReadAt(p, off)
		fmt.Fprintln(&want, n, p, msg(err))
	}
	type cursor interface {
		io.Reader
		io.ReaderAt
		io.Seeker
		io.ByteScanner
		io.RuneScanner
		io.WriterTo
		Len() int
		Size() int64
	}
	const input = "é\xff"
	for _, r := range []cursor{strings.NewReader(input), bytes.NewReader([]byte(input))} {
		var nilReader io.ReaderAt = (*strings.Reader)(nil)
		if _, ok := r.(*bytes.Reader); ok {
			nilReader = (*bytes.Reader)(nil)
		}
		for _, off := range []int64{math.MinInt64, -1, 0} {
			readAt(nilReader, off)
		}
		c, width, _ := r.ReadRune()
		fmt.Fprintln(&want, c, width, r.Len(), r.Size())
		for _, off := range []int64{-1, 0, 2, 3} {
			readAt(r, off)
		}
		err := r.UnreadRune()
		fmt.Fprintln(&want, r.Len(), msg(err))
		r.ReadRune()
		pos, err := r.Seek(math.MaxInt64, io.SeekCurrent)
		fmt.Fprintln(&want, pos, msg(err))
		fmt.Fprintln(&want, msg(r.UnreadRune()))
		c, width, _ = r.ReadRune()
		fmt.Fprintln(&want, c, width)
		n, err := r.Read(nil)
		fmt.Fprintln(&want, n, msg(err))
		err = r.UnreadRune()
		fmt.Fprintln(&want, r.Len(), msg(err))
		r.Seek(1, io.SeekEnd)
		r.UnreadByte()
		b, err := r.ReadByte()
		fmt.Fprintln(&want, b, msg(err))
		count, err := r.WriteTo(io.Discard)
		fmt.Fprintln(&want, count, msg(err))
		switch v := r.(type) {
		case *bytes.Reader:
			v.Reset([]byte{8, 9})
		case *strings.Reader:
			v.Reset("\x08\x09")
		}
		fmt.Fprintln(&want, r.Len(), r.Size(), msg(r.UnreadByte()))
	}
	got, err := runLeanFile(lean, src, true)
	if err != nil {
		t.Fatal(err)
	}
	if got != want.String() {
		t.Fatalf("Go:\n%sLean:\n%s", want.String(), got)
	}
}
