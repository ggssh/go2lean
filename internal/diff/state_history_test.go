package diff

import (
	"bytes"
	"fmt"
	"math/rand"
	"path/filepath"
	"strings"
	"testing"
)

// TestStateHistory compares the rune, width, EOF and unread history, including
// an unsuccessful UnreadRune followed by a successful UnreadByte. The writes
// combine invalid runes, arbitrary bytes, Reset, and all three print methods.
func TestStateHistory(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.State
open Go2Lean Go2Lean.Std

structure Trace where
  rune : Int32
  width : Int64
  eof : Bool
  replay : GoString
  line : GoString
  missed : Bool
  failedRune : Bool
  failedByte : Bool
  remaining : GoString
  written : GoString
  deriving DecidableEq

def traceState (s : GoString) (d : UInt8) (r : Int32) : GoM Trace := do
  let b ← Ptr.get (← bytesNewBuffer s.toSlice)
  let (c, n, e, b) ← bufferReadRune b
  let (_, b) ← bufferUnreadRune b
  let replay := bufferString b
  let (line, err, b) ← bufferReadBytes b d
  let (er, b) ← bufferUnreadRune b
  let (eb, b) ← bufferUnreadByte b
  let rest := bufferString b
  let b ← bufferReset b
  let (_, _, b) ← bufferWriteRune b r
  let (_, b) ← bufferWriteByte b d
  let (_, _, b) ← bufferWrite b s.toSlice
  let args := [FmtArg.str "string" s]
  let (_, _, b) ← bufferFprint b args
  let (_, _, b) ← bufferFprintf b (.ofString "%s") args
  let (_, _, b) ← bufferFprintln b args
  let (_, _, a) ← builderWriteString {} s
  let a ← builderReset a
  let (_, _, a) ← builderWriteRune a r
  let (_, a) ← builderWriteByte a d
  let (_, _, a) ← builderWrite a s.toSlice
  let (_, _, a) ← builderFprint a args
  let (_, _, a) ← builderFprintf a (.ofString "%s") args
  let (_, _, a) ← builderFprintln a args
  if builderString a != bufferString b then throw (.panic "different writes")
  return ⟨c, n, e.isSome, replay, .ofSlice line, err.isSome, er.isSome,
    eb.isSome, rest, bufferString b⟩

def check (i : Nat) (s : GoString) (d : UInt8) (r : Int32) (want : Trace) : IO Unit := do
  match traceState s d r with
  | .ok got => unless got == want do throw (IO.userError s!"wrong history at {i}")
  | .error _ => throw (IO.userError s!"panic at {i}")

def main : IO Unit := do
`)
	inputs := []string{"", "\x00", "a\na", "π\n", "🙂", "\xff", "\xed\xa0\x80", "\xf0\x90"}
	rs := []rune{-1 << 31, -1, 0, 127, 128, 0xd800, 0x10ffff, 1<<31 - 1}
	rng := rand.New(rand.NewSource(479))
	for range 16 {
		bs := make([]byte, rng.Intn(10))
		rng.Read(bs)
		inputs = append(inputs, string(bs))
		rs = append(rs, rune(rng.Uint32()))
	}
	lit := func(s string) string { return stringValue(s).leanLit }
	for i, s := range inputs {
		d := byte('\n')
		if len(s) > 0 && i%2 == 1 {
			d = s[rng.Intn(len(s))]
		}
		r := rs[i]
		b := bytes.NewBuffer([]byte(s))
		c, n, e := b.ReadRune()
		_ = b.UnreadRune()
		replay := b.String()
		line, miss := b.ReadBytes(d)
		er := b.UnreadRune()
		eb := b.UnreadByte()
		rest := b.String()
		b.Reset()
		b.WriteRune(r)
		b.WriteByte(d)
		b.Write([]byte(s))
		fmt.Fprint(b, s)
		fmt.Fprintf(b, "%s", s)
		fmt.Fprintln(b, s)
		var a strings.Builder
		a.WriteString(s)
		a.Reset()
		a.WriteRune(r)
		a.WriteByte(d)
		a.Write([]byte(s))
		fmt.Fprint(&a, s)
		fmt.Fprintf(&a, "%s", s)
		fmt.Fprintln(&a, s)
		if a.String() != b.String() {
			t.Fatalf("different Go writes at %d", i)
		}
		fmt.Fprintf(&src, "  check %d %s %d (%d) ⟨%d,%d,%t,%s,%s,%t,%t,%t,%s,%s⟩\n", i, lit(s), d, r, c, n, e != nil, lit(replay), lit(string(line)), miss != nil, er != nil, eb != nil, lit(rest), lit(b.String()))
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
