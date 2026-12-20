package diff

import (
	"encoding/json"
	"errors"
	"fmt"
	"strings"
	"testing"
)

var errTextCodec = errors.New("text codec")

type textCodec struct {
	value     string
	calls     int
	committed bool
	fail      bool
}

func (c textCodec) MarshalText() ([]byte, error) {
	if c.fail {
		// The bytes must be discarded and the error wrapped.
		return []byte("discard"), errTextCodec
	}
	return []byte(c.value), nil
}

func (c *textCodec) UnmarshalText(p []byte) error {
	c.calls++
	c.value = string(p)
	if c.fail {
		return errTextCodec
	}
	c.committed = true
	return nil
}

type panicText struct{}

func (panicText) MarshalText() ([]byte, error) { panic("text") }
func (*panicText) UnmarshalText([]byte) error  { panic("text") }

func TestJSONTextPanic(t *testing.T) {
	for _, tc := range []struct {
		name string
		call func()
	}{
		{"encode", func() { json.Marshal(panicText{}) }},
		{"decode", func() { json.Unmarshal([]byte(`""`), &panicText{}) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				if got := recover(); got != "text" {
					t.Fatalf("panic = %v, want text", got)
				}
			}()
			tc.call()
		})
	}
}

// TestJSONText compares the exact encoded or decoded bytes and the receiver
// state, including partial updates on a callback error. Encoding wraps the
// callback error, decoding returns it directly. For errors from the JSON
// decoder itself only the presence of an error is observable.
func TestJSONText(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	var src strings.Builder
	src.WriteString(`import Go2Lean.JsonText
import Go2Lean.Errors
open Go2Lean

example (e : GoError) : Std.jsonMarshalText (fun _ => throw e) () = .error e := rfl

example (e : GoError) (data : Slice UInt8) (bs : List UInt8)
    (h : Json.decode data = .text bs) (fit : bs.length < 2^63) :
    Std.jsonUnmarshalText (fun _ _ => throw e) data () = .error e := by
  rw [Std.jsonUnmarshalText_text _ _ _ h fit]
  rfl

def codecError : Err := .new (some "codec") default

def encode (fail : Bool) (s : GoString) : GoM (Slice UInt8 × Option Err) :=
  if fail then pure ((GoString.ofString "discard").toSlice, some codecError)
  else pure (s.toSlice, none)

example (s : GoString) :
    Std.jsonMarshalText (encode true) s = .ok (default, some (Json.textMarshalError codecError)) := by
  exact Std.jsonMarshalText_error _ _ (bs := (GoString.ofString "discard").toSlice) rfl

structure Dst where
  value : Slice UInt8 := (GoString.ofString "old").toSlice
  calls : Nat := 0
  committed : Bool := false

def decode (fail : Bool) (old : Dst) (p : Slice UInt8) : GoM (Option Err × Dst) :=
  let dst := { old with calls := old.calls + 1, value := p }
  if fail then pure (some codecError, dst)
  else pure (none, { dst with committed := true })

def check (i : Nat) (s : GoString) (fail : Bool) : IO Unit := do
  let .ok (out, me) := Std.jsonMarshalText (encode fail) s | throw (IO.userError "marshal")
  let .ok (ue, dst) := Std.jsonUnmarshalText (decode fail) s.toSlice {} | throw (IO.userError "unmarshal")
  let callbackError := dst.calls != 0 && Err.isSentinel ue "codec"
  IO.println s!"RESULT {i} {out.data.toList} {me.isSome} {ue.isSome} {callbackError} {dst.calls} {dst.committed} {dst.value.data.toList}"

def main : IO Unit := do
`)
	inputs := []string{
		"", "null", " \tnull\n", "null 0", "true", "10", "{}", "[]",
		`""`, `"abc"`, `"old"`, `"a" "b"`, `"missing`, `"\x00"`, `"\u1"`,
		"\"\xff\xfe�\"", "\"😀é\"", "\"<>&\u2028\u2029\"", "\"a\nb\"",
		`"\u0000\n\t\"\\"`, `"\ud83d\ude00"`, `"\ud800A\udfff"`, `"\uDC00\uX000"`,
		`"550e8400-e29b-41d4-a716-446655440000"`,
	}
	literal := func(b []byte) string { return strings.ReplaceAll(fmt.Sprint(b), " ", ", ") }
	var want []string
	for _, s := range inputs {
		for _, fail := range []bool{false, true} {
			fmt.Fprintf(&src, "  check %d %s %t\n", len(want), stringValue(s).leanLit, fail)
			out, me := json.Marshal(textCodec{value: s, fail: fail})
			if fail {
				var wrapped *json.MarshalerError
				if out != nil || !errors.As(me, &wrapped) || wrapped.Unwrap() != errTextCodec {
					t.Fatalf("Marshal(%q) = %q, %v, want nil and wrapped callback error", s, out, me)
				}
			} else if me != nil {
				t.Fatal(me)
			}
			dst := textCodec{value: "old", fail: fail}
			ue := json.Unmarshal([]byte(s), &dst)
			want = append(want, fmt.Sprintf("%s %t %t %t %d %t %s", literal(out), me != nil, ue != nil,
				ue == errTextCodec, dst.calls, dst.committed, literal([]byte(dst.value))))
		}
	}
	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("input %q, fail=%t: Go %s, Lean %s", inputs[i/2], i%2 == 1, w, got[i])
		}
	}
}
