package diff

import (
	"bytes"
	"path/filepath"
	"testing"
)

// TestBufferGrowInputs reproduces #482. Grow(128) moves the first buffer's
// bytes to offset zero. The preallocated buffer only extends its slice.
// Go records the previous read on both, so both UnreadByte calls succeed.
func TestBufferGrowInputs(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var a, b bytes.Buffer
	b.Grow(1024)
	for _, buf := range []*bytes.Buffer{&a, &b} {
		buf.WriteString("ab")
		if c, err := buf.ReadByte(); c != 'a' || err != nil {
			t.Fatalf("ReadByte: %d, %v", c, err)
		}
		buf.Grow(128)
		if err := buf.UnreadByte(); err != nil {
			t.Fatal(err)
		}
	}
	if a.Len() != 1 || b.Len() != 2 {
		t.Fatalf("unexpected lengths %d, %d", a.Len(), b.Len())
	}

	// Prove the two outcomes using independent movement decisions. Also
	// check the reset after draining, the empty readSlice case, and Grow(0).
	const proof = `import Go2Lean.State
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

example (b : Buffer) : ⦃ fun _ => True ⦄ bufferGrowIO b 128
    ⦃ fun r _ => r.data = b.data ⦄ := by
  vcgen
  all_goals simp_all

def afterRead : Buffer := { data := .ofList [98], back := #[97], lastRead := -1 }

def lengths : GoIO (Int64 × Int64) := do
  let _ ← bufferGrowIO {} 1024
  let a ← bufferGrowIO afterRead 128
  let b ← bufferGrowIO afterRead 128
  let (_, a') ← bufferUnreadByte a
  let (_, b') ← bufferUnreadByte b
  return (bufferLen a', bufferLen b')

example (ha : bufferGrowMovesAt 1 afterRead 128 = true)
    (hb : bufferGrowMovesAt 2 afterRead 128 = false) :
    lengths.run {} = .ok ((1, 2), { tick := 3 }) := by
  let result (a b : Buffer) : GoIO (Int64 × Int64) := do
    let (_, a') ← bufferUnreadByte a
    let (_, b') ← bufferUnreadByte b
    return (bufferLen a', bufferLen b')
  change (result (if bufferGrowMovesAt 1 afterRead 128 then { afterRead with back := #[] } else afterRead)
    (if bufferGrowMovesAt 2 afterRead 128 then { afterRead with back := #[] } else afterRead)).run {tick := 3} = _
  rw [ha, hb]
  rfl

example : (bufferGrowIO { back := #[97], lastRead := -1 } 0).run {} =
    .ok ({}, { tick := 1 }) := by rfl

example : (bufferGrowIO { lastRead := -1 } 0).run {} =
    .ok ({ lastRead := -1 }, { tick := 1 }) := by rfl

example : (bufferGrowIO afterRead 0).run {} = .ok (afterRead, { tick := 1 }) := by rfl

example : (bufferGrowIOP none 0).run {} = .error (.panic "invalid memory address or nil pointer dereference") := by rfl
`
	if out, err := runLeanFile(lean, proof, false); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
