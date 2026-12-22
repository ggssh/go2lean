/-
Models of the types with state: `strings.Builder` and `bytes.Buffer` (issue #60).

Go 1.24.11 source and model status (paths below `src/`, including the
corresponding pointer wrappers). Exact for the owned, non-copied values
and allocation limits in docs/trust.md, except where noted.

| Source | Operations |
|---|---|
| strings/builder.go:26–56,60–77,81–110 | copy check excluded by ownership, String, Len, Reset, Grow, Write, WriteByte, WriteRune, WriteString |
| bytes/buffer.go:54–109,472–482 | Bytes, String (including nil), Len, Truncate, Reset, NewBuffer, NewBufferString |
| bytes/buffer.go:115–195,285–312 | Grow (havoc for relocation only, via bufferGrowIO), Write, WriteString, WriteByte, WriteRune |
| bytes/buffer.go:318–389,396–462 | Read, Next, ReadByte, ReadRune, UnreadRune, UnreadByte, ReadBytes, ReadString |
| bytes/buffer.go:258–280, io/io.go:709–725 | WriteTo (havoc for the external writer's count and error), ReadAll |
| fmt/print.go:222–228,260–266,302–308 | Fprintf, Fprint, Fprintln (havoc where the formatting model leaves the text opaque) |

A `Builder` and a `Buffer` hold the bytes written so far (`data`). A method
that writes gives the new value after its results, as a function that writes
a slice parameter does: `b.WriteString(s)` is `(n, err, b') ← Std.builderWriteString b s`
and the caller takes `b'` back. For a `*strings.Builder` or a `*bytes.Buffer`
(`Option Builder`, a pointer with one owner, see `Ptr.lean`) the `P` models do
the same through the pointer. A nil receiver panics except for Buffer.String.

| Go | Model |
|---|---|
| `b.WriteString(s)`, `b.WriteByte(c)`, `b.WriteRune(r)`, `b.Write(p)` of a `strings.Builder` | `Std.builderWriteString`, `builderWriteByte`, `builderWriteRune`, `builderWrite` |
| `b.Reset()`, `b.Grow(n)`, `b.String()`, `b.Len()` of a `strings.Builder` | `Std.builderReset`, `builderGrow`, `builderString`, `builderLen` |
| `b.WriteString(s)`, `b.WriteByte(c)`, `b.WriteRune(r)`, `b.Write(p)` of a `bytes.Buffer` | `Std.bufferWriteString`, `bufferWriteByte`, `bufferWriteRune`, `bufferWrite` |
| `b.Reset()`, `b.String()`, `b.Len()`, `b.Bytes()` of a `bytes.Buffer` | `Std.bufferReset`, `bufferString`, `bufferLen`, `bufferBytes` |
| `fmt.Fprint(&b, args...)`, `fmt.Fprintln`, `fmt.Fprintf` with a `*strings.Builder` or a `*bytes.Buffer` | `Std.builderFprintf`, `bufferFprintf` and the others: the text is `sprintfText format args` |

The error of each write method is always nil in Go (for `bytes.Buffer`, the
method panics with `ErrTooLarge` if the buffer is too large, and the model
panics when the length gets to 2^63, as `append` does).

`Bytes()` shares memory with the buffer in Go; the model gives a copy, so the
translator permits it only where no write can be seen through the copy (the
rules of a slice expression, see `docs/subset.md`).

A `Buffer` holds the unread bytes, so a read removes bytes from the front and
needs no read offset: `Len`, `Bytes` and `String` give the unread part, as Go
does. The reads (`Read`, `ReadByte`, `ReadRune`, `ReadBytes`, `ReadString`,
`Next`, `Truncate`, `WriteTo`) and `io.ReadAll(&b)` give the new buffer after
their results (and `Read` the new `p` last). A `StrReader` is a `strings.Reader`
or a `bytes.Reader`; `strings.NewReader(s)` gives a pointer to one.

| Go | Model |
|---|---|
| `b.Read(p)`, `b.ReadByte()`, `b.ReadRune()` of a `bytes.Buffer` | `Std.bufferRead`, `bufferReadByte`, `bufferReadRune` |
| `b.ReadBytes(d)`, `b.ReadString(d)`, `b.Next(n)`, `b.Truncate(n)` | `Std.bufferReadBytes`, `bufferReadString`, `bufferNext`, `bufferTruncate` |
| `b.WriteTo(w)`, `io.ReadAll(&b)` | `Std.bufferWriteTo` (an input: `GoIO`, issue #210), `bufferReadAll` |
| `b.UnreadByte()`, `b.UnreadRune()` | `Std.bufferUnreadByte`, `bufferUnreadRune` (exact: the buffer keeps the bytes read and Go's `lastRead`) |
| `bytes.NewBuffer(buf)` | `Std.bytesNewBuffer` |
| `strings.NewReader(s)`, `bytes.NewReader(b)` | `Std.stringsNewReader`, `bytesNewReader` |
| `r.Read(p)`, `r.ReadByte()`, `r.ReadRune()`, `r.Len()`, `r.Size()` of a `strings.Reader` | `Std.strReaderRead`, `strReaderReadByte`, `strReaderReadRune`, `strReaderLen`, `strReaderSize` |
| `r.UnreadByte()`, `r.UnreadRune()`, `r.Seek(offset, whence)` of a `strings.Reader` or a `bytes.Reader` | `Std.strReaderUnreadByte`, `strReaderUnreadRune`, `strReaderSeek` (exact: the reader keeps the bytes read, the position past the end and Go's `prevRune`) |
| `r.ReadAt(p, off)`, `r.WriteTo(w)`, `r.Reset(s)` of a `strings.Reader` or a `bytes.Reader` | `Std.strReaderReadAt`, `strReaderWriteTo` (an input: `GoIO`), `strReaderReset` |
-/
import Go2Lean.Sys
import Go2Lean.Ptr
import Go2Lean.Bytes
import Go2Lean.Errors

open Std.WP

namespace Go2Lean

/-- A `strings.Builder`: the bytes written so far. -/
structure Builder where
  data : Slice UInt8 := default
  deriving DecidableEq, Repr, Inhabited

/-- A `bytes.Buffer`: the unread bytes, and what `UnreadByte` and `UnreadRune` need.
`back` is the bytes read since the buffer was last reset (Go's `buf[:off]`, of which an
unread uses only the last bytes), and `lastRead` is Go's `lastRead`: `-1` after a
successful read, `n` after a `ReadRune` of `n` bytes, and `0` after any other operation. -/
structure Buffer where
  data : Slice UInt8 := default
  back : Array UInt8 := #[]
  lastRead : Int8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- A `strings.Reader` or a `bytes.Reader`: the unread bytes and the size of the whole text,
and what `UnreadByte`, `UnreadRune` and `Seek` need: the bytes read (`back`, so the text is
`back ++ data`), how far `Seek` put the position past the end (`past`), Go's `prevRune`
(the position of the last `ReadRune`, or -1), and whether it is a `bytes.Reader` (its
errors have another text). -/
structure StrReader where
  data : Slice UInt8 := default
  size : Int64 := 0
  back : Array UInt8 := #[]
  past : Int64 := 0
  prevRune : Int64 := -1
  isBytes : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : GoShow StrReader := ⟨fun _ => "{}"⟩
@[simp, go_simp] theorem none_ne_errorsSentinel (id : String) (msg : GoString) :
    (none : Option Err) ≠ errorsSentinel id msg := fun h => absurd h.symm (by simp)

/-- A new reader that nothing else has, as an `io.Reader`: the model does not know the bytes
that a read gives (see `Reader`), and no other code can see the reader, so the loss of its
state is not seen. -/
def readerOf {α : Type} (_ : α) : Reader := default

instance : GoShow Builder := ⟨fun _ => "{}"⟩
instance : GoShow Buffer := ⟨fun _ => "{}"⟩

namespace Slice

/-- The bytes of `p` from index `n`. -/
def dropN (p : Slice UInt8) (n : Nat) : Slice UInt8 :=
  ⟨p.data.extract n p.data.size, by have := p.size_lt; simp [Array.size_extract]; omega⟩

/-- The first `n` bytes of `p`. -/
def takeN (p : Slice UInt8) (n : Nat) : Slice UInt8 :=
  ⟨p.data.extract 0 n, by have := p.size_lt; simp [Array.size_extract]; omega⟩

/-- `p` with its first `n` bytes taken from `src`. -/
def overwrite (p src : Slice UInt8) (n : Nat) : Slice UInt8 :=
  ⟨p.data.mapIdx (fun i b => if i < n then src.data.getD i 0 else b), by rw [Array.size_mapIdx]; exact p.size_lt⟩

@[simp] theorem dropN_size (p : Slice UInt8) (n : Nat) : (dropN p n).size = p.size - n := by
  simp [dropN, Slice.size, Array.size_extract]
@[simp] theorem takeN_size (p : Slice UInt8) (n : Nat) : (takeN p n).size = min n p.size := by
  simp [takeN, Slice.size, Array.size_extract]
@[simp] theorem overwrite_size (p src : Slice UInt8) (n : Nat) : (overwrite p src n).size = p.size := by
  simp [overwrite, Slice.size]
theorem overwrite_lt (p src : Slice UInt8) (n i : Nat) (h : i < n) (h2 : i < p.size) (hs : n ≤ src.size) :
    (overwrite p src n).data[i]? = src.data[i]? := by
  have h3 : i < p.data.size := h2
  simp [overwrite, h3, h]
  have h4 : i < src.data.size := by have : n ≤ src.data.size := hs; omega
  simp [h4]
theorem overwrite_ge (p src : Slice UInt8) (n i : Nat) (h : n ≤ i) :
    (overwrite p src n).data[i]? = p.data[i]? := by
  have : ¬ i < n := by omega
  simp [overwrite, this]

/-- The bytes of `a` and then the bytes of `b`. The model panics at 2^63, as
`append` does. -/
def concat (a b : Slice UInt8) : GoM (Slice UInt8) :=
  if h : a.size + b.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem concat_spec (a b : Slice UInt8) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ concat a b
    ⦃ fun r => r.data = a.data ++ b.data ∧ r.size = a.size + b.size ⦄ := by
  vcgen [concat]
  all_goals first
    | contradiction
    | (simp; done)

end Slice

namespace GoString

theorem decodeAt_width (b : Array UInt8) (i : Nat) (h : i < b.size) :
    1 ≤ (decodeAt b i).2 ∧ (decodeAt b i).2 ≤ 4 ∧ i + (decodeAt b i).2 ≤ b.size := by
  unfold decodeAt
  simp only []
  repeat' split
  all_goals first
    | (simp; omega; done)
    | (simp_all; omega; done)
    | (simp_all [Bool.and_eq_true, decide_eq_true_eq]; omega; done)
    | (simp only [beq_iff_eq] at *; omega; done)
    | skip
end GoString

namespace Std

/-! ## strings.Builder -/

/-- Go `b.WriteString(s)`. -/
def builderWriteString (b : Builder) (s : GoString) : GoM (Int64 × Option Err × Builder) := do
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem builderWriteString_spec (b : Builder) (s : GoString) :
    ⦃ b.data.size + s.size < 2 ^ 63 ⦄ builderWriteString b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧ b'.data.data = b.data.data ++ s.data ∧
        b'.data.size = b.data.size + s.size ⦄ := by
  vcgen [builderWriteString]
  all_goals first
    | contradiction
    | (simp_all [GoString.toSlice]; done)

/-- Go `b.WriteByte(c)`. -/
def builderWriteByte (b : Builder) (c : UInt8) : GoM (Option Err × Builder) := do
  let d ← b.data.push c
  return (none, { data := d })

@[spec] theorem builderWriteByte_spec (b : Builder) (c : UInt8) :
    ⦃ b.data.size + 1 < 2 ^ 63 ⦄ builderWriteByte b c
    ⦃ fun (e, b') => e = none ∧ b'.data.data = b.data.data.push c ∧
        b'.data.size = b.data.size + 1 ⦄ := by
  vcgen [builderWriteByte, Slice.push]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.WriteRune(r)`: the UTF-8 encoding of `r`. -/
def builderWriteRune (b : Builder) (r : Int32) : GoM (Int64 × Option Err × Builder) := do
  let s := GoString.ofRune r
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem builderWriteRune_spec (b : Builder) (r : Int32) :
    ⦃ b.data.size + 4 < 2 ^ 63 ⦄ builderWriteRune b r
    ⦃ fun (n, e, b') => n.toInt = (GoString.ofRune r).size ∧ e = none ∧
        b'.data.data = b.data.data ++ (GoString.ofRune r).data ∧
        b'.data.size = b.data.size + (GoString.ofRune r).size ∧
        1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ b.data.size + 1 ≤ b'.data.size ∧ b'.data.size ≤ b.data.size + 4 ⦄ := by
  have := GoString.ofRune_size r
  simp only [GoString.size] at this
  vcgen [builderWriteRune]
  all_goals first
    | contradiction
    | (simp only [GoString.data_toSlice]; omega; done)
    | (simp_all [GoString.toSlice]; simp only [GoString.size]; omega)

/-- Go `b.Write(p)`. -/
def builderWrite (b : Builder) (p : Slice UInt8) : GoM (Int64 × Option Err × Builder) := do
  let d ← Slice.concat b.data p
  return (p.len, none, { data := d })

@[spec] theorem builderWrite_spec (b : Builder) (p : Slice UInt8) :
    ⦃ b.data.size + p.size < 2 ^ 63 ⦄ builderWrite b p
    ⦃ fun (n, e, b') => n.toInt = p.size ∧ e = none ∧ b'.data.data = b.data.data ++ p.data ∧
        b'.data.size = b.data.size + p.size ⦄ := by
  vcgen [builderWrite]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.Reset()`. -/
def builderReset (_b : Builder) : GoM Builder := pure {}

@[spec] theorem builderReset_spec (b : Builder) :
    ⦃ True ⦄ builderReset b ⦃ fun b' => b'.data.size = 0 ∧ b' = {} ⦄ := by
  vcgen [builderReset]
  all_goals rfl

/-- The most that `Grow` can reserve: Go panics, or runs out of memory, for a
request of 1 TiB or more. -/
def growLimit : Int64 := 1099511627776

@[simp, go_simp] theorem growLimit_toInt : growLimit.toInt = 1099511627776 := by decide

/-- Go `b.Grow(n)`: it panics if `n` is negative, or too large to allocate. It does
not change the bytes. -/
def builderGrow (b : Builder) (n : Int64) : GoM Builder :=
  if n < 0 then throw (.panic "strings.Builder.Grow: negative count")
  else if growLimit ≤ n then throw (.panic "out of memory")
  else pure b

@[spec] theorem builderGrow_spec (b : Builder) (n : Int64) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt < 1099511627776 ⦄ builderGrow b n ⦃ fun b' => b' = b ⦄ := by
  vcgen [builderGrow, growLimit]
  all_goals first
    | rfl
    | (simp_all [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega)

/-- Go `b.String()`. -/
def builderString (b : Builder) : GoString := GoString.ofSlice b.data

@[simp, go_simp] theorem builderString_data (b : Builder) : (builderString b).data = b.data.data := rfl
@[simp, go_simp] theorem builderString_size (b : Builder) : (builderString b).size = b.data.size := rfl

/-- Go `b.Len()`. -/
def builderLen (b : Builder) : Int64 := b.data.len

@[simp, go_simp] theorem builderLen_toInt (b : Builder) : (builderLen b).toInt = b.data.size :=
  Slice.toInt_len b.data

/-! ## bytes.Buffer -/

/-- Go `b.WriteString(s)`. -/
def bufferWriteString (b : Buffer) (s : GoString) : GoM (Int64 × Option Err × Buffer) := do
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { b with data := d, lastRead := 0 })

@[spec] theorem bufferWriteString_spec (b : Buffer) (s : GoString) :
    ⦃ b.data.size + s.size < 2 ^ 63 ⦄ bufferWriteString b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧ b'.data.data = b.data.data ++ s.data ∧
        b'.data.size = b.data.size + s.size ∧
        b'.lastRead = 0 ∧ b'.back = b.back ⦄ := by
  vcgen [bufferWriteString]
  all_goals first
    | contradiction
    | (simp_all [GoString.toSlice]; done)

/-- Go `b.WriteByte(c)`. -/
def bufferWriteByte (b : Buffer) (c : UInt8) : GoM (Option Err × Buffer) := do
  let d ← b.data.push c
  return (none, { b with data := d, lastRead := 0 })

@[spec] theorem bufferWriteByte_spec (b : Buffer) (c : UInt8) :
    ⦃ b.data.size + 1 < 2 ^ 63 ⦄ bufferWriteByte b c
    ⦃ fun (e, b') => e = none ∧ b'.data.data = b.data.data.push c ∧
        b'.data.size = b.data.size + 1 ∧
        b'.lastRead = 0 ∧ b'.back = b.back ⦄ := by
  vcgen [bufferWriteByte, Slice.push]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.WriteRune(r)`. -/
def bufferWriteRune (b : Buffer) (r : Int32) : GoM (Int64 × Option Err × Buffer) := do
  let s := GoString.ofRune r
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { b with data := d, lastRead := 0 })

@[spec] theorem bufferWriteRune_spec (b : Buffer) (r : Int32) :
    ⦃ b.data.size + 4 < 2 ^ 63 ⦄ bufferWriteRune b r
    ⦃ fun (n, e, b') => n.toInt = (GoString.ofRune r).size ∧ e = none ∧
        b'.data.data = b.data.data ++ (GoString.ofRune r).data ∧
        b'.data.size = b.data.size + (GoString.ofRune r).size ∧
        1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ b.data.size + 1 ≤ b'.data.size ∧ b'.data.size ≤ b.data.size + 4 ∧
        b'.lastRead = 0 ∧ b'.back = b.back ⦄ := by
  have := GoString.ofRune_size r
  simp only [GoString.size] at this
  vcgen [bufferWriteRune]
  all_goals first
    | contradiction
    | (simp only [GoString.data_toSlice]; omega; done)
    | (simp_all [GoString.toSlice]; simp only [GoString.size]; omega)

/-- Go `b.Write(p)`. -/
def bufferWrite (b : Buffer) (p : Slice UInt8) : GoM (Int64 × Option Err × Buffer) := do
  let d ← Slice.concat b.data p
  return (p.len, none, { b with data := d, lastRead := 0 })

@[spec] theorem bufferWrite_spec (b : Buffer) (p : Slice UInt8) :
    ⦃ b.data.size + p.size < 2 ^ 63 ⦄ bufferWrite b p
    ⦃ fun (n, e, b') => n.toInt = p.size ∧ e = none ∧ b'.data.data = b.data.data ++ p.data ∧
        b'.data.size = b.data.size + p.size ∧
        b'.lastRead = 0 ∧ b'.back = b.back ⦄ := by
  vcgen [bufferWrite]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.Reset()`. -/
def bufferReset (_b : Buffer) : GoM Buffer := pure {}

@[spec] theorem bufferReset_spec (b : Buffer) :
    ⦃ True ⦄ bufferReset b ⦃ fun b' => b'.data.size = 0 ∧ b' = {} ⦄ := by
  vcgen [bufferReset]
  all_goals rfl

/-- Go 1.24.11 src/bytes/buffer.go:126–170. Havoc for the capacity decision.
Equal unread bytes and read history can hide different capacities (#482).
A separate input per call prevents equating the two decisions. -/
opaque bufferGrowMovesAt : Nat → Buffer → Int64 → Bool :=
  fun a0 a1 a2 => placeholderOn "bytes.Buffer.Grow" (a0, a1, a2) fun _ => false

/-- On an empty buffer, grow resets a nonzero offset before reslicing.
On a nonempty buffer moving the bytes clears the offset but keeps lastRead.
Neither a zero request nor a zero offset can change a nonempty buffer's
read history. -/
def bufferAfterGrow (k : Nat) (b : Buffer) (n : Int64) : Buffer :=
  if b.back.size = 0 then b
  else if b.data.size = 0 then { data := b.data }
  else if n = 0 then b
  else if bufferGrowMovesAt k b n then { b with back := #[] } else b

@[simp] theorem bufferAfterGrow_data (k : Nat) (b : Buffer) (n : Int64) :
    (bufferAfterGrow k b n).data = b.data := by
  unfold bufferAfterGrow
  repeat' split
  all_goals rfl

/-- Go 1.24.11 src/bytes/buffer.go:126–170. Each successful Grow consumes a
fresh tick, including calls where the capacity decision is unobservable. -/
def bufferGrowIO (b : Buffer) (n : Int64) : GoIO Buffer := do
  if n < 0 then throw (.panic "bytes.Buffer.Grow: negative count")
  if growLimit ≤ n then throw (.panic "out of memory")
  let k ← World.fresh
  return bufferAfterGrow k b n

@[spec] theorem bufferGrowIO_spec (b : Buffer) (n : Int64) :
    ⦃ fun _ => 0 ≤ n.toInt ∧ n.toInt < 1099511627776 ⦄ bufferGrowIO b n
    ⦃ fun b' w => 0 < w.tick ∧ b'.data = b.data ∧ b' = bufferAfterGrow (w.tick - 1) b n ⦄ := by
  vcgen [bufferGrowIO, World.fresh]
  all_goals simp_all [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] <;> omega

theorem bufferGrowIO_run (b : Buffer) (n : Int64) (w : World)
    (hlo : ¬ n < 0) (hhi : ¬ growLimit ≤ n) :
    (bufferGrowIO b n).run w = .ok (bufferAfterGrow w.tick b n, { tick := w.tick + 1 }) := by
  unfold bufferGrowIO
  simp only [hlo, hhi, ↓reduceIte]
  rfl

@[spec] def bufferGrowIOP (p : Option Buffer) (n : Int64) : GoIO (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferGrowIO b n)

/-- Whether `b.Grow(n)` on a buffer that is not empty moves the unread bytes to the
front of new or old memory (Go's read offset becomes 0). That depends on the capacity,
which the model does not know, so this is `opaque`. It matters only to an `UnreadByte`
or `UnreadRune` just after the `Grow`: Go then puts back no byte. -/
opaque bufferGrowMoves : Buffer → Int64 → Bool := fun a0 a1 => placeholderOn "bufferGrowMoves" (a0, a1) fun _ => false

/-- Legacy entry, unsafe if UnreadByte or UnreadRune can observe the read history
(#482, #484). New translations must use bufferGrowIO. On an empty
buffer that has read bytes it resets the buffer, as Go does; otherwise it keeps
`lastRead`. -/
def bufferGrow (b : Buffer) (n : Int64) : GoM Buffer :=
  if n < 0 then throw (.panic "bytes.Buffer.Grow: negative count")
  else if growLimit ≤ n then throw (.panic "out of memory")
  else if b.data.size = 0 then pure (if b.back.size = 0 then b else { data := b.data })
  else pure (if bufferGrowMoves b n then { b with back := #[] } else b)

@[spec] theorem bufferGrow_spec (b : Buffer) (n : Int64) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt < 1099511627776 ⦄ bufferGrow b n ⦃ fun b' => b'.data = b.data ⦄ := by
  vcgen [bufferGrow, growLimit]
  all_goals first
    | (simp_all [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega)
    | (split <;> rfl)

/-- Go `b.String()`. -/
def bufferString (b : Buffer) : GoString := GoString.ofSlice b.data

@[simp, go_simp] theorem bufferString_data (b : Buffer) : (bufferString b).data = b.data.data := rfl
@[simp, go_simp] theorem bufferString_size (b : Buffer) : (bufferString b).size = b.data.size := rfl

/-- Go `b.String()` on a `*bytes.Buffer`: a nil pointer gives `"<nil>"`. -/
def bufferStringP (p : Option Buffer) : GoString :=
  match p with
  | some b => bufferString b
  | none => GoString.ofString "<nil>"

@[simp, go_simp] theorem bufferStringP_none :
    bufferStringP none = GoString.ofString "<nil>" := rfl

@[simp, go_simp] theorem bufferStringP_some (b : Buffer) : bufferStringP (some b) = bufferString b := rfl

/-- Go `b.Len()`. -/
def bufferLen (b : Buffer) : Int64 := b.data.len

@[simp, go_simp] theorem bufferLen_toInt (b : Buffer) : (bufferLen b).toInt = b.data.size :=
  Slice.toInt_len b.data

/-- Go `b.Bytes()`. In Go the result shares memory with the buffer; the model
gives a copy (see above). -/
def bufferBytes (b : Buffer) : Slice UInt8 := b.data

@[simp, go_simp] theorem bufferBytes_data (b : Buffer) : (bufferBytes b).data = b.data.data := rfl
@[simp, go_simp] theorem bufferBytes_size (b : Buffer) : (bufferBytes b).size = b.data.size := rfl

/-! ## Through a pointer

Each model takes an `Option` and panics if it is nil, as Ptr.modify does. -/

@[spec] def builderWriteStringP (p : Option Builder) (s : GoString) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteString b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderWriteByteP (p : Option Builder) (c : UInt8) : GoM (Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteByte b c
  return (r.1, some r.2)

@[spec] def builderWriteRuneP (p : Option Builder) (c : Int32) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteRune b c
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderWriteP (p : Option Builder) (s : Slice UInt8) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWrite b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderResetP (p : Option Builder) : GoM (Option Builder) := do
  let b ← Ptr.get p
  return some (← builderReset b)

@[spec] def builderGrowP (p : Option Builder) (n : Int64) : GoM (Option Builder) := do
  let b ← Ptr.get p
  return some (← builderGrow b n)

@[spec] def bufferWriteStringP (p : Option Buffer) (s : GoString) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteString b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferWriteByteP (p : Option Buffer) (c : UInt8) : GoM (Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteByte b c
  return (r.1, some r.2)

@[spec] def bufferWriteRuneP (p : Option Buffer) (c : Int32) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteRune b c
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferWriteP (p : Option Buffer) (s : Slice UInt8) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWrite b s
  return (r.1, r.2.1, some r.2.2)

/-- Legacy entry, unsafe when unread history is observable (#482, #484).
New translations must use bufferGrowIOP. -/
@[spec] def bufferGrowP (p : Option Buffer) (n : Int64) : GoM (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferGrow b n)

@[spec] def bufferResetP (p : Option Buffer) : GoM (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferReset b)

/-! ## Output to a builder or a buffer

The text of the call is `sprintfText` of the format and the arguments, as for
`fmt.Sprintf`, so a proof knows that the bytes of `fmt.Sprintf` are
written, and which bytes where the model knows the text. The results are the count and a nil error, as Go gives for these
writers. -/

/-- The bytes of `s` written to a builder: the same as `builderWriteString`, but
it does not panic when the length gets to 2^63. The text of a print function
can be one that the model does not know (`opaque`), so a proof cannot always
show that it is short; no machine has the 2^63 bytes that a longer text
needs, so in that case the model keeps the builder as it is. -/
def builderPrintText (b : Builder) (s : GoString) : GoM (Int64 × Option Err × Builder) :=
  if h : b.data.size + s.size < 2 ^ 63 then
    pure (s.len, none, { data := ⟨b.data.data ++ s.data, by simpa using h⟩ })
  else pure (s.len, none, b)

/-- As `builderPrintText`, for a buffer. -/
def bufferPrintText (b : Buffer) (s : GoString) : GoM (Int64 × Option Err × Buffer) :=
  if h : b.data.size + s.size < 2 ^ 63 then
    pure (s.len, none, { b with data := ⟨b.data.data ++ s.data, by simpa using h⟩, lastRead := 0 })
  else pure (s.len, none, { b with lastRead := 0 })

@[spec] theorem builderPrintText_spec (b : Builder) (s : GoString) :
    ⦃ True ⦄ builderPrintText b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧
        (b.data.size + s.size < 2 ^ 63 → b'.data.data = b.data.data ++ s.data) ∧
        (2 ^ 63 ≤ b.data.size + s.size → b'.data = b.data) ⦄ := by
  vcgen [builderPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem bufferPrintText_spec (b : Buffer) (s : GoString) :
    ⦃ True ⦄ bufferPrintText b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧
        (b.data.size + s.size < 2 ^ 63 → b'.data.data = b.data.data ++ s.data) ∧
        (2 ^ 63 ≤ b.data.size + s.size → b'.data = b.data) ∧
        b'.back = b.back ∧ b'.lastRead = 0 ⦄ := by
  vcgen [bufferPrintText]
  all_goals simp_all [GoString.size] <;> omega

/-- Go `fmt.Fprintf(&b, format, args...)`. -/
def builderFprintf (b : Builder) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Builder) := builderPrintText b (sprintfText format args)

/-- Go `fmt.Fprint(&b, args...)`. -/
def builderFprint (b : Builder) (args : List FmtArg) : GoM (Int64 × Option Err × Builder) :=
  builderPrintText b (sprintText args)

/-- Go `fmt.Fprintln(&b, args...)`. -/
def builderFprintln (b : Builder) (args : List FmtArg) : GoM (Int64 × Option Err × Builder) :=
  builderPrintText b (sprintlnText args)

/-- Go `fmt.Fprintf(&b, format, args...)`. -/
def bufferFprintf (b : Buffer) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Buffer) := bufferPrintText b (sprintfText format args)

/-- Go `fmt.Fprint(&b, args...)`. -/
def bufferFprint (b : Buffer) (args : List FmtArg) : GoM (Int64 × Option Err × Buffer) :=
  bufferPrintText b (sprintText args)

/-- Go `fmt.Fprintln(&b, args...)`. -/
def bufferFprintln (b : Buffer) (args : List FmtArg) : GoM (Int64 × Option Err × Buffer) :=
  bufferPrintText b (sprintlnText args)

@[spec] theorem builderFprintf_spec (b : Builder) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ builderFprintf b format args
    ⦃ fun (n, e, b') => n.toInt = (sprintfText format args).size ∧ e = none ∧
        (b.data.size + (sprintfText format args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintfText format args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintfText format args).size → b'.data = b.data) ⦄ := by
  vcgen [builderFprintf, builderPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem builderFprint_spec (b : Builder) (args : List FmtArg) :
    ⦃ True ⦄ builderFprint b args
    ⦃ fun (n, e, b') => n.toInt = (sprintText args).size ∧ e = none ∧
        (b.data.size + (sprintText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintText args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintText args).size → b'.data = b.data) ⦄ := by
  vcgen [builderFprint, builderPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem builderFprintln_spec (b : Builder) (args : List FmtArg) :
    ⦃ True ⦄ builderFprintln b args
    ⦃ fun (n, e, b') => n.toInt = (sprintlnText args).size ∧ e = none ∧
        (b.data.size + (sprintlnText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintlnText args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintlnText args).size → b'.data = b.data) ⦄ := by
  vcgen [builderFprintln, builderPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem bufferFprintf_spec (b : Buffer) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprintf b format args
    ⦃ fun (n, e, b') => n.toInt = (sprintfText format args).size ∧ e = none ∧
        (b.data.size + (sprintfText format args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintfText format args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintfText format args).size → b'.data = b.data) ∧
        b'.back = b.back ∧ b'.lastRead = 0 ⦄ := by
  vcgen [bufferFprintf, bufferPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem bufferFprint_spec (b : Buffer) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprint b args
    ⦃ fun (n, e, b') => n.toInt = (sprintText args).size ∧ e = none ∧
        (b.data.size + (sprintText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintText args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintText args).size → b'.data = b.data) ∧
        b'.back = b.back ∧ b'.lastRead = 0 ⦄ := by
  vcgen [bufferFprint, bufferPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] theorem bufferFprintln_spec (b : Buffer) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprintln b args
    ⦃ fun (n, e, b') => n.toInt = (sprintlnText args).size ∧ e = none ∧
        (b.data.size + (sprintlnText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintlnText args).data) ∧
        (2 ^ 63 ≤ b.data.size + (sprintlnText args).size → b'.data = b.data) ∧
        b'.back = b.back ∧ b'.lastRead = 0 ⦄ := by
  vcgen [bufferFprintln, bufferPrintText]
  all_goals simp_all [GoString.size] <;> omega

@[spec] def builderFprintfP (p : Option Builder) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprintf b format args
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderFprintP (p : Option Builder) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprint b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderFprintlnP (p : Option Builder) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprintln b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintfP (p : Option Buffer) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprintf b format args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintP (p : Option Buffer) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprint b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintlnP (p : Option Buffer) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprintln b args
  return (r.1, r.2.1, some r.2.2)

/-- Go `bytes.NewBufferString(s)`. -/
def bytesNewBufferString (s : GoString) : GoM (Option Buffer) := pure (some { data := GoString.toSlice s })

@[spec] theorem bytesNewBufferString_spec (s : GoString) :
    ⦃ True ⦄ bytesNewBufferString s ⦃ fun r => ∃ b, r = some b ∧ b.data.data = s.data ∧
      b.back = #[] ∧ b.lastRead = 0 ⦄ := by
  vcgen [bytesNewBufferString]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## Reading from a bytes.Buffer

A `Buffer` holds the unread bytes, so a read removes bytes from the front, and `Len`,
`Bytes` and `String` already give the unread part, as Go does. A method that reads gives
the new buffer after its results, and `Read` gives the new `p` last. -/

/-- Go `b.Read(p)`: copies up to `len(p)` unread bytes into `p`. An empty buffer gives
`io.EOF`, unless `p` is empty. The results are the count, the error, the new buffer and
the new `p`. -/
def bufferRead (b : Buffer) (p : Slice UInt8) : GoM (Int64 × Option Err × Buffer × Slice UInt8) :=
  if b.data.size = 0 then pure (0, if p.size = 0 then none else Io.eof, {}, p)
  else
    let n := min p.size b.data.size
    pure (Int64.ofNat n, none, { data := b.data.dropN n, back := b.back ++ b.data.data.extract 0 n, lastRead := if n = 0 then 0 else -1 }, p.overwrite b.data n)

@[spec] theorem bufferRead_spec (b : Buffer) (p : Slice UInt8) :
    ⦃ True ⦄ bufferRead b p
    ⦃ fun (n, e, b', p') => n.toInt = ((min p.size b.data.size : Nat) : Int) ∧ p'.size = p.size ∧
        (∀ i : Nat, i < min p.size b.data.size → p'.data[i]? = b.data.data[i]?) ∧
        (∀ i : Nat, min p.size b.data.size ≤ i → p'.data[i]? = p.data[i]?) ∧
        b'.data.data = b.data.data.extract (min p.size b.data.size) b.data.size ∧
        b'.data.size = b.data.size - min p.size b.data.size ∧
        (b.data.size = 0 → e = (if p.size = 0 then none else Io.eof)) ∧ (0 < b.data.size → e = none) ∧
        b'.lastRead = (if min p.size b.data.size = 0 then 0 else -1) ∧
        b'.back = (if b.data.size = 0 then #[] else b.back ++ b.data.data.extract 0 (min p.size b.data.size)) ⦄ := by
  have hs := p.size_lt
  have hb := b.data.size_lt
  vcgen [bufferRead]
  · rename_i h
    have hm : min p.data.size b.data.data.size = 0 := by omega
    have he : b.data.data = #[] := Array.eq_empty_of_size_eq_zero h
    simp [he]
  · rename_i h
    have hm : (Int64.ofNat (min p.data.size b.data.data.size)).toInt = ((min p.data.size b.data.data.size : Nat) : Int) :=
      toInt_ofNat_lt _ (by omega)
    refine ⟨hm, by simp, ?_, ?_, rfl, ?_, ?_, ?_, by simp [h]⟩
    · intro i hi
      exact Slice.overwrite_lt p b.data _ i hi (by simp only [Slice.size]; omega) (by simp only [Slice.size]; omega)
    · intro i hi
      exact Slice.overwrite_ge p b.data _ i hi
    · simp [Slice.dropN]
    · intro h0; omega
    · intro _; rfl

/-- Go `b.ReadByte()`. -/
def bufferReadByte (b : Buffer) : GoM (UInt8 × Option Err × Buffer) :=
  if b.data.size = 0 then pure (0, Io.eof, {})
  else pure (b.data.data.getD 0 0, none,
    { data := b.data.dropN 1, back := b.back.push (b.data.data.getD 0 0), lastRead := -1 })

@[spec] theorem bufferReadByte_spec (b : Buffer) :
    ⦃ True ⦄ bufferReadByte b
    ⦃ fun (c, e, b') => (b.data.size = 0 → e = Io.eof ∧ b'.data.size = 0 ∧ c = 0 ∧ b' = {}) ∧
        (0 < b.data.size → e = none ∧ b.data.data[0]? = some c ∧
          b'.data.data = b.data.data.extract 1 b.data.size ∧ b'.data.size = b.data.size - 1 ∧
          b'.lastRead = -1 ∧ b'.back = b.back.push c) ⦄ := by
  vcgen [bufferReadByte]
  · rename_i h
    exact ⟨by simp, fun h' => by omega⟩
  · rename_i h
    refine ⟨fun h0 => absurd h0 h, fun _ => ⟨rfl, ?_, rfl, ?_, rfl, rfl⟩⟩
    · have : 0 < b.data.data.size := by omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem this, Option.getD_some]
    · simp [Slice.dropN]

/-- Go `b.ReadRune()`: the rune, its size in bytes, the error and the new buffer. -/
def bufferReadRune (b : Buffer) : GoM (Int32 × Int64 × Option Err × Buffer) :=
  if b.data.size = 0 then pure (0, 0, Io.eof, {})
  else
    let d := GoString.decodeAt b.data.data 0
    pure (d.1, Int64.ofNat d.2, none,
      { data := b.data.dropN d.2, back := b.back ++ b.data.data.extract 0 d.2, lastRead := Int8.ofNat d.2 })

@[spec] theorem bufferReadRune_spec (b : Buffer) :
    ⦃ True ⦄ bufferReadRune b
    ⦃ fun (c, n, e, b') => (b.data.size = 0 → e = Io.eof ∧ n.toInt = 0 ∧
        b'.data.size = 0 ∧ c = 0 ∧ b' = {}) ∧
        (0 < b.data.size → e = none ∧ 1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ n.toInt ≤ b.data.size ∧
          b'.data.size = b.data.size - n.toInt ∧
          b'.data.data = b.data.data.extract (GoString.decodeAt b.data.data 0).2 b.data.size ∧
          c = (GoString.decodeAt b.data.data 0).1 ∧
          n.toInt = (GoString.decodeAt b.data.data 0).2 ∧
          b'.lastRead = Int8.ofNat (GoString.decodeAt b.data.data 0).2 ∧
          b'.back = b.back ++ b.data.data.extract 0 (GoString.decodeAt b.data.data 0).2) ⦄ := by
  vcgen [bufferReadRune]
  · rename_i h
    refine ⟨fun _ => ⟨rfl, rfl, by simp, rfl, rfl⟩, fun h' => by omega⟩
  · rename_i h
    have hw := GoString.decodeAt_width b.data.data 0 (by omega)
    have hn : (Int64.ofNat (GoString.decodeAt b.data.data 0).2).toInt = ((GoString.decodeAt b.data.data 0).2 : Int) :=
      toInt_ofNat_lt _ (by omega)
    refine ⟨fun h0 => absurd h0 h, fun _ => ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, hn, rfl, rfl⟩⟩
    all_goals first
      | (rw [hn]; omega; done)
      | (simp [Slice.dropN]; rw [hn]; omega; done)
      | (simp [Slice.dropN]; done)
      | (rw [hn]; simp [Slice.dropN]; omega; done)
      | (rw [hn]; simp [Slice.dropN]; exact Int.ofNat_sub (by omega); done)
      | (rw [hn]; simp [Slice.dropN, Nat.cast_sub hw.2.2]; done)

/-- Go `b.Next(n)`: the next `n` unread bytes, or all of them. It panics if `n` is negative. -/
def bufferNext (b : Buffer) (n : Int64) : GoM (Slice UInt8 × Buffer) :=
  if n < 0 then throw (.panic "bytes.Buffer.Next: negative count")
  else
    let k := min n.toInt.toNat b.data.size
    pure (b.data.takeN k, { data := b.data.dropN k, back := b.back ++ b.data.data.extract 0 k, lastRead := if k = 0 then 0 else -1 })

@[spec] theorem bufferNext_spec (b : Buffer) (n : Int64) :
    ⦃ 0 ≤ n.toInt ⦄ bufferNext b n
    ⦃ fun (r, b') => r.size = min n.toInt.toNat b.data.size ∧
        r.data = b.data.data.extract 0 (min n.toInt.toNat b.data.size) ∧
        b'.data.data = b.data.data.extract (min n.toInt.toNat b.data.size) b.data.size ∧
        b'.data.size = b.data.size - min n.toInt.toNat b.data.size ∧
        b'.back = b.back ++ r.data ∧ b'.lastRead = (if min n.toInt.toNat b.data.size = 0 then 0 else -1) ⦄ := by
  vcgen [bufferNext]
  · rename_i h
    simp [Int64.lt_iff_toInt_lt] at h
    omega
  · simp [Slice.takeN, Slice.dropN, Slice.size, Array.size_extract]

/-- Go `b.ReadBytes(delim)`: the bytes up to and with the first `delim`, and an error
(`io.EOF`) if there is no `delim`; then it gives all the unread bytes. -/
def bufferReadBytes (b : Buffer) (delim : UInt8) : GoM (Slice UInt8 × Option Err × Buffer) :=
  let i := Bytes.indexByte b.data delim
  if i < 0 then pure (b.data, Io.eof, { back := b.back ++ b.data.data, lastRead := -1 })
  else pure (b.data.takeN (i.toInt.toNat + 1), none, { data := b.data.dropN (i.toInt.toNat + 1), back := b.back ++ b.data.data.extract 0 (i.toInt.toNat + 1), lastRead := -1 })

@[spec] theorem bufferReadBytes_spec (b : Buffer) (delim : UInt8) :
    ⦃ True ⦄ bufferReadBytes b delim
    ⦃ fun (r, e, b') =>
        let i := (Bytes.indexByte b.data delim).toInt
        (0 ≤ i → e = none ∧ r.data = b.data.data.extract 0 (i.toNat + 1) ∧
          b'.data.data = b.data.data.extract (i.toNat + 1) b.data.size ∧ i < b.data.size ∧
          b'.back = b.back ++ r.data ∧ b'.lastRead = -1) ∧
        (i < 0 → e = Io.eof ∧ r = b.data ∧ b'.data.size = 0 ∧
          b'.back = b.back ++ r.data ∧ b'.lastRead = -1) ⦄ := by
  have h1 := Strings.indexByteGo_spec (Bytes.str b.data) delim
  vcgen [bufferReadBytes]
  · rename_i h
    have hi : (Bytes.indexByte b.data delim).toInt < 0 := by simpa [Int64.lt_iff_toInt_lt] using h
    exact ⟨fun h0 => by omega, fun _ => ⟨rfl, rfl, by simp, rfl, rfl⟩⟩
  · rename_i h
    have hi : 0 ≤ (Bytes.indexByte b.data delim).toInt := by simp [Int64.lt_iff_toInt_lt] at h; omega
    have h2 := (h1.2 hi).1
    refine ⟨fun _ => ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, fun h0 => by omega⟩
    exact h2

/-- Go `b.ReadString(delim)`. -/
def bufferReadString (b : Buffer) (delim : UInt8) : GoM (GoString × Option Err × Buffer) :=
  let i := Bytes.indexByte b.data delim
  if i < 0 then pure (GoString.ofSlice b.data, Io.eof, { back := b.back ++ b.data.data, lastRead := -1 })
  else pure (GoString.ofSlice (b.data.takeN (i.toInt.toNat + 1)), none,
    { data := b.data.dropN (i.toInt.toNat + 1), back := b.back ++ b.data.data.extract 0 (i.toInt.toNat + 1), lastRead := -1 })

@[spec] theorem bufferReadString_spec (b : Buffer) (delim : UInt8) :
    ⦃ True ⦄ bufferReadString b delim
    ⦃ fun (r, e, b') =>
        let i := (Bytes.indexByte b.data delim).toInt
        (0 ≤ i → e = none ∧ r.data = b.data.data.extract 0 (i.toNat + 1) ∧
          b'.data.data = b.data.data.extract (i.toNat + 1) b.data.size ∧ i < b.data.size ∧
          b'.back = b.back ++ r.data ∧ b'.lastRead = -1) ∧
        (i < 0 → e = Io.eof ∧ r.data = b.data.data ∧ b'.data.size = 0 ∧
          b'.back = b.back ++ r.data ∧ b'.lastRead = -1) ⦄ := by
  have h1 := Strings.indexByteGo_spec (Bytes.str b.data) delim
  vcgen [bufferReadString]
  · rename_i h
    have hi : (Bytes.indexByte b.data delim).toInt < 0 := by simpa [Int64.lt_iff_toInt_lt] using h
    exact ⟨fun h0 => by omega, fun _ => ⟨rfl, rfl, by simp, rfl, rfl⟩⟩
  · rename_i h
    have hi : 0 ≤ (Bytes.indexByte b.data delim).toInt := by simp [Int64.lt_iff_toInt_lt] at h; omega
    have h2 := (h1.2 hi).1
    refine ⟨fun _ => ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, fun h0 => by omega⟩
    exact h2

/-- Go `b.Truncate(n)`: keeps the first `n` unread bytes. It panics if `n` is negative or
more than `b.Len()`. -/
def bufferTruncate (b : Buffer) (n : Int64) : GoM Buffer :=
  if n < 0 ∨ b.data.len < n then throw (.panic "bytes.Buffer: truncation out of range")
  else pure { data := b.data.takeN n.toInt.toNat }

@[spec] theorem bufferTruncate_spec (b : Buffer) (n : Int64) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt ≤ b.data.size ⦄ bufferTruncate b n
    ⦃ fun b' => b'.data.size = n.toInt ∧ b'.data.data = b.data.data.extract 0 n.toInt.toNat ∧
      b'.lastRead = 0 ∧ b'.back = #[] ⦄ := by
  vcgen [bufferTruncate]
  · rename_i hp h
    have hp : 0 ≤ n.toInt ∧ n.toInt ≤ (b.data.data.size : Int) := hp
    exfalso
    rcases h with h | h <;> simp [Int64.lt_iff_toInt_lt, Slice.size_eq] at h <;> omega
  · rename_i hp h
    have hp : 0 ≤ n.toInt ∧ n.toInt ≤ (b.data.data.size : Int) := hp
    have hn : n.toInt.toNat ≤ b.data.data.size := by omega
    have hm : min n.toInt.toNat b.data.data.size = n.toInt.toNat := Nat.min_eq_left hn
    have hc : ((n.toNatClampNeg : Nat) : Int) = n.toInt := Int64.cast_toNatClampNeg n (by simp [Int64.le_iff_toInt_le]; omega)
    have hm2 : min n.toNatClampNeg b.data.data.size = n.toNatClampNeg := Nat.min_eq_left (by omega)
    simp [Slice.takeN, Array.size_extract, hm2]
    omega
  · simp [Slice.takeN]

/-- The count that one `Write` of `n` bytes to `w` at the tick `k` gives. The model does not
know it, and cuts it to `n`: an `io.Writer` must not give more (Go's `WriteTo` panics if it
does; docs/trust.md). The compiled stand-in writes all the bytes. -/
opaque writerCount : Nat → Writer → Nat → Nat := fun k _ n => placeholderAt "writerCount" k fun _ => n

/-- The error that one `Write` to `w` at the tick `k` gives. The model does not know it; the
compiled stand-in gives none. -/
opaque writerError : Nat → Writer → Option Err := fun k _ => placeholderAt "writerError" k fun _ => none

/-- Go `b.WriteTo(w)` (issue #210): one `w.Write` of the unread bytes, if there are any. The
writer is opaque, so each call has a new tick, and the model does not know the count `m` or
the error. The buffer drops the `m` bytes written; then it gives the error of the writer,
`io.ErrShortWrite` if `m` is not all the bytes, or no error and an empty buffer. The results
are the count, the error and the new buffer. -/
def bufferWriteTo (b : Buffer) (w : Writer) : GoIO (Int64 × Option Err × Buffer) := do
  if b.data.size = 0 then return (0, none, {})
  let k ← World.fresh
  let m := min (writerCount k w b.data.size) b.data.size
  let b' : Buffer := { data := b.data.dropN m, back := b.back ++ b.data.data.extract 0 m, lastRead := 0 }
  match writerError k w with
  | some e => return (Int64.ofNat m, some e, b')
  | none => if m = b.data.size then return (Int64.ofNat m, none, {}) else return (Int64.ofNat m, Io.errShortWrite, b')

/-- Go 1.24.11 src/bytes/buffer.go:258–280. The empty case makes no
writer call. Otherwise even an error consumes the bytes reported written.
Only a full write without an error resets the buffer. -/
theorem bufferWriteTo_run (b : Buffer) (w : Writer) (world : World) :
    (bufferWriteTo b w).run world =
    if b.data.size = 0 then .ok ((0, none, {}), world)
    else
      let m := min (writerCount world.tick w b.data.size) b.data.size
      let e := writerError world.tick w
      let next : World := {tick := world.tick + 1}
      let partialBuffer : Buffer :=
        {data := b.data.dropN m, back := b.back ++ b.data.data.extract 0 m}
      match e with
      | some err => .ok ((Int64.ofNat m, some err, partialBuffer), next)
      | none =>
        if m = b.data.size then .ok ((Int64.ofNat m, none, {}), next)
        else .ok ((Int64.ofNat m, Io.errShortWrite, partialBuffer), next) := by
  unfold bufferWriteTo
  split
  · rfl
  · have hf : World.fresh world = .ok (world.tick, { tick := world.tick + 1 }) := rfl
    simp only [StateT.run, bind, StateT.bind, Except.bind, hf]
    cases writerError world.tick w with
    | some _ => rfl
    | none =>
      by_cases h : min (writerCount world.tick w b.data.size) b.data.size = b.data.size
      all_goals simp only [h, ↓reduceIte] <;> rfl

@[spec] theorem bufferWriteTo_spec (b : Buffer) (w : Writer) :
    ⦃ fun _ => True ⦄ bufferWriteTo b w
    ⦃ fun (n, e, b') _ => 0 ≤ n.toInt ∧ n.toInt ≤ b.data.size ∧ n.toInt + b'.data.size = b.data.size ∧
        (e = none → b'.data.size = 0) ⦄ := by
  have hs := b.data.size_lt
  vcgen [bufferWriteTo, World.fresh]
  all_goals try generalize writerCount _ w _ = c at *
  all_goals first
    | (simp_all; done)
    | (have hm : (Int64.ofNat (min c b.data.data.size)).toInt = ((min c b.data.data.size : Nat) : Int) :=
         toInt_ofNat_lt _ (by omega)
       simp [hm, Slice.dropN, Io.errShortWrite]
       first
         | (simp_all; done)
         | exact ⟨Nat.min_le_right _ _, by rw [← Int.natCast_add, Nat.add_sub_cancel' (Nat.min_le_right _ _)]⟩)

/-- Go `io.ReadAll(&b)`: all the unread bytes, and the new (empty) buffer. -/
def bufferReadAll (b : Buffer) : GoM (Slice UInt8 × Option Err × Buffer) :=
  pure (b.data, none, {})

@[spec] theorem bufferReadAll_spec (b : Buffer) :
    ⦃ True ⦄ bufferReadAll b ⦃ fun (r, e, b') => r = b.data ∧ e = none ∧ b'.data.size = 0 ∧ b' = {} ⦄ := by
  vcgen [bufferReadAll]
  simp

/-- The error of `b.UnreadByte()` when the last operation was not a successful read:
Go's `errUnreadByte`, a variable of package `bytes`. -/
def bufferErrUnreadByte : Option Err :=
  errorsSentinel "bytes.errUnreadByte"
    (GoString.ofString "bytes.Buffer: UnreadByte: previous operation was not a successful read")

/-- Go `b.UnreadByte()`: after a read (`lastRead ≠ 0`), it puts back the last byte read,
if there is one; otherwise it gives an error. Either way `lastRead` becomes 0. -/
def bufferUnreadByte (b : Buffer) : GoM (Option Err × Buffer) :=
  if b.lastRead = 0 then pure (bufferErrUnreadByte, b)
  else if h : b.back.size = 0 then pure (none, { b with lastRead := 0 })
  else if hs : b.data.size + 1 < 2 ^ 63 then
    pure (none, { data := ⟨#[b.back[b.back.size - 1]] ++ b.data.data, by simp only [Slice.size] at hs; simp; omega⟩, back := b.back.pop, lastRead := 0 })
  else pure (none, { b with lastRead := 0 })

@[spec] theorem bufferUnreadByte_spec (b : Buffer) :
    ⦃ True ⦄ bufferUnreadByte b
    ⦃ fun (e, b') => (b.lastRead = 0 → e = bufferErrUnreadByte ∧ b' = b) ∧
        (b.lastRead ≠ 0 → e = none ∧ b'.lastRead = 0 ∧ b.data.size ≤ b'.data.size ∧
          b'.data.size ≤ b.data.size + 1 ∧
          (if h : b.back.size ≠ 0 ∧ b.data.size + 1 < 2 ^ 63 then
            b'.data.data = #[b.back[b.back.size - 1]'(by have := h.1; omega)] ++ b.data.data ∧
            b'.back = b.back.pop
          else b'.data = b.data ∧ b'.back = b.back)) ⦄ := by
  have := b.data.size_lt
  vcgen [bufferUnreadByte]
  all_goals first
    | (simp_all; done)
    | (simp_all [Slice.size]; omega)

def bufferErrUnreadRune : Option Err :=
  errorsNew (GoString.ofString "bytes.Buffer: UnreadRune: previous operation was not a successful ReadRune")

/-- Go `b.UnreadRune()`: after a `ReadRune` of `n` bytes (`lastRead = n`), it puts back
those bytes, and `lastRead` becomes 0. Otherwise it gives an error, a new one for each
call (Go's `errors.New`), and changes nothing: Go returns before it resets `lastRead`, so
an `UnreadByte` after a `Read` and a failed `UnreadRune` still puts back a byte. -/
def bufferUnreadRune (b : Buffer) : GoM (Option Err × Buffer) :=
  if b.lastRead ≤ 0 then
    pure (bufferErrUnreadRune, b)
  else
    let n := b.lastRead.toInt.toNat
    if n ≤ b.back.size ∧ b.data.size + n < 2 ^ 63 then
      let k := b.back.size - n
      if hs : b.data.size + (b.back.extract k b.back.size).size < 2 ^ 63 then
        pure (none, { data := ⟨b.back.extract k b.back.size ++ b.data.data, by simp only [Slice.size, Array.size_extract] at hs; simp; omega⟩, back := b.back.extract 0 k, lastRead := 0 })
      else pure (none, { b with lastRead := 0 })
    else pure (none, { b with lastRead := 0 })

@[spec] theorem bufferUnreadRune_spec (b : Buffer) :
    ⦃ True ⦄ bufferUnreadRune b
    ⦃ fun (e, b') => (b.lastRead ≤ 0 → e ≠ none ∧ b' = b ∧ e = bufferErrUnreadRune) ∧
        (0 < b.lastRead → e = none ∧ b'.lastRead = 0 ∧
          let n := b.lastRead.toInt.toNat
          let k := b.back.size - n
          if n ≤ b.back.size ∧ b.data.size + n < 2 ^ 63 then
            b'.data.data = b.back.extract k b.back.size ++ b.data.data ∧
            b'.back = b.back.extract 0 k
          else b'.data = b.data ∧ b'.back = b.back) ∧ b.data.size ≤ b'.data.size ∧
        b'.data.size ≤ b.data.size + 127 ⦄ := by
  have h8 : b.lastRead.toInt < 128 := by have := Int8.toInt_lt b.lastRead; simpa using this
  have hn : b.lastRead.toInt.toNat = b.lastRead.toNatClampNeg := Int8.toNat_toInt b.lastRead
  have hc : b.lastRead.toNatClampNeg ≤ 127 := by rw [← hn]; omega
  vcgen [bufferUnreadRune]
  all_goals simp_all [bufferErrUnreadRune, Int8.lt_iff_toInt_lt, Int8.le_iff_toInt_le] <;> omega

/-! ## bytes.NewBuffer

`bytes.NewBuffer(buf)` takes ownership of `buf`: the buffer is the same bytes, and the
caller must not use `buf` after it (the translator accepts only a slice that nothing else
has). -/

/-- Go `bytes.NewBuffer(buf)`. -/
def bytesNewBuffer (buf : Slice UInt8) : GoM (Option Buffer) := pure (some { data := buf })

@[spec] theorem bytesNewBuffer_spec (buf : Slice UInt8) :
    ⦃ True ⦄ bytesNewBuffer buf ⦃ fun r => ∃ b, r = some b ∧ b.data = buf ∧
      b.back = #[] ∧ b.lastRead = 0 ⦄ := by
  vcgen [bytesNewBuffer]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## Through a pointer (the reads of a buffer) -/

@[spec] def bufferReadP (p : Option Buffer) (q : Slice UInt8) :
    GoM (Int64 × Option Err × Option Buffer × Slice UInt8) := do
  let b ← Ptr.get p
  let r ← bufferRead b q
  return (r.1, r.2.1, some r.2.2.1, r.2.2.2)

@[spec] def bufferReadByteP (p : Option Buffer) : GoM (UInt8 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferReadByte b
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferReadRuneP (p : Option Buffer) : GoM (Int32 × Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferReadRune b
  return (r.1, r.2.1, r.2.2.1, some r.2.2.2)

@[spec] def bufferNextP (p : Option Buffer) (n : Int64) : GoM (Slice UInt8 × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferNext b n
  return (r.1, some r.2)

@[spec] def bufferReadBytesP (p : Option Buffer) (d : UInt8) : GoM (Slice UInt8 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferReadBytes b d
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferReadStringP (p : Option Buffer) (d : UInt8) : GoM (GoString × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferReadString b d
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferUnreadByteP (p : Option Buffer) : GoM (Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferUnreadByte b
  return (r.1, some r.2)

@[spec] def bufferUnreadRuneP (p : Option Buffer) : GoM (Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferUnreadRune b
  return (r.1, some r.2)

@[spec] def bufferTruncateP (p : Option Buffer) (n : Int64) : GoM (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferTruncate b n)

@[spec] def bufferWriteToP (p : Option Buffer) (w : Writer) : GoIO (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteTo b w
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferReadAllP (p : Option Buffer) : GoM (Slice UInt8 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferReadAll b
  return (r.1, r.2.1, some r.2.2)

/-- `io.ReadAll(bytes.NewBufferString(s))` and the like: the reader is not used again. -/
def bufferReadAllFresh (p : Option Buffer) : GoM (Slice UInt8 × Option Err) := do
  let b ← Ptr.get p
  return (b.data, none)

@[spec] theorem bufferReadAllFresh_spec (p : Option Buffer) :
    ⦃ p ≠ none ⦄ bufferReadAllFresh p ⦃ fun (r, e) => (∃ b, p = some b ∧ r = b.data) ∧ e = none ⦄ := by
  cases p with
  | none => vcgen [bufferReadAllFresh, Ptr.get]; contradiction
  | some b => vcgen [bufferReadAllFresh, Ptr.get]; exact ⟨_, rfl, rfl⟩

/-! ## strings.Reader and bytes.Reader

A `StrReader` holds the unread bytes and the total size (`Size()`). `strings.NewReader(s)`
and `bytes.NewReader(b)` give a pointer. Reading is as for a `Buffer`, except that a read
at the end gives `io.EOF` even for an empty `p`. -/

/-! Go 1.24.11 [strings.Reader](https://github.com/golang/go/blob/go1.24.11/src/strings/reader.go#L13-L160)
and [bytes.Reader](https://github.com/golang/go/blob/go1.24.11/src/bytes/reader.go#L13-L159).
The source ranges below include the pointer wrappers.

| Lines in reader.go | Methods | Status |
|---|---|---|
| 13–36, 155–160 | Len, Size, Reset, NewReader | Exact for strings. Byte slices require no observable aliases. |
| 38–74 | Read, ReadAt, ReadByte | Exact, including zero-length destinations and EOF. |
| 76–113 | UnreadByte, ReadRune, UnreadRune | Exact for the reachable cursor and rune history. |
| 115–134 | Seek | Exact, including signed overflow and positions past the end. |
| 136–153 | WriteTo | Havoc for count and error from a conforming external writer. |

[io.ReadAll](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L709-L725)
on these readers returns the remaining bytes and nil. -/

/-- Go `strings.NewReader(s)`. -/
def stringsNewReader (s : GoString) : GoM (Option StrReader) :=
  pure (some { data := GoString.toSlice s, size := s.len })

@[spec] theorem stringsNewReader_spec (s : GoString) :
    ⦃ True ⦄ stringsNewReader s
    ⦃ fun r => ∃ x, r = some x ∧ x.data.data = s.data ∧ x.size.toInt = (s.size : Int) ∧ x.data.size = s.size ∧
        x = { data := GoString.toSlice s, size := s.len } ⦄ := by
  vcgen [stringsNewReader]
  exact ⟨_, rfl, rfl, GoString.toInt_len s, rfl, rfl⟩

/-- Go `bytes.NewReader(b)`. -/
def bytesNewReader (b : Slice UInt8) : GoM (Option StrReader) :=
  pure (some { data := b, size := b.len, isBytes := true })

@[spec] theorem bytesNewReader_spec (b : Slice UInt8) :
    ⦃ True ⦄ bytesNewReader b
    ⦃ fun r => ∃ x, r = some x ∧ x.data = b ∧ x.size.toInt = (b.size : Int) ∧
        x = { data := b, size := b.len, isBytes := true } ⦄ := by
  vcgen [bytesNewReader]
  exact ⟨_, rfl, rfl, Slice.toInt_len b, rfl⟩

/-- Go `r.Read(b)` of a `strings.Reader`: the count, the error, the new reader and the new `p`. -/
def strReaderRead (r : StrReader) (p : Slice UInt8) : GoM (Int64 × Option Err × StrReader × Slice UInt8) :=
  if r.data.size = 0 then pure (0, Io.eof, r, p)
  else
    let n := min p.size r.data.size
    pure (Int64.ofNat n, none, { r with data := r.data.dropN n, back := r.back ++ r.data.data.extract 0 n, prevRune := -1 },
      p.overwrite r.data n)

@[spec] theorem strReaderRead_spec (r : StrReader) (p : Slice UInt8) :
    ⦃ True ⦄ strReaderRead r p
    ⦃ fun (n, e, r', p') => n.toInt = ((min p.size r.data.size : Nat) : Int) ∧ p'.size = p.size ∧
        (∀ i : Nat, i < min p.size r.data.size → p'.data[i]? = r.data.data[i]?) ∧
        (∀ i : Nat, min p.size r.data.size ≤ i → p'.data[i]? = p.data[i]?) ∧
        r'.data.data = r.data.data.extract (min p.size r.data.size) r.data.size ∧
        r'.data.size = r.data.size - min p.size r.data.size ∧ r'.size = r.size ∧
        (r.data.size = 0 → e = Io.eof) ∧ (0 < r.data.size → e = none) ⦄ := by
  have hs := p.size_lt
  have hb := r.data.size_lt
  vcgen [strReaderRead]
  · rename_i h
    have hm : min p.data.size r.data.data.size = 0 := by omega
    have he : r.data.data = #[] := Array.eq_empty_of_size_eq_zero h
    and_intros
    all_goals first
      | (simp [hm]; done)
      | (intro i hi; omega)
      | (intro i hi; rfl)
      | (simp [hm, he]; done)
      | (intro h'; omega)
      | (intro _; rfl)
      | rfl
  · rename_i h
    have hm : (Int64.ofNat (min p.data.size r.data.data.size)).toInt = ((min p.data.size r.data.data.size : Nat) : Int) :=
      toInt_ofNat_lt _ (by omega)
    and_intros
    all_goals first
      | exact hm
      | (intro i hi; exact Slice.overwrite_lt p r.data _ i hi (by simp only [Slice.size]; omega) (by simp only [Slice.size]; omega))
      | (intro i hi; exact Slice.overwrite_ge p r.data _ i hi)
      | (simp [Slice.dropN]; done)
      | (intro h0; omega)
      | (intro _; rfl)
      | rfl

/-- Go `r.ReadByte()` of a `strings.Reader`. -/
def strReaderReadByte (r : StrReader) : GoM (UInt8 × Option Err × StrReader) :=
  if r.data.size = 0 then pure (0, Io.eof, { r with prevRune := -1 })
  else pure (r.data.data.getD 0 0, none,
    { r with data := r.data.dropN 1, back := r.back.push (r.data.data.getD 0 0), prevRune := -1 })

@[spec] theorem strReaderReadByte_spec (r : StrReader) :
    ⦃ True ⦄ strReaderReadByte r
    ⦃ fun (c, e, r') => (r.data.size = 0 → e = Io.eof ∧ r'.data = r.data ∧ r'.size = r.size) ∧
        (0 < r.data.size → e = none ∧ r.data.data[0]? = some c ∧
          r'.data.data = r.data.data.extract 1 r.data.size ∧ r'.data.size = r.data.size - 1 ∧ r'.size = r.size) ⦄ := by
  vcgen [strReaderReadByte]
  · rename_i h
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h' => by omega⟩
  · rename_i h
    refine ⟨fun h0 => absurd h0 h, fun _ => ⟨rfl, ?_, rfl, ?_, rfl⟩⟩
    · have : 0 < r.data.data.size := by omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem this, Option.getD_some]
    · simp [Slice.dropN]

/-- Go `r.ReadRune()` of a `strings.Reader`. -/
def strReaderReadRune (r : StrReader) : GoM (Int32 × Int64 × Option Err × StrReader) :=
  if r.data.size = 0 then pure (0, 0, Io.eof, { r with prevRune := -1 })
  else
    let d := GoString.decodeAt r.data.data 0
    pure (d.1, Int64.ofNat d.2, none, { r with data := r.data.dropN d.2, back := r.back ++ r.data.data.extract 0 d.2, prevRune := Int64.ofNat r.back.size + r.past })

theorem strReaderReadRune_result (r : StrReader) :
    ⦃ True ⦄ strReaderReadRune r
    ⦃ fun (c, n, e, r') => (r.data.size = 0 → e = Io.eof ∧ n.toInt = 0 ∧ r'.data = r.data ∧ r'.size = r.size ∧ c = 0 ∧ r'.prevRune = -1) ∧
        (0 < r.data.size → e = none ∧ 1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ n.toInt ≤ r.data.size ∧
          r'.data.size = r.data.size - n.toInt ∧ r'.size = r.size ∧
          r'.data.data = r.data.data.extract (GoString.decodeAt r.data.data 0).2 r.data.size ∧
          c = (GoString.decodeAt r.data.data 0).1 ∧ n = Int64.ofNat (GoString.decodeAt r.data.data 0).2 ∧
          r'.prevRune = Int64.ofNat r.back.size + r.past) ⦄ := by
  vcgen [strReaderReadRune]
  · rename_i h
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h' => by omega⟩
  · rename_i h
    have hw := GoString.decodeAt_width r.data.data 0 (by omega)
    have hn : (Int64.ofNat (GoString.decodeAt r.data.data 0).2).toInt = ((GoString.decodeAt r.data.data 0).2 : Int) :=
      toInt_ofNat_lt _ (by omega)
    refine ⟨fun h0 => absurd h0 h, fun _ => ⟨rfl, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl⟩⟩
    all_goals first
      | (rw [hn]; omega; done)
      | (simp [Slice.dropN]; done)
      | (rw [hn]; simp [Slice.dropN]; omega; done)
      | (rw [hn]; simp [Slice.dropN]; exact Int.ofNat_sub (by omega); done)
      | (rw [hn]; simp [Slice.dropN, Nat.cast_sub hw.2.2]; done)

/-- Keep the automatic rule small for loops. The full result above also
identifies the rune, width and cursor used by UnreadRune. -/
@[spec] theorem strReaderReadRune_spec (r : StrReader) :
    ⦃ True ⦄ strReaderReadRune r
    ⦃ fun (_, n, e, r') => (r.data.size = 0 → e = Io.eof ∧ n.toInt = 0 ∧ r'.data = r.data ∧ r'.size = r.size) ∧
        (0 < r.data.size → e = none ∧ 1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ n.toInt ≤ r.data.size ∧
          r'.data.size = r.data.size - n.toInt ∧ r'.size = r.size ∧
          r'.data.data = r.data.data.extract (GoString.decodeAt r.data.data 0).2 r.data.size) ⦄ := by
  refine triple_of fun h => ?_
  obtain ⟨⟨c,n,e,r'⟩, hr, he, hs⟩ := GoM.ok_of_triple (strReaderReadRune_result r) h
  refine ⟨(c,n,e,r'), hr, fun h0 => ?_, fun hp => ?_⟩
  · obtain ⟨a,b,d,f,_⟩ := he h0
    exact ⟨a,b,d,f⟩
  · obtain ⟨a,b,d,f,g,i,j,_⟩ := hs hp
    exact ⟨a,b,d,f,g,i,j⟩

/-- Go `r.Len()` of a `strings.Reader`: the unread bytes. -/
def strReaderLen (r : StrReader) : Int64 := r.data.len

@[simp, go_simp] theorem strReaderLen_toInt (r : StrReader) : (strReaderLen r).toInt = r.data.size :=
  Slice.toInt_len r.data

/-- Go `r.Size()` of a `strings.Reader`: the size of the whole text. -/
def strReaderSize (r : StrReader) : Int64 := r.size

@[simp, go_simp] theorem strReaderSize_eq (r : StrReader) : strReaderSize r = r.size := rfl

/-- `io.ReadAll(strings.NewReader(s))`: all the unread bytes of a reader that nothing else has. -/
def strReaderReadAllFresh (p : Option StrReader) : GoM (Slice UInt8 × Option Err) := do
  let r ← Ptr.get p
  return (r.data, none)

@[spec] theorem strReaderReadAllFresh_spec (p : Option StrReader) :
    ⦃ p ≠ none ⦄ strReaderReadAllFresh p ⦃ fun (d, e) => (∃ r, p = some r ∧ d = r.data) ∧ e = none ⦄ := by
  cases p with
  | none => vcgen [strReaderReadAllFresh, Ptr.get]; contradiction
  | some r => vcgen [strReaderReadAllFresh, Ptr.get]; exact ⟨_, rfl, rfl⟩

/-- Go `io.ReadAll(r)` of a `*strings.Reader`: all the unread bytes, and the new reader. -/
def strReaderReadAll (r : StrReader) : GoM (Slice UInt8 × Option Err × StrReader) :=
  if r.data.size = 0 then pure (r.data, none, r)
  else pure (r.data, none, { r with data := default, back := r.back ++ r.data.data, prevRune := -1 })

@[spec] theorem strReaderReadAll_spec (r : StrReader) :
    ⦃ True ⦄ strReaderReadAll r
    ⦃ fun (d, e, r') => d = r.data ∧ e = none ∧ r'.data.size = 0 ∧ r'.size = r.size ⦄ := by
  vcgen [strReaderReadAll]
  all_goals simp_all

/-- The reading position of a reader: Go's `r.i`. -/
def strReaderPos (r : StrReader) : Int64 := Int64.ofNat r.back.size + r.past

/-- The text of an error of a `strings.Reader` or a `bytes.Reader`: `strings.Reader.` or
`bytes.Reader.`, then `msg`, then `string` or `slice` if `what` is true. -/
def strReaderErr (r : StrReader) (msg : String) (what : Bool) : Option Err :=
  errorsNew (GoString.ofString ((if r.isBytes then "bytes.Reader." else "strings.Reader.") ++ msg ++
    (if what then (if r.isBytes then "slice" else "string") else "")))

/-- At EOF an ordinary Read leaves the last ReadRune eligible for UnreadRune. -/
theorem strReaderRead_eof (r : StrReader) (p : Slice UInt8) (h : r.data.size = 0) :
    strReaderRead r p = .ok (0, Io.eof, r, p) := by
  simp only [strReaderRead, h, ite_true]
  rfl

/-- Go `r.UnreadByte()` of a `strings.Reader`: at position 0 an error (a new one each call);
otherwise the position goes back one byte, and `prevRune` becomes -1. -/
def strReaderUnreadByte (r : StrReader) : GoM (Option Err × StrReader) :=
  if strReaderPos r ≤ 0 then pure (strReaderErr r "UnreadByte: at beginning of " true, r)
  else if 0 < r.past then pure (none, { r with past := r.past - 1, prevRune := -1 })
  else if h : r.back.size = 0 then pure (none, { r with prevRune := -1 })
  else if hs : r.data.size + 1 < 2 ^ 63 then
    pure (none, { r with data := ⟨#[r.back[r.back.size - 1]] ++ r.data.data, by simp only [Slice.size] at hs; simp; omega⟩, back := r.back.pop, prevRune := -1 })
  else pure (none, { r with prevRune := -1 })

@[spec] theorem strReaderUnreadByte_spec (r : StrReader) :
    ⦃ True ⦄ strReaderUnreadByte r
    ⦃ fun (_, r') => r'.size = r.size ∧ r.data.size ≤ r'.data.size ∧ r'.data.size ≤ r.data.size + 1 ⦄ := by
  vcgen [strReaderUnreadByte]
  all_goals first
    | (simp_all; done)
    | (simp_all [Slice.size]; omega)

/-- Go `r.UnreadRune()` of a `strings.Reader`: at position 0, or if the last operation was not
a `ReadRune`, an error (a new one each call) that changes nothing; otherwise the position goes
back to where that `ReadRune` started, and `prevRune` becomes -1. -/
def strReaderUnreadRune (r : StrReader) : GoM (Option Err × StrReader) :=
  if strReaderPos r ≤ 0 then pure (strReaderErr r "UnreadRune: at beginning of " true, r)
  else if r.prevRune < 0 then pure (strReaderErr r "UnreadRune: previous operation was not ReadRune" false, r)
  else
    let k := r.prevRune.toInt.toNat
    if hk : r.past = 0 ∧ k ≤ r.back.size ∧ r.data.size + (r.back.size - k) < 2 ^ 63 then
      pure (none, { r with data := ⟨r.back.extract k r.back.size ++ r.data.data, by simp only [Slice.size] at hk; simp; omega⟩, back := r.back.extract 0 k, prevRune := -1 })
    else pure (none, { r with prevRune := -1 })

@[spec] theorem strReaderUnreadRune_spec (r : StrReader) :
    ⦃ True ⦄ strReaderUnreadRune r ⦃ fun (_, r') => r'.size = r.size ∧ r.data.size ≤ r'.data.size ⦄ := by
  vcgen [strReaderUnreadRune]
  all_goals first
    | (simp_all; done)
    | (simp_all [Slice.size]; omega)

theorem strReaderUnreadByte_result (r : StrReader) :
    ⦃ True ⦄ strReaderUnreadByte r
    ⦃ fun (e, r') => if strReaderPos r ≤ 0 then
        e = strReaderErr r "UnreadByte: at beginning of " true ∧ r' = r
      else e = none ∧ r'.prevRune = -1 ⦄ := by
  unfold strReaderUnreadByte
  split <;> (repeat' split) <;> apply triple_pure <;> simp_all

theorem strReaderUnreadRune_result (r : StrReader) :
    ⦃ True ⦄ strReaderUnreadRune r
    ⦃ fun (e, r') => if strReaderPos r ≤ 0 then
        e = strReaderErr r "UnreadRune: at beginning of " true ∧ r' = r
      else if r.prevRune < 0 then
        e = strReaderErr r "UnreadRune: previous operation was not ReadRune" false ∧ r' = r
      else e = none ∧ r'.prevRune = -1 ⦄ := by
  simp only [strReaderUnreadRune]
  split <;> (repeat' split) <;> apply triple_pure <;> simp_all

/-- The reader at position `abs` (not negative): `back` and `data` split the text there, and a
position past the end leaves no unread bytes. -/
def strReaderAt (r : StrReader) (abs : Int64) : StrReader :=
  let full := r.back ++ r.data.data
  let n := abs.toInt.toNat
  if h : n ≤ full.size ∧ full.size - n < 2 ^ 63 then
    { r with back := full.extract 0 n, data := ⟨full.extract n full.size, by simp; omega⟩, past := 0 }
  else { r with back := full, data := default, past := abs - Int64.ofNat full.size }

/-- Go `r.Seek(offset, whence)` of a `strings.Reader`: the new position from the start, the
current position or the end (with Go's `int64` arithmetic), or an error for another `whence`
or a negative position. `prevRune` becomes -1 in each case. -/
def strReaderSeek (r : StrReader) (offset : Int64) (whence : Int64) : GoM (Int64 × Option Err × StrReader) :=
  let r := { r with prevRune := -1 }
  let abs? : Option Int64 :=
    if whence = 0 then some offset
    else if whence = 1 then some (strReaderPos r + offset)
    else if whence = 2 then some (r.size + offset)
    else none
  match abs? with
  | none => pure (0, strReaderErr r "Seek: invalid whence" false, r)
  | some abs =>
    if abs < 0 then pure (0, strReaderErr r "Seek: negative position" false, r)
    else pure (abs, none, strReaderAt r abs)

@[spec] theorem strReaderSeek_spec (r : StrReader) (offset whence : Int64) :
    ⦃ True ⦄ strReaderSeek r offset whence ⦃ fun (_, _, r') => r'.size = r.size ⦄ := by
  vcgen [strReaderSeek]
  all_goals first
    | rfl
    | (simp only [strReaderAt]; split <;> rfl)
    | (split <;> first | rfl | (split <;> first | rfl | (simp only [strReaderAt]; split <;> rfl)))

/-- Seek clears the previous rune even on failure. A failed Seek preserves
the cursor, whereas a successful Seek splits the original text at the new position. -/
theorem strReaderSeek_result (r : StrReader) (offset whence : Int64) :
    let cleared := { r with prevRune := -1 }
    let pos := if whence = 0 then offset else if whence = 1 then strReaderPos r + offset else r.size + offset
    strReaderSeek r offset whence = .ok (
      if whence ≠ 0 ∧ whence ≠ 1 ∧ whence ≠ 2 then
        (0, strReaderErr r "Seek: invalid whence" false, cleared)
      else if pos < 0 then (0, strReaderErr r "Seek: negative position" false, cleared)
      else (pos, none, strReaderAt cleared pos)) := by
  simp only [strReaderSeek, strReaderPos, strReaderErr]
  by_cases h0 : whence = 0
  · simp [h0]; split <;> rfl
  by_cases h1 : whence = 1
  · simp [h1]; split <;> rfl
  by_cases h2 : whence = 2
  · simp [h2]; split <;> rfl
  simp [h0, h1, h2]; rfl

/-- Go `r.ReadAt(p, off)` of a `strings.Reader`: the bytes of the text from `off` into `p`; the
reader does not change (not even `prevRune`). A negative `off` is an error (a new one each
call); an `off` at or past the end gives `io.EOF`, and so does a read of fewer bytes than
`len(p)`. The results are the count, the error, the reader and the new `p`. -/
def strReaderReadAt (r : StrReader) (p : Slice UInt8) (off : Int64) :
    GoM (Int64 × Option Err × StrReader × Slice UInt8) :=
  if off < 0 then pure (0, strReaderErr r "ReadAt: negative offset" false, r, p)
  else
    let full := r.back ++ r.data.data
    let o := off.toInt.toNat
    if h : o < full.size ∧ full.size - o < 2 ^ 63 then
      let src : Slice UInt8 := ⟨full.extract o full.size, by simp; omega⟩
      let n := min p.size src.size
      pure (Int64.ofNat n, (if n < p.size then Io.eof else none), r, p.overwrite src n)
    else pure (0, Io.eof, r, p)

@[spec] theorem strReaderReadAt_spec (r : StrReader) (p : Slice UInt8) (off : Int64) :
    ⦃ True ⦄ strReaderReadAt r p off
    ⦃ fun (n, _, r', p') => 0 ≤ n.toInt ∧ n.toInt ≤ p.size ∧ r' = r ∧ p'.size = p.size ⦄ := by
  have hs := p.size_lt
  have key : ∀ src : Slice UInt8, 0 ≤ (Int64.ofNat (min p.data.size src.data.size)).toInt ∧
      (Int64.ofNat (min p.data.size src.data.size)).toInt ≤ p.data.size ∧
      (p.overwrite src (min p.data.size src.data.size)).data.size = p.data.size := by
    intro src
    have hm : (Int64.ofNat (min p.data.size src.data.size)).toInt = ((min p.data.size src.data.size : Nat) : Int) :=
      toInt_ofNat_lt _ (by omega)
    rw [hm]
    exact ⟨by omega, by omega, Slice.overwrite_size p src _⟩
  vcgen [strReaderReadAt]
  all_goals first
    | (simp; done)
    | exact key _

theorem strReaderReadAt_negative (r : StrReader) (p : Slice UInt8) (off : Int64) (h : off < 0) :
    strReaderReadAt r p off = .ok (0, strReaderErr r "ReadAt: negative offset" false, r, p) := by
  simp only [strReaderReadAt, h, ite_true]
  rfl

/-- Even a zero-length ReadAt at the end returns EOF. -/
theorem strReaderReadAt_eof (r : StrReader) (p : Slice UInt8) (off : Int64)
    (h : ¬ off < 0) (he : (r.back ++ r.data.data).size ≤ off.toInt.toNat) :
    strReaderReadAt r p off = .ok (0, Io.eof, r, p) := by
  simp only [strReaderReadAt, h, ite_false, Nat.not_lt.mpr he, false_and, dite_false]
  rfl

/-- Go `r.WriteTo(w)` of a `strings.Reader` (as `b.WriteTo(w)` of a buffer, issue #210): one
write of the unread bytes, if there are any, to an opaque writer, so each call has a new tick
and the model does not know the count `m` or the error. The reader moves `m` bytes on, and
`prevRune` becomes -1; the error is the writer's, `io.ErrShortWrite` if `m` is not all the
bytes, or none. -/
def strReaderWriteTo (r : StrReader) (w : Writer) : GoIO (Int64 × Option Err × StrReader) := do
  let r := { r with prevRune := -1 }
  if r.data.size = 0 then return (0, none, r)
  let k ← World.fresh
  let m := min (writerCount k w r.data.size) r.data.size
  let r' := { r with data := r.data.dropN m, back := r.back ++ r.data.data.extract 0 m }
  match writerError k w with
  | some e => return (Int64.ofNat m, some e, r')
  | none => if m = r.data.size then return (Int64.ofNat m, none, r') else return (Int64.ofNat m, Io.errShortWrite, r')

@[spec] theorem strReaderWriteTo_spec (r : StrReader) (w : Writer) :
    ⦃ fun _ => True ⦄ strReaderWriteTo r w
    ⦃ fun (n, e, r') _ => 0 ≤ n.toInt ∧ n.toInt ≤ r.data.size ∧ n.toInt + r'.data.size = r.data.size ∧
        r'.size = r.size ∧ (e = none → r'.data.size = 0) ⦄ := by
  have hs := r.data.size_lt
  vcgen [strReaderWriteTo, World.fresh]
  all_goals try generalize writerCount _ w _ = c at *
  all_goals first
    | (simp_all; done)
    | (have hm : (Int64.ofNat (min c r.data.data.size)).toInt = ((min c r.data.data.size : Nat) : Int) :=
         toInt_ofNat_lt _ (by omega)
       simp [hm, Slice.dropN, Io.errShortWrite]
       first
         | (simp_all; done)
         | exact ⟨Nat.min_le_right _ _, by rw [← Int.natCast_add, Nat.add_sub_cancel' (Nat.min_le_right _ _)]⟩)

/-- An exhausted reader never calls the writer and consumes no input tick. -/
theorem strReaderWriteTo_empty (r : StrReader) (w : Writer) (world : World) (h : r.data.size = 0) :
    (strReaderWriteTo r w).run world = .ok ((0, none, { r with prevRune := -1 }), world) := by
  simp only [strReaderWriteTo, h, ite_true]
  rfl

/-- Go `r.Reset(s)` of a `strings.Reader` (or `r.Reset(b)` of a `bytes.Reader`): a new reader of
`d`, of the same kind. -/
def strReaderReset (r : StrReader) (d : Slice UInt8) : GoM StrReader :=
  pure { data := d, size := d.len, isBytes := r.isBytes }

@[spec] theorem strReaderReset_spec (r : StrReader) (d : Slice UInt8) :
    ⦃ True ⦄ strReaderReset r d ⦃ fun r' => r'.data = d ∧ r'.size.toInt = (d.size : Int) ∧
      r' = { data := d, size := d.len, isBytes := r.isBytes } ⦄ := by
  vcgen [strReaderReset]
  all_goals first
    | exact ⟨rfl, Slice.toInt_len d, rfl⟩
    | exact Slice.toInt_len d

/-- Both Go implementations check the offset before accessing the receiver.
A nil pointer has no isBytes field, so its error text needs the static type. -/
@[spec] def readerReadAtPtr (isBytes : Bool) (q : Option StrReader) (p : Slice UInt8) (off : Int64) :
    GoM (Int64 × Option Err × Option StrReader × Slice UInt8) := do
  match q with
  | none =>
    if off < 0 then
      return (0, strReaderErr { isBytes } "ReadAt: negative offset" false, none, p)
    throw (.panic "invalid memory address or nil pointer dereference")
  | some b =>
    let r ← strReaderReadAt b p off
    return (r.1, r.2.1, some r.2.2.1, r.2.2.2)

@[spec] def strReaderReadAtP (q : Option StrReader) (p : Slice UInt8) (off : Int64) :
    GoM (Int64 × Option Err × Option StrReader × Slice UInt8) :=
  readerReadAtPtr false q p off

@[spec] def bytesReaderReadAtP (q : Option StrReader) (p : Slice UInt8) (off : Int64) :
    GoM (Int64 × Option Err × Option StrReader × Slice UInt8) :=
  readerReadAtPtr true q p off

@[go_simp] theorem readerReadAtPtr_nil_negative (isBytes : Bool) (p : Slice UInt8) (off : Int64)
    (h : off < 0) :
    readerReadAtPtr isBytes none p off =
      .ok (0, strReaderErr { isBytes } "ReadAt: negative offset" false, none, p) := by
  simp [readerReadAtPtr, h]
  rfl

@[go_simp] theorem readerReadAtPtr_nil_nonnegative (isBytes : Bool) (p : Slice UInt8) (off : Int64)
    (h : ¬ off < 0) :
    readerReadAtPtr isBytes none p off =
      .error (.panic "invalid memory address or nil pointer dereference") := by
  simp [readerReadAtPtr, h]
  rfl

@[spec] def strReaderWriteToP (p : Option StrReader) (w : Writer) : GoIO (Int64 × Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderWriteTo b w
  return (r.1, r.2.1, some r.2.2)

@[spec] def strReaderResetP (p : Option StrReader) (d : Slice UInt8) : GoM (Option StrReader) := do
  let b ← Ptr.get p
  return some (← strReaderReset b d)

@[spec] def strReaderUnreadByteP (p : Option StrReader) : GoM (Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderUnreadByte b
  return (r.1, some r.2)

@[spec] def strReaderUnreadRuneP (p : Option StrReader) : GoM (Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderUnreadRune b
  return (r.1, some r.2)

@[spec] def strReaderSeekP (p : Option StrReader) (offset whence : Int64) :
    GoM (Int64 × Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderSeek b offset whence
  return (r.1, r.2.1, some r.2.2)

@[spec] def strReaderReadP (p : Option StrReader) (q : Slice UInt8) :
    GoM (Int64 × Option Err × Option StrReader × Slice UInt8) := do
  let b ← Ptr.get p
  let r ← strReaderRead b q
  return (r.1, r.2.1, some r.2.2.1, r.2.2.2)

@[spec] def strReaderReadByteP (p : Option StrReader) : GoM (UInt8 × Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderReadByte b
  return (r.1, r.2.1, some r.2.2)

@[spec] def strReaderReadRuneP (p : Option StrReader) : GoM (Int32 × Int64 × Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderReadRune b
  return (r.1, r.2.1, r.2.2.1, some r.2.2.2)

@[spec] def strReaderReadAllP (p : Option StrReader) : GoM (Slice UInt8 × Option Err × Option StrReader) := do
  let b ← Ptr.get p
  let r ← strReaderReadAll b
  return (r.1, r.2.1, some r.2.2)

end Std

end Go2Lean
