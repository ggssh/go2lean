/- Direct calls to the bufio split functions. The translator treats the
returned token as a view of data, like the results of bytes.Cut. Contracts
describe token bytes. Slice represents nil and empty tokens identically. -/
import Go2Lean.Bytes
import Go2Lean.Errors
import Go2Lean.State

open Std.WP

namespace Go2Lean.Std

/-- A successful split consumes at most the available input. -/
@[go_simp] def splitResult (data : Slice UInt8) (r : Int64 × Slice UInt8 × Option Err) : Prop :=
  (0 ≤ r.1.toInt ∧ r.1.toInt ≤ (data.size : Int)) ∧ r.2.2 = none

/-- Go slices data[:1] unless the buffer is empty at EOF. On empty input
before EOF the operation depends on capacity, which Slice does not track.
[Go 1.24.11, src/bufio/scan.go:294–299](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L294-L299).
Status: assumption (nonempty input or EOF). -/
def bufioScanBytes (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  if data.size = 0 then
    if eof then pure (0, default, none) else throw (.panic "slice bounds out of range")
  else pure (1, Slice.ofList (data.data.toList.take 1) (by
    have := List.length_take_le 1 data.data.toList
    omega), none)

@[spec] theorem bufioScanBytes_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ data.size ≠ 0 ∨ eof = true ⦄ bufioScanBytes data eof
    ⦃ fun r => splitResult data r ∧ (r.1.toInt = if data.size = 0 then 0 else 1) ∧
        r.2.1.data.toList = data.data.toList.take 1 ⦄ := by
  vcgen [bufioScanBytes]
  all_goals simp_all [splitResult, Slice.ofList] <;> try omega
  have h : data.data.size ≠ 0 := by simpa using ‹¬ data.data = #[]›
  unfold Slice.size
  omega

/-- Drop exactly one trailing CR, including on a final unterminated line. -/
def lineToken (data : Slice UInt8) (n : Nat) : Slice UInt8 :=
  let line := data.data.toList.take n
  let token := if line.getLast? == some 13 then line.dropLast else line
  Slice.ofList token (by
    have h : line.length < 2 ^ 63 := by
      simp only [line, List.length_take, Array.length_toList]
      have := data.size_lt
      omega
    unfold token
    split <;> simp [List.length_dropLast] <;> omega)

/-- Byte count and token of the first complete line. At EOF even a final
unterminated line loses one trailing CR. -/
def lineSplit (l : List UInt8) (eof : Bool) : Nat × List UInt8 :=
  let i := l.idxOf 10
  let token := fun line : List UInt8 => if line.getLast? == some 13 then line.dropLast else line
  if i < l.length then (i + 1, token (l.take i))
  else if eof then (l.length, token l)
  else (0, [])

/-- Go bufio.ScanLines consumes the LF, but keeps it out of the token.
[Go 1.24.11, src/bufio/scan.go:342–369](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L342-L369).
Status: exact. -/
def bufioScanLines (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  let i := data.data.toList.idxOf 10
  if i < data.size then pure (Int64.ofNat (i + 1), lineToken data i, none)
  else if eof then pure (data.len, lineToken data data.size, none)
  else pure (0, default, none)

@[spec] theorem bufioScanLines_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ True ⦄ bufioScanLines data eof ⦃ fun r => splitResult data r ∧
        r.1.toInt = ((lineSplit data.data.toList eof).1 : Int) ∧
        r.2.1.data.toList = (lineSplit data.data.toList eof).2 ⦄ := by
  have hs : data.size < 2 ^ 63 := data.size_lt
  vcgen [bufioScanLines]
  all_goals simp_all only [splitResult, lineSplit, lineToken, Slice.ofList, Slice.size,
    Array.length_toList, List.toList_toArray, Slice.toInt_len, Int64.toInt_zero, and_true, ↓reduceIte]
  all_goals try rw [List.take_of_length_le (by simp)]
  all_goals try rfl
  all_goals try omega
  all_goals rw [Int64.toInt_ofNat', Int64.size, Int.bmod_eq_of_le (by omega) (by omega)] <;> omega

/-- A nonempty prefix that can still become a valid UTF-8 rune. Check the
second byte before waiting, including the surrogate and scalar limits. -/
def incompleteRune (b : Array UInt8) : Bool :=
  let x := b.getD 0 0
  let y := b.getD 1 0
  let z := b.getD 2 0
  let lo := if x == 0xe0 then 0xa0 else if x == 0xf0 then 0x90 else 0x80
  let hi := if x == 0xed then 0x9f else if x == 0xf4 then 0x8f else 0xbf
  0xc2 ≤ x && x ≤ 0xf4 &&
    (b.size == 1 || (0xe0 ≤ x && lo ≤ y && y ≤ hi &&
      (b.size == 2 || (0xf0 ≤ x && b.size == 3 && 0x80 ≤ z && z ≤ 0xbf))))

/-- The first encoding and its input width on nonempty data or at EOF. Incomplete input
before EOF waits. A malformed byte consumes one byte but emits three. -/
def runeSplit (b : Array UInt8) (eof : Bool) : Nat × List UInt8 :=
  if b.size = 0 then (0, [])
  else if !eof && incompleteRune b then (0, [])
  else
    let w := (GoString.decodeAt b 0).2
    if w = 1 ∧ 0x80 ≤ b.getD 0 0 then (1, [0xef, 0xbf, 0xbd])
    else (w, b.toList.take w)

/-- ScanRunes emits U+FFFD for a bad byte, consuming just that byte.
[Go 1.24.11, src/bufio/scan.go:309–339](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L309-L339).
Status: exact. Empty input before EOF panics at data[0]. -/
def bufioScanRunes (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  if data.size = 0 then
    if eof then pure (0, default, none) else throw (.panic "index out of range")
  else if !eof && incompleteRune data.data then pure (0, default, none)
  else
    let w := (GoString.decodeAt data.data 0).2
    if w = 1 ∧ 0x80 ≤ data.data.getD 0 0 then
      pure (1, Slice.ofList [0xef, 0xbf, 0xbd], none)
    else pure (Int64.ofNat w, Slice.ofList (data.data.toList.take w) (by
      have := data.size_lt
      simp only [List.length_take, Array.length_toList]
      omega), none)

/-- Unlike ScanBytes, the index operation fails even with spare capacity. -/
theorem bufioScanRunes_empty_before_eof (data : Slice UInt8) (h : data.size = 0) :
    bufioScanRunes data false = throw (.panic "index out of range") := by
  simp only [bufioScanRunes, h, ↓reduceIte, Bool.false_eq_true]

@[spec] theorem bufioScanRunes_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ data.size ≠ 0 ∨ eof = true ⦄ bufioScanRunes data eof
    ⦃ fun r => splitResult data r ∧ r.1.toInt ≤ 4 ∧
        r.1.toInt = ((runeSplit data.data eof).1 : Int) ∧
        r.2.1.data.toList = (runeSplit data.data eof).2 ⦄ := by
  have size_eq : data.size = data.data.size := rfl
  have width (h : data.size ≠ 0) := GoString.decodeAt_width data.data 0 (by omega)
  vcgen [bufioScanRunes]
  all_goals simp_all only [splitResult, runeSplit, Slice.size, Slice.ofList, List.toList_toArray,
    Int64.toInt_zero, Int64.toInt_one, and_true, ↓reduceIte, not_false_eq_true, true_implies,
    not_true_eq_false, false_or, Bool.false_eq_true]
  all_goals try rfl
  all_goals try omega
  all_goals rw [Int64.toInt_ofNat', Int64.size, Int.bmod_eq_of_le (by omega) (by omega)] <;> omega

/-- The word length and advance relative to the first non-space byte.
A whitespace encoding cannot start inside a multibyte UTF-8 rune. -/
def wordBoundary (offset : Nat) : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: bs =>
    match Strings.spaceEncs.find? (·.isPrefixOf (b :: bs)) with
    | some e => some (offset, offset + e.length)
    | none => wordBoundary (offset + 1) bs

theorem wordBoundary_bounds (offset : Nat) (l : List UInt8) (n a : Nat)
    (h : wordBoundary offset l = some (n, a)) : n < a ∧ a ≤ offset + l.length := by
  induction l generalizing offset with
  | nil => simp [wordBoundary] at h
  | cons b bs ih =>
    rw [wordBoundary] at h
    split at h
    · rename_i e he
      have hp := List.find?_some he
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
      have := Strings.one_le_length_of_space e (List.mem_of_find?_eq_some he)
      have hl := congrArg List.length ht
      simp at h hl ⊢
      omega
    · have := ih (offset + 1) h
      simp only [List.length_cons]
      omega

/-- A partial word before EOF stays in the input. Only the leading
whitespace is consumed in that case. -/
def wordSplit (l : List UInt8) (eof : Bool) : Nat × List UInt8 :=
  let rest := Strings.trimLeftAux l.length l
  let start := l.length - rest.length
  match wordBoundary 0 rest with
  | some (n, a) => (start + a, rest.take n)
  | none => if eof then (l.length, rest) else (start, [])

theorem wordSplit_bounds (l : List UInt8) (eof : Bool) :
    (wordSplit l eof).2.length ≤ (wordSplit l eof).1 ∧ (wordSplit l eof).1 ≤ l.length := by
  obtain ⟨pre, _, hp⟩ := Strings.trimLeftAux_spec l.length l
  have hl := congrArg List.length hp
  rw [List.length_append] at hl
  simp only [wordSplit]
  split
  · rename_i n a h
    have := wordBoundary_bounds 0 _ n a h
    simp only [List.length_take]
    omega
  · split <;> simp <;> omega

/-- ScanWords skips leading spaces and consumes one delimiter after a word.
[Go 1.24.11, src/bufio/scan.go:374–424](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L374-L424).
Status: exact. -/
def bufioScanWords (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  let pair := wordSplit data.data.toList eof
  pure (Int64.ofNat pair.1, Slice.ofList pair.2 (by
    have := wordSplit_bounds data.data.toList eof
    have := data.size_lt
    unfold pair
    simp only [Array.length_toList] at *
    omega), none)

@[spec] theorem bufioScanWords_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ True ⦄ bufioScanWords data eof
    ⦃ fun r => splitResult data r ∧ (r.2.1.size : Int) ≤ r.1.toInt ∧
        r.1.toInt = ((wordSplit data.data.toList eof).1 : Int) ∧
        r.2.1.data.toList = (wordSplit data.data.toList eof).2 ⦄ := by
  have h := wordSplit_bounds data.data.toList eof
  rw [Array.length_toList] at h
  have hs := data.size_lt
  have ha : (Int64.ofNat (wordSplit data.data.toList eof).1).toInt =
      ((wordSplit data.data.toList eof).1 : Int) := by
    rw [Int64.toInt_ofNat', Int64.size, Int.bmod_eq_of_le (by omega) (by omega)]
  vcgen [bufioScanWords]
  all_goals simp_all [splitResult, Slice.size, Slice.ofList] <;> omega

end Go2Lean.Std
