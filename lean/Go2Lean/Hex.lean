/-
Models of `encoding/hex` (issue #248): `EncodeToString`, `DecodeString`,
`Encode`, `Decode`, `EncodedLen` and `DecodedLen`.

`Hex.encodeList` gives two lower case digits for each byte, and
`Hex.decodeList` reads pairs of digits (upper or lower case) as Go's
`Decode` does: it stops at the first byte that is not a digit
(`InvalidByteError`), and a last digit with no pair is `ErrLength`, after
the pairs. The bytes before the error are the result.
-/
import Go2Lean.Errors
import Go2Lean.Funcs

set_option linter.unusedVariables false

open Std.WP

namespace Go2Lean

namespace Hex

/-- The digit of a value from 0 to 15, in lower case. -/
def digit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

/-- The value of a hex digit, in either case. -/
def value (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- The text of the bytes: two digits for each. -/
def encodeList : List UInt8 → List UInt8
  | [] => []
  | b :: rest => digit (b >>> 4) :: digit (b &&& 15) :: encodeList rest

/-- Why a decode stops. -/
inductive Stop where
  | length
  | invalid (c : UInt8)
  deriving Inhabited, Repr, DecidableEq

/-- The bytes of the pairs of digits, and why it stops, if it does. -/
def decodeList : List UInt8 → List UInt8 × Option Stop
  | [] => ([], none)
  | [p] => ([], some (if (value p).isSome then .length else .invalid p))
  | p :: q :: rest =>
    match value p, value q with
    | some a, some b => let r := decodeList rest; (((a <<< 4) ||| b) :: r.1, r.2)
    | none, _ => ([], some (.invalid p))
    | some _, none => ([], some (.invalid q))

@[simp, go_simp] theorem length_encodeList (l : List UInt8) : (encodeList l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b rest ih => simp [encodeList, ih]; omega

theorem length_decodeList (l : List UInt8) : 2 * (decodeList l).1.length ≤ l.length := by
  induction l using decodeList.induct <;> simp_all [decodeList] <;> omega

/-- Find the first non-hexadecimal byte, even at an odd trailing position.
Only an all-digit input can produce the length error. -/
def firstError (src : List UInt8) : Option Stop :=
  match src.find? (fun c => (value c).isNone) with
  | some c => some (.invalid c)
  | none => if src.length % 2 = 0 then none else some .length

/-- Exactly the complete pairs of the maximal run of digits are written.
In particular the error byte need not start a new pair. -/
def written (src : List UInt8) : Nat :=
  (src.takeWhile (fun c => (value c).isSome)).length / 2

theorem decodeList_result (src : List UInt8) :
    (decodeList src).1.length = written src ∧ (decodeList src).2 = firstError src := by
  have parity (n : Nat) : (n + 1 + 1) % 2 = n % 2 := by omega
  induction src using decodeList.induct <;>
    simp_all [decodeList, firstError, written, List.find?, List.takeWhile]
  · rename_i p
    cases value p <;> simp
  · omega

/-- Each byte of the text is a lower case digit. -/
theorem digit_isDigit (n : UInt8) : (48 ≤ digit n ∧ digit n ≤ 57) ∨ (97 ≤ digit n ∧ digit n ≤ 102) ∨ n ≥ 16 := by
  revert n; decide

theorem value_digit_hi (b : UInt8) : value (digit (b >>> 4)) = some (b >>> 4) := by
  revert b; decide

theorem value_digit_lo (b : UInt8) : value (digit (b &&& 15)) = some (b &&& 15) := by
  revert b; decide

theorem join_digits (b : UInt8) : ((b >>> 4) <<< 4) ||| (b &&& 15) = b := by
  revert b; decide

/-- The text of the bytes decodes to the bytes. -/
@[simp, go_simp] theorem decodeList_encodeList (l : List UInt8) : decodeList (encodeList l) = (l, none) := by
  induction l with
  | nil => rfl
  | cons b rest ih => simp [encodeList, decodeList, value_digit_hi, value_digit_lo, join_digits, ih]

/-- The digits of a rune of `%#U`: `U+` and four or more upper case hex digits. -/
def upperDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 55 + n

/-- `encoding/hex: invalid byte: U+00`. -/
def invalidPrefix : List UInt8 := [101, 110, 99, 111, 100, 105, 110, 103, 47, 104, 101, 120, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 98, 121, 116, 101, 58, 32, 85, 43, 48, 48]

/-- The text of `InvalidByteError(c)`: `encoding/hex: invalid byte: %#U` of
the rune `c`, which is `U+00XX` and then the rune in quotes if
`strconv.IsPrint` is true for it (for a rune below 256: from ' ' to '~', and
from U+00A1 to U+00FF but U+00AD). Status: exact on bytes.
[Go 1.24.11, encoding/hex/hex.go:69–74](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L69-L74) -/
def invalidText (c : UInt8) : List UInt8 :=
  invalidPrefix ++ [upperDigit (c >>> 4), upperDigit (c &&& 15)] ++
    (if (32 ≤ c ∧ c ≤ 126) then [32, 39, c, 39]
     else if (161 ≤ c ∧ c ≠ 173) then [32, 39, (192 : UInt8) ||| (c >>> 6), (128 : UInt8) ||| (c &&& 63), 39]
     else [])

theorem length_invalidText (c : UInt8) : (invalidText c).length ≤ 40 := by
  unfold invalidText
  split <;> (try split) <;> simp [invalidPrefix]

/-- The error of a decode that stops. -/
def stopErr : Option Stop → Option Err
  | none => none
  | some .length => errorsSentinel "encoding/hex.ErrLength" (GoString.ofString "encoding/hex: odd length hex string")
  | some (.invalid c) => some (.val "encoding/hex.InvalidByteError" false [.uint8 c] []
      (GoString.ofList (invalidText c) (by have := length_invalidText c; omega)) none)

@[simp, go_simp] theorem stopErr_none : stopErr none = none := rfl

/-- The two outcomes with no invalid digit are distinguished by parity. -/
theorem decodeList_status (src : List UInt8) :
    (stopErr (decodeList src).2 = none ↔
      src.length % 2 = 0 ∧ ∀ c ∈ src, (value c).isSome) ∧
    (stopErr (decodeList src).2 = stopErr (some .length) ↔
      src.length % 2 = 1 ∧ ∀ c ∈ src, (value c).isSome) := by
  rw [(decodeList_result src).2]
  unfold firstError
  cases h : src.find? (fun c => (value c).isNone) with
  | none =>
    have hv : ∀ c ∈ src, (value c).isSome := by
      simpa [Option.isSome_iff_ne_none] using (List.find?_eq_none.mp h)
    have := show src.length % 2 = 0 ∨ src.length % 2 = 1 by omega
    rcases this with he | he <;> simp [he, stopErr, errorsSentinel] <;> exact hv
  | some c =>
    have hn := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    have hv : ¬ ∀ b ∈ src, (value b).isSome := by
      intro hall
      have := hall c hm
      simp_all
    simp [hv, stopErr, errorsSentinel]

end Hex

namespace Std

open Hex

/-- Go `hex.ErrLength`, a sentinel.
Status: exact sentinel and message.
[Go 1.24.11, encoding/hex/hex.go:64–67](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L64-L67) -/
@[go_simp] def hexErrLength : Option Err :=
  errorsSentinel "encoding/hex.ErrLength" (GoString.ofString "encoding/hex: odd length hex string")

/-- Go `hex.EncodeToString(src)`. A text of 2^63 bytes or more cannot be
represented. The model reports a panic on size overflow.
Status: exact for output length below 2^63.
[Go 1.24.11, encoding/hex/hex.go:126–130](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L126-L130) -/
def hexEncodeToString (src : Slice UInt8) : GoM GoString :=
  if h : 2 * src.size < 2 ^ 63 then pure ⟨(encodeList src.data.toList).toArray, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem hexEncodeToString_spec (src : Slice UInt8) :
    ⦃ 2 * src.size < 2 ^ 63 ⦄ hexEncodeToString src
    ⦃ fun r => r.size = 2 * src.size ∧ r.data.toList = encodeList src.data.toList ⦄ := by
  unfold hexEncodeToString
  split
  · vcgen <;> simp
  · vcgen; exfalso; simp_all

/-- Go `hex.DecodeString(s)`: the bytes of the pairs before the first error,
and the error.
Status: exact bytes and error, including partial results.
[Go 1.24.11, encoding/hex/hex.go:138–142](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L138-L142) -/
def hexDecodeString (s : GoString) : GoM (Slice UInt8 × Option Err) :=
  pure (⟨(decodeList s.data.toList).1.toArray, by
    have := length_decodeList s.data.toList
    have := s.size_lt
    simp only [List.size_toArray, Array.length_toList] at *
    omega⟩, stopErr (decodeList s.data.toList).2)

@[spec] theorem hexDecodeString_spec (s : GoString) :
    ⦃ True ⦄ hexDecodeString s
    ⦃ fun r => r.1.data.toList = (decodeList s.data.toList).1 ∧ r.2 = stopErr (decodeList s.data.toList).2 ∧
        2 * r.1.size ≤ s.size ⦄ := by
  have := length_decodeList s.data.toList
  vcgen [hexDecodeString] <;> simp_all

/-- Public string API: exact number of bytes before failure, first error,
and the success and odd-length tests without referring to the decoder. -/
theorem hexDecodeString_status (s : GoString) :
    ⦃ True ⦄ hexDecodeString s
    ⦃ fun r => r.1.size = written s.data.toList ∧
        r.2 = stopErr (firstError s.data.toList) ∧
        (r.2 = none ↔ s.size % 2 = 0 ∧ ∀ c ∈ s.data.toList, (value c).isSome) ∧
        (r.2 = hexErrLength ↔ s.size % 2 = 1 ∧ ∀ c ∈ s.data.toList, (value c).isSome) ⦄ := by
  have hr := decodeList_result s.data.toList
  have hs := decodeList_status s.data.toList
  simp only [Array.length_toList] at hs
  vcgen [hexDecodeString]
  all_goals first
    | simpa only [Slice.size, List.size_toArray] using hr.1
    | exact congrArg stopErr hr.2
    | exact hs.1
    | exact hs.2

/-- The public string functions are a left inverse when the text fits. -/
theorem hex_roundTrip (src : Slice UInt8) (h : 2 * src.size < 2 ^ 63) :
    (hexEncodeToString src >>= hexDecodeString) = pure (src, none) := by
  cases src
  simp [hexEncodeToString, h, hexDecodeString]

/-- Go `hex.EncodedLen(n)`: `n * 2`, which wraps as Go's `int` does.
Status: exact for signed 64-bit int, including overflow.
[Go 1.24.11, encoding/hex/hex.go:39](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L39) -/
def hexEncodedLen (n : GoInt) : GoM GoInt := pure (n * 2)

@[spec] theorem hexEncodedLen_spec (n : GoInt) :
    ⦃ True ⦄ hexEncodedLen n ⦃ fun r => r = n * 2 ⦄ := by
  vcgen [hexEncodedLen]

/-- Go `hex.DecodedLen(x)`: `x / 2`.
Status: exact for signed 64-bit int, truncating toward zero.
[Go 1.24.11, encoding/hex/hex.go:76–78](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L76-L78) -/
def hexDecodedLen (x : GoInt) : GoM GoInt := pure (x / 2)

@[spec] theorem hexDecodedLen_spec (x : GoInt) :
    ⦃ True ⦄ hexDecodedLen x ⦃ fun r => r = x / 2 ⦄ := by
  vcgen [hexDecodedLen]

/-- `dst` with its first bytes replaced by `l`, if `l` fits. -/
def overwrite (dst : Slice UInt8) (l : List UInt8) (h : l.length ≤ dst.size) : Slice UInt8 :=
  ⟨(l ++ dst.data.toList.drop l.length).toArray, by
    have := dst.size_lt
    simp only [List.size_toArray, List.length_append, List.length_drop, Array.length_toList]
    simp only [Slice.size] at h
    omega⟩

theorem overwrite_data (dst : Slice UInt8) (l : List UInt8) (h : l.length ≤ dst.size) :
    (overwrite dst l h).data.toList = l ++ dst.data.toList.drop l.length ∧ (overwrite dst l h).size = dst.size := by
  simp only [Slice.size] at h
  simp only [overwrite, Slice.size, List.size_toArray, List.length_append, List.length_drop,
    Array.length_toList, List.toList_toArray, true_and]
  omega

/-- Go `hex.Encode(dst, src)`: it writes the text of `src` at the start of
`dst`, and gives its length. It panics if `dst` is too short.
Status: exact count and destination for disjoint slices with enough space.
[Go 1.24.11, encoding/hex/hex.go:45–53](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L45-L53) -/
def hexEncode (dst src : Slice UInt8) : GoM (GoInt × Slice UInt8) :=
  if h : 2 * src.size ≤ dst.size then
    pure (Int64.ofNat (2 * src.size), overwrite dst (encodeList src.data.toList) (by simpa using h))
  else throw (.panic "index out of range")

@[spec] theorem hexEncode_spec (dst src : Slice UInt8) :
    ⦃ 2 * src.size ≤ dst.size ⦄ hexEncode dst src
    ⦃ fun r => r.1.toInt = ((2 * src.size : Nat) : Int) ∧ r.2.size = dst.size ∧
        r.2.data.toList = encodeList src.data.toList ++ dst.data.toList.drop (2 * src.size) ⦄ := by
  unfold hexEncode
  split
  · rename_i h
    have hd := overwrite_data dst (encodeList src.data.toList) (by simpa using h)
    have := dst.size_lt
    simp only [length_encodeList, Array.length_toList] at hd
    vcgen
    all_goals first
      | exact hd.1 | exact hd.2 | rfl
      | (dsimp only; rw [Int64.toInt_ofNat']; simp only [Int64.size]
         exact Int.bmod_eq_of_le (by omega) (by omega))
  · vcgen; exfalso; simp_all

/-- Go `hex.Decode(dst, src)`: it writes the bytes of the pairs before the
first error at the start of `dst`, and gives their number and the error.
It panics if `dst` is too short for them.
Status: exact count, error and destination for disjoint slices with space for the decoded prefix.
[Go 1.24.11, encoding/hex/hex.go:87–113](https://github.com/golang/go/blob/go1.24.11/src/encoding/hex/hex.go#L87-L113) -/
def hexDecode (dst src : Slice UInt8) : GoM (GoInt × Option Err × Slice UInt8) :=
  if h : (decodeList src.data.toList).1.length ≤ dst.size then
    pure (Int64.ofNat (decodeList src.data.toList).1.length, stopErr (decodeList src.data.toList).2,
      overwrite dst (decodeList src.data.toList).1 h)
  else throw (.panic "index out of range")

@[spec] theorem hexDecode_spec (dst src : Slice UInt8) :
    ⦃ (decodeList src.data.toList).1.length ≤ dst.size ⦄ hexDecode dst src
    ⦃ fun r => r.1.toInt = ((decodeList src.data.toList).1.length : Int) ∧ r.2.1 = stopErr (decodeList src.data.toList).2 ∧
        r.2.2.size = dst.size ∧
        r.2.2.data.toList = (decodeList src.data.toList).1 ++ dst.data.toList.drop (decodeList src.data.toList).1.length ⦄ := by
  unfold hexDecode
  split
  · rename_i h
    have hd := overwrite_data dst _ h
    have := dst.size_lt
    vcgen
    all_goals first
      | exact hd.1 | exact hd.2 | rfl
      | (dsimp only; rw [Int64.toInt_ofNat']; simp only [Int64.size] at h ⊢
         exact Int.bmod_eq_of_le (by omega) (by omega))
  · vcgen; exfalso; simp_all

/-- No precondition on the digits after the first malformed byte. The
size requirement, count and unchanged tail use only the initial run. -/
theorem hexDecode_prefix (dst src : Slice UInt8) :
    ⦃ written src.data.toList ≤ dst.size ⦄ hexDecode dst src
    ⦃ fun r => r.1.toInt = (written src.data.toList : Int) ∧
        r.2.1 = stopErr (firstError src.data.toList) ∧ r.2.2.size = dst.size ∧
        r.2.2.data.toList = (decodeList src.data.toList).1 ++
          dst.data.toList.drop (written src.data.toList) ⦄ := by
  have h := decodeList_result src.data.toList
  simpa only [h.1, h.2] using hexDecode_spec dst src

/-- A short encoding buffer always panics. -/
theorem hexEncode_short (dst src : Slice UInt8) (h : dst.size < 2 * src.size) :
    hexEncode dst src = throw (.panic "index out of range") := by
  simp [hexEncode, Nat.not_le.mpr h]

/-- Decoding only needs space for pairs before the first non-digit. -/
theorem hexDecode_short (dst src : Slice UInt8) (h : dst.size < written src.data.toList) :
    hexDecode dst src = throw (.panic "index out of range") := by
  rw [← (decodeList_result src.data.toList).1] at h
  simp [hexDecode, Nat.not_le.mpr h]

end Std

end Go2Lean
