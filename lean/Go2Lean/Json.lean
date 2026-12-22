/-
Go encoding/json on plain strings (#358, #471). Marshal uses the default
HTML escaping. Unmarshal takes the old value of a non-nil *string and
returns the error followed by the new value. Only nil checks on errors
are modelled. The caller must exclude aliases, user methods, json.Number
and decoding into an interface. No struct or custom codec dispatch here.
-/
import Go2Lean.Unquote

open Std.WP

namespace Go2Lean.Json

/-- [Go 1.24.11, encoding/json/encode.go:979–1048](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/encode.go#L979-L1048).
Each malformed byte becomes an escaped replacement character. A valid
three-byte U+FFFD is left intact. Status: exact for the default encoder. -/
def escape (b : Array UInt8) (p : Nat × Int32) : List UInt8 :=
  let n := p.2.toInt.toNat
  if n = 34 ∨ n = 92 then [92, UInt8.ofNat n]
  else if n = 8 then [92, 98]
  else if n = 12 then [92, 102]
  else if n = 10 then [92, 110]
  else if n = 13 then [92, 114]
  else if n = 9 then [92, 116]
  else if n < 32 ∨ n = 38 ∨ n = 60 ∨ n = 62 ∨ n = 0x2028 ∨ n = 0x2029 ∨
      (n = 0xFFFD ∧ (GoString.decodeAt b p.1).2 = 1) then
    92 :: 117 :: Strconv.hexDigits n 4
  else GoString.encodeRune p.2

def marshal (s : GoString) : List UInt8 :=
  34 :: (GoString.runesFrom s.data 0).flatMap (escape s.data) ++ [34]

theorem marshal_length (s : GoString) : (marshal s).length ≤ 6 * s.size + 2 := by
  have he (p : Nat × Int32) : (escape s.data p).length ≤ 6 := by
    unfold escape
    dsimp only
    repeat' split
    all_goals first | decide | (have := (GoString.length_encodeRune p.2).2; omega) |
      simp [Strconv.hexDigits]
  have hl (l : List (Nat × Int32)) : (l.flatMap (escape s.data)).length ≤ 6 * l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have := he p
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have := hl (GoString.runesFrom s.data 0)
  have := GoString.length_runesFrom s.data 0
  simp only [marshal, List.length_cons, List.length_append, List.length_nil, GoString.size]
  omega

def space (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-- A complete backslash-u escape needs exactly four hexadecimal digits. -/
def unitAt (b : Array UInt8) (i : Nat) : Option Nat := do
  guard (b[i]? == some 92 && b[i+1]? == some 117 && i + 6 ≤ b.size)
  Strconv.hexValue (b.extract (i+2) (i+6)).toList 0

/-- [Go 1.24.11, decode.go:1197–1305](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/decode.go#L1197-L1305).
Return the rune and the next byte offset. Go consumes a second Unicode
escape only for a valid surrogate pair. encodeRune replaces lone halves.
The [JSON scanner](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/scanner.go#L337-L405)
rejects escaped apostrophes before the decoder runs. -/
def nextRune (b : Array UInt8) (i : Nat) : Option (Int32 × Nat) := do
  let c ← b[i]?
  guard (32 ≤ c && c != 34)
  if c != 92 then
    let (r, w) := GoString.decodeAt b i
    return (r, i + w)
  let e ← b[i+1]?
  if e == 117 then
    let u ← unitAt b i
    if 0xD800 ≤ u && u ≤ 0xDBFF then
      if let some v := unitAt b (i+6) then
        if 0xDC00 ≤ v && v ≤ 0xDFFF then
          return (Int32.ofNat (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00)), i+12)
    return (Int32.ofNat u, i+6)
  let r ← match e.toNat with
    | 34 | 47 | 92 => some (Int32.ofNat e.toNat)
    | 98 => some 8
    | 102 => some 12
    | 110 => some 10
    | 114 => some 13
    | 116 => some 9
    | _ => none
  return (r, i+2)

/-- The opening quote has already been consumed. Each step consumes at least
one byte. After the closing quote only JSON whitespace is allowed. -/
def body (b : Array UInt8) : Nat → Nat → Option (List UInt8)
  | 0, _ => none
  | fuel+1, i =>
    if b[i]? == some 34 then
      if (b.extract (i+1) b.size).all space then some [] else none
    else do
      let (r, j) ← nextRune b i
      let rest ← body b fuel j
      return GoString.encodeRune r ++ rest

inductive Decoded where
  | invalid
  | null
  | text (bs : List UInt8)

/-- JSON values other than strings and null are errors for a *string.
The scanner also rejects trailing values. Status: exact for validity and
the new string, opaque for error details. -/
def decode (data : Slice UInt8) : Decoded :=
  match data.data.toList.dropWhile space with
  | 110 :: 117 :: 108 :: 108 :: rest => if rest.all space then .null else .invalid
  | 34 :: rest => match body rest.toArray rest.length 0 with
    | some bs => .text bs
    | none => .invalid
  | _ => .invalid

theorem body_length (b : Array UInt8) (fuel i : Nat) (bs : List UInt8)
    (h : body b fuel i = some bs) : bs.length ≤ 4 * fuel := by
  induction fuel generalizing i bs with
  | zero => simp [body] at h
  | succ fuel ih =>
    rw [body] at h
    split at h
    · split at h <;> simp_all
    · cases hx : nextRune b i with
      | none => simp [hx] at h
      | some p =>
        cases ht : body b fuel p.2 with
        | none => simp [hx, ht] at h
        | some t =>
          simp [hx, ht] at h
          subst bs
          have := ih p.2 t ht
          have := (GoString.length_encodeRune p.1).2
          rw [List.length_append]
          omega

theorem decode_length (data : Slice UInt8) (bs : List UInt8) (h : decode data = .text bs) :
    bs.length ≤ 4 * data.size := by
  unfold decode at h
  split at h
  · split at h <;> contradiction
  · rename_i rest he
    split at h
    · rename_i out ho
      cases h
      have := body_length _ _ _ _ ho
      have hl := (List.dropWhile_suffix (l := data.data.toList) space).length_le
      rw [he, List.length_cons] at hl
      have hd : rest.length + 1 ≤ data.data.size := by simpa only [Array.length_toList] using hl
      simp only [Slice.size]; omega
    · contradiction
  · contradiction

/-- The error is observable only as non-nil. Concrete error types, positions
and pointer identity are outside this model. -/
opaque decodeError : Slice UInt8 → Err :=
  fun a0 => placeholderOn "jsonDecodeError" a0 fun _ => .new none default

end Go2Lean.Json

namespace Go2Lean.Std

/-- Go json.Marshal of a plain string. -/
def jsonMarshalString (s : GoString) : GoM (Slice UInt8 × Option Err) :=
  let bs := Json.marshal s
  if bs.length < 2^63 then pure ((GoString.ofBytes bs).toSlice, none)
  else throw (.panic "json: encoded string too long")

@[spec] theorem jsonMarshalString_spec (s : GoString) :
    ⦃ 6 * s.size + 2 < 2^63 ⦄ jsonMarshalString s
    ⦃ fun (out, e) => e = none ∧ out.data.toList = Json.marshal s ⦄ := by
  apply triple_of
  intro hp
  have h := Nat.lt_of_le_of_lt (Json.marshal_length s) hp
  refine ⟨((GoString.ofBytes (Json.marshal s)).toSlice, none), ?_, rfl, GoString.ofBytes_data h⟩
  simp only [jsonMarshalString, h, ite_true]

/-- [Go 1.24.11, decode.go:851–965](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/decode.go#L851-L965).
A non-nil, exclusively owned *string is updated only on a valid string.
JSON null succeeds without overwriting the destination. -/
def jsonUnmarshalString (data : Slice UInt8) (old : GoString) : GoM (Option Err × GoString) :=
  match Json.decode data with
  | .invalid => pure (some (Json.decodeError data), old)
  | .null => pure (none, old)
  | .text bs => if bs.length < 2^63 then pure (none, GoString.ofBytes bs)
                else throw (.panic "json: decoded string too long")

@[spec] theorem jsonUnmarshalString_spec (data : Slice UInt8) (old : GoString) :
    ⦃ data.size < 2^59 ⦄ jsonUnmarshalString data old
    ⦃ fun (e, out) => (e ≠ none ↔ Json.decode data = .invalid) ∧
        (e ≠ none → out = old) ∧ (Json.decode data = .null → out = old) ∧
        ∀ bs, Json.decode data = .text bs → out.data.toList = bs ⦄ := by
  apply triple_of
  intro hp
  unfold jsonUnmarshalString
  cases h : Json.decode data with
  | invalid => exact ⟨_, rfl, by simp⟩
  | null => exact ⟨_, rfl, by simp⟩
  | text bs =>
    have := Json.decode_length data bs h
    have hf : bs.length < 2^63 := by omega
    simp only [hf, ite_true]
    exact ⟨_, rfl, by simp [GoString.ofBytes_data hf]⟩

end Go2Lean.Std
