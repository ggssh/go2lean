/-
The text-method paths of Go encoding/json (#612). The translator must
establish that the dynamic type has the selected text method and no
higher-priority JSON method. Marshal takes a non-nil read-only receiver.
Unmarshal takes an exclusively owned non-nil *T for a scalar, struct or
array T. JSON null would clear a map, slice, pointer or interface instead.

A callback runs in GoM with no side effects beyond the receiver writeback.
The unquoted bytes may alias the JSON input in Go: the callback must not
modify or retain them (it may keep a copy). Only error nilness is modelled.
Wrapped error type, identity, text, positions and unwrapping are excluded.
-/
import Go2Lean.Json
import Go2Lean.Funcs

open Std.WP

namespace Go2Lean.Json

/-- Marshal wraps a text-method error in a non-nil *json.MarshalerError. -/
opaque textMarshalError : Err → Err :=
  fun a0 => placeholderOn "jsonTextMarshalError" a0 fun _ => .new none default

end Go2Lean.Json

namespace Go2Lean.Std

variable {α : Type}

/-- [Go 1.24.11, textMarshalerEncoder](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/encode.go#L483-L498).
On success Marshal encodes the returned bytes as a JSON string with HTML
escaping and replacement of invalid UTF-8. A non-nil error discards all
bytes, including partial output. A panic or exit propagates unchanged. -/
def jsonMarshalText (f : α → GoM (Slice UInt8 × Option Err)) (x : α) :
    GoM (Slice UInt8 × Option Err) := do
  let (bs, err) ← f x
  match err with
  | none => jsonMarshalString (GoString.ofSlice bs)
  | some e => pure (default, some (Json.textMarshalError e))

theorem jsonMarshalText_ok (f : α → GoM (Slice UInt8 × Option Err)) (x : α)
    {bs : Slice UInt8} (hf : f x = .ok (bs, none)) :
    jsonMarshalText f x = jsonMarshalString (GoString.ofSlice bs) := by
  unfold jsonMarshalText
  rw [hf]
  rfl

theorem jsonMarshalText_error (f : α → GoM (Slice UInt8 × Option Err)) (x : α)
    {bs : Slice UInt8} {e : Err} (hf : f x = .ok (bs, some e)) :
    jsonMarshalText f x = .ok (default, some (Json.textMarshalError e)) := by
  unfold jsonMarshalText
  rw [hf]
  rfl

theorem jsonMarshalText_abort (f : α → GoM (Slice UInt8 × Option Err)) (x : α)
    {e : GoError} (hf : f x = .error e) : jsonMarshalText f x = .error e := by
  unfold jsonMarshalText
  rw [hf]
  rfl

@[spec] theorem jsonMarshalText_spec (f : α → GoM (Slice UInt8 × Option Err)) (x : α) :
    ⦃ (f x).Returns ∧ (∀ bs, f x = .ok (bs, none) → 6 * bs.size + 2 < 2^63) ⦄
    jsonMarshalText f x
    ⦃ fun (out, err) =>
      (err = none ↔ ∃ bs, f x = .ok (bs, none)) ∧
      (err ≠ none → out = default) ∧
      ∀ bs, f x = .ok (bs, none) →
        out.data.toList = Json.marshal (GoString.ofSlice bs) ∧ out.size ≤ 6 * bs.size + 2 ⦄ := by
  apply triple_of
  rintro ⟨⟨⟨bs, err⟩, hf⟩, hfit⟩
  change f x = .ok (bs, err) at hf
  cases err with
  | some e =>
    refine ⟨_, jsonMarshalText_error f x hf, ?_⟩
    simp [hf]
  | none =>
    have h := hfit bs hf
    obtain ⟨⟨out, e⟩, he, rfl, hbytes⟩ :=
      GoM.ok_of_triple (jsonMarshalString_spec (GoString.ofSlice bs)) h
    refine ⟨_, (jsonMarshalText_ok f x hf).trans he, ?_⟩
    have hlen := Json.marshal_length (GoString.ofSlice bs)
    rw [← hbytes, Array.length_toList] at hlen
    simp [hf, hbytes, show out.size ≤ 6 * bs.size + 2 from hlen]

/-- [Go 1.24.11, literalStore](https://github.com/golang/go/blob/go1.24.11/src/encoding/json/decode.go#L851-L904).
Only a valid JSON string invokes UnmarshalText. The method's receiver
writeback is visible even when it reports an error. Null succeeds without
calling the method. A malformed input or wrong JSON type fails first. -/
def jsonUnmarshalText (f : α → Slice UInt8 → GoM (Option Err × α))
    (data : Slice UInt8) (old : α) : GoM (Option Err × α) :=
  match Json.decode data with
  | .invalid => pure (some (Json.decodeError data), old)
  | .null => pure (none, old)
  | .text bs => if bs.length < 2^63 then f old (GoString.ofBytes bs).toSlice
                else throw (.panic "json: decoded string too long")

theorem jsonUnmarshalText_invalid (f : α → Slice UInt8 → GoM (Option Err × α))
    (data : Slice UInt8) (old : α) (h : Json.decode data = .invalid) :
    jsonUnmarshalText f data old = .ok (some (Json.decodeError data), old) := by
  rw [jsonUnmarshalText, h]
  rfl

theorem jsonUnmarshalText_null (f : α → Slice UInt8 → GoM (Option Err × α))
    (data : Slice UInt8) (old : α) (h : Json.decode data = .null) :
    jsonUnmarshalText f data old = .ok (none, old) := by
  rw [jsonUnmarshalText, h]
  rfl

theorem jsonUnmarshalText_text (f : α → Slice UInt8 → GoM (Option Err × α))
    (data : Slice UInt8) (old : α) {bs : List UInt8}
    (h : Json.decode data = .text bs) (fit : bs.length < 2^63) :
    jsonUnmarshalText f data old = f old (GoString.ofBytes bs).toSlice := by
  simp only [jsonUnmarshalText, h, fit, ite_true]

@[spec] theorem jsonUnmarshalText_spec (f : α → Slice UInt8 → GoM (Option Err × α))
    (data : Slice UInt8) (old : α) :
    ⦃ 4 * data.size < 2^63 ∧
      (∀ bs, Json.decode data = .text bs → (f old (GoString.ofBytes bs).toSlice).Returns) ⦄
    jsonUnmarshalText f data old
    ⦃ fun (err, out) =>
      (Json.decode data = .invalid → err ≠ none ∧ out = old) ∧
      (Json.decode data = .null → err = none ∧ out = old) ∧
      ∀ bs, Json.decode data = .text bs →
        (GoString.ofBytes bs).toSlice.data.toList = bs ∧ bs.length ≤ 4 * data.size ∧
        f old (GoString.ofBytes bs).toSlice = .ok (err, out) ⦄ := by
  apply triple_of
  rintro ⟨hfit, hf⟩
  cases h : Json.decode data with
  | invalid => exact ⟨_, jsonUnmarshalText_invalid f data old h, by simp⟩
  | null => exact ⟨_, jsonUnmarshalText_null f data old h, by simp⟩
  | text bs =>
    have hlen := Json.decode_length data bs h
    have fit := Nat.lt_of_le_of_lt hlen hfit
    obtain ⟨⟨err, out⟩, hr⟩ := hf bs h
    change f old (GoString.ofBytes bs).toSlice = .ok (err, out) at hr
    refine ⟨_, (jsonUnmarshalText_text f data old h fit).trans hr, ?_⟩
    simp [GoString.ofBytes_data fit, hlen, hr]

end Go2Lean.Std
