/- Byte-level scanning for reflect.StructTag.Get and Lookup. -/
import Go2Lean.Unquote

open Std.WP

namespace Go2Lean
namespace Reflect

/-- Go scans the tag name by byte, allowing even invalid UTF-8. -/
def tagNameByte (b : UInt8) : Bool :=
  b > 32 && b != 58 && b != 34 && b != 127

/-- Scan after the opening quote. The returned literal includes the closing
quote. A backslash shields exactly one byte from this delimiter scan. -/
def scanTagQuote : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | 34 :: rest => some ([34], rest)
  | 92 :: b :: rest => (scanTagQuote rest).map fun (lit, tail) => (92 :: b :: lit, tail)
  | [92] => none
  | b :: rest => (scanTagQuote rest).map fun (lit, tail) => (b :: lit, tail)

theorem scanTagQuote_split {s lit rest : List UInt8}
    (h : scanTagQuote s = some (lit, rest)) :
    s = lit ++ rest := by
  fun_induction scanTagQuote s generalizing lit rest <;> simp_all
  · obtain ⟨rfl, _⟩ := h
    rfl
  all_goals
    obtain ⟨a, ha, rfl⟩ := h
    simp_all

theorem scanTagQuote_plain (value rest : List UInt8) (hq : (34 : UInt8) ∉ value)
    (hs : (92 : UInt8) ∉ value) :
    scanTagQuote (value ++ 34 :: rest) = some (value ++ [34], rest) := by
  induction value with
  | nil => simp [scanTagQuote]
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hq hs
    simp [scanTagQuote, Ne.symm hq.1, Ne.symm hs.1, ih hq.2 hs.2]

/-- Read one tag entry, leaving the value quoted so that an irrelevant
entry with an invalid escape does not stop the scan. -/
def scanTag (tag : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) := do
  let tag := tag.dropWhile (· == 32)
  let name := tag.takeWhile tagNameByte
  if name.isEmpty then none else
    match tag.dropWhile tagNameByte with
    | 58 :: 34 :: quoted =>
      let (lit, rest) ← scanTagQuote quoted
      pure (name, 34 :: lit, rest)
    | _ => none

theorem scanTag_entry {spaces name quoted lit rest : List UInt8}
    (hspaces : ∀ b ∈ spaces, b = 32) (hn : name ≠ [])
    (hname : ∀ b ∈ name, tagNameByte b = true)
    (hq : scanTagQuote quoted = some (lit, rest)) :
    scanTag (spaces ++ name ++ 58 :: 34 :: quoted) = some (name, 34 :: lit, rest) := by
  have hspace : ∀ b ∈ spaces, (b == 32) = true := by simpa using hspaces
  have hhead : (name ++ 58 :: 34 :: quoted).head? ≠ some 32 := by
    cases name with
    | nil => contradiction
    | cons b bs =>
      have hb := hname b (by simp)
      intro he
      have h32 : b = 32 := by simpa using he
      simp [h32, tagNameByte] at hb
  rw [List.append_assoc]
  simp [scanTag, List.dropWhile_append_of_pos hspace,
    List.dropWhile_beq_eq_self_of_head?_ne hhead, List.takeWhile_append_of_pos hname,
    List.dropWhile_append_of_pos hname, tagNameByte, hn, hq]

theorem scanTag_progress {tag name lit rest : List UInt8}
    (h : scanTag tag = some (name, lit, rest)) :
    rest.length < tag.length := by
  simp only [scanTag] at h
  split at h
  · contradiction
  · split at h
    · rename_i quoted hquoted
      cases hq : scanTagQuote quoted with
      | none => simp [hq] at h
      | some p =>
        obtain ⟨value, tail⟩ := p
        simp [hq] at h
        obtain ⟨_, _, rfl⟩ := h
        have h₁ := scanTagQuote_split hq
        have h₂ := (List.dropWhile_sublist (l := tag.dropWhile (· == 32)) tagNameByte).length_le
        have h₃ := (List.dropWhile_sublist (l := tag) (· == (32 : UInt8))).length_le
        simp only [hquoted, List.length_cons] at h₂
        rw [h₁, List.length_append] at h₂
        omega
    · contradiction

/-- The first matching key determines the result, even if its literal
fails to decode. A malformed entry ends the search. -/
def tagLookupBytes (key tag : List UInt8) : Option (List UInt8) :=
  match _h : scanTag tag with
  | none => none
  | some (name, lit, rest) =>
    if key = name then Strconv.unquote lit
    else tagLookupBytes key rest
termination_by tag.length
decreasing_by exact scanTag_progress _h

theorem tagLookupBytes_stop {key tag : List UInt8} (h : scanTag tag = none) :
    tagLookupBytes key tag = none := by
  rw [tagLookupBytes, h]

theorem tagLookupBytes_match {key tag lit rest : List UInt8}
    (h : scanTag tag = some (key, lit, rest)) :
    tagLookupBytes key tag = Strconv.unquote lit := by
  rw [tagLookupBytes, h]
  simp

theorem tagLookupBytes_skip {key tag name lit rest : List UInt8}
    (h : scanTag tag = some (name, lit, rest)) (hne : key ≠ name) :
    tagLookupBytes key tag = tagLookupBytes key rest := by
  rw [tagLookupBytes, h]
  simp [hne]

def tagGetBytes (key tag : List UInt8) : List UInt8 :=
  (tagLookupBytes key tag).getD []

theorem tagGetBytes_stop {key tag : List UInt8} (h : scanTag tag = none) :
    tagGetBytes key tag = [] := by
  rw [tagGetBytes, tagLookupBytes_stop h]
  rfl

theorem tagGetBytes_match {key tag lit rest : List UInt8}
    (h : scanTag tag = some (key, lit, rest)) :
    tagGetBytes key tag = (Strconv.unquote lit).getD [] := by
  rw [tagGetBytes, tagLookupBytes_match h]

theorem tagGetBytes_skip {key tag name lit rest : List UInt8}
    (h : scanTag tag = some (name, lit, rest)) (hne : key ≠ name) :
    tagGetBytes key tag = tagGetBytes key rest := by
  simp only [tagGetBytes, tagLookupBytes_skip h hne]

/-- A matching first entry with a plain ASCII value returns that value,
regardless of the bytes that follow the entry. -/
theorem tagLookupBytes_ascii {spaces name value rest : List UInt8}
    (hspaces : ∀ b ∈ spaces, b = 32) (hn : name ≠ [])
    (hname : ∀ b ∈ name, tagNameByte b = true)
    (hq : (34 : UInt8) ∉ value) (hs : (92 : UInt8) ∉ value)
    (hlf : (10 : UInt8) ∉ value) (ha : ∀ b ∈ value, b.toNat < 128) :
    tagLookupBytes name (spaces ++ name ++ 58 :: 34 :: (value ++ 34 :: rest)) = some value := by
  rw [tagLookupBytes_match (scanTag_entry hspaces hn hname (scanTagQuote_plain value rest hq hs)),
    Strconv.unquote_ascii value hq hs hlf ha]

theorem tagGetBytes_ascii {spaces name value rest : List UInt8}
    (hspaces : ∀ b ∈ spaces, b = 32) (hn : name ≠ [])
    (hname : ∀ b ∈ name, tagNameByte b = true)
    (hq : (34 : UInt8) ∉ value) (hs : (92 : UInt8) ∉ value)
    (hlf : (10 : UInt8) ∉ value) (ha : ∀ b ∈ value, b.toNat < 128) :
    tagGetBytes name (spaces ++ name ++ 58 :: 34 :: (value ++ 34 :: rest)) = value := by
  rw [tagGetBytes, tagLookupBytes_ascii hspaces hn hname hq hs hlf ha]
  rfl

end Reflect

namespace Std

/-- Go `reflect.StructTag.Lookup`. Status: exact for the Go 1.24.11 scanner,
including its behavior on malformed tags.
[Go 1.24.11, reflect/type.go](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L1040-L1099) -/
def reflectStructTagLookup (tag key : GoString) : GoM (GoString × Bool) :=
  let value := Reflect.tagLookupBytes key.data.toList tag.data.toList
  pure (GoString.ofBytes (value.getD []), value.isSome)

@[spec] theorem reflectStructTagLookup_spec (tag key : GoString) :
    ⦃ True ⦄ reflectStructTagLookup tag key
    ⦃ fun r =>
      let value := Reflect.tagLookupBytes key.data.toList tag.data.toList
      r = (GoString.ofBytes (value.getD []), value.isSome) ⦄ :=
  triple_pure rfl

/-- Go `reflect.StructTag.Get`. Status: exact for the Go 1.24.11 scanner,
including its behavior on malformed tags.
[Go 1.24.11, reflect/type.go](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L1031-L1099) -/
def reflectStructTagGet (tag key : GoString) : GoM GoString :=
  pure (GoString.ofBytes (Reflect.tagGetBytes key.data.toList tag.data.toList))

@[spec] theorem reflectStructTagGet_spec (tag key : GoString) :
    ⦃ True ⦄ reflectStructTagGet tag key
    ⦃ fun r => r = GoString.ofBytes (Reflect.tagGetBytes key.data.toList tag.data.toList) ⦄ :=
  triple_pure rfl

end Std
end Go2Lean
