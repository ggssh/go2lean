/-
Go encoding/json on plain map[string]string and fresh []string destinations
(#475). The scanner accepts the full JSON syntax because Go validates the
entire input before writing anything. A well-formed value of the wrong type
is a distinct case: the decoder reports an error and continues.
-/
import Go2Lean.Json
import Go2Lean.Map

open Std.WP

namespace Go2Lean.Json

inductive Value where
  | text (bytes : List UInt8)
  | null
  | array (items : List Value)
  | object (fields : List (List UInt8 × Value))
  | other

private def skip (b : Array UInt8) (p : UInt8 → Bool) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    if (b[i]?).any p then skip b p fuel (i+1) else i

private def whitespace (b : Array UInt8) (i : Nat) : Nat :=
  skip b space b.size i

private def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def digits (b : Array UInt8) (i : Nat) : Option Nat := do
  let j := skip b digit b.size i
  guard (i < j)
  return j

private def number (b : Array UInt8) (i : Nat) : Option Nat := do
  let i := if b[i]? == some 45 then i+1 else i
  let i ← if b[i]? == some 48 then some (i+1) else digits b i
  let i ← if b[i]? == some 46 then digits b (i+1) else some i
  if b[i]? == some 101 || b[i]? == some 69 then
    let j := i+1
    digits b (if b[j]? == some 43 || b[j]? == some 45 then j+1 else j)
  else return i

private def quoted (b : Array UInt8) : Nat → Nat → List UInt8 → Option (List UInt8 × Nat)
  | 0, _, _ => none
  | fuel+1, i, rev =>
    if b[i]? == some 34 then some (rev.reverse, i+1)
    else do
      let (r, j) ← nextRune b i
      quoted b fuel j ((GoString.encodeRune r).reverseAux rev)

private def keyword (b : Array UInt8) (i : Nat) (bytes : Array UInt8) : Option Nat := do
  guard (b.extract i (i+bytes.size) == bytes)
  return i+bytes.size

-- The first function reads a value and the helpers read nonempty containers.
-- Each recursive step consumes at least one byte except the array helper's
-- call to parseValue. The fuel bound therefore allows two steps per byte.
mutual
private def parseValue (b : Array UInt8) : Nat → Nat → Nat → Option (Value × Nat)
  | 0, _, _ => none
  | fuel+1, depth, i => do
    let i := whitespace b i
    match (b[i]?).map UInt8.toNat with
    | some 34 =>
      let (s, j) ← quoted b b.size (i+1) []
      return (.text s, j)
    | some 110 => return (.null, ← keyword b i #[110, 117, 108, 108])
    | some 116 => return (.other, ← keyword b i #[116, 114, 117, 101])
    | some 102 => return (.other, ← keyword b i #[102, 97, 108, 115, 101])
    | some 91 =>
      guard (depth < 10000)
      let j := whitespace b (i+1)
      if b[j]? == some 93 then return (.array [], j+1)
      parseArray b fuel (depth+1) j []
    | some 123 =>
      guard (depth < 10000)
      let j := whitespace b (i+1)
      if b[j]? == some 125 then return (.object [], j+1)
      parseObject b fuel (depth+1) j []
    | _ => return (.other, ← number b i)
termination_by structural fuel => fuel

private def parseArray (b : Array UInt8) :
    Nat → Nat → Nat → List Value → Option (Value × Nat)
  | 0, _, _, _ => none
  | fuel+1, depth, i, rev => do
    let (v, j) ← parseValue b fuel depth i
    let j := whitespace b j
    if b[j]? == some 93 then return (.array (v :: rev).reverse, j+1)
    guard (b[j]? == some 44)
    parseArray b fuel depth (j+1) (v :: rev)
termination_by structural fuel => fuel

private def parseObject (b : Array UInt8) :
    Nat → Nat → Nat → List (List UInt8 × Value) → Option (Value × Nat)
  | 0, _, _, _ => none
  | fuel+1, depth, i, rev => do
    let i := whitespace b i
    guard (b[i]? == some 34)
    let (k, j) ← quoted b b.size (i+1) []
    let j := whitespace b j
    guard (b[j]? == some 58)
    let (v, j) ← parseValue b fuel depth (j+1)
    let j := whitespace b j
    if b[j]? == some 125 then return (.object ((k, v) :: rev).reverse, j+1)
    guard (b[j]? == some 44)
    parseObject b fuel depth (j+1) ((k, v) :: rev)
termination_by structural fuel => fuel
end

/-- Go's default scanner accepts one JSON value and trailing JSON whitespace.
Object fields stay in input order, including duplicate keys. -/
def parse (data : Slice UInt8) : Option Value := do
  let (v, j) ← parseValue data.data (2 * data.size + 2) 0 0
  guard (whitespace data.data j == data.size)
  return v

private def checkedString (bytes : List UInt8) : GoM GoString :=
  if bytes.length < 2^63 then pure (GoString.ofBytes bytes)
  else throw (.panic "json: decoded string too long")

private def decodeElement (v : Value) : GoM (Bool × GoString) :=
  match v with
  | .text bytes => do return (false, ← checkedString bytes)
  | .null => pure (false, default)
  | _ => pure (true, default)

/-- Decode array items into new string slots and remember whether any element
had the wrong type. Null succeeds and leaves its zero string untouched. -/
def arrayStrings (items : List Value) : GoM (Bool × List GoString) := do
  let (failed, rev) ← items.foldlM (fun (failed, rev) v => do
    let (bad, s) ← decodeElement v
    return (failed || bad, s :: rev)) (false, [])
  return (failed, rev.reverse)

/-- A map element is a new zero string even for a key already in the map.
Go stores this zero for a null or mismatched value. Later keys win. -/
def objectStrings (fields : List (List UInt8 × Value)) (old : GoMap GoString GoString) :
    GoM (Bool × GoMap GoString GoString) :=
  fields.foldlM (fun (failed, dst) (key, v) => do
    let (bad, s) ← decodeElement v
    let k ← checkedString key
    return (failed || bad, ← dst.insert k s)) (false, if old.live then old else GoMap.make)

/-- Go sorts string keys by original bytes before escaping. A nil map encodes
as null and a non-nil empty map encodes as an empty object. -/
def marshalStringMap (m : GoMap GoString GoString) : List UInt8 :=
  if m.live then
    let entries := m.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))
    let fields := entries.map fun (k, v) => marshal k ++ [58] ++ marshal v
    123 :: (List.intersperse [44] fields).flatten ++ [125]
  else [110, 117, 108, 108]

end Go2Lean.Json

namespace Go2Lean.Std

def jsonMarshalStringMap (m : GoMap GoString GoString) : GoM (Slice UInt8 × Option Err) :=
  let bytes := Json.marshalStringMap m
  if h : bytes.length < 2^63 then pure (Slice.ofList bytes h, none)
  else throw (.panic "json: encoded map too long")

@[spec] theorem jsonMarshalStringMap_spec (m : GoMap GoString GoString) :
    ⦃ (Json.marshalStringMap m).length < 2^63 ⦄ jsonMarshalStringMap m
    ⦃ fun (out, e) => e = none ∧ out.data.toList = Json.marshalStringMap m ⦄ := by
  apply triple_of
  intro h
  exact ⟨(Slice.ofList _ h, none), by simp [jsonMarshalStringMap, h], by simp [Slice.ofList]⟩

/-- Decode a non-nil pointer to an exclusively owned map. Invalid syntax or
a top-level type mismatch leaves the old map. JSON null sets it to nil. -/
def jsonUnmarshalStringMap (data : Slice UInt8) (old : GoMap GoString GoString) :
    GoM (Option Err × GoMap GoString GoString) :=
  match Json.parse data with
  | some .null => pure (none, default)
  | some (.object fields) => do
    let (bad, dst) ← Json.objectStrings fields old
    return (if bad then some (Json.decodeError data) else none, dst)
  | _ => pure (some (Json.decodeError data), old)

@[spec] theorem jsonUnmarshalStringMap_spec (data : Slice UInt8) (old : GoMap GoString GoString) :
    ⦃ match Json.parse data with
      | some (.object fields) => (Json.objectStrings fields old).Returns
      | _ => True ⦄
    jsonUnmarshalStringMap data old
    ⦃ fun (e, out) => match Json.parse data with
      | some .null => e = none ∧ out = default
      | some (.object fields) => Json.objectStrings fields old = .ok (e.isSome, out)
      | _ => e ≠ none ∧ out = old ⦄ := by
  apply triple_of
  intro hp
  cases h : Json.parse data with
  | none => exact ⟨(some (Json.decodeError data), old), by simp [jsonUnmarshalStringMap, h], by simp⟩
  | some v =>
    cases v with
    | null => exact ⟨(none, default), by simp [jsonUnmarshalStringMap, h], by simp⟩
    | object fields =>
      have hr : (Json.objectStrings fields old).Returns := by simpa only [h] using hp
      obtain ⟨⟨bad, dst⟩, hr⟩ := hr
      cases bad
      · exact ⟨(none, dst), by simp [jsonUnmarshalStringMap, h, hr], hr⟩
      · exact ⟨(some (Json.decodeError data), dst), by simp [jsonUnmarshalStringMap, h, hr], hr⟩
    | text | array | other =>
      exact ⟨(some (Json.decodeError data), old), by simp [jsonUnmarshalStringMap, h], by simp⟩

/-- Decode into a fresh, zero-capacity slice. The slice abstraction observes
its items, so both null and an empty array give the empty model slice. -/
def jsonUnmarshalStringSlice (data : Slice UInt8) (old : Slice GoString) :
    GoM (Option Err × Slice GoString) :=
  match Json.parse data with
  | some .null => pure (none, default)
  | some (.array items) => do
    let (bad, strings) ← Json.arrayStrings items
    if h : strings.length < 2^63 then
      return (if bad then some (Json.decodeError data) else none, Slice.ofList strings h)
    else throw (.panic "json: decoded slice too long")
  | _ => pure (some (Json.decodeError data), old)

@[spec] theorem jsonUnmarshalStringSlice_spec (data : Slice UInt8) (old : Slice GoString) :
    ⦃ match Json.parse data with
      | some (.array items) => ∃ bad strings, Json.arrayStrings items = .ok (bad, strings) ∧
          strings.length < 2^63
      | _ => True ⦄
    jsonUnmarshalStringSlice data old
    ⦃ fun (e, out) => match Json.parse data with
      | some .null => e = none ∧ out = default
      | some (.array items) => Json.arrayStrings items = .ok (e.isSome, out.data.toList)
      | _ => e ≠ none ∧ out = old ⦄ := by
  apply triple_of
  intro hp
  cases h : Json.parse data with
  | none => exact ⟨(some (Json.decodeError data), old), by simp [jsonUnmarshalStringSlice, h], by simp⟩
  | some v =>
    cases v with
    | null => exact ⟨(none, default), by simp [jsonUnmarshalStringSlice, h], by simp⟩
    | array items =>
      simp only [h] at hp
      obtain ⟨bad, strings, hr, hlen⟩ := hp
      cases bad
      · exact ⟨(none, Slice.ofList strings hlen), by simp [jsonUnmarshalStringSlice, h, hr, Bind.bind, Except.bind, hlen],
          by simpa [Slice.ofList] using hr⟩
      · exact ⟨(some (Json.decodeError data), Slice.ofList strings hlen),
          by simp [jsonUnmarshalStringSlice, h, hr, Bind.bind, Except.bind, hlen], by simpa [Slice.ofList] using hr⟩
    | text | object | other =>
      exact ⟨(some (Json.decodeError data), old), by simp [jsonUnmarshalStringSlice, h], by simp⟩

end Go2Lean.Std
