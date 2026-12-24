/-
Go 1.24.11 [net/url.Values](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L935-L1043).
A snapshot of a map of string slices. Add, Set and Del return the updated
receiver. The caller must write it back and exclude observable aliases of
both the map and the slices. Reads distinguish a missing key from a key
whose slice is empty. The slice representation does not distinguish nil
from empty. Decode errors carry the Go message without the dynamic
EscapeError type. Go 1.24.12, 1.25.6 and later give an error and no values for
more than 10000 parameters, and earlier versions do not (`versionLimit`, issue
#903). The translator rejects another limit (`GODEBUG=urlmaxqueryparams`).
-/
import Go2Lean.Url
import Go2Lean.Map
import Go2Lean.Slices

open Std.WP

namespace Go2Lean

abbrev UrlValues := GoMap GoString (Slice GoString)

namespace UrlValues

def first (m : UrlValues) (k : GoString) : GoString :=
  (m.find k).data.getD 0 default

/-- A completed append. The caller of Add checks the length first.
In ParseQuery each value consumes at least one non-separator byte of
the input, so the count cannot exceed the string size. -/
def appended (m : UrlValues) (k v : GoString) : Slice GoString :=
  let a := m.find k
  if h : a.size + 1 < 2 ^ 63 then ⟨a.data.push v, by simpa using h⟩ else a

theorem appended_values (m : UrlValues) (k v : GoString) (h : (m.find k).size + 1 < 2 ^ 63) :
    (appended m k v).data.toList = (m.find k).data.toList ++ [v] := by
  simp [appended, h]

/-- Decode the key before the value. A raw semicolon overrides any
earlier error. Other failures keep the first error. Empty fields are skipped.
[Go 1.24.11, net/url/url.go:992–1021](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L992-L1021) -/
def field (err : Option Err) (s : Url.B) : Option (GoString × GoString) × Option Err :=
  if s.contains 59 then (none, errorsNew (GoString.ofString "invalid semicolon separator in query"))
  else if s.isEmpty then (none, err)
  else
    let (k, v, _) := Url.cut 61 s
    let fail := fun msg => (none, err.orElse fun _ => errorsNew (GoString.ofBytes msg))
    match Url.unescape .queryComponent k with
    | .error msg => fail msg
    | .ok key =>
      match Url.unescape .queryComponent v with
      | .error msg => fail msg
      | .ok value => (some (GoString.ofBytes key, GoString.ofBytes value), err)

def parseFields (m : UrlValues) (err : Option Err) : List Url.B → UrlValues × Option Err
  | [] => (m, err)
  | s :: ss =>
    match field err s with
    | (none, e) => parseFields m e ss
    | (some (k, v), e) => parseFields (m.put k (appended m k v)) e ss

theorem parseFields_live (m : UrlValues) (err : Option Err) (xs : List Url.B) (h : m.live = true) :
    (parseFields m err xs).1.live = true := by
  induction xs generalizing m err with
  | nil => exact h
  | cons x xs ih =>
    rw [parseFields]
    split
    · exact ih _ _ h
    · apply ih
      unfold GoMap.put
      split
      · rfl
      · exact h

/-- Tells if Go rejects this query, which has more than 10000 parameters. A proof
does not know it. -/
opaque versionLimit : GoString → Bool := fun q => placeholderOn "urlVersionLimit" q fun _ => false

def parse (q : GoString) : UrlValues × Option Err :=
  if 10000 ≤ q.data.toList.count 38 && versionLimit q then
    (GoMap.make, errorsNew (GoString.ofString "number of URL query parameters exceeded limit"))
  else parseFields GoMap.make none (Strings.splitBytes q (GoString.ofList [38]))

theorem parse_live (q : GoString) : (parse q).1.live = true :=
  by
    unfold parse
    split
    · rfl
    · exact parseFields_live _ _ _ rfl

/-- Sort unescaped keys by byte order. Values retain insertion order.
An empty value emits an equals sign. An empty slice emits no pair. -/
def encoded (m : UrlValues) : List UInt8 :=
  let entries := m.entries.mergeSort (fun a b => decide (¬ b.1 < a.1))
  List.intercalate [38] (entries.flatMap fun (k, vs) =>
    let key := Url.escape k.data.toList .queryComponent
    vs.data.toList.map fun v => key ++ [61] ++ Url.escape v.data.toList .queryComponent)

end UrlValues

namespace Std

def urlValuesGet (m : UrlValues) (k : GoString) : GoM GoString := pure (m.first k)

@[spec] theorem urlValuesGet_spec (m : UrlValues) (k : GoString) :
    ⦃ True ⦄ urlValuesGet m k ⦃ fun r => r = (m.find k).data.getD 0 default ⦄ :=
  triple_pure rfl

def urlValuesHas (m : UrlValues) (k : GoString) : GoM Bool := pure (m.has k)

@[spec] theorem urlValuesHas_spec (m : UrlValues) (k : GoString) :
    ⦃ True ⦄ urlValuesHas m k ⦃ fun r => r = (m.get? k).isSome ⦄ :=
  triple_pure rfl

def urlValuesSet (m : UrlValues) (k v : GoString) : GoM UrlValues :=
  m.insert k (Slice.ofList [v])

@[spec] theorem urlValuesSet_spec (m : UrlValues) (k v : GoString) :
    ⦃ m.canPut k ⦄ urlValuesSet m k v
    ⦃ fun r => r.live = true ∧ ∀ j, r.get? j = if j = k then some (Slice.ofList [v]) else m.get? j ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, hl, he, _⟩ := GoM.ok_of_triple (GoMap.insert_spec m k (Slice.ofList [v])) h
  exact ⟨r, hr, hl, he⟩

def urlValuesAdd (m : UrlValues) (k v : GoString) : GoM UrlValues :=
  if (m.find k).size + 1 < 2 ^ 63 then m.insert k (m.appended k v)
  else throw (.panic "out of memory")

@[spec] theorem urlValuesAdd_spec (m : UrlValues) (k v : GoString) :
    ⦃ m.canPut k ∧ (m.find k).size + 1 < 2 ^ 63 ⦄ urlValuesAdd m k v
    ⦃ fun r => r.live = true ∧ (∀ j, r.get? j = if j = k then some (m.appended k v) else m.get? j) ∧
      (r.find k).data.toList = (m.find k).data.toList ++ [v] ⦄ := by
  apply triple_of
  rintro ⟨h, hs⟩
  obtain ⟨r, hr, hl, he, _⟩ := GoM.ok_of_triple (GoMap.insert_spec m k (m.appended k v)) h
  refine ⟨r, by rw [urlValuesAdd, ite_eq_left hs]; exact hr, hl, he, ?_⟩
  simp [GoMap.find, he k, UrlValues.appended_values m k v hs]

def urlValuesDel (m : UrlValues) (k : GoString) : GoM UrlValues := pure (m.erase k)

@[spec] theorem urlValuesDel_spec (m : UrlValues) (k : GoString) :
    ⦃ True ⦄ urlValuesDel m k
    ⦃ fun r => r.live = m.live ∧ ∀ j, r.get? j = if j = k then none else m.get? j ⦄ :=
  triple_pure ⟨rfl, GoMap.get?_erase m k⟩

def urlValuesEncode (m : UrlValues) : GoM GoString :=
  if h : m.encoded.length < 2 ^ 63 then pure (GoString.ofList m.encoded h)
  else throw (.panic "out of memory")

@[spec] theorem urlValuesEncode_spec (m : UrlValues) :
    ⦃ m.encoded.length < 2 ^ 63 ⦄ urlValuesEncode m ⦃ fun r => r.data.toList = m.encoded ⦄ := by
  apply triple_of
  intro h
  rw [urlValuesEncode, dite_eq_left h]
  exact ⟨_, rfl, by simp [GoString.ofList]⟩

def urlParseQuery (q : GoString) : GoM (UrlValues × Option Err) := pure (UrlValues.parse q)

@[spec] theorem urlParseQuery_spec (q : GoString) :
    ⦃ True ⦄ urlParseQuery q ⦃ fun r => r = UrlValues.parse q ∧ r.1.live = true ⦄ :=
  triple_pure ⟨rfl, UrlValues.parse_live q⟩

/-- URL.Query returns a fresh map containing the valid fields and drops the error. -/
def urlQuery (u : URL) : GoM UrlValues := pure (UrlValues.parse u.RawQuery).1

@[spec] theorem urlQuery_spec (u : URL) :
    ⦃ True ⦄ urlQuery u ⦃ fun r => r = (UrlValues.parse u.RawQuery).1 ∧ r.live = true ⦄ :=
  triple_pure ⟨rfl, UrlValues.parse_live u.RawQuery⟩

end Std
end Go2Lean
