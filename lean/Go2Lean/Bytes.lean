/-
Models of the Go `bytes` functions that are the same as functions of
`strings`, on `[]byte` (issue #43).

A string is its bytes in the model (`GoString` in `lean/Go2Lean/Str.lean`),
and so is a `[]byte` (`Slice UInt8`). `Bytes.str p` is `p` as a string, with
the same bytes. Thus most models here are the model of the `strings`
function, with `Bytes.str` on the arguments and `GoString.toSlice` on the
result, and their specs follow from the specs of `strings`.

| Go | Model |
|---|---|
| `bytes.Equal(a, b)` | `Std.bytesEqual` (`Bytes.equal`) |
| `bytes.Compare(a, b)` | `Std.bytesCompare` (`Bytes.compare`) |
| `bytes.HasPrefix(s, prefix)` | `Std.bytesHasPrefix` (`Bytes.hasPrefix`) |
| `bytes.HasSuffix(s, suffix)` | `Std.bytesHasSuffix` (`Bytes.hasSuffix`) |
| `bytes.Contains(s, sub)` | `Std.bytesContains` (`Bytes.contains`) |
| `bytes.Index(s, sep)` | `Std.bytesIndex` (`Bytes.index`) |
| `bytes.LastIndex(s, sep)` | `Std.bytesLastIndex` (`Bytes.lastIndex`) |
| `bytes.IndexByte(b, c)` | `Std.bytesIndexByte` (`Bytes.indexByte`) |
| `bytes.Count(s, sep)` | `Std.bytesCount` (`Bytes.count`) |
| `bytes.TrimSpace(s)` | `Std.bytesTrimSpace` (`Bytes.trimSpace`) |
| `bytes.TrimPrefix(s, prefix)` | `Std.bytesTrimPrefix` (`Bytes.trimPrefix`) |
| `bytes.TrimSuffix(s, suffix)` | `Std.bytesTrimSuffix` (`Bytes.trimSuffix`) |
| `bytes.Trim(s, cutset)` | `Std.bytesTrim` (`Bytes.trim`) |
| `bytes.TrimLeft(s, cutset)` | `Std.bytesTrimLeft` (`Bytes.trimLeft`) |
| `bytes.TrimRight(s, cutset)` | `Std.bytesTrimRight` (`Bytes.trimRight`) |
| `bytes.Split(s, sep)` | `Std.bytesSplit` (`Bytes.splitSlice`) |
| `bytes.Fields(s)` | `Std.bytesFields` (`Bytes.fieldsSlice`) |
| `bytes.Join(s, sep)` | `Std.bytesJoin` (`Bytes.join`) |
| `bytes.Repeat(b, count)` | `Std.bytesRepeat` |
| `bytes.ToLower(s)` | `Std.bytesToLower` (`Bytes.toLower`) |
| `bytes.ToUpper(s)` | `Std.bytesToUpper` (`Bytes.toUpper`) |
| `bytes.EqualFold(s, t)` | `Std.bytesEqualFold` (`Bytes.equalFold`) |

Shared memory: in Go, the results of `TrimSpace`, `TrimPrefix`,
`TrimSuffix`, `Trim`, `TrimLeft`, `TrimRight`, `Split` and `Fields` are
parts of the argument (subslices). In the model each result is a copy. The
translator permits these calls only where no write can be seen through the
copy, with the rules of a slice expression `a[i:j]` (see `docs/subset.md`).
The other functions give a new slice in Go too.

Go gives a nil slice for some empty results (`bytes.TrimSpace` of white
space); the model has no nil slice that is different from an empty slice.
-/
import Go2Lean.StringsMore
import Go2Lean.Sub

open Std.WP

namespace Go2Lean

namespace Bytes

/-- `p` as a string: the same bytes. -/
abbrev str (p : Slice UInt8) : GoString := GoString.ofSlice p

@[simp, go_simp] theorem size_str (p : Slice UInt8) : (str p).size = p.size := rfl

@[simp, go_simp] theorem size_toSlice (s : GoString) : (GoString.toSlice s).size = s.size := rfl

/-- `f` on each element of a slice: the slice of the results. -/
def mapSlice {α β : Type} (f : α → β) (a : Slice α) : Slice β :=
  ⟨a.data.map f, by simpa using a.size_lt⟩

@[simp, go_simp] theorem size_mapSlice {α β : Type} (f : α → β) (a : Slice α) :
    (mapSlice f a).size = a.size := by
  simp [mapSlice, Slice.size]

@[simp, go_simp] theorem data_size_mapSlice {α β : Type} (f : α → β) (a : Slice α) :
    (mapSlice f a).data.size = a.data.size := by
  simp [mapSlice]

theorem at!_mapSlice {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Slice α) (i : Nat)
    (h : i < a.size) : (mapSlice f a).at! i = f (a.at! i) := by
  simp only [mapSlice, Slice.at!, Slice.size] at *
  rw [getElem!_pos (a.data.map f) i (by simpa using h), getElem!_pos a.data i h]
  simp

/-! ### Equal and Compare -/

/-- Go `bytes.Equal(a, b)`: the same bytes. -/
def equal (a b : Slice UInt8) : Bool := decide (a.data = b.data)

theorem equal_iff (a b : Slice UInt8) : equal a b = true ↔ a.data.toList = b.data.toList := by
  simp only [equal, decide_eq_true_eq]
  exact ⟨fun h => h ▸ rfl, Array.ext'⟩

theorem equal_comm (a b : Slice UInt8) : equal a b = equal b a := by
  simp only [equal]
  exact decide_eq_decide.2 ⟨Eq.symm, Eq.symm⟩

theorem equal_self (a : Slice UInt8) : equal a a = true := by
  simp [equal]

theorem equal_size (a b : Slice UInt8) (h : equal a b = true) : a.size = b.size := by
  have := congrArg List.length ((equal_iff a b).1 h)
  simpa using this

/-- The order of Go's `bytes.Compare` on lists of bytes: -1, 0 or 1. -/
def cmpList : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys => if x < y then -1 else if y < x then 1 else cmpList xs ys

theorem cmpList_range (a b : List UInt8) : -1 ≤ cmpList a b ∧ cmpList a b ≤ 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpList]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpList]
    | cons y ys =>
      simp only [cmpList]
      split
      · omega
      · split
        · omega
        · exact ih ys

theorem cmpList_swap (a b : List UInt8) : cmpList b a = - cmpList a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpList]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpList]
    | cons y ys =>
      simp only [cmpList]
      by_cases h1 : x < y
      · have : ¬ y < x := UInt8.lt_asymm h1
        simp [h1, this]
      · by_cases h2 : y < x
        · simp [h1, h2]
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
          exact ih ys

theorem uint8_eq_of_not_lt {x y : UInt8} (h1 : ¬ x < y) (h2 : ¬ y < x) : x = y := by
  simp only [UInt8.lt_iff_toNat_lt] at h1 h2
  exact UInt8.toNat_inj.1 (by omega)

theorem cmpList_eq_zero (a b : List UInt8) : cmpList a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpList]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpList]
    | cons y ys =>
      simp only [cmpList, List.cons.injEq]
      by_cases h1 : x < y
      · have : x ≠ y := UInt8.ne_of_lt h1
        simp [h1, this]
      · by_cases h2 : y < x
        · have : x ≠ y := fun e => UInt8.ne_of_lt h2 e.symm
          simp [h1, h2, this]
        · rw [if_neg h1, if_neg h2, ih ys]
          simp [uint8_eq_of_not_lt h1 h2]

/-- `cmpList a b` is -1 if and only if `a` is before `b` in the order of the
bytes: Go's `<` on strings (`GoString.lt`). -/
theorem cmpList_neg_iff (a b : List UInt8) : cmpList a b = -1 ↔ List.Lex (· < ·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpList]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpList]
    | cons y ys =>
      simp only [cmpList, List.cons_lex_cons_iff]
      by_cases h1 : x < y
      · simp [h1]
      · by_cases h2 : y < x
        · have : x ≠ y := fun e => UInt8.ne_of_lt h2 e.symm
          simp [h1, h2, this]
        · rw [if_neg h1, if_neg h2, ih ys]
          simp [uint8_eq_of_not_lt h1 h2]

/-- Go `bytes.Compare(a, b)`: -1, 0 or 1, in the order of the bytes. -/
def compare (a b : Slice UInt8) : Int64 := Int64.ofInt (cmpList a.data.toList b.data.toList)

theorem toInt_compare (a b : Slice UInt8) : (compare a b).toInt = cmpList a.data.toList b.data.toList := by
  have := cmpList_range a.data.toList b.data.toList
  exact Strconv.toInt_ofInt_of_range _ (by omega) (by omega)

/-! ### The functions of `strings` on bytes -/

/-- Go `bytes.HasPrefix(s, prefix)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:594–596](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L594-L596) -/
def hasPrefix (s pre : Slice UInt8) : Bool := Strings.hasPrefix (str s) (str pre)

/-- Go `bytes.HasSuffix(s, suffix)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:599–601](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L599-L601) -/
def hasSuffix (s suf : Slice UInt8) : Bool := Strings.hasSuffix (str s) (str suf)

/-- Go `bytes.Contains(s, sub)`. -/
def contains (s sub : Slice UInt8) : Bool := Strings.contains (str s) (str sub)

/-- Go `bytes.Index(s, sep)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1305–1390](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1305-L1390) -/
def index (s sep : Slice UInt8) : Int64 := Strings.indexGo (str s) (str sep)

@[go_simp] theorem index_isFirstIndex (s sep : Slice UInt8) :
    Strings.IsFirstIndex s.data.toList sep.data.toList (index s sep).toInt :=
  Strings.indexGo_isFirstIndex (str s) (str sep)

/-- Go `bytes.LastIndex(s, sep)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:111–127](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L111-L127) -/
def lastIndex (s sep : Slice UInt8) : Int64 := Strings.lastIndexGo (str s) (str sep)

@[go_simp] theorem lastIndex_isLastIndex (s sep : Slice UInt8) :
    Strings.IsLastIndex s.data.toList sep.data.toList (lastIndex s sep).toInt :=
  Strings.lastIndexGo_isLastIndex (str s) (str sep)

/-- Go `bytes.IndexByte(b, c)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:97–99](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L97-L99) -/
def indexByte (s : Slice UInt8) (c : UInt8) : Int64 := Strings.indexByteGo (str s) c

@[go_simp] theorem indexByte_isFirstIndex (s : Slice UInt8) (c : UInt8) :
    Strings.IsFirstIndex s.data.toList [c] (indexByte s c).toInt :=
  Strings.indexByteGo_isFirstIndex (str s) c

/-- Go `bytes.Count(s, sep)`. -/
def count (s sep : Slice UInt8) : Int64 := Strings.countGo (str s) (str sep)

/-- Go `bytes.TrimSpace(s)`. -/
def trimSpace (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimSpace (str s))

/-- Go `bytes.TrimPrefix(s, prefix)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:880–885](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L880-L885) -/
def trimPrefix (s pre : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimPrefix (str s) (str pre))

/-- Go `bytes.TrimSuffix(s, suffix)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:889–894](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L889-L894) -/
def trimSuffix (s suf : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimSuffix (str s) (str suf))

/-- Go `bytes.Trim(s, cutset)`. The cutset is a string in Go. -/
def trim (s : Slice UInt8) (cutset : GoString) : Slice UInt8 := GoString.toSlice (Strings.trim (str s) cutset)

/-- Go `bytes.TrimLeft(s, cutset)`. -/
def trimLeft (s : Slice UInt8) (cutset : GoString) : Slice UInt8 :=
  GoString.toSlice (Strings.trimLeft (str s) cutset)

/-- Go `bytes.TrimRight(s, cutset)`. -/
def trimRight (s : Slice UInt8) (cutset : GoString) : Slice UInt8 :=
  GoString.toSlice (Strings.trimRight (str s) cutset)

/-- Go `bytes.Split(s, sep)` as a slice, for contracts. It is the result of
the call when the call does not panic. -/
def splitSlice (s sep : Slice UInt8) : Slice (Slice UInt8) :=
  mapSlice GoString.toSlice (Strings.splitSlice (str s) (str sep))

/-- Go `bytes.Fields(s)`. -/
def fieldsSlice (s : Slice UInt8) : Slice (Slice UInt8) := mapSlice GoString.toSlice (Strings.fieldsSlice (str s))

/-- The elements of a `[][]byte`, as strings. -/
def strs (elems : Slice (Slice UInt8)) : List GoString := elems.data.toList.map str

/-- The sum of the lengths of the elements. -/
def sizes (elems : Slice (Slice UInt8)) : Nat := Strings.sizes (strs elems)

/-- Go `bytes.Join(s, sep)`, for contracts: the result when it does not panic. -/
def join (elems : Slice (Slice UInt8)) (sep : Slice UInt8) : Slice UInt8 :=
  GoString.toSlice (Strings.join (strs elems) (str sep))

/-- Go `bytes.ToLower(s)`. -/
def toLower (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.toLower (str s))

/-- Go `bytes.ToUpper(s)`. -/
def toUpper (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.toUpper (str s))

/-- Go `bytes.EqualFold(s, t)`. -/
def equalFold (s t : Slice UInt8) : Bool := Strings.equalFold (str s) (str t)

@[simp, go_simp] theorem sizes_ofList (l : List (Slice UInt8)) (h : l.length < 2 ^ 63) :
    sizes (Slice.ofList l h) = (l.map Slice.size).sum := by
  simp [sizes, strs, Strings.sizes, Slice.ofList, Function.comp_def]

theorem length_strs (elems : Slice (Slice UInt8)) : (strs elems).length = elems.size := by
  simp [strs]

end Bytes

/-! ## The models that the translator calls

Each model calls the model of the `strings` function, so the spec of that
function gives the spec here. -/

namespace Std

open Bytes (str)

/-- Go `bytes.Equal(a, b)`. -/
def bytesEqual (a b : Slice UInt8) : GoM Bool := pure (Bytes.equal a b)

@[spec] theorem bytesEqual_spec (a b : Slice UInt8) :
    ⦃ True ⦄ bytesEqual a b
    ⦃ fun r => r = Bytes.equal a b ∧ r = Bytes.equal b a ∧
        (r = true ↔ a.data.toList = b.data.toList) ∧ (r = true → a.size = b.size) ⦄ := by
  have h1 := Bytes.equal_comm a b
  have h2 := Bytes.equal_iff a b
  have h3 := Bytes.equal_size a b
  vcgen [bytesEqual]
  all_goals first
    | exact h1
    | exact h2
    | exact h3 ‹_›

/-- Go `bytes.Compare(a, b)`. -/
def bytesCompare (a b : Slice UInt8) : GoM GoInt := pure (Bytes.compare a b)

@[spec] theorem bytesCompare_spec (a b : Slice UInt8) :
    ⦃ True ⦄ bytesCompare a b
    ⦃ fun r => r = Bytes.compare a b ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 1 ∧
        r.toInt = - (Bytes.compare b a).toInt ∧
        (r.toInt = 0 ↔ Bytes.equal a b = true) ∧
        (r.toInt = -1 ↔ GoString.ofSlice a < GoString.ofSlice b) ⦄ := by
  have hr := Bytes.cmpList_range a.data.toList b.data.toList
  have hs : (Bytes.compare a b).toInt = - (Bytes.compare b a).toInt := by
    rw [Bytes.toInt_compare, Bytes.toInt_compare, Bytes.cmpList_swap]
  have hz : (Bytes.compare a b).toInt = 0 ↔ Bytes.equal a b = true := by
    rw [Bytes.toInt_compare, Bytes.cmpList_eq_zero]; exact (Bytes.equal_iff a b).symm
  have hn : (Bytes.compare a b).toInt = -1 ↔ GoString.ofSlice a < GoString.ofSlice b := by
    rw [Bytes.toInt_compare, Bytes.cmpList_neg_iff]; exact Iff.rfl
  have h1 : -1 ≤ (Bytes.compare a b).toInt := by rw [Bytes.toInt_compare]; exact hr.1
  have h2 : (Bytes.compare a b).toInt ≤ 1 := by rw [Bytes.toInt_compare]; exact hr.2
  vcgen [bytesCompare]
  all_goals first
    | exact h1
    | exact h2
    | exact hs
    | exact hz
    | exact hn

/-- Go `bytes.HasPrefix(s, prefix)`: `strings.HasPrefix` on the bytes. -/
def bytesHasPrefix (s pre : Slice UInt8) : GoM Bool := stringsHasPrefix (str s) (str pre)

@[spec] theorem bytesHasPrefix_spec (s pre : Slice UInt8) :
    ⦃ True ⦄ bytesHasPrefix s pre
    ⦃ fun r => r = Bytes.hasPrefix s pre ∧ (r = true ↔ ∃ t, s.data.toList = pre.data.toList ++ t) ∧
        (r = true → pre.size ≤ s.size) ⦄ := by
  have h1 := Strings.hasPrefix_iff (str s) (str pre)
  have h2 := Strings.hasPrefix_size (str s) (str pre)
  vcgen [bytesHasPrefix, stringsHasPrefix]
  all_goals first
    | exact h1
    | exact h2 ‹_›
    | rfl

/-- Go `bytes.HasSuffix(s, suffix)`: `strings.HasSuffix` on the bytes. -/
def bytesHasSuffix (s suf : Slice UInt8) : GoM Bool := stringsHasSuffix (str s) (str suf)

@[spec] theorem bytesHasSuffix_spec (s suf : Slice UInt8) :
    ⦃ True ⦄ bytesHasSuffix s suf
    ⦃ fun r => r = Bytes.hasSuffix s suf ∧ (r = true ↔ ∃ t, s.data.toList = t ++ suf.data.toList) ∧
        (r = true → suf.size ≤ s.size) ⦄ := by
  have h1 := Strings.hasSuffix_iff (str s) (str suf)
  have h2 := Strings.hasSuffix_size (str s) (str suf)
  vcgen [bytesHasSuffix, stringsHasSuffix]
  all_goals first
    | exact h1
    | exact h2 ‹_›
    | rfl

/-- Go `bytes.Contains(s, sub)`: `strings.Contains` on the bytes. -/
def bytesContains (s sub : Slice UInt8) : GoM Bool := stringsContains (str s) (str sub)

@[spec] theorem bytesContains_spec (s sub : Slice UInt8) :
    ⦃ True ⦄ bytesContains s sub
    ⦃ fun r => r = Bytes.contains s sub ∧
        (r = true ↔ ∃ a b, s.data.toList = a ++ sub.data.toList ++ b) ∧
        (r = true → sub.size ≤ s.size) ∧ (r = true ↔ 0 ≤ (Bytes.index s sub).toInt) ⦄ := by
  have h1 := Strings.contains_iff (str s) (str sub)
  have h2 := Strings.contains_size (str s) (str sub)
  have h3 := Strings.contains_iff_indexGo (str s) (str sub)
  vcgen [bytesContains, stringsContains]
  all_goals first
    | exact h1
    | exact h2 ‹_›
    | exact h3
    | rfl

/-- Go `bytes.Index(s, sep)`: `strings.Index` on the bytes. -/
def bytesIndex (s sep : Slice UInt8) : GoM GoInt := stringsIndex (str s) (str sep)

@[spec] theorem bytesIndex_spec (s sep : Slice UInt8) :
    ⦃ True ⦄ bytesIndex s sep
    ⦃ fun r => r = Bytes.index s sep ∧ -1 ≤ r.toInt ∧
        (0 ≤ r.toInt → r.toInt + sep.size ≤ s.size) ∧
        Strings.IsFirstIndex s.data.toList sep.data.toList r.toInt ⦄ := by
  have ⟨h1, h2⟩ := Strings.indexGo_spec (str s) (str sep)
  vcgen [bytesIndex, stringsIndex]
  all_goals first
    | exact Bytes.index_isFirstIndex s sep
    | exact h1
    | exact h2 ‹_›
    | rfl

/-- Go `bytes.LastIndex(s, sep)`: `strings.LastIndex` on the bytes. -/
def bytesLastIndex (s sep : Slice UInt8) : GoM GoInt := stringsLastIndex (str s) (str sep)

@[spec] theorem bytesLastIndex_spec (s sep : Slice UInt8) :
    ⦃ True ⦄ bytesLastIndex s sep
    ⦃ fun r => r = Bytes.lastIndex s sep ∧ -1 ≤ r.toInt ∧
        (0 ≤ r.toInt → r.toInt + sep.size ≤ s.size) ∧
        Strings.IsLastIndex s.data.toList sep.data.toList r.toInt ⦄ := by
  have ⟨h1, h2⟩ := Strings.lastIndexGo_spec (str s) (str sep)
  vcgen [bytesLastIndex, stringsLastIndex]
  all_goals first
    | exact Bytes.lastIndex_isLastIndex s sep
    | exact h1
    | exact (h2 ‹_›).1
    | rfl

/-- Go `bytes.IndexByte(b, c)`: `strings.IndexByte` on the bytes. -/
def bytesIndexByte (s : Slice UInt8) (c : UInt8) : GoM GoInt := stringsIndexByte (str s) c

@[spec] theorem bytesIndexByte_spec (s : Slice UInt8) (c : UInt8) :
    ⦃ True ⦄ bytesIndexByte s c
    ⦃ fun r => r = Bytes.indexByte s c ∧ -1 ≤ r.toInt ∧
        (0 ≤ r.toInt → r.toInt < s.size ∧ s.at! r.toInt.toNat = c) ∧
        Strings.IsFirstIndex s.data.toList [c] r.toInt ⦄ := by
  have ⟨h1, h2⟩ := Strings.indexByteGo_spec (str s) c
  vcgen [bytesIndexByte, stringsIndexByte]
  all_goals first
    | exact Bytes.indexByte_isFirstIndex s c
    | exact h1
    | exact (h2 ‹_›).1
    | exact (h2 ‹_›).2
    | rfl

/-- Go `bytes.Count(s, sep)`: `strings.Count` on the bytes. -/
def bytesCount (s sep : Slice UInt8) : GoM GoInt := stringsCount (str s) (str sep)

@[spec] theorem bytesCount_spec (s sep : Slice UInt8) :
    ⦃ True ⦄ bytesCount s sep
    ⦃ fun r => r = Bytes.count s sep ∧
        (sep.size ≠ 0 → 0 ≤ r.toInt ∧ r.toInt ≤ s.size) ∧
        (s.size + 1 < 2 ^ 63 → 0 ≤ r.toInt ∧ r.toInt ≤ s.size + 1) ⦄ := by
  have hA : sep.size ≠ 0 → 0 ≤ (Bytes.count s sep).toInt ∧ (Bytes.count s sep).toInt ≤ s.size := by
    intro h
    rw [Bytes.count, Strings.toInt_countGo' (str s) (str sep) h]
    have := (Strings.count_spec (str s) (str sep) h).2
    simp only [Bytes.size_str] at this
    omega
  have hB : s.size + 1 < 2 ^ 63 →
      0 ≤ (Bytes.count s sep).toInt ∧ (Bytes.count s sep).toInt ≤ s.size + 1 := by
    intro h
    rw [Bytes.count, Strings.toInt_countGo (str s) (str sep) h]
    have := Strings.count_le (str s) (str sep)
    simp only [Bytes.size_str] at this
    omega
  vcgen [bytesCount, stringsCount]
  all_goals first
    | exact (hA ‹_›).1
    | exact (hA ‹_›).2
    | exact (hB ‹_›).1
    | exact (hB ‹_›).2
    | rfl

/-- Go `bytes.TrimSpace(s)`: `strings.TrimSpace` on the bytes. -/
def bytesTrimSpace (s : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimSpace (str s)

@[spec] theorem bytesTrimSpace_spec (s : Slice UInt8) :
    ⦃ True ⦄ bytesTrimSpace s
    ⦃ fun r => r = Bytes.trimSpace s ∧ r.size ≤ s.size ∧
        Bytes.hasPrefix r (Slice.ofList [32]) = false ∧ Bytes.hasSuffix r (Slice.ofList [32]) = false ⦄ := by
  have h := Strings.trimSpace_size (str s)
  have hsp := Strings.trimSpace_space (str s)
  vcgen [bytesTrimSpace, stringsTrimSpace]
  all_goals first
    | exact h
    | exact hsp.1
    | exact hsp.2
    | rfl

/-- Go `bytes.TrimPrefix(s, prefix)`: `strings.TrimPrefix` on the bytes. -/
def bytesTrimPrefix (s pre : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimPrefix (str s) (str pre)

@[spec] theorem bytesTrimPrefix_spec (s pre : Slice UInt8) :
    ⦃ True ⦄ bytesTrimPrefix s pre
    ⦃ fun r => r = Bytes.trimPrefix s pre ∧
        (Bytes.hasPrefix s pre = true →
          pre.data.toList ++ r.data.toList = s.data.toList ∧ pre.size + r.size = s.size) ∧
        (Bytes.hasPrefix s pre = false → r = s) ∧ r.size ≤ s.size ⦄ := by
  have ⟨h1, h2⟩ := Strings.trimPrefix_spec (str s) (str pre)
  have h3 := Strings.trimPrefix_size (str s) (str pre)
  have h4 : (Strings.trimPrefix (str s) (str pre)).size ≤ s.size := by
    cases h : Strings.hasPrefix (str s) (str pre)
    · rw [h2 h]; exact Nat.le_refl _
    · have := h3 h; simp only [Bytes.size_str] at this; omega
  vcgen [bytesTrimPrefix, stringsTrimPrefix]
  all_goals first
    | exact h1 ‹_›
    | exact h3 ‹_›
    | exact h4
    | (show GoString.toSlice _ = _; rw [h2 ‹_›]; rfl)
    | rfl

/-- Go `bytes.TrimSuffix(s, suffix)`: `strings.TrimSuffix` on the bytes. -/
def bytesTrimSuffix (s suf : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimSuffix (str s) (str suf)

@[spec] theorem bytesTrimSuffix_spec (s suf : Slice UInt8) :
    ⦃ True ⦄ bytesTrimSuffix s suf
    ⦃ fun r => r = Bytes.trimSuffix s suf ∧
        (Bytes.hasSuffix s suf = true →
          r.data.toList ++ suf.data.toList = s.data.toList ∧ r.size + suf.size = s.size) ∧
        (Bytes.hasSuffix s suf = false → r = s) ∧ r.size ≤ s.size ⦄ := by
  have ⟨h1, h2⟩ := Strings.trimSuffix_spec (str s) (str suf)
  have h3 := Strings.trimSuffix_size (str s) (str suf)
  have h4 : (Strings.trimSuffix (str s) (str suf)).size ≤ s.size := by
    cases h : Strings.hasSuffix (str s) (str suf)
    · rw [h2 h]; exact Nat.le_refl _
    · have := h3 h; simp only [Bytes.size_str] at this; omega
  vcgen [bytesTrimSuffix, stringsTrimSuffix]
  all_goals first
    | exact h1 ‹_›
    | exact h3 ‹_›
    | exact h4
    | (show GoString.toSlice _ = _; rw [h2 ‹_›]; rfl)
    | rfl

/-- Go `bytes.Trim(s, cutset)`: `strings.Trim` on the bytes. -/
def bytesTrim (s : Slice UInt8) (cutset : GoString) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrim (str s) cutset

@[spec] theorem bytesTrim_spec (s : Slice UInt8) (cutset : GoString) :
    ⦃ True ⦄ bytesTrim s cutset
    ⦃ fun r => r = Bytes.trim s cutset ∧ r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ⦄ := by
  have h1 := Strings.trim_size (str s) cutset
  vcgen [bytesTrim, stringsTrim]
  all_goals first
    | exact h1
    | (show GoString.toSlice _ = _; simp [Strings.trim, ‹cutset.data.size = 0›]; rfl)
    | rfl

/-- Go `bytes.TrimLeft(s, cutset)`: `strings.TrimLeft` on the bytes. -/
def bytesTrimLeft (s : Slice UInt8) (cutset : GoString) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimLeft (str s) cutset

@[spec] theorem bytesTrimLeft_spec (s : Slice UInt8) (cutset : GoString) :
    ⦃ True ⦄ bytesTrimLeft s cutset
    ⦃ fun r => r = Bytes.trimLeft s cutset ∧ r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ⦄ := by
  have h1 := Strings.trimLeft_size (str s) cutset
  vcgen [bytesTrimLeft, stringsTrimLeft]
  all_goals first
    | exact h1
    | (show GoString.toSlice _ = _; simp [Strings.trimLeft, ‹cutset.data.size = 0›]; rfl)
    | rfl

/-- Go `bytes.TrimRight(s, cutset)`: `strings.TrimRight` on the bytes. -/
def bytesTrimRight (s : Slice UInt8) (cutset : GoString) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimRight (str s) cutset

@[spec] theorem bytesTrimRight_spec (s : Slice UInt8) (cutset : GoString) :
    ⦃ True ⦄ bytesTrimRight s cutset
    ⦃ fun r => r = Bytes.trimRight s cutset ∧ r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ⦄ := by
  have h1 := Strings.trimRight_size (str s) cutset
  vcgen [bytesTrimRight, stringsTrimRight]
  all_goals first
    | exact h1
    | (show GoString.toSlice _ = _; simp [Strings.trimRight, ‹cutset.data.size = 0›]; rfl)
    | rfl

theorem size_splitSlice (s sep : Slice UInt8) : (Bytes.splitSlice s sep).size ≤ s.size + 1 := by
  have hl := Strings.length_split (str s) (str sep)
  simp only [Bytes.splitSlice, Bytes.size_mapSlice, Strings.splitSlice]
  split
  · simpa [Slice.size] using hl
  · simp

/-- Go `bytes.Split(s, sep)`: `strings.Split` on the bytes. It panics when
it gets 2^63 parts, as Go does. -/
def bytesSplit (s sep : Slice UInt8) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsSplit (str s) (str sep)

@[spec] theorem bytesSplit_spec (s sep : Slice UInt8) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ bytesSplit s sep
    ⦃ fun r => r = Bytes.splitSlice s sep ∧ (sep.size ≠ 0 → 1 ≤ r.size) ∧ r.size ≤ s.size + 1 ⦄ := by
  have hl := Strings.length_split (str s) (str sep)
  have h1 := Strings.one_le_length_split (str s) (str sep)
  vcgen [bytesSplit, stringsSplit]
  case vc1 _ h => simp only [Bytes.splitSlice, Strings.splitSlice, dif_pos h]
  case vc2 _ _ hs => rw [Bytes.data_size_mapSlice]; exact h1 hs
  case vc3 => rw [Bytes.data_size_mapSlice]; exact hl
  case vc4 h0 h => exact absurd (Nat.lt_of_le_of_lt hl h0) h

/-- Go `bytes.Fields(s)`: `strings.Fields` on the bytes. -/
def bytesFields (s : Slice UInt8) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsFields (str s)

@[spec] theorem bytesFields_spec (s : Slice UInt8) :
    ⦃ True ⦄ bytesFields s
    ⦃ fun r => r = Bytes.fieldsSlice s ∧ r.size ≤ s.size ∧
        ∀ i : Int, 0 ≤ i ∧ i < r.size → 0 < (r.at! i.toNat).size ⦄ := by
  have he := Strings.fieldsSlice_eq (str s)
  have ⟨hl, hf⟩ := Strings.fields_spec (str s)
  have hs : (Strings.fieldsSlice (str s)).size ≤ s.size := by
    simp only [Slice.size, ← Array.length_toList, he]; exact hl
  have hi : ∀ i : Int, 0 ≤ i ∧ i < (Bytes.fieldsSlice s).size →
      0 < ((Bytes.fieldsSlice s).at! i.toNat).size := by
    intro i ⟨h0, hi⟩
    simp only [Bytes.fieldsSlice, Bytes.size_mapSlice] at hi ⊢
    have hi' : i.toNat < (Strings.fieldsSlice (str s)).data.size := by
      simp only [Slice.size] at hi; omega
    rw [Bytes.at!_mapSlice _ _ _ hi', Bytes.size_toSlice]
    have hm : (Strings.fieldsSlice (str s)).at! i.toNat ∈ Strings.fields (str s) := by
      rw [← he]
      simp only [Slice.at!]
      rw [getElem!_pos (Strings.fieldsSlice (str s)).data i.toNat hi']
      exact Array.getElem_mem_toList _
    have := (hf _ hm).1
    simp only [GoString.size] at *
    omega
  vcgen [bytesFields, stringsFields]
  all_goals first
    | (simp only [Bytes.size_mapSlice]; exact hs)
    | exact hi _ ‹_›
    | rfl

/-- Go `bytes.Join(s, sep)`: `strings.Join` on the bytes. It panics when the
length of the result is more than the largest `int`, as Go does. -/
def bytesJoin (elems : Slice (Slice UInt8)) (sep : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsJoin (Bytes.mapSlice str elems) (str sep)

@[spec] theorem bytesJoin_spec (elems : Slice (Slice UInt8)) (sep : Slice UInt8) :
    ⦃ (sep.size + 1) * elems.size + Bytes.sizes elems < 2 ^ 63 ⦄ bytesJoin elems sep
    ⦃ fun r => r = Bytes.join elems sep ∧
        r.size = sep.size * (elems.size - 1) + Bytes.sizes elems ⦄ := by
  have hl : (Bytes.mapSlice GoString.ofSlice elems).data.toList = Bytes.strs elems := by
    simp [Bytes.mapSlice, Bytes.strs]
  have ok := Strings.join_ok (Bytes.strs elems) (str sep)
  simp only [Bytes.length_strs, Bytes.size_str] at ok
  vcgen [bytesJoin, stringsJoin]
  case vc1 h hp => rw [hl] at hp; simp [(ok h).1] at hp
  case vc2 => rw [hl]; rfl
  case vc3 h _ => rw [hl]; exact (ok h).2.2

/-- Go `bytes.Repeat(b, count)`: `strings.Repeat` on the bytes. It panics
for a negative count and when the length of the result is more than the
largest `int`, as Go does. -/
def bytesRepeat (s : Slice UInt8) (count : GoInt) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsRepeat (str s) count

@[spec] theorem bytesRepeat_spec (s : Slice UInt8) (count : GoInt) :
    ⦃ 0 ≤ count.toInt ∧ (s.size * count.toInt.toNat < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ count.toInt < 2 ^ 31)) ⦄
    bytesRepeat s count
    ⦃ fun r => r.data.toList = Strings.repeatBytes (str s) count.toInt.toNat ∧
        r.size = s.size * count.toInt.toNat ∧ (r.size : Int) = s.size * count.toInt ⦄ := by
  vcgen [bytesRepeat]
  case vc1 h => exact h.1
  case vc2 h => exact h.2
  case vc3 _ r hr => exact hr.1
  case vc4 _ r hr => exact hr.2.1
  case vc5 _ r hr => exact hr.2.2

/-- Go `bytes.ToLower(s)`: `strings.ToLower` on the bytes. -/
def bytesToLower (s : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsToLower (str s)

@[spec] theorem bytesToLower_spec (s : Slice UInt8) :
    ⦃ True ⦄ bytesToLower s
    ⦃ fun r => r = Bytes.toLower s ∧
        (Strings.isAscii s.data.toList = true →
          r.data.toList = s.data.toList.map Strings.lowerByte ∧ r.size = s.size) ∧
        (s.size = 0 → r.size = 0) ⦄ := by
  have h := Strings.toLower_ascii (str s)
  have h0 : s.size = 0 → (Strings.toLower (str s)).size = 0 := by
    intro hs
    have ha : Strings.isAscii s.data.toList = true := by
      have : s.data.toList = [] := by simpa [Slice.size] using hs
      simp [this, Strings.isAscii]
    have := (h ha).2
    simp only [Bytes.size_str] at this
    omega
  vcgen [bytesToLower, stringsToLower]
  all_goals first
    | exact (h ‹_›).1
    | exact (h ‹_›).2
    | exact h0 ‹_›
    | rfl

/-- Go `bytes.ToUpper(s)`: `strings.ToUpper` on the bytes. -/
def bytesToUpper (s : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsToUpper (str s)

@[spec] theorem bytesToUpper_spec (s : Slice UInt8) :
    ⦃ True ⦄ bytesToUpper s
    ⦃ fun r => r = Bytes.toUpper s ∧
        (Strings.isAscii s.data.toList = true →
          r.data.toList = s.data.toList.map Strings.upperByte ∧ r.size = s.size) ∧
        (s.size = 0 → r.size = 0) ⦄ := by
  have h := Strings.toUpper_ascii (str s)
  have h0 : s.size = 0 → (Strings.toUpper (str s)).size = 0 := by
    intro hs
    have ha : Strings.isAscii s.data.toList = true := by
      have : s.data.toList = [] := by simpa [Slice.size] using hs
      simp [this, Strings.isAscii]
    have := (h ha).2
    simp only [Bytes.size_str] at this
    omega
  vcgen [bytesToUpper, stringsToUpper]
  all_goals first
    | exact (h ‹_›).1
    | exact (h ‹_›).2
    | exact h0 ‹_›
    | rfl

/-- Go `bytes.EqualFold(s, t)`: `strings.EqualFold` on the bytes. -/
def bytesEqualFold (s t : Slice UInt8) : GoM Bool := stringsEqualFold (str s) (str t)

@[spec] theorem bytesEqualFold_spec (s t : Slice UInt8) :
    ⦃ True ⦄ bytesEqualFold s t
    ⦃ fun r => r = Bytes.equalFold s t ∧ r = Bytes.equalFold t s ∧
        (Bytes.equal s t = true → r = true) ⦄ := by
  have he : Bytes.equal s t = true → str s = str t := by
    intro h
    apply GoString.ext'
    exact (Bytes.equal_iff s t).1 h
  have hc := Strings.equalFold_comm (str s) (str t)
  vcgen [bytesEqualFold, stringsEqualFold]
  all_goals first
    | exact hc
    | (rw [he ‹_›]; exact Strings.equalFold_self _)
    | rfl

end Std

end Go2Lean
