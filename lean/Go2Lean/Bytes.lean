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
space). The model represents nil and empty slices identically.

The differential test in `examples/textbytes` covers each operation.
`internal/diff/bytes_model_test.go` also compares complete nested slices,
malformed UTF-8, Unicode case conversion and the panic messages of Repeat.
The source links refer to Go 1.24.11. Case tables come from the repository's
Unicode 17.0.0 data, so mappings added after Go 1.24 can differ.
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

/-- Go `bytes.Equal(a, b)`: the same bytes. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:20–23](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L20-L23) -/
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

/-- Go `bytes.Compare(a, b)`: -1, 0 or 1, in the order of the bytes. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:28–30](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L28-L30) -/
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

/-- Go `bytes.Contains(s, sub)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:77–79](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L77-L79) -/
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

/-- Go `bytes.Count(s, sep)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:57–74](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L57-L74) -/
def count (s sep : Slice UInt8) : Int64 := Strings.countGo (str s) (str sep)

/-- Go `bytes.TrimSpace(s)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:1115–1151](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1115-L1151) -/
def trimSpace (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimSpace (str s))

/-- Go `bytes.TrimPrefix(s, prefix)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:880–885](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L880-L885) -/
def trimPrefix (s pre : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimPrefix (str s) (str pre))

/-- Go `bytes.TrimSuffix(s, suffix)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:889–894](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L889-L894) -/
def trimSuffix (s suf : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.trimSuffix (str s) (str suf))

/-- Go `bytes.Trim(s, cutset)`. The cutset is a string in Go. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:988–1003](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L988-L1003) -/
def trim (s : Slice UInt8) (cutset : GoString) : Slice UInt8 := GoString.toSlice (Strings.trim (str s) cutset)

/-- Go `bytes.TrimLeft(s, cutset)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:1007–1022](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1007-L1022) -/
def trimLeft (s : Slice UInt8) (cutset : GoString) : Slice UInt8 :=
  GoString.toSlice (Strings.trimLeft (str s) cutset)

/-- Go `bytes.TrimRight(s, cutset)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:1069–1080](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1069-L1080) -/
def trimRight (s : Slice UInt8) (cutset : GoString) : Slice UInt8 :=
  GoString.toSlice (Strings.trimRight (str s) cutset)

/-- Go `bytes.Split(s, sep)` as a slice, for contracts. It is the result of
the call when the call does not panic. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:439](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L439) -/
def splitSlice (s sep : Slice UInt8) : Slice (Slice UInt8) :=
  mapSlice GoString.toSlice (Strings.splitSlice (str s) (str sep))

/-- Go `bytes.Fields(s)`. Status: exact for the returned bytes under the slice sharing rules.
[Go 1.24.11, src/bytes/bytes.go:455–503](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L455-L503) -/
def fieldsSlice (s : Slice UInt8) : Slice (Slice UInt8) := mapSlice GoString.toSlice (Strings.fieldsSlice (str s))

/-- The elements of a `[][]byte`, as strings. -/
def strs (elems : Slice (Slice UInt8)) : List GoString := elems.data.toList.map str

/-- The sum of the lengths of the elements. -/
def sizes (elems : Slice (Slice UInt8)) : Nat := Strings.sizes (strs elems)

/-- Go `bytes.Join(s, sep)`, for contracts: the result when it does not panic. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:561–591](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L561-L591) -/
def join (elems : Slice (Slice UInt8)) (sep : Slice UInt8) : Slice UInt8 :=
  GoString.toSlice (Strings.join (strs elems) (str sep))

/-- Go `bytes.ToLower(s)`. Status: exact for Unicode 17.0.0 when the result fits.
[Go 1.24.11, src/bytes/bytes.go:724–750](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L724-L750) -/
def toLower (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.toLower (str s))

/-- Go `bytes.ToUpper(s)`. Status: exact for Unicode 17.0.0 when the result fits.
[Go 1.24.11, src/bytes/bytes.go:693–720](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L693-L720) -/
def toUpper (s : Slice UInt8) : Slice UInt8 := GoString.toSlice (Strings.toUpper (str s))

/-- Go `bytes.EqualFold(s, t)`. Status: exact for Unicode 17.0.0.
[Go 1.24.11, src/bytes/bytes.go:1221–1302](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1221-L1302) -/
def equalFold (s t : Slice UInt8) : Bool := Strings.equalFold (str s) (str t)

@[simp, go_simp] theorem sizes_ofList (l : List (Slice UInt8)) (h : l.length < 2 ^ 63) :
    sizes (Slice.ofList l h) = (l.map Slice.size).sum := by
  simp [sizes, strs, Strings.sizes, Slice.ofList, Function.comp_def]

theorem length_strs (elems : Slice (Slice UInt8)) : (strs elems).length = elems.size := by
  simp [strs]

/-- Count has a special case for an empty separator. The conversion to
Go int also covers the boundary where the rune count plus one wraps. -/
theorem count_eq (s sep : Slice UInt8) :
    count s sep = Int64.ofNat (if sep.data.size = 0 then (str s).runes.length + 1
      else (Strings.splitBytes (str s) (str sep)).length - 1) := by
  simp only [count, Strings.countGo, Strings.count, Strings.split, List.length_map]
  rfl

theorem trimSpace_data (s : Slice UInt8) :
    (trimSpace s).data.toList = Strings.trimSpaceBytes s.data.toList :=
  Strings.trimSpace_data (str s)

theorem trimLeft_data (s : Slice UInt8) (cutset : GoString) :
    (trimLeft s cutset).data.toList =
      if s.size = 0 ∨ cutset.size = 0 then s.data.toList
      else s.data.toList.drop (Strings.trimLeftIdx s.data (Strings.runeSet cutset) 0) :=
  Strings.trimLeft_data (str s) cutset

theorem trimRight_data (s : Slice UInt8) (cutset : GoString) :
    (trimRight s cutset).data.toList =
      if s.size = 0 ∨ cutset.size = 0 then s.data.toList
      else s.data.toList.take (Strings.trimRightEnd s.data (Strings.runeSet cutset)) :=
  Strings.trimRight_data (str s) cutset

theorem trim_eq (s : Slice UInt8) (cutset : GoString) :
    trim s cutset = trimLeft (trimRight s cutset) cutset :=
  congrArg GoString.toSlice (Strings.trim_eq (str s) cutset)

/-- Every field, including all bytes of malformed UTF-8. -/
theorem fields_data (s : Slice UInt8) :
    (fieldsSlice s).data.toList.map (·.data.toList) = Strings.fieldsBytes (str s) := by
  have h := Strings.fieldsAux_spec s.data.toList [] (by simp)
  simp only [fieldsSlice, mapSlice, Array.toList_map, Strings.fieldsSlice_eq, Strings.fields, List.map_map]
  conv => rhs; rw [← List.map_id (Strings.fieldsBytes (str s))]
  apply List.map_congr_left
  intro x hx
  have hl := (h.2 x hx).2.1
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hl
  exact GoString.ofBytes_data (Nat.lt_of_le_of_lt hl s.size_lt)

/-- Split returns all parts in order, including the empty parts around
a leading or trailing separator. -/
theorem splitSlice_data (s sep : Slice UInt8) (h : (Strings.split (str s) (str sep)).length < 2 ^ 63) :
    (splitSlice s sep).data.toList = (Strings.split (str s) (str sep)).map GoString.toSlice := by
  simp only [splitSlice, mapSlice, Array.toList_map, Strings.splitSlice, dite_eq_left h]

theorem split_intercalate (s sep : Slice UInt8) (h : s.size + 1 < 2 ^ 63) (hne : sep.size ≠ 0) :
    sep.data.toList.intercalate ((splitSlice s sep).data.toList.map (·.data.toList)) = s.data.toList := by
  rw [splitSlice_data s sep (Nat.lt_of_le_of_lt (Strings.length_split _ _) h), List.map_map]
  have hj := Strings.splitN_join (str s) (str sep) (-1) (by decide) hne
  rw [Strings.splitN_neg _ _ _ (by decide)] at hj
  exact hj

theorem join_data (elems : Slice (Slice UInt8)) (sep : Slice UInt8)
    (h : sep.size * (elems.size - 1) + sizes elems < 2 ^ 63) :
    (join elems sep).data.toList = sep.data.toList.intercalate (elems.data.toList.map (·.data.toList)) := by
  have hl : (Strings.joinBytes (strs elems) (str sep)).length < 2 ^ 63 := by
    rw [Strings.length_joinBytes, length_strs, size_str]
    exact h
  change (GoString.ofBytes (Strings.joinBytes (strs elems) (str sep))).data.toList = _
  rw [GoString.ofBytes_data hl]
  simp only [Strings.joinBytes, strs, List.map_map]
  rfl

/-- The byte slice version of Map starts with capacity len(s). Its
append operations must fit in a Go slice.
[Go 1.24.11, src/bytes/bytes.go:607–625](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L607-L625) -/
def caseFits (table : Array Nat) (s : Slice UInt8) : Bool :=
  Strings.isAscii s.data.toList || decide ((Strings.caseBytes table (str s)).length < 2 ^ 63)

theorem caseFits_of_size (table : Array Nat) (s : Slice UInt8) (h : 4 * s.size + 4 < 2 ^ 63) :
    caseFits table s = true := by
  have hb := Strings.caseBytes_bound table (str s)
  rw [size_str] at hb
  simp [caseFits, show (Strings.caseBytes table (str s)).length < 2 ^ 63 by omega]

theorem toLower_data (s : Slice UInt8) (h : caseFits CaseData.lower s = true) :
    (toLower s).data.toList =
      if Strings.isAscii s.data.toList then s.data.toList.map Strings.lowerByte
      else Strings.caseBytes CaseData.lower (str s) := by
  split
  · exact (Strings.toLower_ascii (str s) ‹_›).1
  · rename_i ha
    have hn : ¬ Strings.isAscii (str s).data.toList = true := ha
    simp only [caseFits, Bool.or_eq_true, decide_eq_true_eq] at h
    change (Strings.toLower (str s)).data.toList = _
    rw [Strings.toLower, ite_eq_right hn]
    exact GoString.ofBytes_data (h.resolve_left ha)

theorem toUpper_data (s : Slice UInt8) (h : caseFits CaseData.upper s = true) :
    (toUpper s).data.toList =
      if Strings.isAscii s.data.toList then s.data.toList.map Strings.upperByte
      else Strings.caseBytes CaseData.upper (str s) := by
  split
  · exact (Strings.toUpper_ascii (str s) ‹_›).1
  · rename_i ha
    have hn : ¬ Strings.isAscii (str s).data.toList = true := ha
    simp only [caseFits, Bool.or_eq_true, decide_eq_true_eq] at h
    change (Strings.toUpper (str s)).data.toList = _
    rw [Strings.toUpper, ite_eq_right hn]
    exact GoString.ofBytes_data (h.resolve_left ha)

theorem equalFold_ascii (s t : Slice UInt8) (hs : Strings.isAscii s.data.toList = true)
    (ht : Strings.isAscii t.data.toList = true) :
    equalFold s t = true ↔ s.data.toList.map Strings.lowerByte = t.data.toList.map Strings.lowerByte :=
  Strings.equalFold_ascii (str s) (str t) hs ht

theorem equalFold_unicode (s t : Slice UInt8)
    (h : ¬ (Strings.isAscii s.data.toList = true ∧ Strings.isAscii t.data.toList = true)) :
    equalFold s t = true ↔ (str s).runes.map (fun p => Strings.foldRune p.2) =
      (str t).runes.map (fun p => Strings.foldRune p.2) := by
  have hn : ¬ (Strings.isAscii (str s).data.toList = true ∧ Strings.isAscii (str t).data.toList = true) := h
  simp only [equalFold, Strings.equalFold, Bool.and_eq_true, ite_eq_right hn, beq_iff_eq]

/-- Go returns immediately for an empty slice, even at the largest count.
Do not materialize a list containing that many empty lists. -/
def repeatData (s : Slice UInt8) (n : Nat) : List UInt8 :=
  if s.data.size = 0 then [] else Strings.repeatBytes (str s) n

theorem repeatData_eq (s : Slice UInt8) (n : Nat) :
    repeatData s n = Strings.repeatBytes (str s) n := by
  unfold repeatData
  split
  · rename_i h
    symm
    apply List.length_eq_zero_iff.mp
    rw [Strings.length_repeatBytes, size_str]
    simp [Slice.size, h]
  · rfl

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
  case vc1 _ h => simp only [Bytes.splitSlice, Strings.splitSlice, dite_eq_left h]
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
  if Strings.joinPanics (Bytes.strs elems) (str sep) then throw (.panic "bytes: Join output length overflow")
  else pure (Bytes.join elems sep)

@[spec] theorem bytesJoin_spec (elems : Slice (Slice UInt8)) (sep : Slice UInt8) :
    ⦃ (sep.size + 1) * elems.size + Bytes.sizes elems < 2 ^ 63 ⦄ bytesJoin elems sep
    ⦃ fun r => r = Bytes.join elems sep ∧
        r.size = sep.size * (elems.size - 1) + Bytes.sizes elems ⦄ := by
  have ok := Strings.join_ok (Bytes.strs elems) (str sep)
  simp only [Bytes.length_strs, Bytes.size_str] at ok
  vcgen [bytesJoin]
  case vc1 h hp => simp [(ok h).1] at hp
  case vc2 h _ => exact (ok h).2.2

/-- Go `bytes.Repeat(b, count)`: `strings.Repeat` on the bytes. It panics
for a negative count and when the length of the result is more than the
largest `int`, as Go does. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:643–689](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L643-L689) -/
def bytesRepeat (s : Slice UInt8) (count : GoInt) : GoM (Slice UInt8) :=
  if count.toInt < 0 then throw (.panic "bytes: negative Repeat count")
  else if h : s.size * count.toInt.toNat < 2 ^ 63 then
    pure (Slice.ofList (Bytes.repeatData s count.toInt.toNat)
      (by simpa only [Bytes.repeatData_eq, Strings.length_repeatBytes, Bytes.size_str] using h))
  else throw (.panic "bytes: Repeat output length overflow")

@[spec] theorem bytesRepeat_spec (s : Slice UInt8) (count : GoInt) :
    ⦃ 0 ≤ count.toInt ∧ (s.size * count.toInt.toNat < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ count.toInt < 2 ^ 31)) ⦄
    bytesRepeat s count
    ⦃ fun r => r.data.toList = Strings.repeatBytes (str s) count.toInt.toNat ∧
        r.size = s.size * count.toInt.toNat ∧ (r.size : Int) = s.size * count.toInt ⦄ := by
  have hl := Strings.length_repeatBytes (str s) count.toInt.toNat
  rw [Bytes.size_str] at hl
  have hfit : s.size < 2 ^ 31 → count.toInt < 2 ^ 31 → s.size * count.toInt.toNat < 2 ^ 63 := by
    intro hs hc
    have : s.size * count.toInt.toNat ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    omega
  vcgen [bytesRepeat]
  all_goals try simp only [Slice.ofList, Bytes.repeatData_eq, List.toList_toArray, List.size_toArray, hl, Int.natCast_mul]
  all_goals first | omega | rw [Int.toNat_of_nonneg (by omega)]

/-- Go `bytes.ToLower(s)`: `strings.ToLower` on the bytes. -/
def bytesToLower (s : Slice UInt8) : GoM (Slice UInt8) :=
  if Bytes.caseFits CaseData.lower s then pure (Bytes.toLower s)
  else throw (.panic "growslice: len out of range")

@[spec] theorem bytesToLower_spec (s : Slice UInt8) :
    ⦃ 4 * s.size + 4 < 2 ^ 63 ⦄ bytesToLower s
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
  vcgen [bytesToLower]
  all_goals first
    | exact absurd (Bytes.caseFits_of_size CaseData.lower s ‹_›) ‹_›
    | exact (h ‹_›).1
    | exact (h ‹_›).2
    | exact h0 ‹_›
    | rfl

/-- Go `bytes.ToUpper(s)`: `strings.ToUpper` on the bytes. -/
def bytesToUpper (s : Slice UInt8) : GoM (Slice UInt8) :=
  if Bytes.caseFits CaseData.upper s then pure (Bytes.toUpper s)
  else throw (.panic "growslice: len out of range")

@[spec] theorem bytesToUpper_spec (s : Slice UInt8) :
    ⦃ 4 * s.size + 4 < 2 ^ 63 ⦄ bytesToUpper s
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
  vcgen [bytesToUpper]
  all_goals first
    | exact absurd (Bytes.caseFits_of_size CaseData.upper s ‹_›) ‹_›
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
