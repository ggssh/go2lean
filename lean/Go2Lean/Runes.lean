/-
Models of the `strings` and `bytes` functions that look for a rune or a byte (issue #60).
They read the runes of a string as `range` decodes them (`GoString.runesFrom`), or from the
end as `utf8.DecodeLastRuneInString` does (`Strings.lastRunesFrom`), as the Go code does.
Go's fast paths (a byte search for an ASCII rune or an ASCII set) give the same index: an
ASCII byte is always a rune of its own, and the encoding of a valid rune starts with a byte
that no other rune of the decoding covers.

| Go | Model |
|---|---|
| `strings.IndexRune(s, r)`, `strings.ContainsRune(s, r)` | `Std.stringsIndexRune`, `Std.stringsContainsRune` |
| `strings.IndexAny(s, chars)`, `strings.ContainsAny(s, chars)` | `Std.stringsIndexAny`, `Std.stringsContainsAny` |
| `strings.LastIndexAny(s, chars)`, `strings.LastIndexByte(s, c)` | `Std.stringsLastIndexAny`, `Std.stringsLastIndexByte` |
| `strings.Compare(a, b)`, `strings.Clone(s)` | `Std.stringsCompare`, `Std.stringsClone` |
| `strings.CutPrefix(s, prefix)`, `strings.CutSuffix(s, suffix)` | `Std.stringsCutPrefix`, `Std.stringsCutSuffix` |
| The same functions of `bytes` that give an index or a `bool` | `Std.bytesIndexRune` and the others |
-/
import Go2Lean.StringsFunc
import Go2Lean.Bytes

open Std.WP

namespace Go2Lean

namespace Strings

/-- The bounds of an index that `idxOpt` gives for a list of byte indices below `n`. -/
theorem idxOpt_bounds (o : Option Nat) (n : Nat) (hn : n < 2 ^ 63) (h : ∀ i, o = some i → i < n) :
    -1 ≤ (idxOpt o).toInt ∧ (idxOpt o).toInt < n := by
  cases o with
  | none => simp [idxOpt]; omega
  | some i =>
    have hi := h i rfl
    have : (Int64.ofNat i).toInt = i := Std.toInt_ofNat_lt _ (by omega)
    simp only [idxOpt, this]
    omega

theorem findRune_mem (p : Int32 → Bool) (l : List (Nat × Int32)) (i : Nat) (h : findRune p l = some i) :
    ∃ c, (i, c) ∈ l := by
  simp only [findRune, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x.2, List.mem_of_find?_eq_some hx⟩

/-- Go `strings.IndexRune(s, r)`: the byte index of the first rune of `s` that is `r`, or -1.
A byte that is not valid UTF-8 is the rune U+FFFD, so `IndexRune(s, utf8.RuneError)` finds
it; a rune that is not valid is never found. -/
def indexRuneGo (s : GoString) (r : Int32) : GoInt :=
  idxOpt (findRune (· == r) (GoString.runesFrom s.data 0))

/-- Go `strings.IndexAny(s, chars)`: the byte index of the first rune of `s` that is in
`chars`, or -1. -/
def indexAnyGo (s chars : GoString) : GoInt :=
  idxOpt (findRune (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (GoString.runesFrom s.data 0))

/-- Go `strings.LastIndexAny(s, chars)`: the byte index of the last rune of `s` (decoded from
the end) that is in `chars`, or -1. -/
def lastIndexAnyGo (s chars : GoString) : GoInt :=
  idxOpt (findRune (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (lastRunesFrom s.data s.data.size))

/-- Go `strings.LastIndexByte(s, c)`: the index of the last byte `c` of `s`, or -1. -/
def lastIndexByteGo (s : GoString) (c : UInt8) : GoInt :=
  idxOpt ((List.range s.data.size).reverse.find? (fun i => s.data.getD i 0 == c))

theorem indexRuneGo_bounds (s : GoString) (r : Int32) :
    -1 ≤ (indexRuneGo s r).toInt ∧ (indexRuneGo s r).toInt < s.size :=
  idxOpt_bounds _ _ s.size_lt fun i h => by
    obtain ⟨c, hc⟩ := findRune_mem _ _ i h
    exact (runesFrom_lt _ _ _ hc).2

theorem indexAnyGo_bounds (s chars : GoString) :
    -1 ≤ (indexAnyGo s chars).toInt ∧ (indexAnyGo s chars).toInt < s.size :=
  idxOpt_bounds _ _ s.size_lt fun i h => by
    obtain ⟨c, hc⟩ := findRune_mem _ _ i h
    exact (runesFrom_lt _ _ _ hc).2

theorem lastIndexAnyGo_bounds (s chars : GoString) :
    -1 ≤ (lastIndexAnyGo s chars).toInt ∧ (lastIndexAnyGo s chars).toInt < s.size :=
  idxOpt_bounds _ _ s.size_lt fun i h => by
    obtain ⟨c, hc⟩ := findRune_mem _ _ i h
    exact lastRunesFrom_lt _ _ _ hc

theorem lastIndexByteGo_bounds (s : GoString) (c : UInt8) :
    -1 ≤ (lastIndexByteGo s c).toInt ∧ (lastIndexByteGo s c).toInt < s.size :=
  idxOpt_bounds _ _ s.size_lt fun i h => by
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_reverse, List.mem_range] at this
    exact this

end Strings

namespace Std

/-- Go `strings.IndexRune(s, r)`. -/
def stringsIndexRune (s : GoString) (r : Int32) : GoM GoInt := pure (Strings.indexRuneGo s r)

@[spec] theorem stringsIndexRune_spec (s : GoString) (r : Int32) :
    ⦃ True ⦄ stringsIndexRune s r
    ⦃ fun x => x = Strings.indexRuneGo s r ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.indexRuneGo_bounds s r
  vcgen [stringsIndexRune]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `strings.ContainsRune(s, r)`. -/
def stringsContainsRune (s : GoString) (r : Int32) : GoM Bool :=
  pure (decide (0 ≤ (Strings.indexRuneGo s r).toInt))

@[spec] theorem stringsContainsRune_spec (s : GoString) (r : Int32) :
    ⦃ True ⦄ stringsContainsRune s r ⦃ fun x => x = decide (0 ≤ (Strings.indexRuneGo s r).toInt) ⦄ := by
  vcgen [stringsContainsRune]

/-- Go `strings.IndexAny(s, chars)`. -/
def stringsIndexAny (s chars : GoString) : GoM GoInt := pure (Strings.indexAnyGo s chars)

@[spec] theorem stringsIndexAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsIndexAny s chars
    ⦃ fun x => x = Strings.indexAnyGo s chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.indexAnyGo_bounds s chars
  vcgen [stringsIndexAny]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `strings.ContainsAny(s, chars)`. -/
def stringsContainsAny (s chars : GoString) : GoM Bool :=
  pure (decide (0 ≤ (Strings.indexAnyGo s chars).toInt))

@[spec] theorem stringsContainsAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsContainsAny s chars ⦃ fun x => x = decide (0 ≤ (Strings.indexAnyGo s chars).toInt) ⦄ := by
  vcgen [stringsContainsAny]

/-- Go `strings.LastIndexAny(s, chars)`. -/
def stringsLastIndexAny (s chars : GoString) : GoM GoInt := pure (Strings.lastIndexAnyGo s chars)

@[spec] theorem stringsLastIndexAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsLastIndexAny s chars
    ⦃ fun x => x = Strings.lastIndexAnyGo s chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.lastIndexAnyGo_bounds s chars
  vcgen [stringsLastIndexAny]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `strings.LastIndexByte(s, c)`. -/
def stringsLastIndexByte (s : GoString) (c : UInt8) : GoM GoInt := pure (Strings.lastIndexByteGo s c)

@[spec] theorem stringsLastIndexByte_spec (s : GoString) (c : UInt8) :
    ⦃ True ⦄ stringsLastIndexByte s c
    ⦃ fun x => x = Strings.lastIndexByteGo s c ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.lastIndexByteGo_bounds s c
  vcgen [stringsLastIndexByte]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `strings.Compare(a, b)`: -1, 0 or 1, by the bytes. -/
def stringsCompare (a b : GoString) : GoM GoInt := pure (Bytes.compare (GoString.toSlice a) (GoString.toSlice b))

@[spec] theorem stringsCompare_spec (a b : GoString) :
    ⦃ True ⦄ stringsCompare a b
    ⦃ fun r => r = Bytes.compare (GoString.toSlice a) (GoString.toSlice b) ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 1 ⦄ := by
  have hr := Bytes.cmpList_range (GoString.toSlice a).data.toList (GoString.toSlice b).data.toList
  vcgen [stringsCompare]
  all_goals (rw [Bytes.toInt_compare]; omega)

/-- Go `strings.Clone(s)`: the same bytes (in new memory, which a string value does not show). -/
def stringsClone (s : GoString) : GoM GoString := pure s

@[spec] theorem stringsClone_spec (s : GoString) : ⦃ True ⦄ stringsClone s ⦃ fun r => r = s ⦄ := by
  vcgen [stringsClone]

/-- Go `strings.CutPrefix(s, prefix)`: `s` without the prefix and true, or `s` and false. -/
def stringsCutPrefix (s pre : GoString) : GoM (GoString × Bool) :=
  pure (Strings.trimPrefix s pre, Strings.hasPrefix s pre)

@[spec] theorem stringsCutPrefix_spec (s pre : GoString) :
    ⦃ True ⦄ stringsCutPrefix s pre
    ⦃ fun r => r = (Strings.trimPrefix s pre, Strings.hasPrefix s pre) ⦄ := by
  vcgen [stringsCutPrefix]

/-- Go `strings.CutSuffix(s, suffix)`: `s` without the suffix and true, or `s` and false. -/
def stringsCutSuffix (s suf : GoString) : GoM (GoString × Bool) :=
  pure (Strings.trimSuffix s suf, Strings.hasSuffix s suf)

@[spec] theorem stringsCutSuffix_spec (s suf : GoString) :
    ⦃ True ⦄ stringsCutSuffix s suf
    ⦃ fun r => r = (Strings.trimSuffix s suf, Strings.hasSuffix s suf) ⦄ := by
  vcgen [stringsCutSuffix]

/-- Go `bytes.IndexRune(s, r)`. -/
def bytesIndexRune (s : Slice UInt8) (r : Int32) : GoM GoInt := stringsIndexRune (Bytes.str s) r

@[spec] theorem bytesIndexRune_spec (s : Slice UInt8) (r : Int32) :
    ⦃ True ⦄ bytesIndexRune s r
    ⦃ fun x => x = Strings.indexRuneGo (Bytes.str s) r ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.indexRuneGo_bounds (Bytes.str s) r
  vcgen [bytesIndexRune, stringsIndexRune]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `bytes.ContainsRune(s, r)`. -/
def bytesContainsRune (s : Slice UInt8) (r : Int32) : GoM Bool := stringsContainsRune (Bytes.str s) r

@[spec] theorem bytesContainsRune_spec (s : Slice UInt8) (r : Int32) :
    ⦃ True ⦄ bytesContainsRune s r ⦃ fun x => x = decide (0 ≤ (Strings.indexRuneGo (Bytes.str s) r).toInt) ⦄ := by
  vcgen [bytesContainsRune, stringsContainsRune]

/-- Go `bytes.IndexAny(s, chars)`: `chars` is a string. -/
def bytesIndexAny (s : Slice UInt8) (chars : GoString) : GoM GoInt := stringsIndexAny (Bytes.str s) chars

@[spec] theorem bytesIndexAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesIndexAny s chars
    ⦃ fun x => x = Strings.indexAnyGo (Bytes.str s) chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.indexAnyGo_bounds (Bytes.str s) chars
  vcgen [bytesIndexAny, stringsIndexAny]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `bytes.ContainsAny(s, chars)`. -/
def bytesContainsAny (s : Slice UInt8) (chars : GoString) : GoM Bool := stringsContainsAny (Bytes.str s) chars

@[spec] theorem bytesContainsAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesContainsAny s chars ⦃ fun x => x = decide (0 ≤ (Strings.indexAnyGo (Bytes.str s) chars).toInt) ⦄ := by
  vcgen [bytesContainsAny, stringsContainsAny]

/-- Go `bytes.LastIndexAny(s, chars)`. -/
def bytesLastIndexAny (s : Slice UInt8) (chars : GoString) : GoM GoInt := stringsLastIndexAny (Bytes.str s) chars

@[spec] theorem bytesLastIndexAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesLastIndexAny s chars
    ⦃ fun x => x = Strings.lastIndexAnyGo (Bytes.str s) chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.lastIndexAnyGo_bounds (Bytes.str s) chars
  vcgen [bytesLastIndexAny, stringsLastIndexAny]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

/-- Go `bytes.LastIndexByte(s, c)`. -/
def bytesLastIndexByte (s : Slice UInt8) (c : UInt8) : GoM GoInt := stringsLastIndexByte (Bytes.str s) c

@[spec] theorem bytesLastIndexByte_spec (s : Slice UInt8) (c : UInt8) :
    ⦃ True ⦄ bytesLastIndexByte s c
    ⦃ fun x => x = Strings.lastIndexByteGo (Bytes.str s) c ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ⦄ := by
  have := Strings.lastIndexByteGo_bounds (Bytes.str s) c
  vcgen [bytesLastIndexByte, stringsLastIndexByte]
  all_goals first
    | exact ⟨rfl, this⟩
    | exact this
    | exact this.1
    | exact this.2
    | rfl

end Std

end Go2Lean
