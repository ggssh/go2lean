/-
More models of Go string functions (issue #41): the other common functions
of `strings` and `strconv`, and the conversions between strings and runes.

| Go | Model |
|---|---|
| `strings.SplitN(s, sep, n)` | `Std.stringsSplitN` (`Strings.splitN`) |
| `strings.Replace(s, old, new, n)` | `Std.stringsReplace` (`Strings.replace`) |
| `strings.ReplaceAll(s, old, new)` | `Std.stringsReplaceAll` (`Strings.replaceAll`) |
| `strings.Count(s, substr)` | `Std.stringsCount` (`Strings.countGo`) |
| `strings.LastIndex(s, substr)` | `Std.stringsLastIndex` (`Strings.lastIndexGo`) |
| `strings.IndexByte(s, c)` | `Std.stringsIndexByte` (`Strings.indexByteGo`) |
| `strings.Repeat(s, count)` | `Std.stringsRepeat` (`Strings.repeatBytes`) |
| `strings.Fields(s)` | `Std.stringsFields` (`Strings.fields`) |
| `strings.ToValidUTF8(s, repl)` | `Std.stringsToValidUTF8` (`Strings.toValidUTF8`) |
| `strings.ToUpper(s)` | `Std.stringsToUpper` (`Strings.toUpper`) |
| `strings.EqualFold(s, t)` | `Std.stringsEqualFold` (`Strings.equalFold`) |
| `strings.Trim(s, cutset)` | `Std.stringsTrim` (`Strings.trim`) |
| `strings.TrimLeft(s, cutset)` | `Std.stringsTrimLeft` (`Strings.trimLeft`) |
| `strings.TrimRight(s, cutset)` | `Std.stringsTrimRight` (`Strings.trimRight`) |
| `strconv.FormatInt(i, base)` | `Std.strconvFormatInt` (`Strconv.formatInt`) |
| `strconv.FormatUint(u, base)` | `Std.strconvFormatUint` (`Strconv.formatUint`) |
| `strconv.ParseBool(s)` | `Std.strconvParseBool` (`Strconv.parseBool`) |
| `strconv.FormatBool(b)` | `Std.strconvFormatBool` (`Strconv.formatBool`) |
| `[]rune(s)` | `GoString.toRunesM` (`GoString.toRunes`) |
| `string(runes)` | `GoString.ofRunes` |
| `string(r)` for a rune `r` | `GoString.ofRuneM` (`GoString.ofRune`) |

Base 0 of `strconv.ParseUint` and `strconv.ParseInt` is in
`Strconv.parseUintCore` (`lean/Go2Lean/Strings.lean`), with its spec here.

Unicode 17 case conversion and simple folding use Go2Lean.CaseData.
-/
import Go2Lean.Strings
import Go2Lean.Slices

open Std.WP

namespace Go2Lean

/-- Two strings with the same bytes are equal. -/
theorem GoString.ext' {a b : GoString} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  simp only [GoString.mk.injEq]
  exact Array.ext' h

/-- A string from its own bytes is the same string. -/
theorem GoString.ofBytes_self (s : GoString) : GoString.ofBytes s.data.toList = s := by
  apply GoString.ext'
  exact GoString.ofBytes_data (by simpa using s.size_lt)

namespace Strings

/-! ### SplitN -/

/-- `splitAux` with at most `m` cuts: after `m` cuts, the rest is the last
part, as Go's `genSplit` gives it for `n = m + 1`. -/
def splitNAux (sep : List UInt8) : List UInt8 → Nat → List UInt8 → Nat → List (List UInt8)
  | [], _, cur, _ => [cur.reverse]
  | _ :: rest, skip + 1, cur, m => splitNAux sep rest skip cur m
  | c :: rest, 0, cur, 0 => [cur.reverse ++ c :: rest]
  | c :: rest, 0, cur, m + 1 =>
    if sep.isPrefixOf (c :: rest) then cur.reverse :: splitNAux sep rest (sep.length - 1) [] m
    else splitNAux sep rest 0 (c :: cur) (m + 1)

theorem splitNAux_ne_nil (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) :
    splitNAux sep l k cur m ≠ [] := by
  induction l generalizing k cur m with
  | nil => simp [splitNAux]
  | cons c rest ih =>
    cases k with
    | succ k => simp only [splitNAux]; exact ih _ _ _
    | zero =>
      cases m with
      | zero => simp [splitNAux]
      | succ m =>
        simp only [splitNAux]
        split
        · simp
        · exact ih _ _ _

theorem length_splitNAux (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) :
    (splitNAux sep l k cur m).length ≤ l.length + 1 := by
  induction l generalizing k cur m with
  | nil => simp [splitNAux]
  | cons c rest ih =>
    cases k with
    | succ k => have := ih k cur m; simp only [splitNAux, List.length_cons]; omega
    | zero =>
      cases m with
      | zero => simp [splitNAux]
      | succ m =>
        simp only [splitNAux]
        split
        · have := ih (sep.length - 1) [] m; simp only [List.length_cons]; omega
        · have := ih 0 (c :: cur) (m + 1); simp only [List.length_cons]; omega

/-- With enough cuts, `splitNAux` is `splitAux`. -/
theorem splitNAux_eq (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) (hm : l.length ≤ m) :
    splitNAux sep l k cur m = splitAux sep l k cur := by
  induction l generalizing k cur m with
  | nil => simp [splitNAux, splitAux]
  | cons c rest ih =>
    simp only [List.length_cons] at hm
    cases k with
    | succ k => simp only [splitNAux, splitAux]; exact ih _ _ _ (by omega)
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [splitNAux, splitAux]
      split
      · rw [ih _ _ _ (by omega)]
      · rw [ih _ _ _ (by omega)]

/-- The parts with the separator between them give the string back. -/
theorem intercalate_splitNAux (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) (hs : sep ≠ []) :
    sep.intercalate (splitNAux sep l k cur m) = cur.reverse ++ l.drop k := by
  induction l generalizing k cur m with
  | nil => simp [splitNAux]
  | cons c rest ih =>
    cases k with
    | succ k => simp only [splitNAux, List.drop_succ_cons]; exact ih _ _ _
    | zero =>
      cases m with
      | zero => simp [splitNAux]
      | succ m =>
        simp only [splitNAux]
        split
        · rename_i hp
          obtain ⟨y, ys, hR⟩ := List.exists_cons_of_ne_nil (splitNAux_ne_nil sep rest (sep.length - 1) [] m)
          have hi := ih (sep.length - 1) [] m
          rw [hR] at hi ⊢
          rw [List.intercalate_cons_cons, hi]
          obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
          obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hs
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          simp
        · rw [ih]; simp

/-- The runes of `b` from byte `i`, each as its bytes, with at most `m`
cuts: Go's `explode` for `n = m + 1` parts. -/
def explodeN (b : Array UInt8) (i m : Nat) : List (List UInt8) :=
  if h : i < b.size then
    if m = 0 then [(b.extract i b.size).toList]
    else (b.extract i (i + max (GoString.decodeAt b i).2 1)).toList ::
      explodeN b (i + max (GoString.decodeAt b i).2 1) (m - 1)
  else []
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem length_explodeN (b : Array UInt8) (i m : Nat) : (explodeN b i m).length ≤ b.size - i := by
  rw [explodeN]
  split
  · split
    · simp; omega
    · have := length_explodeN b (i + max (GoString.decodeAt b i).2 1) (m - 1)
      have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
      simp only [List.length_cons]
      omega
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem explodeN_eq (b : Array UInt8) (i m : Nat) (hm : b.size - i ≤ m) : explodeN b i m = explodeFrom b i := by
  rw [explodeN, explodeFrom]
  split
  · rename_i h
    have h1 : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
    rw [if_neg (by omega), explodeN_eq b _ (m - 1) (by omega)]
  · rfl
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- The number of cuts of `strings.SplitN(s, sep, n)` for `n ≠ 0`: `n - 1`, or
as many as there are for `n < 0`. -/
def cutsOf (s : GoString) (n : Int) : Nat := if n < 0 then s.size else n.toNat - 1

/-- Go `strings.SplitN(s, sep, n)`, as lists of bytes. -/
def splitNBytes (s sep : GoString) (n : Int) : List (List UInt8) :=
  if n = 0 then []
  else if sep.data.size = 0 then explodeN s.data 0 (cutsOf s n)
  else splitNAux sep.data.toList s.data.toList 0 [] (cutsOf s n)

/-- Go `strings.SplitN(s, sep, n)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:291–333](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L291-L333) -/
def splitN (s sep : GoString) (n : Int) : List GoString := (splitNBytes s sep n).map GoString.ofBytes

theorem length_splitN (s sep : GoString) (n : Int) : (splitN s sep n).length ≤ s.size + 1 := by
  simp only [splitN, splitNBytes, List.length_map]
  split
  · simp
  · split
    · have := length_explodeN s.data 0 (cutsOf s n); simp only [GoString.size]; omega
    · have := length_splitNAux sep.data.toList s.data.toList 0 [] (cutsOf s n); simpa using this

/-- `strings.SplitN(s, sep, n)` as a slice, for specs. -/
def splitNSlice (s sep : GoString) (n : Int) : Slice GoString :=
  if h : (splitN s sep n).length < 2 ^ 63 then ⟨(splitN s sep n).toArray, by simpa using h⟩ else default

/-- `strings.SplitN` with `n < 0` is `strings.Split`. -/
theorem splitN_neg (s sep : GoString) (n : Int) (hn : n < 0) : splitN s sep n = split s sep := by
  simp only [splitN, split, splitNBytes, splitBytes, cutsOf, if_pos hn, if_neg (show n ≠ 0 by omega)]
  split
  · rw [explodeN_eq _ _ _ (by simp [GoString.size])]
  · rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])]

theorem le_sum_of_mem' {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem length_le_intercalate (sep : List UInt8) (L : List (List UInt8)) (x : List UInt8) (hx : x ∈ L) :
    x.length ≤ (sep.intercalate L).length := by
  rw [length_intercalate]
  have : x.length ≤ (L.map List.length).sum := le_sum_of_mem' (List.mem_map_of_mem hx)
  omega

/-- The parts of `strings.SplitN(s, sep, n)` (`n ≠ 0`, `sep` not empty), with
`sep` between them, give `s`: the bytes of `strings.Join`. -/
theorem splitN_join (s sep : GoString) (n : Int) (hn : n ≠ 0) (hs : sep.size ≠ 0) :
    joinBytes (splitN s sep n) sep = s.data.toList := by
  have hsep : sep.data.toList ≠ [] := by
    intro h; apply hs; simpa [GoString.size] using congrArg List.length h
  have hi := intercalate_splitNAux sep.data.toList s.data.toList 0 [] (cutsOf s n) hsep
  simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hi
  have hb := s.size_lt
  simp only [joinBytes, splitN, splitNBytes, if_neg hn, if_neg (show ¬ sep.data.size = 0 from hs),
    List.map_map]
  have : List.map ((·.data.toList) ∘ GoString.ofBytes) (splitNAux sep.data.toList s.data.toList 0 [] (cutsOf s n))
      = splitNAux sep.data.toList s.data.toList 0 [] (cutsOf s n) := by
    conv => rhs; rw [← List.map_id (splitNAux _ _ _ _ _)]
    apply List.map_congr_left
    intro x hx
    have := length_le_intercalate sep.data.toList _ x hx
    rw [hi] at this
    simp only [Function.comp, id]
    exact GoString.ofBytes_data (by simp at this; omega)
  rw [this, hi]

/-! ### Replace -/

/-- Go `strings.Replace` with an empty `old`: `new` before each of the first
`k` runes from byte `i`, and after the last rune if `k` is more than the
number of runes. -/
def replaceEmpty (new : List UInt8) (b : Array UInt8) (i k : Nat) : List UInt8 :=
  if k = 0 then (b.extract i b.size).toList
  else if h : i < b.size then
    new ++ (b.extract i (i + max (GoString.decodeAt b i).2 1)).toList ++
      replaceEmpty new b (i + max (GoString.decodeAt b i).2 1) (k - 1)
  else new
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem length_replaceEmpty (new : List UInt8) (b : Array UInt8) (i k : Nat) :
    (replaceEmpty new b i k).length ≤ (b.size - i) + new.length * (b.size - i + 1) := by
  rw [replaceEmpty]
  split
  · simp
  · split
    · rename_i _ h
      have h1 : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
      have ih := length_replaceEmpty new b (i + max (GoString.decodeAt b i).2 1) (k - 1)
      generalize max (GoString.decodeAt b i).2 1 = w at *
      simp only [List.length_append, Array.length_toList, Array.size_extract]
      have : new.length * (b.size - (i + w) + 1) + new.length ≤ new.length * (b.size - i + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · have : new.length ≤ new.length * (b.size - i + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- The number of replacements of `strings.Replace(s, old, new, n)` for a
non-empty `old`, at most: `n`, or all for `n < 0`. -/
def replaceCuts (s : GoString) (n : Int) : Nat := if n < 0 then s.size else n.toNat

/-- Go `strings.Replace(s, old, new, n)`, as bytes. -/
def replaceBytes (s old new : GoString) (n : Int) : List UInt8 :=
  if old = new ∨ n = 0 then s.data.toList
  else if old.data.size = 0 then replaceEmpty new.data.toList s.data 0 (if n < 0 then s.size + 1 else n.toNat)
  else new.data.toList.intercalate (splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n))

/-- Go `strings.Replace(s, old, new, n)`, for specs: the result when it does
not panic. Status: exact.
[Go 1.24.11, src/strings/strings.go:1141–1173](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1141-L1173) -/
def replace (s old new : GoString) (n : Int) : GoString := GoString.ofBytes (replaceBytes s old new n)

/-- Go `strings.ReplaceAll(s, old, new)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:1180–1182](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1180-L1182) -/
def replaceAll (s old new : GoString) : GoString := replace s old new (-1)

theorem length_intercalate_le (sep : List UInt8) (L : List (List UInt8)) (S : Nat)
    (hL : L.length ≤ S + 1) (hsum : (L.map List.length).sum ≤ S) :
    (sep.intercalate L).length ≤ S + sep.length * S := by
  rw [length_intercalate]
  have : sep.length * (L.length - 1) ≤ sep.length * S := Nat.mul_le_mul_left _ (by omega)
  omega

theorem length_replaceBytes (s old new : GoString) (n : Int) :
    (replaceBytes s old new n).length ≤ (s.size + 1) * (new.size + 1) := by
  have key : s.size + new.size * (s.size + 1) ≤ (s.size + 1) * (new.size + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm new.size s.size]; omega
  simp only [replaceBytes]
  split
  · simp only [Array.length_toList]; simp only [GoString.size] at *; omega
  · split
    · have := length_replaceEmpty new.data.toList s.data 0 (if n < 0 then s.size + 1 else n.toNat)
      simp only [Nat.sub_zero, Array.length_toList] at this
      simp only [GoString.size] at *
      omega
    · rename_i h1 h2
      have hsep : old.data.toList ≠ [] := by
        intro h; apply h2; simpa using congrArg List.length h
      have hi := intercalate_splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n) hsep
      simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hi
      have hlen := length_splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n)
      have hs := congrArg List.length hi
      rw [length_intercalate] at hs
      have := length_intercalate_le new.data.toList (splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n))
        s.size (by simpa [GoString.size] using hlen) (by simp only [Array.length_toList] at hs; simp only [GoString.size]; omega)
      have : new.size * s.size ≤ new.size * (s.size + 1) := Nat.mul_le_mul_left _ (by omega)
      simp only [Array.length_toList, GoString.size] at *
      omega

/-- The bytes of the result, when the length is less than 2^63. -/
theorem replace_data (s old new : GoString) (n : Int) (h : (s.size + 1) * (new.size + 1) < 2 ^ 63) :
    (replace s old new n).data.toList = replaceBytes s old new n :=
  GoString.ofBytes_data (by have := length_replaceBytes s old new n; omega)

/-- `strings.Replace` with `n = 0` gives `s`. -/
theorem replace_zero (s old new : GoString) : replace s old new 0 = s := by
  simp [replace, replaceBytes, GoString.ofBytes_self]

/-- `strings.Replace` with a non-empty `old`: there are parts `P` such that
`s` is `P` with `old` between them, and the result is `P` with `new` between
them. There are at most `n + 1` parts for `n ≥ 0`. -/
theorem replace_parts (s old new : GoString) (n : Int) (hold : old.size ≠ 0)
    (h : (s.size + 1) * (new.size + 1) < 2 ^ 63) :
    ∃ P : List (List UInt8), s.data.toList = old.data.toList.intercalate P ∧
      (replace s old new n).data.toList = new.data.toList.intercalate P ∧
      1 ≤ P.length ∧ P.length ≤ s.size + 1 ∧ (0 ≤ n → P.length ≤ n + 1) := by
  rw [replace_data s old new n h]
  have hsep : old.data.toList ≠ [] := by
    intro h; apply hold; simpa [GoString.size] using congrArg List.length h
  simp only [replaceBytes]
  split
  · rename_i hc
    refine ⟨[s.data.toList], by simp, ?_, by simp, by simp, fun _ => by simp; omega⟩
    rcases hc with hc | hc
    · subst hc; simp
    · simp
  · rename_i hc
    try rw [if_neg (show ¬ old.data.size = 0 from hold)]
    have hi := intercalate_splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n) hsep
    simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hi
    refine ⟨_, hi.symm, rfl, ?_, by simpa [GoString.size] using length_splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n), ?_⟩
    · have := splitNAux_ne_nil old.data.toList s.data.toList 0 [] (replaceCuts s n)
      cases hL : splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n) with
      | nil => exact absurd hL this
      | cons _ _ => simp
    · intro hn
      have : replaceCuts s n = n.toNat := by simp [replaceCuts]; omega
      rw [this]
      have := length_cuts old.data.toList s.data.toList 0 [] n.toNat
      omega
where
  length_cuts (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) :
      (splitNAux sep l k cur m).length ≤ m + 1 := by
    induction l generalizing k cur m with
    | nil => simp [splitNAux]
    | cons c rest ih =>
      cases k with
      | succ k => simp only [splitNAux]; exact ih _ _ _
      | zero =>
        cases m with
        | zero => simp [splitNAux]
        | succ m =>
          simp only [splitNAux]
          split
          · have := ih (sep.length - 1) [] m; simp only [List.length_cons]; omega
          · exact ih _ _ _

/-- `strings.ReplaceAll(s, old, new)` with a non-empty `old` is
`strings.Join(strings.Split(s, old), new)`. -/
theorem replaceAll_eq_join (s old new : GoString) (hold : old.size ≠ 0)
    (h : (s.size + 1) * (new.size + 1) < 2 ^ 63) :
    (replaceAll s old new).data.toList = joinBytes (split s old) new := by
  have hsep : old.data.toList ≠ [] := by
    intro h; apply hold; simpa [GoString.size] using congrArg List.length h
  have hparts : (split s old).map (·.data.toList) = splitAux old.data.toList s.data.toList 0 [] := by
    have hj := splitN_join s old (-1) (by decide) hold
    rw [splitN_neg s old (-1) (by decide)] at hj
    simp only [split, splitBytes, if_neg (show ¬ old.data.size = 0 from hold), List.map_map]
    conv => rhs; rw [← List.map_id (splitAux _ _ _ _)]
    apply List.map_congr_left
    intro x hx
    have hi := intercalate_splitNAux old.data.toList s.data.toList 0 [] s.size hsep
    rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])] at hi
    simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hi
    have hx' := length_le_intercalate old.data.toList _ x hx
    rw [hi] at hx'
    have hsz := s.size_lt
    simp only [Function.comp, id]
    exact GoString.ofBytes_data (Nat.lt_of_le_of_lt hx' (by simpa using hsz))
  rw [replaceAll, replace_data s old new (-1) h]
  simp only [joinBytes, hparts, replaceBytes, replaceCuts]
  split
  · rename_i hc
    rcases hc with hc | hc
    · subst hc
      have hi := intercalate_splitNAux old.data.toList s.data.toList 0 [] s.size hsep
      rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])] at hi
      simp at hi
      exact hi.symm
    · exact absurd hc (by decide)
  · simp only [show (-1 : Int) < 0 by decide, if_true]
    rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])]

/-- The length of a replacement: if `s` is `P` with `a` between the parts
and `r` is `P` with `b` between them, then with `k` the number of
separators, `|r| + |a| * k = |s| + |b| * k`. -/
theorem length_replace_parts (a b : List UInt8) (P : List (List UInt8)) :
    (b.intercalate P).length + a.length * (P.length - 1) =
      (a.intercalate P).length + b.length * (P.length - 1) := by
  rw [length_intercalate, length_intercalate]; omega

/-! ### Count, LastIndex, IndexByte -/

/-- Go `strings.Count(s, substr)`: the number of instances of `substr` that do
not overlap, as `strings.Split` finds them; for an empty `substr`, the number
of runes plus one. -/
def count (s sub : GoString) : Nat :=
  if sub.data.size = 0 then s.runes.length + 1 else (split s sub).length - 1

/-- Go `strings.Count(s, substr)` as an `int`. Status: exact.
[Go 1.24.11, src/strings/strings.go:42–59](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L42-L59) -/
def countGo (s sub : GoString) : Int64 := Int64.ofNat (count s sub)

theorem count_le (s sub : GoString) : count s sub ≤ s.size + 1 := by
  have := GoString.size_runeSlice_le' s
  have := length_split s sub
  simp only [count, GoString.size] at *; split <;> omega

/-- `strings.Count(s, sub)` for a non-empty `sub`: one less than the number of
parts of `strings.Split(s, sub)`, and not more than `len(s)`. -/
theorem count_spec (s sub : GoString) (h : sub.size ≠ 0) :
    count s sub + 1 = (split s sub).length ∧ count s sub ≤ s.size := by
  have := length_split s sub
  have := one_le_length_split s sub h
  simp only [count, if_neg (show ¬ sub.data.size = 0 from h)]
  omega

theorem toInt_countGo (s sub : GoString) (h : s.size + 1 < 2 ^ 63) : (countGo s sub).toInt = count s sub := by
  have := count_le s sub
  simp only [countGo, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by simp only [GoString.size] at *; omega) (by simp only [GoString.size] at *; omega)

/-- Go `strings.LastIndex(s, sub)`, with `none` for -1: the last index where
`sub` starts in `s`. [Go source](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L82) -/
def lastIndex (s sub : GoString) : Option Nat :=
  (List.range (s.size + 1)).reverse.find? (fun i => sub.data.toList.isPrefixOf (s.data.toList.drop i))

/-- Go `strings.LastIndex(s, sub)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:82–116](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L82-L116) -/
def lastIndexGo (s sub : GoString) : Int64 :=
  match lastIndex s sub with
  | some k => Int64.ofNat k
  | none => -1

/-- A nonnegative result is a match, and every match starts at or before it.
The end of the input is a candidate too, so an empty substring matches there. -/
structure IsLastIndex (s sub : List UInt8) (r : Int) : Prop where
  lower : -1 ≤ r
  found : 0 ≤ r → r + sub.length ≤ s.length ∧ sub <+: s.drop r.toNat
  maximal : ∀ i : Nat, i ≤ s.length → sub <+: s.drop i → (i : Int) ≤ r

theorem IsLastIndex.eq_neg_one_iff {s sub : List UInt8} {r : Int} (h : IsLastIndex s sub r) :
    r = -1 ↔ ∀ i, i ≤ s.length → ¬ sub <+: s.drop i := by
  constructor
  · intro hr i hi hp
    have := h.maximal i hi hp
    omega
  · intro hn
    have := h.lower
    by_cases hne : r = -1
    · exact hne
    obtain ⟨hl, hp⟩ := h.found (by omega)
    exact False.elim (hn r.toNat (by omega) hp)

private theorem findLast_max {p : Nat → Bool} {n k : Nat}
    (h : (List.range n).reverse.find? p = some k) (i : Nat) (hi : i < n) (hp : p i = true) :
    i ≤ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append] at h
    by_cases hn : p n = true
    · rw [List.find?_cons_of_pos hn, Option.some.injEq] at h
      omega
    · rw [List.find?_cons_of_neg hn] at h
      have : i ≠ n := by rintro rfl; contradiction
      exact ih h (by omega)

@[go_simp] theorem lastIndexGo_isLastIndex (s sub : GoString) :
    IsLastIndex s.data.toList sub.data.toList (lastIndexGo s sub).toInt := by
  have hs := s.size_lt
  unfold lastIndexGo
  split
  · rename_i k hk
    have hprefix := List.find?_some hk
    have hp := List.isPrefixOf_iff_prefix.mp hprefix
    have hm := List.mem_of_find?_eq_some hk
    simp only [List.mem_reverse, List.mem_range, GoString.size] at hm
    have hk' : (Int64.ofNat k).toInt = k := by
      rw [Int64.toInt_ofNat', Int64.size]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hk']
    refine ⟨by omega, fun _ => ⟨?_, by simpa using hp⟩, ?_⟩
    · have := hp.length_le
      simp only [List.length_drop, Array.length_toList] at *
      omega
    · intro i hi hpre
      have := findLast_max hk i (by simpa [GoString.size, Nat.lt_succ_iff] using hi)
        (List.isPrefixOf_iff_prefix.mpr hpre)
      omega
  · rename_i hk
    rw [show (-1 : Int64).toInt = -1 by decide]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi hp
    exact False.elim (List.find?_eq_none.mp hk i (by simpa [GoString.size, Nat.lt_succ_iff] using hi)
      (List.isPrefixOf_iff_prefix.mpr hp))

/-- Bounds and the prefix at the returned byte offset. -/
theorem lastIndexGo_spec (s sub : GoString) :
    -1 ≤ (lastIndexGo s sub).toInt ∧
      (0 ≤ (lastIndexGo s sub).toInt → (lastIndexGo s sub).toInt + sub.size ≤ s.size ∧
        hasPrefix (GoString.ofBytes (s.data.toList.drop (lastIndexGo s sub).toInt.toNat)) sub = true) := by
  have h := lastIndexGo_isLastIndex s sub
  refine ⟨h.lower, fun hr => ?_⟩
  obtain ⟨hl, hp⟩ := h.found hr
  refine ⟨by simpa [GoString.size] using hl, ?_⟩
  rw [hasPrefix, List.isPrefixOf_iff_prefix, GoString.ofBytes_data (by have := s.size_lt; simp; omega)]
  exact hp

/-- Go `strings.IndexByte(s, c)`: `strings.Index` of the string of one byte. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:24–26](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L24-L26) -/
def indexByteGo (s : GoString) (c : UInt8) : Int64 := indexGo s (GoString.ofList [c] (by simp))

@[go_simp] theorem indexByteGo_isFirstIndex (s : GoString) (c : UInt8) :
    IsFirstIndex s.data.toList [c] (indexByteGo s c).toInt := by
  simpa only [indexByteGo, GoString.ofList, List.toList_toArray] using
    indexGo_isFirstIndex s (GoString.ofList [c] (by simp))

/-- The result of `strings.IndexByte(s, c)` is -1, or an index of a byte `c`
in `s`. -/
theorem indexByteGo_spec (s : GoString) (c : UInt8) :
    -1 ≤ (indexByteGo s c).toInt ∧
      (0 ≤ (indexByteGo s c).toInt → (indexByteGo s c).toInt < s.size ∧
        s.at! (indexByteGo s c).toInt.toNat = c) := by
  have h := indexByteGo_isFirstIndex s c
  refine ⟨h.lower, fun hr => ?_⟩
  obtain ⟨hl, t, ht⟩ := h.found hr
  simp only [List.length_singleton, Array.length_toList] at hl
  refine ⟨by simp only [GoString.size]; omega, ?_⟩
  have h1 : (s.data.toList.drop (indexByteGo s c).toInt.toNat)[0]? = some c := by rw [← ht]; rfl
  rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h1
  rw [GoString.at!, getElem!_pos _ _ (by omega)]
  simpa using h1

/-! ### Repeat -/

/-- Go `strings.Repeat(s, count)`, as bytes: `count` copies of `s`. Status: exact.
[Go 1.24.11, src/strings/strings.go:612–680](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L612-L680) -/
def repeatBytes (s : GoString) (count : Nat) : List UInt8 := (List.replicate count s.data.toList).flatten

theorem length_repeatBytes (s : GoString) (count : Nat) : (repeatBytes s count).length = s.size * count := by
  simp [repeatBytes, List.length_flatten, List.map_replicate, Nat.mul_comm]

/-! ### Fields -/

/-- Go `strings.Fields` on bytes: the parts of `l` between runs of white
space runes (`spaceEncs`), with no empty part. `cur` is the current part,
reversed. Go decodes the runes; the model looks for the encoding of a white
space rune at each byte. This is the same: a white space rune is valid UTF-8,
and its first byte is not a continuation byte, so it is never in the middle of
a rune that Go decodes. -/
def fieldsAux (l : List UInt8) (cur : List UInt8) : List (List UInt8) :=
  match l with
  | [] => if cur = [] then [] else [cur.reverse]
  | c :: rest =>
    match spaceEncs.find? (·.isPrefixOf (c :: rest)) with
    | some e => (if cur = [] then [] else [cur.reverse]) ++ fieldsAux (rest.drop (e.length - 1)) []
    | none => fieldsAux rest (c :: cur)
termination_by l.length
decreasing_by
  all_goals simp only [List.length_drop, List.length_cons]
  all_goals omega

/-- No white space rune starts at a byte of `l`. -/
def NoSpace (l : List UInt8) : Prop := ∀ i, startsWithSpace (l.drop i) = false

theorem startsWithSpace_nil : startsWithSpace [] = false := by decide

theorem fieldsAux_spec (l cur : List UInt8)
    (H : ∀ i, i < cur.length → startsWithSpace ((cur.reverse ++ l).drop i) = false) :
    (fieldsAux l cur).length ≤ l.length + (if cur = [] then 0 else 1) ∧
    ∀ f ∈ fieldsAux l cur, f ≠ [] ∧ f.length ≤ cur.length + l.length ∧ NoSpace f := by
  have hcur : cur ≠ [] → cur.reverse ≠ [] ∧ cur.reverse.length ≤ cur.length + l.length ∧ NoSpace cur.reverse := by
    intro hc
    refine ⟨by simpa using hc, by simp, fun i => ?_⟩
    by_cases hi : i < cur.length
    · have := H i hi
      rw [List.drop_append_of_le_length (by simp; omega)] at this
      cases h : startsWithSpace (cur.reverse.drop i)
      · rfl
      · rw [startsWithSpace_append _ _ h] at this; exact absurd this (by simp)
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; exact startsWithSpace_nil
  match l with
  | [] =>
    simp only [fieldsAux]
    by_cases hc : cur = []
    · simp [hc]
    · simp only [hc, if_false, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq]
      refine ⟨by omega, hcur hc⟩
  | c :: rest =>
    rw [fieldsAux]
    split
    · rename_i e he
      have hm := List.mem_of_find?_eq_some he
      have h1 := one_le_length_of_space e hm
      have ih := fieldsAux_spec (rest.drop (e.length - 1)) [] (by simp)
      simp only [List.length_nil, Nat.zero_add, ite_true] at ih
      have hd : (rest.drop (e.length - 1)).length ≤ rest.length := by simp
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        split <;> simp <;> omega
      · intro f hf
        simp only [List.mem_append] at hf
        rcases hf with hf | hf
        · split at hf
          · simp at hf
          · rename_i hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            subst hf
            have := hcur hc
            simp only [List.length_cons] at this ⊢
            exact ⟨this.1, by omega, this.2.2⟩
        · have := ih.2 f hf
          simp only [List.length_cons]
          exact ⟨this.1, by omega, this.2.2⟩
    · rename_i he
      have ih := fieldsAux_spec rest (c :: cur) (by
        intro i hi
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        simp only [List.length_cons] at hi
        by_cases hi' : i < cur.length
        · exact H i hi'
        · have : i = cur.length := by omega
          subst this
          rw [List.drop_left' (by simp)]
          simp only [startsWithSpace, List.any_eq_false]
          intro e hm hp
          exact List.find?_eq_none.1 he e hm hp)
      simp only [List.cons_ne_nil, if_false, List.length_cons] at ih
      refine ⟨by simp only [List.length_cons]; split <;> omega, fun f hf => ?_⟩
      have := ih.2 f hf
      exact ⟨this.1, by simp only [List.length_cons]; omega, this.2.2⟩
termination_by l.length
decreasing_by
  all_goals simp only [List.length_drop, List.length_cons]
  all_goals omega

/-- Go `strings.Fields(s)`, as lists of bytes. -/
def fieldsBytes (s : GoString) : List (List UInt8) := fieldsAux s.data.toList []

/-- Go `strings.Fields(s)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:382–429](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L382-L429) -/
def fields (s : GoString) : List GoString := (fieldsBytes s).map GoString.ofBytes

/-- `strings.Fields(s)` as a slice, for contracts. -/
def fieldsSlice (s : GoString) : Slice GoString :=
  if h : (fields s).length < 2 ^ 63 then ⟨(fields s).toArray, by simpa using h⟩ else default

/-- `strings.Fields(s)`: not more fields than bytes; each field is not empty,
and no white space rune starts at a byte of a field. -/
theorem fields_spec (s : GoString) :
    (fields s).length ≤ s.size ∧
    ∀ f ∈ fields s, f.size ≠ 0 ∧ NoSpace f.data.toList := by
  have h := fieldsAux_spec s.data.toList [] (by simp)
  have hs := s.size_lt
  simp only [ite_true, Nat.add_zero, List.length_nil, Nat.zero_add] at h
  refine ⟨by simpa [fields, fieldsBytes] using h.1, fun f hf => ?_⟩
  simp only [fields, fieldsBytes, List.mem_map] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨h1, h2, h3⟩ := h.2 x hx
  have hd := GoString.ofBytes_data (l := x) (by simp at h2; omega)
  refine ⟨?_, by rw [hd]; exact h3⟩
  intro h0
  apply h1
  have := congrArg List.length hd
  simp only [Array.length_toList] at this
  exact List.eq_nil_of_length_eq_zero (by simp only [GoString.size] at h0; omega)

theorem fieldsSlice_eq (s : GoString) : (fieldsSlice s).data.toList = fields s := by
  have := (fields_spec s).1
  have := s.size_lt
  simp only [fieldsSlice, GoString.size] at *
  rw [dif_pos (by omega)]

/-! ### ToUpper -/

/-- The ASCII upper case of a byte: 'a' to 'z' become 'A' to 'Z'. -/
def upperByte (c : UInt8) : UInt8 := if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - 32 else c

def toUpperText (s : GoString) := GoString.ofBytes (caseBytes CaseData.upper s)

/-- [Go strings.ToUpper](https://github.com/golang/go/blob/go1.27.4/src/strings/strings.go#L668).
Unicode 17.0.0, generated from std/unicode.ToUpper. -/
def toUpper (s : GoString) : GoString :=
  if isAscii s.data.toList then GoString.ofBytes (s.data.toList.map upperByte) else toUpperText s

/-- `strings.ToUpper` on an ASCII string: each byte in upper case, and the
same length. -/
theorem toUpper_ascii (s : GoString) (h : isAscii s.data.toList = true) :
    (toUpper s).data.toList = s.data.toList.map upperByte ∧ (toUpper s).size = s.size := by
  have hs := s.size_lt
  have hd : (toUpper s).data.toList = s.data.toList.map upperByte := by
    simp only [toUpper, h, ite_true]
    exact GoString.ofBytes_data (by simpa using hs)
  refine ⟨hd, ?_⟩
  have := congrArg List.length hd
  simp only [List.length_map, Array.length_toList] at this
  simpa [GoString.size] using this

/-- `strings.ToUpper("")` is "". -/
@[simp] theorem toUpper_empty : toUpper default = default := by decide

/-! ### EqualFold -/

/-- Least rune in the Unicode 17 simple fold orbit. -/
def foldRune := caseRune CaseData.fold

/-- [Go strings.EqualFold](https://github.com/golang/go/blob/go1.27.4/src/strings/strings.go#L1185).
Compare the orbits of successive decoded runes, including U+FFFD. -/
def equalFold (s t : GoString) : Bool :=
  if isAscii s.data.toList && isAscii t.data.toList then
    s.data.toList.map lowerByte == t.data.toList.map lowerByte
  else s.runes.map (fun p => foldRune p.2) == t.runes.map (fun p => foldRune p.2)

/-- `strings.EqualFold` on two ASCII strings: the strings are equal in lower
case. -/
theorem equalFold_ascii (s t : GoString) (hs : isAscii s.data.toList = true) (ht : isAscii t.data.toList = true) :
    equalFold s t = true ↔ s.data.toList.map lowerByte = t.data.toList.map lowerByte := by
  simp [equalFold, hs, ht]

/-- `strings.EqualFold(s, s)` is true. -/
theorem equalFold_self (s : GoString) : equalFold s s = true := by
  simp only [equalFold]; split <;> simp

/-- `strings.EqualFold` is symmetric. -/
theorem equalFold_comm (s t : GoString) : equalFold s t = equalFold t s := by
  simp only [equalFold, Bool.and_comm (isAscii s.data.toList)]
  split <;> exact Bool.beq_comm

/-! ### Trim, TrimLeft, TrimRight -/

/-- The runes of a cutset: a byte that is not valid UTF-8 is U+FFFD, as Go's
`strings.ContainsRune` finds it. -/
def runeSet (cutset : GoString) : List Int32 := cutset.runes.map (·.2)

/-- The first byte from `i` that does not start a rune in `set`. -/
def trimLeftIdx (b : Array UInt8) (set : List Int32) (i : Nat) : Nat :=
  if i < b.size ∧ (GoString.decodeAt b i).1 ∈ set then
    trimLeftIdx b set (i + max (GoString.decodeAt b i).2 1)
  else i
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem trimLeftIdx_spec (b : Array UInt8) (set : List Int32) (i : Nat) :
    trimLeftIdx b set i < b.size → (GoString.decodeAt b (trimLeftIdx b set i)).1 ∉ set := by
  rw [trimLeftIdx]
  split
  · exact trimLeftIdx_spec b set _
  · rename_i h
    intro hi hm
    exact h ⟨hi, hm⟩
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- The end of the last rune of `b` that is not in `set` (0 if there is
none). The runes are the runes that `range` gives; Go's
`utf8.DecodeLastRuneInString` finds the same runes from the end. -/
def trimRightEnd (b : Array UInt8) (set : List Int32) : Nat :=
  match ((GoString.runesFrom b 0).filter (fun p => p.2 ∉ set)).getLast? with
  | some p => p.1 + max (GoString.decodeAt b p.1).2 1
  | none => 0

/-- Go `strings.TrimLeft(s, cutset)`: `s` without the runes in `cutset` at the
start. Status: exact.
[Go 1.24.11, src/strings/strings.go:995–1006](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L995-L1006) -/
def trimLeft (s cutset : GoString) : GoString :=
  if s.size = 0 ∨ cutset.size = 0 then s
  else GoString.ofBytes (s.data.toList.drop (trimLeftIdx s.data (runeSet cutset) 0))

/-- Go `strings.TrimRight(s, cutset)`: `s` without the runes in `cutset` at
the end. Status: exact.
[Go 1.24.11, src/strings/strings.go:1043–1054](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1043-L1054) -/
def trimRight (s cutset : GoString) : GoString :=
  if s.size = 0 ∨ cutset.size = 0 then s
  else GoString.ofBytes (s.data.toList.take (trimRightEnd s.data (runeSet cutset)))

/-- Go `strings.Trim(s, cutset)`: `TrimLeft` of `TrimRight`, as in Go. Status: exact.
[Go 1.24.11, src/strings/strings.go:978–989](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L978-L989) -/
def trim (s cutset : GoString) : GoString :=
  if s.size = 0 ∨ cutset.size = 0 then s else trimLeft (trimRight s cutset) cutset

/-- Exact byte boundaries of the three trim operations. The indices refer
to decoded runes, including one replacement rune per malformed byte. -/
theorem trimLeft_data (s cutset : GoString) :
    (trimLeft s cutset).data.toList =
      if s.size = 0 ∨ cutset.size = 0 then s.data.toList
      else s.data.toList.drop (trimLeftIdx s.data (runeSet cutset) 0) := by
  unfold trimLeft
  split
  · rfl
  · exact GoString.ofBytes_data (by have := s.size_lt; simp; omega)

theorem trimRight_data (s cutset : GoString) :
    (trimRight s cutset).data.toList =
      if s.size = 0 ∨ cutset.size = 0 then s.data.toList
      else s.data.toList.take (trimRightEnd s.data (runeSet cutset)) := by
  unfold trimRight
  split
  · rfl
  · exact GoString.ofBytes_data (by have := s.size_lt; simp; omega)

theorem trim_eq (s cutset : GoString) :
    trim s cutset = trimLeft (trimRight s cutset) cutset := by
  unfold trim
  split
  · rename_i h
    simp only [trimRight, trimLeft, if_pos h]
  · rfl

/-- `strings.TrimLeft(s, cutset)` is the end of `s`. -/
theorem trimLeft_suffix (s cutset : GoString) :
    ∃ a, s.data.toList = a ++ (trimLeft s cutset).data.toList := by
  simp only [trimLeft]
  split
  · exact ⟨[], rfl⟩
  · have hs := s.size_lt
    rw [GoString.ofBytes_data (by simp; omega)]
    exact ⟨_, (List.take_append_drop _ _).symm⟩

/-- `strings.TrimRight(s, cutset)` is the start of `s`. -/
theorem trimRight_prefix (s cutset : GoString) :
    ∃ b, s.data.toList = (trimRight s cutset).data.toList ++ b := by
  simp only [trimRight]
  split
  · exact ⟨[], by simp⟩
  · have hs := s.size_lt
    rw [GoString.ofBytes_data (by simp; omega)]
    exact ⟨_, (List.take_append_drop _ _).symm⟩

/-- `strings.Trim(s, cutset)` is a part of `s`. -/
theorem trim_infix (s cutset : GoString) :
    ∃ a b, s.data.toList = a ++ (trim s cutset).data.toList ++ b := by
  simp only [trim]
  split
  · exact ⟨[], [], by simp⟩
  · obtain ⟨b, hb⟩ := trimRight_prefix s cutset
    obtain ⟨a, ha⟩ := trimLeft_suffix (trimRight s cutset) cutset
    exact ⟨a, b, by rw [hb, ha]⟩

theorem size_le_of_suffix {s r : GoString} {a : List UInt8} (h : s.data.toList = a ++ r.data.toList) :
    r.size ≤ s.size := by
  have := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]; omega

theorem trimLeft_size (s cutset : GoString) : (trimLeft s cutset).size ≤ s.size := by
  obtain ⟨a, h⟩ := trimLeft_suffix s cutset; exact size_le_of_suffix h

theorem trimRight_size (s cutset : GoString) : (trimRight s cutset).size ≤ s.size := by
  obtain ⟨b, h⟩ := trimRight_prefix s cutset
  have := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]; omega

theorem trim_size (s cutset : GoString) : (trim s cutset).size ≤ s.size := by
  obtain ⟨a, b, h⟩ := trim_infix s cutset
  have := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]; omega

/-- With an empty cutset, `strings.Trim`, `TrimLeft` and `TrimRight` give
`s`. -/
theorem trim_empty (s : GoString) :
    trim s default = s ∧ trimLeft s default = s ∧ trimRight s default = s := by
  simp only [trim, trimLeft, trimRight, show (default : GoString).size = 0 from rfl, or_true, ite_true,
    and_self]

/-- After `strings.TrimLeft(s, cutset)`, the first byte, if it is ASCII, is
not a rune of `cutset`. -/
theorem trimLeft_first (s cutset : GoString) (c : UInt8) (rest : List UInt8)
    (h : (trimLeft s cutset).data.toList = c :: rest) (hc : c.toNat < 128) (hcut : cutset.size ≠ 0) :
    Int32.ofNat c.toNat ∉ runeSet cutset := by
  simp only [trimLeft] at h
  split at h
  · rename_i h0
    rcases h0 with h0 | h0
    · simp only [GoString.size] at h0
      have := congrArg List.length h
      simp [h0] at this
    · exact absurd h0 hcut
  · have hs := s.size_lt
    rw [GoString.ofBytes_data (by simp; omega)] at h
    generalize hk : trimLeftIdx s.data (runeSet cutset) 0 = k at h
    have hlt : k < s.data.size := by
      have := congrArg List.length h
      simp at this; omega
    have hsp := trimLeftIdx_spec s.data (runeSet cutset) 0
    rw [hk] at hsp
    have hb : s.data.getD k 0 = c := by
      have h1 : (s.data.toList.drop k)[0]? = some c := by rw [h]; rfl
      rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1
      simp only [Option.some.injEq] at h1
      simp [Array.getD, hlt, h1]
    have : (GoString.decodeAt s.data k).1 = Int32.ofNat c.toNat := by
      simp only [GoString.decodeAt, Nat.add_zero, hb]
      rw [if_pos hc]
    rw [← this]
    exact hsp hlt

end Strings

/-! ## strconv -/

namespace Strconv

/-! ### Base 0 of ParseUint and ParseInt -/

theorem prefix0_base (l : List UInt8) :
    (prefix0 l).1 = 2 ∨ (prefix0 l).1 = 8 ∨ (prefix0 l).1 = 10 ∨ (prefix0 l).1 = 16 := by
  unfold prefix0
  split
  · split
    · split
      · simp
      · split
        · simp
        · split <;> simp
    · simp
  · split <;> simp
  · split <;> simp
  · simp

/-- What `strconv.ParseUint` with base 0 gives, after the checks of `s` and
the bit size: the value of the digits after the prefix, without the '_'
bytes, if each is a digit in the base of the prefix, the value is not more
than the largest value, and the underscores are where Go permits them. -/
theorem parseUintBase0_cases (l : List UInt8) (bitSize : Int64)
    (hbits : ¬ (bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize)) :
    match parseUintBase0 l bitSize with
    | .ok m => (∀ c ∈ (prefix0 l).2.filter (· ≠ 95), digitVal c < (prefix0 l).1) ∧
        m = digitsValue (prefix0 l).1 0 ((prefix0 l).2.filter (· ≠ 95)) ∧ m ≤ maxOf bitSize ∧
        (95 ∈ (prefix0 l).2 → underscoreOK l = true)
    | .error _ => ¬ ((∀ c ∈ (prefix0 l).2.filter (· ≠ 95), digitVal c < (prefix0 l).1) ∧
        digitsValue (prefix0 l).1 0 ((prefix0 l).2.filter (· ≠ 95)) ≤ maxOf bitSize ∧
        (95 ∈ (prefix0 l).2 → underscoreOK l = true)) := by
  have hb : 1 ≤ (prefix0 l).1 := by rcases prefix0_base l with h | h | h | h <;> omega
  unfold parseUintBase0
  rw [if_neg hbits]
  have hc := parseDigits_cases (prefix0 l).1 (maxOf bitSize) ((prefix0 l).2.filter (· ≠ 95)) 0 hb
    (Nat.zero_le _)
  generalize prefix0 l = p at *
  obtain ⟨b, d⟩ := p
  simp only at *
  split at hc
  · rename_i m hm
    rw [hm]
    simp only
    by_cases hu : 95 ∈ d ∧ underscoreOK l = false
    · rw [if_pos hu]
      simp only
      intro ⟨_, _, h3⟩
      rw [h3 hu.1] at hu
      simp at hu
    · rw [if_neg hu]
      simp only
      refine ⟨hc.1, hc.2.1, hc.2.2, fun h95 => ?_⟩
      cases hh : underscoreOK l
      · exact absurd ⟨h95, hh⟩ hu
      · rfl
  · rename_i e hm
    rw [hm]
    cases e <;> simp only <;> exact fun ⟨h1, h2, _⟩ => hc ⟨h1, h2⟩

theorem zero_base_cond : ¬ (2 ≤ (0 : Int64).toInt ∧ (0 : Int64).toInt ≤ 36) := by decide

/-- The spec of `strconv.ParseUint` with base 0, for a bit size from 0 to 64.
Let B be the bit size (64 for 0), and let `b` and `d` be the base and the
digits that the prefix gives (`prefix0`). The error is nil if and only if `s`
is not empty, each byte of `d` other than '_' is a digit in base `b` with a
value less than 2^B, and the underscores are where Go permits them; then the
result is that value. -/
theorem parseUint_base0 (s : GoString) (bitSize : Int64) (hs : 0 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s 0 bitSize).2 = none ↔
      s.data.toList ≠ [] ∧
      (∀ c ∈ (prefix0 s.data.toList).2.filter (· ≠ 95), digitVal c < (prefix0 s.data.toList).1) ∧
      digitsValue (prefix0 s.data.toList).1 0 ((prefix0 s.data.toList).2.filter (· ≠ 95)) <
        2 ^ (bitsOf bitSize).toNat ∧
      (95 ∈ (prefix0 s.data.toList).2 → underscoreOK s.data.toList = true)) ∧
    ((parseUint s 0 bitSize).2 = none →
      (parseUint s 0 bitSize).1.toNat =
        digitsValue (prefix0 s.data.toList).1 0 ((prefix0 s.data.toList).2.filter (· ≠ 95))) := by
  have hbits : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64 := by
    simp only [bitsOf]; split <;> omega
  have ⟨hmax, h64⟩ := maxOf_lt bitSize hbits
  have hz : (0 : Int64).toInt = 0 := by decide
  simp only [parseUint, parseUintCore]
  by_cases hl : s.data.toList = []
  · simp [hl, numError, NumError.toErr]
  · rw [if_neg hl, if_pos zero_base_cond, if_pos hz]
    have hc := parseUintBase0_cases s.data.toList bitSize (by omega)
    split at hc
    · rename_i m hm
      rw [hm]
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have : m < 2 ^ 64 := by omega
      simp only [true_iff, forall_const]
      refine ⟨⟨hl, h1, by omega, h4⟩, ?_⟩
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this, h2]
    · rename_i e hm
      rw [hm]
      have hne : ¬ (s.data.toList ≠ [] ∧
          (∀ c ∈ (prefix0 s.data.toList).2.filter (· ≠ 95), digitVal c < (prefix0 s.data.toList).1) ∧
          digitsValue (prefix0 s.data.toList).1 0 ((prefix0 s.data.toList).2.filter (· ≠ 95)) <
            2 ^ (bitsOf bitSize).toNat ∧
          (95 ∈ (prefix0 s.data.toList).2 → underscoreOK s.data.toList = true)) := by
        intro ⟨_, h1, h2, h3⟩
        exact hc ⟨h1, by simp only [maxOf]; omega, h3⟩
      cases e <;> simp only [numError, NumError.toErr, reduceCtorEq, false_iff, hne, not_false_eq_true,
        false_implies, and_true]

theorem prefix0_ten (l : List UInt8) (h : l.head? ≠ some 48) : prefix0 l = (10, l) := by
  unfold prefix0
  split
  · rename_i c0 c d rest
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp [h]
  · rename_i c0 c
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp [h]
  · rename_i c0
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp [h]
  · rfl

/-- `strconv.ParseUint` with base 0 on bytes that do not start with '0' and
have no '_' is base 10. -/
theorem parseUintCore_base0_eq (l : List UInt8) (bitSize : Int64) (h0 : l.head? ≠ some 48) (hu : 95 ∉ l) :
    parseUintCore l 0 bitSize = parseUintCore l 10 bitSize := by
  have hp := prefix0_ten l h0
  have hf : l.filter (· ≠ 95) = l := by
    rw [List.filter_eq_self]
    intro a ha
    simp only [ne_eq, decide_eq_true_eq]
    intro h; subst h; exact hu ha
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  have hz : (0 : Int64).toInt = 0 := by decide
  have hc10 : 2 ≤ (10 : Int64).toInt ∧ (10 : Int64).toInt ≤ 36 := by decide
  simp only [parseUintCore, parseUintBase0, hp, hf, if_pos zero_base_cond, hz, if_true, hc10, not_true_eq_false,
    if_false, h10, hu, false_and]
  split <;> rfl

theorem numError_base (fn : String) (s : GoString) (e : UErr) (b1 b2 bitSize : Int64) (h : e ≠ .base) :
    numError fn s e b1 bitSize = numError fn s e b2 bitSize := by
  cases e <;> simp_all [numError, NumError.toErr]

theorem parseUintCore_ne_base (l : List UInt8) (bitSize : Int64) : parseUintCore l 10 bitSize ≠ .error .base := by
  have hc10 : ¬ ¬ (2 ≤ (10 : Int64).toInt ∧ (10 : Int64).toInt ≤ 36) := by decide
  by_cases h1 : l = []
  · simp [parseUintCore, h1]
  · rw [parseUintCore, if_neg h1, if_neg hc10]
    split
    · simp
    · split <;> simp

/-- `strconv.ParseUint(s, 0, bitSize)` on a string that does not start with
'0' and has no '_' is `strconv.ParseUint(s, 10, bitSize)`. -/
theorem parseUint_base0_eq (s : GoString) (bitSize : Int64) (h0 : s.data.toList.head? ≠ some 48)
    (hu : 95 ∉ s.data.toList) : parseUint s 0 bitSize = parseUint s 10 bitSize := by
  have hne := parseUintCore_ne_base s.data.toList bitSize
  simp only [parseUint, parseUintCore_base0_eq _ _ h0 hu]
  split
  · rfl
  · rfl
  · rename_i e _ hm
    rw [numError_base _ _ _ _ 10 _ (by rintro rfl; exact hne hm)]

/-- `strconv.ParseInt(s, 0, bitSize)` (and with the name of another
function) on a string that, after its sign, does not start with '0' and has no
'_', is `strconv.ParseInt(s, 10, bitSize)`. -/
theorem parseIntWith_base0_eq (fn : String) (s : GoString) (bitSize : Int64)
    (h0 : (signOf s.data.toList).2.head? ≠ some 48) (hu : 95 ∉ (signOf s.data.toList).2) :
    parseIntWith fn s 0 bitSize = parseIntWith fn s 10 bitSize := by
  have hne := parseUintCore_ne_base (signOf s.data.toList).2 bitSize
  have hsr : ∀ neg un, signedResult fn s 0 bitSize neg un = signedResult fn s 10 bitSize neg un := by
    intro neg un
    simp only [signedResult, numError_base fn s .range 0 10 bitSize (by decide)]
  simp only [parseIntWith, parseUintCore_base0_eq _ _ h0 hu, hsr,
    numError_base fn s .syntax 0 10 bitSize (by decide)]
  split
  · rfl
  · split
    · rfl
    · rfl
    · rename_i e _ hm
      rw [numError_base _ _ _ _ 10 _ (by rintro rfl; exact hne hm)]

/-! ### FormatInt and FormatUint -/

/-- The digit `d` (less than 36) as `strconv` writes it: '0' to '9', then 'a'
to 'z'. -/
def digitChar (d : Nat) : UInt8 := if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

theorem digitChar_spec (d : Nat) (h : d < 36) : digitVal (digitChar d) = d ∧ 48 ≤ (digitChar d).toNat := by
  have : ∀ k : Fin 36, digitVal (digitChar k.val) = k.val ∧ 48 ≤ (digitChar k.val).toNat := by decide
  exact this ⟨d, h⟩

/-- The digits of `n` in base `base`, as `strconv.FormatUint` writes them. -/
def digitsIn (base n : Nat) : List UInt8 :=
  if base < 2 ∨ n < base then [digitChar n] else digitsIn base (n / base) ++ [digitChar (n % base)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem digitsIn_spec (base n : Nat) (hb : 2 ≤ base ∧ base ≤ 36) :
    digitsIn base n ≠ [] ∧ (∀ c ∈ digitsIn base n, digitVal c < base ∧ 48 ≤ c.toNat) ∧
      digitsValue base 0 (digitsIn base n) = n ∧ ∀ k, n < 2 ^ k → (digitsIn base n).length ≤ k + 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digitsIn]
    split
    · rename_i h
      have := digitChar_spec n (by omega)
      refine ⟨by simp, fun c hc => ?_, ?_, fun k _ => by simp⟩
      · simp only [List.mem_singleton] at hc; subst hc; omega
      · show 0 * base + digitVal _ = n
        rw [this.1]; omega
    · rename_i h
      have hlt : n / base < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := ih (n / base) hlt
      have hd := digitChar_spec (n % base) (by have := Nat.mod_lt n (show base > 0 by omega); omega)
      refine ⟨by simp, fun c hc => ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · exact a2 c hc
        · subst hc; have := Nat.mod_lt n (show base > 0 by omega); omega
      · simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at a3 ⊢
        rw [a3, hd.1]
        exact Nat.div_add_mod' n base
      · intro k hk
        cases k with
        | zero => simp at hk; omega
        | succ k =>
          have h2 : n / base ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
          have h3 : n / 2 < 2 ^ k := by
            rw [Nat.div_lt_iff_lt_mul (by decide)]
            rw [Nat.pow_succ] at hk; omega
          have := a4 k (by omega)
          simp only [List.length_append, List.length_singleton]
          omega

/-- In base 10, `digitsIn` is `natDigits`, the digits of `strconv.Itoa`. -/
theorem digitsIn_ten (n : Nat) : digitsIn 10 n = natDigits n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digitsIn, natDigits]
    by_cases h : n < 10
    · simp [h, digitChar]
    · simp only [h, or_false, show ¬ (10 < 2) by decide, if_false]
      rw [ih (n / 10) (by omega)]
      simp [digitChar, Nat.mod_lt n (show 10 > 0 by decide)]

/-- Go `strconv.FormatUint(u, base)`, for a base from 2 to 36. -/
def formatUint (u : UInt64) (base : Int64) : GoString := GoString.ofBytes (digitsIn base.toInt.toNat u.toNat)

/-- Go `strconv.FormatInt(i, base)`, for a base from 2 to 36: the digits of
`|i|`, with '-' first if `i` is negative. -/
def formatInt (i : Int64) (base : Int64) : GoString :=
  GoString.ofBytes (if i.toInt < 0 then 45 :: digitsIn base.toInt.toNat i.toInt.natAbs
    else digitsIn base.toInt.toNat i.toInt.natAbs)

theorem formatUint_data (u : UInt64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    (formatUint u base).data.toList = digitsIn base.toInt.toNat u.toNat := by
  have := (digitsIn_spec base.toInt.toNat u.toNat (by omega)).2.2.2 64 (UInt64.toNat_lt u)
  exact GoString.ofBytes_data (by omega)

theorem formatInt_data (i : Int64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    (formatInt i base).data.toList = if i.toInt < 0 then 45 :: digitsIn base.toInt.toNat i.toInt.natAbs
      else digitsIn base.toInt.toNat i.toInt.natAbs := by
  have := Int64.le_toInt i
  have := Int64.toInt_lt i
  have := (digitsIn_spec base.toInt.toNat i.toInt.natAbs (by omega)).2.2.2 64 (by omega)
  apply
 GoString.ofBytes_data
  split <;> (try simp only [List.length_cons]) <;> omega

/-- `strconv.FormatUint(u, base)` is a numeral in the base with the value
`u`, and `strconv.ParseUint` of it gives `u` and a nil error. -/
theorem formatUint_spec (u : UInt64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    isNumeral base.toInt.toNat (formatUint u base).data.toList = true ∧
    digitsValue base.toInt.toNat 0 (formatUint u base).data.toList = u.toNat ∧
    parseUint (formatUint u base) base 64 = (u, none) := by
  obtain ⟨a1, a2, a3, _⟩ := digitsIn_spec base.toInt.toNat u.toNat (by omega)
  have hnum : isNumeral base.toInt.toNat (formatUint u base).data.toList = true := by
    rw [formatUint_data u base hb]
    exact (isNumeral_iff _ _).2 ⟨a1, fun c hc => (a2 c hc).1⟩
  have hv : digitsValue base.toInt.toNat 0 (formatUint u base).data.toList = u.toNat := by
    rw [formatUint_data u base hb, a3]
  refine ⟨hnum, hv, ?_⟩
  obtain ⟨h1, h2, _⟩ := parseUint_spec (formatUint u base) base 64 hb (by decide)
  have he : (parseUint (formatUint u base) base 64).2 = none :=
    h1.2 ⟨hnum, by rw [hv]; exact UInt64.toNat_lt u⟩
  have hr := h2 he
  rw [hv] at hr
  exact Prod.ext (UInt64.toNat_inj.1 hr) he

/-- `strconv.FormatInt(i, base)`: for `i >= 0`, a numeral in the base with
the value `i`; for `i < 0`, "-" and a numeral with the value `-i`.
`strconv.ParseInt` of it gives `i` and a nil error. -/
theorem formatInt_spec (i : Int64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    intValue base.toInt.toNat (formatInt i base).data.toList = some i.toInt ∧
    parseInt (formatInt i base) base 64 = (i, none) := by
  obtain ⟨a1, a2, a3, _⟩ := digitsIn_spec base.toInt.toNat i.toInt.natAbs (by omega)
  have hnum : isNumeral base.toInt.toNat (digitsIn base.toInt.toNat i.toInt.natAbs) = true :=
    (isNumeral_iff _ _).2 ⟨a1, fun c hc => (a2 c hc).1⟩
  have hv : intValue base.toInt.toNat (formatInt i base).data.toList = some i.toInt := by
    rw [formatInt_data i base hb]
    obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil a1
    have hc := (a2 c (by rw [hcr]; simp)).2
    have h43 : c ≠ 43 := fun h => by subst h; simp at hc
    have h45 : c ≠ 45 := fun h => by subst h; simp at hc
    have hab1 : 0 ≤ i.toInt → (i.toInt.natAbs : Int) = i.toInt := Int.natAbs_of_nonneg
    have hab2 : i.toInt ≤ 0 → (i.toInt.natAbs : Int) = -i.toInt := Int.ofNat_natAbs_of_nonpos
    split
    · rename_i h
      simp only [intValue, signOf, ite_true, hnum, a3, if_neg (show (45 : UInt8) ≠ 43 by decide)]
      simp only [Option.some.injEq]
      rw [hab2 (by omega)]
      omega
    · rename_i h
      simp only [intValue, hcr, signOf, if_neg h43, if_neg h45, Bool.false_eq_true, ite_false]
      rw [← hcr, hnum, a3]
      simp only [ite_true, Option.some.injEq]
      exact hab1 (by omega)
  refine ⟨hv, ?_⟩
  have hb64 : bitsOf 64 = 64 := by decide
  obtain ⟨h1, h2, _, _⟩ := parseIntWith_spec "ParseInt" (formatInt i base) base 64 (2 ^ 63) hb
    (by rw [hb64]; decide) (by rw [hb64]; rfl)
  have hlo := Int64.le_toInt i
  have hhi := Int64.toInt_lt i
  have hc : ((2 ^ 63 : Nat) : Int) = 2 ^ 63 := by norm_cast
  rw [hc] at h1
  have he : (parseInt (formatInt i base) base 64).2 = none := h1.2 ⟨_, hv, by omega, by omega⟩
  have hr := h2 _ hv he
  rw [Int64.toInt_inj] at hr
  exact Prod.ext hr he

/-- `strconv.FormatInt(i, 10)` is `strconv.Itoa(i)`. -/
theorem formatInt_ten (i : Int64) : formatInt i 10 = itoa i := by
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  simp only [formatInt, itoa, h10, digitsIn_ten]

/-! ### ParseBool and FormatBool -/

/-- The strings that `strconv.ParseBool` reads as true: "1", "t", "T",
"true", "TRUE" and "True". -/
def trueStrs : List (List UInt8) :=
  [[49], [116], [84], [116, 114, 117, 101], [84, 82, 85, 69], [84, 114, 117, 101]]

/-- The strings that `strconv.ParseBool` reads as false: "0", "f", "F",
"false", "FALSE" and "False". -/
def falseStrs : List (List UInt8) :=
  [[48], [102], [70], [102, 97, 108, 115, 101], [70, 65, 76, 83, 69], [70, 97, 108, 115, 101]]

/-- Go `strconv.ParseBool(s)`. Another string gives false and an error that
wraps `strconv.ErrSyntax`. -/
def parseBool (s : GoString) : Bool × Option Err :=
  if s.data.toList ∈ trueStrs then (true, none)
  else if s.data.toList ∈ falseStrs then (false, none)
  else (false, numError "ParseBool" s .syntax 0 0)

/-- `strconv.ParseBool`: the error is nil if and only if `s` is one of the
twelve strings, and the result is true if and only if `s` is one of the six
true strings. -/
theorem parseBool_spec (s : GoString) :
    ((parseBool s).2 = none ↔ s.data.toList ∈ trueStrs ∨ s.data.toList ∈ falseStrs) ∧
    ((parseBool s).1 = true ↔ s.data.toList ∈ trueStrs) := by
  simp only [parseBool]
  split
  · simp_all
  · split
    · simp_all
    · simp_all [numError, NumError.toErr]

@[go_simp] theorem parseBool_invalid (s : GoString)
    (ht : s.data.toList ∉ trueStrs) (hf : s.data.toList ∉ falseStrs) :
    parseBool s = (false, numError "ParseBool" s .syntax 0 0) := by
  simp [parseBool, ht, hf]

/-- Go `strconv.FormatBool(b)`: "true" or "false". -/
def formatBool (b : Bool) : GoString :=
  if b then GoString.ofList [116, 114, 117, 101] else GoString.ofList [102, 97, 108, 115, 101]

/-- `strconv.ParseBool(strconv.FormatBool(b))` gives `b` and a nil error. -/
theorem parseBool_formatBool (b : Bool) : parseBool (formatBool b) = (b, none) := by
  cases b <;> rfl

end Strconv

/-! ## Runes -/

namespace GoString

/-- Go `string(r)` for a rune `r`. -/
def ofRune (r : Int32) : GoString :=
  ⟨(encodeRune r).toArray, by have := (length_encodeRune r).2; simp; omega⟩

/-- `string(r)` has from 1 to 4 bytes. -/
theorem ofRune_size (r : Int32) : 1 ≤ (ofRune r).size ∧ (ofRune r).size ≤ 4 := by
  simp only [ofRune, GoString.size, List.size_toArray]
  exact length_encodeRune r

/-- `string(r)` for an ASCII rune is the byte `r`. -/
theorem ofRune_ascii (r : Int32) (h0 : 0 ≤ r.toInt) (h : r.toInt < 128) :
    (ofRune r).data.toList = [UInt8.ofNat r.toInt.toNat] := by
  simp only [ofRune, List.toList_toArray, encodeRune]
  rw [if_neg (by omega), if_pos (by omega)]

/-- Go `[]rune(s)`: the runes of `s`, with U+FFFD for each byte that is not
valid UTF-8. -/
def toRunes (s : GoString) : Slice Int32 :=
  ⟨(s.runes.map (·.2)).toArray, by
    have := size_runeSlice_le' s
    have := s.size_lt
    simp only [List.size_toArray, List.length_map]; omega⟩

/-- `[]rune(s)` has the runes of `range s`, and not more elements than `s`
has bytes. -/
theorem toRunes_spec (s : GoString) :
    (toRunes s).data.toList = s.runes.map (·.2) ∧ (toRunes s).size ≤ s.size := by
  have := size_runeSlice_le' s
  refine ⟨by simp [toRunes], ?_⟩
  show (s.runes.map (·.2)).toArray.size ≤ s.data.size
  simp only [List.size_toArray, List.length_map]; exact this

/-- The bytes of `string(runes)`. -/
def ofRunesBytes (p : Slice Int32) : List UInt8 := (p.data.toList.map encodeRune).flatten

theorem length_ofRunesBytes (p : Slice Int32) : (ofRunesBytes p).length ≤ 4 * p.size := by
  simp only [ofRunesBytes, List.length_flatten, List.map_map, Slice.size]
  rw [← Array.length_toList]
  generalize p.data.toList = l
  induction l with
  | nil => simp
  | cons a t ih =>
    have := (length_encodeRune a).2
    simp only [List.map_cons, List.sum_cons, Function.comp, List.length_cons]
    omega

/-- Go `string(runes)`. A real program runs out of memory before the length
gets to 2^63; the model panics there. -/
def ofRunes (p : Slice Int32) : GoM GoString :=
  if h : (ofRunesBytes p).length < 2 ^ 63 then pure ⟨(ofRunesBytes p).toArray, by simpa using h⟩
  else throw (.panic "string(runes): too long")

@[spec] theorem ofRunes_spec (p : Slice Int32) :
    ⦃ 4 * p.size < 2 ^ 63 ⦄ ofRunes p
    ⦃ fun r => r.data.toList = ofRunesBytes p ∧ r.size ≤ 4 * p.size ⦄ := by
  have := length_ofRunesBytes p
  vcgen [ofRunes]
  all_goals first
    | (simp_all [GoString.size]; done)
    | (simp only [GoString.size, Slice.size, List.size_toArray] at *; omega)
    | (exfalso; simp_all; omega)


end GoString

/-! ## `strings.ToValidUTF8` -/

namespace Strings

/-- The bytes of `strings.ToValidUTF8(s, repl)` from byte `i` of `b`. A byte
of a run that is not valid UTF-8 is dropped, and the run is replaced once by
`repl`: `inv` says that the byte before `i` was in such a run. A valid rune,
also U+FFFD written as three bytes, is kept. -/
def toValidUTF8Bytes (b : Array UInt8) (repl : List UInt8) (i : Nat) (inv : Bool) : List UInt8 :=
  if h : i < b.size then
    if b[i] < 128 then b[i] :: toValidUTF8Bytes b repl (i + 1) false
    else
      let w := max (GoString.decodeAt b i).2 1
      if w = 1 then (if inv then [] else repl) ++ toValidUTF8Bytes b repl (i + 1) true
      else (b.extract i (i + w)).toList ++ toValidUTF8Bytes b repl (i + w) false
  else []
termination_by b.size - i
decreasing_by
  all_goals first
    | omega
    | have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- Go `strings.ToValidUTF8(s, replacement)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:786–832](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L786-L832) -/
def toValidUTF8 (s repl : GoString) : GoString :=
  GoString.ofBytes (toValidUTF8Bytes s.data repl.data.toList 0 false)


/-- The result has at most `repl.length + 1` bytes for each byte of the input. -/
theorem toValidUTF8Bytes_length (b : Array UInt8) (repl : List UInt8) (i : Nat) (inv : Bool) :
    (toValidUTF8Bytes b repl i inv).length ≤ (b.size - i) * (repl.length + 1) := by
  fun_induction toValidUTF8Bytes b repl i inv
  · rename_i i inv h1 h2 ih
    simp only [List.length_cons]
    rw [show b.size - i = (b.size - (i + 1)) + 1 by omega, Nat.succ_mul]
    omega
  · rename_i i inv h1 h2 w hw ih
    rw [show b.size - i = (b.size - (i + 1)) + 1 by omega, Nat.succ_mul]
    split <;> simp only [List.length_append, List.length_nil] <;> omega
  · rename_i i inv h1 h2 w hne ih
    simp only [List.length_append, Array.length_toList, Array.size_extract]
    have hw1 : 1 ≤ w := Nat.le_max_right _ _
    have hwk : w ≤ w * (repl.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    by_cases hle : i + w ≤ b.size
    · rw [show b.size - i = (b.size - (i + w)) + w by omega, Nat.add_mul]
      omega
    · have : b.size - (i + w) = 0 := by omega
      rw [this, Nat.zero_mul] at ih
      have hm : b.size - i ≤ (b.size - i) * (repl.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · simp

/-- A string of ASCII bytes is unchanged. -/
theorem toValidUTF8Bytes_ascii (b : Array UInt8) (repl : List UInt8) (i : Nat) (inv : Bool)
    (h : ∀ j, i ≤ j → ∀ hj : j < b.size, b[j] < 128) :
    toValidUTF8Bytes b repl i inv = b.toList.drop i := by
  fun_induction toValidUTF8Bytes b repl i inv
  · rename_i i inv h1 h2 ih
    rw [ih (fun j hj hj' => h j (by omega) hj'), List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact h1)]
    simp
  · rename_i i inv h1 h2 w hw ih
    exact absurd (h i (Nat.le_refl _) h1) h2
  · rename_i i inv h1 h2 w hne ih
    exact absurd (h i (Nat.le_refl _) h1) h2
  · rename_i i inv h1
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)]

end Strings

/-! ## Facts for contracts -/

namespace Strings

theorem length_splitNAux_cuts (sep l : List UInt8) (k : Nat) (cur : List UInt8) (m : Nat) :
    (splitNAux sep l k cur m).length ≤ m + 1 := by
  induction l generalizing k cur m with
  | nil => simp [splitNAux]
  | cons c rest ih =>
    cases k with
    | succ k => simp only [splitNAux]; exact ih _ _ _
    | zero =>
      cases m with
      | zero => simp [splitNAux]
      | succ m =>
        simp only [splitNAux]
        split
        · have := ih (sep.length - 1) [] m; simp only [List.length_cons]; omega
        · exact ih _ _ _

/-- `strings.SplitN(s, sep, n)`: no parts for `n = 0`; from 1 to `n` parts
for `n > 0` and a non-empty `sep`; with `sep` between them, the parts give
`s` (`n ≠ 0`, `sep` not empty); and for `n < 0` it is `strings.Split`. -/
theorem splitN_spec (s sep : GoString) (n : Int) :
    (n = 0 → splitN s sep n = []) ∧
    (0 < n → sep.size ≠ 0 → 1 ≤ (splitN s sep n).length ∧ ((splitN s sep n).length : Int) ≤ n) ∧
    (n ≠ 0 → sep.size ≠ 0 → joinBytes (splitN s sep n) sep = s.data.toList) ∧
    (n < 0 → splitN s sep n = split s sep) := by
  refine ⟨fun h0 => by simp [splitN, splitNBytes, h0], fun hn hs => ?_,
    fun h0 hs => splitN_join s sep n h0 hs, splitN_neg s sep n⟩
  simp only [splitN, splitNBytes, List.length_map, if_neg (show n ≠ 0 by omega),
    if_neg (show ¬ sep.data.size = 0 from hs), cutsOf, if_neg (show ¬ n < 0 by omega)]
  have h1 := splitNAux_ne_nil sep.data.toList s.data.toList 0 [] (n.toNat - 1)
  have h2 := length_splitNAux_cuts sep.data.toList s.data.toList 0 [] (n.toNat - 1)
  constructor
  · cases hL : splitNAux sep.data.toList s.data.toList 0 [] (n.toNat - 1) with
    | nil => exact absurd hL h1
    | cons _ _ => simp
  · omega

end Strings

/-! ## More facts for specs -/

namespace GoString

/-- The bytes of a string literal. -/
@[simp, go_simp] theorem ofList_toList (l : List UInt8) (h : l.length < 2 ^ 63) :
    (GoString.ofList l h).data.toList = l := by
  simp [GoString.ofList]

/-- The length of a string literal. -/
@[simp, go_simp] theorem ofList_size (l : List UInt8) (h : l.length < 2 ^ 63) :
    (GoString.ofList l h).data.size = l.length := by
  simp [GoString.ofList]

/-- The empty string has no bytes. -/
@[simp, go_simp] theorem default_size : (default : GoString).data.size = 0 := rfl

/-- The empty string has no bytes. -/
@[simp, go_simp] theorem default_toList : (default : GoString).data.toList = [] := rfl

end GoString

/-- `int64(x)` (or `int(x)`) for an `int8` value `x`: the same value. -/
@[go_simp] theorem conv_int8_int64 (x : Int8) : (conv x : Int64).toInt = x.toInt := by
  show (Int64.ofInt x.toInt).toInt = _
  have := Int8.le_toInt x
  have := Int8.toInt_lt x
  exact Strconv.toInt_ofInt_of_range _ (by omega) (by omega)

namespace Strings

/-- `strings.Replace` with `old` equal to `new` gives `s`. -/
theorem replace_self (s old : GoString) (n : Int) : replace s old old n = s := by
  simp [replace, replaceBytes, GoString.ofBytes_self]

/-- `strings.Replace` with a `new` that is not longer than a non-empty `old`
gives a result that is not longer than `s`. -/
theorem length_replaceBytes_short (s old new : GoString) (n : Int) (hold : old.size ≠ 0)
    (hle : new.size ≤ old.size) : (replaceBytes s old new n).length ≤ s.size := by
  simp only [replaceBytes]
  split
  · simp [GoString.size]
  · try simp only [show ¬ old.data.size = 0 from hold, ite_false]
    have hsep : old.data.toList ≠ [] := by
      intro h; apply hold; simpa [GoString.size] using congrArg List.length h
    have hi := intercalate_splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n) hsep
    simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hi
    generalize splitNAux old.data.toList s.data.toList 0 [] (replaceCuts s n) = P at hi ⊢
    have hl := length_replace_parts old.data.toList new.data.toList P
    rw [hi] at hl
    have : new.data.toList.length * (P.length - 1) ≤ old.data.toList.length * (P.length - 1) :=
      Nat.mul_le_mul_right _ (by simpa [GoString.size] using hle)
    simp only [Array.length_toList, GoString.size] at *
    omega

/-- The result of `strings.Replace` is shorter than 2^63 bytes if the exact
bound is less than 2^63, or if `s` and `new` are shorter than 2^31 bytes, or
if `new` is not longer than a non-empty `old`. -/
theorem length_replaceBytes_lt (s old new : GoString) (n : Int)
    (h : (s.size + 1) * (new.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ new.size < 2 ^ 31) ∨
      (new.size ≤ old.size ∧ old.size ≠ 0)) :
    (replaceBytes s old new n).length < 2 ^ 63 := by
  have hl := length_replaceBytes s old new n
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · have : (s.size + 1) * (new.size + 1) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have := length_replaceBytes_short s old new n h2 h1
    have := s.size_lt
    simp only [GoString.size] at *
    omega

/-- The value of `strings.Count(s, sub)` for a non-empty `sub`. -/
theorem toInt_countGo' (s sub : GoString) (h : sub.size ≠ 0) : (countGo s sub).toInt = count s sub := by
  have := (count_spec s sub h).2
  have := s.size_lt
  simp only [countGo, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by simp only [GoString.size] at *; omega) (by simp only [GoString.size] at *; omega)

/-- After `strings.TrimLeft(s, cutset)` with a cutset of one ASCII byte, the
result does not start with the cutset. -/
theorem trimLeft_not_hasPrefix (s cutset : GoString) (hc : cutset.size = 1)
    (ha' : ∀ b ∈ cutset.data.toList, b.toNat < 128) : hasPrefix (trimLeft s cutset) cutset = false := by
  obtain ⟨b, hb⟩ : ∃ b, cutset.data.toList = [b] := by
    match h : cutset.data.toList with
    | [b] => exact ⟨b, rfl⟩
    | [] => simp [GoString.size, ← Array.length_toList, h] at hc
    | _ :: _ :: _ => simp [GoString.size, ← Array.length_toList, h] at hc
  have ha : b.toNat < 128 := ha' b (by rw [hb]; simp)
  cases hp : hasPrefix (trimLeft s cutset) cutset with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨t, ht⟩ := (hasPrefix_iff _ _).1 hp
    rw [hb] at ht
    have hnot := trimLeft_first s cutset b t ht ha (by omega)
    apply hnot
    have hr : runeSet cutset = [Int32.ofNat b.toNat] := by
      unfold runeSet GoString.runes
      have h1 : cutset.data.size = 1 := hc
      have h0 : 0 < cutset.data.size := by omega
      have hb0 : cutset.data.getD 0 0 = b := by
        have : cutset.data.toList[0]? = some b := by rw [hb]; rfl
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem h0] at this
        simp only [Option.some.injEq] at this
        simp [Array.getD, h0, this]
      have hd : GoString.decodeAt cutset.data 0 = (Int32.ofNat b.toNat, 1) := by
        simp only [GoString.decodeAt, Nat.add_zero, hb0]
        rw [if_pos ha]
      rw [GoString.runesFrom, dif_pos h0, hd]
      rw [GoString.runesFrom, dif_neg (by simp; omega)]
      simp
    rw [hr]
    simp

end Strings

namespace Strconv

/-- The unsigned core returns at most one at width one, including when
the base comes from a prefix. -/
private theorem parseUintCore_one_le (l : List UInt8) (base : Int64) (n : Nat)
    (h : parseUintCore l base 1 = .ok n) : n ≤ 1 := by
  have hbits : ¬ (bitsOf 1 < 0 ∨ 64 < bitsOf 1) := by decide
  have hm : maxOf 1 = 1 := by decide
  unfold parseUintCore at h
  split at h
  · contradiction
  · split at h
    · split at h
      · have hc := parseUintBase0_cases l 1 hbits
        rw [h] at hc
        exact hm ▸ hc.2.2.1
      · contradiction
    · rename_i hb
      have hc := parseDigits_cases base.toInt.toNat (maxOf 1) l 0 (by omega) (Nat.zero_le _)
      split at h <;> try contradiction
      rename_i m he
      rw [he] at hc
      cases h
      exact hm ▸ hc.2.2

/-- [Go 1.24.11 ParseInt](https://github.com/golang/go/blob/go1.24.11/src/strconv/atoi.go#L197-L239)
at width one. Go runs the signed check even after unsigned overflow.
The unsigned maximum is one, so a negative overflow gives -1 without
an error. Unsigned positive magnitudes give zero and ErrRange. -/
theorem parseInt_one (s : GoString) (base : Int64) :
    parseInt s base 1 =
      match parseUintCore (signOf s.data.toList).2 base 1 with
      | .ok 0 => (0, none)
      | .ok _ | .error .range =>
        if (signOf s.data.toList).1 then (-1, none)
        else (0, numError "ParseInt" s .range base 1)
      | .error e => (0, numError "ParseInt" s e base 1) := by
  unfold parseInt parseIntWith
  split
  · rename_i h
    simp [h, signOf, parseUintCore]
  · cases hc : parseUintCore (signOf s.data.toList).2 base 1 with
    | ok n =>
      have hn := parseUintCore_one_le _ _ _ hc
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> cases (signOf s.data.toList).1 <;> rfl
    | error e =>
      cases e <;> cases (signOf s.data.toList).1 <;> rfl

/-- `strconv.ParseInt` (and `strconv.Atoi`) with a bit size B from 2 to 64
(0 is 64), for each base: the result is from -2^(B-1) to 2^(B-1) - 1. -/
theorem parseIntWith_range (fn : String) (s : GoString) (base bitSize : Int64) (H : Nat)
    (hs : 2 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64) (hH : 2 ^ ((bitsOf bitSize).toNat - 1) = H) :
    -(H : Int) ≤ (parseIntWith fn s base bitSize).1.toInt ∧
      (parseIntWith fn s base bitSize).1.toInt < H := by
  have h63 : H ≤ 2 ^ 63 := hH ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ≤ H := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ (bitsOf bitSize).toNat - 1 by omega)
    rw [hH] at this
    simpa using this
  have hsr := fun un => (signedResult_spec fn s base bitSize (signOf s.data.toList).1 un H hH h2 h63).2.2
  simp only [parseIntWith]
  split
  · simp only [Int64.toInt_zero]; omega
  · split
    · exact hsr _
    · exact hsr _
    · simp only [Int64.toInt_zero]; omega

/-- `strconv.ParseInt(s, base, bitSize)` with a base that is not 0 and not
from 2 to 36 gives an error. -/
theorem parseInt_base_err (s : GoString) (base bitSize : Int64)
    (h : base.toInt ≠ 0 ∧ ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) : (parseInt s base bitSize).2 ≠ none := by
  simp only [parseInt, parseIntWith]
  split
  · simp [numError, NumError.toErr]
  · have hc : parseUintCore (signOf s.data.toList).2 base bitSize = .error .base ∨
        parseUintCore (signOf s.data.toList).2 base bitSize = .error .syntax := by
      unfold parseUintCore
      split
      · exact Or.inr rfl
      · rw [if_pos h.2, if_neg h.1]; exact Or.inl rfl
    rcases hc with hc | hc <;> rw [hc] <;> simp [numError, NumError.toErr]

end Strconv

/-! ## The models that the translator calls -/

/-- Closes the conditions of the specs below with the facts in the context. -/
syntax "strings_spec_close" : tactic
macro_rules
  | `(tactic| strings_spec_close) => `(tactic| first
    | rfl
    | assumption
    | omega
    | (simp_all; done)
    | (simp_all; omega)
    | (exfalso; simp_all; done)
    | (exfalso; simp_all; omega))

namespace GoString

/-- Go `[]rune(s)`, for the translator. -/
def toRunesM (s : GoString) : GoM (Slice Int32) := pure (toRunes s)

@[spec] theorem toRunesM_spec (s : GoString) :
    ⦃ True ⦄ toRunesM s
    ⦃ fun r => r = toRunes s ∧ r.data.toList = s.runes.map (·.2) ∧ r.size ≤ s.size ⦄ := by
  have := toRunes_spec s
  vcgen [toRunesM]
  all_goals strings_spec_close

/-- Go `string(r)` for a rune `r`, for the translator. -/
def ofRuneM (r : Int32) : GoM GoString := pure (ofRune r)

@[spec] theorem ofRuneM_spec (r : Int32) :
    ⦃ True ⦄ ofRuneM r
    ⦃ fun x => x = ofRune r ∧ 1 ≤ x.size ∧ x.size ≤ 4 ∧
        (0 ≤ r.toInt → r.toInt < 128 → x.data.toList = [UInt8.ofNat r.toInt.toNat]) ⦄ := by
  have := ofRune_size r
  have := ofRune_ascii r
  vcgen [ofRuneM]
  all_goals strings_spec_close

end GoString

namespace Std

/-- Go `strings.SplitN(s, sep, n)`. It panics when it gets 2^63 parts, as
`strings.Split` does. -/
def stringsSplitN (s sep : GoString) (n : GoInt) : GoM (Slice GoString) :=
  if h : (Strings.splitN s sep n.toInt).length < 2 ^ 63 then
    pure ⟨(Strings.splitN s sep n.toInt).toArray, by simpa using h⟩
  else throw (.panic "makeslice: len out of range")

@[spec] theorem stringsSplitN_spec (s sep : GoString) (n : GoInt) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ stringsSplitN s sep n
    ⦃ fun r => r = Strings.splitNSlice s sep n.toInt ∧ r.data.toList = Strings.splitN s sep n.toInt ∧
        (n.toInt ≠ 0 → sep.size ≠ 0 → Strings.joinBytes r.data.toList sep = s.data.toList) ∧
        (n.toInt < 0 → r.data.toList = Strings.split s sep) ∧
        r.size ≤ s.size + 1 ∧ (n.toInt = 0 → r.size = 0) ∧
        (0 < n.toInt → sep.size ≠ 0 → 1 ≤ r.size ∧ (r.size : Int) ≤ n.toInt) ⦄ := by
  have hl := Strings.length_splitN s sep n.toInt
  have ⟨h0, hpos, hj, hn⟩ := Strings.splitN_spec s sep n.toInt
  vcgen [stringsSplitN]
  all_goals first
    | (simp only [List.toList_toArray]; first | exact hj ‹_› ‹_› | exact hn ‹_›)
    | (simp only [Strings.splitNSlice]; rw [dif_pos ‹_›])
    | (simp only [List.size_toArray]; first | omega | simp_all | exact (hpos ‹_› ‹_›).1 | exact (hpos ‹_› ‹_›).2)
    | strings_spec_close

/-- Go `strings.Replace(s, old, new, n)`. It panics when the length of the
result gets to 2^63, where Go runs out of memory. -/
def stringsReplace (s old new : GoString) (n : GoInt) : GoM GoString :=
  if h : (Strings.replaceBytes s old new n.toInt).length < 2 ^ 63 then
    pure ⟨(Strings.replaceBytes s old new n.toInt).toArray, by simpa using h⟩
  else throw (.panic "strings: Replace output too long")

theorem replace_mk (s old new : GoString) (n : Int) (h : (Strings.replaceBytes s old new n).length < 2 ^ 63) :
    (⟨(Strings.replaceBytes s old new n).toArray, by simpa using h⟩ : GoString) = Strings.replace s old new n := by
  apply GoString.ext'
  rw [Strings.replace, GoString.ofBytes_data h]

/-- The facts of the result of `strings.Replace(s, old, new, n)` for the
specs. -/
theorem replace_facts (s old new : GoString) (n : Int) (h : (Strings.replaceBytes s old new n).length < 2 ^ 63) :
    let r : GoString := ⟨(Strings.replaceBytes s old new n).toArray, by simpa using h⟩
    r = Strings.replace s old new n ∧ (n = 0 → r = s) ∧ (old = new → r = s) ∧
      (new.size ≤ old.size → old.size ≠ 0 → r.size ≤ s.size) := by
  intro r
  have hr : r = Strings.replace s old new n := replace_mk s old new n h
  refine ⟨hr, fun h0 => by rw [hr, h0, Strings.replace_zero], fun he => by rw [hr, he, Strings.replace_self],
    fun h1 h2 => ?_⟩
  have := Strings.length_replaceBytes_short s old new n h2 h1
  show (Strings.replaceBytes s old new n).toArray.size ≤ s.size
  simpa using this

@[spec] theorem stringsReplace_spec (s old new : GoString) (n : GoInt) :
    ⦃ (s.size + 1) * (new.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ new.size < 2 ^ 31) ∨
        (new.size ≤ old.size ∧ old.size ≠ 0) ⦄ stringsReplace s old new n
    ⦃ fun r => r = Strings.replace s old new n.toInt ∧ (n.toInt = 0 → r = s) ∧
        r.data.toList = Strings.replaceBytes s old new n.toInt ∧ (old = new → r = s) ∧
        (new.size ≤ old.size → old.size ≠ 0 → r.size ≤ s.size) ⦄ := by
  have hl := Strings.length_replaceBytes_lt s old new n.toInt
  have hf := replace_facts s old new n.toInt
  vcgen [stringsReplace]
  all_goals first
    | exact List.toList_toArray
    | exact (hf ‹_›).1
    | exact (hf ‹_›).2.1 ‹_›
    | exact (hf ‹_›).2.2.1 ‹_›
    | exact (hf ‹_›).2.2.2 ‹_› ‹_›
    | strings_spec_close

/-- Go `strings.ReplaceAll(s, old, new)`. -/
def stringsReplaceAll (s old new : GoString) : GoM GoString :=
  if h : (Strings.replaceBytes s old new (-1)).length < 2 ^ 63 then
    pure ⟨(Strings.replaceBytes s old new (-1)).toArray, by simpa using h⟩
  else throw (.panic "strings: Replace output too long")

@[spec] theorem stringsReplaceAll_spec (s old new : GoString) :
    ⦃ (s.size + 1) * (new.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ new.size < 2 ^ 31) ∨
        (new.size ≤ old.size ∧ old.size ≠ 0) ⦄ stringsReplaceAll s old new
    ⦃ fun r => r = Strings.replaceAll s old new ∧
        r.data.toList = Strings.replaceBytes s old new (-1) ∧ (old = new → r = s) ∧
        (new.size ≤ old.size → old.size ≠ 0 → r.size ≤ s.size) ⦄ := by
  have hl := Strings.length_replaceBytes_lt s old new (-1)
  have hf := replace_facts s old new (-1)
  vcgen [stringsReplaceAll]
  all_goals first
    | exact List.toList_toArray
    | exact (hf ‹_›).1
    | exact (hf ‹_›).2.2.1 ‹_›
    | exact (hf ‹_›).2.2.2 ‹_› ‹_›
    | strings_spec_close

/-- Go `strings.Count(s, substr)`. -/
def stringsCount (s sub : GoString) : GoM GoInt := pure (Strings.countGo s sub)

@[spec] theorem stringsCount_spec (s sub : GoString) :
    ⦃ True ⦄ stringsCount s sub
    ⦃ fun r => r = Strings.countGo s sub ∧
        r = Int64.ofNat (if sub.size = 0 then s.runes.length + 1 else (Strings.split s sub).length - 1) ∧
        (sub.size ≠ 0 → 0 ≤ r.toInt ∧ r.toInt ≤ s.size) ∧
        (s.size + 1 < 2 ^ 63 → 0 ≤ r.toInt ∧ r.toInt ≤ s.size + 1) ⦄ := by
  have hA : sub.size ≠ 0 → 0 ≤ (Strings.countGo s sub).toInt ∧ (Strings.countGo s sub).toInt ≤ s.size := by
    intro h
    rw [Strings.toInt_countGo' s sub h]
    have := (Strings.count_spec s sub h).2
    omega
  have hB : s.size + 1 < 2 ^ 63 →
      0 ≤ (Strings.countGo s sub).toInt ∧ (Strings.countGo s sub).toInt ≤ s.size + 1 := by
    intro h
    rw [Strings.toInt_countGo s sub h]
    have := Strings.count_le s sub
    omega
  vcgen [stringsCount]
  all_goals first
    | rfl
    | exact (hA ‹_›).1
    | exact (hA ‹_›).2
    | exact (hB ‹_›).1
    | exact (hB ‹_›).2

/-- Go `strings.LastIndex(s, substr)`. -/
def stringsLastIndex (s sub : GoString) : GoM GoInt := pure (Strings.lastIndexGo s sub)

@[spec] theorem stringsLastIndex_spec (s sub : GoString) :
    ⦃ True ⦄ stringsLastIndex s sub
    ⦃ fun r => r = Strings.lastIndexGo s sub ∧ -1 ≤ r.toInt ∧
        (0 ≤ r.toInt → r.toInt + sub.size ≤ s.size) ∧
        Strings.IsLastIndex s.data.toList sub.data.toList r.toInt ⦄ := by
  have ⟨h1, h2⟩ := Strings.lastIndexGo_spec s sub
  vcgen [stringsLastIndex]
  all_goals first
    | exact Strings.lastIndexGo_isLastIndex s sub
    | exact (h2 ‹_›).1
    | strings_spec_close

/-- Go `strings.IndexByte(s, c)`. -/
def stringsIndexByte (s : GoString) (c : UInt8) : GoM GoInt := pure (Strings.indexByteGo s c)

@[spec] theorem stringsIndexByte_spec (s : GoString) (c : UInt8) :
    ⦃ True ⦄ stringsIndexByte s c
    ⦃ fun r => r = Strings.indexByteGo s c ∧ -1 ≤ r.toInt ∧
        (0 ≤ r.toInt → r.toInt < s.size ∧ s.at! r.toInt.toNat = c) ∧
        Strings.IsFirstIndex s.data.toList [c] r.toInt ⦄ := by
  have ⟨h1, h2⟩ := Strings.indexByteGo_spec s c
  vcgen [stringsIndexByte]
  all_goals first
    | exact Strings.indexByteGo_isFirstIndex s c
    | exact (h2 ‹_›).1
    | exact (h2 ‹_›).2
    | strings_spec_close

/-- Go `strings.Repeat(s, count)`. It panics for a negative count and when
the length of the result is more than the largest `int`, as Go does. -/
def stringsRepeat (s : GoString) (count : GoInt) : GoM GoString :=
  if count.toInt < 0 then throw (.panic "strings: negative Repeat count")
  else if h : s.size * count.toInt.toNat < 2 ^ 63 then
    pure ⟨(Strings.repeatBytes s count.toInt.toNat).toArray, by
      simp only [List.size_toArray, Strings.length_repeatBytes]; omega⟩
  else throw (.panic "strings: Repeat output length overflow")

@[spec] theorem stringsRepeat_spec (s : GoString) (count : GoInt) :
    ⦃ 0 ≤ count.toInt ∧ (s.size * count.toInt.toNat < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ count.toInt < 2 ^ 31)) ⦄
    stringsRepeat s count
    ⦃ fun r => r.data.toList = Strings.repeatBytes s count.toInt.toNat ∧
        r.size = s.size * count.toInt.toNat ∧ (r.size : Int) = s.size * count.toInt ⦄ := by
  have := Strings.length_repeatBytes s count.toInt.toNat
  have hfit : 0 ≤ count.toInt → (s.size * count.toInt.toNat < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ count.toInt < 2 ^ 31)) →
      s.size * count.toInt.toNat < 2 ^ 63 := by
    rintro h0 (h | ⟨h1, h2⟩)
    · exact h
    · have : s.size * count.toInt.toNat ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have hcast : 0 ≤ count.toInt → ((s.size * count.toInt.toNat : Nat) : Int) = s.size * count.toInt := by
    intro h0
    rw [Int.natCast_mul, Int.toNat_of_nonneg h0]
  vcgen [stringsRepeat]
  all_goals first
    | (simp only [List.size_toArray]; rw [this, hcast (by omega)])
    | (simp only [List.size_toArray]; omega)
    | (exfalso; have := hfit (by omega) (by omega); omega)
    | strings_spec_close

/-- Go calls Builder.Grow on the first malformed byte. A valid encoding
of U+FFFD has width three and does not trigger the allocation. -/
def needsUTF8Repair (s : GoString) : Bool :=
  (GoString.runesFrom s.data 0).any fun p =>
    p.2 == 0xFFFD && (GoString.decodeAt s.data p.1).2 == 1

/-- Go `strings.ToValidUTF8(s, replacement)`. The initial reservation and
the final output length can overflow independently (issue #435). -/
def stringsToValidUTF8 (s repl : GoString) : GoM GoString :=
  if s.size + repl.size ≥ 2 ^ 63 ∧ needsUTF8Repair s = true then
    throw (.panic "strings.Builder.Grow: negative count")
  else if (Strings.toValidUTF8Bytes s.data repl.data.toList 0 false).length ≥ 2 ^ 63 then
    throw (.panic "strings: ToValidUTF8 output too long")
  else pure (Strings.toValidUTF8 s repl)

theorem stringsToValidUTF8_grow_overflow (s repl : GoString)
    (h : s.size + repl.size ≥ 2 ^ 63) (hbad : needsUTF8Repair s = true) :
    stringsToValidUTF8 s repl = throw (.panic "strings.Builder.Grow: negative count") := by
  rw [stringsToValidUTF8, if_pos ⟨h, hbad⟩]

theorem stringsToValidUTF8_output_overflow (s repl : GoString)
    (h : s.size + repl.size < 2 ^ 63)
    (hout : (Strings.toValidUTF8Bytes s.data repl.data.toList 0 false).length ≥ 2 ^ 63) :
    stringsToValidUTF8 s repl = throw (.panic "strings: ToValidUTF8 output too long") := by
  rw [stringsToValidUTF8, if_neg (fun h' => (Nat.not_le.mpr h) h'.1), if_pos hout]

/-- Sufficient bounds for both strings and bytes. A single input byte
can contribute at most one copy of the replacement plus one byte. -/
theorem repair_size (s repl : GoString)
    (h : s.size * (repl.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ repl.size < 2 ^ 31)) :
    s.size + repl.size < 2 ^ 63 ∧
      (Strings.toValidUTF8Bytes s.data repl.data.toList 0 false).length < 2 ^ 63 := by
  have hm : s.size * (repl.size + 1) < 2 ^ 63 := by
    rcases h with h | ⟨h1,h2⟩
    · exact h
    · have : s.size * (repl.size + 1) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
      omega
  constructor
  · by_cases hs : s.size = 0
    · rw [hs, Nat.zero_add]; exact repl.size_lt
    have := Nat.mul_le_mul_right repl.size (show 1 ≤ s.size by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · apply Nat.lt_of_le_of_lt _ hm
    simpa only [Nat.sub_zero, Array.length_toList, GoString.size] using
      Strings.toValidUTF8Bytes_length s.data repl.data.toList 0 false

@[spec] theorem stringsToValidUTF8_spec (s repl : GoString) :
    ⦃ s.size * (repl.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ repl.size < 2 ^ 31) ⦄
    stringsToValidUTF8 s repl
    ⦃ fun r => r = Strings.toValidUTF8 s repl ∧
        r.data.toList = Strings.toValidUTF8Bytes s.data repl.data.toList 0 false ∧
        (repl.size = 0 → r.size ≤ s.size) ∧
        ((∀ j, ∀ hj : j < s.data.size, s.data[j] < 128) → r = s) ⦄ := by
  apply triple_of
  intro hp
  obtain ⟨hcap, hout⟩ := repair_size s repl hp
  refine ⟨Strings.toValidUTF8 s repl, ?_, rfl, GoString.ofBytes_data hout, ?_, ?_⟩
  · rw [stringsToValidUTF8, if_neg (fun h => (Nat.not_le.mpr hcap) h.1), if_neg (Nat.not_le.mpr hout)]
  · intro h0
    have hl := Strings.toValidUTF8Bytes_length s.data repl.data.toList 0 false
    have hr : repl.data.toList.length = 0 := by simpa only [Array.length_toList] using h0
    rw [hr, Nat.sub_zero, Nat.zero_add, Nat.mul_one] at hl
    rw [GoString.size, ← Array.length_toList, Strings.toValidUTF8, GoString.ofBytes_data hout]
    exact hl
  · intro ha
    apply GoString.ext'
    rw [Strings.toValidUTF8, GoString.ofBytes_data hout,
      Strings.toValidUTF8Bytes_ascii s.data repl.data.toList 0 false (fun j _ hj => ha j hj), List.drop_zero]

/-- Go `strings.Fields(s)`. -/
def stringsFields (s : GoString) : GoM (Slice GoString) := pure (Strings.fieldsSlice s)

@[spec] theorem stringsFields_spec (s : GoString) :
    ⦃ True ⦄ stringsFields s
    ⦃ fun r => r = Strings.fieldsSlice s ∧ r.data.toList = Strings.fields s ∧ r.size ≤ s.size ∧
        (∀ f ∈ r.data.toList, Strings.NoSpace f.data.toList) ∧
        ∀ i : Int, 0 ≤ i ∧ i < r.size → 0 < (r.at! i.toNat).size ⦄ := by
  have he := Strings.fieldsSlice_eq s
  have ⟨hl, hf⟩ := Strings.fields_spec s
  have hi : ∀ i : Int, 0 ≤ i ∧ i < (Strings.fieldsSlice s).size →
      0 < ((Strings.fieldsSlice s).at! i.toNat).size := by
    intro i ⟨h0, hi⟩
    have hi' : i.toNat < (Strings.fieldsSlice s).data.size := by
      simp only [Slice.size] at hi; omega
    have hm : (Strings.fieldsSlice s).at! i.toNat ∈ Strings.fields s := by
      rw [← he]
      simp only [Slice.at!]
      rw [getElem!_pos (Strings.fieldsSlice s).data i.toNat hi']
      exact Array.getElem_mem_toList _
    have := (hf _ hm).1
    simp only [GoString.size] at *
    omega
  have hs : (Strings.fieldsSlice s).size ≤ s.size := by
    simp only [Slice.size, ← Array.length_toList, he]; exact hl
  have hn : ∀ f ∈ (Strings.fieldsSlice s).data.toList, Strings.NoSpace f.data.toList := by
    rw [he]; exact fun f h => (hf f h).2
  vcgen [stringsFields]
  all_goals first
    | exact hn
    | exact hn _ ‹_›
    | exact hs
    | exact hi _ ‹_›
    | strings_spec_close

/-- Go `strings.ToUpper(s)`. -/
def stringsToUpper (s : GoString) : GoM GoString :=
  if Strings.caseFits CaseData.upper s then pure (Strings.toUpper s)
  else throw (.panic "strings: case mapping too long")

@[spec] theorem stringsToUpper_spec (s : GoString) :
    ⦃ 4*s.size + 4 < 2^63 ⦄ stringsToUpper s
    ⦃ fun r => r = Strings.toUpper s ∧ (s.size = 0 → r.size = 0) ∧
        (Strings.isAscii s.data.toList = true → r.size = s.size) ⦄ := by
  have h0 : s.size = 0 → (Strings.toUpper s).size = 0 := by
    intro h
    have ha : Strings.isAscii s.data.toList = true := by
      have : s.data.toList = [] := by simpa [GoString.size] using h
      simp [this, Strings.isAscii]
    have := (Strings.toUpper_ascii s ha).2
    omega
  vcgen [stringsToUpper]
  all_goals try exact absurd (Strings.caseFits_of_size CaseData.upper s ‹_›) ‹_›
  all_goals first
    | exact h0 ‹_›
    | exact (Strings.toUpper_ascii s ‹_›).2

/-- Go `strings.EqualFold(s, t)`. -/
def stringsEqualFold (s t : GoString) : GoM Bool := pure (Strings.equalFold s t)

@[spec] theorem stringsEqualFold_spec (s t : GoString) :
    ⦃ True ⦄ stringsEqualFold s t
    ⦃ fun r => r = Strings.equalFold s t ∧ r = Strings.equalFold t s ∧ (s = t → r = true) ⦄ := by
  vcgen [stringsEqualFold]
  all_goals first
    | exact Strings.equalFold_comm s t
    | (subst_vars; exact Strings.equalFold_self _)

/-- Go `strings.Trim(s, cutset)`. -/
def stringsTrim (s cutset : GoString) : GoM GoString := pure (Strings.trim s cutset)

@[spec] theorem stringsTrim_spec (s cutset : GoString) :
    ⦃ True ⦄ stringsTrim s cutset
    ⦃ fun r => r = Strings.trim s cutset ∧ r = Strings.trimLeft (Strings.trimRight s cutset) cutset ∧
        r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ⦄ := by
  vcgen [stringsTrim]
  all_goals first
    | exact Strings.trim_eq s cutset
    | exact Strings.trim_size s cutset
    | simp [Strings.trim, ‹cutset.data.size = 0›]

/-- Go `strings.TrimLeft(s, cutset)`. -/
def stringsTrimLeft (s cutset : GoString) : GoM GoString := pure (Strings.trimLeft s cutset)

@[spec] theorem stringsTrimLeft_spec (s cutset : GoString) :
    ⦃ True ⦄ stringsTrimLeft s cutset
    ⦃ fun r => r = Strings.trimLeft s cutset ∧
        r.data.toList = (if s.size = 0 ∨ cutset.size = 0 then s.data.toList
          else s.data.toList.drop (Strings.trimLeftIdx s.data (Strings.runeSet cutset) 0)) ∧
        r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ∧
        (cutset.size = 1 → (∀ b ∈ cutset.data.toList, b.toNat < 128) →
          Strings.hasPrefix r cutset = false) ⦄ := by
  vcgen [stringsTrimLeft]
  all_goals first
    | exact Strings.trimLeft_data s cutset
    | exact Strings.trimLeft_size s cutset
    | simp [Strings.trimLeft, ‹cutset.data.size = 0›]
    | exact Strings.trimLeft_not_hasPrefix s cutset ‹_› ‹_›

/-- Go `strings.TrimRight(s, cutset)`. -/
def stringsTrimRight (s cutset : GoString) : GoM GoString := pure (Strings.trimRight s cutset)

@[spec] theorem stringsTrimRight_spec (s cutset : GoString) :
    ⦃ True ⦄ stringsTrimRight s cutset
    ⦃ fun r => r = Strings.trimRight s cutset ∧
        r.data.toList = (if s.size = 0 ∨ cutset.size = 0 then s.data.toList
          else s.data.toList.take (Strings.trimRightEnd s.data (Strings.runeSet cutset))) ∧
        r.size ≤ s.size ∧ (cutset.size = 0 → r = s) ⦄ := by
  vcgen [stringsTrimRight]
  all_goals first
    | exact Strings.trimRight_data s cutset
    | exact Strings.trimRight_size s cutset
    | simp [Strings.trimRight, ‹cutset.data.size = 0›]

/-- [Go 1.24.11 strconv.FormatUint](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L14-L20).
Status: exact. -/
def strconvFormatUint (u : UInt64) (base : GoInt) : GoM GoString :=
  if 2 ≤ base.toInt ∧ base.toInt ≤ 36 then pure (Strconv.formatUint u base)
  else throw (.panic "strconv: illegal AppendInt/FormatInt base")

@[go_simp] theorem strconvFormatUint_invalid (v : UInt64) (base : GoInt)
    (hb : ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) :
    strconvFormatUint v base = .error (.panic "strconv: illegal AppendInt/FormatInt base") := by
  simp [strconvFormatUint, hb]
  rfl

@[spec] theorem strconvFormatUint_spec (u : UInt64) (base : GoInt) :
    ⦃ 2 ≤ base.toInt ∧ base.toInt ≤ 36 ⦄ strconvFormatUint u base
    ⦃ fun r => r = Strconv.formatUint u base ∧ 1 ≤ r.size ∧
        Strconv.parseUint r base 64 = (u, none) ⦄ := by
  have h1 : 2 ≤ base.toInt ∧ base.toInt ≤ 36 → 1 ≤ (Strconv.formatUint u base).size := by
    intro hb
    have h := Strconv.formatUint_data u base hb
    have := (Strconv.digitsIn_spec base.toInt.toNat u.toNat (by omega)).1
    have hl := congrArg List.length h
    simp only [Array.length_toList] at hl
    simp only [GoString.size, hl]
    exact List.length_pos_iff.2 this
  vcgen [strconvFormatUint]
  all_goals first
    | exact h1 ‹_›
    | exact (Strconv.formatUint_spec u base ‹_›).2.2
    | strings_spec_close

/-- [Go 1.24.11 strconv.FormatInt](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L25-L31).
Status: exact. -/
def strconvFormatInt (i : Int64) (base : GoInt) : GoM GoString :=
  if 2 ≤ base.toInt ∧ base.toInt ≤ 36 then pure (Strconv.formatInt i base)
  else throw (.panic "strconv: illegal AppendInt/FormatInt base")

@[go_simp] theorem strconvFormatInt_invalid (v : Int64) (base : GoInt)
    (hb : ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) :
    strconvFormatInt v base = .error (.panic "strconv: illegal AppendInt/FormatInt base") := by
  simp [strconvFormatInt, hb]
  rfl

@[spec] theorem strconvFormatInt_spec (i : Int64) (base : GoInt) :
    ⦃ 2 ≤ base.toInt ∧ base.toInt ≤ 36 ⦄ strconvFormatInt i base
    ⦃ fun r => r = Strconv.formatInt i base ∧ 1 ≤ r.size ∧
        Strconv.parseInt r base 64 = (i, none) ⦄ := by
  have h1 : 2 ≤ base.toInt ∧ base.toInt ≤ 36 → 1 ≤ (Strconv.formatInt i base).size := by
    intro hb
    have h := Strconv.formatInt_data i base hb
    have := (Strconv.digitsIn_spec base.toInt.toNat i.toInt.natAbs (by omega)).1
    have hl := congrArg List.length h
    simp only [Array.length_toList] at hl
    simp only [GoString.size, hl]
    split
    · simp
    · exact List.length_pos_iff.2 this
  vcgen [strconvFormatInt]
  all_goals first
    | exact h1 ‹_›
    | exact (Strconv.formatInt_spec i base ‹_›).2
    | strings_spec_close

/-- [Go 1.24.11 strconv.ParseBool](https://github.com/golang/go/blob/go1.24.11/src/strconv/atob.go#L10-L18).
Status: assumption for NumError text, which uses Unicode 17 quoting within size bounds. -/
def strconvParseBool (s : GoString) : GoM (Bool × Option Err) := pure (Strconv.parseBool s)

@[spec] theorem strconvParseBool_spec (s : GoString) :
    ⦃ True ⦄ strconvParseBool s
    ⦃ fun r => r = Strconv.parseBool s ∧
        (r.2 = none ↔ s.data.toList ∈ Strconv.trueStrs ∨ s.data.toList ∈ Strconv.falseStrs) ∧
        (r.1 = true ↔ s.data.toList ∈ Strconv.trueStrs) ⦄ := by
  have := Strconv.parseBool_spec s
  vcgen [strconvParseBool]
  all_goals strings_spec_close

/-- [Go 1.24.11 strconv.FormatBool](https://github.com/golang/go/blob/go1.24.11/src/strconv/atob.go#L21-L26).
Status: exact. -/
def strconvFormatBool (b : Bool) : GoM GoString := pure (Strconv.formatBool b)

@[spec] theorem strconvFormatBool_spec (b : Bool) :
    ⦃ True ⦄ strconvFormatBool b
    ⦃ fun r => r = Strconv.formatBool b ∧ Strconv.parseBool r = (b, none) ∧
        (b = true → r = GoString.ofList [116, 114, 117, 101]) ∧
        (b = false → r = GoString.ofList [102, 97, 108, 115, 101]) ⦄ := by
  vcgen [strconvFormatBool]
  all_goals first
    | exact Strconv.parseBool_formatBool b
    | (subst_vars; rfl)


end Std

end Go2Lean
