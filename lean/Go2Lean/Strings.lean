/-
Models of Go string functions: string `+`, and the `strings`, `strconv` and
`fmt` functions in the table.

Each model is a Lean function that computes what the Go function computes.
Its spec is proved here. The differential test (`go2lean run-diff`) compares
each model with Go.

| Go | Model |
|---|---|
| `a + b` on strings | `GoString.concat` |
| `strings.Split(s, sep)` | `Std.stringsSplit` (`Strings.split`) |
| `strings.HasPrefix(s, prefix)` | `Std.stringsHasPrefix` |
| `strings.Index(s, substr)` | `Std.stringsIndex` (`Strings.index`) |
| `strings.Cut(s, sep)` | `Std.stringsCut` |
| `strings.Contains(s, substr)` | `Std.stringsContains` (`Strings.contains`) |
| `strings.HasSuffix(s, suffix)` | `Std.stringsHasSuffix` (`Strings.hasSuffix`) |
| `strings.TrimPrefix(s, prefix)` | `Std.stringsTrimPrefix` (`Strings.trimPrefix`) |
| `strings.TrimSuffix(s, suffix)` | `Std.stringsTrimSuffix` (`Strings.trimSuffix`) |
| `strings.TrimSpace(s)` | `Std.stringsTrimSpace` (`Strings.trimSpace`) |
| `strings.Join(elems, sep)` | `Std.stringsJoin` (`Strings.join`) |
| `strings.ToLower(s)` | `Std.stringsToLower` (`Strings.toLower`) |
| `strconv.ParseUint(s, base, bitSize)` | `Std.strconvParseUint` (`Strconv.parseUint`) |
| `strconv.ParseInt(s, base, bitSize)` | `Std.strconvParseInt` (`Strconv.parseInt`) |
| `strconv.Atoi(s)` | `Std.strconvAtoi` (`Strconv.atoi`) |
| `strconv.Itoa(i)` | `Std.strconvItoa` (`Strconv.itoa`) |
| `fmt.Errorf(format, args...)` | `errorf` |
| `fmt.Sprintf(format, args...)` | `Std.fmtSprintf` |
| `fmt.Sprint(args...)` | `Std.fmtSprint` |

The text of `fmt.Errorf` is known for the same plain verbs as `fmt.Sprintf`
and for a single plain %q of a string or unnamed byte slice.
Unsupported formats use an opaque fallback.
`fmt.Sprint` gives `sprintText args`: the model knows the text of `%d`,
`%s`, `%t` and `%v` of integers, strings and bools (see "The text of
`fmt.Sprintf`" below), and else it is `opaque` too.

The translator gives the arguments of a `fmt` function as `fmtArg` and
`fmtErrArg` values: the Go type and the value. So two calls with the same
list of arguments have the same arguments in Go, and give the same text.
-/
import Go2Lean.Str
import Go2Lean.CaseData
import Go2Lean.QuoteCore
import Go2Lean.Show

open Std.WP

namespace Go2Lean

namespace GoString

/-- A string from its bytes. A list of 2^63 bytes or more cannot be a Go
string; it gives "" (no model makes one). -/
def ofBytes (l : List UInt8) : GoString :=
  if h : l.length < 2 ^ 63 then ⟨l.toArray, by simpa using h⟩ else default

theorem ofBytes_data {l : List UInt8} (h : l.length < 2 ^ 63) : (ofBytes l).data.toList = l := by
  simp [ofBytes, h]

/-- A Lean string as a Go string: its UTF-8 bytes. -/
def ofString (s : String) : GoString := ofBytes s.toUTF8.toList

/-- The bytes of `a` and then the bytes of `b`, for the text of errors. -/
def append (a b : GoString) : GoString := ofBytes (a.data.toList ++ b.data.toList)

/-- Go `a + b`. A real program runs out of memory before the length gets to
2^63; the model panics there. -/
def concat (a b : GoString) : GoM GoString :=
  if h : a.data.size + b.data.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "string concatenation too long")

@[spec] theorem concat_spec (a b : GoString) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ concat a b
    ⦃ fun r => r.data = a.data ++ b.data ∧ r.size = a.size + b.size ⦄ := by
  vcgen [concat]
  all_goals first
    | contradiction
    | (simp; done)

end GoString

/-! ## Text that the model does not know -/

/-- Bytes that the differential test reads as "any text". -/
def unknownText : GoString := GoString.ofList [0, 63, 0]

/-- The full quoted string, including the two double quotes. -/
def quoteText (s : GoString) : GoString :=
  GoString.ofBytes (Strconv.quote s.data 34 false false)

theorem quoteText_data (s : GoString) (h : (Strconv.quote s.data 34 false false).length < 2^63) :
    (quoteText s).data.toList = Strconv.quote s.data 34 false false :=
  GoString.ofBytes_data h

/-- An argument of a `fmt` function, with its basic Go type `ty` (such as
"int" or "string"). `int ty v`: a value of a signed integer type, as an
`int64`. `uint ty v`: a value of an unsigned integer type, as a `uint64`.
`str ty s`: a string. `bool ty b`: a bool. `val ty s`: a value of another
basic type (a float), with a text `s` that tells two values apart.
`err e`: an `error` (`fmtErrArg`). The model of an error determines the
text that Go prints for it, with the verbs that the translator permits. -/
inductive FmtArg where
  | val (ty : String) (s : String)
  | int (ty : String) (v : Int64)
  | uint (ty : String) (v : UInt64)
  | str (ty : String) (s : GoString)
  | bool (ty : String) (b : Bool)
  | err (e : Option Err)
  deriving Inhabited

/-- A value of a basic type as an argument of a `fmt` function. -/
class FmtVal (α : Type) where
  fmtVal : String → α → FmtArg

instance : FmtVal Int64 := ⟨fun ty x => .int ty x⟩
instance : FmtVal Int32 := ⟨fun ty x => .int ty x.toInt64⟩
instance : FmtVal Int16 := ⟨fun ty x => .int ty x.toInt64⟩
instance : FmtVal Int8 := ⟨fun ty x => .int ty x.toInt64⟩
instance : FmtVal UInt64 := ⟨fun ty x => .uint ty x⟩
instance : FmtVal UInt32 := ⟨fun ty x => .uint ty x.toUInt64⟩
instance : FmtVal UInt16 := ⟨fun ty x => .uint ty x.toUInt64⟩
instance : FmtVal UInt8 := ⟨fun ty x => .uint ty x.toUInt64⟩
instance : FmtVal GoString := ⟨fun ty x => .str ty x⟩
instance : FmtVal Bool := ⟨fun ty x => .bool ty x⟩
/-- Another basic type (a float): its text tells two values apart. -/
instance (priority := low) {α : Type} [GoShow α] : FmtVal α := ⟨fun ty x => .val ty (goShow x)⟩

/-- An argument of a basic type: its Go type and its value. -/
def fmtArg {α : Type} [FmtVal α] (ty : String) (x : α) : FmtArg := FmtVal.fmtVal ty x

@[simp, go_simp] theorem fmtArg_int64 (ty : String) (x : Int64) : fmtArg ty x = .int ty x := rfl
@[simp, go_simp] theorem fmtArg_int32 (ty : String) (x : Int32) : fmtArg ty x = .int ty x.toInt64 := rfl
@[simp, go_simp] theorem fmtArg_int16 (ty : String) (x : Int16) : fmtArg ty x = .int ty x.toInt64 := rfl
@[simp, go_simp] theorem fmtArg_int8 (ty : String) (x : Int8) : fmtArg ty x = .int ty x.toInt64 := rfl
@[simp, go_simp] theorem fmtArg_uint64 (ty : String) (x : UInt64) : fmtArg ty x = .uint ty x := rfl
@[simp, go_simp] theorem fmtArg_uint32 (ty : String) (x : UInt32) : fmtArg ty x = .uint ty x.toUInt64 := rfl
@[simp, go_simp] theorem fmtArg_uint16 (ty : String) (x : UInt16) : fmtArg ty x = .uint ty x.toUInt64 := rfl
@[simp, go_simp] theorem fmtArg_uint8 (ty : String) (x : UInt8) : fmtArg ty x = .uint ty x.toUInt64 := rfl
@[simp, go_simp] theorem fmtArg_string (ty : String) (x : GoString) : fmtArg ty x = .str ty x := rfl
@[simp, go_simp] theorem fmtArg_bool (ty : String) (x : Bool) : fmtArg ty x = .bool ty x := rfl

/-- An `error` argument of a `fmt` function. The translator permits only
verbs that print the text of an error (or "<nil>"), not its dynamic type. -/
def fmtErrArg (e : Option Err) : FmtArg := .err e

/-! ## strings -/

namespace Strings

/-- The parts of `l` between the instances of `sep` (not empty), from the
left, as Go's `genSplit` finds them. `skip` is the number of bytes of a
separator that are still to skip; `cur` is the current part, reversed.
The recursion is on `l`, so the kernel can compute it. -/
def splitAux (sep : List UInt8) : List UInt8 → Nat → List UInt8 → List (List UInt8)
  | [], _, cur => [cur.reverse]
  | _ :: rest, skip + 1, cur => splitAux sep rest skip cur
  | c :: rest, 0, cur =>
    if sep.isPrefixOf (c :: rest) then cur.reverse :: splitAux sep rest (sep.length - 1) []
    else splitAux sep rest 0 (c :: cur)

theorem length_splitAux (sep l : List UInt8) (k : Nat) (cur : List UInt8) :
    1 ≤ (splitAux sep l k cur).length ∧ (splitAux sep l k cur).length ≤ l.length + 1 := by
  induction l generalizing k cur with
  | nil => simp [splitAux]
  | cons c rest ih =>
    cases k with
    | succ k => have := ih k cur; simp only [splitAux, List.length_cons]; omega
    | zero =>
      simp only [splitAux]
      split
      · have := ih (sep.length - 1) []; simp only [List.length_cons]; omega
      · have := ih 0 (c :: cur); simp only [List.length_cons]; omega

/-- The runes of `b` from byte `i`, each as its bytes, as Go's `explode`
gives them: a byte that does not start a valid encoding is one part. -/
def explodeFrom (b : Array UInt8) (i : Nat) : List (List UInt8) :=
  if h : i < b.size then
    (b.extract i (i + max (GoString.decodeAt b i).2 1)).toList ::
      explodeFrom b (i + max (GoString.decodeAt b i).2 1)
  else []
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem length_explodeFrom (b : Array UInt8) (i : Nat) : (explodeFrom b i).length ≤ b.size - i := by
  rw [explodeFrom]
  split
  · have := length_explodeFrom b (i + max (GoString.decodeAt b i).2 1)
    have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
    simp only [List.length_cons]
    omega
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- Go `strings.Split(s, sep)`, as lists of bytes. -/
def splitBytes (s sep : GoString) : List (List UInt8) :=
  if sep.data.size = 0 then explodeFrom s.data 0
  else splitAux sep.data.toList s.data.toList 0 []

/-- Go `strings.Split(s, sep)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:291–319](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L291-L319) -/
def split (s sep : GoString) : List GoString := (splitBytes s sep).map GoString.ofBytes

theorem length_split (s sep : GoString) : (split s sep).length ≤ s.size + 1 := by
  simp only [split, splitBytes, List.length_map]
  split
  · have := length_explodeFrom s.data 0; simp only [GoString.size]; omega
  · have := (length_splitAux sep.data.toList s.data.toList 0 []).2; simpa using this

theorem one_le_length_split (s sep : GoString) (h : sep.size ≠ 0) : 1 ≤ (split s sep).length := by
  simp only [split, splitBytes, List.length_map]
  rw [if_neg (by simpa using h)]
  exact (length_splitAux _ _ 0 []).1

/-- `strings.Split(s, sep)` as a slice, for contracts. It is the result of
the call when the call does not panic. -/
def splitSlice (s sep : GoString) : Slice GoString :=
  if h : (split s sep).length < 2 ^ 63 then ⟨(split s sep).toArray, by simpa using h⟩ else default

/-- Go `strings.HasPrefix(s, prefix)`. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:16–18](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L16-L18) -/
def hasPrefix (s pre : GoString) : Bool := pre.data.toList.isPrefixOf s.data.toList

theorem hasPrefix_iff (s pre : GoString) :
    hasPrefix s pre = true ↔ ∃ t, s.data.toList = pre.data.toList ++ t := by
  simp only [hasPrefix, List.isPrefixOf_iff_prefix, List.IsPrefix]
  exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

/-- The first index from `i` where `sub` starts in `l`. -/
def indexFrom (sub : List UInt8) : List UInt8 → Nat → Option Nat
  | [], i => if sub = [] then some i else none
  | c :: rest, i => if sub.isPrefixOf (c :: rest) then some i else indexFrom sub rest (i + 1)

/-- Go `strings.Index(s, sub)`, with `none` for -1. -/
def index (s sub : GoString) : Option Nat := indexFrom sub.data.toList s.data.toList 0

theorem drop_step (c : UInt8) (rest : List UInt8) (i j : Nat) (hj : i + 1 ≤ j) :
    (c :: rest).drop (j - i) = rest.drop (j - (i + 1)) := by
  have : j - i = (j - (i + 1)) + 1 := by omega
  rw [this, List.drop_succ_cons]

theorem indexFrom_none (sub : List UInt8) (l : List UInt8) (i : Nat) (h : indexFrom sub l i = none) :
    ∀ j, i ≤ j → ¬ sub <+: l.drop (j - i) := by
  induction l generalizing i with
  | nil =>
    by_cases hs : sub = []
    · simp [indexFrom, hs] at h
    · intro j _ hp
      simp only [List.drop_nil, List.prefix_nil] at hp
      exact hs hp
  | cons c rest ih =>
    by_cases hc : sub.isPrefixOf (c :: rest) = true
    · simp [indexFrom, hc] at h
    · simp only [indexFrom, hc, Bool.false_eq_true, if_false] at h
      have h0 : ¬ sub <+: c :: rest := by simpa [List.isPrefixOf_iff_prefix] using hc
      intro j hj
      by_cases hji : j = i
      · subst hji; simpa using h0
      · rw [drop_step c rest i j (by omega)]; exact ih (i + 1) h j (by omega)

theorem indexFrom_some (sub : List UInt8) (l : List UInt8) (i k : Nat) (h : indexFrom sub l i = some k) :
    i ≤ k ∧ k ≤ i + l.length ∧ sub <+: l.drop (k - i) ∧
      ∀ j, i ≤ j → j < k → ¬ sub <+: l.drop (j - i) := by
  induction l generalizing i with
  | nil =>
    by_cases hs : sub = []
    · simp only [indexFrom, hs, if_true, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by simp, by simp [hs], fun j h1 h2 => by omega⟩
    · simp [indexFrom, hs] at h
  | cons c rest ih =>
    by_cases hc : sub.isPrefixOf (c :: rest) = true
    · simp only [indexFrom, hc, if_true, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_, fun j h1 h2 => by omega⟩
      simpa [List.isPrefixOf_iff_prefix] using hc
    · simp only [indexFrom, hc, Bool.false_eq_true, if_false] at h
      have h0 : ¬ sub <+: c :: rest := by simpa [List.isPrefixOf_iff_prefix] using hc
      obtain ⟨h1, hl, h2, h3⟩ := ih (i + 1) h
      refine ⟨by omega, by simp only [List.length_cons]; omega, by rw [drop_step c rest i k (by omega)]; exact h2, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using h0
      · rw [drop_step c rest i j (by omega)]; exact h3 j (by omega) hj2

theorem index_le (s sub : GoString) (k : Nat) (h : index s sub = some k) : k + sub.size ≤ s.size := by
  obtain ⟨_, hk, ⟨t, ht⟩, _⟩ := indexFrom_some sub.data.toList s.data.toList 0 k h
  have := congrArg List.length ht
  simp only [List.length_append, List.length_drop, Array.length_toList, Nat.sub_zero] at this hk
  simp only [GoString.size]
  omega

/-- Go `strings.Index(s, sub)`: the first index of `sub` in `s`, or -1. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:28–106](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L28-L106) -/
def indexGo (s sub : GoString) : Int64 :=
  match index s sub with
  | some k => Int64.ofNat k
  | none => -1

/-- Go `strings.Cut(s, sep)`: the bytes before and after the first `sep`. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:108–113](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L108-L113) -/
def cut (s sep : GoString) : GoString × GoString × Bool :=
  match index s sep with
  | some k => (GoString.ofBytes (s.data.toList.take k),
               GoString.ofBytes (s.data.toList.drop (k + sep.size)), true)
  | none => (s, default, false)

theorem hasPrefix_size (s pre : GoString) (h : hasPrefix s pre = true) : pre.size ≤ s.size := by
  obtain ⟨t, ht⟩ := (hasPrefix_iff s pre).1 h
  have := congrArg List.length ht
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]
  omega

/-- A nonnegative result is a match. Any match forces a nonnegative result
at or before that match, including when the substring is empty. -/
structure IsFirstIndex (s sub : List UInt8) (r : Int) : Prop where
  lower : -1 ≤ r
  found : 0 ≤ r → r + sub.length ≤ s.length ∧ sub <+: s.drop r.toNat
  minimal : ∀ i : Nat, i ≤ s.length → sub <+: s.drop i → 0 ≤ r ∧ r ≤ i

theorem IsFirstIndex.eq_neg_one_iff {s sub : List UInt8} {r : Int} (h : IsFirstIndex s sub r) :
    r = -1 ↔ ∀ i, i ≤ s.length → ¬ sub <+: s.drop i := by
  constructor
  · intro hr i hi hp
    have := (h.minimal i hi hp).1
    omega
  · intro hn
    have := h.lower
    by_cases hne : r = -1
    · exact hne
    obtain ⟨hl, hp⟩ := h.found (by omega)
    exact False.elim (hn r.toNat (by omega) hp)

@[go_simp] theorem indexGo_isFirstIndex (s sub : GoString) :
    IsFirstIndex s.data.toList sub.data.toList (indexGo s sub).toInt := by
  unfold indexGo
  split
  · rename_i k hk
    have hs := s.size_lt
    have hl := index_le s sub k hk
    obtain ⟨_, _, hp, hmin⟩ := indexFrom_some _ _ 0 k hk
    have hk' : (Int64.ofNat k).toInt = k := by
      rw [Int64.toInt_ofNat', Int64.size]
      simp only [GoString.size] at hl
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hk']
    refine ⟨by omega, fun _ => ⟨?_, by simpa using hp⟩, ?_⟩
    · simp only [Array.length_toList, GoString.size] at *
      omega
    · intro i _ hpre
      have : ¬ i < k := fun hi => hmin i (Nat.zero_le i) hi hpre
      omega
  · rename_i hk
    rw [show (-1 : Int64).toInt = -1 by decide]
    refine ⟨by omega, by omega, ?_⟩
    intro i _ hp
    exact False.elim (indexFrom_none _ _ 0 hk i (Nat.zero_le i) hp)

/-- The result of `strings.Index` is -1, or an index where `sub` fits in `s`. -/
theorem indexGo_spec (s sub : GoString) :
    -1 ≤ (indexGo s sub).toInt ∧
      (0 ≤ (indexGo s sub).toInt → (indexGo s sub).toInt + sub.size ≤ s.size) := by
  have h := indexGo_isFirstIndex s sub
  exact ⟨h.lower, fun hr => by simpa [GoString.size] using (h.found hr).1⟩

/-- `strings.Cut`: when `found`, the parts and `sep` have the length of `s`;
else `before` is `s` and `after` is "". -/
theorem cut_spec (s sep : GoString) :
    ((cut s sep).2.2 = true →
      (cut s sep).1.size + sep.size + (cut s sep).2.1.size = s.size) ∧
    ((cut s sep).2.2 = false → (cut s sep).1 = s ∧ (cut s sep).2.1 = default) := by
  have hs := s.size_lt
  simp only [cut]
  split
  · rename_i k hk
    have := index_le s sep k hk
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true]
    rw [GoString.size, GoString.size, GoString.size, ← Array.length_toList,
      ← Array.length_toList (xs := (GoString.ofBytes _).data),
      GoString.ofBytes_data (by simp; omega), GoString.ofBytes_data (by simp; omega)]
    simp only [List.length_take, List.length_drop, Array.length_toList]
    simp only [GoString.size] at *
    omega
  · simp

/-- A successful cut splits the input at the first separator. A failed
cut certifies absence and returns the original input and an empty suffix. -/
structure IsCut (s sep : GoString) (r : GoString × GoString × Bool) : Prop where
  hit : r.2.2 = true → s.data.toList = r.1.data.toList ++ sep.data.toList ++ r.2.1.data.toList ∧
    ∀ i, i < r.1.size → ¬ sep.data.toList <+: s.data.toList.drop i
  miss : r.2.2 = false → r.1 = s ∧ r.2.1 = default ∧
    ∀ i, i ≤ s.size → ¬ sep.data.toList <+: s.data.toList.drop i

@[go_simp] theorem cut_first (s sep : GoString) : IsCut s sep (cut s sep) := by
  unfold cut
  split
  · rename_i k hk
    have hs := s.size_lt
    have hle := index_le s sep k hk
    obtain ⟨_, _, ⟨t, ht⟩, hfirst⟩ := indexFrom_some _ _ 0 k hk
    simp only [Nat.sub_zero] at ht hfirst
    refine ⟨fun _ => ?_, by simp⟩
    simp only [GoString.size]
    rw [← Array.length_toList (xs := (GoString.ofBytes _).data),
      GoString.ofBytes_data (by simp; omega), GoString.ofBytes_data (by simp; omega)]
    constructor
    · rw [← List.drop_drop, ← ht, ← Array.length_toList (xs := sep.data), List.drop_left, List.append_assoc, ht, List.take_append_drop]
    · simpa [List.length_take, Array.length_toList, Nat.min_eq_left (show k ≤ s.data.size by
        simp only [GoString.size] at hle; omega)] using fun i => hfirst i (Nat.zero_le i)
  · rename_i hk
    exact ⟨by simp, fun _ => ⟨rfl, rfl, fun i _ => indexFrom_none _ _ 0 hk i (Nat.zero_le i)⟩⟩

/-- Go `strings.Contains(s, sub)`: `strings.Index(s, sub) >= 0`. Status: exact.
[Go 1.24.11, src/strings/strings.go:62–64](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L62-L64) -/
def contains (s sub : GoString) : Bool := (index s sub).isSome

theorem contains_iff (s sub : GoString) :
    contains s sub = true ↔ ∃ a b, s.data.toList = a ++ sub.data.toList ++ b := by
  constructor
  · intro h
    simp only [contains, Option.isSome_iff_exists] at h
    obtain ⟨k, hk⟩ := h
    obtain ⟨_, _, ⟨t, ht⟩, _⟩ := indexFrom_some sub.data.toList s.data.toList 0 k hk
    refine ⟨s.data.toList.take k, t, ?_⟩
    simp only [Nat.sub_zero] at ht
    rw [List.append_assoc, ht, List.take_append_drop]
  · intro ⟨a, b, h⟩
    simp only [contains]
    cases hi : index s sub with
    | some k => rfl
    | none =>
      exfalso
      have := indexFrom_none sub.data.toList s.data.toList 0 hi a.length (Nat.zero_le _)
      apply this
      rw [h, Nat.sub_zero, List.append_assoc, List.drop_left]
      exact List.prefix_append _ _

/-- Go `strings.HasSuffix(s, suffix)`. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:20–22](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L20-L22) -/
def hasSuffix (s suf : GoString) : Bool := suf.data.toList.isSuffixOf s.data.toList

theorem hasSuffix_iff (s suf : GoString) :
    hasSuffix s suf = true ↔ ∃ t, s.data.toList = t ++ suf.data.toList := by
  simp only [hasSuffix, List.isSuffixOf_iff_suffix, List.IsSuffix]
  exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

/-- Go `strings.TrimPrefix(s, prefix)`. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:129–134](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L129-L134) -/
def trimPrefix (s pre : GoString) : GoString :=
  if hasPrefix s pre then GoString.ofBytes (s.data.toList.drop pre.size) else s

theorem trimPrefix_data (s pre : GoString) (h : hasPrefix s pre = true) :
    (trimPrefix s pre).data.toList = s.data.toList.drop pre.size := by
  have hs := s.size_lt
  simp only [trimPrefix, h, ite_true]
  rw [GoString.ofBytes_data (by simp; omega)]

/-- `strings.TrimPrefix`: if `s` starts with `prefix`, then `prefix` and the
result make `s`; else the result is `s`. -/
theorem trimPrefix_spec (s pre : GoString) :
    (hasPrefix s pre = true → pre.data.toList ++ (trimPrefix s pre).data.toList = s.data.toList) ∧
    (hasPrefix s pre = false → trimPrefix s pre = s) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (hasPrefix_iff s pre).1 h
    rw [trimPrefix_data s pre h, ht, List.drop_left' (by simp)]
  · intro h
    simp [trimPrefix, h]

/-- Go `strings.TrimSuffix(s, suffix)`. Status: exact.
[Go 1.24.11, src/internal/stringslite/strings.go:136–141](https://github.com/golang/go/blob/go1.24.11/src/internal/stringslite/strings.go#L136-L141) -/
def trimSuffix (s suf : GoString) : GoString :=
  if hasSuffix s suf then GoString.ofBytes (s.data.toList.take (s.size - suf.size)) else s

/-- `strings.TrimSuffix`: if `s` ends with `suffix`, then the result and
`suffix` make `s`; else the result is `s`. -/
theorem trimSuffix_spec (s suf : GoString) :
    (hasSuffix s suf = true → (trimSuffix s suf).data.toList ++ suf.data.toList = s.data.toList) ∧
    (hasSuffix s suf = false → trimSuffix s suf = s) := by
  have hs := s.size_lt
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (hasSuffix_iff s suf).1 h
    have hl := congrArg List.length ht
    simp only [List.length_append, Array.length_toList] at hl
    simp only [trimSuffix, h, ite_true]
    simp only [GoString.size] at *
    rw [GoString.ofBytes_data (by simp; omega), ht, List.take_left' (by omega)]
  · intro h
    simp [trimSuffix, h]

/-! ### TrimSpace -/

/-- The UTF-8 encodings of the runes for which `unicode.IsSpace` is true:
'\t', '\n', '\v', '\f', '\r', ' ', U+0085, U+00A0, U+1680, U+2000 to
U+200A, U+2028, U+2029, U+202F, U+205F and U+3000. -/
def spaceEncs : List (List UInt8) :=
  [[9], [10], [11], [12], [13], [32], [0xC2, 0x85], [0xC2, 0xA0], [0xE1, 0x9A, 0x80],
   [0xE2, 0x80, 0x80], [0xE2, 0x80, 0x81], [0xE2, 0x80, 0x82], [0xE2, 0x80, 0x83],
   [0xE2, 0x80, 0x84], [0xE2, 0x80, 0x85], [0xE2, 0x80, 0x86], [0xE2, 0x80, 0x87],
   [0xE2, 0x80, 0x88], [0xE2, 0x80, 0x89], [0xE2, 0x80, 0x8A], [0xE2, 0x80, 0xA8],
   [0xE2, 0x80, 0xA9], [0xE2, 0x80, 0xAF], [0xE2, 0x81, 0x9F], [0xE3, 0x80, 0x80]]

theorem one_le_length_of_space (e : List UInt8) (h : e ∈ spaceEncs) : 1 ≤ e.length := by
  simp only [spaceEncs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h <;> subst h <;> decide

/-- `l` is a sequence of white space runes. -/
def IsSpaces (l : List UInt8) : Prop := ∃ L : List (List UInt8), (∀ e ∈ L, e ∈ spaceEncs) ∧ l = L.flatten

theorem IsSpaces.nil : IsSpaces [] := ⟨[], by simp, rfl⟩

theorem IsSpaces.cons {e l : List UInt8} (he : e ∈ spaceEncs) (h : IsSpaces l) : IsSpaces (e ++ l) := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨e :: L, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨he, hL⟩, by simp⟩

theorem IsSpaces.snoc {e l : List UInt8} (he : e ∈ spaceEncs) (h : IsSpaces l) : IsSpaces (l ++ e) := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨L ++ [e], ?_, by simp⟩
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact hL x hx
  · exact hx ▸ he

/-- `l` starts with the encoding of a white space rune. -/
def startsWithSpace (l : List UInt8) : Bool := spaceEncs.any (·.isPrefixOf l)

/-- `l` ends with the encoding of a white space rune. -/
def endsWithSpace (l : List UInt8) : Bool := spaceEncs.any (·.isSuffixOf l)

/-- Remove white space runes from the start of `l`, at most `n` of them. -/
def trimLeftAux : Nat → List UInt8 → List UInt8
  | 0, l => l
  | n + 1, l =>
    match spaceEncs.find? (·.isPrefixOf l) with
    | some e => trimLeftAux n (l.drop e.length)
    | none => l

/-- Remove white space runes from the end of `l`, at most `n` of them. -/
def trimRightAux : Nat → List UInt8 → List UInt8
  | 0, l => l
  | n + 1, l =>
    match spaceEncs.find? (·.isSuffixOf l) with
    | some e => trimRightAux n (l.take (l.length - e.length))
    | none => l

theorem trimLeftAux_spec (n : Nat) (l : List UInt8) :
    ∃ a, IsSpaces a ∧ l = a ++ trimLeftAux n l := by
  induction n generalizing l with
  | zero => exact ⟨[], IsSpaces.nil, rfl⟩
  | succ n ih =>
    simp only [trimLeftAux]
    split
    · rename_i e he
      have hp := List.find?_some he
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
      obtain ⟨a, ha, h⟩ := ih (l.drop e.length)
      refine ⟨e ++ a, IsSpaces.cons hm ha, ?_⟩
      rw [List.append_assoc, ← h, ← ht, List.drop_left]
    · exact ⟨[], IsSpaces.nil, rfl⟩

theorem trimLeftAux_start (n : Nat) (l : List UInt8) (hn : l.length ≤ n) :
    startsWithSpace (trimLeftAux n l) = false := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; decide
  | succ n ih =>
    simp only [trimLeftAux]
    split
    · rename_i e he
      have hp := List.find?_some he
      have hm := List.mem_of_find?_eq_some he
      have h1 := one_le_length_of_space e hm
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
      apply ih
      rw [← ht, List.drop_left]
      have := congrArg List.length ht
      simp only [List.length_append] at this
      omega
    · rename_i h
      simp only [startsWithSpace, List.any_eq_false]
      intro e he hp
      exact List.find?_eq_none.1 h e he hp

theorem trimRightAux_spec (n : Nat) (l : List UInt8) :
    ∃ b, IsSpaces b ∧ l = trimRightAux n l ++ b := by
  induction n generalizing l with
  | zero => exact ⟨[], IsSpaces.nil, by simp [trimRightAux]⟩
  | succ n ih =>
    simp only [trimRightAux]
    split
    · rename_i e he
      have hp := List.find?_some he
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.1 hp
      obtain ⟨b, hb, h⟩ := ih (l.take (l.length - e.length))
      refine ⟨b ++ e, IsSpaces.snoc hm hb, ?_⟩
      have h2 : l.take (l.length - e.length) = t := by
        rw [← ht, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
      rw [← List.append_assoc, ← h, h2, ht]
    · exact ⟨[], IsSpaces.nil, by simp⟩

theorem trimRightAux_end (n : Nat) (l : List UInt8) (hn : l.length ≤ n) :
    endsWithSpace (trimRightAux n l) = false := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; decide
  | succ n ih =>
    simp only [trimRightAux]
    split
    · rename_i e he
      have hp := List.find?_some he
      have hm := List.mem_of_find?_eq_some he
      have h1 := one_le_length_of_space e hm
      obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.1 hp
      apply ih
      simp only [List.length_take]
      omega
    · rename_i h
      simp only [endsWithSpace, List.any_eq_false]
      intro e he hp
      exact List.find?_eq_none.1 h e he hp

theorem startsWithSpace_append (r b : List UInt8) (h : startsWithSpace r = true) :
    startsWithSpace (r ++ b) = true := by
  simp only [startsWithSpace, List.any_eq_true] at *
  obtain ⟨e, he, hp⟩ := h
  refine ⟨e, he, ?_⟩
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
  exact List.isPrefixOf_iff_prefix.2 ⟨t ++ b, by rw [← ht, List.append_assoc]⟩

/-- Go `strings.TrimSpace` on bytes: remove the white space runes at the
start, then at the end. -/
def trimSpaceBytes (l : List UInt8) : List UInt8 :=
  let m := trimLeftAux l.length l
  trimRightAux m.length m

theorem trimSpaceBytes_spec (l : List UInt8) :
    (∃ a b, IsSpaces a ∧ IsSpaces b ∧ l = a ++ trimSpaceBytes l ++ b) ∧
    startsWithSpace (trimSpaceBytes l) = false ∧ endsWithSpace (trimSpaceBytes l) = false := by
  simp only [trimSpaceBytes]
  obtain ⟨a, ha, hl⟩ := trimLeftAux_spec l.length l
  have hs := trimLeftAux_start l.length l (Nat.le_refl _)
  generalize trimLeftAux l.length l = m at *
  obtain ⟨b, hb, hm⟩ := trimRightAux_spec m.length m
  have he := trimRightAux_end m.length m (Nat.le_refl _)
  generalize trimRightAux m.length m = r at *
  refine ⟨⟨a, b, ha, hb, by rw [hl, hm, List.append_assoc]⟩, ?_, he⟩
  cases h : startsWithSpace r
  · rfl
  · have := startsWithSpace_append r b h
    rw [← hm, hs] at this
    exact absurd this (by simp)


/-- Go `strings.TrimSpace(s)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:1089–1121](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1089-L1121) -/
def trimSpace (s : GoString) : GoString := GoString.ofBytes (trimSpaceBytes s.data.toList)

theorem trimSpace_data (s : GoString) : (trimSpace s).data.toList = trimSpaceBytes s.data.toList := by
  obtain ⟨⟨a, b, _, _, h⟩, _⟩ := trimSpaceBytes_spec s.data.toList
  have hs := s.size_lt
  have := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at this
  exact GoString.ofBytes_data (by omega)

/-- `strings.TrimSpace`: the result is `s` with white space runes removed
at the start and at the end, and it does not start or end with one. -/
@[go_simp] theorem trimSpace_spec (s : GoString) :
    (∃ a b, IsSpaces a ∧ IsSpaces b ∧ s.data.toList = a ++ (trimSpace s).data.toList ++ b) ∧
    startsWithSpace (trimSpace s).data.toList = false ∧
    endsWithSpace (trimSpace s).data.toList = false := by
  rw [trimSpace_data]
  exact trimSpaceBytes_spec s.data.toList

theorem trimSpace_size (s : GoString) : (trimSpace s).size ≤ s.size := by
  obtain ⟨⟨a, b, _, _, h⟩, _⟩ := trimSpace_spec s
  have := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]
  omega

/-- A string that does not start with a white space rune does not have the
prefix `e`, for each white space rune `e`. -/
theorem not_hasPrefix_of_startsWithSpace (s p : GoString) (h : startsWithSpace s.data.toList = false)
    (hp : p.data.toList ∈ spaceEncs) : hasPrefix s p = false := by
  simp only [startsWithSpace, List.any_eq_false] at h
  have := h _ hp
  simp only [hasPrefix]
  cases hh : p.data.toList.isPrefixOf s.data.toList
  · rfl
  · exact absurd hh this

/-- A string that does not end with a white space rune does not have the
suffix `e`, for each white space rune `e`. -/
theorem not_hasSuffix_of_endsWithSpace (s p : GoString) (h : endsWithSpace s.data.toList = false)
    (hp : p.data.toList ∈ spaceEncs) : hasSuffix s p = false := by
  simp only [endsWithSpace, List.any_eq_false] at h
  have := h _ hp
  simp only [hasSuffix]
  cases hh : p.data.toList.isSuffixOf s.data.toList
  · rfl
  · exact absurd hh this

/-! ### Join -/

theorem length_intercalate {α : Type} (sep : List α) (L : List (List α)) :
    (sep.intercalate L).length = sep.length * (L.length - 1) + (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest =>
      rw [List.intercalate_cons_cons]
      simp only [List.length_append, ih, List.length_cons, List.map_cons, List.sum_cons,
        Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega

/-- The sum of the lengths of the strings. -/
def sizes (elems : List GoString) : Nat := (elems.map GoString.size).sum

/-- The bytes of `strings.Join(elems, sep)`. -/
def joinBytes (elems : List GoString) (sep : GoString) : List UInt8 :=
  sep.data.toList.intercalate (elems.map (·.data.toList))

theorem length_joinBytes (elems : List GoString) (sep : GoString) :
    (joinBytes elems sep).length = sep.size * (elems.length - 1) + sizes elems := by
  simp only [joinBytes, length_intercalate, List.length_map, Array.length_toList, sizes,
    List.map_map]
  rfl

/-- Go's overflow checks. The separator check also rejects equality with
the truncated quotient, even if the final byte count would fit. -/
def joinPanics (elems : List GoString) (sep : GoString) : Bool :=
  2 ≤ elems.length &&
    ((0 < sep.size && (2 ^ 63 - 1) / (elems.length - 1) ≤ sep.size) ||
      decide (2 ^ 63 - 1 < sep.size * (elems.length - 1) + sizes elems))

/-- Go `strings.Join(elems, sep)`, for contracts: the result when it does
not panic. Status: exact.
[Go 1.24.11, src/strings/strings.go:483–513](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L483-L513) -/
def join (elems : List GoString) (sep : GoString) : GoString := GoString.ofBytes (joinBytes elems sep)

/-- For a nonempty separator, split at the first match, then resume after
the entire separator. Testing against the full remaining input rules out
earlier matches that overlap the delimiter. -/
inductive SplitAtFirst (sep : List UInt8) : List UInt8 → List (List UInt8) → Prop where
  | last (s) (miss : ∀ i, i < s.length → ¬ sep <+: s.drop i) : SplitAtFirst sep s [s]
  | step (a b parts) (first : ∀ i, i < a.length → ¬ sep <+: (a ++ sep ++ b).drop i)
      (rest : SplitAtFirst sep b parts) : SplitAtFirst sep (a ++ sep ++ b) (a :: parts)

private theorem splitAux_first (sep l : List UInt8) (hs : sep ≠ []) (k : Nat) (cur : List UInt8)
    (h : ∀ i, i < cur.length → ¬ sep <+: (cur.reverse ++ l.drop k).drop i) :
    SplitAtFirst sep (cur.reverse ++ l.drop k) (splitAux sep l k cur) := by
  induction l generalizing k cur with
  | nil =>
    simp only [List.drop_nil, List.append_nil, splitAux] at *
    exact .last _ (by simpa using h)
  | cons c rest ih =>
    cases k with
    | succ k => exact ih k cur h
    | zero =>
      simp only [List.drop_zero, splitAux] at *
      split
      · rename_i hp
        obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
        simp only [List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        rw [← List.cons_append, ← List.append_assoc]
        refine .step _ _ _ ?_ ?_
        · simpa using h
        · simpa using ih ((s0 :: ss).length - 1) [] (by simp)
      · rename_i hp
        have hnext : ∀ i, i < (c :: cur).length → ¬ sep <+: ((c :: cur).reverse ++ rest.drop 0).drop i := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_zero, List.length_cons]
          intro i hi
          by_cases hi' : i < cur.length
          · exact h i hi'
          · have : i = cur.reverse.length := by simp; omega
            rw [this, List.drop_left]
            exact fun hpre => hp (List.isPrefixOf_iff_prefix.mpr hpre)
        simpa using ih 0 (c :: cur) hnext

theorem SplitAtFirst.reassemble {sep s parts} (h : SplitAtFirst sep s parts) :
    sep.intercalate parts = s := by
  induction h with
  | last => simp
  | step a b parts _ rest ih =>
    cases parts with
    | nil => cases rest
    | cons => rw [List.intercalate_cons_cons, ih, List.append_assoc]

private theorem explodeFrom_flatten (b : Array UInt8) (i : Nat) :
    (explodeFrom b i).flatten = b.toList.drop i := by
  rw [explodeFrom]
  split
  · rw [List.flatten_cons, explodeFrom_flatten, Array.toList_extract]
    simpa [List.extract] using List.take_append_drop (max (GoString.decodeAt b i).2 1) (b.toList.drop i)
  · simp [List.drop_eq_nil_of_le (by simp; omega : b.toList.length ≤ i)]
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- Split on rune boundaries for an empty separator, or on successive
leftmost non-overlapping matches. Joining the parts recovers every byte. -/
structure IsSplit (s sep : GoString) (parts : List GoString) : Prop where
  runes : sep.size = 0 → parts.map (·.data.toList) = explodeFrom s.data 0
  cuts : sep.size ≠ 0 → SplitAtFirst sep.data.toList s.data.toList (parts.map (·.data.toList))
  reassemble : joinBytes parts sep = s.data.toList

@[go_simp] theorem split_spec (s sep : GoString) : IsSplit s sep (split s sep) := by
  have hcuts : sep.size ≠ 0 → SplitAtFirst sep.data.toList s.data.toList (splitBytes s sep) := by
    intro hn
    have hs : sep.data.toList ≠ [] := fun he => hn (by simpa [GoString.size] using congrArg List.length he)
    rw [splitBytes, ite_eq_right (show sep.data.size ≠ 0 from hn)]
    simpa using splitAux_first sep.data.toList s.data.toList hs 0 [] (by simp)
  have hj : sep.data.toList.intercalate (splitBytes s sep) = s.data.toList := by
    by_cases hn : sep.size = 0
    · have he : sep.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [GoString.size] using hn)
      have empty (l : List (List UInt8)) : [].intercalate l = l.flatten := by
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => simp
          | cons => rw [List.intercalate_cons_cons, ih]; simp
      simp [splitBytes, show sep.data.size = 0 from hn, he, empty, explodeFrom_flatten]
    · exact (hcuts hn).reassemble
  have hd : (split s sep).map (·.data.toList) = splitBytes s sep := by
    rw [split, List.map_map]
    conv => rhs; rw [← List.map_id (splitBytes s sep)]
    apply List.map_congr_left
    intro x hx
    refine GoString.ofBytes_data ?_
    have hsize := s.size_lt
    obtain ⟨a, b, he⟩ := List.mem_iff_append.mp hx
    have hl := congrArg List.length hj
    rw [length_intercalate, Array.length_toList, he] at hl
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Array.length_toList] at hl
    omega
  refine ⟨?_, by rw [hd]; exact hcuts, by rw [joinBytes, hd]; exact hj⟩
  intro h
  rw [hd, splitBytes, ite_eq_left (show sep.data.size = 0 from h)]

@[go_simp] theorem splitSlice_spec (s sep : GoString) (h : (split s sep).length < 2 ^ 63) :
    IsSplit s sep (splitSlice s sep).data.toList := by
  simpa [splitSlice, h] using split_spec s sep

/-- The byte and length guarantees for every join that passes Go's
overflow checks, including the empty and singleton fast paths. -/
theorem join_exact (elems : List GoString) (sep : GoString) (h : joinPanics elems sep = false) :
    (join elems sep).data.toList = sep.data.toList.intercalate (elems.map (·.data.toList)) ∧
    (join elems sep).size = sep.size * (elems.length - 1) + sizes elems := by
  have hl := length_joinBytes elems sep
  have hb : (joinBytes elems sep).length < 2 ^ 63 := by
    by_cases hlen : 2 ≤ elems.length
    · simp only [joinPanics, hlen, decide_true, Bool.true_and, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h
      omega
    · cases elems with
      | nil => simp [joinBytes]
      | cons a t =>
        cases t with
        | nil => simpa [joinBytes] using a.size_lt
        | cons => simp at hlen
  have hd : (join elems sep).data.toList = joinBytes elems sep := GoString.ofBytes_data hb
  exact ⟨hd, by rw [← hl, ← hd, Array.length_toList]⟩

theorem join_ok (elems : List GoString) (sep : GoString)
    (h : (sep.size + 1) * elems.length + sizes elems < 2 ^ 63) :
    joinPanics elems sep = false ∧ (join elems sep).data.toList = joinBytes elems sep ∧
      (join elems sep).size = sep.size * (elems.length - 1) + sizes elems := by
  have ok : joinPanics elems sep = false := by
    simp only [joinPanics, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff]
    simp only [GoString.size] at *
    generalize sep.data.size = S at *
    generalize elems.length = K at *
    have m1 : (S + 1) * (K - 1) ≤ (S + 1) * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have m2 : S * (K - 1) ≤ (S + 1) * (K - 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    by_cases hk : 2 ≤ K
    · right
      refine ⟨?_, by omega⟩
      have : S + 1 ≤ (2 ^ 63 - 1) / (K - 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      omega
    · left; exact hk
  exact ⟨ok, join_exact elems sep ok⟩

/-! ### ToLower -/

/-- Each byte of `l` is ASCII (less than 0x80). -/
def isAscii (l : List UInt8) : Bool := l.all (fun c => c.toNat < 128)

/-- The ASCII lower case of a byte: 'A' to 'Z' become 'a' to 'z'. -/
def lowerByte (c : UInt8) : UInt8 := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c + 32 else c

/-- Each entry packs a rune and its image in two 21-bit fields.
The generator enumerates the Unicode scalar values in order, omitting
identity mappings. Search the half-open interval [lo, hi). -/
def caseLookup (table : Array Nat) (key lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    let entry := table[mid]!
    if key < entry / 2097152 then caseLookup table key lo mid
    else if entry / 2097152 < key then caseLookup table key (mid + 1) hi
    else entry % 2097152
  else key
termination_by hi - lo
decreasing_by all_goals omega

def caseRune (table : Array Nat) (r : Int32) : Int32 :=
  Int32.ofInt (caseLookup table r.toInt.toNat 0 table.size)

/-- [Go strings.Map](https://github.com/golang/go/blob/go1.27.4/src/strings/strings.go#L513).
Malformed bytes decode individually as U+FFFD, then the mapped runes are
encoded again. Case conversion uses one output rune per input rune. -/
def caseBytes (table : Array Nat) (s : GoString) : List UInt8 :=
  s.runes.flatMap fun p => GoString.encodeRune (caseRune table p.2)

theorem caseBytes_bound (table : Array Nat) (s : GoString) :
    (caseBytes table s).length ≤ 4 * s.size := by
  have aux (l : List (GoInt × Int32)) :
      (l.flatMap fun p => GoString.encodeRune (caseRune table p.2)).length ≤ 4 * l.length := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := (GoString.length_encodeRune (caseRune table p.2)).2
      omega
  exact Nat.le_trans (aux s.runes) (Nat.mul_le_mul_left _ s.size_runeSlice_le')

/-- strings.Map grows by len(s)+utf8.UTFMax on the first change. -/
def caseFits (table : Array Nat) (s : GoString) : Bool :=
  isAscii s.data.toList || caseBytes table s == s.data.toList ||
    (decide (s.size + 4 < 2^63) && decide ((caseBytes table s).length < 2^63))

theorem caseFits_of_size (table : Array Nat) (s : GoString) (h : 4*s.size + 4 < 2^63) :
    caseFits table s = true := by
  have := caseBytes_bound table s
  simp [caseFits, show s.size + 4 < 2^63 by omega, show (caseBytes table s).length < 2^63 by omega]

def toLowerText (s : GoString) := GoString.ofBytes (caseBytes CaseData.lower s)

/-- [Go strings.ToLower](https://github.com/golang/go/blob/go1.27.4/src/strings/strings.go#L708).
Unicode 17.0.0, generated from std/unicode.ToLower. -/
def toLower (s : GoString) : GoString :=
  if isAscii s.data.toList then GoString.ofBytes (s.data.toList.map lowerByte) else toLowerText s

/-- `strings.ToLower` on an ASCII string: each byte in lower case, and the
same length. -/
theorem toLower_ascii (s : GoString) (h : isAscii s.data.toList = true) :
    (toLower s).data.toList = s.data.toList.map lowerByte ∧ (toLower s).size = s.size := by
  have hs := s.size_lt
  have hd : (toLower s).data.toList = s.data.toList.map lowerByte := by
    simp only [toLower, h, ite_true]
    exact GoString.ofBytes_data (by simpa using hs)
  refine ⟨hd, ?_⟩
  have := congrArg List.length hd
  simp only [List.length_map, Array.length_toList] at this
  simpa [GoString.size] using this

/-- `strings.ToLower("")` is "". -/
@[simp] theorem toLower_empty : toLower default = default := by decide

/-! ### Facts for contracts -/

/-- `strings.Contains(s, sub)` is `strings.Index(s, sub) >= 0`. -/
theorem contains_iff_indexGo (s sub : GoString) : contains s sub = true ↔ 0 ≤ (indexGo s sub).toInt := by
  have hs := s.size_lt
  simp only [contains, indexGo]
  split
  · rename_i k hk
    have := index_le s sub k hk
    have hk' : (Int64.ofNat k).toInt = k := by
      rw [Int64.toInt_ofNat']
      simp only [Int64.size]
      exact Int.bmod_eq_of_le (by simp only [GoString.size] at *; omega) (by simp only [GoString.size] at *; omega)
    rw [hk']
    simp only [hk, Option.isSome_some, true_iff]
    omega
  · rename_i hk
    have : (-1 : Int64).toInt = -1 := by decide
    rw [this]
    simp [hk]

theorem contains_size (s sub : GoString) (h : contains s sub = true) : sub.size ≤ s.size := by
  obtain ⟨a, b, hab⟩ := (contains_iff s sub).1 h
  have := congrArg List.length hab
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]
  omega

theorem hasSuffix_size (s suf : GoString) (h : hasSuffix s suf = true) : suf.size ≤ s.size := by
  obtain ⟨t, ht⟩ := (hasSuffix_iff s suf).1 h
  have := congrArg List.length ht
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]
  omega

theorem trimPrefix_size (s pre : GoString) (h : hasPrefix s pre = true) :
    pre.size + (trimPrefix s pre).size = s.size := by
  have := congrArg List.length ((trimPrefix_spec s pre).1 h)
  simp only [List.length_append, Array.length_toList] at this
  simpa [GoString.size] using this

theorem trimSuffix_size (s suf : GoString) (h : hasSuffix s suf = true) :
    (trimSuffix s suf).size + suf.size = s.size := by
  have := congrArg List.length ((trimSuffix_spec s suf).1 h)
  simp only [List.length_append, Array.length_toList] at this
  simpa [GoString.size] using this

/-- `strings.TrimSpace(s)` does not start or end with " ". -/
theorem trimSpace_space (s : GoString) :
    hasPrefix (trimSpace s) (GoString.ofList [32]) = false ∧
      hasSuffix (trimSpace s) (GoString.ofList [32]) = false := by
  obtain ⟨_, h1, h2⟩ := trimSpace_spec s
  have hm : (GoString.ofList [32]).data.toList ∈ spaceEncs := by decide
  exact ⟨not_hasPrefix_of_startsWithSpace _ _ h1 hm, not_hasSuffix_of_endsWithSpace _ _ h2 hm⟩

end Strings

/-! ## strconv -/

namespace Strconv

/-- The value of a byte as a digit, as `strconv` reads it: '0' to '9' are 0
to 9, and 'a' to 'z' and 'A' to 'Z' are 10 to 35. Another byte gives 36,
which is not a digit in a base from 2 to 36. -/
def digitVal (c : UInt8) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 87
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat - 55
  else 36

/-- The value of the digits `l` in base `base`, after the value `n`. -/
def digitsValue (base n : Nat) (l : List UInt8) : Nat := l.foldl (fun n c => n * base + digitVal c) n

/-- `l` is a numeral in base `base`: it is not empty, and each byte is a
digit less than `base`. -/
def isNumeral (base : Nat) (l : List UInt8) : Bool := !l.isEmpty && l.all (fun c => digitVal c < base)

/-- For contracts: the value of `s` as a decimal numeral (bytes '0' to '9'
only, at least one), or -1 if `s` is not one. -/
def decimal (s : GoString) : Int :=
  if isNumeral 10 s.data.toList then digitsValue 10 0 s.data.toList else -1

/-- The kinds of error of `strconv.ParseUint`. -/
inductive NumErr where
  | syntax
  | range

/-- The loop of `strconv.ParseUint`: `n` is the value so far. A byte that is
not a digit gives a syntax error; a value more than `maxVal` gives a range
error, at the first digit where it occurs, as in Go. -/
def parseDigits (base maxVal : Nat) : List UInt8 → Nat → Except NumErr Nat
  | [], n => .ok n
  | c :: cs, n =>
    if base ≤ digitVal c then .error .syntax
    else if maxVal < n * base + digitVal c then .error .range
    else parseDigits base maxVal cs (n * base + digitVal c)

theorem le_digitsValue (base n : Nat) (l : List UInt8) (hb : 1 ≤ base) : n ≤ digitsValue base n l := by
  induction l generalizing n with
  | nil => simp [digitsValue]
  | cons c cs ih =>
    simp only [digitsValue, List.foldl_cons] at *
    have := ih (n * base + digitVal c)
    have : n ≤ n * base := Nat.le_mul_of_pos_right n hb
    omega

/-- What the loop of `strconv.ParseUint` gives, from a value `n` that is not
more than `maxVal`: the value of the digits if each byte is a digit and the
value is not more than `maxVal`, else an error. -/
theorem parseDigits_cases (base maxVal : Nat) (l : List UInt8) (n : Nat) (hb : 1 ≤ base)
    (hn : n ≤ maxVal) :
    match parseDigits base maxVal l n with
    | .ok m => (∀ c ∈ l, digitVal c < base) ∧ m = digitsValue base n l ∧ m ≤ maxVal
    | .error _ => ¬ ((∀ c ∈ l, digitVal c < base) ∧ digitsValue base n l ≤ maxVal) := by
  induction l generalizing n with
  | nil => simp [parseDigits, digitsValue, hn]
  | cons c cs ih =>
    have hv : digitsValue base n (c :: cs) = digitsValue base (n * base + digitVal c) cs := rfl
    by_cases h1 : base ≤ digitVal c
    · simp only [parseDigits, if_pos h1]
      intro ⟨h, _⟩
      have := h c (by simp)
      omega
    · by_cases h2 : maxVal < n * base + digitVal c
      · simp only [parseDigits, if_neg h1, if_pos h2]
        intro ⟨_, h⟩
        have := le_digitsValue base (n * base + digitVal c) cs hb
        omega
      · simp only [parseDigits, if_neg h1, if_neg h2]
        have hi := ih (n * base + digitVal c) (by omega)
        rw [hv]
        split at hi
        · rename_i m hm
          refine ⟨?_, hi.2⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with hx | hx
          · subst hx; omega
          · exact hi.1 x hx
        · rename_i e hm
          intro ⟨h, hle⟩
          exact hi ⟨fun x hx => h x (by simp [hx]), hle⟩

/-- The bit size of `strconv`: 0 is the size of `int`, 64. -/
def bitsOf (bitSize : Int64) : Int := if bitSize.toInt = 0 then 64 else bitSize.toInt

/-- The largest value of a bit size. -/
def maxOf (bitSize : Int64) : Nat := 2 ^ (bitsOf bitSize).toNat - 1

/-- The kinds of error of `strconv`: `ErrSyntax`, `ErrRange`, `ErrBase` and
`ErrBitSize`. -/
inductive UErr where
  | syntax
  | range
  | base
  | bitSize
  deriving DecidableEq

/-- Go's `lower(c)` in `strconv`: the byte with the bit 0x20 set. For a
letter, its lower case. -/
def lowerC (c : UInt8) : Nat := (c ||| 32).toNat

/-- The base and the digits of `strconv.ParseUint` with base 0: "0b", "0o" or
"0x" (or "0B", "0O", "0X") and at least one more byte gives 2, 8 or 16, and
the bytes after the prefix; another string that starts with "0" gives 8 and
the bytes after the "0"; else 10 and all the bytes. -/
def prefix0 (l : List UInt8) : Nat × List UInt8 :=
  match l with
  | c0 :: c :: d :: rest =>
    if c0 = 48 then
      if lowerC c = 98 then (2, d :: rest)
      else if lowerC c = 111 then (8, d :: rest)
      else if lowerC c = 120 then (16, d :: rest)
      else (8, c :: d :: rest)
    else (10, l)
  | [c0, c] => if c0 = 48 then (8, [c]) else (10, l)
  | [c0] => if c0 = 48 then (8, []) else (10, l)
  | [] => (10, [])

/-- The loop of Go's `underscoreOK`: `saw` is '^' at the start, '0' after a
digit or a base prefix, '_' after an underscore, and '!' after another byte. -/
def underscoreLoop (hex : Bool) : List UInt8 → Char → Bool
  | [], saw => saw ≠ '_'
  | c :: rest, saw =>
    if (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (hex = true ∧ 97 ≤ lowerC c ∧ lowerC c ≤ 102) then
      underscoreLoop hex rest '0'
    else if c = 95 then (if saw ≠ '0' then false else underscoreLoop hex rest '_')
    else if saw = '_' then false
    else underscoreLoop hex rest '!'

/-- Go's `underscoreOK(s)` in `strconv`: each '_' is between two digits, or
between a base prefix and a digit. -/
def underscoreOK (l : List UInt8) : Bool :=
  let l := match l with
    | c :: rest => if c = 45 ∨ c = 43 then rest else l
    | [] => []
  match l with
  | c0 :: c1 :: rest =>
    if c0 = 48 ∧ (lowerC c1 = 98 ∨ lowerC c1 = 111 ∨ lowerC c1 = 120) then
      underscoreLoop (decide (lowerC c1 = 120)) rest '0'
    else underscoreLoop false l '^'
  | _ => underscoreLoop false l '^'

/-- `strconv.ParseUint` with base 0, after the checks of `s` and the base: the
base comes from the prefix (`prefix0`), Go skips each '_' in the loop, and
then checks the underscores of the whole string (`underscoreOK`) if there is
one. A range error comes before this check, as in Go. -/
def parseUintBase0 (l : List UInt8) (bitSize : Int64) : Except UErr Nat :=
  if bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize then .error .bitSize
  else
    match parseDigits (prefix0 l).1 (maxOf bitSize) ((prefix0 l).2.filter (· ≠ 95)) 0 with
    | .ok n => if 95 ∈ (prefix0 l).2 ∧ underscoreOK l = false then .error .syntax else .ok n
    | .error .syntax => .error .syntax
    | .error .range => .error .range

/-- `strconv.ParseUint` on the bytes `l`, before the error gets its text. -/
def parseUintCore (l : List UInt8) (base bitSize : Int64) : Except UErr Nat :=
  if l = [] then .error .syntax
  else if ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36) then
    if base.toInt = 0 then parseUintBase0 l bitSize else .error .base
  else if bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize then .error .bitSize
  else
    match parseDigits base.toInt.toNat (maxOf bitSize) l 0 with
    | .ok n => .ok n
    | .error .syntax => .error .syntax
    | .error .range => .error .range

/-- Go diagnoses an empty input before it checks the base, and checks the
base before the bit size. This also fixes the error attached to a lone
sign in ParseInt, which calls the unsigned core on the remaining bytes. -/
theorem parseUintCore_invalid (l : List UInt8) (base bits : Int64)
    (h : (base.toInt ≠ 0 ∧ ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) ∨
      bits.toInt < 0 ∨ 64 < bits.toInt) :
    parseUintCore l base bits =
      .error (if l = [] then .syntax else
        if base.toInt ≠ 0 ∧ ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36) then .base else .bitSize) := by
  by_cases hl : l = []
  · simp [parseUintCore, hl]
  by_cases hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36
  · have hs : bitsOf bits < 0 ∨ 64 < bitsOf bits := by unfold bitsOf; split <;> omega
    simp [parseUintCore, hl, hb, hs]
  by_cases hz : base.toInt = 0
  · have hs : bitsOf bits < 0 ∨ 64 < bitsOf bits := by unfold bitsOf; split <;> omega
    simp [parseUintCore, parseUintBase0, hl, hz, hs]
  · simp [parseUintCore, hl, hb, hz]

/-- Go `strconv.ErrSyntax`, a sentinel. -/
@[go_simp] def errSyntax : Option Err := errorsSentinel "strconv.ErrSyntax" (GoString.ofString "invalid syntax")

/-- Go `strconv.ErrRange`, a sentinel. -/
@[go_simp] def errRange : Option Err := errorsSentinel "strconv.ErrRange" (GoString.ofString "value out of range")

/-- Go `strconv.NumError`. An error of a `strconv` function is a
`*strconv.NumError`, and `errors.As` can find it (its `ErrType` instance is
in `lean/Go2Lean/Errors.lean`). The model has no pointers: the error keeps
the value. -/
structure NumError where
  /-- The function: "ParseUint", "Atoi" and the like. -/
  Func : GoString := default
  /-- The input. -/
  Num : GoString := default
  /-- The reason: `ErrSyntax`, `ErrRange`, or another error. -/
  Err : Option Go2Lean.Err := none
  deriving Inhabited, Repr

/-- Go `(*strconv.NumError).Error()`: "strconv." + Func + ": parsing " +
Quote(Num) + ": " + the text of Err. -/
def NumError.text (x : NumError) : GoString :=
  (GoString.ofString "strconv.").append (x.Func.append ((GoString.ofString ": parsing ").append
    ((quoteText x.Num).append ((GoString.ofString ": ").append (Go2Lean.Err.textOf x.Err)))))

/-- A `*strconv.NumError` as an error: a pointer to a value of an error type
(`Err.val`), that wraps its `Err` field. -/
def NumError.toErr (x : NumError) : Option Go2Lean.Err :=
  some (.val "strconv.NumError" true [.str x.Func, .str x.Num] [x.Err] x.text x.Err)

/-- The `*strconv.NumError` of the function `fn` on `s`. It wraps
`ErrSyntax`, `ErrRange`, or a new error for a base or a bit size that is not
valid. -/
def numError (fn : String) (s : GoString) (e : UErr) (base bitSize : Int64) : Option Err :=
  let inner := match e with
    | .syntax => errSyntax
    | .range => errRange
    | .base => errorsNew (GoString.ofString ("invalid base " ++ toString base.toInt))
    | .bitSize => errorsNew (GoString.ofString ("invalid bit size " ++ toString bitSize.toInt))
  NumError.toErr { Func := GoString.ofString fn, Num := s, Err := inner }

/-- Go `strconv.ParseUint(s, base, bitSize)`. On a value that is too large,
it gives the largest value of `bitSize` and an error, as Go does. -/
def parseUint (s : GoString) (base bitSize : Int64) : UInt64 × Option Err :=
  match parseUintCore s.data.toList base bitSize with
  | .ok n => (UInt64.ofNat n, none)
  | .error .range => (UInt64.ofNat (maxOf bitSize), numError "ParseUint" s .range base bitSize)
  | .error e => (0, numError "ParseUint" s e base bitSize)

theorem maxOf_lt (bitSize : Int64) (h : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64) :
    maxOf bitSize < 2 ^ (bitsOf bitSize).toNat ∧ 2 ^ (bitsOf bitSize).toNat ≤ 2 ^ 64 := by
  have h1 : 0 < 2 ^ (bitsOf bitSize).toNat := Nat.pow_pos (by decide)
  have h2 : 2 ^ (bitsOf bitSize).toNat ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [maxOf]
  omega

/-- The spec of `strconv.ParseUint`, for a base from 2 to 36 and a bit size
from 0 to 64. Let B be the bit size (64 for 0). The error is nil if and only
if `s` is a numeral in the base with a value less than 2^B, and then the
result is that value. The result is always less than 2^B. -/
theorem parseUint_spec (s : GoString) (base bitSize : Int64)
    (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) (hs : 0 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s base bitSize).2 = none ↔
      isNumeral base.toInt.toNat s.data.toList = true ∧
        digitsValue base.toInt.toNat 0 s.data.toList < 2 ^ (bitsOf bitSize).toNat) ∧
    ((parseUint s base bitSize).2 = none →
      (parseUint s base bitSize).1.toNat = digitsValue base.toInt.toNat 0 s.data.toList) ∧
    (parseUint s base bitSize).1.toNat < 2 ^ (bitsOf bitSize).toNat := by
  have hbits : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64 := by
    simp only [bitsOf]; split <;> omega
  have ⟨hmax, h64⟩ := maxOf_lt bitSize hbits
  have hpos : 0 < 2 ^ (bitsOf bitSize).toNat := Nat.pow_pos (by decide)
  simp only [parseUint, parseUintCore]
  by_cases hl : s.data.toList = []
  · simp only [hl, if_true, isNumeral, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, false_and, iff_false, reduceCtorEq, not_false_eq_true,
      UInt64.toNat_zero, false_implies, true_and, numError, NumError.toErr]
    omega
  · rw [if_neg hl, if_neg (by omega), if_neg (by omega)]
    have hc := parseDigits_cases base.toInt.toNat (maxOf bitSize) s.data.toList 0 (by omega)
      (Nat.zero_le _)
    have hnum : isNumeral base.toInt.toNat s.data.toList = true ↔
        ∀ c ∈ s.data.toList, digitVal c < base.toInt.toNat := by
      unfold isNumeral
      cases h : s.data.toList with
      | nil => exact absurd h hl
      | cons a t => simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true,
          decide_eq_true_eq]
    split at hc
    · rename_i m hm
      rw [hm]
      obtain ⟨h1, h2, h3⟩ := hc
      simp only [true_iff, forall_const]
      have : m < 2 ^ 64 := by omega
      refine ⟨⟨hnum.2 h1, by omega⟩, ?_, ?_⟩
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this, h2]
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]; omega
    · rename_i e hm
      rw [hm]
      have hne : ¬ (isNumeral base.toInt.toNat s.data.toList = true ∧
          digitsValue base.toInt.toNat 0 s.data.toList < 2 ^ (bitsOf bitSize).toNat) := by
        intro ⟨h1, h2⟩
        exact hc ⟨hnum.1 h1, by simp only [maxOf]; omega⟩
      cases e <;> simp only [numError, NumError.toErr, reduceCtorEq, false_iff, hne, not_false_eq_true,
        false_implies, true_and, UInt64.toNat_zero, hpos]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hmax

/-- `decimal(s)` and `strconv.ParseUint(s, 10, bitSize)` for a bit size from 1 to
64: the error is nil if and only if `decimal(s)` is from 0 to 2^bitSize − 1,
and then the result is `decimal(s)`. -/
theorem parseUint_decimal (s : GoString) (bitSize : Int64) (hs : 1 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s 10 bitSize).2 = none ↔ 0 ≤ decimal s ∧ decimal s < ((2 ^ bitSize.toInt.toNat : Nat) : Int)) ∧
    ((parseUint s 10 bitSize).2 = none → ((parseUint s 10 bitSize).1.toNat : Int) = decimal s) ∧
    (parseUint s 10 bitSize).1.toNat < 2 ^ bitSize.toInt.toNat := by
  have h := parseUint_spec s 10 bitSize (by decide) (by omega)
  have hb : bitsOf bitSize = bitSize.toInt := by simp only [bitsOf]; split <;> omega
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [hb, h10] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hp : 0 < 2 ^ bitSize.toInt.toNat := Nat.pow_pos (by decide)
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    simp only [decimal]
    split
    · rename_i hn; simp only [hn, true_and]; omega
    · rename_i hn
      exact ⟨fun h => absurd h.1 hn, fun h => by omega⟩
  · intro he
    rw [h2 he]
    have := (h1.1 he).1
    simp [decimal, this]

/-- `strconv.ParseUint` with a bit size that is not from 0 to 64 always gives
an error. -/
theorem parseUint_bitSize_err (s : GoString) (base bitSize : Int64)
    (h : bitSize.toInt < 0 ∨ 64 < bitSize.toInt) : (parseUint s base bitSize).2 ≠ none := by
  have hb : bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize := by simp only [bitsOf]; split <;> omega
  have hc : ∀ n, parseUintCore s.data.toList base bitSize ≠ .ok n := by
    intro n
    by_cases h1 : s.data.toList = [] <;> by_cases h2 : (2 ≤ base.toInt ∧ base.toInt ≤ 36) <;>
      by_cases h3 : base.toInt = 0 <;> simp [parseUintCore, parseUintBase0, h1, h2, h3, hb]
  simp only [parseUint]
  split <;> rename_i heq
  · exact absurd heq (hc _)
  · simp [numError, NumError.toErr]
  · simp [numError, NumError.toErr]


/-- In the loop of `strconv.ParseUint`, a string of digits never gives a
syntax error. -/
theorem parseDigits_ne_syntax (base maxVal : Nat) (l : List UInt8) (n : Nat)
    (h : ∀ c ∈ l, digitVal c < base) : parseDigits base maxVal l n ≠ .error .syntax := by
  induction l generalizing n with
  | nil => simp [parseDigits]
  | cons c cs ih =>
    have hc := h c (by simp)
    simp only [parseDigits, if_neg (show ¬ base ≤ digitVal c by omega)]
    split
    · simp
    · exact ih _ (fun x hx => h x (by simp [hx]))

/-- `strconv.ParseUint` with an error gives 0 or the largest value of the
bit size; for a numeral that is too large, it gives the largest value. -/
theorem parseUint_err (s : GoString) (base bitSize : Int64)
    (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) (hs : 0 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s base bitSize).2 ≠ none →
      (parseUint s base bitSize).1.toNat = 0 ∨ (parseUint s base bitSize).1.toNat = maxOf bitSize) ∧
    (isNumeral base.toInt.toNat s.data.toList = true → maxOf bitSize < digitsValue base.toInt.toNat 0 s.data.toList →
      (parseUint s base bitSize).1.toNat = maxOf bitSize) := by
  have hbits : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64 := by
    simp only [bitsOf]; split <;> omega
  have ⟨hmax, h64⟩ := maxOf_lt bitSize hbits
  have hm : (UInt64.ofNat (maxOf bitSize)).toNat = maxOf bitSize := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [parseUint, parseUintCore]
  by_cases hl : s.data.toList = []
  · simp [hl, isNumeral]
  · rw [if_neg hl, if_neg (by omega), if_neg (by omega)]
    have hc := parseDigits_cases base.toInt.toNat (maxOf bitSize) s.data.toList 0 (by omega)
      (Nat.zero_le _)
    have hsx := parseDigits_ne_syntax base.toInt.toNat (maxOf bitSize) s.data.toList 0
    split at hc
    · rename_i m hm'
      rw [hm']
      simp only [ne_eq, not_true_eq_false, false_implies, true_and]
      intro _ h
      omega
    · rename_i e hm'
      rw [hm']
      cases e
      · simp only [UInt64.toNat_zero, true_or, implies_true, true_and]
        intro hn
        have : ∀ c ∈ s.data.toList, digitVal c < base.toInt.toNat := by
          unfold isNumeral at hn
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
          exact hn.2
        exact absurd hm' (hsx this)
      · simp only [hm, or_true, implies_true, true_and]

/-- `strconv.ParseUint(s, 10, bitSize)` for a bit size B from 1 to 64, when
it gives an error: a decimal numeral of 2^B or more gives 2^B - 1, and a
string that is not a decimal numeral gives 0 or 2^B - 1 (Go stops at the
first error: "70000x" with 16 bits is a range error, "x" is a syntax error). -/
theorem parseUint_decimal_err (s : GoString) (bitSize : Int64) (hs : 1 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    (((2 ^ bitSize.toInt.toNat : Nat) : Int) ≤ decimal s →
      (parseUint s 10 bitSize).1.toNat = 2 ^ bitSize.toInt.toNat - 1) ∧
    (decimal s < 0 → (parseUint s 10 bitSize).1.toNat = 0 ∨
      (parseUint s 10 bitSize).1.toNat = 2 ^ bitSize.toInt.toNat - 1) := by
  have ⟨e1, _, _⟩ := parseUint_decimal s bitSize hs
  have ⟨f1, f2⟩ := parseUint_err s 10 bitSize (by decide) (by omega)
  have hb : bitsOf bitSize = bitSize.toInt := by simp only [bitsOf]; split <;> omega
  have hm : maxOf bitSize = 2 ^ bitSize.toInt.toNat - 1 := by simp only [maxOf, hb]
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [h10, hm] at f2
  rw [hm] at f1
  constructor
  · intro h
    have hn : isNumeral 10 s.data.toList = true := by
      cases hn : isNumeral 10 s.data.toList
      · simp only [decimal, hn, Bool.false_eq_true, ite_false] at h; omega
      · rfl
    apply f2 hn
    simp only [decimal, hn, ite_true] at h
    omega
  · intro h
    apply f1
    intro he
    have := (e1.1 he).1
    omega
/-- The sign of a `strconv.ParseInt` input and the rest: a '+' or '-' at the
start is the sign. -/
def signOf (l : List UInt8) : Bool × List UInt8 :=
  match l with
  | c :: rest => if c = 43 then (false, rest) else if c = 45 then (true, rest) else (false, l)
  | [] => (false, [])

/-- The value of `l` as an optional sign and a numeral in base `base`, or
`none` if it is not one. -/
def intValue (base : Nat) (l : List UInt8) : Option Int :=
  if isNumeral base (signOf l).2 then
    some (if (signOf l).1 then -(digitsValue base 0 (signOf l).2 : Int) else digitsValue base 0 (signOf l).2)
  else none

/-- The end of `strconv.ParseInt`: the range check of the value `un` with
the sign `neg`, as in Go. -/
def signedResult (fn : String) (s : GoString) (base bitSize : Int64) (neg : Bool) (un : Nat) :
    Int64 × Option Err :=
  let cutoff := 2 ^ ((bitsOf bitSize).toNat - 1)
  if !neg && decide (cutoff ≤ un) then (Int64.ofNat (cutoff - 1), numError fn s .range base bitSize)
  else if neg && decide (cutoff < un) then (Int64.ofInt (-(cutoff : Int)), numError fn s .range base bitSize)
  else (Int64.ofInt (if neg then -(un : Int) else un), none)

/-- Go `strconv.ParseInt(s, base, bitSize)` with the name `fn` in the error
(`strconv.Atoi` is `ParseInt(s, 10, 0)` with the name "Atoi"). The model
copies the code of Go: it calls `ParseUint` on the digits after the sign,
and a range error from `ParseUint` gives the largest value of the bit size,
which then goes through the range check of `ParseInt`. -/
def parseIntWith (fn : String) (s : GoString) (base bitSize : Int64) : Int64 × Option Err :=
  if s.data.toList = [] then (0, numError fn s .syntax base bitSize)
  else
    match parseUintCore (signOf s.data.toList).2 base bitSize with
    | .ok un => signedResult fn s base bitSize (signOf s.data.toList).1 un
    | .error .range => signedResult fn s base bitSize (signOf s.data.toList).1 (maxOf bitSize)
    | .error e => (0, numError fn s e base bitSize)

/-- Go `strconv.ParseInt(s, base, bitSize)`. -/
def parseInt (s : GoString) (base bitSize : Int64) : Int64 × Option Err :=
  parseIntWith "ParseInt" s base bitSize

/-- Go `strconv.Atoi(s)`. -/
def atoi (s : GoString) : Int64 × Option Err := parseIntWith "Atoi" s 10 0

theorem toInt_ofInt_of_range (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : (Int64.ofInt v).toInt = v := by
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by simp only [Int64.size]; omega) (by simp only [Int64.size]; omega)

theorem isNumeral_iff (base : Nat) (l : List UInt8) :
    isNumeral base l = true ↔ l ≠ [] ∧ ∀ c ∈ l, digitVal c < base := by
  unfold isNumeral
  cases l with
  | nil => simp
  | cons a t => simp

theorem signedResult_spec (fn : String) (s : GoString) (base bitSize : Int64) (neg : Bool) (un H : Nat)
    (hH : 2 ^ ((bitsOf bitSize).toNat - 1) = H) (h2 : 2 ≤ H) (h63 : H ≤ 2 ^ 63) :
    ((signedResult fn s base bitSize neg un).2 = none ↔
      -(H : Int) ≤ (if neg then -(un : Int) else un) ∧ (if neg then -(un : Int) else un) < H) ∧
    ((signedResult fn s base bitSize neg un).2 = none →
      (signedResult fn s base bitSize neg un).1.toInt = (if neg then -(un : Int) else un)) ∧
    -(H : Int) ≤ (signedResult fn s base bitSize neg un).1.toInt ∧
    (signedResult fn s base bitSize neg un).1.toInt < H := by
  simp only [signedResult, hH]
  cases neg
  · by_cases h1 : H ≤ un
    · have : (Int64.ofNat (H - 1)).toInt = ((H - 1 : Nat) : Int) := by
        rw [Int64.toInt_ofNat']
        exact Int.bmod_eq_of_le (by simp only [Int64.size]; omega) (by simp only [Int64.size]; omega)
      simp only [Bool.not_false, h1, decide_true, Bool.and_self, ite_true, numError, NumError.toErr, reduceCtorEq,
        false_iff, false_implies, true_and, this, Bool.false_eq_true, ite_false]
      omega
    · simp only [Bool.not_false, h1, decide_false, Bool.and_false, Bool.false_and, ite_false,
        Bool.false_eq_true, true_implies]
      rw [toInt_ofInt_of_range _ (by omega) (by omega)]
      refine ⟨⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩, rfl, by omega, by omega⟩
  · by_cases h1 : H < un
    · simp only [Bool.not_true, Bool.false_and, h1, decide_true, Bool.and_self, ite_true,
        Bool.false_eq_true, ite_false, numError, NumError.toErr, reduceCtorEq, false_iff, false_implies, true_and]
      rw [toInt_ofInt_of_range _ (by omega) (by omega)]
      omega
    · simp only [Bool.not_true, Bool.false_and, h1, decide_false, Bool.and_false, ite_false,
        Bool.false_eq_true, ite_true, true_implies]
      rw [toInt_ofInt_of_range _ (by omega) (by omega)]
      refine ⟨⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩, rfl, by omega, by omega⟩

/-- The spec of `strconv.ParseInt` (and of `strconv.Atoi`, with base 10 and
bit size 0), for a base from 2 to 36 and a bit size B from 2 to 64 (0 is
64). Let H be 2^(B-1). The error is nil if and only if `s` is an optional
sign and a numeral in the base, with a value from -H to H - 1, and then the
result is that value. The result is always from -H to H - 1. A bit size of 1
is not in the spec: there Go gives -1 and no error for "-5", and so does the
model. -/
theorem parseIntWith_spec (fn : String) (s : GoString) (base bitSize : Int64) (H : Nat)
    (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) (hs : 2 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64)
    (hH : 2 ^ ((bitsOf bitSize).toNat - 1) = H) :
    ((parseIntWith fn s base bitSize).2 = none ↔
      ∃ v, intValue base.toInt.toNat s.data.toList = some v ∧ -(H : Int) ≤ v ∧ v < H) ∧
    (∀ v, intValue base.toInt.toNat s.data.toList = some v →
      (parseIntWith fn s base bitSize).2 = none → (parseIntWith fn s base bitSize).1.toInt = v) ∧
    -(H : Int) ≤ (parseIntWith fn s base bitSize).1.toInt ∧
    (parseIntWith fn s base bitSize).1.toInt < H := by
  have h63 : H ≤ 2 ^ 63 := hH ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ≤ H := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ (bitsOf bitSize).toNat - 1 by omega)
    rw [hH] at this
    simpa using this
  have hM : maxOf bitSize = 2 * H - 1 := by
    have : 2 ^ (bitsOf bitSize).toNat = 2 * H := by
      rw [← hH, ← Nat.pow_succ']
      congr 1
      omega
    simp only [maxOf]
    omega
  have hbits : ¬ (bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize) := by omega
  have hbase : ¬ ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36) := by omega
  have hsr := fun un => signedResult_spec fn s base bitSize (signOf s.data.toList).1 un H hH h2 h63
  have hv : intValue base.toInt.toNat s.data.toList =
      if isNumeral base.toInt.toNat (signOf s.data.toList).2 then
        some (if (signOf s.data.toList).1 then -(digitsValue base.toInt.toNat 0 (signOf s.data.toList).2 : Int)
          else digitsValue base.toInt.toNat 0 (signOf s.data.toList).2)
      else none := rfl
  rw [hv]
  simp only [parseIntWith]
  have hl0 : s.data.toList = [] → (signOf s.data.toList).2 = [] := by
    intro h; rw [h]; rfl
  generalize (signOf s.data.toList) = p at *
  obtain ⟨neg, d⟩ := p
  simp only at *
  by_cases hl : s.data.toList = []
  · have := hl0 hl
    subst this
    simp only [hl, ite_true, numError, NumError.toErr, reduceCtorEq, isNumeral, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ite_false, false_iff, false_implies, implies_true, true_and,
      Int64.toInt_zero]
    refine ⟨fun ⟨v, hv, _⟩ => absurd hv (by simp), by omega, by omega⟩
  · rw [if_neg hl]
    simp only [parseUintCore, hbits, hbase, ite_false]
    by_cases hdn : d = []
    · subst hdn
      simp only [ite_true, numError, NumError.toErr, reduceCtorEq, isNumeral, List.isEmpty_nil, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ite_false, false_iff, false_implies, implies_true, true_and,
        Int64.toInt_zero]
      refine ⟨fun ⟨v, hv, _⟩ => absurd hv (by simp), by omega, by omega⟩
    · rw [if_neg hdn]
      have hc := parseDigits_cases base.toInt.toNat (maxOf bitSize) d 0 (by omega) (Nat.zero_le _)
      have hni := isNumeral_iff base.toInt.toNat d
      split at hc
      · rename_i m hm
        rw [hm]
        simp only
        obtain ⟨h1, h2, h3⟩ := hc
        have hnum : isNumeral base.toInt.toNat d = true := hni.2 ⟨hdn, h1⟩
        simp only [hnum, ite_true, Option.some.injEq, exists_eq_left']
        obtain ⟨r1, r2, r3, r4⟩ := hsr m
        subst h2
        exact ⟨r1, fun v hv he => by rw [← hv]; exact r2 he, r3, r4⟩
      · rename_i e hm
        rw [hm]
        have hbad' : ¬ ∃ v, (if isNumeral base.toInt.toNat d = true then
            some (if neg = true then -(digitsValue base.toInt.toNat 0 d : Int) else digitsValue base.toInt.toNat 0 d)
            else none) = some v ∧ -(H : Int) ≤ v ∧ v < H := by
          intro ⟨v, hv, hlo, hhi⟩
          split at hv
          · rename_i hn
            simp only [Option.some.injEq] at hv
            apply hc ⟨(hni.1 hn).2, ?_⟩
            subst hv
            cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hlo hhi <;> omega
          · simp at hv
        cases e with
        | range =>
          simp only
          obtain ⟨r1, r2, r3, r4⟩ := hsr (maxOf bitSize)

          have hne : (signedResult fn s base bitSize neg (maxOf bitSize)).2 ≠ none := by
            intro he
            have := r1.1 he
            cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at this <;> omega
          exact ⟨⟨fun he => absurd he hne, fun h => absurd h hbad'⟩, fun v _ he => absurd he hne, r3, r4⟩
        | _ =>
          simp only [numError, NumError.toErr, reduceCtorEq, false_iff, false_implies, implies_true, true_and,
            Int64.toInt_zero]
          exact ⟨hbad', by omega, by omega⟩

/-- The string "-". -/
def minus : GoString := GoString.ofList [45]

/-- The string "+". -/
def plus : GoString := GoString.ofList [43]

/-- The literal "-" of a contract is `minus`. -/
theorem minus_eq (h : [(45 : UInt8)].length < 2 ^ 63) : GoString.ofList [45] h = minus := rfl

/-- The literal "+" of a contract is `plus`. -/
theorem plus_eq (h : [(43 : UInt8)].length < 2 ^ 63) : GoString.ofList [43] h = plus := rfl


theorem digitVal_sign (c : UInt8) (h : c = 43 ∨ c = 45) : digitVal c = 36 := by
  rcases h with h | h <;> subst h <;> decide

theorem decimal_eq (s : GoString) :
    decimal s = if isNumeral 10 s.data.toList then (digitsValue 10 0 s.data.toList : Int) else -1 := rfl

/-- The sign of `s` in the words of contracts: with a '-', `signOf` gives
the rest, which is `strings.TrimPrefix(s, "-")`; else `signOf` gives
`strings.TrimPrefix(s, "+")`. A string with a sign is not a decimal numeral. -/
theorem sign_cases (s : GoString) :
    (Strings.hasPrefix s minus = true ∧ Strings.hasPrefix s plus = false ∧
      signOf s.data.toList = (true, (Strings.trimPrefix s minus).data.toList) ∧ decimal s = -1) ∨
    (Strings.hasPrefix s minus = false ∧
      signOf s.data.toList = (false, (Strings.trimPrefix s plus).data.toList) ∧
      (Strings.hasPrefix s plus = true → decimal s = -1) ∧
      (Strings.hasPrefix s plus = false → Strings.trimPrefix s plus = s)) := by
  have hm : minus.data.toList = [45] := rfl
  have hp : plus.data.toList = [43] := rfl
  have hpre : ∀ c : UInt8, ∀ rest, [c].isPrefixOf (c :: rest) = true := by
    intro c rest; simp [List.isPrefixOf]
  have hnum : ∀ c rest, (c = 43 ∨ c = 45) → isNumeral 10 (c :: rest) = false := by
    intro c rest hc
    cases h : isNumeral 10 (c :: rest)
    · rfl
    · have := ((isNumeral_iff 10 _).1 h).2 c (by simp)
      rw [digitVal_sign c hc] at this
      omega
  cases hl : s.data.toList with
  | nil =>
    right
    have h1 : Strings.hasPrefix s minus = false := by simp [Strings.hasPrefix, hl, hm]
    have h2 : Strings.hasPrefix s plus = false := by simp [Strings.hasPrefix, hl, hp]
    refine ⟨h1, ?_, by simp [h2], fun _ => (Strings.trimPrefix_spec s plus).2 h2⟩
    rw [(Strings.trimPrefix_spec s plus).2 h2, hl]
    rfl
  | cons c rest =>
    by_cases h45 : c = 45
    · subst h45
      left
      have h1 : Strings.hasPrefix s minus = true := by simp only [Strings.hasPrefix, hl, hm]; exact hpre _ _
      have h2 : Strings.hasPrefix s plus = false := by simp [Strings.hasPrefix, hl, hp, List.isPrefixOf]
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [Strings.trimPrefix_data s minus h1, hl]
        rfl
      · rw [decimal_eq, hl, hnum _ _ (Or.inr rfl)]
        rfl
    · by_cases h43 : c = 43
      · subst h43
        right
        have h1 : Strings.hasPrefix s minus = false := by simp [Strings.hasPrefix, hl, hm, List.isPrefixOf]
        have h2 : Strings.hasPrefix s plus = true := by simp only [Strings.hasPrefix, hl, hp]; exact hpre _ _
        refine ⟨h1, ?_, fun _ => ?_, fun h => absurd h (by simp [h2])⟩
        · rw [Strings.trimPrefix_data s plus h2, hl]
          rfl
        · rw [decimal_eq, hl, hnum _ _ (Or.inl rfl)]
          rfl
      · right
        have h1 : Strings.hasPrefix s minus = false := by
          simp [Strings.hasPrefix, hl, hm, List.isPrefixOf]; exact fun h => h45 h.symm
        have h2 : Strings.hasPrefix s plus = false := by
          simp [Strings.hasPrefix, hl, hp, List.isPrefixOf]; exact fun h => h43 h.symm
        refine ⟨h1, ?_, fun h => absurd h (by simp [h2]), fun _ => (Strings.trimPrefix_spec s plus).2 h2⟩
        rw [(Strings.trimPrefix_spec s plus).2 h2, hl]
        simp [signOf, h45, h43]

/-- The three cases of the sign of `s`, for proofs: "-", "+" or no sign. -/
theorem sign_split (s : GoString) (P : Prop)
    (h1 : Strings.hasPrefix s minus = true → Strings.hasPrefix s plus = false → decimal s = -1 → P)
    (h2 : Strings.hasPrefix s minus = false → Strings.hasPrefix s plus = true → decimal s = -1 → P)
    (h3 : Strings.hasPrefix s minus = false → Strings.hasPrefix s plus = false →
      Strings.trimPrefix s plus = s → P) : P := by
  rcases sign_cases s with ⟨hm, hp, _, hd⟩ | ⟨hm, _, hpd, hpf⟩
  · exact h1 hm hp hd
  · cases hp : Strings.hasPrefix s plus
    · exact h3 hm hp (hpf hp)
    · exact h2 hm hp (hpd hp)

/-- `strconv.ParseInt(s, 10, bitSize)` and `strconv.Atoi(s)` in the words of
contracts, for a bit size B from 2 to 64 (0 is 64), and H = 2^(B-1). The
error is nil if and only if `s` is a decimal numeral less than H, or "+" and
such a numeral, or "-" and a decimal numeral not more than H. Then the result
is the value, with the sign. -/
theorem parseIntWith_decimal (fn : String) (s : GoString) (bitSize : Int64) (H : Nat)
    (hs : 2 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64) (hH : 2 ^ ((bitsOf bitSize).toNat - 1) = H) :
    ((parseIntWith fn s 10 bitSize).2 = none ↔
      (0 ≤ decimal s ∧ decimal s < H) ∨
      (Strings.hasPrefix s plus = true ∧ 0 ≤ decimal (Strings.trimPrefix s plus) ∧
        decimal (Strings.trimPrefix s plus) < H) ∨
      (Strings.hasPrefix s minus = true ∧ 0 ≤ decimal (Strings.trimPrefix s minus) ∧
        decimal (Strings.trimPrefix s minus) ≤ H)) ∧
    ((parseIntWith fn s 10 bitSize).2 = none → Strings.hasPrefix s minus = true →
      (parseIntWith fn s 10 bitSize).1.toInt = -decimal (Strings.trimPrefix s minus)) ∧
    ((parseIntWith fn s 10 bitSize).2 = none → Strings.hasPrefix s minus = false →
      (parseIntWith fn s 10 bitSize).1.toInt = decimal (Strings.trimPrefix s plus)) ∧
    -(H : Int) ≤ (parseIntWith fn s 10 bitSize).1.toInt ∧ (parseIntWith fn s 10 bitSize).1.toInt < H := by
  obtain ⟨h1, h2, h3, h4⟩ := parseIntWith_spec fn s 10 bitSize H (by decide) hs hH
  have hH1 : 1 ≤ H := hH ▸ Nat.one_le_two_pow

  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [h10] at h1 h2
  have hvN : ∀ t : GoString, signOf s.data.toList = (true, t.data.toList) →
      intValue 10 s.data.toList = if 0 ≤ decimal t then some (-decimal t) else none := by
    intro t h
    simp only [intValue, h, decimal_eq]
    split <;> simp_all
  have hvP : ∀ t : GoString, signOf s.data.toList = (false, t.data.toList) →
      intValue 10 s.data.toList = if 0 ≤ decimal t then some (decimal t) else none := by
    intro t h
    simp only [intValue, h, decimal_eq]
    split <;> simp_all
  have key : ∀ (x : Int) (y : Int), (∃ v, (if 0 ≤ y then some x else none) = some v ∧ -(H : Int) ≤ v ∧ v < H) ↔
      (0 ≤ y ∧ -(H : Int) ≤ x ∧ x < H) := by
    intro x y
    constructor
    · rintro ⟨v, hv, hlo, hhi⟩
      split at hv
      · simp only [Option.some.injEq] at hv; subst hv; omega
      · simp at hv
    · intro ⟨h0, hlo, hhi⟩
      exact ⟨x, if_pos h0, hlo, hhi⟩
  have val : ∀ (x : Int) (y : Int) (v : Int), (if 0 ≤ y then some x else none) = some v → v = x := by
    intro x y v hv
    split at hv
    · simp only [Option.some.injEq] at hv; exact hv.symm
    · simp at hv
  refine ⟨?_, ?_, ?_, h3, h4⟩
  · rw [h1]
    rcases sign_cases s with ⟨hm, hp, hsg, hd⟩ | ⟨hm, hsg, hpd, hpf⟩
    · rw [hvN _ hsg, key]
      simp only [hm, hp, hd, Bool.false_eq_true, false_and, true_and]
      constructor
      · intro h; omega
      · rintro (h | h | h)
        · omega
        · exact h.elim
        · omega


    · rw [hvP _ hsg, key]
      simp only [hm, Bool.false_eq_true, false_and, or_false]
      cases hp : Strings.hasPrefix s plus
      · rw [hpf hp]
        simp only [Bool.false_eq_true, false_and, or_false]
        omega
      · rw [hpd hp]
        simp only [true_and]
        omega
  · intro he hm
    rcases sign_cases s with ⟨_, _, hsg, _⟩ | ⟨hm', _⟩
    · obtain ⟨v, hvv, _⟩ := h1.1 he
      rw [h2 v hvv he]
      rw [hvN _ hsg] at hvv
      exact val _ _ _ hvv
    · rw [hm] at hm'; simp at hm'
  · intro he hm
    rcases sign_cases s with ⟨hm', _⟩ | ⟨_, hsg, _⟩
    · rw [hm] at hm'; simp at hm'
    · obtain ⟨v, hvv, _⟩ := h1.1 he
      rw [h2 v hvv he]
      rw [hvP _ hsg] at hvv
      exact val _ _ _ hvv

/-! ### Itoa -/

/-- The decimal digits of `n`, as Go's `strconv.Itoa` writes them. -/
def natDigits (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (48 + n)] else natDigits (n / 10) ++ [UInt8.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

theorem digit_ofNat (k : Nat) (h : k < 10) :
    digitVal (UInt8.ofNat (48 + k)) = k ∧ 48 ≤ (UInt8.ofNat (48 + k)).toNat := by
  have : ∀ k : Fin 10, digitVal (UInt8.ofNat (48 + k.val)) = k.val ∧ 48 ≤ (UInt8.ofNat (48 + k.val)).toNat := by
    decide
  exact this ⟨k, h⟩

theorem natDigits_spec (n : Nat) :
    natDigits n ≠ [] ∧ (∀ c ∈ natDigits n, digitVal c < 10 ∧ 48 ≤ c.toNat) ∧
      digitsValue 10 0 (natDigits n) = n ∧ ∀ k, n < 10 ^ k → (natDigits n).length ≤ k + 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]
    split
    · rename_i h
      have := digit_ofNat n h
      refine ⟨by simp, fun c hc => ?_, ?_, fun k _ => by simp⟩
      · simp only [List.mem_singleton] at hc; subst hc; omega
      · show 0 * 10 + digitVal _ = n
        rw [this.1]
        omega
    · rename_i h
      obtain ⟨a1, a2, a3, a4⟩ := ih (n / 10) (by omega)
      have hd := digit_ofNat (n % 10) (by omega)
      refine ⟨by simp, fun c hc => ?_, ?_, fun k hk => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · exact a2 c hc
        · subst hc; omega
      · simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at a3 ⊢
        rw [a3, hd.1]
        omega
      · cases k with
        | zero => simp at hk; omega
        | succ k =>
          have := a4 k (by rw [Nat.pow_succ] at hk; omega)
          simp only [List.length_append, List.length_singleton]
          omega

/-- Go `strconv.Itoa(i)`: the decimal digits of `i`, with '-' first if `i`
is negative. -/
def itoa (i : Int64) : GoString :=
  GoString.ofBytes (if i.toInt < 0 then 45 :: natDigits i.toInt.natAbs else natDigits i.toInt.natAbs)

theorem itoa_data (i : Int64) :
    (itoa i).data.toList = if i.toInt < 0 then 45 :: natDigits i.toInt.natAbs else natDigits i.toInt.natAbs := by
  have := (natDigits_spec i.toInt.natAbs).2.2.2 19
    (by have := Int64.le_toInt i; have := Int64.toInt_lt i; have : (2 : Nat) ^ 63 < 10 ^ 19 := by decide
        omega)
  apply GoString.ofBytes_data
  split <;> (try simp only [List.length_cons]) <;> omega


/-- `strconv.Itoa`: for `i >= 0`, the result is a decimal numeral with the
value `i`; for `i < 0`, it is "-" and a decimal numeral with the value -i. -/
theorem itoa_spec (i : Int64) :
    (0 ≤ i.toInt → decimal (itoa i) = i.toInt) ∧
    (i.toInt < 0 → Strings.hasPrefix (itoa i) minus = true ∧
      decimal (Strings.trimPrefix (itoa i) minus) = -i.toInt) := by
  obtain ⟨a1, a2, a3, _⟩ := natDigits_spec i.toInt.natAbs
  have hnum : isNumeral 10 (natDigits i.toInt.natAbs) = true :=
    (isNumeral_iff 10 _).2 ⟨a1, fun c hc => (a2 c hc).1⟩
  have hab1 : 0 ≤ i.toInt → (i.toInt.natAbs : Int) = i.toInt := Int.natAbs_of_nonneg
  have hab2 : i.toInt ≤ 0 → (i.toInt.natAbs : Int) = -i.toInt := Int.ofNat_natAbs_of_nonpos
  constructor
  · intro h
    rw [decimal_eq, itoa_data]
    simp only [show ¬ i.toInt < 0 from by omega, ite_false, hnum, a3, ite_true]
    exact hab1 h
  · intro h
    have hp : Strings.hasPrefix (itoa i) minus = true := by
      simp only [Strings.hasPrefix, itoa_data, if_pos h]
      exact List.isPrefixOf_iff_prefix.2 ⟨natDigits i.toInt.natAbs, rfl⟩
    refine ⟨hp, ?_⟩
    rw [decimal_eq, Strings.trimPrefix_data _ _ hp, itoa_data, if_pos h]
    simp only [GoString.size]
    have : minus.data.size = 1 := rfl
    rw [this, List.drop_one, List.tail_cons, hnum, a3]
    simp only [ite_true]
    exact hab2 (by omega)

/-- `strconv.Atoi(strconv.Itoa(i))` gives `i` and a nil error. -/
@[go_simp] theorem atoi_itoa (i : Int64) : atoi (itoa i) = (i, none) := by
  obtain ⟨a1, a2, a3, _⟩ := natDigits_spec i.toInt.natAbs
  have hnum : isNumeral 10 (natDigits i.toInt.natAbs) = true :=
    (isNumeral_iff 10 _).2 ⟨a1, fun c hc => (a2 c hc).1⟩
  have hb : bitsOf 0 = 64 := by decide
  obtain ⟨h1, h2, _, _⟩ := parseIntWith_spec "Atoi" (itoa i) 10 0 (2 ^ 63) (by decide) (by rw [hb]; decide)
    (by rw [hb]; rfl)
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [h10] at h1 h2
  have hv : intValue 10 (itoa i).data.toList = some i.toInt := by
    rw [itoa_data]
    obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil a1
    have hc := (a2 c (by simp [hcr])).2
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
  have hlo := Int64.le_toInt i
  have hhi := Int64.toInt_lt i
  have hc : ((2 ^ 63 : Nat) : Int) = 2 ^ 63 := by norm_cast
  rw [hc] at h1
  have he : (atoi (itoa i)).2 = none := h1.2 ⟨_, hv, by omega, by omega⟩
  have hr := h2 _ hv he
  rw [Int64.toInt_inj] at hr
  exact Prod.ext hr he

end Strconv

/-! ## The text of `fmt.Sprintf`, `fmt.Sprint` and `fmt.Fprintln` (issue #125)

The model knows the text of the verbs `%d` (an integer), `%s` (a string),
`%t` (a bool) and `%v` (each of these), with no flag, width or precision,
and of `%%`, when the format has one argument for each verb. The text is
then the bytes of the format with the text of each argument in place of its
verb: an integer in decimal with '-' first if it is negative (the text of
`strconv.Itoa`), the bytes of a string, and `true` or `false`.
`fmt.Sprint` and `fmt.Fprintln` print each argument as `%v` does.
`fmt.Sprint` puts a space between two arguments when neither is a string;
`fmt.Fprintln` puts a space between each two and a newline at the end.

In each other case (another verb, a flag, a width, a float or an `error`
argument, too few or too many arguments) the text is an `opaque` function
of the format and the arguments, as before: Go gives the same text for the
same arguments. A text of 2^63 bytes or more is the `opaque` text too; no
machine has the memory for it, and `fmtSprintf` panics there. -/

namespace Fmt

/-- The text of an integer: the bytes of `strconv.Itoa`. -/
def intBytes (v : Int64) : List UInt8 :=
  if v.toInt < 0 then 45 :: Strconv.natDigits v.toInt.natAbs else Strconv.natDigits v.toInt.natAbs

/-- The text of a bool. -/
def boolBytes (b : Bool) : List UInt8 := if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

/-- The text of an integer is the text of `strconv.Itoa`. -/
theorem intBytes_eq_itoa (v : Int64) : intBytes v = (Strconv.itoa v).data.toList := by
  rw [Strconv.itoa_data]; rfl

/-- The text of `%v` for an argument, or none if the model does not know it. -/
def valueText : FmtArg → Option (List UInt8)
  | .int _ v => some (intBytes v)
  | .uint _ v => some (Strconv.natDigits v.toNat)
  | .str _ s => some s.data.toList
  | .bool _ b => some (boolBytes b)
  | _ => none

theorem uint8_eq_of_decide {a b : UInt8} (h : decide (a = b) = true) : (a = b) = True := by
  simp only [of_decide_eq_true h]

theorem uint8_ne_of_decide {a b : UInt8} (h : decide (a = b) = false) : (a = b) = False := by
  simp only [of_decide_eq_false h]

open Lean Meta Simp in
/-- `(118 : UInt8) = 37` is `False`: `go_norm` decides the equality of two
byte literals, as in the verbs of a format. The kernel checks `decide`. -/
simproc ↓ [go_simp] reduceUInt8LitEq ((_ : UInt8) = _) := fun e => do
  let_expr Eq _ x y := e | return .continue
  let some a ← getUInt8Value? x | return .continue
  let some b ← getUInt8Value? y | return .continue
  if a == b then
    let pf := mkApp3 (mkConst ``uint8_eq_of_decide) x y (← mkEqRefl (mkConst ``true))
    return .done { expr := mkConst ``True, proof? := some pf }
  else
    let pf := mkApp3 (mkConst ``uint8_ne_of_decide) x y (← mkEqRefl (mkConst ``false))
    return .done { expr := mkConst ``False, proof? := some pf }

/-- The text of the verb `v` (the byte after '%') for an argument: `%v` for
each, `%d` for an integer, `%s` for a string and `%t` for a bool. Else none. -/
def verbText (v : UInt8) (a : FmtArg) : Option (List UInt8) :=
  if v = 118 then valueText a
  else
    match a with
    | .int _ _ | .uint _ _ => if v = 100 then valueText a else none
    | .str _ _ => if v = 115 then valueText a else none
    | .bool _ _ => if v = 116 then valueText a else none
    | _ => none

/-- The bytes of `fmt.Sprintf(format, args...)`, or none if the model does
not know them. -/
def fmtBytes : List UInt8 → List FmtArg → Option (List UInt8)
  | [], args => if args.isEmpty then some [] else none
  | c :: rest, args =>
    if c = 37 then
      match rest with
      | [] => none
      | v :: rest' =>
        if v = 37 then (fun r => 37 :: r) <$> fmtBytes rest' args
        else
          match args with
          | [] => none
          | a :: as =>
            match verbText v a, fmtBytes rest' as with
            | some t, some r => some (t ++ r)
            | _, _ => none
    else (fun r => c :: r) <$> fmtBytes rest args

/-- An argument of type `string`. -/
def isStr : FmtArg → Bool
  | .str _ _ => true
  | _ => false

/-- The bytes of `fmt.Sprint(args...)`, or none. `prev` tells if the
argument before is a string (true for the first argument: no space). -/
def sprintBytes (prev : Bool) : List FmtArg → Option (List UInt8)
  | [] => some []
  | a :: rest =>
    match valueText a, sprintBytes (isStr a) rest with
    | some t, some r => some ((if prev || isStr a then [] else [32]) ++ t ++ r)
    | _, _ => none

/-- The bytes of `fmt.Sprintln(args...)` without the newline, or none.
`first` tells if no argument is before. -/
def sprintlnBytes (first : Bool) : List FmtArg → Option (List UInt8)
  | [] => some []
  | a :: rest =>
    match valueText a, sprintlnBytes false rest with
    | some t, some r => some ((if first then [] else [32]) ++ t ++ r)
    | _, _ => none

/-- The string of the bytes `b`, or `other` if the model does not know the
bytes, or if there are 2^63 or more. -/
def textOf (b : Option (List UInt8)) (other : GoString) : GoString :=
  match b with
  | some l => if h : l.length < 2 ^ 63 then ⟨l.toArray, by simpa using h⟩ else other
  | none => other

theorem textOf_data {l : List UInt8} (other : GoString) (h : l.length < 2 ^ 63) :
    (textOf (some l) other).data.toList = l := by
  simp [textOf, h]

/-- Delay the fallback so differential tests observe a placeholder only
when the text actually depends on it. -/
def textOr (b : Option (List UInt8)) (other : Unit → GoString) : GoString :=
  match b with
  | some l => if h : l.length < 2 ^ 63 then GoString.ofList l h else other ()
  | none => other ()

theorem textOr_eq (b : Option (List UInt8)) (other : Unit → GoString) :
    textOr b other = textOf b (other ()) := by
  cases b <;> rfl

/-- The most bytes of the text of an argument. -/
def maxLen : FmtArg → Nat
  | .int _ _ => 21
  | .uint _ _ => 21
  | .str _ s => s.size
  | .bool _ _ => 5
  | _ => 0

theorem length_natDigits_le (n : Nat) (h : n < 2 ^ 64) : (Strconv.natDigits n).length ≤ 21 :=
  Nat.le_trans ((Strconv.natDigits_spec n).2.2.2 20 (Nat.lt_of_lt_of_le h (by decide))) (by omega)

theorem length_valueText {a : FmtArg} {t : List UInt8} (h : valueText a = some t) : t.length ≤ maxLen a := by
  cases a with
  | int ty v =>
    simp only [valueText, Option.some.injEq] at h
    subst h
    have := Int64.le_toInt v
    have := Int64.toInt_lt v
    have h1 := length_natDigits_le v.toInt.natAbs (by omega)
    have h2 := (Strconv.natDigits_spec v.toInt.natAbs).2.2.2 19 (by
      have : (2 : Nat) ^ 63 < 10 ^ 19 := by decide
      omega)
    simp only [intBytes, maxLen]
    split <;> (try simp only [List.length_cons]) <;> omega
  | uint ty v =>
    simp only [valueText, Option.some.injEq] at h
    subst h
    exact length_natDigits_le v.toNat v.toNat_lt
  | str ty s =>
    simp only [valueText, Option.some.injEq] at h
    subst h
    simp [maxLen, GoString.size]
  | bool ty b =>
    simp only [valueText, Option.some.injEq] at h
    subst h
    simp only [boolBytes, maxLen]
    split <;> simp
  | val ty s => simp [valueText] at h
  | err e => simp [valueText] at h

theorem length_verbText {v : UInt8} {a : FmtArg} {t : List UInt8} (h : verbText v a = some t) :
    t.length ≤ maxLen a := by
  simp only [verbText] at h
  split at h
  · exact length_valueText h
  · split at h <;> (try split at h) <;> first | exact length_valueText h | simp at h

/-- The text is at most the format and the most bytes of each argument. -/
theorem length_fmtBytes (n : Nat) : ∀ (l : List UInt8), l.length ≤ n → ∀ (args : List FmtArg) (out : List UInt8),
    fmtBytes l args = some out → out.length ≤ l.length + (args.map maxLen).sum := by
  induction n with
  | zero =>
    intro l hl args out h
    match l with
    | [] =>
      simp only [fmtBytes] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp
      · simp at h
    | _ :: _ => simp at hl
  | succ n ih =>
    intro l hl args out h
    match l with
    | [] =>
      simp only [fmtBytes] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp
      · simp at h
    | c :: rest =>
      try simp only [List.length_cons] at hl
      unfold fmtBytes at h
      split at h
      · split at h
        · simp at h
        · rename_i v rest'
          simp only [List.length_cons] at hl ⊢
          split at h
          · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
            have := ih rest' (by omega) args r hr
            simp only [List.length_cons]
            omega
          · split at h
            · simp at h
            · rename_i a as
              split at h
              · rename_i t r ht hr
                simp only [Option.some.injEq] at h
                subst h
                have h1 := ih rest' (by omega) as r hr
                have h2 := length_verbText ht
                simp only [List.length_append, List.map_cons, List.sum_cons]
                omega
              · simp at h
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih rest (by omega) args r hr
        simp only [List.length_cons]
        omega

/- `go_verify` computes the text of a format that is a literal, the bound and
whether the model knows the text. -/
attribute [go_simp] valueText maxLen isStr

/-- The bound of the text of `fmt.Sprintf`: the length of the format and
the most bytes of each argument. -/
def bound (format : GoString) (args : List FmtArg) : Nat := format.size + (args.map maxLen).sum

/-- The model knows the text of `fmt.Sprintf(format, args...)`. -/
def known (format : GoString) (args : List FmtArg) : Bool := (fmtBytes format.data.toList args).isSome

/-- The condition of `fmt.Sprintf`: a text that the model knows is shorter
than 2^63 bytes. -/
def fits (format : GoString) (args : List FmtArg) : Prop := known format args = true → bound format args < 2 ^ 63

/-- The model knows the text of the verb `v` for the argument `a`. -/
def verbOk (v : UInt8) (a : FmtArg) : Bool := (verbText v a).isSome

/-- The model knows the text of the argument `a` in `fmt.Sprint`, and of
`%v`. -/
def valOk (a : FmtArg) : Bool := (valueText a).isSome

@[go_simp] theorem valOk_int (ty : String) (x : Int64) : valOk (.int ty x) = true := rfl
@[go_simp] theorem valOk_uint (ty : String) (x : UInt64) : valOk (.uint ty x) = true := rfl
@[go_simp] theorem valOk_str (ty : String) (x : GoString) : valOk (.str ty x) = true := rfl
@[go_simp] theorem valOk_bool (ty : String) (x : Bool) : valOk (.bool ty x) = true := rfl
@[go_simp] theorem valOk_val (ty s : String) : valOk (.val ty s) = false := rfl
@[go_simp] theorem valOk_err (e : Option Err) : valOk (.err e) = false := rfl
@[go_simp] theorem valOk_fmtErrArg (e : Option Err) : valOk (fmtErrArg e) = false := rfl

@[go_simp] theorem verbOk_v (a : FmtArg) : verbOk 118 a = valOk a := by
  simp [verbOk, verbText, valOk]

@[go_simp] theorem verbOk_int_d (ty : String) (x : Int64) : verbOk 100 (.int ty x) = true := rfl
@[go_simp] theorem verbOk_uint_d (ty : String) (x : UInt64) : verbOk 100 (.uint ty x) = true := rfl
@[go_simp] theorem verbOk_str_s (ty : String) (x : GoString) : verbOk 115 (.str ty x) = true := rfl
@[go_simp] theorem verbOk_bool_t (ty : String) (x : Bool) : verbOk 116 (.bool ty x) = true := rfl

@[go_simp] theorem verbOk_int (v : UInt8) (ty : String) (x : Int64) (h1 : v ≠ 118) (h2 : v ≠ 100) :
    verbOk v (.int ty x) = false := by
  simp [verbOk, verbText, h1, h2]

@[go_simp] theorem verbOk_uint (v : UInt8) (ty : String) (x : UInt64) (h1 : v ≠ 118) (h2 : v ≠ 100) :
    verbOk v (.uint ty x) = false := by
  simp [verbOk, verbText, h1, h2]

@[go_simp] theorem verbOk_str (v : UInt8) (ty : String) (x : GoString) (h1 : v ≠ 118) (h2 : v ≠ 115) :
    verbOk v (.str ty x) = false := by
  simp [verbOk, verbText, h1, h2]

@[go_simp] theorem verbOk_bool (v : UInt8) (ty : String) (x : Bool) (h1 : v ≠ 118) (h2 : v ≠ 116) :
    verbOk v (.bool ty x) = false := by
  simp [verbOk, verbText, h1, h2]

@[go_simp] theorem verbOk_val (v : UInt8) (ty s : String) : verbOk v (.val ty s) = false := by
  by_cases h : v = 118 <;> simp [verbOk, verbText, valueText, h]

@[go_simp] theorem verbOk_err (v : UInt8) (e : Option Err) : verbOk v (.err e) = false := by
  by_cases h : v = 118 <;> simp [verbOk, verbText, valueText, h]

@[go_simp] theorem verbOk_fmtErrArg (v : UInt8) (e : Option Err) : verbOk v (fmtErrArg e) = false :=
  verbOk_err v e

@[go_simp] theorem maxLen_fmtErrArg (e : Option Err) : maxLen (fmtErrArg e) = 0 := rfl

@[go_simp] theorem sum_map_maxLen_nil : (([] : List FmtArg).map maxLen).sum = 0 := rfl

@[go_simp] theorem sum_map_maxLen_cons (a : FmtArg) (as : List FmtArg) :
    ((a :: as).map maxLen).sum = maxLen a + (as.map maxLen).sum := by
  simp

open Lean Meta in
/-- The length of a list literal of bytes, as a numeral: the length of a
format string. -/
dsimproc ↓ [go_simp] reduceBytesLitLength (List.length (_ : List UInt8)) := fun e => do
  let_expr List.length _ l := e | return .continue
  let some bs ← GoString.bytesLit? l | return .continue
  return .done (mkNatLit bs.length)

/-- The model knows the bytes of the format `l` with the arguments `args`.
The lemmas below decide it, byte by byte, for a format that is a literal. -/
def knownBytes (l : List UInt8) (args : List FmtArg) : Bool := (fmtBytes l args).isSome

@[go_simp] theorem knownBytes_nil_nil : knownBytes [] [] = true := by
  simp [knownBytes, fmtBytes]

@[go_simp] theorem knownBytes_nil_cons (a : FmtArg) (as : List FmtArg) : knownBytes [] (a :: as) = false := by
  simp [knownBytes, fmtBytes]

@[go_simp] theorem knownBytes_lit (c : UInt8) (rest : List UInt8) (args : List FmtArg) (h : c ≠ 37) :
    knownBytes (c :: rest) args = knownBytes rest args := by
  simp only [knownBytes]
  rw [fmtBytes.eq_def]
  simp [h]

@[go_simp] theorem knownBytes_pct_end (args : List FmtArg) : knownBytes [37] args = false := by
  simp only [knownBytes]
  rw [fmtBytes.eq_def]
  simp

@[go_simp] theorem knownBytes_pct_pct (rest : List UInt8) (args : List FmtArg) :
    knownBytes (37 :: 37 :: rest) args = knownBytes rest args := by
  simp only [knownBytes]
  rw [fmtBytes.eq_def]
  simp

@[go_simp] theorem knownBytes_verb_nil (v : UInt8) (rest : List UInt8) (h : v ≠ 37) :
    knownBytes (37 :: v :: rest) [] = false := by
  simp only [knownBytes]
  rw [fmtBytes.eq_def]
  simp [h]

@[go_simp] theorem knownBytes_verb (v : UInt8) (rest : List UInt8) (a : FmtArg) (as : List FmtArg)
    (h : v ≠ 37) : knownBytes (37 :: v :: rest) (a :: as) = (verbOk v a && knownBytes rest as) := by
  simp only [knownBytes, verbOk]
  rw [fmtBytes.eq_def]
  simp only [h, ite_true, ite_false]
  cases verbText v a <;> cases fmtBytes rest as <;> rfl

@[simp, go_simp] theorem known_ofList (l : List UInt8) (h : l.length < 2 ^ 63) (args : List FmtArg) :
    known (GoString.ofList l h) args = knownBytes l args := by
  simp [known, knownBytes, GoString.ofList]

/-- The bound of the text of `fmt.Sprint`: the most bytes of each argument
and a space. -/
def sprintBound (args : List FmtArg) : Nat := (args.map fun a => maxLen a + 1).sum

/-- The model knows the text of `fmt.Sprint(args...)`. -/
def sprintKnown (args : List FmtArg) : Bool := (sprintBytes true args).isSome

theorem length_sprintBytes (prev : Bool) (args : List FmtArg) (out : List UInt8)
    (h : sprintBytes prev args = some out) : out.length ≤ sprintBound args := by
  induction args generalizing prev out with
  | nil => simp only [sprintBytes, Option.some.injEq] at h; subst h; simp
  | cons a rest ih =>
    simp only [sprintBytes] at h
    split at h
    · rename_i t r ht hr
      simp only [Option.some.injEq] at h
      subst h
      have h1 := ih _ r hr
      have h2 := length_valueText ht
      simp only [sprintBound, List.map_cons, List.sum_cons] at h1 ⊢
      simp only [List.length_append]
      split <;> simp <;> omega
    · simp at h

@[simp, go_simp] theorem bound_ofList (l : List UInt8) (h : l.length < 2 ^ 63) (args : List FmtArg) :
    bound (GoString.ofList l h) args = l.length + (args.map maxLen).sum := by
  simp [bound, GoString.ofList, GoString.size]

theorem sprintBytes_isSome (prev : Bool) (args : List FmtArg) :
    (sprintBytes prev args).isSome = args.all valOk := by
  induction args generalizing prev with
  | nil => simp [sprintBytes]
  | cons a rest ih =>
    simp only [sprintBytes, List.all_cons, valOk]
    have := ih (isStr a)
    cases valueText a <;> cases h : sprintBytes (isStr a) rest <;> simp_all

@[go_simp] theorem sprintKnown_nil : sprintKnown [] = true := by
  simp [sprintKnown, sprintBytes]

@[go_simp] theorem sprintKnown_cons (a : FmtArg) (as : List FmtArg) :
    sprintKnown (a :: as) = (valOk a && sprintKnown as) := by
  simp [sprintKnown, sprintBytes_isSome]

@[go_simp] theorem sprintBound_nil : sprintBound [] = 0 := rfl

@[go_simp] theorem sprintBound_cons (a : FmtArg) (as : List FmtArg) :
    sprintBound (a :: as) = maxLen a + 1 + sprintBound as := by
  simp [sprintBound]

attribute [go_simp] fits

end Fmt

/-- Text of a format outside the supported subset, including %w.
The wrapped errors are tracked separately. Each fmt fallback depends on
its input so the compiler cannot hoist its marker into a single constant.
Keep literal calls at their use site as well, so each call gets its marker.
The size is only a dependency for tracing, not an identity (#674). -/
@[never_extract, noinline] opaque errorfOther : GoString → List FmtArg → GoString := fun format _ =>
  placeholderAt "errorfOther" format.size fun _ => unknownText

/-- A single unmodified %q of a string or an unnamed byte slice.
The translator passes either as a GoString. Reject other directives,
including escaped percent signs, rather than interpreting them literally. -/
def Fmt.quotedMessage (format : List UInt8) (args : List FmtArg) : Option (List UInt8) := do
  let [.str _ value] := args | none
  let 37 :: 113 :: suffix := format.dropWhile (· != 37) | none
  if suffix.contains 37 then none
  else some (format.takeWhile (· != 37) ++ Strconv.quote value.data 34 false false ++ suffix)

def Fmt.errorBytes (format : GoString) (args : List FmtArg) : Option (List UInt8) :=
  Fmt.fmtBytes format.data.toList args <|> Fmt.quotedMessage format.data.toList args

/-- [Go fmt.Errorf](https://github.com/golang/go/blob/go1.24.11/src/fmt/errors.go#L22-L27).
Status: havoc for unsupported text, including %w. Known representable
formats are exact subject to the Unicode tables used by %q. Do not evaluate the opaque
fallback unless the formatter actually needs it. -/
@[never_extract, noinline] def errorfText (format : GoString) (args : List FmtArg) : GoString :=
  match Fmt.errorBytes format args with
  | some l => if h : l.length < 2^63 then ⟨l.toArray, by simpa using h⟩ else errorfOther format args
  | none => errorfOther format args

theorem errorfText_data {format : GoString} {args : List FmtArg} {l : List UInt8}
    (h : Fmt.errorBytes format args = some l) (hl : l.length < 2^63) :
    (errorfText format args).data.toList = l := by
  simp [errorfText, h, hl]

/-- Go `fmt.Errorf(format, args...)` with no `%w` verb: Go makes it with
`errors.New`, so it wraps no error. Status: exact structure for correctly
classified verbs, text as in `errorfText`.
[Go 1.24.11, fmt/errors.go:22–30](https://github.com/golang/go/blob/go1.24.11/src/fmt/errors.go#L22-L30) -/
@[never_extract, noinline] def errorf (format : GoString) (args : List FmtArg) : Option Err :=
  some (.new none (errorfText format args))

/-- Go `fmt.Errorf(format, args...)` with one `%w` verb: `w` is its argument
(nil if it is nil or not an `error`). `errors.Unwrap` gives `w`. Status: exact
structure for correctly classified verbs, opaque message.
[Go 1.24.11, fmt/errors.go:31–34](https://github.com/golang/go/blob/go1.24.11/src/fmt/errors.go#L31-L34) -/
@[never_extract, noinline] def errorfW (format : GoString) (args : List FmtArg) (w : Option Err) : Option Err :=
  some (.wrap (errorfText format args) w)

/-- Go `fmt.Errorf(format, args...)` with two or more `%w` verbs: `ws` are
their arguments of type `error`, in order. Go keeps the errors that are not
nil. `errors.Unwrap` gives nil. Status: exact structure for correctly
classified unindexed verbs, opaque message.
[Go 1.24.11, fmt/errors.go:35–49](https://github.com/golang/go/blob/go1.24.11/src/fmt/errors.go#L35-L49) -/
@[never_extract, noinline] def errorfWs (format : GoString) (args : List FmtArg) (ws : List (Option Err)) : Option Err :=
  some (.wrapList (errorfText format args) (ws.filterMap id))

theorem errorf_known {format : GoString} {args : List FmtArg} {l : List UInt8}
    (h : Fmt.errorBytes format args = some l) (hl : l.length < 2^63) :
    errorf format args = some (.new none (GoString.ofList l hl)) := by
  simp [errorf, errorfText, h, hl, GoString.ofList]

theorem errorf_unknown {format : GoString} {args : List FmtArg}
    (h : Fmt.errorBytes format args = none) :
    errorf format args = some (.new none (errorfOther format args)) := by
  simp [errorf, errorfText, h]

@[simp, go_simp] theorem errorf_ne_none (format : GoString) (args : List FmtArg) :
    (errorf format args = none) ↔ False := by
  simp [errorf]

@[simp, go_simp] theorem errorf_isSome (format : GoString) (args : List FmtArg) :
    (errorf format args).isSome = true := rfl

@[simp, go_simp] theorem errorfW_ne_none (format : GoString) (args : List FmtArg) (w : Option Err) :
    (errorfW format args w = none) ↔ False := by
  simp [errorfW]

@[simp, go_simp] theorem errorfW_isSome (format : GoString) (args : List FmtArg) (w : Option Err) :
    (errorfW format args w).isSome = true := rfl

@[simp, go_simp] theorem errorfWs_ne_none (format : GoString) (args : List FmtArg) (ws : List (Option Err)) :
    (errorfWs format args ws = none) ↔ False := by
  simp [errorfWs]

@[simp, go_simp] theorem errorfWs_isSome (format : GoString) (args : List FmtArg) (ws : List (Option Err)) :
    (errorfWs format args ws).isSome = true := rfl

/-- The text of `fmt.Sprintf(format, args...)` when the model does not know it. -/
@[never_extract, noinline] opaque sprintfOther : GoString → List FmtArg → GoString := fun format _ =>
  placeholderAt "sprintfOther" format.size fun _ => unknownText

/-- The text of `fmt.Sprint(args...)` when the model does not know it. -/
@[never_extract, noinline] opaque sprintOther : List FmtArg → GoString := fun args =>
  placeholderAt "sprintOther" (if args.isEmpty then 0 else 1) fun _ => unknownText

/-- The text of `fmt.Sprintln(args...)` when the model does not know it. -/
@[never_extract, noinline] opaque sprintlnOther : List FmtArg → GoString := fun args =>
  placeholderAt "sprintlnOther" (if args.isEmpty then 0 else 1) fun _ => unknownText

/-- The text of `fmt.Sprintf(format, args...)`. -/
@[never_extract, noinline] def sprintfText (format : GoString) (args : List FmtArg) : GoString :=
  Fmt.textOr (Fmt.fmtBytes format.data.toList args) (fun _ => sprintfOther format args)

/-- The text of `fmt.Sprint(args...)`. -/
@[never_extract, noinline] def sprintText (args : List FmtArg) : GoString :=
  Fmt.textOr (Fmt.sprintBytes true args) (fun _ => sprintOther args)

/-- The text of `fmt.Sprintln(args...)` (and `fmt.Fprintln`): with a newline at the end. -/
@[never_extract, noinline] def sprintlnText (args : List FmtArg) : GoString :=
  Fmt.textOr ((fun b => b ++ [10]) <$> Fmt.sprintlnBytes true args) (fun _ => sprintlnOther args)

/-- The bytes of the text, when the model knows them. -/
theorem sprintfText_data {format : GoString} {args : List FmtArg} {l : List UInt8}
    (h : Fmt.fmtBytes format.data.toList args = some l) (hl : l.length < 2 ^ 63) :
    (sprintfText format args).data.toList = l := by
  simp only [sprintfText, Fmt.textOr_eq, h]
  exact Fmt.textOf_data _ hl

/-- The bytes of Sprint, including exactly the spaces between adjacent
non-string arguments. -/
theorem sprintText_data {args : List FmtArg} {l : List UInt8}
    (h : Fmt.sprintBytes true args = some l) (hl : l.length < 2 ^ 63) :
    (sprintText args).data.toList = l := by
  simp only [sprintText, Fmt.textOr_eq, h]
  exact Fmt.textOf_data _ hl

/-- A text that the model knows is at most `Fmt.bound` bytes. -/
theorem sprintfText_size (format : GoString) (args : List FmtArg) (h : Fmt.known format args = true) :
    (sprintfText format args).size ≤ Fmt.bound format args := by
  simp only [Fmt.known, Option.isSome_iff_exists] at h
  obtain ⟨l, hl⟩ := h
  have hb := Fmt.length_fmtBytes _ _ (Nat.le_refl _) args l hl
  simp only [sprintfText, hl, Fmt.textOr_eq, Fmt.textOf]
  split
  · simp only [GoString.size, Fmt.bound, List.size_toArray, Array.length_toList] at hb ⊢; omega
  · have := (sprintfOther format args).size_lt
    simp only [GoString.size, Fmt.bound, Array.length_toList] at hb ⊢
    omega

/-- `fmt.Sprint` of one string is the string. -/
@[simp, go_simp] theorem sprintText_str (ty : String) (s : GoString) : sprintText [.str ty s] = s := by
  obtain ⟨d, hd⟩ := s
  simp [sprintText, Fmt.sprintBytes, Fmt.valueText, Fmt.isStr, Fmt.textOr_eq, Fmt.textOf, hd]

/-- A text of `fmt.Sprint` that the model knows is at most `Fmt.sprintBound` bytes. -/
theorem sprintText_size (args : List FmtArg) (h : Fmt.sprintKnown args = true) :
    (sprintText args).size ≤ Fmt.sprintBound args := by
  simp only [Fmt.sprintKnown, Option.isSome_iff_exists] at h
  obtain ⟨l, hl⟩ := h
  have hb := Fmt.length_sprintBytes true args l hl
  simp only [sprintText, hl, Fmt.textOr_eq, Fmt.textOf]
  split
  · simp only [GoString.size, List.size_toArray]; omega
  · have := (sprintOther args).size_lt
    simp only [GoString.size] at *
    omega

/-- `uint16(x)` for a `uint64` value `x`: the value modulo 2^16. -/
@[go_simp] theorem conv_uint64_uint16 (x : UInt64) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  show (UInt16.ofInt (x.toNat : Int)).toNat = _
  simp only [UInt16.ofInt, UInt16.toNat_ofNat']
  omega

/-- `int64(x)` (or `int(x)`) for an `int32` value `x`: the same value. -/
@[go_simp] theorem conv_int32_int64 (x : Int32) : (conv x : Int64).toInt = x.toInt := by
  show (Int64.ofInt x.toInt).toInt = _
  have := Int32.le_toInt x
  have := Int32.toInt_lt x
  exact Strconv.toInt_ofInt_of_range _ (by omega) (by omega)

/-! ## The models that the translator calls -/


namespace Std

/-- Go `strings.Split(s, sep)`. It panics when it gets 2^63 parts, as Go does
(`make` of a length that is not an `int`). -/
def stringsSplit (s sep : GoString) : GoM (Slice GoString) :=
  if h : (Strings.split s sep).length < 2 ^ 63 then pure ⟨(Strings.split s sep).toArray, by simpa using h⟩
  else throw (.panic "makeslice: len out of range")

@[spec] theorem stringsSplit_spec (s sep : GoString) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ stringsSplit s sep
    ⦃ fun r => r = Strings.splitSlice s sep ∧ (sep.size ≠ 0 → 1 ≤ r.size) ⦄ := by
  have hl := Strings.length_split s sep
  have h1 := Strings.one_le_length_split s sep
  vcgen [stringsSplit]
  case vc1 h => simp only [Strings.splitSlice, h, dite_true]
  case vc2 h => simpa using h1 h
  case vc3 h => exact absurd (by omega) h

/-- Go `strings.HasPrefix(s, prefix)`. -/
def stringsHasPrefix (s pre : GoString) : GoM Bool := pure (Strings.hasPrefix s pre)

@[spec] theorem stringsHasPrefix_spec (s pre : GoString) :
    ⦃ True ⦄ stringsHasPrefix s pre
    ⦃ fun r => r = Strings.hasPrefix s pre ∧ (r = true ↔ ∃ t, s.data.toList = pre.data.toList ++ t) ⦄ := by
  vcgen [stringsHasPrefix]
  exact Strings.hasPrefix_iff s pre

/-- Go `strings.Index(s, sub)`. -/
def stringsIndex (s sub : GoString) : GoM Int64 := pure (Strings.indexGo s sub)

@[spec] theorem stringsIndex_spec (s sub : GoString) :
    ⦃ True ⦄ stringsIndex s sub
    ⦃ fun r => r = Strings.indexGo s sub ∧
        Strings.IsFirstIndex s.data.toList sub.data.toList r.toInt ⦄ := by
  vcgen [stringsIndex]
  exact Strings.indexGo_isFirstIndex s sub

/-- Go `strings.Cut(s, sep)`. -/
def stringsCut (s sep : GoString) : GoM (GoString × GoString × Bool) := pure (Strings.cut s sep)

@[spec] theorem stringsCut_spec (s sep : GoString) :
    ⦃ True ⦄ stringsCut s sep ⦃ fun r => r = Strings.cut s sep ⦄ := by
  vcgen [stringsCut]

/-- [Go 1.24.11 strconv.ParseUint](https://github.com/golang/go/blob/go1.24.11/src/strconv/atoi.go#L73-L170).
Status: assumption for NumError text, which uses Unicode 17 quoting within size bounds. -/
def strconvParseUint (s : GoString) (base bitSize : GoInt) : GoM (UInt64 × Option Err) :=
  pure (Strconv.parseUint s base bitSize)

@[spec] theorem strconvParseUint_spec (s : GoString) (base bitSize : GoInt) :
    ⦃ True ⦄ strconvParseUint s base bitSize ⦃ fun r => r = Strconv.parseUint s base bitSize ⦄ := by
  vcgen [strconvParseUint]

/-- Go `fmt.Sprintf(format, args...)`. It panics when a text that the model
knows gets to 2^63 bytes, where Go runs out of memory.
Status: exact for representable plain verbs accepted by `Fmt.fmtBytes`,
havoc for unsupported formats or arguments.
[Go 1.24.11, fmt/print.go:237–243](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L237-L243),
[doPrintf](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L1019-L1198). -/
@[never_extract, noinline] def fmtSprintf (format : GoString) (args : List FmtArg) : GoM GoString :=
  match Fmt.fmtBytes format.data.toList args with
  | some l => if l.length < 2 ^ 63 then pure (sprintfText format args) else throw (.panic "fmt: text too long")
  | none => pure (sprintfText format args)

/-- Exact bytes under the actual length bound, even when the conservative
bound in the automation spec is too large. -/
theorem fmtSprintf_known {format : GoString} {args : List FmtArg} {l : List UInt8}
    (h : Fmt.fmtBytes format.data.toList args = some l) (hl : l.length < 2 ^ 63) :
    fmtSprintf format args = pure (GoString.ofList l hl) := by
  simp [fmtSprintf, sprintfText, Fmt.textOr, h, hl]

theorem fmtSprintf_tooLong {format : GoString} {args : List FmtArg} {l : List UInt8}
    (h : Fmt.fmtBytes format.data.toList args = some l) (hl : 2 ^ 63 ≤ l.length) :
    fmtSprintf format args = throw (.panic "fmt: text too long") := by
  simp [fmtSprintf, h, Nat.not_lt.mpr hl]

theorem fmtSprintf_unknown {format : GoString} {args : List FmtArg}
    (h : Fmt.fmtBytes format.data.toList args = none) :
    fmtSprintf format args = pure (sprintfOther format args) := by
  simp [fmtSprintf, sprintfText, Fmt.textOr, h]

/-- The spec of `fmt.Sprintf`: the text, and a bound of its length when the
model knows it (`Fmt.bound`: the format and the most bytes of each
argument). It needs that bound to be less than 2^63 (`Fmt.fits`). -/
@[spec] theorem fmtSprintf_spec (format : GoString) (args : List FmtArg) :
    ⦃ Fmt.fits format args ⦄ fmtSprintf format args
    ⦃ fun r => r = sprintfText format args ∧ (Fmt.known format args = true → r.size ≤ Fmt.bound format args) ⦄ := by
  have hs := sprintfText_size format args
  unfold fmtSprintf
  split
  · rename_i l hl
    have hk : Fmt.known format args = true := by simp [Fmt.known, hl]
    have := Fmt.length_fmtBytes _ _ (Nat.le_refl _) args l hl
    split
    · vcgen
      all_goals first | rfl | exact hs ‹_›
    · vcgen
      have := (‹Fmt.fits format args›) hk
      simp only [Fmt.bound, GoString.size, Array.length_toList] at *
      omega
  · vcgen
    all_goals first | rfl | exact hs ‹_›

/-- Go `fmt.Sprint(args...)`. It panics when a text that the model knows gets
to 2^63 bytes. Status: exact for representable output from integers,
strings and booleans, havoc for unsupported values.
[Go 1.24.11, fmt/print.go:277–283](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L277-L283),
[doPrint](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L1200-L1211). -/
@[never_extract, noinline] def fmtSprint (args : List FmtArg) : GoM GoString :=
  match Fmt.sprintBytes true args with
  | some l => if l.length < 2 ^ 63 then pure (sprintText args) else throw (.panic "fmt: text too long")
  | none => pure (sprintText args)

/-- Exact bytes under the actual length bound, even when the conservative
bound in the automation spec is too large. -/
theorem fmtSprint_known {args : List FmtArg} {l : List UInt8}
    (h : Fmt.sprintBytes true args = some l) (hl : l.length < 2 ^ 63) :
    fmtSprint args = pure (GoString.ofList l hl) := by
  simp [fmtSprint, sprintText, Fmt.textOr, h, hl]

theorem fmtSprint_tooLong {args : List FmtArg} {l : List UInt8}
    (h : Fmt.sprintBytes true args = some l) (hl : 2 ^ 63 ≤ l.length) :
    fmtSprint args = throw (.panic "fmt: text too long") := by
  simp [fmtSprint, h, Nat.not_lt.mpr hl]

theorem fmtSprint_unknown {args : List FmtArg}
    (h : Fmt.sprintBytes true args = none) :
    fmtSprint args = pure (sprintOther args) := by
  simp [fmtSprint, sprintText, Fmt.textOr, h]

@[spec] theorem fmtSprint_spec (args : List FmtArg) :
    ⦃ Fmt.sprintKnown args = true → Fmt.sprintBound args < 2 ^ 63 ⦄ fmtSprint args
    ⦃ fun r => r = sprintText args ∧ (Fmt.sprintKnown args = true → r.size ≤ Fmt.sprintBound args) ⦄ := by
  have hs := sprintText_size args
  unfold fmtSprint
  split
  · rename_i l hl
    have hk : Fmt.sprintKnown args = true := by simp [Fmt.sprintKnown, hl]
    have := Fmt.length_sprintBytes true args l hl
    split
    · vcgen
      all_goals first | rfl | exact hs ‹_›
    · vcgen
      have := (‹Fmt.sprintKnown args = true → Fmt.sprintBound args < 2 ^ 63›) hk
      omega
  · vcgen
    all_goals first | rfl | exact hs ‹_›

/-- Go `strings.Contains(s, substr)`. -/
def stringsContains (s sub : GoString) : GoM Bool := pure (Strings.contains s sub)

@[spec] theorem stringsContains_spec (s sub : GoString) :
    ⦃ True ⦄ stringsContains s sub
    ⦃ fun r => r = Strings.contains s sub ∧
        (r = true ↔ ∃ a b, s.data.toList = a ++ sub.data.toList ++ b) ⦄ := by
  vcgen [stringsContains]
  exact Strings.contains_iff s sub

/-- Go `strings.HasSuffix(s, suffix)`. -/
def stringsHasSuffix (s suf : GoString) : GoM Bool := pure (Strings.hasSuffix s suf)

@[spec] theorem stringsHasSuffix_spec (s suf : GoString) :
    ⦃ True ⦄ stringsHasSuffix s suf
    ⦃ fun r => r = Strings.hasSuffix s suf ∧ (r = true ↔ ∃ t, s.data.toList = t ++ suf.data.toList) ⦄ := by
  vcgen [stringsHasSuffix]
  exact Strings.hasSuffix_iff s suf

/-- Go `strings.TrimPrefix(s, prefix)`. -/
def stringsTrimPrefix (s pre : GoString) : GoM GoString := pure (Strings.trimPrefix s pre)

@[spec] theorem stringsTrimPrefix_spec (s pre : GoString) :
    ⦃ True ⦄ stringsTrimPrefix s pre ⦃ fun r => r = Strings.trimPrefix s pre ∧
        (Strings.hasPrefix s pre = true → pre.data.toList ++ r.data.toList = s.data.toList) ∧
        (Strings.hasPrefix s pre = false → r = s) ⦄ := by
  have ⟨hit, miss⟩ := Strings.trimPrefix_spec s pre
  vcgen [stringsTrimPrefix]
  all_goals first | exact hit ‹_› | exact miss ‹_› | rfl

/-- Go `strings.TrimSuffix(s, suffix)`. -/
def stringsTrimSuffix (s suf : GoString) : GoM GoString := pure (Strings.trimSuffix s suf)

@[spec] theorem stringsTrimSuffix_spec (s suf : GoString) :
    ⦃ True ⦄ stringsTrimSuffix s suf ⦃ fun r => r = Strings.trimSuffix s suf ∧
        (Strings.hasSuffix s suf = true → r.data.toList ++ suf.data.toList = s.data.toList) ∧
        (Strings.hasSuffix s suf = false → r = s) ⦄ := by
  have ⟨hit, miss⟩ := Strings.trimSuffix_spec s suf
  vcgen [stringsTrimSuffix]
  all_goals first | exact hit ‹_› | exact miss ‹_› | rfl

/-- Go `strings.TrimSpace(s)`. -/
def stringsTrimSpace (s : GoString) : GoM GoString := pure (Strings.trimSpace s)

@[spec] theorem stringsTrimSpace_spec (s : GoString) :
    ⦃ True ⦄ stringsTrimSpace s ⦃ fun r => r = Strings.trimSpace s ⦄ := by
  vcgen [stringsTrimSpace]

/-- Go `strings.Join(elems, sep)`, with the overflow checks of `joinPanics`. -/
def stringsJoin (elems : Slice GoString) (sep : GoString) : GoM GoString :=
  if Strings.joinPanics elems.data.toList sep then throw (.panic "strings: Join output length overflow")
  else pure (Strings.join elems.data.toList sep)

@[spec] theorem stringsJoin_spec (elems : Slice GoString) (sep : GoString) :
    ⦃ (sep.size + 1) * elems.size + Strings.sizes elems.data.toList < 2 ^ 63 ⦄ stringsJoin elems sep
    ⦃ fun r => r = Strings.join elems.data.toList sep ∧
        r.data.toList = Strings.joinBytes elems.data.toList sep ∧
        r.size = sep.size * (elems.size - 1) + Strings.sizes elems.data.toList ⦄ := by
  have ok := Strings.join_ok elems.data.toList sep
  simp only [Array.length_toList] at ok
  vcgen [stringsJoin]
  case vc1 h hp => simp [(ok h).1] at hp
  all_goals simp_all


/-- Go `strings.ToLower(s)`. -/
def stringsToLower (s : GoString) : GoM GoString :=
  if Strings.caseFits CaseData.lower s then pure (Strings.toLower s)
  else throw (.panic "strings: case mapping too long")

@[spec] theorem stringsToLower_spec (s : GoString) :
    ⦃ 4*s.size + 4 < 2^63 ⦄ stringsToLower s ⦃ fun r => r = Strings.toLower s ⦄ := by
  vcgen [stringsToLower]
  all_goals try exact absurd (Strings.caseFits_of_size CaseData.lower s ‹_›) ‹_›

/-- [Go 1.24.11 strconv.ParseInt](https://github.com/golang/go/blob/go1.24.11/src/strconv/atoi.go#L197-L239).
Status: assumption for NumError text, which uses Unicode 17 quoting within size bounds. -/
def strconvParseInt (s : GoString) (base bitSize : GoInt) : GoM (Int64 × Option Err) :=
  pure (Strconv.parseInt s base bitSize)

@[spec] theorem strconvParseInt_spec (s : GoString) (base bitSize : GoInt) :
    ⦃ True ⦄ strconvParseInt s base bitSize ⦃ fun r => r = Strconv.parseInt s base bitSize ⦄ := by
  vcgen [strconvParseInt]

/-- [Go 1.24.11 strconv.Atoi](https://github.com/golang/go/blob/go1.24.11/src/strconv/atoi.go#L242-L277).
Status: assumption for NumError text, which uses Unicode 17 quoting within size bounds. -/
def strconvAtoi (s : GoString) : GoM (GoInt × Option Err) := pure (Strconv.atoi s)

@[spec] theorem strconvAtoi_spec (s : GoString) :
    ⦃ True ⦄ strconvAtoi s ⦃ fun r => r = Strconv.atoi s ⦄ := by
  vcgen [strconvAtoi]

/-- [Go 1.24.11 strconv.Itoa](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L34-L36).
Status: exact. -/
def strconvItoa (i : GoInt) : GoM GoString := pure (Strconv.itoa i)

@[spec] theorem strconvItoa_spec (i : GoInt) :
    ⦃ True ⦄ strconvItoa i ⦃ fun r => r = Strconv.itoa i ⦄ := by
  vcgen [strconvItoa]


end Std

end Go2Lean
