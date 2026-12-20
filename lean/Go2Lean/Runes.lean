/-
Models of the `strings` and `bytes` functions that look for a rune or a byte (issue #60).
They read the runes of a string as `range` decodes them (`GoString.runesFrom`), or from the
end as `utf8.DecodeLastRuneInString` does (`Strings.lastRunesFrom`), as the Go code does.
Go's fast paths (a byte search for an ASCII rune or an ASCII set) give the same index: an
ASCII byte is always a rune of its own, and the encoding of a valid rune starts with a byte
that no other rune of the decoding covers.

All slice results here specify contents and length. As elsewhere in the value model,
capacity, sharing, and the distinction between nil and empty slices are unobservable.
Callback specifications require pure, total functions.

| Go | Model |
|---|---|
| `strings.IndexRune(s, r)`, `strings.ContainsRune(s, r)` | `Std.stringsIndexRune`, `Std.stringsContainsRune` |
| `strings.IndexAny(s, chars)`, `strings.ContainsAny(s, chars)` | `Std.stringsIndexAny`, `Std.stringsContainsAny` |
| `strings.LastIndexAny(s, chars)`, `strings.LastIndexByte(s, c)` | `Std.stringsLastIndexAny`, `Std.stringsLastIndexByte` |
| `strings.Compare(a, b)`, `strings.Clone(s)` | `Std.stringsCompare`, `Std.stringsClone` |
| `strings.CutPrefix(s, prefix)`, `strings.CutSuffix(s, suffix)` | `Std.stringsCutPrefix`, `Std.stringsCutSuffix` |
| The same functions of `bytes` that give an index or a `bool` | `Std.bytesIndexRune` and the others |
| `strconv.AppendInt`, `AppendUint`, `AppendBool` | `Std.strconvAppendInt` and the others: the `Format` model, appended to `dst` |
| `strings.SplitAfter`, `strings.SplitAfterN`, and the `bytes` functions of the same names; `bytes.Clone` | `Std.stringsSplitAfterN` (the parts of `SplitN`, each but the last with the separator), `Std.bytesClone` |
| `bytes.Cut`, `CutPrefix`, `CutSuffix`, `SplitN`, `Replace`, `ReplaceAll`, `ToValidUTF8`, `Runes`, `IndexFunc`, `LastIndexFunc`, `ContainsFunc`, `TrimFunc`, `TrimLeftFunc`, `TrimRightFunc`, `FieldsFunc`, `Map`; `strings.ContainsFunc` | `Std.bytesCut` and the others: the `strings` model on the bytes |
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
it; a rune that is not valid is never found. Status: exact.
[Go 1.24.11, src/strings/strings.go:127–197](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L127-L197) -/
def indexRuneGo (s : GoString) (r : Int32) : GoInt :=
  idxOpt (findRune (· == r) (GoString.runesFrom s.data 0))

/-- Go `strings.IndexAny(s, chars)`: the byte index of the first rune of `s` that is in
`chars`, or -1. Status: exact.
[Go 1.24.11, src/strings/strings.go:201–230](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L201-L230) -/
def indexAnyGo (s chars : GoString) : GoInt :=
  idxOpt (findRune (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (GoString.runesFrom s.data 0))

/-- Go `strings.LastIndexAny(s, chars)`: the byte index of the last rune of `s` (decoded from
the end) that is in `chars`, or -1. Status: exact.
[Go 1.24.11, src/strings/strings.go:235–282](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L235-L282) -/
def lastIndexAnyGo (s chars : GoString) : GoInt :=
  idxOpt (findRune (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (lastRunesFrom s.data s.data.size))

/-- Go `strings.LastIndexByte(s, c)`: the index of the last byte `c` of `s`, or -1. Status: exact.
[Go 1.24.11, src/strings/strings.go:285–287](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L285-L287) -/
def lastIndexByteGo (s : GoString) (c : UInt8) : GoInt :=
  idxOpt ((List.range s.data.size).reverse.find? (fun i => s.data.getD i 0 == c))

/-- On decoded (byte offset, rune) pairs, a match is first in the search
order. The order is ascending for IndexRune and IndexAny and descending
for LastIndexAny. The decoder also supplies U+FFFD for malformed bytes. -/
structure IsRuneIndex (rs : List (GoInt × Int32)) (p : Int32 → Prop)
    (before : Int → Int → Prop) (r : GoInt) : Prop where
  lower : -1 ≤ r.toInt
  eq_neg_one_iff : r.toInt = -1 ↔ ∀ e ∈ rs, ¬ p e.2
  found : 0 ≤ r.toInt → ∃ c, (r, c) ∈ rs ∧ p c ∧
    ∀ e ∈ rs, before e.1.toInt r.toInt → ¬ p e.2

private theorem runeIndex_of (s : GoString) (test : Int32 → Bool)
    (p : Int32 → Prop) (hp : ∀ c, test c = true ↔ p c) (l : List (Nat × Int32))
    (before : Int → Int → Prop) (hasym : ∀ a b, before a b → ¬ before b a)
    (hlt : ∀ x ∈ l, x.1 < s.size) (hw : l.Pairwise (fun x y => before x.1 y.1)) :
    IsRuneIndex (asRunes l) p before (idxOpt (findRune test l)) := by
  obtain ⟨⟨hl, _⟩, hn, hf⟩ := indexFunc_post s test l before hasym hlt hw
  refine ⟨hl, ⟨?_, ?_⟩, ?_⟩
  · intro h e he hmatch
    exact Bool.false_ne_true ((hn h e he).symm.trans ((hp _).mpr hmatch))
  · intro h
    have : ¬ 0 ≤ (idxOpt (findRune test l)).toInt := by
      intro hpos
      obtain ⟨c, hc, ht, _⟩ := hf hpos
      exact h _ hc ((hp c).mp ht)
    omega
  · intro h
    obtain ⟨c, hc, ht, hfirst⟩ := hf h
    refine ⟨c, hc, (hp c).mp ht, fun e he hb hmatch => ?_⟩
    exact Bool.false_ne_true ((hfirst e he hb).symm.trans ((hp _).mpr hmatch))

@[go_simp] theorem indexRuneGo_spec (s : GoString) (r : Int32) :
    IsRuneIndex s.runes (· = r) (· < ·) (indexRuneGo s r) :=
  runeIndex_of s (· == r) (· = r) (by simp) (GoString.runesFrom s.data 0) (· < ·)
    (fun a b h h' => by omega) (fun x hx => (runesFrom_lt _ _ x hx).2)
    ((runesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))

/-- Membership is in the decoded rune list, including malformed bytes. -/
def inRunes (chars : GoString) (c : Int32) : Prop := ∃ i, (i, c) ∈ chars.runes

theorem indexRuneGo_nonneg_iff (chars : GoString) (c : Int32) :
    0 ≤ (indexRuneGo chars c).toInt ↔ inRunes chars c := by
  have h := indexRuneGo_spec chars c
  constructor
  · intro hpos
    obtain ⟨_, hm, rfl, _⟩ := h.found hpos
    exact ⟨_, hm⟩
  · rintro ⟨i, hi⟩
    have hn : (indexRuneGo chars c).toInt ≠ -1 :=
      fun he => h.eq_neg_one_iff.mp he (i, c) hi rfl
    have := h.lower
    omega

@[go_simp] theorem indexAnyGo_spec (s chars : GoString) :
    IsRuneIndex s.runes (inRunes chars) (· < ·) (indexAnyGo s chars) :=
  runeIndex_of s (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (inRunes chars)
    (by simp [indexRuneGo_nonneg_iff]) (GoString.runesFrom s.data 0) (· < ·)
    (fun a b h h' => by omega) (fun x hx => (runesFrom_lt _ _ x hx).2)
    ((runesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))

@[go_simp] theorem lastIndexAnyGo_spec (s chars : GoString) :
    IsRuneIndex (lastRunes s) (inRunes chars) (· > ·) (lastIndexAnyGo s chars) :=
  runeIndex_of s (fun c => decide (0 ≤ (indexRuneGo chars c).toInt)) (inRunes chars)
    (by simp [indexRuneGo_nonneg_iff]) (lastRunesFrom s.data s.data.size) (· > ·)
    (fun a b h h' => by omega) (fun x hx => lastRunesFrom_lt _ _ x hx)
    ((lastRunesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))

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

/-- A successful byte search identifies a matching offset, and every matching
offset is at most the result. Together these characterize absence as well. -/
structure IsLastByte (s : GoString) (c : UInt8) (r : Int) : Prop where
  found : 0 ≤ r → r.toNat < s.data.size ∧ s.data.getD r.toNat 0 = c
  maximal : ∀ i, i < s.data.size → s.data.getD i 0 = c → (i : Int) ≤ r
  absent : r = -1 ↔ ∀ i, i < s.data.size → s.data.getD i 0 ≠ c

private theorem lastMatch (p : Nat → Bool) (n i : Nat) (hi : i < n) (hp : p i = true) :
    ∃ k, (List.range n).reverse.find? p = some k ∧ i ≤ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases h : p n = true
    · exact ⟨n, List.find?_cons_of_pos h, by omega⟩
    · rw [List.find?_cons_of_neg h]
      exact ih (by have : i ≠ n := fun e => h (e ▸ hp); omega)

@[go_simp] theorem lastIndexByteGo_spec (s : GoString) (c : UInt8) :
    IsLastByte s c (lastIndexByteGo s c).toInt := by
  have hl := (lastIndexByteGo_bounds s c).1
  have hmax : ∀ i, i < s.data.size → s.data.getD i 0 = c → (i : Int) ≤ (lastIndexByteGo s c).toInt := by
    intro i hi h
    obtain ⟨k, hk, hik⟩ := lastMatch (fun j => s.data.getD j 0 == c) _ i hi (by simp [h])
    have hm := List.mem_of_find?_eq_some hk
    simp only [List.mem_reverse, List.mem_range] at hm
    have hk' : k < 2 ^ 63 := Nat.lt_trans hm s.size_lt
    rw [lastIndexByteGo, hk, idxOpt, Std.toInt_ofNat_lt k hk']
    omega
  have hf : 0 ≤ (lastIndexByteGo s c).toInt → (lastIndexByteGo s c).toInt.toNat < s.data.size ∧
      s.data.getD (lastIndexByteGo s c).toInt.toNat 0 = c := by
    unfold lastIndexByteGo
    cases h : (List.range s.data.size).reverse.find? (fun j => s.data.getD j 0 == c) with
    | none => simp [idxOpt]
    | some k =>
      have hm := List.mem_of_find?_eq_some h
      simp only [List.mem_reverse, List.mem_range] at hm
      have hk : k < 2 ^ 63 := Nat.lt_trans hm s.size_lt
      rw [idxOpt, Std.toInt_ofNat_lt k hk, Int.toNat_natCast]
      exact fun _ => ⟨hm, by simpa using List.find?_some h⟩
  refine ⟨hf, hmax, ⟨fun h i hi he => ?_, fun h => ?_⟩⟩
  · have := hmax i hi he
    omega
  · have : ¬ 0 ≤ (lastIndexByteGo s c).toInt := fun ha => h _ (hf ha).1 (hf ha).2
    omega

theorem indexAnyGo_nonneg_iff (s chars : GoString) :
    0 ≤ (indexAnyGo s chars).toInt ↔ ∃ e ∈ s.runes, inRunes chars e.2 := by
  have h := indexAnyGo_spec s chars
  constructor
  · intro hpos
    obtain ⟨c, hc, ht, _⟩ := h.found hpos
    exact ⟨_, hc, ht⟩
  · rintro ⟨e, he, ht⟩
    have hn : (indexAnyGo s chars).toInt ≠ -1 := fun hneg => h.eq_neg_one_iff.mp hneg e he ht
    have := h.lower
    omega

end Strings

namespace Std

/-- Go `strings.IndexRune(s, r)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:127–197](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L127-L197) -/
def stringsIndexRune (s : GoString) (r : Int32) : GoM GoInt := pure (Strings.indexRuneGo s r)

@[spec] theorem stringsIndexRune_spec (s : GoString) (r : Int32) :
    ⦃ True ⦄ stringsIndexRune s r
    ⦃ fun x => x = Strings.indexRuneGo s r ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex s.runes (· = r) (· < ·) x ⦄ := by
  have h := Strings.indexRuneGo_bounds s r
  exact triple_of fun _ => ⟨_, rfl, rfl, h.1, h.2, Strings.indexRuneGo_spec s r⟩

/-- Go `strings.ContainsRune(s, r)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:72–74](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L72-L74) -/
def stringsContainsRune (s : GoString) (r : Int32) : GoM Bool :=
  pure (decide (0 ≤ (Strings.indexRuneGo s r).toInt))

@[spec] theorem stringsContainsRune_spec (s : GoString) (r : Int32) :
    ⦃ True ⦄ stringsContainsRune s r ⦃ fun x => x = decide (0 ≤ (Strings.indexRuneGo s r).toInt) ∧
        (x = true ↔ Strings.inRunes s r) ⦄ := by
  exact triple_of fun _ => ⟨_, rfl, rfl, by simp only [decide_eq_true_eq, Strings.indexRuneGo_nonneg_iff]⟩

/-- Go `strings.IndexAny(s, chars)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:201–230](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L201-L230) -/
def stringsIndexAny (s chars : GoString) : GoM GoInt := pure (Strings.indexAnyGo s chars)

@[spec] theorem stringsIndexAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsIndexAny s chars
    ⦃ fun x => x = Strings.indexAnyGo s chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex s.runes (Strings.inRunes chars) (· < ·) x ⦄ := by
  have h := Strings.indexAnyGo_bounds s chars
  exact triple_of fun _ => ⟨_, rfl, rfl, h.1, h.2, Strings.indexAnyGo_spec s chars⟩

/-- Go `strings.ContainsAny(s, chars)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:67–69](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L67-L69) -/
def stringsContainsAny (s chars : GoString) : GoM Bool :=
  pure (decide (0 ≤ (Strings.indexAnyGo s chars).toInt))

@[spec] theorem stringsContainsAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsContainsAny s chars ⦃ fun x => x = decide (0 ≤ (Strings.indexAnyGo s chars).toInt) ∧
        (x = true ↔ ∃ e ∈ s.runes, Strings.inRunes chars e.2) ⦄ := by
  exact triple_of fun _ => ⟨_, rfl, rfl, by simp only [decide_eq_true_eq, Strings.indexAnyGo_nonneg_iff]⟩

/-- Go `strings.LastIndexAny(s, chars)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:235–282](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L235-L282) -/
def stringsLastIndexAny (s chars : GoString) : GoM GoInt := pure (Strings.lastIndexAnyGo s chars)

@[spec] theorem stringsLastIndexAny_spec (s chars : GoString) :
    ⦃ True ⦄ stringsLastIndexAny s chars
    ⦃ fun x => x = Strings.lastIndexAnyGo s chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex (Strings.lastRunes s) (Strings.inRunes chars) (· > ·) x ⦄ := by
  have h := Strings.lastIndexAnyGo_bounds s chars
  exact triple_of fun _ => ⟨_, rfl, rfl, h.1, h.2, Strings.lastIndexAnyGo_spec s chars⟩

/-- Go `strings.LastIndexByte(s, c)`. Status: exact.
[Go 1.24.11, src/strings/strings.go:285–287](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L285-L287) -/
def stringsLastIndexByte (s : GoString) (c : UInt8) : GoM GoInt := pure (Strings.lastIndexByteGo s c)

@[spec] theorem stringsLastIndexByte_spec (s : GoString) (c : UInt8) :
    ⦃ True ⦄ stringsLastIndexByte s c
    ⦃ fun x => x = Strings.lastIndexByteGo s c ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsLastByte s c x.toInt ⦄ := by
  have h := Strings.lastIndexByteGo_bounds s c
  exact triple_of fun _ => ⟨_, rfl, rfl, h.1, h.2, Strings.lastIndexByteGo_spec s c⟩

/-- Go `strings.Compare(a, b)`: -1, 0 or 1, by the bytes. Status: exact.
[Go 1.24.11, src/strings/compare.go:15–17](https://github.com/golang/go/blob/go1.24.11/src/strings/compare.go#L15-L17) -/
def stringsCompare (a b : GoString) : GoM GoInt := pure (Bytes.compare (GoString.toSlice a) (GoString.toSlice b))

@[spec] theorem stringsCompare_spec (a b : GoString) :
    ⦃ True ⦄ stringsCompare a b
    ⦃ fun r => r = Bytes.compare (GoString.toSlice a) (GoString.toSlice b) ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 1 ∧
        (r.toInt = 0 ↔ a = b) ∧ (r.toInt = -1 ↔ a < b) ∧ (r.toInt = 1 ↔ b < a) ⦄ := by
  have hr := Bytes.cmpList_range a.data.toList b.data.toList
  refine triple_of fun _ => ⟨_, rfl, rfl, ?_⟩
  rw [Bytes.toInt_compare]
  change -1 ≤ Bytes.cmpList a.data.toList b.data.toList ∧ _
  refine ⟨hr.1, hr.2, ?_, Bytes.cmpList_neg_iff _ _, ?_⟩
  · rw [Bytes.cmpList_eq_zero]
    cases a; cases b
    simp [GoString.toSlice]
  · rw [← show Bytes.cmpList b.data.toList a.data.toList = -1 ↔ b < a from Bytes.cmpList_neg_iff _ _,
      Bytes.cmpList_swap]
    change -Bytes.cmpList b.data.toList a.data.toList = 1 ↔ _
    omega

/-- Go `strings.Clone(s)`: the same bytes (in new memory, which a string value does not show). Status: exact.
[Go 1.24.11, src/strings/clone.go:21–23](https://github.com/golang/go/blob/go1.24.11/src/strings/clone.go#L21-L23) -/
def stringsClone (s : GoString) : GoM GoString := pure s

@[spec] theorem stringsClone_spec (s : GoString) : ⦃ True ⦄ stringsClone s ⦃ fun r => r = s ⦄ := by
  vcgen [stringsClone]

/-- Go `strings.CutPrefix(s, prefix)`: `s` without the prefix and true, or `s` and false. Status: exact.
[Go 1.24.11, src/strings/strings.go:1286–1288](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1286-L1288) -/
def stringsCutPrefix (s pre : GoString) : GoM (GoString × Bool) :=
  pure (Strings.trimPrefix s pre, Strings.hasPrefix s pre)

@[spec] theorem stringsCutPrefix_spec (s pre : GoString) :
    ⦃ True ⦄ stringsCutPrefix s pre
    ⦃ fun r => r = (Strings.trimPrefix s pre, Strings.hasPrefix s pre) ⦄ := by
  vcgen [stringsCutPrefix]

/-- Go `strings.CutSuffix(s, suffix)`: `s` without the suffix and true, or `s` and false. Status: exact.
[Go 1.24.11, src/strings/strings.go:1294–1296](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L1294-L1296) -/
def stringsCutSuffix (s suf : GoString) : GoM (GoString × Bool) :=
  pure (Strings.trimSuffix s suf, Strings.hasSuffix s suf)

@[spec] theorem stringsCutSuffix_spec (s suf : GoString) :
    ⦃ True ⦄ stringsCutSuffix s suf
    ⦃ fun r => r = (Strings.trimSuffix s suf, Strings.hasSuffix s suf) ⦄ := by
  vcgen [stringsCutSuffix]

/-- Go `bytes.IndexRune(s, r)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:139–215](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L139-L215) -/
def bytesIndexRune (s : Slice UInt8) (r : Int32) : GoM GoInt := stringsIndexRune (Bytes.str s) r

@[spec] theorem bytesIndexRune_spec (s : Slice UInt8) (r : Int32) :
    ⦃ True ⦄ bytesIndexRune s r
    ⦃ fun x => x = Strings.indexRuneGo (Bytes.str s) r ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex (Bytes.str s).runes (· = r) (· < ·) x ⦄ :=
  stringsIndexRune_spec (Bytes.str s) r

/-- Go `bytes.ContainsRune(s, r)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:87–89](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L87-L89) -/
def bytesContainsRune (s : Slice UInt8) (r : Int32) : GoM Bool := stringsContainsRune (Bytes.str s) r

@[spec] theorem bytesContainsRune_spec (s : Slice UInt8) (r : Int32) :
    ⦃ True ⦄ bytesContainsRune s r ⦃ fun x => x = decide (0 ≤ (Strings.indexRuneGo (Bytes.str s) r).toInt) ∧
        (x = true ↔ Strings.inRunes (Bytes.str s) r) ⦄ := by
  exact triple_of fun _ => ⟨_, rfl, rfl, by simp only [decide_eq_true_eq, Strings.indexRuneGo_nonneg_iff]⟩

/-- Go `bytes.IndexAny(s, chars)`: `chars` is a string. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:221–293](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L221-L293) -/
def bytesIndexAny (s : Slice UInt8) (chars : GoString) : GoM GoInt := stringsIndexAny (Bytes.str s) chars

@[spec] theorem bytesIndexAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesIndexAny s chars
    ⦃ fun x => x = Strings.indexAnyGo (Bytes.str s) chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex (Bytes.str s).runes (Strings.inRunes chars) (· < ·) x ⦄ :=
  stringsIndexAny_spec (Bytes.str s) chars

/-- Go `bytes.ContainsAny(s, chars)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:82–84](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L82-L84) -/
def bytesContainsAny (s : Slice UInt8) (chars : GoString) : GoM Bool := stringsContainsAny (Bytes.str s) chars

@[spec] theorem bytesContainsAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesContainsAny s chars ⦃ fun x => x = decide (0 ≤ (Strings.indexAnyGo (Bytes.str s) chars).toInt) ∧
        (x = true ↔ ∃ e ∈ (Bytes.str s).runes, Strings.inRunes chars e.2) ⦄ := by
  exact triple_of fun _ => ⟨_, rfl, rfl, by simp only [decide_eq_true_eq, Strings.indexAnyGo_nonneg_iff]⟩

/-- Go `bytes.LastIndexAny(s, chars)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:299–377](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L299-L377) -/
def bytesLastIndexAny (s : Slice UInt8) (chars : GoString) : GoM GoInt := stringsLastIndexAny (Bytes.str s) chars

@[spec] theorem bytesLastIndexAny_spec (s : Slice UInt8) (chars : GoString) :
    ⦃ True ⦄ bytesLastIndexAny s chars
    ⦃ fun x => x = Strings.lastIndexAnyGo (Bytes.str s) chars ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsRuneIndex (Strings.lastRunes (Bytes.str s)) (Strings.inRunes chars) (· > ·) x ⦄ :=
  stringsLastIndexAny_spec (Bytes.str s) chars

/-- Go `bytes.LastIndexByte(s, c)`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:130–132](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L130-L132) -/
def bytesLastIndexByte (s : Slice UInt8) (c : UInt8) : GoM GoInt := stringsLastIndexByte (Bytes.str s) c

@[spec] theorem bytesLastIndexByte_spec (s : Slice UInt8) (c : UInt8) :
    ⦃ True ⦄ bytesLastIndexByte s c
    ⦃ fun x => x = Strings.lastIndexByteGo (Bytes.str s) c ∧ -1 ≤ x.toInt ∧ x.toInt < s.size ∧
        Strings.IsLastByte (Bytes.str s) c x.toInt ⦄ := by
  have h := Strings.lastIndexByteGo_bounds (Bytes.str s) c
  exact triple_of fun _ => ⟨_, rfl, rfl, h.1, h.2, Strings.lastIndexByteGo_spec (Bytes.str s) c⟩

/-- Go `bytes.Cut(s, sep)`: `strings` on the bytes. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1398–1403](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1398-L1403) -/
def bytesCut (s sep : Slice UInt8) : GoM (Slice UInt8 × Slice UInt8 × Bool) :=
  (fun c => (GoString.toSlice c.1, GoString.toSlice c.2.1, c.2.2)) <$> stringsCut (Bytes.str s) (Bytes.str sep)

@[spec] theorem bytesCut_spec (s sep : Slice UInt8) :
    ⦃ True ⦄ bytesCut s sep
    ⦃ fun r => r = (GoString.toSlice (Strings.cut (Bytes.str s) (Bytes.str sep)).1,
        GoString.toSlice (Strings.cut (Bytes.str s) (Bytes.str sep)).2.1, (Strings.cut (Bytes.str s) (Bytes.str sep)).2.2) ⦄ := by
  apply triple_of; intro _
  obtain ⟨c, hc, h⟩ := GoM.ok_of_triple (stringsCut_spec (Bytes.str s) (Bytes.str sep)) trivial
  exact ⟨_, by rw [bytesCut, hc]; rfl, by subst h; rfl⟩

/-- Go `bytes.CutPrefix(s, prefix)`: `strings` on the bytes. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1421–1426](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1421-L1426) -/
def bytesCutPrefix (s pre : Slice UInt8) : GoM (Slice UInt8 × Bool) :=
  (fun c => (GoString.toSlice c.1, c.2)) <$> stringsCutPrefix (Bytes.str s) (Bytes.str pre)

@[spec] theorem bytesCutPrefix_spec (s pre : Slice UInt8) :
    ⦃ True ⦄ bytesCutPrefix s pre
    ⦃ fun r => r = (GoString.toSlice (Strings.trimPrefix (Bytes.str s) (Bytes.str pre)), Strings.hasPrefix (Bytes.str s) (Bytes.str pre)) ⦄ := by
  apply triple_of; intro _
  obtain ⟨c, hc, h⟩ := GoM.ok_of_triple (stringsCutPrefix_spec (Bytes.str s) (Bytes.str pre)) trivial
  exact ⟨_, by rw [bytesCutPrefix, hc]; rfl, by subst h; rfl⟩

/-- Go `bytes.CutSuffix(s, suffix)`: `strings` on the bytes. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1434–1439](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1434-L1439) -/
def bytesCutSuffix (s suf : Slice UInt8) : GoM (Slice UInt8 × Bool) :=
  (fun c => (GoString.toSlice c.1, c.2)) <$> stringsCutSuffix (Bytes.str s) (Bytes.str suf)

@[spec] theorem bytesCutSuffix_spec (s suf : Slice UInt8) :
    ⦃ True ⦄ bytesCutSuffix s suf
    ⦃ fun r => r = (GoString.toSlice (Strings.trimSuffix (Bytes.str s) (Bytes.str suf)), Strings.hasSuffix (Bytes.str s) (Bytes.str suf)) ⦄ := by
  apply triple_of; intro _
  obtain ⟨c, hc, h⟩ := GoM.ok_of_triple (stringsCutSuffix_spec (Bytes.str s) (Bytes.str suf)) trivial
  exact ⟨_, by rw [bytesCutSuffix, hc]; rfl, by subst h; rfl⟩

/-- Go `bytes.SplitN(s, sep, n)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:420–431](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L420-L431) -/
def bytesSplitN (s sep : Slice UInt8) (n : GoInt) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsSplitN (Bytes.str s) (Bytes.str sep) n

@[spec] theorem bytesSplitN_spec (s sep : Slice UInt8) (n : GoInt) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ bytesSplitN s sep n
    ⦃ fun r => r = Bytes.mapSlice GoString.toSlice (Strings.splitNSlice (Bytes.str s) (Bytes.str sep) n.toInt) ∧
        r.size ≤ s.size + 1 ∧ (n.toInt = 0 → r.size = 0) ∧
        (0 < n.toInt → sep.size ≠ 0 → 1 ≤ r.size ∧ (r.size : Int) ≤ n.toInt) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, -, -, -, hl, h0, h1⟩ := GoM.ok_of_triple (stringsSplitN_spec (Bytes.str s) (Bytes.str sep) n) hp
  refine ⟨_, by rw [bytesSplitN, ht]; rfl, ?_⟩
  simp only [Bytes.size_mapSlice]
  exact ⟨by rw [he], hl, h0, h1⟩

/-- Go `bytes.Replace(s, old, new, n)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:1173–1207](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1173-L1207) -/
def bytesReplace (s old new : Slice UInt8) (n : GoInt) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsReplace (Bytes.str s) (Bytes.str old) (Bytes.str new) n

@[spec] theorem bytesReplace_spec (s old new : Slice UInt8) (n : GoInt) :
    ⦃ ((Bytes.str s).size + 1) * ((Bytes.str new).size + 1) < 2 ^ 63 ∨ ((Bytes.str s).size < 2 ^ 31 ∧ (Bytes.str new).size < 2 ^ 31) ∨
        ((Bytes.str new).size ≤ (Bytes.str old).size ∧ (Bytes.str old).size ≠ 0) ⦄ bytesReplace s old new n
    ⦃ fun r => r = GoString.toSlice (Strings.replace (Bytes.str s) (Bytes.str old) (Bytes.str new) n.toInt) ∧
        (n.toInt = 0 → r = s) ∧ (Bytes.str old = Bytes.str new → r = s) ∧
        (new.size ≤ old.size → old.size ≠ 0 → r.size ≤ s.size) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h0, -, h1, h2⟩ := GoM.ok_of_triple (stringsReplace_spec (Bytes.str s) (Bytes.str old) (Bytes.str new) n) hp
  refine ⟨_, by rw [bytesReplace, ht]; rfl, ?_⟩
  exact ⟨by rw [he], fun h => by rw [h0 h]; rfl, fun h => by rw [h1 h]; rfl, h2⟩

/-- Go `bytes.ReplaceAll(s, old, new)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:1214–1216](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1214-L1216) -/
def bytesReplaceAll (s old new : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsReplaceAll (Bytes.str s) (Bytes.str old) (Bytes.str new)

@[spec] theorem bytesReplaceAll_spec (s old new : Slice UInt8) :
    ⦃ ((Bytes.str s).size + 1) * ((Bytes.str new).size + 1) < 2 ^ 63 ∨ ((Bytes.str s).size < 2 ^ 31 ∧ (Bytes.str new).size < 2 ^ 31) ∨
        ((Bytes.str new).size ≤ (Bytes.str old).size ∧ (Bytes.str old).size ≠ 0) ⦄ bytesReplaceAll s old new
    ⦃ fun r => r = GoString.toSlice (Strings.replaceAll (Bytes.str s) (Bytes.str old) (Bytes.str new)) ∧
        (Bytes.str old = Bytes.str new → r = s) ∧ (new.size ≤ old.size → old.size ≠ 0 → r.size ≤ s.size) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, -, h1, h2⟩ := GoM.ok_of_triple (stringsReplaceAll_spec (Bytes.str s) (Bytes.str old) (Bytes.str new)) hp
  refine ⟨_, by rw [bytesReplaceAll, ht]; rfl, ?_⟩
  exact ⟨by rw [he], fun h => by rw [h1 h]; rfl, h2⟩

/-- Go `bytes.ToValidUTF8(s, replacement)`. Unlike strings, bytes reserves
capacity even if the input needs no repair. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:775–800](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L775-L800) -/
def bytesToValidUTF8 (s repl : Slice UInt8) : GoM (Slice UInt8) :=
  if s.size + repl.size ≥ 2 ^ 63 then throw (.panic "makeslice: cap out of range")
  else GoString.toSlice <$> stringsToValidUTF8 (Bytes.str s) (Bytes.str repl)

theorem bytesToValidUTF8_capacity_overflow (s repl : Slice UInt8)
    (h : s.size + repl.size ≥ 2 ^ 63) :
    bytesToValidUTF8 s repl = throw (.panic "makeslice: cap out of range") := by
  rw [bytesToValidUTF8, ite_eq_left h]

@[spec] theorem bytesToValidUTF8_spec (s repl : Slice UInt8) :
    ⦃ s.size * (repl.size + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 31 ∧ repl.size < 2 ^ 31) ⦄
    bytesToValidUTF8 s repl
    ⦃ fun r => r = GoString.toSlice (Strings.toValidUTF8 (Bytes.str s) (Bytes.str repl)) ∧
        r.data.toList = Strings.toValidUTF8Bytes s.data repl.data.toList 0 false ∧
        (repl.size = 0 → r.size ≤ s.size) ∧
        ((∀ j, ∀ hj : j < s.data.size, s.data[j] < 128) → r = s) ⦄ := by
  apply triple_of; intro hp
  have hc : s.size + repl.size < 2 ^ 63 := (repair_size (Bytes.str s) (Bytes.str repl) hp).1
  obtain ⟨t, ht, he, hd, h1, h2⟩ := GoM.ok_of_triple (stringsToValidUTF8_spec (Bytes.str s) (Bytes.str repl)) hp
  refine ⟨_, by rw [bytesToValidUTF8, ite_eq_right (Nat.not_le.mpr hc), ht]; rfl, ?_⟩
  exact ⟨by rw [he], hd, h1, fun h => by rw [h2 h]; rfl⟩

/-- Go `bytes.TrimFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:874–876](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L874-L876) -/
def bytesTrimFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimFunc (Bytes.str s) f

@[spec] theorem bytesTrimFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesTrimFunc s f
    ⦃ fun r => r = GoString.toSlice (trimRightResult (trimLeftResult (Bytes.str s) (fun c => GoM.valueD (f c) false)) (fun c => GoM.valueD (f c) false)) ∧
        (Bytes.str r).size ≤ (Bytes.str s).size ∧ ∃ a b, (Bytes.str s).data.toList = a ++ (Bytes.str r).data.toList ++ b ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h⟩ := GoM.ok_of_triple (stringsTrimFunc_exact_spec (Bytes.str s) f) hp
  exact ⟨GoString.toSlice t, by rw [bytesTrimFunc, ht]; rfl, by rw [he], h⟩

/-- Go `bytes.TrimLeftFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:851–857](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L851-L857) -/
def bytesTrimLeftFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimLeftFunc (Bytes.str s) f

@[spec] theorem bytesTrimLeftFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesTrimLeftFunc s f
    ⦃ fun r => r = GoString.toSlice (trimLeftResult (Bytes.str s) (fun c => GoM.valueD (f c) false)) ∧
        (Bytes.str r).size ≤ (Bytes.str s).size ∧ ∃ k, k ≤ (Bytes.str s).size ∧ (Bytes.str r).data.toList = (Bytes.str s).data.toList.drop k ∧
        (∀ e ∈ (Bytes.str s).runes, e.1.toInt < k → GoM.valueD (f e.2) false = true) ∧
        (k < (Bytes.str s).size → ∃ c, (Int64.ofNat k, c) ∈ (Bytes.str s).runes ∧ GoM.valueD (f c) false = false) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h⟩ := GoM.ok_of_triple (stringsTrimLeftFunc_exact_spec (Bytes.str s) f) hp
  exact ⟨GoString.toSlice t, by rw [bytesTrimLeftFunc, ht]; rfl, by rw [he], h⟩

/-- Go `bytes.TrimRightFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:861–870](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L861-L870) -/
def bytesTrimRightFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsTrimRightFunc (Bytes.str s) f

@[spec] theorem bytesTrimRightFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesTrimRightFunc s f
    ⦃ fun r => r = GoString.toSlice (trimRightResult (Bytes.str s) (fun c => GoM.valueD (f c) false)) ∧
        (Bytes.str r).size ≤ (Bytes.str s).size ∧ ∃ k, k ≤ (Bytes.str s).size ∧ (Bytes.str r).data.toList = (Bytes.str s).data.toList.take k ∧
        (∀ e ∈ Strings.lastRunes (Bytes.str s), k ≤ e.1.toInt → GoM.valueD (f e.2) false = true) ∧
        (0 < k → ∃ e ∈ Strings.lastRunes (Bytes.str s), e.1.toInt < k ∧ GoM.valueD (f e.2) false = false) ∧
        (k = 0 → ∀ e ∈ Strings.lastRunes (Bytes.str s), GoM.valueD (f e.2) false = true) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h⟩ := GoM.ok_of_triple (stringsTrimRightFunc_exact_spec (Bytes.str s) f) hp
  exact ⟨GoString.toSlice t, by rw [bytesTrimRightFunc, ht]; rfl, by rw [he], h⟩

/-- Go `bytes.FieldsFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:512–557](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L512-L557) -/
def bytesFieldsFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsFieldsFunc (Bytes.str s) f

@[spec] theorem bytesFieldsFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesFieldsFunc s f
    ⦃ fun r => r = Bytes.mapSlice GoString.toSlice (fieldsResult (Bytes.str s) (fun c => GoM.valueD (f c) false)) ∧
        r.size ≤ s.size ∧ ∃ t : Slice GoString, r = Bytes.mapSlice GoString.toSlice t ∧
        ∀ i : Int, 0 ≤ i ∧ i < t.size →
          0 < (t.at! i.toNat).size ∧ (t.at! i.toNat).data.toList <:+: (Bytes.str s).data.toList ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h1, h2⟩ := GoM.ok_of_triple (stringsFieldsFunc_exact_spec (Bytes.str s) f) hp
  refine ⟨_, by rw [bytesFieldsFunc, ht]; rfl, by rw [he], ?_⟩
  exact ⟨by rw [Bytes.size_mapSlice]; exact h1, t, rfl, h2⟩

/-- Go `bytes.Map(mapping, s)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:607–625](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L607-L625) -/
def bytesMap (f : Int32 → GoM Int32) (s : Slice UInt8) : GoM (Slice UInt8) :=
  GoString.toSlice <$> stringsMap f (Bytes.str s)

@[spec] theorem bytesMap_spec (f : Int32 → GoM Int32) (s : Slice UInt8) :
    ⦃ (∀ c, (f c).Returns) ∧ 4 * s.size < 2 ^ 63 ⦄ bytesMap f s
    ⦃ fun r => (Bytes.str r).data.toList = mapBytes (fun c => GoM.valueD (f c) 0) ((Bytes.str s).runes.map (·.2)) ∧
        (Bytes.str r).size ≤ 4 * (Bytes.str s).size ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, h⟩ := GoM.ok_of_triple (stringsMap_spec f (Bytes.str s)) hp
  exact ⟨GoString.toSlice t, by rw [bytesMap, ht]; rfl, h⟩

/-- Go `bytes.IndexFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:899–901](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L899-L901) -/
def bytesIndexFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM GoInt := stringsIndexFunc (Bytes.str s) f

@[spec] theorem bytesIndexFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesIndexFunc s f
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (r.toInt = -1 → ∀ e ∈ (Bytes.str s).runes, GoM.valueD (f e.2) false = false) ∧
        (0 ≤ r.toInt → ∃ c, (r, c) ∈ (Bytes.str s).runes ∧ GoM.valueD (f c) false = true ∧
          ∀ e ∈ (Bytes.str s).runes, e.1.toInt < r.toInt → GoM.valueD (f e.2) false = false) ⦄ :=
  stringsIndexFunc_spec (Bytes.str s) f

/-- Go `bytes.LastIndexFunc(s, f)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:906–908](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L906-L908) -/
def bytesLastIndexFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM GoInt := stringsLastIndexFunc (Bytes.str s) f

@[spec] theorem bytesLastIndexFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesLastIndexFunc s f
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (r.toInt = -1 → ∀ e ∈ Strings.lastRunes (Bytes.str s), GoM.valueD (f e.2) false = false) ∧
        (0 ≤ r.toInt → ∃ c, (r, c) ∈ Strings.lastRunes (Bytes.str s) ∧ GoM.valueD (f c) false = true ∧
          ∀ e ∈ Strings.lastRunes (Bytes.str s), r.toInt < e.1.toInt → GoM.valueD (f e.2) false = false) ⦄ :=
  stringsLastIndexFunc_spec (Bytes.str s) f

/-- Go `strings.ContainsFunc(s, f)`: `IndexFunc(s, f) >= 0`. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:77–79](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L77-L79) -/
def stringsContainsFunc (s : GoString) (f : Int32 → GoM Bool) : GoM Bool := do
  let i ← stringsIndexFunc s f
  pure (decide (0 ≤ i.toInt))

@[spec] theorem stringsContainsFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsContainsFunc s f
    ⦃ fun r => r = true ↔ ∃ e ∈ s.runes, GoM.valueD (f e.2) false = true ⦄ := by
  vcgen [stringsContainsFunc]
  · exact ‹∀ c, GoM.Returns (f c)› _
  · rename_i h
    obtain ⟨⟨hlo, _⟩, hneg, hpos⟩ := h
    simp only [decide_eq_true_eq]
    constructor
    · intro hi
      obtain ⟨c, hc, hf, _⟩ := hpos hi
      exact ⟨_, hc, hf⟩
    · rintro ⟨e, he, hf⟩
      refine Classical.byContradiction fun hi => ?_
      have := hneg (by omega) e he
      rw [hf] at this
      exact Bool.noConfusion this

/-- Go `bytes.ContainsFunc(s, f)`. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:92–94](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L92-L94) -/
def bytesContainsFunc (s : Slice UInt8) (f : Int32 → GoM Bool) : GoM Bool := stringsContainsFunc (Bytes.str s) f

@[spec] theorem bytesContainsFunc_spec (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ bytesContainsFunc s f
    ⦃ fun r => r = true ↔ ∃ e ∈ (Bytes.str s).runes, GoM.valueD (f e.2) false = true ⦄ :=
  stringsContainsFunc_spec (Bytes.str s) f

/-- Go `bytes.Runes(s)`: the runes of the bytes, as `[]rune(string(s))`. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1155–1165](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1155-L1165) -/
def bytesRunes (s : Slice UInt8) : GoM (Slice Int32) := GoString.toRunesM (Bytes.str s)

@[spec] theorem bytesRunes_spec (s : Slice UInt8) :
    ⦃ True ⦄ bytesRunes s
    ⦃ fun r => r = GoString.toRunes (Bytes.str s) ∧ r.data.toList = (Bytes.str s).runes.map (·.2) ∧
        r.size ≤ (Bytes.str s).size ⦄ :=
  GoString.toRunesM_spec (Bytes.str s)


/-! ## SplitAfter, SplitAfterN, bytes.Clone -/

/-- The parts of `strings.SplitAfterN` from those of `strings.SplitN`: each
part but the last keeps the separator after it, as Go's `genSplit` with
`sepSave = len(sep)`. -/
def afterList (sep : GoString) : List GoString → List GoString
  | [] => []
  | [p] => [p]
  | p :: q :: rest => GoString.ofBytes (p.data.toList ++ sep.data.toList) :: afterList sep (q :: rest)

theorem length_afterList (sep : GoString) (l : List GoString) : (afterList sep l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q qs => simp only [afterList, List.length_cons] at ih ⊢; rw [ih]

/-- `afterList` on a slice. -/
def afterParts (sep : GoString) (r : Slice GoString) : Slice GoString :=
  ⟨(afterList sep r.data.toList).toArray, by
    rw [List.size_toArray, length_afterList, Array.length_toList]; exact r.size_lt⟩

@[simp, go_simp] theorem size_afterParts (sep : GoString) (r : Slice GoString) :
    (afterParts sep r).size = r.size := by
  simp only [afterParts, Slice.size_eq, List.size_toArray, length_afterList, Array.length_toList]

/-- Go `strings.SplitAfterN(s, sep, n)`. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:345–347](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L345-L347) -/
def stringsSplitAfterN (s sep : GoString) (n : GoInt) : GoM (Slice GoString) :=
  afterParts sep <$> stringsSplitN s sep n

/-- Go `strings.SplitAfter(s, sep)`: the parts of `strings.Split`. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:373–375](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L373-L375) -/
def stringsSplitAfter (s sep : GoString) : GoM (Slice GoString) := afterParts sep <$> stringsSplit s sep

@[spec] theorem stringsSplitAfterN_spec (s sep : GoString) (n : GoInt) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ stringsSplitAfterN s sep n
    ⦃ fun r => r = afterParts sep (Strings.splitNSlice s sep n.toInt) ∧
        r.size ≤ s.size + 1 ∧ (n.toInt = 0 → r.size = 0) ∧
        (0 < n.toInt → sep.size ≠ 0 → 1 ≤ r.size ∧ (r.size : Int) ≤ n.toInt) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, -, -, -, hl, h0, h1⟩ := GoM.ok_of_triple (stringsSplitN_spec s sep n) hp
  refine ⟨_, by rw [stringsSplitAfterN, ht]; rfl, ?_⟩
  simp only [size_afterParts]
  exact ⟨by rw [he], hl, h0, h1⟩

@[spec] theorem stringsSplitAfter_spec (s sep : GoString) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ stringsSplitAfter s sep
    ⦃ fun r => r = afterParts sep (Strings.splitSlice s sep) ∧ r.size ≤ s.size + 1 ∧
        (sep.size ≠ 0 → 1 ≤ r.size) ⦄ := by
  have hl := Strings.length_split s sep
  apply triple_of; intro hp
  obtain ⟨t, ht, he, h1⟩ := GoM.ok_of_triple (stringsSplit_spec s sep) hp
  refine ⟨_, by rw [stringsSplitAfter, ht]; rfl, by rw [he], ?_, ?_⟩
  · rw [size_afterParts, he]
    simp only [Strings.splitSlice]
    split
    · simpa [Slice.size] using hl
    · simp
  · rw [size_afterParts]; exact h1

/-- Go `bytes.SplitAfterN(s, sep, n)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:429–431](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L429-L431) -/
def bytesSplitAfterN (s sep : Slice UInt8) (n : GoInt) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsSplitAfterN (Bytes.str s) (Bytes.str sep) n

/-- Go `bytes.SplitAfter(s, sep)`: `strings` on the bytes. Status: exact under the spec precondition.
[Go 1.24.11, src/bytes/bytes.go:445–447](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L445-L447) -/
def bytesSplitAfter (s sep : Slice UInt8) : GoM (Slice (Slice UInt8)) :=
  Bytes.mapSlice GoString.toSlice <$> stringsSplitAfter (Bytes.str s) (Bytes.str sep)

@[spec] theorem bytesSplitAfterN_spec (s sep : Slice UInt8) (n : GoInt) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ bytesSplitAfterN s sep n
    ⦃ fun r => r = Bytes.mapSlice GoString.toSlice (afterParts (Bytes.str sep) (Strings.splitNSlice (Bytes.str s) (Bytes.str sep) n.toInt)) ∧
        r.size ≤ s.size + 1 ∧ (n.toInt = 0 → r.size = 0) ∧
        (0 < n.toInt → sep.size ≠ 0 → 1 ≤ r.size ∧ (r.size : Int) ≤ n.toInt) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, hl, h0, h1⟩ :=
    GoM.ok_of_triple (stringsSplitAfterN_spec (Bytes.str s) (Bytes.str sep) n) hp
  refine ⟨_, by rw [bytesSplitAfterN, ht]; rfl, ?_⟩
  simp only [Bytes.size_mapSlice]
  exact ⟨by rw [he], hl, h0, h1⟩

@[spec] theorem bytesSplitAfter_spec (s sep : Slice UInt8) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ bytesSplitAfter s sep
    ⦃ fun r => r = Bytes.mapSlice GoString.toSlice (afterParts (Bytes.str sep) (Strings.splitSlice (Bytes.str s) (Bytes.str sep))) ∧
        r.size ≤ s.size + 1 ∧ (sep.size ≠ 0 → 1 ≤ r.size) ⦄ := by
  apply triple_of; intro hp
  obtain ⟨t, ht, he, hl, h1⟩ := GoM.ok_of_triple (stringsSplitAfter_spec (Bytes.str s) (Bytes.str sep)) hp
  refine ⟨_, by rw [bytesSplitAfter, ht]; rfl, ?_⟩
  simp only [Bytes.size_mapSlice]
  exact ⟨by rw [he], hl, h1⟩

/-- Go `bytes.Clone(b)`: a copy. A slice is a value in the model. Status: exact.
[Go 1.24.11, src/bytes/bytes.go:1408–1413](https://github.com/golang/go/blob/go1.24.11/src/bytes/bytes.go#L1408-L1413) -/
def bytesClone (b : Slice UInt8) : GoM (Slice UInt8) := pure b

@[spec] theorem bytesClone_spec (b : Slice UInt8) : ⦃ True ⦄ bytesClone b ⦃ fun r => r = b ⦄ :=
  triple_pure rfl

/-! ## AppendInt, AppendUint, AppendBool -/

theorem formatUint_size (u : UInt64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    1 ≤ (Strconv.formatUint u base).size ∧ (Strconv.formatUint u base).size ≤ 66 := by
  have h := Strconv.formatUint_data u base hb
  have hl := congrArg List.length h
  obtain ⟨hne, -, -, hk⟩ := Strconv.digitsIn_spec base.toInt.toNat u.toNat (by omega)
  have := hk 64 (UInt64.toNat_lt u)
  have := List.length_pos_iff.2 hne
  simp only [Array.length_toList] at hl
  simp only [GoString.size, hl]
  omega

theorem formatInt_size (i : Int64) (base : Int64) (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) :
    1 ≤ (Strconv.formatInt i base).size ∧ (Strconv.formatInt i base).size ≤ 66 := by
  have h := Strconv.formatInt_data i base hb
  have hl := congrArg List.length h
  have h1 := Int64.le_toInt i
  have h2 := Int64.toInt_lt i
  obtain ⟨hne, -, -, hk⟩ := Strconv.digitsIn_spec base.toInt.toNat i.toInt.natAbs (by omega)
  have := hk 64 (by omega)
  have := List.length_pos_iff.2 hne
  simp only [Array.length_toList] at hl
  simp only [GoString.size, hl]
  split <;> (try simp only [List.length_cons]) <;> omega

/-- Go `strconv.AppendUint(dst, u, base)`: `dst`, then `FormatUint(u, base)`. Status: exact under the spec precondition.
[Go 1.24.11, src/strconv/itoa.go:50–56](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L50-L56) -/
def strconvAppendUint (dst : Slice UInt8) (u : UInt64) (base : GoInt) : GoM (Slice UInt8) := do
  let s ← strconvFormatUint u base
  dst.pushAll (GoString.toSlice s)

/-- Go `strconv.AppendInt(dst, i, base)`: `dst`, then `FormatInt(i, base)`. Status: exact under the spec precondition.
[Go 1.24.11, src/strconv/itoa.go:40–46](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L40-L46) -/
def strconvAppendInt (dst : Slice UInt8) (i : Int64) (base : GoInt) : GoM (Slice UInt8) := do
  let s ← strconvFormatInt i base
  dst.pushAll (GoString.toSlice s)

/-- Go `strconv.AppendBool(dst, b)`: `dst`, then "true" or "false". Status: exact under the spec precondition.
[Go 1.24.11, src/strconv/atob.go:30–35](https://github.com/golang/go/blob/go1.24.11/src/strconv/atob.go#L30-L35) -/
def strconvAppendBool (dst : Slice UInt8) (b : Bool) : GoM (Slice UInt8) := do
  let s ← strconvFormatBool b
  dst.pushAll (GoString.toSlice s)

theorem strconvAppendUint_invalid_base (dst : Slice UInt8) (u : UInt64) (base : GoInt)
    (h : ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) :
    strconvAppendUint dst u base = throw (.panic "strconv: illegal AppendInt/FormatInt base") := by
  rw [strconvAppendUint, strconvFormatUint, ite_eq_right h]
  rfl

theorem strconvAppendInt_invalid_base (dst : Slice UInt8) (i : Int64) (base : GoInt)
    (h : ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) :
    strconvAppendInt dst i base = throw (.panic "strconv: illegal AppendInt/FormatInt base") := by
  rw [strconvAppendInt, strconvFormatInt, ite_eq_right h]
  rfl

@[spec] theorem strconvAppendUint_spec (dst : Slice UInt8) (u : UInt64) (base : GoInt) :
    ⦃ (2 ≤ base.toInt ∧ base.toInt ≤ 36) ∧ dst.size + 66 < 2 ^ 63 ⦄ strconvAppendUint dst u base
    ⦃ fun r => r.data.toList = dst.data.toList ++ (Strconv.formatUint u base).data.toList ∧
        dst.size + 1 ≤ r.size ∧ r.size ≤ dst.size + 66 ⦄ := by
  apply triple_of; intro ⟨hb, hd⟩
  have ⟨h1, h2⟩ := formatUint_size u base hb
  obtain ⟨t, ht, he, -⟩ := GoM.ok_of_triple (strconvFormatUint_spec u base) hb
  subst he
  have hs : dst.size + (GoString.toSlice (Strconv.formatUint u base)).size < 2 ^ 63 := by
    rw [Bytes.size_toSlice]; omega
  refine ⟨_, by rw [strconvAppendUint, ht]; exact Slice.pushAll_eq _ _ hs, ?_⟩
  have e : (GoString.toSlice (Strconv.formatUint u base)).data.size = (Strconv.formatUint u base).data.size := rfl
  simp only [GoString.size] at h1 h2
  refine ⟨by simp, ?_, ?_⟩ <;> simp only [Slice.size_eq, Array.size_append, e] <;> omega

@[spec] theorem strconvAppendInt_spec (dst : Slice UInt8) (i : Int64) (base : GoInt) :
    ⦃ (2 ≤ base.toInt ∧ base.toInt ≤ 36) ∧ dst.size + 66 < 2 ^ 63 ⦄ strconvAppendInt dst i base
    ⦃ fun r => r.data.toList = dst.data.toList ++ (Strconv.formatInt i base).data.toList ∧
        dst.size + 1 ≤ r.size ∧ r.size ≤ dst.size + 66 ⦄ := by
  apply triple_of; intro ⟨hb, hd⟩
  have ⟨h1, h2⟩ := formatInt_size i base hb
  obtain ⟨t, ht, he, -⟩ := GoM.ok_of_triple (strconvFormatInt_spec i base) hb
  subst he
  have hs : dst.size + (GoString.toSlice (Strconv.formatInt i base)).size < 2 ^ 63 := by
    rw [Bytes.size_toSlice]; omega
  refine ⟨_, by rw [strconvAppendInt, ht]; exact Slice.pushAll_eq _ _ hs, ?_⟩
  have e : (GoString.toSlice (Strconv.formatInt i base)).data.size = (Strconv.formatInt i base).data.size := rfl
  simp only [GoString.size] at h1 h2
  refine ⟨by simp, ?_, ?_⟩ <;> simp only [Slice.size_eq, Array.size_append, e] <;> omega

theorem formatBool_size (b : Bool) : (Strconv.formatBool b).size = if b then 4 else 5 := by
  cases b <;> rfl

@[spec] theorem strconvAppendBool_spec (dst : Slice UInt8) (b : Bool) :
    ⦃ dst.size + 5 < 2 ^ 63 ⦄ strconvAppendBool dst b
    ⦃ fun r => r.data.toList = dst.data.toList ++ (Strconv.formatBool b).data.toList ∧
        r.size = dst.size + (if b then 4 else 5) ⦄ := by
  apply triple_of; intro hd
  obtain ⟨t, ht, he, -⟩ := GoM.ok_of_triple (strconvFormatBool_spec b) trivial
  subst he
  have h4 := formatBool_size b
  have hs : dst.size + (GoString.toSlice (Strconv.formatBool b)).size < 2 ^ 63 := by
    rw [Bytes.size_toSlice, h4]; split <;> omega
  refine ⟨_, by rw [strconvAppendBool, ht]; exact Slice.pushAll_eq _ _ hs, by simp, ?_⟩
  simp only [Slice.size_eq, Array.size_append]
  rw [← h4]; rfl

end Std

end Go2Lean
