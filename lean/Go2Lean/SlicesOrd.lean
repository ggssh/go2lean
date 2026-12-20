/-
Models of the `slices` and `sort` functions on ordered values (issue #60):
`slices.Max`, `Min`, `IsSorted`, `BinarySearch`, `Compare`, `Compact`,
`Concat` and `Repeat`, and `sort.IntsAreSorted`, `StringsAreSorted`,
`SearchInts` and `SearchStrings`. The element types are those of
`GoOrdered`: the translator rejects a call with a float type argument.

| Go | Model |
|---|---|
| `slices.Max(s)`, `slices.Min(s)` | `Std.slicesMax`, `Std.slicesMin`: Go's loop with `max` or `min`; a panic for an empty slice |
| `slices.IsSorted(s)`, `sort.IntsAreSorted(s)`, `sort.StringsAreSorted(s)` | `Std.slicesIsSorted` |
| `slices.BinarySearch(s, v)` | `Std.slicesBinarySearch`: Go's loop (`bsearch`), also for a slice that is not sorted |
| `sort.SearchInts(a, x)`, `sort.SearchStrings(a, x)` | `Std.sortSearchOrd`: the same loop |
| `slices.Compare(a, b)` | `Std.slicesCompare` |
| `slices.Compact(s)` | `Std.slicesCompact`: an append function on `s`, as `slices.Delete` |
| `slices.Concat(ss...)` | `Std.slicesConcat` |
| `slices.Repeat(s, n)` | `Std.slicesRepeat` |
| `slices.Replace(s, i, j, vs...)` | `Std.slicesReplace`: an append function on `s`, as `slices.Insert` |
| `slices.Grow(s, n)`, `slices.Clip(s)` | `Std.slicesGrow`, `Std.slicesClip`: the model has no capacity, so the same elements |
| `cmp.Less(x, y)` | `Std.cmpLess` |
-/
import Go2Lean.Slices

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

namespace GoOrdered

variable {α : Type} [GoOrdered α]

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [le_iff] at h1
  rcases lt_total a c with h | h | h
  · exact h
  · subst h; exact absurd h2 h1
  · exact absurd (lt_trans _ _ _ h2 h) h1

theorem le_of_not_lt {a b : α} (h : ¬ a < b) : b ≤ a := (le_iff b a).2 h

end GoOrdered

/-- The elements of a slice literal. -/
theorem Slice.ofList_data_size {α : Type} (l : List α) (h : l.length < 2 ^ 63) :
    (Slice.ofList l h).data.size = l.length := by
  simp [Slice.ofList]

theorem Slice.ofList_data_getElem! {α : Type} [Inhabited α] (l : List α) (h : l.length < 2 ^ 63)
    (k : Nat) : (Slice.ofList l h).data[k]! = l[k]! := by
  simp [Slice.ofList]

@[simp, go_simp] theorem Slice.ofList_data_toList {α : Type} (l : List α) (h : l.length < 2 ^ 63) :
    (Slice.ofList l h).data.toList = l := by
  simp [Slice.ofList]

namespace Std

variable {α : Type}

/-! ## Max, Min -/

/-- The larger of two values: Go's `max` on a type that is not a float. -/
def maxOf [GoOrdered α] (a b : α) : α := if a < b then b else a

/-- The smaller of two values: Go's `min` on a type that is not a float. -/
def minOf [GoOrdered α] (a b : α) : α := if b < a then b else a

theorem foldl_maxOf [GoOrdered α] (xs : List α) (x : α) :
    (xs.foldl maxOf x = x ∨ xs.foldl maxOf x ∈ xs) ∧ x ≤ xs.foldl maxOf x ∧
      ∀ y ∈ xs, y ≤ xs.foldl maxOf x := by
  induction xs generalizing x with
  | nil => exact ⟨Or.inl rfl, GoOrdered.le_refl _, by simp⟩
  | cons y ys ih =>
    obtain ⟨h1, h2, h3⟩ := ih (maxOf x y)
    have hx : x ≤ maxOf x y := by
      unfold maxOf; split
      · exact GoOrdered.le_of_lt ‹_›
      · exact GoOrdered.le_refl _
    have hy : y ≤ maxOf x y := by
      unfold maxOf; split
      · exact GoOrdered.le_refl _
      · exact GoOrdered.le_of_not_lt ‹_›
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, GoOrdered.le_trans hx h2, GoOrdered.le_trans hy h2, h3⟩
    rcases h1 with h | h
    · rw [h]; unfold maxOf; split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

theorem foldl_minOf [GoOrdered α] (xs : List α) (x : α) :
    (xs.foldl minOf x = x ∨ xs.foldl minOf x ∈ xs) ∧ xs.foldl minOf x ≤ x ∧
      ∀ y ∈ xs, xs.foldl minOf x ≤ y := by
  induction xs generalizing x with
  | nil => exact ⟨Or.inl rfl, GoOrdered.le_refl _, by simp⟩
  | cons y ys ih =>
    obtain ⟨h1, h2, h3⟩ := ih (minOf x y)
    have hx : minOf x y ≤ x := by
      unfold minOf; split
      · exact GoOrdered.le_of_lt ‹_›
      · exact GoOrdered.le_refl _
    have hy : minOf x y ≤ y := by
      unfold minOf; split
      · exact GoOrdered.le_refl _
      · exact GoOrdered.le_of_not_lt ‹_›
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, GoOrdered.le_trans h2 hx, GoOrdered.le_trans h2 hy, h3⟩
    rcases h1 with h | h
    · rw [h]; unfold minOf; split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

/-- Go `slices.Max(s)`: `m := s[0]`, then `m = max(m, v)` for each next
element. It panics for an empty slice.
[Go 1.24.11 slices.Max](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L95-L104).
Status: exact for GoOrdered elements. -/
def slicesMax [GoOrdered α] (s : Slice α) : GoM α :=
  match s.data.toList with
  | [] => throw (.panic "slices.Max: empty list")
  | x :: xs => pure (xs.foldl maxOf x)

/-- Go `slices.Min(s)`, as `slices.Max` with `min`.
[Go 1.24.11 slices.Min](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L65-L74).
Status: exact for GoOrdered elements. -/
def slicesMin [GoOrdered α] (s : Slice α) : GoM α :=
  match s.data.toList with
  | [] => throw (.panic "slices.Min: empty list")
  | x :: xs => pure (xs.foldl minOf x)

@[go_simp] theorem slicesMax_empty [GoOrdered α] (s : Slice α) (h : s.size = 0) :
    slicesMax s = .error (.panic "slices.Max: empty list") := by
  have hn : s.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.size] using h)
  rw [slicesMax, hn]
  rfl

@[go_simp] theorem slicesMin_empty [GoOrdered α] (s : Slice α) (h : s.size = 0) :
    slicesMin s = .error (.panic "slices.Min: empty list") := by
  have hn : s.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.size] using h)
  rw [slicesMin, hn]
  rfl

theorem at_mem [Inhabited α] (s : Slice α) (i : Int) (h : 0 ≤ i ∧ i < s.size) :
    s.at! i.toNat ∈ s.data.toList := (mem_iff_at s _).2 ⟨i, h, rfl⟩

@[spec] theorem slicesMax_spec [GoOrdered α] [Inhabited α] (s : Slice α) :
    ⦃ s.size ≠ 0 ⦄ slicesMax s
    ⦃ fun r => (∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = r) ∧
        ∀ i : Int, 0 ≤ i ∧ i < s.size → s.at! i.toNat ≤ r ⦄ := by
  refine triple_of fun hne => ?_
  have hm := fun v => mem_iff_at s v
  unfold slicesMax
  split
  · rename_i h
    exact absurd (by simpa [Slice.size] using congrArg List.length h) hne
  · rename_i x xs h
    obtain ⟨h1, h2, h3⟩ := foldl_maxOf xs x
    refine ⟨_, rfl, (hm _).1 ?_, fun i hi => ?_⟩
    · rw [h]; rcases h1 with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ e
    · have := at_mem s i hi
      rw [h, List.mem_cons] at this
      rcases this with e | e
      · rw [e]; exact h2
      · exact h3 _ e

@[spec] theorem slicesMin_spec [GoOrdered α] [Inhabited α] (s : Slice α) :
    ⦃ s.size ≠ 0 ⦄ slicesMin s
    ⦃ fun r => (∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = r) ∧
        ∀ i : Int, 0 ≤ i ∧ i < s.size → r ≤ s.at! i.toNat ⦄ := by
  refine triple_of fun hne => ?_
  have hm := fun v => mem_iff_at s v
  unfold slicesMin
  split
  · rename_i h
    exact absurd (by simpa [Slice.size] using congrArg List.length h) hne
  · rename_i x xs h
    obtain ⟨h1, h2, h3⟩ := foldl_minOf xs x
    refine ⟨_, rfl, (hm _).1 ?_, fun i hi => ?_⟩
    · rw [h]; rcases h1 with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ e
    · have := at_mem s i hi
      rw [h, List.mem_cons] at this
      rcases this with e | e
      · rw [e]; exact h2
      · exact h3 _ e

/-! ## IsSorted -/

/-- The slice is in increasing order: the form of the post of `slicesSort`. -/
abbrev Sorted [GoOrdered α] [Inhabited α] (s : Slice α) : Prop :=
  ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < s.size → s.at! p.toNat ≤ s.at! q.toNat

/-- Go `slices.IsSorted(s)`, `sort.IntsAreSorted(s)` and
`sort.StringsAreSorted(s)`. Go compares each element with the one before
it; with a total order that is the same as each pair in order.
[Go 1.24.11 slices.IsSorted](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L42-L49).
Status: exact for GoOrdered elements, including the
[sort wrappers](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L184-L195). -/
def slicesIsSorted [GoOrdered α] (s : Slice α) : GoM Bool :=
  pure (decide (s.data.toList.Pairwise (fun a b => a ≤ b)))

theorem pairwise_iff_sorted [GoOrdered α] [Inhabited α] (s : Slice α) :
    s.data.toList.Pairwise (fun a b => a ≤ b) ↔ Sorted s := by
  have hsz : s.size = s.data.size := rfl
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h p q ⟨⟨h0, hpq⟩, hq⟩
    have hp' : p.toNat < s.data.size := by omega
    have hq' : q.toNat < s.data.size := by omega
    rw [at!_lt _ _ hp', at!_lt _ _ hq']
    by_cases e : p.toNat = q.toNat
    · simp only [e]; exact GoOrdered.le_refl _
    · have := h p.toNat q.toNat (by simpa using hp') (by simpa using hq') (by omega)
      simpa using this
  · intro h i j hi hj hij
    simp only [Array.length_toList] at hi hj
    have := h i j ⟨⟨by omega, by omega⟩, by omega⟩
    simp only [Int.toNat_natCast, at!_lt _ _ hi, at!_lt _ _ hj] at this
    simpa using this

@[spec] theorem slicesIsSorted_spec [GoOrdered α] [Inhabited α] (s : Slice α) :
    ⦃ True ⦄ slicesIsSorted s ⦃ fun r => r = true ↔ Sorted s ⦄ :=
  triple_pure (by simp only [decide_eq_true_eq]; exact pairwise_iff_sorted s)

/-! ## Compare -/

/-- Go `slices.Compare` on lists: the first pair that differs, or the
lengths. -/
def compareList [GoOrdered α] : List α → List α → GoInt
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys => if compare x y = 0 then compareList xs ys else compare x y

theorem compareList_spec [GoOrdered α] (a b : List α) :
    (-1 ≤ (compareList a b).toInt ∧ (compareList a b).toInt ≤ 1) ∧ ((compareList a b).toInt = 0 ↔ a = b) := by
  induction a generalizing b with
  | nil => cases b <;> first | (simp [compareList]; done) | (simp [compareList]; decide)
  | cons x xs ih =>
    cases b with
    | nil => first | (simp [compareList]; done) | (simp [compareList]; decide)
    | cons y ys =>
      have hc := compare_spec x y
      simp only [compareList]
      split
      · rename_i h
        have hxy : x = y := hc.2.2.1.1 (by rw [h]; rfl)
        obtain ⟨h1, h2⟩ := ih ys
        refine ⟨h1, ?_⟩
        rw [h2, hxy]; simp
      · rename_i h
        have hne : x ≠ y := fun e => h (by
          have := hc.2.2.1.2 e
          exact Int64.toInt_inj.1 (by rw [this]; rfl))
        refine ⟨hc.1, ⟨fun e => absurd (hc.2.2.1.1 e) hne, fun e => ?_⟩⟩
        simp only [List.cons.injEq] at e
        exact absurd e.1 hne

/-- Discard the shared prefix. If one remaining list is empty, the
length comparison in compareList determines the result. -/
@[go_simp] theorem compareList_prefix [GoOrdered α] (pre xs ys : List α) :
    compareList (pre ++ xs) (pre ++ ys) = compareList xs ys := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [compareList, compare, GoOrdered.lt_irrefl, ih]

/-- When the first difference is at x and y, the tails have no effect. -/
theorem compareList_first_diff [GoOrdered α] (pre xs ys : List α) (x y : α) (h : x ≠ y) :
    compareList (pre ++ x :: xs) (pre ++ y :: ys) = compare x y := by
  rw [compareList_prefix, compareList]
  have hn : compare x y ≠ 0 := fun e => h ((compare_spec x y).2.2.1.mp (by rw [e]; rfl))
  simp [hn]

/-- Go `slices.Compare(a, b)`.
[Go 1.24.11 slices.Compare](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L57-L75).
Status: exact for GoOrdered elements. -/
def slicesCompare [GoOrdered α] (a b : Slice α) : GoM GoInt := pure (compareList a.data.toList b.data.toList)

@[spec] theorem slicesCompare_spec [GoOrdered α] (a b : Slice α) :
    ⦃ True ⦄ slicesCompare a b
    ⦃ fun r => r = compareList a.data.toList b.data.toList ∧
      (-1 ≤ r.toInt ∧ r.toInt ≤ 1) ∧ (r.toInt = 0 ↔ a.data = b.data) ⦄ := by
  have ⟨h1, h2⟩ := compareList_spec a.data.toList b.data.toList
  refine triple_pure ⟨rfl, h1, ?_⟩
  rw [h2]
  exact ⟨fun h => Array.ext' h, fun h => by rw [h]⟩

/-! ## Concat, Repeat -/

/-- Go `slices.Concat(ss...)`: the elements of each slice in order, in new
memory. It panics if the length is more than the largest `int`.
[Go 1.24.11 slices.Concat](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L479-L495).
Status: exact for contents in the slice value model. -/
def slicesConcat (ss : Slice (Slice α)) : GoM (Slice α) :=
  let l := (ss.data.toList.map (fun s => s.data.toList)).flatten
  if h : l.length < 2 ^ 63 then pure ⟨l.toArray, by simpa using h⟩
  else throw (.panic "len out of range")

theorem length_concat (ss : Slice (Slice α)) :
    ((ss.data.toList.map (fun s => s.data.toList)).flatten).length = (ss.data.toList.map (fun s => s.size)).sum := by
  simp only [List.length_flatten, List.map_map]; rfl

@[spec] theorem slicesConcat_spec (ss : Slice (Slice α)) :
    ⦃ (ss.data.toList.map (fun s => s.size)).sum < 2 ^ 63 ⦄ slicesConcat ss
    ⦃ fun r => r.data.toList = (ss.data.toList.map (fun s => s.data.toList)).flatten ∧
        r.size = (ss.data.toList.map (fun s => s.size)).sum ⦄ := by
  refine triple_of fun h => ?_
  rw [← length_concat] at h
  simp only [slicesConcat, h, ↓reduceDIte]
  refine ⟨_, rfl, by simp, ?_⟩
  simp only [Slice.size_eq, List.size_toArray, List.length_flatten, List.map_map]
  rfl

theorem length_flatten_replicate (l : List α) (n : Nat) :
    ((List.replicate n l).flatten).length = l.length * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm]

theorem flatten_replicate_get? (l : List α) (n k : Nat) (hk : k < l.length * n) :
    ((List.replicate n l).flatten)[k]? = l[k % l.length]? := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.getElem?_append]
    split
    · rw [Nat.mod_eq_of_lt ‹_›]
    · rw [ih _ (by rw [Nat.mul_succ] at hk; omega), ← Nat.mod_eq_sub_mod (by omega)]

/-- Go `slices.Repeat(s, count)`: `count` copies of `s`, in new memory. It
panics if `count` is negative or the length is more than the largest
`int`.
[Go 1.24.11 slices.Repeat](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L502-L519).
Status: exact for contents in the slice value model. -/
def slicesRepeat (s : Slice α) (count : GoInt) : GoM (Slice α) :=
  if count.toInt < 0 then throw (.panic "cannot be negative")
  else if h : s.size * count.toInt.toNat < 2 ^ 63 then
    pure ⟨((List.replicate count.toInt.toNat s.data.toList).flatten).toArray, by
      rw [List.size_toArray, length_flatten_replicate]; simpa [Slice.size] using h⟩
  else throw (.panic "the result of (len(x) * count) overflows")

@[go_simp] theorem slicesRepeat_negative (s : Slice α) (count : GoInt) (h : count.toInt < 0) :
    slicesRepeat s count = .error (.panic "cannot be negative") := by
  simp only [slicesRepeat, h, ite_true]
  rfl

theorem slicesRepeat_overflow (s : Slice α) (count : GoInt)
    (h : 2 ^ 63 ≤ s.size * count.toInt.toNat) :
    slicesRepeat s count = .error (.panic "the result of (len(x) * count) overflows") := by
  have hn : ¬ count.toInt < 0 := by
    intro hc
    rw [Int.toNat_of_nonpos (by omega), Nat.mul_zero] at h
    omega
  simp only [slicesRepeat, hn, ite_false, Nat.not_lt.mpr h, dite_false]
  rfl

@[spec] theorem slicesRepeat_spec [Inhabited α] (s : Slice α) (count : GoInt) :
    ⦃ 0 ≤ count.toInt ∧ s.size * count.toInt.toNat < 2 ^ 63 ⦄ slicesRepeat s count
    ⦃ fun r => r.size = s.size * count.toInt.toNat ∧ ∀ k : Nat, k < r.size → r.at! k = s.at! (k % s.size) ⦄ := by
  refine triple_of fun ⟨h0, h⟩ => ?_
  have hn : ¬ count.toInt < 0 := by omega
  unfold slicesRepeat
  rw [if_neg hn, dif_pos h]
  refine ⟨_, rfl, ?_, fun k hk => ?_⟩
  · show (List.replicate _ s.data.toList).flatten.toArray.size = _
    rw [List.size_toArray, length_flatten_replicate, Array.length_toList]
  · have hk' : k < s.data.toList.length * count.toInt.toNat := by
      have hk2 : k < ((List.replicate count.toInt.toNat s.data.toList).flatten).toArray.size := hk
      rw [List.size_toArray, length_flatten_replicate] at hk2
      exact hk2
    show ((List.replicate _ s.data.toList).flatten.toArray)[k]!  = s.data[k % s.size]!
    simp only [getElem!_arr, flatten_replicate_get? _ _ _ hk', Array.length_toList]

/-! ## Compact -/

/-- Go `slices.Compact` on a list: the first element of each run of equal
elements. -/
def compactList [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then compactList (y :: rest) else x :: compactList (y :: rest)

theorem compactList_spec [DecidableEq α] (l : List α) :
    (compactList l).length ≤ l.length ∧ (∀ v, v ∈ compactList l ↔ v ∈ l) ∧
      (l ≠ [] → compactList l ≠ []) := by
  induction l with
  | nil => simp [compactList]
  | cons x rest ih =>
    cases rest with
    | nil => simp [compactList]
    | cons y ys =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [compactList]
      split
      · rename_i e
        subst e
        refine ⟨by simp at h1 ⊢; omega, fun v => ?_, fun _ => h3 (by simp)⟩
        rw [h2]; simp only [List.mem_cons]; constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact h
      · refine ⟨by simp at h1 ⊢; omega, fun v => ?_, fun _ => by simp⟩
        have := h2 v
        simp only [List.mem_cons] at this ⊢
        rw [this]

/-- Go `slices.Compact(s)`: the first element of each run of equal
elements. Go writes the result into `s` and gives `s[:k]`, so the
translator treats it as `slices.Delete`: the result replaces `s`.
[Go 1.24.11 slices.Compact](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L363-L382).
Status: exact under the slice alias checks and supported equality. -/
def slicesCompact [DecidableEq α] (s : Slice α) : GoM (Slice α) :=
  pure ⟨(compactList s.data.toList).toArray, by
    have := (compactList_spec s.data.toList).1
    have := s.size_lt
    simp only [List.size_toArray, Array.length_toList, Slice.size_eq] at *; omega⟩

@[spec] theorem slicesCompact_spec [DecidableEq α] (s : Slice α) :
    ⦃ True ⦄ slicesCompact s
    ⦃ fun r => r.data.toList = compactList s.data.toList ∧ r.size ≤ s.size ∧
        (∀ v, v ∈ r.data.toList ↔ v ∈ s.data.toList) ∧ (s.size ≠ 0 → r.size ≠ 0) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := compactList_spec s.data.toList
  refine triple_pure ⟨by simp, ?_, by simpa using h2, fun hs => ?_⟩
  · simpa [Slice.size_eq] using h1
  · have hne : s.data.toList ≠ [] := by
      intro e; apply hs; simpa [Slice.size_eq] using congrArg List.length e
    have := h3 hne
    simpa [Slice.size_eq, List.length_eq_zero_iff] using this

/-! ## BinarySearch, SearchInts, SearchStrings -/

/-- Go's binary search loop of `slices.BinarySearch` and `sort.Search`:
`h := (i + j) / 2`; if `s[h] < v` then `i = h + 1`, else `j = h`. -/
def bsearch [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) (i j : Nat) : Nat :=
  if i < j then
    if s.at! ((i + j) / 2) < v then bsearch s v ((i + j) / 2 + 1) j else bsearch s v i ((i + j) / 2)
  else i
termination_by j - i

theorem bsearch_bounds [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) (i j : Nat) (h : i ≤ j) :
    i ≤ bsearch s v i j ∧ bsearch s v i j ≤ j := by
  induction i, j using bsearch.induct s v with
  | case1 i j hij hlt ih =>
    rw [bsearch, if_pos hij, if_pos hlt]; have := ih (by omega); omega
  | case2 i j hij hlt ih =>
    rw [bsearch, if_pos hij, if_neg hlt]; have := ih (by omega); omega
  | case3 i j hij => rw [bsearch, if_neg hij]; omega

theorem bsearch_sorted [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) (hs : Sorted s) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ s.size)
    (hlo : ∀ k, k < i → s.at! k < v) (hhi : ∀ k, j ≤ k → k < s.size → v ≤ s.at! k) :
    (∀ k, k < bsearch s v i j → s.at! k < v) ∧ (∀ k, bsearch s v i j ≤ k → k < s.size → v ≤ s.at! k) := by
  induction i, j using bsearch.induct s v with
  | case1 i j hlt hm ih =>
    rw [bsearch, if_pos hlt, if_pos hm]
    refine ih (by omega) hj (fun k hk => ?_) hhi
    by_cases e : k = (i + j) / 2
    · rw [e]; exact hm
    · have := hs k ((i + j) / 2) ⟨⟨by omega, by omega⟩, by omega⟩
      simp only [Int.toNat_natCast] at this
      exact GoOrdered.lt_of_le_of_lt this hm
  | case2 i j hlt hm ih =>
    rw [bsearch, if_pos hlt, if_neg hm]
    refine ih (by omega) (by omega) hlo (fun k hk hk' => ?_)
    have := hs ((i + j) / 2) k ⟨⟨by omega, by omega⟩, by omega⟩
    simp only [Int.toNat_natCast] at this
    exact GoOrdered.le_trans (GoOrdered.le_of_not_lt hm) this
  | case3 i j hij' => rw [bsearch, if_neg hij']; exact ⟨hlo, fun k hk hk' => hhi k (by omega) hk'⟩

/-- The facts of the index that `bsearch` gives on the whole slice. -/
theorem bsearch_spec [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) :
    let i := bsearch s v 0 s.data.size
    i ≤ s.size ∧ (Sorted s → (∀ k, k < i → s.at! k < v) ∧ (∀ k, i ≤ k → k < s.size → v ≤ s.at! k)) := by
  intro i
  refine ⟨(bsearch_bounds s v 0 _ (Nat.zero_le _)).2, fun hs => ?_⟩
  exact bsearch_sorted s v hs 0 _ (Nat.zero_le _) (Nat.le_refl _) (fun k hk => absurd hk (Nat.not_lt_zero _))
    (fun k hk hk' => absurd hk' (by simp only [Slice.size] at *; omega))

/-- Go `slices.BinarySearch(s, v)`: the index of the loop, and whether the
element there is `v`.
[Go 1.24.11 slices.BinarySearch](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L126-L143).
Status: exact for GoOrdered elements. -/
def slicesBinarySearch [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) : GoM (GoInt × Bool) :=
  let i := bsearch s v 0 s.data.size
  pure (Int64.ofNat i, decide (i < s.data.size) && !decide (s.at! i < v) && !decide (v < s.at! i))

/-- Go `sort.SearchInts(a, x)` and `sort.SearchStrings(a, x)`: the loop of
`sort.Search` with `a[i] >= x`, which is the loop of `BinarySearch`.
[Go 1.24.11 sort.SearchInts and SearchStrings](https://github.com/golang/go/blob/go1.24.11/src/sort/search.go#L123-L141).
Status: exact for integers and byte strings. -/
def sortSearchOrd [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) : GoM GoInt :=
  pure (Int64.ofNat (bsearch s v 0 s.data.size))

/-- The two Go loops return the same index even before assuming sortedness. -/
theorem slicesBinarySearch_index [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) :
    Prod.fst <$> slicesBinarySearch s v = sortSearchOrd s v := rfl

theorem eq_iff_not_lt [GoOrdered α] (a b : α) : (¬ a < b ∧ ¬ b < a) ↔ a = b := by
  constructor
  · intro ⟨h1, h2⟩
    rcases GoOrdered.lt_total a b with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  · rintro rfl; exact ⟨GoOrdered.lt_irrefl a, GoOrdered.lt_irrefl a⟩

@[spec] theorem sortSearchOrd_spec [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) :
    ⦃ True ⦄ sortSearchOrd s v
    ⦃ fun r => (0 ≤ r.toInt ∧ r.toInt ≤ (s.size : Int)) ∧
        (Sorted s → (∀ k : Int, 0 ≤ k ∧ k < r.toInt → s.at! k.toNat < v) ∧
          (∀ k : Int, r.toInt ≤ k ∧ k < (s.size : Int) → v ≤ s.at! k.toNat)) ⦄ := by
  obtain ⟨h1, h2⟩ := bsearch_spec s v
  have hsz := s.size_lt
  have he : (Int64.ofNat (bsearch s v 0 s.data.size)).toInt = bsearch s v 0 s.data.size :=
    toInt_ofNat_lt _ (by simp only [Slice.size] at *; omega)
  refine triple_pure ⟨by rw [he]; omega, fun hs => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hs
  rw [he]
  exact ⟨fun k hk => h3 _ (by omega), fun k hk => h4 _ (by omega) (by omega)⟩

@[spec] theorem slicesBinarySearch_spec [GoOrdered α] [Inhabited α] (s : Slice α) (v : α) :
    ⦃ True ⦄ slicesBinarySearch s v
    ⦃ fun r => (0 ≤ r.1.toInt ∧ r.1.toInt ≤ (s.size : Int)) ∧
        (r.2 = true ↔ r.1.toInt < (s.size : Int) ∧ s.at! r.1.toInt.toNat = v) ∧
        (Sorted s → (∀ k : Int, 0 ≤ k ∧ k < r.1.toInt → s.at! k.toNat < v) ∧
          (∀ k : Int, r.1.toInt ≤ k ∧ k < (s.size : Int) → v ≤ s.at! k.toNat)) ⦄ := by
  obtain ⟨h1, h2⟩ := bsearch_spec s v
  have hsz := s.size_lt
  have he : (Int64.ofNat (bsearch s v 0 s.data.size)).toInt = bsearch s v 0 s.data.size :=
    toInt_ofNat_lt _ (by simp only [Slice.size] at *; omega)
  refine triple_pure ⟨by rw [he]; omega, ?_, fun hs => ?_⟩
  · rw [he, Int.toNat_natCast, ← eq_iff_not_lt (s.at! _) v]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_eq, Slice.size]
    constructor
    · rintro ⟨⟨h, a⟩, b⟩; exact ⟨by omega, a, b⟩
    · rintro ⟨h, a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
  · obtain ⟨h3, h4⟩ := h2 hs
    rw [he]
    exact ⟨fun k hk => h3 _ (by omega), fun k hk => h4 _ (by omega) (by omega)⟩

/-! ## Replace, Clip, Grow, cmp.Less -/

/-- Go `slices.Replace(s, i, j, vs...)`: `s[:i]`, then `vs`, then `s[j:]`. It
panics unless `0 <= i <= j <= len(s)`. Go writes the result into `s` when it
fits, so the translator treats it as `slices.Insert`: the result replaces
`s`.
[Go 1.24.11 slices.Replace](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L256-L310).
Status: exact for representable results under the slice alias checks. -/
def slicesReplace (s : Slice α) (i j : GoInt) (vs : Slice α) : GoM (Slice α) := do
  let d ← slicesDelete s i j
  slicesInsert d i vs

theorem slicesReplace_invalid (s : Slice α) (i j : GoInt) (vs : Slice α)
    (h : ¬ (0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.size)) :
    slicesReplace s i j vs = .error (.panic "slice bounds out of range") := by
  simp only [slicesReplace, slicesDelete, h, dite_false]
  rfl

@[spec] theorem slicesReplace_spec [Inhabited α] (s : Slice α) (i j : GoInt) (vs : Slice α) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.size) ∧
        s.size - (j.toInt - i.toInt) + vs.size < 2 ^ 63 ⦄ slicesReplace s i j vs
    ⦃ fun r => (r.size : Int) = s.size - (j.toInt - i.toInt) + vs.size ∧
        ∀ k : Nat, r.at! k = if k < i.toInt.toNat then s.at! k
          else if k < i.toInt.toNat + vs.size then vs.at! (k - i.toInt.toNat)
          else s.at! (k - vs.size + (j.toInt - i.toInt).toNat) ⦄ := by
  refine triple_of fun ⟨h1, h2⟩ => ?_
  obtain ⟨d, hd, hd1, hd2⟩ := GoM.ok_of_triple (slicesDelete_spec s i j) h1
  obtain ⟨r, hr, hr1, hr2⟩ := GoM.ok_of_triple (slicesInsert_spec d i vs) ⟨⟨h1.1, by omega⟩, by omega⟩
  refine ⟨r, by simp only [slicesReplace, hd, hr, bind, Except.bind]; rfl, by omega, fun k => ?_⟩
  rw [hr2 k]
  by_cases hk : k < i.toInt.toNat
  · simp only [hk, ↓reduceIte, hd2]
  · simp only [hk, ↓reduceIte]
    by_cases hk2 : k < i.toInt.toNat + vs.size
    · simp only [hk2, ↓reduceIte]
    · simp only [hk2, ↓reduceIte, hd2]
      have : ¬ (k - vs.size < i.toInt.toNat) := by omega
      simp only [this, ↓reduceIte]

/-- Go `slices.Clip(s)`: `s[:len(s):len(s)]`. The model has no capacity, so
it is `s`; the result shares the memory of `s`.
[Go 1.24.11 slices.Clip](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L424-L426).
Status: assumption. Only contents are observed, excluding capacity, nil identity and sharing. -/
def slicesClip (s : Slice α) : GoM (Slice α) := pure s

@[spec] theorem slicesClip_spec (s : Slice α) : ⦃ True ⦄ slicesClip s ⦃ fun r => r = s ⦄ :=
  triple_pure rfl

/-- Go `slices.Grow(s, n)`: `s` with room for `n` more elements. The model
has no capacity, so it is `s`. It panics if `n` is negative, and if the
length would be more than the largest `int` (Go runs out of memory first).
Go gives new memory or the memory of `s`, so the translator treats it as
`slices.Insert`: the result replaces `s`.
[Go 1.24.11 slices.Grow](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L412-L421).
Status: assumption. Only contents are observed, excluding capacity, nil identity and sharing. -/
def slicesGrow (s : Slice α) (n : GoInt) : GoM (Slice α) :=
  if n.toInt < 0 then throw (.panic "cannot be negative")
  else if s.size + n.toInt < 2 ^ 63 then pure s
  else throw (.panic "growslice: len out of range")

@[go_simp] theorem slicesGrow_negative (s : Slice α) (n : GoInt) (h : n.toInt < 0) :
    slicesGrow s n = .error (.panic "cannot be negative") := by
  simp only [slicesGrow, h, ite_true]
  rfl

@[spec] theorem slicesGrow_spec (s : Slice α) (n : GoInt) :
    ⦃ 0 ≤ n.toInt ∧ s.size + n.toInt < 2 ^ 63 ⦄ slicesGrow s n ⦃ fun r => r = s ⦄ := by
  refine triple_of fun ⟨h1, h2⟩ => ⟨s, ?_, rfl⟩
  simp only [slicesGrow, show ¬ n.toInt < 0 by omega, h2, ↓reduceIte]; try rfl

/-- Go `cmp.Less(x, y)` on a type that is not a float.
[Go 1.24.11 cmp.Less](https://github.com/golang/go/blob/go1.24.11/src/cmp/cmp.go#L28-L31).
Status: exact for GoOrdered elements. -/
def cmpLess [GoOrdered α] (x y : α) : GoM Bool := pure (decide (x < y))

@[simp, go_simp] theorem cmpLess_eq [GoOrdered α] (x y : α) : cmpLess x y = pure (decide (x < y)) := rfl

@[spec] theorem cmpLess_spec [GoOrdered α] (x y : α) :
    ⦃ True ⦄ cmpLess x y ⦃ fun r => r = true ↔ x < y ⦄ :=
  triple_pure (by simp)

end Std

end Go2Lean
