/-
Models of the Go `sort`, `slices`, `maps` and `cmp` functions that take no
function value (issue #42).

Status: exact on owned values under docs/trust.md's length limits.
Equality must agree with Go, and default must represent the Go zero value.
These conditions exclude pointer identity comparisons on value-model
pointers (#517/#518). A Go clone is shallow. Mutating a shared referent
through a clone can be observed in the original (#519/#520), so a clone
is exact here only when such sharing is unobservable. The translator
must enforce both restrictions. The difference tests cover translated
examples/collections and generated cases in internal/diff/slices_value_test.go.

| Go | Model |
|---|---|
| `sort.Strings(a)`, `slices.Sort(a)` | `Std.slicesSort` (in-out) |
| `slices.Contains(s, v)` | `Std.slicesContains` |
| `slices.Index(s, v)` | `Std.slicesIndex` |
| `slices.Equal(a, b)` | `Std.slicesEqual` |
| `slices.Clone(s)` | `Std.slicesClone` |
| `slices.Reverse(s)` | `Std.slicesReverse` (in-out) |
| `slices.Insert(s, i, vs...)` | `Std.slicesInsert` |
| `slices.Delete(s, i, j)` | `Std.slicesDelete` |
| `maps.Clone(m)` | `Std.mapsClone` |
| `maps.Copy(dst, src)` | `Std.mapsCopy` (in-out) |
| `cmp.Compare(x, y)` | `Std.cmpCompare` |
| `cmp.Or(vs...)` | `Std.cmpOr` |

A slice and a map are values in the model. So `slices.Clone` and
`maps.Clone` give the same value, and a function that writes its argument
(`Sort`, `Reverse`, `maps.Copy`) gives the new value, which the caller takes
back. `slices.Insert` and `slices.Delete` give a new slice; the translator
applies its append ownership rules, so the old slice must no longer be
observable through another name. Go 1.22 and later write zero values to the
elements after the new length in `slices.Delete`. The model requires that
these writes cannot be observed through any alias.

`GoOrdered` is Go's `cmp.Ordered` for the types that the model has: the
integer types and `string`. Its `<` is a strict total order.
-/
import Go2Lean.Map
import Go2Lean.Str

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

/-- The types of Go's `cmp.Ordered` that the model has: `<` is a strict total
order, and `a ≤ b` is `¬ b < a`. Floats have no such instance here. -/
class GoOrdered (α : Type) extends LT α, LE α where
  decLt : DecidableRel (fun a b : α => a < b)
  lt_irrefl : ∀ a : α, ¬ a < a
  lt_trans : ∀ a b c : α, a < b → b < c → a < c
  lt_total : ∀ a b : α, a < b ∨ a = b ∨ b < a
  le_iff : ∀ a b : α, a ≤ b ↔ ¬ b < a

instance GoOrdered.instDecLt {α : Type} [h : GoOrdered α] : DecidableRel (fun a b : α => a < b) := h.decLt

namespace GoOrdered

variable {α : Type} [GoOrdered α]

instance decLe : DecidableRel (fun a b : α => a ≤ b) := fun a b =>
  decidable_of_iff _ (le_iff a b).symm

theorem le_refl (a : α) : a ≤ a := (le_iff a a).2 (lt_irrefl a)

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  (le_iff a b).2 fun h' => lt_irrefl a (lt_trans _ _ _ h h')

theorem le_trans {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_iff] at *
  intro hca
  rcases lt_total a b with h | h | h
  · exact h2 (lt_trans _ _ _ hca h)
  · subst h; exact h2 hca
  · exact h1 h

theorem le_total (a b : α) : a ≤ b ∨ b ≤ a := by
  rw [le_iff, le_iff]
  rcases lt_total a b with h | h | h
  · exact Or.inl fun h' => lt_irrefl a (lt_trans _ _ _ h h')
  · subst h; exact Or.inl (lt_irrefl a)
  · exact Or.inr fun h' => lt_irrefl a (lt_trans _ _ _ h' h)

theorem le_antisymm {a b : α} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rw [le_iff] at h1 h2
  rcases lt_total a b with h | h | h
  · exact absurd h h2
  · exact h
  · exact absurd h h1

theorem not_lt_iff_le (a b : α) : ¬ a < b ↔ b ≤ a := (le_iff b a).symm

end GoOrdered

section Instances

/-- The ordered types of the model, with the order of Go. -/
macro "go_ordered_int" t:ident : command => `(
  instance : GoOrdered $t where
    toLT := inferInstance
    toLE := inferInstance
    decLt := inferInstance
    lt_irrefl a := by simp [($(Lean.mkIdent (t.getId ++ `lt_iff_toInt_lt)))]
    lt_trans a b c := by simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toInt_lt)))]; omega
    lt_total a b := by
      simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toInt_lt))),
        ← ($(Lean.mkIdent (t.getId ++ `toInt_inj)))]; omega
    le_iff a b := by
      simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toInt_lt))),
        ($(Lean.mkIdent (t.getId ++ `le_iff_toInt_le)))]; omega)

macro "go_ordered_uint" t:ident : command => `(
  instance : GoOrdered $t where
    toLT := inferInstance
    toLE := inferInstance
    decLt := inferInstance
    lt_irrefl a := by simp [($(Lean.mkIdent (t.getId ++ `lt_iff_toNat_lt)))]
    lt_trans a b c := by simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toNat_lt)))]; omega
    lt_total a b := by
      simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toNat_lt))),
        ← ($(Lean.mkIdent (t.getId ++ `toNat_inj)))]; omega
    le_iff a b := by
      simp only [($(Lean.mkIdent (t.getId ++ `lt_iff_toNat_lt))),
        ($(Lean.mkIdent (t.getId ++ `le_iff_toNat_le)))]; omega)

go_ordered_int Int8
go_ordered_int Int16
go_ordered_int Int32
go_ordered_int Int64
go_ordered_uint UInt8
go_ordered_uint UInt16
go_ordered_uint UInt32
go_ordered_uint UInt64

theorem GoString.eq_of_data {a b : GoString} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  simp only [Array.toList_inj] at h
  subst h; rfl

instance : GoOrdered GoString where
  toLT := inferInstance
  toLE := inferInstance
  decLt := inferInstance
  lt_irrefl a := List.lt_irrefl (α := UInt8) a.data.toList
  lt_trans a b c := List.lt_trans (α := UInt8)
  lt_total a b := by
    rcases Std.lt_trichotomy a.data.toList b.data.toList with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (GoString.eq_of_data h))
    · exact Or.inr (Or.inr h)
  le_iff a b := Iff.rfl

end Instances

namespace Std

variable {α : Type}

theorem triple_pure {β : Type} {x : β} {Q : β → Prop} (h : Q x) : ⦃ True ⦄ (pure x : GoM β) ⦃ Q ⦄ := by
  vcgen
  exact h

/-- A triple for a program that returns a value with no panic. -/
theorem triple_of {β : Type} {P : Prop} {x : GoM β} {Q : β → Prop}
    (h : P → ∃ v, x = pure v ∧ Q v) : ⦃ P ⦄ x ⦃ Q ⦄ := by
  cases x with
  | ok v =>
    show ⦃ P ⦄ (pure v : GoM β) ⦃ Q ⦄
    vcgen
    rename_i hp
    obtain ⟨w, hw, hq⟩ := h hp
    cases hw
    exact hq
  | error e =>
    show ⦃ P ⦄ (throw e : GoM β) ⦃ Q ⦄
    vcgen
    rename_i hp
    obtain ⟨w, hw, hq⟩ := h hp
    cases hw

/-- Element `k` of a slice, from its list. -/
theorem at!_get? [Inhabited α] (s : Slice α) (k : Nat) :
    s.at! k = (s.data.toList[k]?).getD default := by
  simp [Slice.at!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

theorem getElem!_arr [Inhabited α] (a : Array α) (k : Nat) :
    a[k]! = (a.toList[k]?).getD default := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

theorem at!_lt [Inhabited α] (s : Slice α) (k : Nat) (h : k < s.data.size) :
    s.at! k = s.data[k] := by
  simp [Slice.at!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

/-! ## Sort -/

/-- The order of `slices.Sort`: `a ≤ b`. -/
def goLe [GoOrdered α] (a b : α) : Bool := decide (a ≤ b)

theorem goLe_pairwise [GoOrdered α] (l : List α) :
    (l.mergeSort goLe).Pairwise (fun x y => goLe x y = true) :=
  List.pairwise_mergeSort
    (fun x y z hxy hyz => by
      simp only [goLe, decide_eq_true_eq] at *; exact GoOrdered.le_trans hxy hyz)
    (fun x y => by
      simp only [goLe, Bool.or_eq_true, decide_eq_true_eq]; exact GoOrdered.le_total x y) _

/-- [Go 1.24.11, slices/sort.go:16–19](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L16-L19),
[Go 1.24.11, sort/sort.go:179](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L179),
[Go 1.24.11, slices/iter.go:63–67](https://github.com/golang/go/blob/go1.24.11/src/slices/iter.go#L63-L67) (Sorted of Values).
Go `slices.Sort(a)` and `sort.Strings(a)`: sorts `a` in increasing
order. The slice is in-out. The order is total, so the result is the only
sorted permutation, also when Go's sort is not stable. -/
def slicesSort [GoOrdered α] (a : Slice α) : GoM (Slice α) :=
  pure ⟨(a.data.toList.mergeSort goLe).toArray, by
    simp only [List.size_toArray, List.length_mergeSort, Array.length_toList]
    exact a.size_lt⟩

@[spec] theorem slicesSort_spec [GoOrdered α] [Inhabited α] (a : Slice α) :
    ⦃ True ⦄ slicesSort a ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size → r.at! p.toNat ≤ r.at! q.toNat ⦄ := by
  refine triple_pure ⟨by simp [Slice.size_eq], by simpa using List.mergeSort_perm _ _, fun p q hpq => ?_⟩
  have hs := goLe_pairwise a.data.toList
  have hlen : (a.data.toList.mergeSort goLe).length = a.data.size := by simp
  simp only [Slice.size_eq, List.size_toArray, hlen] at hpq
  have hp : p.toNat < (a.data.toList.mergeSort goLe).length := by rw [hlen]; omega
  have hq : q.toNat < (a.data.toList.mergeSort goLe).length := by rw [hlen]; omega
  simp only [at!_get?, List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem hq, Option.getD_some]
  by_cases heq : p = q
  · subst heq; exact GoOrdered.le_refl _
  · have h := (List.pairwise_iff_getElem.mp hs) p.toNat q.toNat hp hq (by omega)
    simpa [goLe] using h

/-- Any sorted permutation gives the same output as Go's unstable sort:
equal keys are equal elements for this strict total order. -/
theorem slicesSort_unique [GoOrdered α] (s : Slice α) (r : Slice α) :
    slicesSort s = .ok r ↔
      r.data.toList.Perm s.data.toList ∧ r.data.toList.Pairwise (· ≤ ·) := by
  have ordered : (s.data.toList.mergeSort goLe).Pairwise (· ≤ ·) := by
    simpa [goLe] using goLe_pairwise s.data.toList
  have perm := List.mergeSort_perm s.data.toList goLe
  unfold slicesSort
  constructor
  · intro h
    cases h
    simpa using And.intro perm ordered
  · rintro ⟨hp, ho⟩
    have he := List.Perm.eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => GoOrdered.le_antisymm h₁ h₂) ordered ho (perm.trans hp.symm)
    cases r with
    | mk data h =>
      simp only [he, Array.toArray_toList]
      rfl

/-! ## Contains, Index, Equal -/

/-- [Go 1.24.11, slices/slices.go:117–119](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L117-L119).
Go `slices.Contains(s, v)`. -/
def slicesContains [DecidableEq α] (s : Slice α) (v : α) : GoM Bool :=
  pure (decide (v ∈ s.data.toList))

theorem mem_iff_at [Inhabited α] (s : Slice α) (v : α) :
    v ∈ s.data.toList ↔ ∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Array.length_toList] at hi
    refine ⟨i, ⟨by omega, by simpa using hi⟩, ?_⟩
    rw [Int.toNat_natCast, at!_lt _ _ hi]
    simp
  · rintro ⟨i, ⟨h0, hi⟩, rfl⟩
    have hi' : i.toNat < s.data.size := by simp only [Slice.size] at hi; omega
    exact ⟨i.toNat, by simpa using hi', by rw [at!_lt _ _ hi']; simp⟩

@[spec] theorem slicesContains_spec [DecidableEq α] [Inhabited α] (s : Slice α) (v : α) :
    ⦃ True ⦄ slicesContains s v
    ⦃ fun r => r = true ↔ ∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = v ⦄ :=
  triple_pure (by simpa using mem_iff_at s v)

/-- The index of the first `v` in `l`, or `none`. -/
def firstIndex [DecidableEq α] (v : α) : List α → Option Nat
  | [] => none
  | x :: l => if x = v then some 0 else (firstIndex v l).map (· + 1)

theorem firstIndex_some [DecidableEq α] (v : α) (l : List α) (n : Nat) (h : firstIndex v l = some n) :
    ∃ hn : n < l.length, l[n] = v ∧ ∀ k (hk : k < n), l[k]'(by omega) ≠ v := by
  induction l generalizing n with
  | nil => simp [firstIndex] at h
  | cons x l ih =>
    simp only [firstIndex] at h
    split at h
    · cases h; exact ⟨by simp, by simpa, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rename_i hx
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, hv, hbefore⟩ := ih m hm
      refine ⟨by simp; omega, by simpa using hv, fun k hk => ?_⟩
      cases k with
      | zero => simpa using hx
      | succ k => simpa using hbefore k (by omega)

theorem firstIndex_none [DecidableEq α] (v : α) (l : List α) (h : firstIndex v l = none) :
    v ∉ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [firstIndex] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Option.map_eq_none_iff] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, ih h⟩

/-- The value of Go `slices.Index(s, v)`. -/
def indexOf [DecidableEq α] (s : Slice α) (v : α) : GoInt :=
  match firstIndex v s.data.toList with
  | some i => Int64.ofNat i
  | none => -1

/-- [Go 1.24.11, slices/slices.go:96–103](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L96-L103).
Go `slices.Index(s, v)`: the index of the first `v` in `s`, or -1. -/
def slicesIndex [DecidableEq α] (s : Slice α) (v : α) : GoM GoInt := pure (indexOf s v)

theorem toInt_ofNat_lt (n : Nat) (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = n := by
  simp only [Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem indexOf_spec [DecidableEq α] [Inhabited α] (s : Slice α) (v : α) :
    (-1 ≤ (indexOf s v).toInt ∧ (indexOf s v).toInt < (s.size : Int)) ∧
      (∀ i : Int, (0 ≤ i ∧ i < (indexOf s v).toInt) → s.at! i.toNat ≠ v) ∧
      (0 ≤ (indexOf s v).toInt → s.at! (indexOf s v).toInt.toNat = v) ∧
      ((indexOf s v).toInt = -1 → ∀ i : Int, (0 ≤ i ∧ i < s.size) → s.at! i.toNat ≠ v) := by
  have hsz := s.size_lt
  unfold indexOf
  split
  · rename_i n hn
    obtain ⟨hlt, hv, hbefore⟩ := firstIndex_some v _ n hn
    simp only [Array.length_toList] at hlt
    have hr : (Int64.ofNat n).toInt = n := toInt_ofNat_lt n (by omega)
    rw [hr]
    refine ⟨⟨by omega, by simp only [Slice.size]; omega⟩, fun i hi => ?_, fun _ => ?_, fun h => by omega⟩
    · rw [at!_lt _ _ (by omega)]
      have := hbefore i.toNat (by omega)
      simpa using this
    · rw [Int.toNat_natCast, at!_lt _ _ hlt]; simpa using hv
  · rename_i hn
    have hnot := firstIndex_none v _ hn
    have hm : (-1 : Int64).toInt = -1 := by decide
    rw [hm]
    refine ⟨⟨by omega, by omega⟩, fun i hi => by omega, fun h => by omega,
      fun _ i hi he => hnot ((mem_iff_at s v).2 ⟨i, hi, he⟩)⟩

@[spec] theorem slicesIndex_spec [DecidableEq α] [Inhabited α] (s : Slice α) (v : α) :
    ⦃ True ⦄ slicesIndex s v
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (∀ i : Int, (0 ≤ i ∧ i < r.toInt) → s.at! i.toNat ≠ v) ∧
        (0 ≤ r.toInt → s.at! r.toInt.toNat = v) ∧
        (r.toInt = -1 → ∀ i : Int, (0 ≤ i ∧ i < s.size) → s.at! i.toNat ≠ v) ⦄ :=
  triple_pure (indexOf_spec s v)

/-- [Go 1.24.11, slices/slices.go:20–30](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L20-L30).
Go `slices.Equal(a, b)`: the same length and the same elements. -/
def slicesEqual [DecidableEq α] (a b : Slice α) : GoM Bool := pure (decide (a.data = b.data))

theorem data_eq_iff [Inhabited α] (a b : Slice α) :
    a.data = b.data ↔ (a.size = b.size ∧ ∀ i : Int, (0 ≤ i ∧ i < a.size) → a.at! i.toNat = b.at! i.toNat) := by
  have ea : a.size = a.data.size := rfl
  have eb : b.size = b.data.size := rfl
  constructor
  · intro h; exact ⟨by rw [ea, eb, h], fun i _ => by simp only [Slice.at!, h]⟩
  · rintro ⟨hs, he⟩
    apply Array.ext (by omega)
    intro k hk hk'
    have := he k ⟨by omega, by omega⟩
    rwa [Int.toNat_natCast, at!_lt _ _ hk, at!_lt _ _ hk'] at this

@[spec] theorem slicesEqual_spec [DecidableEq α] [Inhabited α] (a b : Slice α) :
    ⦃ True ⦄ slicesEqual a b
    ⦃ fun r => r = true ↔ (a.size = b.size ∧ ∀ i : Int, (0 ≤ i ∧ i < a.size) → a.at! i.toNat = b.at! i.toNat) ⦄ :=
  triple_pure (by simpa using data_eq_iff a b)

/-! ## Clone, Reverse, Insert, Delete -/

/-- [Go 1.24.11, slices/slices.go:348–356](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L348-L356),
[Go 1.24.11, slices/iter.go:37–59](https://github.com/golang/go/blob/go1.24.11/src/slices/iter.go#L37-L59) (Collect of Values).
Go `slices.Clone(s)`: a copy. A slice is a value in the model. -/
def slicesClone (s : Slice α) : GoM (Slice α) := pure s

@[spec] theorem slicesClone_spec (s : Slice α) :
    ⦃ True ⦄ slicesClone s ⦃ fun r => r = s ⦄ := triple_pure rfl

/-- [Go 1.24.11, slices/slices.go:472–476](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L472-L476).
Go `slices.Reverse(s)`. The slice is in-out. -/
def slicesReverse (s : Slice α) : GoM (Slice α) :=
  pure ⟨s.data.reverse, by simp [s.size_lt]⟩

@[spec] theorem slicesReverse_spec [Inhabited α] (s : Slice α) :
    ⦃ True ⦄ slicesReverse s
    ⦃ fun r => r.size = s.size ∧ r.data.toList.Perm s.data.toList ∧
        ∀ i : Int, (0 ≤ i ∧ i < s.size) → r.at! i.toNat = s.at! ((s.size : Int) - 1 - i).toNat ⦄ := by
  refine triple_pure ⟨by simp [Slice.size_eq], by simp, fun i hi => ?_⟩
  simp only [Slice.size_eq] at hi ⊢
  rw [at!_get?, at!_get?, Array.toList_reverse, List.getElem?_reverse (by simp; omega)]
  simp only [Array.length_toList]
  congr 2
  omega

/-- `s[:n]`, then `vs`, then `s[n:]`. -/
def insertList (l vs : List α) (n : Nat) : List α := l.take n ++ vs ++ l.drop n

theorem length_insertList (l vs : List α) (n : Nat) (h : n ≤ l.length) :
    (insertList l vs n).length = l.length + vs.length := by
  simp [insertList]; omega

theorem insertList_get? (l vs : List α) (n k : Nat) (hn : n ≤ l.length) :
    (insertList l vs n)[k]? =
      if k < n then l[k]? else if k < n + vs.length then vs[k - n]? else l[k - vs.length]? := by
  simp only [insertList, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop]
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;>
    first | rfl | omega | (congr 1; omega) | skip

/-- [Go 1.24.11, slices/slices.go:134–213](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L134-L213).
Go `slices.Insert(s, i, vs...)`: `s[:i]`, then `vs`, then `s[i:]`. It
panics if `i` is not from 0 to `len(s)`. A real program runs out of memory
before the length gets to 2^63; the model panics there. -/
def slicesInsert (s : Slice α) (i : GoInt) (vs : Slice α) : GoM (Slice α) :=
  if hi : 0 ≤ i.toInt ∧ i.toInt ≤ s.size then
    if h : s.size + vs.size < 2 ^ 63 then
      pure ⟨(insertList s.data.toList vs.data.toList i.toInt.toNat).toArray, by
        simp only [Slice.size_eq] at hi h
        rw [List.size_toArray, length_insertList _ _ _ (by simp only [Array.length_toList]; omega)]
        simpa using h⟩
    else throw (.panic "out of memory")
  else throw (.panic "slice bounds out of range")

private theorem throw_error_iff (err e : GoError) :
    (throw err : GoM α) = .error e ↔ e = err := by
  change (Except.error err : GoM α) = .error e ↔ _
  simp [eq_comm]

/-- The index check precedes both the empty insertion and the length check. -/
theorem slicesInsert_error_iff (s : Slice α) (i : GoInt) (vs : Slice α) (err : GoError) :
    slicesInsert s i vs = .error err ↔
      ((i.toInt < 0 ∨ s.size < i.toInt) ∧ err = .panic "slice bounds out of range") ∨
      (0 ≤ i.toInt ∧ i.toInt ≤ s.size ∧ 2 ^ 63 ≤ s.size + vs.size ∧ err = .panic "out of memory") := by
  unfold slicesInsert
  repeat' split
  all_goals simp only [pure, Except.pure, throw_error_iff, reduceCtorEq] <;> grind only

@[spec] theorem slicesInsert_spec [Inhabited α] (s : Slice α) (i : GoInt) (vs : Slice α) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt ≤ s.size) ∧ s.size + vs.size < 2 ^ 63 ⦄ slicesInsert s i vs
    ⦃ fun r => r.size = s.size + vs.size ∧
        ∀ k : Nat, r.at! k = if k < i.toInt.toNat then s.at! k
          else if k < i.toInt.toNat + vs.size then vs.at! (k - i.toInt.toNat)
          else s.at! (k - vs.size) ⦄ := by
  refine triple_of fun ⟨⟨h0, hi⟩, hsz⟩ => ?_
  have e1 : s.size = s.data.size := rfl
  have hn : i.toInt.toNat ≤ s.data.toList.length := by simp only [Array.length_toList]; omega
  simp only [slicesInsert, h0, hi, hsz, and_self, ↓reduceDIte]
  refine ⟨_, rfl, ?_, fun k => ?_⟩
  · simp only [Slice.size_eq, List.size_toArray, length_insertList _ _ _ hn, Array.length_toList]
  · simp only [Slice.at!, getElem!_arr, insertList_get? _ _ _ _ hn, Array.length_toList]
    split <;> (try split) <;> rfl

/-- `s[:i]`, then `s[j:]`. -/
def deleteList (l : List α) (i j : Nat) : List α := l.take i ++ l.drop j

theorem length_deleteList (l : List α) (i j : Nat) (h : i ≤ j) (hj : j ≤ l.length) :
    (deleteList l i j).length = l.length - (j - i) := by
  simp [deleteList]; omega

theorem deleteList_get? (l : List α) (i j k : Nat) (h : i ≤ j) (hj : j ≤ l.length) :
    (deleteList l i j)[k]? = if k < i then l[k]? else l[k + (j - i)]? := by
  simp only [deleteList, List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  split <;> (try split) <;> first | rfl | omega | (congr 1; omega) | skip

/-- [Go 1.24.11, slices/slices.go:220–231](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L220-L231).
Go `slices.Delete(s, i, j)`: `s[:i]`, then `s[j:]`. It panics if
`s[i:j]` is not a valid slice of `s`. -/
def slicesDelete (s : Slice α) (i j : GoInt) : GoM (Slice α) :=
  if h : 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.size then
    pure ⟨(deleteList s.data.toList i.toInt.toNat j.toInt.toNat).toArray, by
      have := s.size_lt
      simp only [Slice.size_eq] at h
      rw [List.size_toArray, length_deleteList _ _ _ (by omega) (by simp only [Array.length_toList]; omega)]
      simp only [Array.length_toList]; omega⟩
  else throw (.panic "slice bounds out of range")

/-- Delete uses a full slice expression bounded by len(s), even when i = j. -/
theorem slicesDelete_error_iff (s : Slice α) (i j : GoInt) (err : GoError) :
    slicesDelete s i j = .error err ↔
      (i.toInt < 0 ∨ j.toInt < i.toInt ∨ s.size < j.toInt) ∧
        err = .panic "slice bounds out of range" := by
  unfold slicesDelete
  split
  all_goals simp only [pure, Except.pure, throw_error_iff, reduceCtorEq] <;> grind only

@[spec] theorem slicesDelete_spec [Inhabited α] (s : Slice α) (i j : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.size ⦄ slicesDelete s i j
    ⦃ fun r => (r.size : Int) = s.size - (j.toInt - i.toInt) ∧
        ∀ k : Nat, r.at! k = if k < i.toInt.toNat then s.at! k
          else s.at! (k + (j.toInt - i.toInt).toNat) ⦄ := by
  refine triple_of fun hpre => ?_
  have e1 : s.size = s.data.size := rfl
  have hij : i.toInt.toNat ≤ j.toInt.toNat := by omega
  have hj : j.toInt.toNat ≤ s.data.toList.length := by simp only [Array.length_toList]; omega
  simp only [slicesDelete, hpre, and_self, ↓reduceDIte]
  refine ⟨_, rfl, ?_, fun k => ?_⟩
  · simp only [Slice.size_eq, List.size_toArray, length_deleteList _ _ _ hij hj, Array.length_toList]
    omega
  · simp only [Slice.at!, getElem!_arr, deleteList_get? _ _ _ _ hij hj]
    split
    · rfl
    · congr 3; omega

/-! ## maps.Clone, maps.Copy -/

section Maps

variable {K V : Type} [DecidableEq K]

/-- [Go 1.24.11, maps/maps.go:50–56](https://github.com/golang/go/blob/go1.24.11/src/maps/maps.go#L50-L56).
Go `maps.Clone(m)`: a copy, nil for a nil map. A map is a value in the
model. -/
def mapsClone (m : GoMap K V) : GoM (GoMap K V) := pure m

@[spec] theorem mapsClone_spec (m : GoMap K V) :
    ⦃ True ⦄ mapsClone m ⦃ fun r => r = m ⦄ := triple_pure rfl

/-- Put the entries of a list in a map. -/
def putAll (m : GoMap K V) (l : List (K × V)) : GoMap K V := l.foldl (fun m e => m.put e.1 e.2) m

/-- [Go 1.24.11, maps/maps.go:62–66](https://github.com/golang/go/blob/go1.24.11/src/maps/maps.go#L62-L66).
Go `maps.Copy(dst, src)`: puts each entry of `src` in `dst`. The map
`dst` is in-out. It panics if `dst` is nil and `src` is not empty. A real
program runs out of memory before the size gets to 2^63; the model panics
there. -/
def mapsCopy (dst src : GoMap K V) : GoM (GoMap K V) :=
  if dst.live = false ∧ src.entries ≠ [] then throw (.panic "assignment to entry in nil map")
  else if dst.size + src.size < 2 ^ 63 then pure (putAll dst src.entries)
  else throw (.panic "out of memory")

theorem putAll_spec (m : GoMap K V) (l : List (K × V)) (hnd : (l.map Prod.fst).Nodup)
    (hlive : m.live = true ∨ l = []) (hsz : m.size + l.length < 2 ^ 63) :
    (putAll m l).live = m.live ∧ m.size ≤ (putAll m l).size ∧
      (putAll m l).size ≤ m.size + l.length ∧
      ∀ k, (putAll m l).get? k = ((l.find? (·.1 == k)).map (·.2)).or (m.get? k) := by
  induction l generalizing m with
  | nil => simp [putAll]
  | cons e l ih =>
    have hlv : m.live = true := by simpa using hlive
    have hcan : GoMap.canPut m e.1 := ⟨hlv, Or.inr (by simp at hsz; omega)⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hlive' : (m.put e.1 e.2).live = true := GoMap.live_put m e.1 e.2 hcan
    have hs := GoMap.size_put m e.1 e.2 hcan
    have hsz' : (m.put e.1 e.2).size + l.length < 2 ^ 63 := by
      simp only [List.length_cons] at hsz; split at hs <;> omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (m.put e.1 e.2) hnd.2 (Or.inl hlive') hsz'
    simp only [putAll, List.foldl_cons] at h1 h2 h3 h4 ⊢
    refine ⟨by rw [h1, hlive', hlv], by split at hs <;> omega, by simp; split at hs <;> omega,
      fun k => ?_⟩
    rw [h4 k, GoMap.get?_put m e.1 k e.2 hcan]
    by_cases hk : e.1 = k
    · subst hk
      have : l.find? (·.1 == e.1) = none := by
        rw [List.find?_eq_none]
        intro x hx hxe
        simp only [beq_iff_eq] at hxe
        exact hnd.1 (hxe ▸ List.mem_map_of_mem hx)
      simp [this]
    · rw [GoMap.get?_cons]
      simp [hk, Ne.symm hk]

/-- A source key increases the size exactly once if it was absent from the
original destination. Overwriting an existing key leaves the size unchanged. -/
theorem putAll_size (m : GoMap K V) (l : List (K × V)) (hnd : (l.map Prod.fst).Nodup)
    (hlive : m.live = true ∨ l = []) (hsz : m.size + l.length < 2 ^ 63) :
    (putAll m l).size = m.size + (l.filter (fun e => !m.has e.1)).length := by
  induction l generalizing m with
  | nil => simp [putAll]
  | cons e l ih =>
    have hlv : m.live = true := by simpa using hlive
    have hcan : GoMap.canPut m e.1 := ⟨hlv, Or.inr (by simp at hsz; omega)⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hs := GoMap.size_put m e.1 e.2 hcan
    have hsz' : (m.put e.1 e.2).size + l.length < 2 ^ 63 := by
      simp only [List.length_cons] at hsz; split at hs <;> omega
    have same : l.filter (fun x => !(m.put e.1 e.2).has x.1) =
        l.filter (fun x => !m.has x.1) := by
      apply List.filter_congr
      intro x hx
      have hne : x.1 ≠ e.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx)
      simp [GoMap.has, GoMap.get?_put m e.1 x.1 e.2 hcan, hne]
    change (putAll (m.put e.1 e.2) l).size = _
    rw [ih _ hnd.2 (Or.inl (GoMap.live_put _ _ _ hcan)) hsz', same, hs]
    cases he : m.has e.1 <;> simp [he] <;> omega

/-- On a nil destination, copying an empty map is a no-op. The first
assignment from a nonempty source panics. -/
theorem mapsCopy_nil (src : GoMap K V) :
    mapsCopy default src =
      if src.size = 0 then .ok default else .error (.panic "assignment to entry in nil map") := by
  by_cases h : src.entries = []
  · simp [mapsCopy, GoMap.size, h, putAll]; rfl
  · simp [mapsCopy, GoMap.size, h]; rfl

/-- Copy can write to a live map. A nil map accepts only an empty source.
The model checks the storage bound before applying the updates. -/
theorem mapsCopy_error_iff (dst src : GoMap K V) (err : GoError) :
    mapsCopy dst src = .error err ↔
      (dst.live = false ∧ src.entries ≠ [] ∧ err = .panic "assignment to entry in nil map") ∨
      ((dst.live = true ∨ src.entries = []) ∧ 2 ^ 63 ≤ dst.size + src.size ∧
        err = .panic "out of memory") := by
  unfold mapsCopy
  repeat' split
  all_goals simp only [pure, Except.pure, throw_error_iff, reduceCtorEq] <;> grind only

/-- Exact number of keys after any successful copy, including a nil destination
and an empty source. The vcgen rule retains its simpler size bounds. -/
theorem mapsCopy_size (dst src r : GoMap K V) (h : mapsCopy dst src = .ok r) :
    r.size = dst.size + (src.entries.filter (fun e => !dst.has e.1)).length := by
  unfold mapsCopy at h
  split at h
  · contradiction
  rename_i hdst
  split at h
  · rename_i hsz
    cases h
    apply putAll_size dst src.entries src.nodup _ hsz
    cases hl : dst.live <;> simp_all
  · contradiction

@[spec] theorem mapsCopy_spec (dst src : GoMap K V) :
    ⦃ (dst.live = true ∨ src.size = 0) ∧ dst.size + src.size < 2 ^ 63 ⦄ mapsCopy dst src
    ⦃ fun r => r.live = dst.live ∧ (dst.size ≤ r.size ∧ r.size ≤ dst.size + src.size) ∧
        ∀ k, r.get? k = (src.get? k).or (dst.get? k) ⦄ := by
  refine triple_of fun ⟨hlive, hsz⟩ => ?_
  have hl : dst.live = true ∨ src.entries = [] := by
    rcases hlive with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [GoMap.size] using h)
  have := putAll_spec dst src.entries src.nodup hl (by simpa [GoMap.size] using hsz)
  have hc : ¬ (dst.live = false ∧ src.entries ≠ []) := by
    rcases hl with h | h <;> simp [h]
  simp only [mapsCopy, hc, hsz, ↓reduceIte]
  exact ⟨_, rfl, this.1, ⟨this.2.1, by simpa [GoMap.size] using this.2.2.1⟩,
    fun k => by rw [this.2.2.2 k]; rfl⟩

end Maps

/-! ## cmp.Compare, cmp.Or -/

/-- The value of Go `cmp.Compare(x, y)`. -/
def compare [GoOrdered α] (x y : α) : GoInt := if x < y then -1 else if y < x then 1 else 0

/-- [Go 1.24.11, cmp/cmp.go:40–59](https://github.com/golang/go/blob/go1.24.11/src/cmp/cmp.go#L40-L59).
Go `cmp.Compare(x, y)`: -1 if `x < y`, 0 if `x == y`, and +1 if `x > y`. -/
def cmpCompare [GoOrdered α] (x y : α) : GoM GoInt := pure (compare x y)

theorem compare_spec [GoOrdered α] (x y : α) :
    (-1 ≤ (compare x y).toInt ∧ (compare x y).toInt ≤ 1) ∧ ((compare x y).toInt = -1 ↔ x < y) ∧
      ((compare x y).toInt = 0 ↔ x = y) ∧ ((compare x y).toInt = 1 ↔ y < x) := by
  have hm : (-1 : Int64).toInt = -1 := by decide
  have h0 : (0 : Int64).toInt = 0 := by decide
  have h1 : (1 : Int64).toInt = 1 := by decide
  unfold compare
  by_cases hxy : x < y
  · have hne : x ≠ y := fun e => GoOrdered.lt_irrefl x (e ▸ hxy)
    have hyx : ¬ y < x := fun h => GoOrdered.lt_irrefl x (GoOrdered.lt_trans _ _ _ hxy h)
    simp [hxy, hm, hne, hyx]
  · by_cases hyx : y < x
    · have hne : x ≠ y := fun e => GoOrdered.lt_irrefl x (e ▸ hyx)
      simp [hxy, hyx, h1, hne]
    · have he : x = y := by
        rcases GoOrdered.lt_total x y with h | h | h
        · exact absurd h hxy
        · exact h
        · exact absurd h hyx
      subst he
      simp [GoOrdered.lt_irrefl, h0]

@[spec] theorem cmpCompare_spec [GoOrdered α] (x y : α) :
    ⦃ True ⦄ cmpCompare x y
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt ≤ 1) ∧ (r.toInt = -1 ↔ x < y) ∧ (r.toInt = 0 ↔ x = y) ∧
        (r.toInt = 1 ↔ y < x) ⦄ :=
  triple_pure (compare_spec x y)

/-- The first value of `l` that is not the zero value, or the zero value. -/
def orList [DecidableEq α] [Inhabited α] : List α → α
  | [] => default
  | x :: l => if x = default then orList l else x

@[simp, go_simp] theorem orList_nil [DecidableEq α] [Inhabited α] : orList ([] : List α) = default := rfl

@[simp, go_simp] theorem orList_cons [DecidableEq α] [Inhabited α] (x : α) (l : List α) :
    orList (x :: l) = if x = default then orList l else x := rfl

/-- [Go 1.24.11, cmp/cmp.go:69–77](https://github.com/golang/go/blob/go1.24.11/src/cmp/cmp.go#L69-L77).
Go `cmp.Or(vs...)`: the first argument that is not the zero value, or
the zero value. -/
def cmpOr [DecidableEq α] [Inhabited α] (vs : Slice α) : GoM α := pure (orList vs.data.toList)

theorem orList_spec [DecidableEq α] [Inhabited α] (l : List α) :
    (orList l = default ∧ ∀ x ∈ l, x = default) ∨
      (∃ i : Nat, ∃ hi : i < l.length, orList l = l[i] ∧ l[i] ≠ default ∧
        ∀ j (hj : j < i), l[j]'(by omega) = default) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x = default
    · rcases ih with ⟨h1, h2⟩ | ⟨i, hi, h1, h2, h3⟩
      · exact Or.inl ⟨by simp [hx, h1], by simp [hx]; exact h2⟩
      · refine Or.inr ⟨i + 1, by simp; omega, by simp [hx, h1], by simpa using h2, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hx
        | succ j => simpa using h3 j (by omega)
    · exact Or.inr ⟨0, by simp, by simp [hx], by simpa using hx, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

@[spec] theorem cmpOr_spec [DecidableEq α] [Inhabited α] (vs : Slice α) :
    ⦃ True ⦄ cmpOr vs
    ⦃ fun r => r = orList vs.data.toList ∧
        ((r = default ∧ ∀ i : Nat, i < vs.size → vs.at! i = default) ∨
          (∃ i : Nat, i < vs.size ∧ r = vs.at! i ∧ r ≠ default ∧ ∀ j : Nat, j < i → vs.at! j = default)) ⦄ := by
  refine triple_pure ⟨rfl, ?_⟩
  rcases orList_spec vs.data.toList with ⟨h1, h2⟩ | ⟨i, hi, h1, h2, h3⟩
  · refine Or.inl ⟨h1, fun i hi => ?_⟩
    rw [at!_lt _ _ hi]
    exact h2 _ (by simp)
  · simp only [Array.length_toList] at hi
    refine Or.inr ⟨i, hi, ?_, ?_, fun j hj => ?_⟩
    · rw [h1, at!_lt _ _ hi]; simp
    · rw [h1]; exact h2
    · rw [at!_lt _ _ (by omega)]; simpa using h3 j hj

end Std

end Go2Lean
