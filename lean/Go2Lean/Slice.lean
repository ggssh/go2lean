/-
Go slices, with value semantics.

In M0 to M2 a slice is a value: an array. The translator rejects Go code where
two slices share memory and the sharing is visible (issue #3). Stage C
(issue #5) adds shared backing arrays.

A Go length is an `int`, so it is less than 2^63. `Slice` keeps that fact.
-/
import Go2Lean.Monad
import Go2Lean.Int

open Std.WP

namespace Go2Lean

/-- A Go slice `[]α`. -/
structure Slice (α : Type) where
  data : Array α
  size_lt : data.size < 2 ^ 63

namespace Slice

variable {α : Type}

instance [Repr α] : Repr (Slice α) := ⟨fun a n => reprPrec a.data n⟩

instance [DecidableEq α] : DecidableEq (Slice α) := fun a b =>
  if h : a.data = b.data then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro e; subst e; exact h rfl)

/-- The Go zero value of a slice type is an empty (nil) slice. -/
instance : Inhabited (Slice α) := ⟨⟨#[], by simp⟩⟩

@[simp, go_simp] theorem default_data_size : (default : Slice α).data.size = 0 := rfl

/-- Make a slice from a list. For tests and examples. -/
def ofList (l : List α) (h : l.length < 2 ^ 63 := by first | decide +kernel | decide | simp) : Slice α :=
  ⟨l.toArray, by simpa using h⟩

/-- A literal of `n` equal elements, as `[n]T{}` and `make([]T, n)` of constants
translate it, has `n` elements. -/
@[simp, go_simp] theorem ofList_replicate_data_size (n : Nat) (a : α)
    (h : (List.replicate n a).length < 2 ^ 63) :
    (ofList (List.replicate n a) h).data.size = n := by
  simp [ofList]

/-- An empty literal `[]T{}` has no elements. -/
@[simp, go_simp] theorem ofList_nil_data_size (h : ([] : List α).length < 2 ^ 63) :
    (ofList ([] : List α) h).data.size = 0 := rfl

/-- The number of elements, as a `Nat`. Specifications use this. -/
abbrev size (a : Slice α) : Nat := a.data.size

@[go_simp] theorem size_eq (a : Slice α) : a.size = a.data.size := rfl

/-- Element `i` of the slice, for specifications. `Inhabited α` is the Go zero value. -/
abbrev at! [Inhabited α] (a : Slice α) (i : Nat) : α := a.data[i]!

/-- Go `len(a)`. -/
def len (a : Slice α) : GoInt := Int64.ofNat a.data.size

@[simp, go_simp] theorem toInt_len (a : Slice α) : a.len.toInt = a.size := by
  have := a.size_lt
  simp only [len, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Go `a[i]`. It panics if `i` is not in range. -/
def get [Inhabited α] (a : Slice α) (i : GoInt) : GoM α :=
  if 0 ≤ i.toInt ∧ i.toInt < a.size then pure (a.at! i.toInt.toNat)
  else throw (.panic "index out of range")

@[spec] theorem get_spec [Inhabited α] (a : Slice α) (i : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < a.size ⦄ a.get i ⦃ fun r => r = a.at! i.toInt.toNat ⦄ := by
  vcgen [get]
  contradiction

/-- Go `a[i] = v`. It panics if `i` is not in range. A slice is a value in this
model: the translator rejects code where another slice shares the memory. -/
def set [Inhabited α] (a : Slice α) (i : GoInt) (v : α) : GoM (Slice α) :=
  if 0 ≤ i.toInt ∧ i.toInt < a.size then
    pure ⟨a.data.setIfInBounds i.toInt.toNat v, by simp [a.size_lt]⟩
  else throw (.panic "index out of range")

theorem getElem!_swap' [Inhabited α] (a : Array α) (i j k : Nat) (hi : i < a.size)
    (hj : j < a.size) :
    (a.swap i j hi hj)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_swap,
    Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> subst_vars <;> simp_all [eq_comm]

theorem getElem!_setIfInBounds' [Inhabited α] (a : Array α) (i k : Nat) (v : α) (h : i < a.size) :
    (a.setIfInBounds i v)[k]! = if k = i then v else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk, Ne.symm hk]

theorem getElem!_replicate' [Inhabited α] (n k : Nat) :
    (Array.replicate n (default : α))[k]! = default := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem getElem!_push' [Inhabited α] (a : Array α) (v : α) (k : Nat) :
    (a.push v)[k]! = if k = a.size then v else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

@[spec] theorem set_spec [Inhabited α] (a : Slice α) (i : GoInt) (v : α) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < a.size ⦄ a.set i v
    ⦃ fun r => r.size = a.size ∧ ∀ k : Nat, r.at! k = if k = i.toInt.toNat then v else a.at! k ⦄ := by
  vcgen [set]
  case vc1 => simp
  case vc2 k =>
    dsimp only
    exact getElem!_setIfInBounds' a.data i.toInt.toNat k v
      (by simp only [natCast_eq_cast] at *; omega)
  case vc3 => contradiction

/-- Go `a[i], a[j] = a[j], a[i]`. It panics if `i` or `j` is not in range.
The result is a permutation of `a`. -/
def swap [Inhabited α] (a : Slice α) (i j : GoInt) : GoM (Slice α) :=
  if h : (0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size) then
    pure ⟨a.data.swap i.toInt.toNat j.toInt.toNat
      (by simp only [size] at h; omega) (by simp only [size] at h; omega), by simp [a.size_lt]⟩
  else throw (.panic "index out of range")

@[spec] theorem swap_spec [Inhabited α] (a : Slice α) (i j : GoInt) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size) ⦄ a.swap i j
    ⦃ fun r => r.size = a.size ∧
        (∀ k : Nat, r.at! k = if k = i.toInt.toNat then a.at! j.toInt.toNat
          else if k = j.toInt.toNat then a.at! i.toInt.toNat else a.at! k) ∧
        r.data.toList.Perm a.data.toList ⦄ := by
  vcgen [swap]
  all_goals first
    | contradiction
    | (simp; done)
    | exact (Array.swap_perm _ _).toList
    | (rename_i k; dsimp only; rw [getElem!_swap'])

/-- Go `make([]T, n)`. It panics if `n` is negative. -/
def make [Inhabited α] (n : GoInt) : GoM (Slice α) :=
  if h : 0 ≤ n.toInt then
    pure ⟨Array.replicate n.toInt.toNat default, by
      simp only [Array.size_replicate]; have := n.toInt_lt; omega⟩
  else throw (.panic "makeslice: len out of range")

@[spec] theorem make_spec [Inhabited α] (n : GoInt) :
    ⦃ 0 ≤ n.toInt ⦄ (make n : GoM (Slice α))
    ⦃ fun r => (r.size : Int) = n.toInt ∧ ∀ k : Nat, r.at! k = default ⦄ := by
  vcgen [make]
  all_goals first
    | contradiction
    | (dsimp only; rw [Array.size_replicate]; exact Int.toNat_of_nonneg ‹_›)
    | (rename_i k; dsimp only; exact getElem!_replicate' (α := α) _ _)

/-- Go `make([]T, n, c)`. The model has no capacity, so it checks the
arguments, as Go does, and then ignores `c`: it panics if `n` is negative or
`c` is less than `n`. -/
def makeCap [Inhabited α] (n c : GoInt) : GoM (Slice α) :=
  if 0 ≤ n.toInt then
    if n.toInt ≤ c.toInt then make n
    else throw (.panic "makeslice: cap out of range")
  else throw (.panic "makeslice: len out of range")

@[spec] theorem makeCap_spec [Inhabited α] (n c : GoInt) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt ≤ c.toInt ⦄ (makeCap n c : GoM (Slice α))
    ⦃ fun r => (r.size : Int) = n.toInt ∧ ∀ k : Nat, r.at! k = default ⦄ := by
  vcgen [makeCap]
  all_goals first
    | contradiction
    | omega
    | assumption

/-- Go `a = append(a, v)`, where the result goes back to the same variable.
A real program runs out of memory before the length reaches 2^63 - 1;
the model panics there. -/
def push (a : Slice α) (v : α) : GoM (Slice α) :=
  if h : a.size + 1 < 2 ^ 63 then pure ⟨a.data.push v, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem push_spec [Inhabited α] (a : Slice α) (v : α) :
    ⦃ a.size + 1 < 2 ^ 63 ⦄ a.push v
    ⦃ fun r => r.size = a.size + 1 ∧ ∀ k : Nat, r.at! k = if k = a.size then v else a.at! k ⦄ := by
  vcgen [push]
  all_goals first
    | contradiction
    | (simp; done)
    | (rename_i k; dsimp only; exact getElem!_push' _ _ _)

theorem getElem!_append' [Inhabited α] (a b : Array α) (k : Nat) :
    (a ++ b)[k]! = if k < a.size then a[k]! else b[k - a.size]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

/-- Go `a = append(a, b...)`, where the result goes back to the same
variable: the elements of `b` after the elements of `a`. `b` is read before
the write, as Go does, so `b` can be `a`. The model panics at 2^63, as
`push` does. -/
def pushAll (a b : Slice α) : GoM (Slice α) :=
  if h : a.size + b.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem pushAll_spec [Inhabited α] (a b : Slice α) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ a.pushAll b
    ⦃ fun r => r.size = a.size + b.size ∧
        ∀ k : Nat, r.at! k = if k < a.size then a.at! k else b.at! (k - a.size) ⦄ := by
  vcgen [pushAll]
  all_goals first
    | contradiction
    | (simp; done)
    | (rename_i k; dsimp only; exact getElem!_append' _ _ _)

/-- `a.pushAll b` is the array of `a` and then the array of `b`, when it does
not panic. -/
theorem pushAll_eq (a b : Slice α) (h : a.size + b.size < 2 ^ 63) :
    a.pushAll b = pure ⟨a.data ++ b.data, by simpa using h⟩ := by
  simp [pushAll, h]

end Slice

/-- Whether an empty slice is nil, at a tick of the world: Go has two empty slices, nil
and one that is not nil (`[]int{}`, `make([]int, 0)`), and the model has one. -/
opaque emptyIsNil : Nat → Bool := fun k => placeholderAt "emptyIsNil" k fun _ => true

/-- Go `s == nil`, where the code does not show which one an empty `s` is (a parameter,
a field, an element: issue #948). A slice with an element is not nil. An empty one is nil
or not, by an input: each comparison has a new value, which a proof does not know, so
what it shows holds for both. -/
def Std.sliceIsNil {α : Type} (s : Slice α) : GoIO Bool := do
  let k ← World.fresh
  return s.size == 0 && emptyIsNil k

@[spec] theorem Std.sliceIsNil_spec {α : Type} (s : Slice α) :
    ⦃ fun _ => True ⦄ Std.sliceIsNil s ⦃ fun r _ => r = true → s.size = 0 ⦄ := by
  vcgen [Std.sliceIsNil, World.fresh]
  simp_all

end Go2Lean
