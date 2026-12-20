/-
Slice expressions `a[lo:hi]` and `s[lo:hi]`, and the conversions between
`string` and `[]byte`.

In the model each of them is a copy. For a string this is the same as Go,
because a string cannot change. For a slice it is the same as Go when no
write can be seen through the copy: the translator permits a slice
expression only in a function that writes no slice and does not return it
(see `docs/subset.md`).

`hi` must not be more than `len(a)`. Go permits `hi` up to `cap(a)`; the
model has no capacity, so it panics there. Thus a proof that the model does
not panic is also true for Go.
-/
import Go2Lean.Slice
import Go2Lean.Str

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

theorem getElem!_extract' {α : Type} [Inhabited α] (a : Array α) (lo hi k : Nat)
    (hk : k < min hi a.size - lo) : (a.extract lo hi)[k]! = a[lo + k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split <;> simp_all <;> omega

namespace Slice

variable {α : Type}

/-- Go `a[lo:hi]`, as a copy. It panics if `0 ≤ lo ≤ hi ≤ len(a)` is false. -/
def slice (a : Slice α) (lo hi : GoInt) : GoM (Slice α) :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size then
    pure ⟨a.data.extract lo.toInt.toNat hi.toInt.toNat, by
      have := a.size_lt
      simp only [Array.size_extract]; omega⟩
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice_spec [Inhabited α] (a : Slice α) (lo hi : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ⦄ a.slice lo hi
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice]
  case vc1 h =>
    simp only [Array.size_extract, Nat.min_def, Go2Lean.natCast_eq_cast] at *
    split <;> omega
  case vc2 h k hk =>
    simp only [Array.size_extract] at hk
    exact getElem!_extract' _ _ _ _ hk
  case vc3 => contradiction

/-- Go `a[lo:hi:max]`. The model has no capacity (it is the length), so it
panics if `max ≤ len(a)` is false; Go panics only if `max ≤ cap(a)` is false.
The value is `a[lo:hi]`. -/
def slice3 (a : Slice α) (lo hi max : GoInt) : GoM (Slice α) :=
  if hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size then a.slice lo hi
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice3_spec [Inhabited α] (a : Slice α) (lo hi max : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size ⦄ a.slice3 lo hi max
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice3]
  -- The goals are the preconditions of `slice`, and its postcondition.
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all <;> omega)
    | (rename_i h; exact h)

/-- Go `a[lo:hi]` as the argument of a call that writes it, such as
`sort.Ints(a[:k])` (issue #85). It is `a.slice lo hi`: the call gets the
elements as a value, and `splice` puts the final value back in `a`. -/
def extract (a : Slice α) (lo hi : GoInt) : GoM (Slice α) := a.slice lo hi

@[spec] theorem extract_spec [Inhabited α] (a : Slice α) (lo hi : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ⦄ a.extract lo hi
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k) ⦄ := by
  unfold extract
  exact slice_spec a lo hi

/-- The index in `a` of the element `k` of the part `a[lo:hi]`: `lo + k`. A
use of an alias `b := a[lo:hi]` is the place (issue #86): `b[k]` is
`a[lo:hi][k]`, that is `a[a.partIdx lo hi k]`. It panics if
`0 ≤ lo ≤ hi ≤ len(a)` or `0 ≤ k < hi - lo` is false, as Go does. -/
def partIdx (a : Slice α) (lo hi k : GoInt) : GoM GoInt :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ 0 ≤ k.toInt ∧
      k.toInt < hi.toInt - lo.toInt then
    pure (lo + k)
  else throw (.panic "index out of range")

@[spec] theorem partIdx_spec (a : Slice α) (lo hi k : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ 0 ≤ k.toInt ∧
        k.toInt < hi.toInt - lo.toInt ⦄
    a.partIdx lo hi k
    ⦃ fun r => r.toInt = lo.toInt + k.toInt ⦄ := by
  vcgen [partIdx]
  case vc1 h =>
    have := a.size_lt
    simp only [natCast_eq_cast] at *
    rw [Int64.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  case vc2 => contradiction

theorem getElem!_mapIdx' [Inhabited α] (a : Array α) (f : Nat → α → α) (k : Nat) :
    (a.mapIdx f)[k]! = if k < a.size then f k a[k]! else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  by_cases h : k < a.size
  · simp [h]
  · simp [h]

/-- The write back after a call that wrote the part `a[lo:hi]` (see
`extract`): the elements `lo` to `hi` of `a` become the elements of `b`.
The callee cannot change the length of the part, so `b` has `hi - lo`
elements; the model panics if not, or if the bounds are out of range. -/
def splice [Inhabited α] (a : Slice α) (lo hi : GoInt) (b : Slice α) : GoM (Slice α) :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ (b.size : Int) = hi.toInt - lo.toInt then
    pure ⟨a.data.mapIdx fun k x =>
        if lo.toInt.toNat ≤ k ∧ k < hi.toInt.toNat then b.at! (k - lo.toInt.toNat) else x,
      by simp [a.size_lt]⟩
  else throw (.panic "slice bounds out of range")

@[spec] theorem splice_spec [Inhabited α] (a : Slice α) (lo hi : GoInt) (b : Slice α) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ (b.size : Int) = hi.toInt - lo.toInt ⦄
    a.splice lo hi b
    ⦃ fun r => r.size = a.size ∧
        ∀ k : Nat, r.at! k = if lo.toInt.toNat ≤ k ∧ k < hi.toInt.toNat
          then b.at! (k - lo.toInt.toNat) else a.at! k ⦄ := by
  vcgen [splice]
  case vc1 => simp
  case vc2 h k =>
    dsimp only
    rw [getElem!_mapIdx']
    split
    · rfl
    · split
      · rename_i h1 h2
        simp only [natCast_eq_cast] at h
        omega
      · rfl
  case vc3 => contradiction

/-- `extract` then `splice` with the same part gives `a` back: a call that
writes nothing leaves `a` as it was. -/
theorem splice_extract [Inhabited α] (a : Slice α) (lo hi : GoInt)
    (h : 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size) :
    (do let b ← a.extract lo hi; a.splice lo hi b) = (pure a : GoM (Slice α)) := by
  simp only [extract, slice, h, and_self, ite_true, splice, pure_bind]
  split
  · congr 1
    cases a with
    | mk data hlt =>
      simp only [Slice.mk.injEq]
      apply Array.ext
      · simp
      · intro k h1 h2
        simp only [Array.getElem_mapIdx]
        split
        · rename_i hk
          simp only [at!, size] at h ⊢
          have hlen : k - lo.toInt.toNat < min hi.toInt.toNat data.size - lo.toInt.toNat := by
            omega
          rw [getElem!_extract' _ _ _ _ hlen, Nat.add_sub_cancel' hk.1, getElem!_pos data k h2]
        · rfl
  · rename_i hn
    exfalso
    apply hn
    simp only [size, Array.size_extract, true_and] at *
    omega

/-- Go `copy(dst, src)`: the number of elements copied, `min (len dst) (len src)`,
and the new `dst`: its first elements are the first elements of `src`. `src` is a
value, so an overlap of the two slices (`copy(a[1:], a)`) gives what Go's
memmove gives; the translator permits `copy` only where no other slice shares
the memory of `dst`. -/
def copyInto [Inhabited α] (dst src : Slice α) : GoM (Int64 × Slice α) :=
  pure (Int64.ofNat (min dst.size src.size),
    ⟨dst.data.mapIdx fun k x => if k < min dst.size src.size then src.at! k else x, by
      have := dst.size_lt
      simp only [Array.size_mapIdx]; exact this⟩)

@[spec] theorem copyInto_spec [Inhabited α] (dst src : Slice α) :
    ⦃ True ⦄ dst.copyInto src
    ⦃ fun r => r.2.size = dst.size ∧ r.1.toInt = ((min dst.size src.size : Nat) : Int) ∧
        ∀ k : Nat, k < dst.size →
          r.2.at! k = if k < src.size then src.at! k else dst.at! k ⦄ := by
  vcgen [copyInto]
  case vc1 => simp
  case vc2 =>
    have h1 := dst.size_lt
    have h2 : min dst.data.size src.data.size < 2 ^ 63 := by omega
    simp
    apply Int.bmod_eq_of_le <;> simp [Int64.size] <;> omega
  case vc3 k hk =>
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, Array.getElem?_eq_getElem hk]
    split <;> split <;> simp_all <;> omega

end Slice

namespace GoString

/-- Go `s[lo:hi]`. It panics if `0 ≤ lo ≤ hi ≤ len(s)` is false. -/
def slice (s : GoString) (lo hi : GoInt) : GoM GoString :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size then
    pure ⟨s.data.extract lo.toInt.toNat hi.toInt.toNat, by
      have := s.size_lt
      simp only [Array.size_extract]; omega⟩
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice_spec (s : GoString) (lo hi : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size ⦄ s.slice lo hi
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = s.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice]
  case vc1 h =>
    simp only [Array.size_extract, Nat.min_def, Go2Lean.natCast_eq_cast] at *
    split <;> omega
  case vc2 h k hk =>
    simp only [Array.size_extract] at hk
    exact getElem!_extract' _ _ _ _ hk
  case vc3 => contradiction

/-- Go `string(p)` for `p []byte`: a copy of the bytes. -/
def ofSlice (p : Slice UInt8) : GoString := ⟨p.data, p.size_lt⟩

/-- Go `[]byte(s)`: a copy of the bytes. -/
def toSlice (s : GoString) : Slice UInt8 := ⟨s.data, s.size_lt⟩

@[simp, go_simp] theorem data_ofSlice (p : Slice UInt8) : (ofSlice p).data = p.data := rfl
@[simp, go_simp] theorem data_toSlice (s : GoString) : (toSlice s).data = s.data := rfl

end GoString

end Go2Lean
