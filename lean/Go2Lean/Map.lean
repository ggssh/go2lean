/-
Go maps (issue #12).

A map is a value in the model, as a slice is: the translator rejects the code
where two map variables can share one map (see `docs/subset.md`). A function
that writes a map parameter returns its final value, and the caller takes it
back.

The model is a list of the entries, with no key two times. `get?` is what
specifications use. A nil map (`var m map[K]V`) is a map with `live = false`:
it has no entries, and a write to it panics, as in Go.

`range` over a map uses `order`, which is a permutation of the entries that
the proofs do not know: its only property is `order_perm`. So a proof of a
function with `range` over a map is a proof for each order of the entries,
as Go requires. The compiled code (for the differential test) uses the
order of the entries.
-/
import Go2Lean.Monad
import Go2Lean.Int
import Go2Lean.Slice

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

/-- A Go map `map[K]V`. -/
structure GoMap (K V : Type) where
  entries : List (K × V)
  nodup : (entries.map Prod.fst).Nodup
  /-- `false` for a nil map. -/
  live : Bool
  nil_empty : live = false → entries = []
  size_lt : entries.length < 2 ^ 63

namespace GoMap

variable {K V : Type} [DecidableEq K]

/-- The Go zero value of a map type is a nil map. -/
instance : Inhabited (GoMap K V) := ⟨⟨[], by simp, false, fun _ => rfl, by simp⟩⟩

instance [Repr K] [Repr V] : Repr (GoMap K V) := ⟨fun m n => reprPrec m.entries n⟩

/-- The value of key `k`, or `none`. Specifications use this. -/
def get? (m : GoMap K V) (k : K) : Option V := (m.entries.find? (·.1 == k)).map (·.2)

/-- The number of entries, as a `Nat`. -/
def size (m : GoMap K V) : Nat := m.entries.length

/-- Go `m[k]`: the value of `k`, or the zero value. -/
def find [Inhabited V] (m : GoMap K V) (k : K) : V := (m.get? k).getD default

/-- Go `_, ok := m[k]`. -/
def has (m : GoMap K V) (k : K) : Bool := (m.get? k).isSome

/-- Go `len(m)`. -/
def len (m : GoMap K V) : GoInt := Int64.ofNat m.size

@[simp, go_simp] theorem toInt_len (m : GoMap K V) : m.len.toInt = m.size := by
  have := m.size_lt
  simp only [len, size, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[go_simp] theorem find_eq [Inhabited V] (m : GoMap K V) (k : K) :
    m.find k = (m.get? k).getD default := rfl

@[go_simp] theorem has_eq (m : GoMap K V) (k : K) : m.has k = (m.get? k).isSome := rfl

@[simp, go_simp] theorem Int64_default_toInt : (default : Int64).toInt = 0 := rfl

/-- Go `make(map[K]V)`. -/
def make : GoMap K V := ⟨[], by simp, true, fun _ => rfl, by simp⟩

@[simp, go_simp] theorem get?_make (k : K) : (make : GoMap K V).get? k = none := rfl
@[simp, go_simp] theorem size_make : (make : GoMap K V).size = 0 := rfl
@[simp, go_simp] theorem live_make : (make : GoMap K V).live = true := rfl
@[simp, go_simp] theorem size_default : (default : GoMap K V).size = 0 := rfl
@[simp, go_simp] theorem get?_default (k : K) : (default : GoMap K V).get? k = none := rfl

theorem get?_cons (k j : K) (v : V) (l : List (K × V)) :
    ((⟨k, v⟩ :: l).find? (·.1 == j)).map (·.2) =
      if k = j then some v else (l.find? (·.1 == j)).map (·.2) := by
  by_cases h : k = j <;> simp [h]

/-- Replace the value of a key that is in the list, or add it at the end. -/
def putList (l : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match l with
  | [] => [(k, v)]
  | e :: l => if e.1 = k then (k, v) :: l else e :: putList l k v

theorem keys_putList (l : List (K × V)) (k : K) (v : V) :
    (putList l k v).map Prod.fst =
      if k ∈ l.map Prod.fst then l.map Prod.fst else l.map Prod.fst ++ [k] := by
  induction l with
  | nil => simp [putList]
  | cons e l ih =>
    by_cases h : e.1 = k
    · simp [putList, h]
    · simp only [putList, h, if_false, List.map_cons, ih, List.mem_cons]
      by_cases hk : k ∈ l.map Prod.fst
      · simp [hk]
      · simp [hk, Ne.symm h]

theorem find?_putList (l : List (K × V)) (k j : K) (v : V) :
    ((putList l k v).find? (·.1 == j)).map (·.2) =
      if j = k then some v else (l.find? (·.1 == j)).map (·.2) := by
  induction l with
  | nil =>
    by_cases h : j = k
    · subst h; simp [putList]
    · simp [putList, Ne.symm h, h]
  | cons e l ih =>
    by_cases h : e.1 = k
    · simp only [putList, h, if_true]
      rw [get?_cons, get?_cons (k := e.1) (v := e.2)]
      by_cases hj : j = k <;> simp_all [eq_comm]
    · simp only [putList, h, if_false]
      rw [get?_cons, get?_cons, ih]
      by_cases hj : j = k <;> by_cases he : e.1 = j <;> simp_all

theorem length_putList (l : List (K × V)) (k : K) (v : V) :
    (putList l k v).length = if k ∈ l.map Prod.fst then l.length else l.length + 1 := by
  have := congrArg List.length (keys_putList l k v)
  simp only [List.length_map] at this
  rw [this]; split <;> simp

theorem mem_keys_iff (m : GoMap K V) (k : K) : k ∈ m.entries.map Prod.fst ↔ m.has k = true := by
  simp only [has, get?, Option.isSome_map, List.find?_isSome]
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨e, he, by simp⟩
  · intro ⟨e, he, hk⟩
    exact List.mem_map.mpr ⟨e, he, by simpa using hk⟩

/-- The condition for `put`: the map is not nil, and it has the key or room
for one more entry. -/
abbrev canPut (m : GoMap K V) (k : K) : Prop := m.live = true ∧ (m.has k = true ∨ m.size + 1 < 2 ^ 63)

theorem nodup_putList (m : GoMap K V) (k : K) (v : V) : ((putList m.entries k v).map Prod.fst).Nodup := by
  rw [keys_putList]
  split
  · exact m.nodup
  · rename_i hk
    refine List.nodup_append.mpr ⟨m.nodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e; subst e; exact hk ha

theorem length_putList_lt (m : GoMap K V) (k : K) (v : V) (h : canPut m k) :
    (putList m.entries k v).length < 2 ^ 63 := by
  rw [length_putList]
  have := m.size_lt
  have hh := h.2
  rw [← mem_keys_iff] at hh
  split
  · omega
  · rcases hh with hh | hh
    · contradiction
    · simpa [size] using hh

/-- Put a key and its value. If `canPut` is false, the map does not change:
`insert` panics before that. -/
def put (m : GoMap K V) (k : K) (v : V) : GoMap K V :=
  if h : canPut m k then
    ⟨putList m.entries k v, nodup_putList m k v, true, (fun h' => nomatch h'), length_putList_lt m k v h⟩
  else m

/-- Go `m[k] = v`. It panics if the map is nil, or (as `append`) if it has
2^63 − 1 entries. -/
def insert (m : GoMap K V) (k : K) (v : V) : GoM (GoMap K V) :=
  if m.live = false then throw (.panic "assignment to entry in nil map")
  else if m.has k = true ∨ m.size + 1 < 2 ^ 63 then pure (m.put k v)
  else throw (.panic "out of memory")

theorem get?_put (m : GoMap K V) (k j : K) (v : V) (h : canPut m k) :
    (m.put k v).get? j = if j = k then some v else m.get? j := by
  rw [put, dif_pos h]
  exact find?_putList _ _ _ _

theorem size_put (m : GoMap K V) (k : K) (v : V) (h : canPut m k) :
    (m.put k v).size = if m.has k = true then m.size else m.size + 1 := by
  rw [put, dif_pos h]
  simp only [size]
  rw [length_putList]
  simp only [mem_keys_iff]

theorem live_put (m : GoMap K V) (k : K) (v : V) (h : canPut m k) : (m.put k v).live = true := by
  rw [put, dif_pos h]

@[spec] theorem insert_spec (m : GoMap K V) (k : K) (v : V) :
    ⦃ m.live = true ∧ (m.has k = true ∨ m.size + 1 < 2 ^ 63) ⦄ m.insert k v
    ⦃ fun r => r.live = true ∧ (∀ j, r.get? j = if j = k then some v else m.get? j) ∧
        (m.has k = true → r.size = m.size) ∧ (m.has k = false → r.size = m.size + 1) ⦄ := by
  vcgen [insert]
  case vc1 hpre hnil => simp_all
  case vc2 hpre _ _ => exact live_put m k v hpre
  case vc3 hpre _ _ j => exact get?_put m k j v hpre
  case vc4 hpre _ _ hk => rw [size_put m k v hpre, if_pos hk]
  case vc5 hpre _ _ hk => rw [size_put m k v hpre, if_neg (by simp [hk])]
  case vc6 hpre _ hno => exact absurd hpre.2 hno

/-- Go `delete(m, k)`. It does nothing if `k` is not in the map, or the map is nil. -/
def erase (m : GoMap K V) (k : K) : GoMap K V :=
  ⟨m.entries.filter (·.1 != k),
    m.nodup.sublist (List.filter_sublist.map Prod.fst),
    m.live,
    fun h => by simp [m.nil_empty h],
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) m.size_lt⟩

theorem find?_filter_ne (l : List (K × V)) (k j : K) :
    ((l.filter (·.1 != k)).find? (·.1 == j)).map (·.2) =
      if j = k then none else (l.find? (·.1 == j)).map (·.2) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.filter_cons]
    by_cases he : e.1 = k
    · simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false, ih]
      by_cases hj : j = k
      · simp [hj]
      · rw [get?_cons]; simp [he, Ne.symm hj, hj]
    · have : (e.1 != k) = true := by simpa using he
      simp only [this, ite_true]
      rw [get?_cons, get?_cons, ih]
      by_cases hj : j = k <;> by_cases hej : e.1 = j <;> simp_all

@[simp, go_simp] theorem get?_erase (m : GoMap K V) (k j : K) :
    (m.erase k).get? j = if j = k then none else m.get? j := find?_filter_ne _ _ _

@[simp, go_simp] theorem live_erase (m : GoMap K V) (k : K) : (m.erase k).live = m.live := rfl

theorem length_filter_ne (l : List (K × V)) (hl : (l.map Prod.fst).Nodup) (k : K) :
    (l.filter (·.1 != k)).length = if k ∈ l.map Prod.fst then l.length - 1 else l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    have ih := ih hl.2
    rw [List.filter_cons]
    by_cases he : e.1 = k
    · subst he
      have hnot : e.1 ∉ l.map Prod.fst := hl.1
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ih, hnot, ite_false,
        List.map_cons, List.mem_cons, true_or, ite_true, List.length_cons]
      omega
    · have : (e.1 != k) = true := by simpa using he
      simp only [this, ite_true, List.length_cons, ih, List.map_cons, List.mem_cons]
      by_cases hk : k ∈ l.map Prod.fst
      · have : 0 < l.length := by
          cases l with
          | nil => simp at hk
          | cons _ _ => simp
        simp [hk]; omega
      · simp [hk, Ne.symm he]

theorem size_erase (m : GoMap K V) (k : K) :
    (m.erase k).size = if m.has k = true then m.size - 1 else m.size := by
  simp only [erase, size]
  rw [length_filter_ne _ m.nodup]
  simp only [mem_keys_iff]

/-- The entries in the order of a `range` loop: a permutation of the entries
that the proofs do not know. The compiled code uses `entries` (see
`orderImpl`), so the differential test can run it; it is a `placeholder`, so
`go2lean refute` does not decide with it. -/
def orderImpl (m : GoMap K V) : List (K × V) := placeholder "GoMap.order" fun _ => m.entries

@[implemented_by orderImpl]
noncomputable def order (m : GoMap K V) : List (K × V) :=
  Classical.choose (⟨m.entries, List.Perm.refl _⟩ : ∃ l : List (K × V), l.Perm m.entries)

theorem order_perm (m : GoMap K V) : m.order.Perm m.entries :=
  Classical.choose_spec (⟨m.entries, List.Perm.refl _⟩ : ∃ l : List (K × V), l.Perm m.entries)

/-- The entries of a `range` loop, as a slice: in the order `order`. -/
def orderSlice (m : GoMap K V) : Slice (K × V) :=
  ⟨m.order.toArray, by
    have := (order_perm m).length_eq
    have := m.size_lt
    simp only [List.size_toArray]; omega⟩

@[simp, go_simp] theorem size_orderSlice (m : GoMap K V) : m.orderSlice.size = m.size := by
  simp [orderSlice, Slice.size, size, (order_perm m).length_eq]

/-- A map literal `map[K]V{k1: v1, …}`. -/
def ofList (l : List (K × V)) : GoMap K V := l.foldl (fun m (k, v) => m.put k v) make

/-- The literal with no entries is the empty map (not nil). -/
@[simp, go_simp] theorem ofList_nil : (ofList [] : GoMap K V) = make := rfl

theorem get?_foldl_put (l : List (K × V)) : ∀ (m : GoMap K V), m.live = true →
    m.size + l.length < 2 ^ 63 → ∀ j,
    (l.foldl (fun m (k, v) => m.put k v) m).get? j = (l.reverse.lookup j).or (m.get? j) := by
  induction l with
  | nil => intro m _ _ j; simp
  | cons e l ih =>
    intro m hl hs j
    obtain ⟨k, v⟩ := e
    have hc : canPut m k := ⟨hl, Or.inr (by simp only [List.length_cons] at hs; omega)⟩
    simp only [List.foldl_cons]
    rw [ih (m.put k v) (live_put m k v hc) (by
      rw [size_put m k v hc]; simp only [List.length_cons] at hs; split <;> omega) j]
    rw [get?_put m k j v hc, List.reverse_cons, List.lookup_append, Option.or_assoc]
    congr 1
    simp only [List.lookup_cons, List.lookup_nil]
    by_cases h : j = k
    · subst h; simp
    · have hb : (j == k) = false := by simpa using h
      simp only [h, if_false, hb]
      rfl

/-- A lookup in a map literal: the last entry of the key, as Go keeps the
last of the entries of a key (`go vet` rejects a literal with two constant
keys that are equal). -/
@[simp, go_simp] theorem get?_ofList (l : List (K × V)) (h : l.length < 2 ^ 63) (j : K) :
    (ofList l).get? j = l.reverse.lookup j := by
  rw [ofList, get?_foldl_put l make rfl (by simpa using h) j]
  simp

end GoMap

end Go2Lean
