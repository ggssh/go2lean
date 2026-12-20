/-
Models of `maps.Equal`, `maps.EqualFunc` and `maps.DeleteFunc` (issues #45
and #60).

| Go | Model |
|---|---|
| `maps.Equal(m1, m2)` | `Std.mapsEqual`: the same keys, with equal values |
| `maps.EqualFunc(m1, m2, eq)` | `Std.mapsEqualFunc`: Go's loop over `m1`, in the order of `range` |
| `maps.DeleteFunc(m, del)` | `Std.mapsDeleteFunc` (in-out): Go's loop over `m`, in the order of `range` |

`EqualFunc` and `DeleteFunc` call the function in the order of a `range`
loop over the map (`GoMap.order`), which the proofs do not know, as Go
does. Their specs have the hypothesis that each call returns a value.
-/
import Go2Lean.Funcs

open Std.WP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Go2Lean

namespace GoMap

variable {K V : Type} [DecidableEq K]

theorem find?_key_of_mem (l : List (K × V)) (hnd : (l.map Prod.fst).Nodup) (e : K × V) (he : e ∈ l) :
    (l.find? (·.1 == e.1)).map (·.2) = some e.2 := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    by_cases hx : x.1 = e.1
    · have hxe : x = e := by
        rcases List.mem_cons.1 he with h | h
        · exact h.symm
        · exact absurd (List.mem_map.2 ⟨e, h, hx.symm⟩ |> fun h' => by rw [hx] at hnd; exact h') hnd.1
      subst hxe
      simp
    · have : (x.1 == e.1) = false := by simpa using hx
      simp only [this]
      rcases List.mem_cons.1 he with h | h
      · exact absurd (h ▸ rfl) hx
      · exact ih hnd.2 h

/-- An entry of the map is what `get?` gives for its key. -/
theorem get?_of_mem (m : GoMap K V) (e : K × V) (he : e ∈ m.entries) : m.get? e.1 = some e.2 :=
  find?_key_of_mem m.entries m.nodup e he

/-- What `get?` gives is an entry of the map. -/
theorem mem_of_get? (m : GoMap K V) (k : K) (v : V) (h : m.get? k = some v) : (k, v) ∈ m.entries := by
  unfold get? at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hk := List.find?_some he
  have hm := List.mem_of_find?_eq_some he
  have : e.1 = k := by simpa using hk
  rw [← this]
  exact hm

theorem get?_eq_some_iff (m : GoMap K V) (k : K) (v : V) : m.get? k = some v ↔ (k, v) ∈ m.entries :=
  ⟨mem_of_get? m k v, fun h => get?_of_mem m (k, v) h⟩

theorem get?_eq_none_iff (m : GoMap K V) (k : K) : m.get? k = none ↔ k ∉ m.entries.map Prod.fst := by
  constructor
  · intro h hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    rw [get?_of_mem m e he] at h
    cases h
  · intro h
    cases hg : m.get? k with
    | none => rfl
    | some v => exact absurd (List.mem_map.2 ⟨(k, v), mem_of_get? m k v hg, rfl⟩) h

/-- Delete each key of a list. -/
def eraseAll (m : GoMap K V) (ks : List K) : GoMap K V := ks.foldl GoMap.erase m

theorem get?_eraseAll (m : GoMap K V) (ks : List K) (j : K) :
    (eraseAll m ks).get? j = if j ∈ ks then none else m.get? j := by
  induction ks generalizing m with
  | nil => simp [eraseAll]
  | cons k ks ih =>
    simp only [eraseAll, List.foldl_cons] at ih ⊢
    rw [ih, get?_erase]
    by_cases h1 : j ∈ ks
    · simp [h1]
    · by_cases h2 : j = k
      · simp [h2]
      · simp [h1, h2]

theorem live_eraseAll (m : GoMap K V) (ks : List K) : (eraseAll m ks).live = m.live := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih => simp only [eraseAll, List.foldl_cons] at ih ⊢; rw [ih, live_erase]

theorem size_eraseAll (m : GoMap K V) (ks : List K) : (eraseAll m ks).size ≤ m.size := by
  induction ks generalizing m with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [eraseAll, List.foldl_cons] at ih ⊢
    refine Nat.le_trans (ih _) ?_
    rw [size_erase]; split <;> omega

end GoMap

namespace Std

variable {K V V1 V2 : Type} [DecidableEq K]

/-! ## Equal -/

/-- [Go 1.24.11, src/maps/maps.go:17–27](https://github.com/golang/go/blob/go1.24.11/src/maps/maps.go#L17-L27)
Exact when equality on keys and values agrees with Go.

Go `maps.Equal(m1, m2)`: the same length, and each entry of `m1` is in
`m2`. A nil map and an empty map are equal. -/
def mapsEqual [DecidableEq V] (m1 m2 : GoMap K V) : GoM Bool :=
  pure (decide (m1.size = m2.size ∧ ∀ e ∈ m1.entries, m2.get? e.1 = some e.2))

theorem equal_iff (m1 m2 : GoMap K V) :
    (m1.size = m2.size ∧ ∀ e ∈ m1.entries, m2.get? e.1 = some e.2) ↔ ∀ k, m1.get? k = m2.get? k := by
  have hk1 : (m1.entries.map Prod.fst).length = m1.size := by simp [GoMap.size]
  have hk2 : (m2.entries.map Prod.fst).length = m2.size := by simp [GoMap.size]
  constructor
  · rintro ⟨hs, he⟩ k
    cases h1 : m1.get? k with
    | some v => exact (he (k, v) (GoMap.mem_of_get? m1 k v h1)).symm
    | none =>
      cases h2 : m2.get? k with
      | none => rfl
      | some w =>
        exfalso
        have hn1 := (GoMap.get?_eq_none_iff m1 k).1 h1
        have hin2 : k ∈ m2.entries.map Prod.fst := List.mem_map.2 ⟨(k, w), GoMap.mem_of_get? m2 k w h2, rfl⟩
        have hsub : m1.entries.map Prod.fst ⊆ (m2.entries.map Prod.fst).erase k := by
          intro x hx
          obtain ⟨e, he1, rfl⟩ := List.mem_map.1 hx
          have hxk : e.1 ≠ k := fun h => hn1 (h ▸ hx)
          refine (List.mem_erase_of_ne hxk).2 ?_
          exact List.mem_map.2 ⟨(e.1, e.2), GoMap.mem_of_get? m2 e.1 e.2 (he e he1), rfl⟩
        have := List.Nodup.length_le_of_subset m1.nodup hsub
        rw [List.length_erase_of_mem hin2] at this
        have hpos : 0 < (m2.entries.map Prod.fst).length := List.length_pos_of_mem hin2
        omega
  · intro h
    have hsub : ∀ (a b : GoMap K V), (∀ k, a.get? k = b.get? k) →
        a.entries.map Prod.fst ⊆ b.entries.map Prod.fst := by
      intro a b hab x hx
      have : a.get? x ≠ none := fun hn => (GoMap.get?_eq_none_iff a x).1 hn hx
      rw [hab] at this
      exact Classical.byContradiction fun hno => this ((GoMap.get?_eq_none_iff b x).2 hno)
    have l1 := List.Nodup.length_le_of_subset m1.nodup (hsub m1 m2 h)
    have l2 := List.Nodup.length_le_of_subset m2.nodup (hsub m2 m1 (fun k => (h k).symm))
    refine ⟨by omega, fun e he => ?_⟩
    rw [← h]
    exact GoMap.get?_of_mem m1 e he

/-- `maps.Equal`: true if the maps have the same keys, with equal values. -/
@[spec] theorem mapsEqual_spec [DecidableEq V] (m1 m2 : GoMap K V) :
    ⦃ True ⦄ mapsEqual m1 m2 ⦃ fun r => r = true ↔ ∀ k, m1.get? k = m2.get? k ⦄ :=
  triple_pure (by rw [decide_eq_true_eq]; exact equal_iff m1 m2)

/-- Maps of the same length, where each key of `m1` is in `m2`, have the
same keys. -/
theorem isSome_eq_of_sub (m1 : GoMap K V1) (m2 : GoMap K V2) (hs : m1.size = m2.size)
    (h : ∀ k v1, m1.get? k = some v1 → ∃ v2, m2.get? k = some v2) (k : K) :
    (m1.get? k).isSome = (m2.get? k).isSome := by
  have hk1 : (m1.entries.map Prod.fst).length = m1.size := by simp [GoMap.size]
  have hk2 : (m2.entries.map Prod.fst).length = m2.size := by simp [GoMap.size]
  cases h1 : m1.get? k with
  | some v => obtain ⟨w, hw⟩ := h k v h1; simp [hw]
  | none =>
    cases h2 : m2.get? k with
    | none => rfl
    | some w =>
      exfalso
      have hn1 := (GoMap.get?_eq_none_iff m1 k).1 h1
      have hin2 : k ∈ m2.entries.map Prod.fst := List.mem_map.2 ⟨(k, w), GoMap.mem_of_get? m2 k w h2, rfl⟩
      have hsub : m1.entries.map Prod.fst ⊆ (m2.entries.map Prod.fst).erase k := by
        intro x hx
        obtain ⟨e, he1, rfl⟩ := List.mem_map.1 hx
        have hxk : e.1 ≠ k := fun h => hn1 (h ▸ hx)
        refine (List.mem_erase_of_ne hxk).2 ?_
        obtain ⟨v2, hv2⟩ := h e.1 e.2 (GoMap.get?_of_mem m1 e he1)
        exact List.mem_map.2 ⟨(e.1, v2), GoMap.mem_of_get? m2 e.1 v2 hv2, rfl⟩
      have := List.Nodup.length_le_of_subset m1.nodup hsub
      rw [List.length_erase_of_mem hin2] at this
      have hpos := List.length_pos_of_mem hin2
      omega

/-! ## EqualFunc -/

/-- Go's loop of `maps.EqualFunc`: for each entry `(k, v1)`, `m2[k]` is
there and `eq(v1, m2[k])`, until one is not. -/
def eqFuncM (m2 : GoMap K V2) (eq : V1 → V2 → GoM Bool) : List (K × V1) → GoM Bool
  | [] => pure true
  | e :: es => match m2.get? e.1 with
    | none => pure false
    | some v2 => do if (← eq e.2 v2) then eqFuncM m2 eq es else pure false

open Classical in
theorem eqFuncM_ok (m2 : GoMap K V2) (eq : V1 → V2 → GoM Bool) (l : List (K × V1))
    (h : ∀ e ∈ l, ∀ v2, m2.get? e.1 = some v2 → (eq e.2 v2).Returns) :
    eqFuncM m2 eq l = pure (decide (∀ e ∈ l, ∃ v2, m2.get? e.1 = some v2 ∧ GoM.valueD (eq e.2 v2) false = true)) := by
  induction l with
  | nil => simp [eqFuncM]
  | cons e es ih =>
    have ih := ih (fun x hx v hv => h x (List.mem_cons_of_mem _ hx) v hv)
    simp only [eqFuncM]
    split
    · rename_i hn
      simp only [pure, Except.pure]
      congr 1
      symm; simp only [decide_eq_false_iff_not, Classical.not_forall]
      exact ⟨e, List.mem_cons_self, fun ⟨v2, hv, _⟩ => by rw [hn] at hv; cases hv⟩
    · rename_i v2 hv
      obtain ⟨b, hb⟩ := h e List.mem_cons_self v2 hv
      have hbv : GoM.valueD (eq e.2 v2) false = b := GoM.valueD_eq_of hb
      simp only [hb, bind, Except.bind]
      cases b with
      | true =>
        simp only [↓reduceIte, ih, pure, Except.pure]
        congr 1
        simp only [decide_eq_decide, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun h' => ⟨⟨v2, hv, hbv⟩, h'⟩, fun h' => h'.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        congr 1
        symm; simp only [decide_eq_false_iff_not, Classical.not_forall]
        refine ⟨e, List.mem_cons_self, fun ⟨w, hw, hwv⟩ => ?_⟩
        rw [hv] at hw; cases hw
        rw [hbv] at hwv; cases hwv

/-- [Go 1.24.11, src/maps/maps.go:31–41](https://github.com/golang/go/blob/go1.24.11/src/maps/maps.go#L31-L41)
Assumes a pure total comparison independent of traversal order.

Go `maps.EqualFunc(m1, m2, eq)`: the same length, and for each entry
`(k, v1)` of `m1` in the order of `range`, `m2[k]` is there and
`eq(v1, m2[k])` is true. -/
def mapsEqualFunc (m1 : GoMap K V1) (m2 : GoMap K V2) (eq : V1 → V2 → GoM Bool) : GoM Bool :=
  if m1.size = m2.size then eqFuncM m2 eq m1.order else pure false

/-- `maps.EqualFunc`: true if the lengths are equal and each key of `m1` is
in `m2`, with `eq` true of the two values. -/
@[spec] theorem mapsEqualFunc_spec (m1 : GoMap K V1) (m2 : GoMap K V2) (eq : V1 → V2 → GoM Bool) :
    ⦃ ∀ k v1 v2, m1.get? k = some v1 → m2.get? k = some v2 → (eq v1 v2).Returns ⦄ mapsEqualFunc m1 m2 eq
    ⦃ fun r => (r = true ↔ m1.size = m2.size ∧
        ∀ k v1, m1.get? k = some v1 → ∃ v2, m2.get? k = some v2 ∧ GoM.valueD (eq v1 v2) false = true) ∧
      (r = true → ∀ k, (m1.get? k).isSome = (m2.get? k).isSome) ⦄ := by
  refine triple_of fun hp => ?_
  have hboth : ∀ r : Bool, (r = true ↔ m1.size = m2.size ∧
      ∀ k v1, m1.get? k = some v1 → ∃ v2, m2.get? k = some v2 ∧ GoM.valueD (eq v1 v2) false = true) →
      (r = true ↔ m1.size = m2.size ∧
        ∀ k v1, m1.get? k = some v1 → ∃ v2, m2.get? k = some v2 ∧ GoM.valueD (eq v1 v2) false = true) ∧
      (r = true → ∀ k, (m1.get? k).isSome = (m2.get? k).isSome) := by
    intro r hr
    refine ⟨hr, fun ht k => ?_⟩
    obtain ⟨hs, h⟩ := hr.1 ht
    exact isSome_eq_of_sub m1 m2 hs (fun k v1 h1 => (h k v1 h1).imp fun _ h' => h'.1) k
  have hmem : ∀ e, e ∈ m1.order ↔ m1.get? e.1 = some e.2 := fun e => by
    rw [(GoMap.order_perm m1).mem_iff, GoMap.get?_eq_some_iff]
  by_cases hs : m1.size = m2.size
  · have hx : mapsEqualFunc m1 m2 eq = pure (decide (∀ e ∈ m1.order, ∃ v2, m2.get? e.1 = some v2 ∧
        GoM.valueD (eq e.2 v2) false = true)) := by
      simp only [mapsEqualFunc, hs, ↓reduceIte]
      exact eqFuncM_ok m2 eq _ (fun e he v2 hv => hp e.1 e.2 v2 ((hmem e).1 he) hv)
    refine ⟨_, hx, hboth _ ?_⟩
    simp only [decide_eq_true_eq, hs, true_and]
    constructor
    · intro h k v1 h1; exact h (k, v1) ((hmem _).2 h1)
    · intro h e he; exact h e.1 e.2 ((hmem e).1 he)
  · have hx : mapsEqualFunc m1 m2 eq = pure false := by simp only [mapsEqualFunc, hs, ↓reduceIte]
    exact ⟨false, hx, hboth _ (by simp [hs])⟩

/-! ## DeleteFunc -/

/-- Go's loop of `maps.DeleteFunc`: the keys where `del` is true, for each
entry in order. -/
def delKeysM (del : K → V → GoM Bool) : List (K × V) → GoM (List K)
  | [] => pure []
  | e :: es => do
    let b ← del e.1 e.2
    let r ← delKeysM del es
    pure (if b then e.1 :: r else r)

theorem delKeysM_ok (del : K → V → GoM Bool) (l : List (K × V)) (h : ∀ e ∈ l, (del e.1 e.2).Returns) :
    delKeysM del l = pure ((l.filter (fun e => GoM.valueD (del e.1 e.2) false)).map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    have hbv : GoM.valueD (del e.1 e.2) false = b := GoM.valueD_eq_of hb
    simp only [delKeysM, hb, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), bind, Except.bind,
      pure, Except.pure, List.filter_cons]
    cases b <;> rfl

/-- [Go 1.24.11, src/maps/maps.go:69–75](https://github.com/golang/go/blob/go1.24.11/src/maps/maps.go#L69-L75)
Assumes a pure total predicate independent of traversal order.

Go `maps.DeleteFunc(m, del)`: deletes each entry where `del` is true. It
calls `del` on each entry, in the order of `range`. The map is in-out. -/
def mapsDeleteFunc (m : GoMap K V) (del : K → V → GoM Bool) : GoM (GoMap K V) := do
  let ks ← delKeysM del m.order
  pure (GoMap.eraseAll m ks)

/-- `maps.DeleteFunc`: the value of a key is there if it was, and `del` of it
is false. -/
@[spec] theorem mapsDeleteFunc_spec (m : GoMap K V) (del : K → V → GoM Bool) :
    ⦃ ∀ k v, m.get? k = some v → (del k v).Returns ⦄ mapsDeleteFunc m del
    ⦃ fun r => r.live = m.live ∧ r.size ≤ m.size ∧
        ∀ k, r.get? k = (m.get? k).filter (fun v => !GoM.valueD (del k v) false) ⦄ := by
  refine triple_of fun hp => ?_
  have hmem : ∀ e, e ∈ m.order ↔ m.get? e.1 = some e.2 := fun e => by
    rw [(GoMap.order_perm m).mem_iff, GoMap.get?_eq_some_iff]
  have hok := delKeysM_ok del m.order (fun e he => hp e.1 e.2 ((hmem e).1 he))
  refine ⟨_, by simp only [mapsDeleteFunc, hok, bind, Except.bind]; rfl,
    GoMap.live_eraseAll _ _, GoMap.size_eraseAll _ _, fun k => ?_⟩
  rw [GoMap.get?_eraseAll]
  cases hk : m.get? k with
  | none => simp
  | some v =>
    have hin : (k ∈ (m.order.filter (fun e => GoM.valueD (del e.1 e.2) false)).map Prod.fst) ↔
        GoM.valueD (del k v) false = true := by
      simp only [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨e, ⟨he, hd⟩, rfl⟩
        have := (hmem e).1 he
        rw [hk] at this
        cases this
        exact hd
      · intro hd
        exact ⟨(k, v), ⟨(hmem (k, v)).2 hk, hd⟩, rfl⟩
    by_cases hd : GoM.valueD (del k v) false = true
    · rw [if_pos (hin.2 hd), Option.filter_some]
      simp [hd]
    · have : ¬ (k ∈ (m.order.filter (fun e => GoM.valueD (del e.1 e.2) false)).map Prod.fst) :=
        fun h => hd (hin.1 h)
      simp only [this, ↓reduceIte, Option.filter_some]
      simp [hd]

end Std

end Go2Lean
