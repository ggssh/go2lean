/-
Proofs of the contracts in Funcs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.funcs.funcs_gen

open Go2Lean Std.WP

namespace examples.funcs

theorem Twice.correct : Twice.spec := by
  intro f x
  have h_f := fun a0 => GoM.triple_returns (f a0)
  go_verify [Twice]
go_spec Twice.correct

set_option maxHeartbeats 1000000 in
theorem Map.correct : Map.spec := by
  intro f a
  have h_f := fun a0 => GoM.triple_returns (f a0)
  vcgen [Map]
  all_goals (try go_fn_inst)
  -- The loop step: the new element is f(a[i]), the others did not change.
  case vc10 =>
    go_norm
    go_subst_toInt
    have hv := GoM.valueD_eq_of (d := (0 : Int64)) ‹f _ = pure _›
    refine ⟨by omega, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simp_all
    · intro k hk
      by_cases hki : k = i.toInt
      · subst hki
        simp_all
      · have hne : k.toNat ≠ i.toInt.toNat := by omega
        have hlt : k < i.toInt := by omega
        simp_all
  all_goals (go_norm <;> grind)
go_spec Map.correct

theorem AddAll.correct : AddAll.spec := by
  intro a n
  vcgen [AddAll]
  -- The function literal does not panic.
  case vc1 => simp
  -- The length of the result.
  case vc2 =>
    rename_i hpre s hs
    exact hs.1
  -- Each element: the result of Map at a[i] is a[i] + n, and it does not overflow.
  case vc3 =>
    rename_i hpre s hs i hi
    have hp := hpre i hi
    have h2 := hs.2 i hi
    simp only [GoM.valueD_pure, Int64.ofInt_toInt] at h2
    go_norm
    rw [h2]
go_spec AddAll.correct

theorem Adder.correct : Adder.spec := by
  intro n
  go_verify [Adder]
go_spec Adder.correct

theorem CountAbove.correct : CountAbove.spec := by
  intro a t
  go_verify [CountAbove]
go_spec CountAbove.correct

theorem SortByAge.correct : SortByAge.spec := by
  intro people
  go_verify [SortByAge]
go_spec SortByAge.correct

theorem SortStableByAge.correct : SortStableByAge.spec := by
  intro people
  go_verify [SortStableByAge]
go_spec SortStableByAge.correct

theorem SortDesc.correct : SortDesc.spec := by
  intro a
  go_verify [SortDesc]
go_spec SortDesc.correct

theorem SortStableDesc.correct : SortStableDesc.spec := by
  intro a
  go_verify [SortStableDesc]
go_spec SortStableDesc.correct

/-- The function that `sort.Search` calls is false and then true, because `a` is
sorted: if `x ≤ a[k1]`, then `x ≤ a[k2]` for `k1 ≤ k2`. -/
theorem FirstAtLeast.mono (a : Slice Int64) (x : Int64)
    (hs : ∀ i j : Int, (0 ≤ i ∧ i ≤ j) ∧ j < a.size → (a.at! i.toNat).toInt ≤ (a.at! j.toNat).toInt) :
    ∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < Int64.toInt a.len →
      GoM.valueD (do let l ← a.get (Int64.ofInt k1); pure (decide (x ≤ l))) false = true →
      GoM.valueD (do let l ← a.get (Int64.ofInt k2); pure (decide (x ≤ l))) false = true := by
  intro k1 k2 h1 h2 h3 hv
  simp only [Slice.toInt_len] at h3
  rw [Std.slice_get_ofInt a k1 h1 (by omega)] at hv
  rw [Std.slice_get_ofInt a k2 (by omega) h3]
  have := hs k1 k2 ⟨⟨h1, h2⟩, h3⟩
  simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
    decide_eq_true_eq] at hv ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem FirstAtLeast.correct : FirstAtLeast.spec := by
  intro a x
  vcgen [FirstAtLeast]
  -- The function that sort.Search calls does not panic for an index in range.
  case vc1 =>
    go_norm
    simp_all
  case vc2 =>
    go_norm
    omega
  case vc3 =>
    go_norm
    simp_all
  -- An index before the result: a[k] < x.
  case vc4 =>
    rename_i hsorted r hpost k hk
    have hl := Slice.toInt_len a
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨_, _, _, himp⟩ := hpost
    have key := (himp (FirstAtLeast.mono a x hsorted)).1 k hk.1 (by omega)
    rw [Std.slice_get_ofInt a k hk.1 (by omega)] at key
    simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
      decide_eq_false_iff_not, Slice.at!] at key
    omega
  -- The result: x ≤ a[result].
  case vc5 =>
    rename_i hsorted r hpost hlt
    have hl := Slice.toInt_len a
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨_, _, _, himp⟩ := hpost
    have key := (himp (FirstAtLeast.mono a x hsorted)).2 (by simpa using hlt)
    rw [Std.slice_get_ofInt a r.toInt (by omega) hlt] at key
    simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
      decide_eq_true_eq, Slice.at!] at key
    go_norm
    omega
go_spec FirstAtLeast.correct

theorem HasNegative.correct : HasNegative.spec := by
  intro a
  go_verify [HasNegative]
go_spec HasNegative.correct

theorem FirstNegative.correct : FirstNegative.spec := by
  intro a
  go_verify [FirstNegative]
go_spec FirstNegative.correct

theorem KeepNonNegative.correct : KeepNonNegative.spec := by
  intro a
  go_verify [KeepNonNegative]
go_spec KeepNonNegative.correct

theorem Compose.correct : Compose.spec := by
  intro f g x
  have h_f := fun a0 => GoM.triple_returns (f a0)
  have h_g := fun a0 => GoM.triple_returns (g a0)
  go_verify [Compose]
go_spec Compose.correct

theorem Double.correct : Double.spec := by
  intro x
  go_verify [Double]
go_spec Double.correct

theorem DoubleTwice.correct : DoubleTwice.spec := by
  intro x
  vcgen [DoubleTwice]
  -- Double does not panic, for each argument.
  case vc1 =>
    exact (GoM.ok_of_triple (Double.correct _) trivial).elim fun r hr => ⟨r, hr.1⟩
  -- The value of Double at x and at 2 * x.
  case vc2 =>
    rename_i hx r hr
    obtain ⟨v1, h1, p1⟩ := GoM.ok_of_triple (Double.correct x) trivial
    obtain ⟨v2, h2, p2⟩ := GoM.ok_of_triple (Double.correct v1) trivial
    simp only [Int64.ofInt_toInt, GoM.valueD_eq_of h1, GoM.valueD_eq_of h2] at hr
    go_norm
    have := p1 (by omega)
    have := p2 (by omega)
    omega
go_spec DoubleTwice.correct

theorem FirstNegativeIndex.correct : FirstNegativeIndex.spec := by
  intro a
  go_verify [FirstNegativeIndex]
go_spec FirstNegativeIndex.correct

theorem LastIndex.correct : LastIndex.spec := by
  intro a
  go_verify [LastIndex]
go_spec LastIndex.correct

theorem DoubleThenInc.correct : DoubleThenInc.spec := by
  intro x
  vcgen [DoubleThenInc]
  -- Double does not panic, for each argument.
  case vc1 =>
    exact (GoM.ok_of_triple (Double.correct _) trivial).elim fun r hr => ⟨r, hr.1⟩
  -- The function literal does not panic.
  case vc2 => simp
  -- The value of Double at x, and of the function literal at 2 * x.
  case vc3 =>
    rename_i hx r hr
    obtain ⟨v1, h1, p1⟩ := GoM.ok_of_triple (Double.correct x) trivial
    simp only [Int64.ofInt_toInt, GoM.valueD_eq_of h1, GoM.valueD_pure] at hr
    go_norm
    have := p1 (by omega)
    omega
go_spec DoubleThenInc.correct

theorem SortPeople.correct : SortPeople.spec := by
  intro people
  go_verify [SortPeople]
go_spec SortPeople.correct

theorem SortPeopleOldest.correct : SortPeopleOldest.spec := by
  intro people
  go_verify [SortPeopleOldest]
go_spec SortPeopleOldest.correct

theorem byAge.Len.correct : byAge.Len.spec := by
  intro a
  go_verify [byAge.Len]
go_spec byAge.Len.correct

theorem byAge.Swap.correct : byAge.Swap.spec := by
  intro a i j
  go_verify [byAge.Swap]
go_spec byAge.Swap.correct

theorem byAge.Less.correct : byAge.Less.spec := by
  intro a i j
  go_verify [byAge.Less]
go_spec byAge.Less.correct

theorem byOldest.Len.correct : byOldest.Len.spec := by
  intro a
  go_verify [byOldest.Len]
go_spec byOldest.Len.correct

theorem byOldest.Swap.correct : byOldest.Swap.spec := by
  intro a i j
  go_verify [byOldest.Swap]
go_spec byOldest.Swap.correct

theorem byOldest.Less.correct : byOldest.Less.spec := by
  intro a i j
  go_verify [byOldest.Less]
go_spec byOldest.Less.correct

theorem Oldest.correct : Oldest.spec := by
  intro people
  go_verify [Oldest]
go_spec Oldest.correct

theorem Youngest.correct : Youngest.spec := by
  intro people
  go_verify [Youngest]
go_spec Youngest.correct

theorem IsSortedDesc.correct : IsSortedDesc.spec := by
  intro a
  go_verify [IsSortedDesc]
go_spec IsSortedDesc.correct

theorem HasAges.correct : HasAges.spec := by
  intro people ages
  go_verify [HasAges]
go_spec HasAges.correct

theorem CompareAges.correct : CompareAges.spec := by
  intro a b
  go_verify [CompareAges]
go_spec CompareAges.correct

theorem OnePerAge.correct : OnePerAge.spec := by
  intro people
  go_verify [OnePerAge]
go_spec OnePerAge.correct

set_option maxHeartbeats 1000000 in
theorem FindAge.correct : FindAge.spec := by
  intro people age
  go_verify [FindAge]
go_spec FindAge.correct

end examples.funcs
