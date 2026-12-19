/-
Proofs of the contracts in Collections.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.collections.collections_gen

open Go2Lean Std.WP

namespace examples.collections

theorem SortNames.correct : SortNames.spec := by
  intro names
  go_verify [SortNames]
go_spec SortNames.correct

theorem SortInts.correct : SortInts.spec := by
  intro a
  go_verify [SortInts]
go_spec SortInts.correct

theorem SortBytes.correct : SortBytes.spec := by
  intro a
  go_verify [SortBytes]
go_spec SortBytes.correct

theorem SortAll.correct : SortAll.spec := by
  intro T _ _ _ a
  go_verify [SortAll]
go_spec SortAll.correct

theorem SortWords.correct : SortWords.spec := by
  intro words
  go_verify [SortWords]
go_spec SortWords.correct

theorem Max.correct : Max.spec := by
  intro T _ _ _ a b
  vcgen [Max]
  · exact GoOrdered.le_of_lt ‹_›
  · exact GoOrdered.le_refl _
  · exact Or.inr rfl
  · exact GoOrdered.le_refl _
  · exact (GoOrdered.le_iff _ _).2 ‹_›
  · exact Or.inl rfl
go_spec Max.correct

theorem MaxName.correct : MaxName.spec := by
  intro a b
  go_verify [MaxName]
go_spec MaxName.correct

theorem HasName.correct : HasName.spec := by
  intro names name
  go_verify [HasName]
go_spec HasName.correct

theorem HasInt.correct : HasInt.spec := by
  intro a v
  go_verify [HasInt]
go_spec HasInt.correct

theorem IndexOf.correct : IndexOf.spec := by
  intro a v
  go_verify [IndexOf]
go_spec IndexOf.correct

theorem Equal.correct : Equal.spec := by
  intro a b
  go_verify [Equal]
go_spec Equal.correct

theorem CloneSet.correct : CloneSet.spec := by
  intro a x
  go_verify [CloneSet]
go_spec CloneSet.correct

theorem Reverse.correct : Reverse.spec := by
  intro a
  vcgen [Reverse]
  case vc1 r h => exact congrArg _ h.1
  case vc2 r h => exact h.2.1
  case vc3 r h i hi =>
    rw [h.1] at hi ⊢
    rw [h.2.2 i hi]
go_spec Reverse.correct

theorem InsertAt.correct : InsertAt.spec := by
  intro a i v
  vcgen [InsertAt]
  all_goals try simp only [natCast_eq_cast, Slice.ofList, List.size_toArray, List.length_cons,
    List.length_nil] at *
  all_goals try omega
  -- The model gives each element by its index: before i, at i, after i.
  case vc5 r h =>
    rw [h.2, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]
    rfl
  case vc6 r k hk h =>
    rw [h.2, ite_eq_left (by omega)]
  case vc7 r k hk h =>
    rw [h.2, ite_eq_right (by omega), ite_eq_right (by omega)]
    have : k.toNat - (0 + 1) = (k - 1).toNat := by omega
    rw [this]
go_spec InsertAt.correct

theorem InsertAll.correct : InsertAll.spec := by
  intro a i vs
  vcgen [InsertAll]
  all_goals try simp only [natCast_eq_cast] at *
  all_goals try omega
  case vc5 hpre r h k hk =>
    rw [h.2, ite_eq_right (by omega), ite_eq_left (by omega)]
    have : (i.toInt + k).toNat - i.toInt.toNat = k.toNat := by omega
    rw [this]
go_spec InsertAll.correct

theorem DeleteRange.correct : DeleteRange.spec := by
  intro a i j
  vcgen [DeleteRange]
  all_goals try simp only [natCast_eq_cast] at *
  all_goals try omega
  case vc5 r h k hk =>
    rw [h.2, ite_eq_left (by omega)]
  case vc6 r h k hk =>
    rw [h.2, ite_eq_right (by omega)]
    have : k.toNat + (j.toInt - i.toInt).toNat = (k + j.toInt - i.toInt).toNat := by omega
    rw [this]
go_spec DeleteRange.correct

theorem Pad.correct : Pad.spec := by
  intro a x y
  have h0 : (0 : Int64).toInt = 0 := by decide
  have h1 : (1 : Int64).toInt = 1 := by decide
  vcgen [Pad]
  all_goals try simp only [natCast_eq_cast, Slice.ofList, List.size_toArray, List.length_cons,
    List.length_nil, h0, h1, Slice.toInt_len, Int.toNat_zero, Nat.zero_add, Nat.reduceAdd,
    Int.reduceSub, Int.toNat_one, Nat.not_lt_zero, ite_false, Nat.sub_zero, Slice.size_eq,
    Int.toNat_natCast] at *
  all_goals try subst_vars
  all_goals try omega
  -- b0 is the copy of a, b1 = [x, x] ++ b0, b2 = [x] ++ b0, and b3 = b2 ++ [y].
  case vc11 b0 b1 b2 b3 hA hB hC hpre =>
    rw [hC.2, ite_eq_left (by omega), hB.2, hA.2, ite_eq_left (by omega)]
    rfl
  case vc12 b0 b1 b2 b3 hA hB hC hpre =>
    have e : ((b0.data.size : Int) + 1).toNat = b2.data.size := by omega
    rw [e, hC.2, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]
    rfl
  case vc13 b0 b1 b2 b3 k hA hB hC hpre hk =>
    have e : (k + 1).toNat = k.toNat + 1 := by omega
    rw [e, hC.2, ite_eq_left (by omega), hB.2, hA.2, ite_eq_right (by omega)]
    have e2 : k.toNat + 1 + 1 - 2 = k.toNat := by omega
    rw [e2]
go_spec Pad.correct

theorem CloneMap.correct : CloneMap.spec := by
  intro m k
  go_verify [CloneMap]
go_spec CloneMap.correct

theorem Merge.correct : Merge.spec := by
  intro dst src k
  vcgen [Merge]
  all_goals try simp only [natCast_eq_cast] at *
  case vc1 hpre => exact Or.inl hpre.1
  case vc2 hpre => omega
  case vc3 hpre r h => rw [h.1, hpre.1]
  case vc4 hpre r h => omega
  case vc5 hpre r h => omega
  -- A key of src has the value of src; another key keeps the value of dst.
  case vc6 hpre r h hk =>
    simp only [GoMap.find_eq, h.2.2 k]
    simp only [GoMap.has_eq, Option.isSome_iff_exists] at hk
    obtain ⟨v, hv⟩ := hk
    simp [hv]
  all_goals rename_i hpre r h hk
  all_goals have hn : src.get? k = none := by simpa [GoMap.has_eq] using hk
  · simp [GoMap.has_eq, h.2.2 k, hn]
  · simp [GoMap.find_eq, h.2.2 k, hn]
go_spec Merge.correct

theorem CompareNames.correct : CompareNames.spec := by
  intro a b
  go_verify [CompareNames]
go_spec CompareNames.correct

theorem CompareInts.correct : CompareInts.spec := by
  intro a b
  go_verify [CompareInts]
go_spec CompareInts.correct

theorem NameOr.correct : NameOr.spec := by
  intro name «def»
  vcgen [NameOr]
  case vc1 r h hn => simp [h.1, Slice.ofList, hn]
  case vc2 r h hn =>
    simp only [h.1, Slice.ofList, hn, Std.orList_cons, Std.orList_nil, ite_true]
    split <;> simp_all
go_spec NameOr.correct

theorem PortOr.correct : PortOr.spec := by
  intro port «def»
  have e0 : ∀ x : Int64, x = default ↔ x.toInt = 0 := fun x => by rw [← Int64.toInt_inj]; rfl
  have e80 : (80 : Int64).toInt = 80 := by decide
  vcgen [PortOr]
  all_goals rename_i r h hp
  all_goals simp only [h.1, Slice.ofList, Std.orList_cons, Std.orList_nil, e0, e80] at *
  all_goals simp_all
go_spec PortOr.correct

theorem Largest.correct : Largest.spec := by
  intro a
  go_verify [Largest]
go_spec Largest.correct

theorem Smallest.correct : Smallest.spec := by
  intro a
  go_verify [Smallest]
go_spec Smallest.correct

theorem Sorted.correct : Sorted.spec := by
  intro a
  go_verify [Sorted]
go_spec Sorted.correct

theorem Find.correct : Find.spec := by
  intro a v
  go_verify [Find]
go_spec Find.correct

theorem Positions.correct : Positions.spec := by
  intro a x names name
  go_verify [Positions]
go_spec Positions.correct

theorem CompareSlices.correct : CompareSlices.spec := by
  intro a b
  go_verify [CompareSlices]
go_spec CompareSlices.correct

theorem Dedup.correct : Dedup.spec := by
  intro a
  go_verify [Dedup]
go_spec Dedup.correct

theorem Join2.correct : Join2.spec := by
  intro a b
  go_verify [Join2]
go_spec Join2.correct

theorem Tile.correct : Tile.spec := by
  intro a n
  vcgen [Tile]
  -- The length of the result fits in an int: len(a) * n < 10^6 * 256.
  case vc2 =>
    go_norm
    have h2 : n.toNat < 256 := UInt8.toNat_lt n
    rename_i h1 _
    have h1 : a.data.size < 1000000 := Int.ofNat_lt.mp h1
    rw [Int.toNat_natCast]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)) (by decide)
  all_goals go_auto
go_spec Tile.correct

section
-- The elements of the slice literal that slices.Replace inserts.
attribute [local simp, local go_simp] Slice.ofList_data_size Slice.ofList_data_getElem!

theorem ReplaceRange.correct : ReplaceRange.spec := by
  intro a i j
  vcgen [ReplaceRange]
  -- The two new elements: the spec of slices.Replace at i and i + 1.
  case vc7 =>
    go_norm
    obtain ⟨_, h⟩ : _ ∧ ∀ k : Nat, _ := by assumption
    have := h i.toInt.toNat
    simpa using this
  case vc8 =>
    go_norm
    obtain ⟨_, h⟩ : _ ∧ ∀ k : Nat, _ := by assumption
    have := h (i.toInt.toNat + 1)
    have e : (i.toInt + 1).toNat = i.toInt.toNat + 1 := by omega
    rw [e]
    generalize i.toInt.toNat = n at this ⊢
    have hn : ¬ (n + 1 < n) := by omega
    simpa [hn] using this
  all_goals go_auto
go_spec ReplaceRange.correct

end

theorem Grow.correct : Grow.spec := by
  intro a
  go_verify [Grow]
go_spec Grow.correct

theorem ClipFirst.correct : ClipFirst.spec := by
  intro a
  go_verify [ClipFirst]
go_spec ClipFirst.correct

theorem Less.correct : Less.spec := by
  intro x y
  go_verify [Less]
go_spec Less.correct

theorem SameMap.correct : SameMap.spec := by
  intro a b k
  go_verify [SameMap]
go_spec SameMap.correct

theorem SameKeys.correct : SameKeys.spec := by
  intro a b k
  go_verify [SameKeys]
go_spec SameKeys.correct

theorem PruneNegative.correct : PruneNegative.spec := by
  intro m k
  vcgen [PruneNegative]
  -- The spec of maps.DeleteFunc at k: the entry stays if it is not negative.
  all_goals try go_auto
  all_goals
    go_norm
    obtain ⟨_, _, h⟩ : _ ∧ _ ∧ ∀ k : GoString, _ := by assumption
    simp only [h k] at *
    clear h
    cases hm : m.get? k with
    | none => simp_all
    | some v => by_cases hv : v.toInt < 0 <;> simp_all [Option.filter] <;> omega
go_spec PruneNegative.correct

theorem SortedKeys.correct : SortedKeys.spec := by
  intro m
  go_verify [SortedKeys]
go_spec SortedKeys.correct

theorem KeyCount.correct : KeyCount.spec := by
  intro m
  go_verify [KeyCount]
go_spec KeyCount.correct

theorem SortedValues.correct : SortedValues.spec := by
  intro m
  go_verify [SortedValues]
go_spec SortedValues.correct

theorem ValueCount.correct : ValueCount.spec := by
  intro m
  go_verify [ValueCount]
go_spec ValueCount.correct

theorem SortedCopy.correct : SortedCopy.spec := by
  intro a
  go_verify [SortedCopy]
go_spec SortedCopy.correct

theorem CopyAll.correct : CopyAll.spec := by
  intro a
  go_verify [CopyAll]
go_spec CopyAll.correct

theorem KeysByValue.correct : KeysByValue.spec := by
  intro m
  vcgen [KeysByValue]
  all_goals (try go_nodeep go_fn_inst)
  -- The comparison returns: cmp.Or of two values.
  all_goals try (simp only [Std.cmpOr, pure_bind]; exact GoM.returns_pure _)
  go_vcs
go_spec KeysByValue.correct

theorem ValuesDesc.correct : ValuesDesc.spec := by
  intro m
  go_verify [ValuesDesc]
go_spec ValuesDesc.correct

theorem Descending.correct : Descending.spec := by
  intro a
  go_verify [Descending]
go_spec Descending.correct

end examples.collections
