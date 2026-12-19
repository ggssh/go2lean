/-
Proofs of the contracts in Wordcount.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.wordcount.wordcount_gen

open Go2Lean Std.WP

namespace examples.wordcount

theorem Count.correct : Count.spec := by
  intro words
  vcgen [Count]
  -- One iteration: counts[w]++ for w = words[i].
  case vc10 =>
    go_norm
    rename_i mb m' hm hinv hlt _ _ _ _
    obtain ⟨hlive', hget, hsize1, hsize2⟩ := hm
    obtain ⟨hmb, ⟨hi0, hin⟩, hlive, hsz, hhas, hle, hpos⟩ := hinv
    have hw := hle i.toInt ⟨hi0, hlt⟩
    -- The old count of w is from 0 to i, so old + 1 does not overflow.
    have hadd : ((counts.get? words.data[i.toInt.toNat]!).getD default + 1 : Int64).toInt =
        ((counts.get? words.data[i.toInt.toNat]!).getD default).toInt + 1 := by
      have h1 : (1 : Int64).toInt = 1 := rfl
      rw [Int64.toInt_add, h1]
      exact Go2Lean.bmod_of_range (by omega) (by omega)
    refine ⟨by omega, ⟨by omega, by omega⟩, hlive', ?_, ?_, ?_, ?_⟩
    · by_cases hh : (counts.get? words.data[i.toInt.toNat]!).isSome = true
      · have := hsize1 hh; omega
      · have := hsize2 (by simpa using hh); omega
    · intro j ⟨hj0, hj⟩
      rw [hget]
      split
      · simp
      · rename_i hne
        have : j < i.toInt := by
          rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp hj) with h | h
          · exact h
          · subst h; exact absurd rfl hne
        exact hhas j ⟨hj0, this⟩
    · intro j ⟨hj0, hj⟩
      rw [hget]
      split
      · simp only [Option.getD_some, hadd]; omega
      · have := hle j ⟨hj0, hj⟩; omega
    · intro j ⟨hj0, hj⟩
      rw [hget]
      split
      · simp only [Option.getD_some, hadd]; omega
      · rename_i hne
        have : j < i.toInt := by
          rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp hj) with h | h
          · exact h
          · subst h; exact absurd rfl hne
        exact hpos j ⟨hj0, this⟩
  all_goals go_auto
go_spec Count.correct

theorem Total.correct : Total.spec := by
  intro counts
  go_verify [Total]
go_spec Total.correct

theorem StockTotal.correct : StockTotal.spec := by
  intro s
  go_verify [StockTotal]
go_spec StockTotal.correct

theorem NameRunes.correct : NameRunes.spec := by
  intro s
  go_verify [NameRunes]
go_spec NameRunes.correct

theorem EmptyIndex.correct : EmptyIndex.spec := by
  intro words extra
  go_verify [EmptyIndex]
go_spec EmptyIndex.correct

end examples.wordcount
