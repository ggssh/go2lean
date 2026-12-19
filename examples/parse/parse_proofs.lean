/-
Proofs of the contracts in Parse.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.parse.parse_gen

open Go2Lean Std.WP

namespace examples.parse

theorem Digit.correct : Digit.spec := by
  intro s
  go_verify [Digit]
go_spec Digit.correct

theorem DigitSum.correct : DigitSum.spec := by
  intro s
  vcgen [DigitSum]
  all_goals (try go_auto)
  -- A byte that is not a digit: ok is false, and not all bytes to i are digits.
  case vc6 =>
    go_norm
    rename_i c hc hlt hd hinv _ _ _ _ _
    subst hc
    obtain ⟨hmb, hi, hsum, hok, _⟩ := hinv
    refine ⟨by omega, by omega, by omega, ?_⟩
    constructor
    · intro h; exact h.elim
    · intro hall
      have := hall i.toInt ⟨by omega, by omega⟩
      omega
  -- A digit: all bytes to i + 1 are digits if all bytes to i are.
  case vc7 =>
    go_norm
    rename_i c hc hlt hd hinv _ _ _ _ _
    subst hc
    obtain ⟨hmb, hi, hsum, hok, _⟩ := hinv
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    rotate_left
    · intro h
      have hi0 : i.toInt = 0 := by omega
      rw [hi0] at hsum hd hlt ⊢
      omega
    constructor
    · intro h j hj
      by_cases hji : j < i.toInt
      · exact hok.mp h j ⟨hj.1, hji⟩
      · have : j = i.toInt := by omega
        subst this
        omega
    · intro hall
      exact hok.mpr fun j hj => hall j ⟨hj.1, by omega⟩
go_spec DigitSum.correct

theorem Describe.correct : Describe.spec := by
  intro err
  go_verify [Describe]
go_spec Describe.correct

theorem MustDigit.correct : MustDigit.spec := by
  intro s
  go_verify [MustDigit]
go_spec MustDigit.correct

theorem Vowels.correct : Vowels.spec := by
  intro s
  go_verify [Vowels]
go_spec Vowels.correct

end examples.parse
