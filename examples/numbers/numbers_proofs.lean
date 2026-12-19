import examples.numbers.numbers_gen

open Go2Lean Std.WP

namespace examples.numbers

theorem Gcd.correct : Gcd.spec := by
  intro a b
  go_verify [Gcd]
go_spec Gcd.correct

theorem IsPrime.correct : IsPrime.spec := by
  intro n
  vcgen [IsPrime]
  all_goals (try go_auto)
  -- The loop is done, with n / i < i: a divisor d with d ≤ n / d is less
  -- than i, and the invariant says that no such d divides n.
  case vc9 =>
    go_norm
    rename_i d _ _ _ _ hd _ hinv
    obtain ⟨⟨hi2, _⟩, hall, hlt⟩ := hinv
    apply hall d ⟨hd.1, ?_⟩
    have hdd : d * d ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp hd.2
    have hii : n.toInt < i.toInt * i.toInt := (Int.ediv_lt_iff_lt_mul (by omega)).mp hlt
    false_or_by_contra
    have h1 : i.toInt * i.toInt ≤ d * d := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- A step: i does not divide n, so no d < i + 1 does.
  case vc15 =>
    go_norm
    rename_i mb q r _ hle _ _ _ _ _ _ _ hn hq hr hne hinv
    obtain ⟨hmb, ⟨hi2, hin⟩, hall, hret⟩ := hinv
    have hq2 : i.toInt * 2 ≤ n.toInt := by
      have : i.toInt * i.toInt ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp (hq ▸ hle)
      have : i.toInt * 2 ≤ i.toInt * i.toInt := Int.mul_le_mul_of_nonneg_left hi2 (by omega)
      omega
    have hb : (i.toInt + 1).bmod (2 ^ 64) = i.toInt + 1 := by
      apply Int.bmod_eq_of_le <;> omega
    rw [hb]
    refine ⟨by omega, ⟨by omega, by omega⟩, ?_, hret⟩
    intro d hd
    by_cases h : d < i.toInt
    · exact hall d ⟨hd.1, h⟩
    · have : d = i.toInt := by omega
      subst this
      omega
go_spec IsPrime.correct

theorem Isqrt.correct : Isqrt.spec := by
  intro n
  go_verify [Isqrt]
go_spec Isqrt.correct

end examples.numbers
