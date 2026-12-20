/-
Properties of decimal uint64 text, used by the go-humanize corpus (#613).
These concern unsigned integer conversion only. Reading the same digits
as a float can round, even when it succeeds.
-/
import Go2Lean.StringsMore

namespace Go2Lean
namespace Strconv

/-- A nonempty decimal numeral fits in k digits exactly below 10^k.
The positive k accounts for the one digit used to write zero. -/
theorem natDigits_length_le_iff (n k : Nat) (hk : 0 < k) :
    (natDigits n).length ≤ k ↔ n < 10 ^ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [natDigits]
    split
    · rename_i hn
      have hp : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      rw [Nat.pow_succ]
      simp only [List.length_cons, List.length_nil]
      omega
    · rename_i hn
      rw [List.length_append, List.length_singleton, Nat.succ_le_succ_iff, Nat.pow_succ]
      cases k with
      | zero =>
        have h := (natDigits_spec (n / 10)).1
        simp [h, hn]
      | succ k =>
        rw [ih (n / 10) (by omega), Nat.div_lt_iff_lt_mul (by decide)]

/-- The decimal alphabet is exactly the ten ASCII digits. -/
theorem digitVal_lt_ten (c : UInt8) :
    digitVal c < 10 ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold digitVal
  repeat' first | omega | split

theorem formatUint_ten_data (u : UInt64) :
    (formatUint u 10).data.toList = natDigits u.toNat := by
  rw [formatUint_data u 10 (by decide)]
  exact digitsIn_ten u.toNat

/-- Go [FormatUint](https://github.com/golang/go/blob/go1.24.11/src/strconv/itoa.go#L14-L20)
writes one to twenty ASCII digits in base ten. Reading that text with
[ParseUint](https://github.com/golang/go/blob/go1.24.11/src/strconv/atoi.go#L70-L171)
returns the original number with no error. -/
theorem decimal_formatUint (u : UInt64) :
    let s := formatUint u 10
    1 ≤ s.size ∧ s.size ≤ 20 ∧
      (∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
      parseUint s 10 64 = (u, none) := by
  have ht : (formatUint u 10).size = (natDigits u.toNat).length := by
    rw [← formatUint_ten_data, Array.length_toList]
  obtain ⟨hne, hd, _⟩ := natDigits_spec u.toNat
  refine ⟨ht.symm ▸ List.length_pos_iff.mpr hne, ?_, ?_, (formatUint_spec u 10 (by decide)).2.2⟩
  · rw [ht, natDigits_length_le_iff _ _ (by decide)]
    exact Nat.lt_of_lt_of_le u.toNat_lt (by decide)
  · rw [formatUint_ten_data]
    exact fun c hc => (digitVal_lt_ten c).mp (hd c hc).1

end Strconv

/-- The decimal round trip for the two Go calls, including both error paths. -/
theorem Std.strconvUint_decimal_roundTrip (u : UInt64) :
    (do let s ← strconvFormatUint u 10
        strconvParseUint s 10 64) = .ok (u, none) := by
  change Except.ok (ε := GoError) (Strconv.parseUint (Strconv.formatUint u 10) 10 64) = _
  rw [(Strconv.decimal_formatUint u).2.2.2]

end Go2Lean
