/-
The whole-number path of go-humanize ParseBytes multiplies a count by
the unit size and checks the high word of math/bits.Mul64 (#613).
-/
import Go2Lean.Gen.Bits
import Go2Lean.DecimalUnits

namespace Go2Lean.Bits

private theorem low32 (u : UInt64) :
    (u &&& 4294967295).toNat = u.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod u.toNat 32

private theorem high32 (u : UInt64) :
    (u >>> 32).toNat = u.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- Expand the product of two pairs of 32-bit limbs. -/
private theorem expand (a b c d : Nat) :
    (a + 2 ^ 32 * b) * (c + 2 ^ 32 * d) =
      a * c + 2 ^ 32 * (b * c + a * d) + 2 ^ 64 * (b * d) := by
  grind

/-- Go [math/bits.Mul64](https://github.com/golang/go/blob/go1.24.11/src/math/bits/bits.go#L525-L548)
splits the product of the two unsigned values into its high and low words. -/
theorem Mul64_eq (u v : UInt64) :
    Mul64 u v = .ok (UInt64.ofNat (u.toNat * v.toNat / 2 ^ 64), u * v) := by
  let a := u.toNat % 2 ^ 32
  let b := u.toNat / 2 ^ 32
  let c := v.toNat % 2 ^ 32
  let d := v.toNat / 2 ^ 32
  have hp : u.toNat * v.toNat = a * c + 2 ^ 32 * (b * c + a * d) + 2 ^ 64 * (b * d) := by
    simpa only [a, b, c, d, Nat.mod_add_div] using expand a b c d
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  have ha : a ≤ 2 ^ 32 - 1 := by unfold a; omega
  have hb : b ≤ 2 ^ 32 - 1 := by unfold b; omega
  have hc : c ≤ 2 ^ 32 - 1 := by unfold c; omega
  have hd : d ≤ 2 ^ 32 - 1 := by unfold d; omega
  -- Each limb product leaves room for the carries in the generated code.
  have hac := Nat.mul_le_mul ha hc
  have hbc := Nat.mul_le_mul hb hc
  have had := Nat.mul_le_mul ha hd
  have hbd := Nat.mul_le_mul hb hd
  simp only [Mul64, pure, Except.pure]
  congr 2
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, high32, low32, UInt64.toNat_mul, UInt64.toNat_ofNat']
  simp only [a, b, c, d] at hp hac hbc had hbd
  omega

theorem Mul64_of_lt (u v : UInt64) (h : u.toNat * v.toNat < 2 ^ 64) :
    Mul64 u v = .ok (0, u * v) := by
  rw [Mul64_eq, Nat.div_eq_of_lt h]
  rfl

theorem Mul64_one (u : UInt64) : Mul64 u 1 = .ok (0, u) := by
  rw [Mul64_of_lt, UInt64.mul_one]
  simpa only [UInt64.toNat_one, Nat.mul_one] using u.toNat_lt

/-- The high word is exactly the overflow check used by ParseBytes. -/
theorem Mul64_high_zero_iff (u v hi lo : UInt64) (h : Mul64 u v = .ok (hi, lo)) :
    hi = 0 ↔ u.toNat * v.toNat < 2 ^ 64 := by
  rw [Mul64_eq] at h
  cases h
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  have hp := Nat.mul_le_mul (show u.toNat ≤ 2 ^ 64 - 1 by omega)
    (show v.toNat ≤ 2 ^ 64 - 1 by omega)
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_zero]
  omega

/-- Once a unit multiplier is known, the high-word check accepts exactly
the whole counts whose product fits. No floating-point rounding is used
to compute the scaled value. -/
theorem scale_whole_decimal (u factor : UInt64) :
    (do let (n, err) ← (Std.strconvFormatUint u 10 >>= Std.parseWholeDigits)
        if err.isSome then return none
        let (hi, lo) ← Mul64 n factor
        return if hi = 0 then some lo else none) =
    .ok (if u.toNat * factor.toNat < 2 ^ 64 then some (u * factor) else none) := by
  rw [Std.parseWholeDecimal]
  change (do let (hi, lo) ← Mul64 u factor
             return if hi = 0 then some lo else none) = _
  have prod := Mul64_eq u factor
  rw [prod]
  simp only [← Mul64_high_zero_iff _ _ _ _ prod]
  rfl

end Go2Lean.Bits
