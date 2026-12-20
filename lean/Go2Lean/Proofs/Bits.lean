/-
Proofs of the contracts in Bits.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Go2Lean.Gen.Bits
import Go2Lean.WholeUnits

open Go2Lean Std.WP

namespace Go2Lean.Bits

/-! The bounds of the entries of the tables. The kernel checks each entry. -/

theorem len8tab_le : ∀ i : Nat, ((len8tab.data[i]! : UInt8)).toNat ≤ 8 :=
  table_le len8tab 8 (by decide +kernel)
theorem pop8tab_le : ∀ i : Nat, ((pop8tab.data[i]! : UInt8)).toNat ≤ 8 :=
  table_le pop8tab 8 (by decide +kernel)
theorem ntz8tab_le : ∀ i : Nat, ((ntz8tab.data[i]! : UInt8)).toNat ≤ 8 :=
  table_le ntz8tab 8 (by decide +kernel)
theorem deBruijn32tab_le : ∀ i : Nat, ((deBruijn32tab.data[i]! : UInt8)).toNat ≤ 31 :=
  table_le deBruijn32tab 31 (by decide +kernel)
theorem deBruijn64tab_le : ∀ i : Nat, ((deBruijn64tab.data[i]! : UInt8)).toNat ≤ 63 :=
  table_le deBruijn64tab 63 (by decide +kernel)

/-- The top bit of a `uint64`, as `x >> 63` gives it, is 0 or 1. -/
theorem div_two_pow_63_le (a : UInt64) : a.toNat / 2 ^ 63 ≤ 1 := by
  have := UInt64.toNat_lt a; omega

/-- The top bit of a `uint32`, as `x >> 31` gives it, is 0 or 1. -/
theorem div_two_pow_31_le (a : UInt32) : a.toNat / 2 ^ 31 ≤ 1 := by
  have := UInt32.toNat_lt a; omega

/-- The goals that need the bounds of the table entries. -/
macro "bits_tables" : tactic => `(tactic| (go_norm; subst_vars; (try simp only [UInt8.toNat_add] at *); go_table len8tab_le pop8tab_le ntz8tab_le deBruijn32tab_le deBruijn64tab_le; omega))

theorem Len32.correct : Len32.spec := by
  intro x
  vcgen [Len32]
  all_goals first | bits_tables | go_auto
go_spec Len32.correct

theorem Len64.correct : Len64.spec := by
  intro x
  vcgen [Len64]
  all_goals first | bits_tables | go_auto
go_spec Len64.correct

theorem Len.correct : Len.spec := by
  intro x
  go_verify [Len]
go_spec Len.correct

theorem LeadingZeros.correct : LeadingZeros.spec := by
  intro x
  go_verify [LeadingZeros]
go_spec LeadingZeros.correct

theorem Len8.correct : Len8.spec := by
  intro x
  vcgen [Len8]
  all_goals first | bits_tables | go_auto
go_spec Len8.correct

theorem LeadingZeros8.correct : LeadingZeros8.spec := by
  intro x
  go_verify [LeadingZeros8]
go_spec LeadingZeros8.correct

theorem Len16.correct : Len16.spec := by
  intro x
  vcgen [Len16]
  all_goals first | bits_tables | go_auto
go_spec Len16.correct

theorem LeadingZeros16.correct : LeadingZeros16.spec := by
  intro x
  go_verify [LeadingZeros16]
go_spec LeadingZeros16.correct

theorem LeadingZeros32.correct : LeadingZeros32.spec := by
  intro x
  go_verify [LeadingZeros32]
go_spec LeadingZeros32.correct

theorem LeadingZeros64.correct : LeadingZeros64.spec := by
  intro x
  go_verify [LeadingZeros64]
go_spec LeadingZeros64.correct

theorem TrailingZeros32.correct : TrailingZeros32.spec := by
  intro x
  vcgen [TrailingZeros32]
  all_goals first | bits_tables | go_auto
go_spec TrailingZeros32.correct

theorem TrailingZeros64.correct : TrailingZeros64.spec := by
  intro x
  vcgen [TrailingZeros64]
  all_goals first | bits_tables | go_auto
go_spec TrailingZeros64.correct

theorem TrailingZeros.correct : TrailingZeros.spec := by
  intro x
  go_verify [TrailingZeros]
go_spec TrailingZeros.correct

theorem TrailingZeros8.correct : TrailingZeros8.spec := by
  intro x
  vcgen [TrailingZeros8]
  all_goals first | bits_tables | go_auto
go_spec TrailingZeros8.correct

theorem TrailingZeros16.correct : TrailingZeros16.spec := by
  intro x
  vcgen [TrailingZeros16]
  all_goals first | bits_tables | go_auto
go_spec TrailingZeros16.correct

theorem OnesCount32.correct : OnesCount32.spec := by
  intro x
  vcgen [OnesCount32]
  all_goals first | bits_tables | go_auto
go_spec OnesCount32.correct

theorem OnesCount64.correct : OnesCount64.spec := by
  intro x
  vcgen [OnesCount64]
  all_goals first | bits_tables | go_auto
go_spec OnesCount64.correct

theorem OnesCount.correct : OnesCount.spec := by
  intro x
  go_verify [OnesCount]
go_spec OnesCount.correct

theorem OnesCount8.correct : OnesCount8.spec := by
  intro x
  vcgen [OnesCount8]
  all_goals first | bits_tables | go_auto
go_spec OnesCount8.correct

theorem OnesCount16.correct : OnesCount16.spec := by
  intro x
  vcgen [OnesCount16]
  all_goals first | bits_tables | go_auto
go_spec OnesCount16.correct

theorem RotateLeft32.correct : RotateLeft32.spec := by
  intro x k
  go_verify [RotateLeft32]
go_spec RotateLeft32.correct

theorem RotateLeft64.correct : RotateLeft64.spec := by
  intro x k
  go_verify [RotateLeft64]
go_spec RotateLeft64.correct

theorem RotateLeft.correct : RotateLeft.spec := by
  intro x k
  go_verify [RotateLeft]
go_spec RotateLeft.correct

theorem RotateLeft8.correct : RotateLeft8.spec := by
  intro x k
  go_verify [RotateLeft8]
go_spec RotateLeft8.correct

theorem RotateLeft16.correct : RotateLeft16.spec := by
  intro x k
  go_verify [RotateLeft16]
go_spec RotateLeft16.correct

theorem ReverseBytes32.correct : ReverseBytes32.spec := by
  intro x
  go_verify [ReverseBytes32]
go_spec ReverseBytes32.correct

theorem Reverse32.correct : Reverse32.spec := by
  intro x
  go_verify [Reverse32]
go_spec Reverse32.correct

theorem ReverseBytes64.correct : ReverseBytes64.spec := by
  intro x
  go_verify [ReverseBytes64]
go_spec ReverseBytes64.correct

theorem Reverse64.correct : Reverse64.spec := by
  intro x
  go_verify [Reverse64]
go_spec Reverse64.correct

theorem Reverse.correct : Reverse.spec := by
  intro x
  go_verify [Reverse]
go_spec Reverse.correct

theorem Reverse8.correct : Reverse8.spec := by
  intro x
  go_verify [Reverse8]
go_spec Reverse8.correct

theorem Reverse16.correct : Reverse16.spec := by
  intro x
  go_verify [Reverse16]
go_spec Reverse16.correct

theorem ReverseBytes.correct : ReverseBytes.spec := by
  intro x
  go_verify [ReverseBytes]
go_spec ReverseBytes.correct

theorem ReverseBytes16.correct : ReverseBytes16.spec := by
  intro x
  go_verify [ReverseBytes16]
go_spec ReverseBytes16.correct

theorem Add32.correct : Add32.spec := by
  intro x y carry
  vcgen [Add32]
  all_goals first | bits_tables | go_auto
  all_goals (go_norm; simp only [UInt64.toNat_add, conv_uint32_uint64] at *; omega)
go_spec Add32.correct

theorem Add64.correct : Add64.spec := by
  intro x y carry
  vcgen [Add64]
  all_goals first | bits_tables | go_auto
  all_goals (go_norm; exact_mod_cast div_two_pow_63_le _)
go_spec Add64.correct

theorem Add.correct : Add.spec := by
  intro x y carry
  go_verify [Add]
go_spec Add.correct

theorem Sub32.correct : Sub32.spec := by
  intro x y borrow
  vcgen [Sub32]
  all_goals first | bits_tables | go_auto
  all_goals (go_norm; exact_mod_cast div_two_pow_31_le _)
go_spec Sub32.correct

theorem Sub64.correct : Sub64.spec := by
  intro x y borrow
  vcgen [Sub64]
  all_goals first | bits_tables | go_auto
  all_goals (go_norm; exact_mod_cast div_two_pow_63_le _)
go_spec Sub64.correct

theorem Sub.correct : Sub.spec := by
  intro x y borrow
  go_verify [Sub]
go_spec Sub.correct

theorem Mul32.correct : Mul32.spec := by
  intro x y
  go_verify [Mul32]
go_spec Mul32.correct

theorem Mul64.correct : Mul64.spec := by
  intro x y
  go_verify [Mul64]
go_spec Mul64.correct

theorem Mul.correct : Mul.spec := by
  intro x y
  go_verify [Mul]
go_spec Mul.correct

end Go2Lean.Bits
