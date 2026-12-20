import Go2Lean.Slices

open Std.WP

namespace Go2Lean

namespace Utf16

/-- Each surrogate contributes ten bits. The low part is below 1024,
so adding it is equivalent to Go's bitwise OR after the shift. -/
def decodeRune (r1 r2 : Int32) : Int32 :=
  if 0xD800 ≤ r1.toInt ∧ r1.toInt < 0xDC00 ∧ 0xDC00 ≤ r2.toInt ∧ r2.toInt < 0xE000 then
    Int32.ofInt (0x10000 + (r1.toInt - 0xD800) * 1024 + (r2.toInt - 0xDC00))
  else 0xFFFD

/-- A valid pair decodes above the BMP without overflowing a rune. -/
theorem decodeRune_valid (r1 r2 : Int32)
    (h1 : 0xD800 ≤ r1.toInt ∧ r1.toInt < 0xDC00)
    (h2 : 0xDC00 ≤ r2.toInt ∧ r2.toInt < 0xE000) :
    (decodeRune r1 r2).toInt = 0x10000 + (r1.toInt - 0xD800) * 1024 + (r2.toInt - 0xDC00) ∧
    0x10000 ≤ (decodeRune r1 r2).toInt ∧ (decodeRune r1 r2).toInt ≤ 0x10FFFF := by
  unfold decodeRune
  rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, Int32.toInt_ofInt_of_le (by omega) (by omega)]
  omega

end Utf16

namespace Std

/-- Go `unicode/utf16.DecodeRune`. Status: exact on all pairs of runes,
including negative values, reversed surrogates and out-of-range code points.
[Go 1.24.11, src/unicode/utf16/utf16.go:34–42](https://github.com/golang/go/blob/go1.24.11/src/unicode/utf16/utf16.go#L34-L42) -/
def utf16DecodeRune (r1 r2 : Int32) : GoM Int32 :=
  pure (Utf16.decodeRune r1 r2)

@[spec] theorem utf16DecodeRune_spec (r1 r2 : Int32) :
    ⦃ True ⦄ utf16DecodeRune r1 r2
    ⦃ fun r => r = Utf16.decodeRune r1 r2 ∧ 0xFFFD ≤ r.toInt ∧ r.toInt ≤ 0x10FFFF ⦄ := by
  apply triple_pure
  refine ⟨rfl, ?_⟩
  by_cases h : 0xD800 ≤ r1.toInt ∧ r1.toInt < 0xDC00 ∧ 0xDC00 ≤ r2.toInt ∧ r2.toInt < 0xE000
  · have hr := Utf16.decodeRune_valid r1 r2 ⟨h.1, h.2.1⟩ h.2.2
    omega
  · rw [Utf16.decodeRune, ite_eq_right h]
    decide

end Std
end Go2Lean
