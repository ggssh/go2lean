import Go2Lean.DecimalRoundTrip
import Go2Lean.Float

namespace Go2Lean.Std

/-- Read the same digits twice, retaining only the integer. -/
def parseWholeDigits (s : GoString) : GoM (UInt64 × Option Err) := do
  let (_, err) ← strconvParseFloat s 64
  if err.isSome then return (0, err)
  strconvParseUint s 10 64

/-- The decimal part of humanize.ParseBytes first passes through ParseFloat.
On a whole number that conversion can round, but it succeeds and the caller
then reads the original digits with ParseUint. No property of the float
value or assumption about its precision is needed. -/
theorem parseWholeDecimal (u : UInt64) :
    (strconvFormatUint u 10 >>= parseWholeDigits) = .ok (u, none) := by
  have h := Strconv.decimal_formatUint u
  have base : 2 ≤ (10 : Int64).toInt ∧ (10 : Int64).toInt ≤ 36 := by decide
  simp only [parseWholeDigits, strconvFormatUint, ite_eq_left base, pure_bind,
    strconvParseFloat_decimal _ h.1 h.2.1 h.2.2.1]
  change Except.ok (ε := GoError) (Strconv.parseUint (Strconv.formatUint u 10) 10 64) = _
  rw [h.2.2.2]

end Go2Lean.Std
