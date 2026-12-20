/-
Proofs of the contracts in Strfuncs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.strfuncs.strfuncs_gen

open Go2Lean Std.WP

namespace examples.strfuncs

theorem FirstSpace.correct : FirstSpace.spec := by
  intro s
  go_verify [FirstSpace]
go_spec FirstSpace.correct

theorem FirstDigit.correct : FirstDigit.spec := by
  intro s
  go_verify [FirstDigit]
go_spec FirstDigit.correct

theorem HasDigit.correct : HasDigit.spec := by
  intro s
  go_verify [HasDigit]
go_spec HasDigit.correct

theorem LastDot.correct : LastDot.spec := by
  intro s
  go_verify [LastDot]
go_spec LastDot.correct

theorem TrimDashes.correct : TrimDashes.spec := by
  intro s
  go_verify [TrimDashes]
go_spec TrimDashes.correct

theorem TrimLeadingZeros.correct : TrimLeadingZeros.spec := by
  intro s
  go_verify [TrimLeadingZeros]
go_spec TrimLeadingZeros.correct

theorem TrimTrailingDots.correct : TrimTrailingDots.spec := by
  intro s
  go_verify [TrimTrailingDots]
go_spec TrimTrailingDots.correct

theorem DropDashes.correct : DropDashes.spec := by
  intro s
  vcgen [DropDashes]
  -- The mapping function returns a value for each rune.
  case vc1 => split <;> (try split) <;> exact GoM.returns_pure _
  all_goals (go_norm <;> grind)
go_spec DropDashes.correct

theorem Words.correct : Words.spec := by
  intro s
  go_verify [Words]
go_spec Words.correct

theorem CountWords.correct : CountWords.spec := by
  intro s
  go_verify [CountWords]
go_spec CountWords.correct

theorem LastNonASCII.correct : LastNonASCII.spec := by
  intro s
  go_verify [LastNonASCII]
go_spec LastNonASCII.correct

theorem TrimNonASCII.correct : TrimNonASCII.spec := by
  intro s
  go_verify [TrimNonASCII]
go_spec TrimNonASCII.correct

theorem IndexWhere.correct : IndexWhere.spec := by
  intro s f
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  go_verify [IndexWhere]
go_spec IndexWhere.correct

end examples.strfuncs
