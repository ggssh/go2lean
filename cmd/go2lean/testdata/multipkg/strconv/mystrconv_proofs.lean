/-
Proofs of the contracts of package mystrconv.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import strconv.mystrconv_gen

open Go2Lean Std.WP

namespace strconv

theorem NumError.Error.correct : NumError.Error.spec := by
  intro e
  go_verify [NumError.Error]
go_spec NumError.Error.correct

theorem Is.correct : Is.spec := by
  go_verify [Is]
go_spec Is.correct

/-- The identity of `*strconv.NumError` in the model of the standard library. -/
theorem stdNumErrorName : ErrType.name Strconv.NumError = "strconv.NumError" := rfl

-- The identity of the error type NumError of this package is its import
-- path (issue #776), not "strconv.NumError": errors.As does not find it.
theorem As.correct : As.spec := by
  vcgen [As]
  all_goals (try go_nodeep go_fn_inst)
  all_goals
    rename_i h
    revert h
    simp [ErrType.name]
    intro h _
    exact h
go_spec As.correct

end strconv
