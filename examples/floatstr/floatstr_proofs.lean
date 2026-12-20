/-
Proofs of the contracts in Floatstr.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.floatstr.floatstr_gen

open Go2Lean Std.WP

namespace examples.floatstr

theorem Parse.correct : Parse.spec := by
  intro s
  go_verify [Parse]
go_spec Parse.correct

theorem ParseOr.correct : ParseOr.spec := by
  intro s «def»
  go_verify [ParseOr]
go_spec ParseOr.correct

theorem Check.correct : Check.spec := by
  intro s
  go_verify [Check]
go_spec Check.correct

theorem Format.correct : Format.spec := by
  intro x
  go_verify [Format]
go_spec Format.correct

end examples.floatstr
