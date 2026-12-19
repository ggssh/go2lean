/-
Proofs of the contracts in Fraction.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.fraction.fraction_gen
import examples.numbers.numbers_proofs

open Go2Lean Std.WP

namespace examples.fraction

theorem Reduce.correct : Reduce.spec := by
  intro n d
  go_verify [Reduce]
go_spec Reduce.correct

theorem Shared.correct : Shared.spec := by
  intro examples d
  go_verify [Shared]
go_spec Shared.correct

end examples.fraction
