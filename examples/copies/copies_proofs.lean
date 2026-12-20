/-
Proofs of the contracts of package copies.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.copies.copies_gen

open Go2Lean Std.WP

namespace examples.copies

theorem Fill.correct : Fill.spec := by
  intro dst src
  go_verify [Fill]
go_spec Fill.correct

theorem Text.correct : Text.spec := by
  intro s
  go_verify [Text]
go_spec Text.correct

theorem Shift.correct : Shift.spec := by
  intro xs
  go_verify [Shift]
go_spec Shift.correct

end examples.copies
