/-
Proofs of the contracts of package scanners.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.scanners.scanners_gen

open Go2Lean Std.WP

namespace examples.scanners

theorem Lines.correct : Lines.spec := by
  intro s
  go_verify [Lines]
go_spec Lines.correct

theorem LineBytes.correct : LineBytes.spec := by
  intro s
  go_verify [LineBytes]
go_spec LineBytes.correct

theorem Header.correct : Header.spec := by
  intro s
  go_verify [Header]
go_spec Header.correct

theorem TooLong.correct : TooLong.spec := by
  intro s
  go_verify [TooLong]
go_spec TooLong.correct

theorem Pairs.correct : Pairs.spec := by
  intro s
  go_verify [Pairs]
go_spec Pairs.correct

theorem NotExist.correct : NotExist.spec := by
  intro i
  go_verify [NotExist]
go_spec NotExist.correct

theorem Blank.correct : Blank.spec := by
  intro s
  go_verify [Blank]
go_spec Blank.correct

theorem Boundary.correct : Boundary.spec := by
  intro i
  go_verify [Boundary]
go_spec Boundary.correct

theorem EveryOther.correct : EveryOther.spec := by
  intro s
  go_verify [EveryOther]
go_spec EveryOther.correct

end examples.scanners
