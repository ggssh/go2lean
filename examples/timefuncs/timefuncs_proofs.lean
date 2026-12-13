/-
Proofs of the contracts in Timefuncs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.timefuncs.timefuncs_gen

open Go2Lean Std.WP

namespace examples.timefuncs

theorem Stamp.correct : Stamp.spec := by
  intro sec
  go_verify [Stamp]
go_spec Stamp.correct

theorem Layouts.correct : Layouts.spec := by
  intro t
  go_verify [Layouts]
go_spec Layouts.correct

theorem Custom.correct : Custom.spec := by
  intro t layout
  go_verify [Custom]
go_spec Custom.correct

theorem Fields.correct : Fields.spec := by
  intro t
  go_verify [Fields]
go_spec Fields.correct

theorem Ranges.correct : Ranges.spec := by
  intro t
  go_verify [Ranges]
go_spec Ranges.correct

theorem MonthDate.correct : MonthDate.spec := by
  intro year month day
  go_verify [MonthDate]
go_spec MonthDate.correct

theorem DateParts.correct : DateParts.spec := by
  intro t
  go_verify [DateParts]
go_spec DateParts.correct

theorem ClockParts.correct : ClockParts.spec := by
  intro t
  go_verify [ClockParts]
go_spec ClockParts.correct

theorem NextMonth.correct : NextMonth.spec := by
  intro t
  go_verify [NextMonth]
go_spec NextMonth.correct

theorem AddDays.correct : AddDays.spec := by
  intro t n
  go_verify [AddDays]
go_spec AddDays.correct

theorem StartOfDay.correct : StartOfDay.spec := by
  intro t
  go_verify [StartOfDay]
go_spec StartOfDay.correct

theorem Nearest.correct : Nearest.spec := by
  intro t d
  go_verify [Nearest]
go_spec Nearest.correct

theorem Quantize.correct : Quantize.spec := by
  intro d m
  go_verify [Quantize]
go_spec Quantize.correct

theorem IsWeekend.correct : IsWeekend.spec := by
  intro t
  go_verify [IsWeekend]
go_spec IsWeekend.correct

theorem IsLeapDay.correct : IsLeapDay.spec := by
  intro t
  go_verify [IsLeapDay]
go_spec IsLeapDay.correct

theorem Names.correct : Names.spec := by
  intro t
  go_verify [Names]
go_spec Names.correct

theorem Order.correct : Order.spec := by
  intro t u
  go_verify [Order]
go_spec Order.correct

theorem Zones.correct : Zones.spec := by
  intro t loc
  go_verify [Zones]
go_spec Zones.correct

theorem EpochSeconds.correct : EpochSeconds.spec := by
  go_verify [EpochSeconds]
go_spec EpochSeconds.correct

theorem UnixMilliRoundTrip.correct : UnixMilliRoundTrip.spec := by
  intro ms
  go_verify [UnixMilliRoundTrip]
go_spec UnixMilliRoundTrip.correct

theorem UnixMicroRoundTrip.correct : UnixMicroRoundTrip.spec := by
  intro us
  go_verify [UnixMicroRoundTrip]
go_spec UnixMicroRoundTrip.correct

theorem UnixUnits.correct : UnixUnits.spec := by
  intro t
  go_verify [UnixUnits]
go_spec UnixUnits.correct

theorem UTCString.correct : UTCString.spec := by
  intro t
  go_verify [UTCString]
go_spec UTCString.correct

end examples.timefuncs
