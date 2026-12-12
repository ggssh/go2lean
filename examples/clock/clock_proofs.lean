/-
Proofs of the contracts in Clock.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.clock.clock_gen

open Go2Lean Std.WP

namespace examples.clock

theorem Backoff.correct : Backoff.spec := by
  intro attempt
  go_verify [Backoff]
go_spec Backoff.correct

theorem Millis.correct : Millis.spec := by
  intro d
  go_verify [Millis]
go_spec Millis.correct

theorem Micros.correct : Micros.spec := by
  intro d
  go_verify [Micros]
go_spec Micros.correct

theorem Secs.correct : Secs.spec := by
  intro d
  go_verify [Secs]
go_spec Secs.correct

theorem Mins.correct : Mins.spec := by
  intro d
  go_verify [Mins]
go_spec Mins.correct

theorem Hrs.correct : Hrs.spec := by
  intro d
  go_verify [Hrs]
go_spec Hrs.correct

theorem Elapsed.correct : Elapsed.spec := by
  intro start «end»
  go_verify [Elapsed]
go_spec Elapsed.correct

theorem Deadline.correct : Deadline.spec := by
  intro now timeout
  go_verify [Deadline]
go_spec Deadline.correct

theorem Expired.correct : Expired.spec := by
  intro deadline now
  go_verify [Expired]
go_spec Expired.correct

theorem SameInstant.correct : SameInstant.spec := by
  intro a b
  go_verify [SameInstant]
go_spec SameInstant.correct

theorem Age.correct : Age.spec := by
  intro t
  go_verify [Age]
go_spec Age.correct

theorem Stamp.correct : Stamp.spec := by
  intro sec
  go_verify [Stamp]
go_spec Stamp.correct

theorem Gap.correct : Gap.spec := by
  intro a b
  go_verify [Gap]
go_spec Gap.correct

theorem Order.correct : Order.spec := by
  intro a b
  go_verify [Order]
go_spec Order.correct

theorem Shift.correct : Shift.spec := by
  intro sec d
  go_verify [Shift]
go_spec Shift.correct

theorem Epoch.correct : Epoch.spec := by
  intro sec
  go_verify [Epoch]
go_spec Epoch.correct

theorem Half.correct : Half.spec := by
  intro d
  go_verify [Half]
go_spec Half.correct

theorem Whole.correct : Whole.spec := by
  intro d
  go_verify [Whole]
go_spec Whole.correct

theorem Magnitude.correct : Magnitude.spec := by
  intro d
  go_verify [Magnitude]
go_spec Magnitude.correct

theorem Measure.correct : Measure.spec := by
  intro work
  have h_work := fun a0 => GoM.triple_returns (work a0)
  go_verify [Measure]
go_spec Measure.correct

theorem Describe.correct : Describe.spec := by
  intro d
  go_verify [Describe]
go_spec Describe.correct

-- Check the unit limits, a fraction with leading zeros, and both Int64 limits.
#guard decide (
    ([0, 999, 1000, 1001, -999999, 1000000, 1000010, 999999999, 1000000000,
      60000000000, 3600000000000, Int64.minValue, Int64.maxValue] : List Int64).map durationText =
    ["0s", "999ns", "1µs", "1.001µs", "-999.999µs", "1ms", "1.00001ms", "999.999999ms", "1s",
      "1m0s", "1h0m0s", "-2562047h47m16.854775808s", "2562047h47m16.854775807s"].map GoString.ofString)

end examples.clock
