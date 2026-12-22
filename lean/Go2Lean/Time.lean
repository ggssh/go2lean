/-
Models of `time.Duration` and the methods of `time.Time` (issue #60).

A `time.Duration` is an `int64` of nanoseconds: `Duration` is `Int64`, so the
constants (`time.Second` and the others) and the arithmetic are those of
`int64`, with wrap-around as in Go. A `time.Time` is an instant in
nanoseconds since the Unix epoch (`Time`, see `Sys.lean`). Go keeps the
location and a monotonic clock reading too; the model has neither (there are
no time zones in the model, and `==` on a `Time` is an error: use `Equal`).

`time.Now()` gives a value that is not known (`nowTime`, an `opaque` value,
and the spec of `Std.timeNow` says nothing). The functions that read the clock
or wait (`Std.timeSince`, `Std.timeUntil` with `sinceValue` and `untilValue`,
and `Std.timeSleep`) are the same: a proof about a function that measures time
is about what it does with the value, not about the value. `time.Now`,
`time.Since` and `time.Until` are inputs: they run in `GoIO`, and each call
has a new tick (`World`), so a proof cannot equate two calls (issue #138).

| Go | Model |
|---|---|
| `d.Nanoseconds()`, `d.Microseconds()`, `d.Milliseconds()` | `Std.durationNanoseconds`, `durationMicroseconds`, `durationMilliseconds` |
| `d.Seconds()`, `d.Minutes()`, `d.Hours()` | `Std.durationSeconds`, `durationMinutes`, `durationHours` (the same float operations as Go) |
| `d.Abs()`, `d.Truncate(m)`, `d.String()` | `Std.durationAbs`, `durationTruncate`, `durationString` |
| `t.Sub(u)`, `t.Add(d)` | `Std.timeSub` (saturates at the limits of `Duration`, as Go does), `Std.timeAdd` |
| `t.Before(u)`, `t.After(u)`, `t.Equal(u)`, `t.IsZero()` | `Std.timeBefore`, `timeAfter`, `timeEqual`, `timeIsZero` |
| `t.Unix()`, `t.UnixMilli()`, `t.UnixMicro()`, `t.UnixNano()` | `Std.timeUnix`, `timeUnixMilli`, `timeUnixMicro`, `timeUnixNano` |
| `time.Unix`, `time.UnixMilli`, `time.UnixMicro` | `Std.timeFromUnix`, `timeFromUnixMilli`, `timeFromUnixMicro` |
| `time.Since(t)`, `time.Until(t)`, `time.Sleep(d)` | `Std.timeSince`, `Std.timeUntil`, `Std.timeSleep` |
| `t.Year()`, `t.Month()`, `t.Day()`, `t.Hour()`, `t.Minute()`, `t.Second()`, `t.Nanosecond()`, `t.Weekday()`, `t.YearDay()`, `t.Date()`, `t.Clock()` | `Std.timeYear`, `timeMonth`, `timeDay`, `timeHour`, `timeMinute`, `timeSecond`, `timeNanosecond`, `timeWeekday`, `timeYearDay`, `timeDate`, `timeClock` (UTC) |
| `time.Date(y, m, d, h, min, s, ns, loc)`, `t.AddDate(y, m, d)` | `Std.timeDateNew`, `Std.timeAddDate` (`dateNs`: a field out of range goes into the next) |
| `t.Truncate(d)`, `t.Round(d)`, `d.Round(m)` | `Std.timeTruncate`, `timeRound`, `durationRound` |
| `t.UTC()`, `t.Local()`, `t.In(loc)`, `t.Compare(u)`, `time.UTC`, `time.Local` | `Std.timeUTC`, `timeLocal`, `timeIn`, `timeCompare`, `Location.utc`, `Location.localZone` (the model has no time zones) |
| `t.Format(layout)` | `Std.timeFormat` (`Time.format`: the same scan of the layout as Go, for UTC) |
| `t.UTC().String()` | `Std.timeString` (Go’s layout for a UTC time without a monotonic reading) |
| `time.Parse(layout, value)`, `time.ParseDuration(s)` | `Std.timeParse`, `Std.timeParseDuration` (`opaque` values and errors) |
| `m.String()` of a `time.Month`, `d.String()` of a `time.Weekday` | `Std.monthString`, `Std.weekdayString` |
-/
import Go2Lean.Float
import Go2Lean.Sys

open Std.WP

namespace Go2Lean

/-- Conservative range for Unix construction and calendar arithmetic.
This bound is not a saturation point for Go time arithmetic (#465). -/
def timeLimit : Int := 4611686018427387904 * 1000000000

@[simp, go_simp] theorem timeLimit_eq : timeLimit = 4611686018427387904000000000 := by decide

/-- A `time.Duration`: nanoseconds.
Status: exact.
[Go 1.24.11, time/time.go:911](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L911) -/
abbrev Duration := Int64

/-- `x` as a `Duration`, at the limits if it is out of range. -/
def clampDuration (n : Int) : Int64 :=
  if n ≤ -9223372036854775808 then Int64.minValue
  else if 9223372036854775807 ≤ n then Int64.maxValue
  else Int64.ofInt n

@[simp, go_simp] theorem clampDuration_toInt (n : Int) :
    (clampDuration n).toInt = max (-9223372036854775808) (min n 9223372036854775807) := by
  unfold clampDuration
  split
  · have : Int64.minValue.toInt = -9223372036854775808 := by decide
    rw [this]; omega
  · split
    · have : Int64.maxValue.toInt = 9223372036854775807 := by decide
      rw [this]; omega
    · have h : Int64.size = 18446744073709551616 := by decide
      rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      omega


/-! ## Dates, formats and rounding

The model has no time zones: `time.UTC` and `time.Local` are both UTC (`Location`), so
`t.UTC()`, `t.Local()` and `t.In(loc)` give `t`, and the zone is "UTC" with offset 0. A
program that runs with another `TZ` and uses `time.Local` differs from the model; see
`docs/trust.md`. -/

/-- A `time.Month`: 1 for January.
Status: exact.
[Go 1.24.11, time/time.go:320](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L320) -/
abbrev Month := Int64

/-- A `time.Weekday`: 0 for Sunday.
Status: exact.
[Go 1.24.11, time/time.go:348](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L348) -/
abbrev Weekday := Int64

/-- A `*time.Location`: `time.UTC`, or `time.Local` (both UTC in the model).
Status: assumes UTC with no other zones.
[Go 1.24.11, time/zoneinfo.go:23–47](https://github.com/golang/go/blob/go1.24.11/src/time/zoneinfo.go#L23-L47) -/
structure Location where
  isLocal : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `time.UTC`. -/
def Location.utc : Location := {}

/-- `time.Local`. -/
def Location.localZone : Location := { isLocal := true }

/-- The number of nanoseconds in a day. -/
def nsPerDay : Int := 86400000000000

/-- The days since 1970-01-01 of the date `y`-`m`-`d` of the proleptic Gregorian calendar,
for `m` in 1 to 12 (a day outside the month goes into the next months, as `time.Date`
does). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The year, month and day of the day number `z` since 1970-01-01. -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

/-- The instant of the date and time, in nanoseconds since the epoch. The month goes
into the year, and each other field goes into the next (`time.Date` normalises so). -/
def dateNs (y mo d h mi s ns : Int) : Int :=
  let m0 := mo - 1
  let y := y + m0 / 12
  let m := m0 % 12 + 1
  (((daysFromCivil y m 1 + (d - 1)) * 24 + h) * 60 + mi) * 60 * 1000000000 + s * 1000000000 + ns

/-- The year, month and day of an instant. -/
def Time.civil (t : Time) : Int × Int × Int := civilFromDays (t.ns / nsPerDay)

/-- The seconds into the day of an instant. -/
def Time.secOfDay (t : Time) : Int := (t.ns % nsPerDay) / 1000000000

/-- The day of the week of an instant: 0 for Sunday. -/
def Time.weekday (t : Time) : Int := (t.ns / nsPerDay + 4) % 7

/-- The day of the year of an instant: 1 for January 1. -/
def Time.yearDay (t : Time) : Int := t.ns / nsPerDay - daysFromCivil t.civil.1 1 1 + 1

example (z : Int) : 1 ≤ (civilFromDays z).2.1 ∧ (civilFromDays z).2.1 ≤ 12 := by
  unfold civilFromDays
  simp only []
  split <;> omega

theorem civilFromDays_month (z : Int) : 1 ≤ (civilFromDays z).2.1 ∧ (civilFromDays z).2.1 ≤ 12 := by
  unfold civilFromDays
  simp only []
  split <;> omega

theorem civilFromDays_day (z : Int) : 1 ≤ (civilFromDays z).2.2 ∧ (civilFromDays z).2.2 ≤ 31 := by
  unfold civilFromDays
  simp only []
  omega

/-! ### `Time.Format`

The text of `t.Format(layout)` for an instant in UTC: the same scan of the layout as Go's
`nextStdChunk` and `appendFormat`. -/

namespace TimeFmt

def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def lower (c : UInt8) : Bool := 97 ≤ c && c ≤ 122
def str (s : String) : List UInt8 := s.toUTF8.toList
def startsWith (p : String) (l : List UInt8) : Bool := (str p).isPrefixOf l

/-- `appendInt`: the decimal digits of `n` (a "-" first if it is negative), padded with zeros to `w`. -/
def appendInt (n : Int) (w : Nat) : List UInt8 :=
  let ds := str (toString n.natAbs)
  (if n < 0 then [45] else []) ++ List.replicate (w - ds.length) 48 ++ ds

def longMonths : Array String :=
  #["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
def longDays : Array String := #["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]

def monthName (m : Int) : String := longMonths.getD (m - 1).toNat "%!Month"
def dayName (w : Int) : String := longDays.getD w.toNat "%!Weekday"

/-- The fractional second: `.000` (`trim` false) or `.999` (`trim` true, without the trailing
zeros), with `n` digits after packing the layout width.
[Go 1.24.11, time/format.go:491–533](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L491-L533) -/
def fracText (ns : Int) (n : Nat) (trim : Bool) (sep : UInt8) : List UInt8 :=
  if trim && (n == 0 || ns == 0) then [] else
  let ds := (appendInt ns 9).take (min n 9)
  if trim then
    let ds' := (ds.reverse.dropWhile (· == 48)).reverse
    if ds'.isEmpty then [] else sep :: ds'
  else sep :: ds

/-- The output for the layout `l`, within `fuel` steps (each step takes at least one byte).
[Go 1.24.11, nextStdChunk](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L203-L336)
and [appendFormat](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L667-L836). -/
def run (y mo d h mi s ns wd yd : Int) : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    let l := c :: rest
    let tok (k : Nat) (out : List UInt8) : List UInt8 := out ++ run y mo d h mi s ns wd yd fuel (l.drop k)
    let lit (_ : Unit) : List UInt8 := c :: run y mo d h mi s ns wd yd fuel rest
    let h12 : Int := if h % 12 == 0 then 12 else h % 12
    if c == 74 then -- 'J': January, Jan
      if startsWith "January" l then tok 7 (str (monthName mo))
      else if startsWith "Jan" l && !((l.drop 3).head?.any lower) then tok 3 ((str (monthName mo)).take 3)
      else lit ()
    else if c == 77 then -- 'M': Monday, Mon, MST
      if startsWith "Monday" l then tok 6 (str (dayName wd))
      else if startsWith "Mon" l && !((l.drop 3).head?.any lower) then tok 3 ((str (dayName wd)).take 3)
      else if startsWith "MST" l then tok 3 (str "UTC")
      else lit ()
    else if c == 48 then -- '0': 01 to 06, 002
      match rest.head? with
      | some 49 => tok 2 (appendInt mo 2)
      | some 50 => tok 2 (appendInt d 2)
      | some 51 => tok 2 (appendInt h12 2)
      | some 52 => tok 2 (appendInt mi 2)
      | some 53 => tok 2 (appendInt s 2)
      | some 54 => tok 2 (appendInt (y.natAbs % 100) 2)
      | _ => if startsWith "002" l then tok 3 (appendInt yd 3) else lit ()
    else if c == 49 then -- '1': 15, 1
      if rest.head? == some 53 then tok 2 (appendInt h 2) else tok 1 (appendInt mo 0)
    else if c == 50 then -- '2': 2006, 2
      if startsWith "2006" l then tok 4 (appendInt y 4) else tok 1 (appendInt d 0)
    else if c == 95 then -- '_': _2, _2006, __2
      if rest.head? == some 50 then
        if startsWith "2006" rest then tok 5 (95 :: appendInt y 4)
        else tok 2 ((if d < 10 then [32] else []) ++ appendInt d 0)
      else if startsWith "_2" rest then
        tok 3 ((if yd < 100 then (if yd < 10 then [32, 32] else [32]) else []) ++ appendInt yd 0)
      else lit ()
    else if c == 51 then tok 1 (appendInt h12 0)
    else if c == 52 then tok 1 (appendInt mi 0)
    else if c == 53 then tok 1 (appendInt s 0)
    else if c == 80 then -- 'P': PM
      if rest.head? == some 77 then tok 2 (str (if h ≥ 12 then "PM" else "AM")) else lit ()
    else if c == 112 then -- 'p': pm
      if rest.head? == some 109 then tok 2 (str (if h ≥ 12 then "pm" else "am")) else lit ()
    else if c == 45 then -- '-': -070000, -07:00:00, -0700, -07:00, -07
      if startsWith "-070000" l then tok 7 (str "+000000")
      else if startsWith "-07:00:00" l then tok 9 (str "+00:00:00")
      else if startsWith "-0700" l then tok 5 (str "+0000")
      else if startsWith "-07:00" l then tok 6 (str "+00:00")
      else if startsWith "-07" l then tok 3 (str "+00")
      else lit ()
    else if c == 90 then -- 'Z': Z070000, Z07:00:00, Z0700, Z07:00, Z07
      if startsWith "Z070000" l then tok 7 [90]
      else if startsWith "Z07:00:00" l then tok 9 [90]
      else if startsWith "Z0700" l then tok 5 [90]
      else if startsWith "Z07:00" l then tok 6 [90]
      else if startsWith "Z07" l then tok 3 [90]
      else lit ()
    else if c == 46 || c == 44 then -- '.' or ',': .000 or .999
      match rest.head? with
      | some ch =>
        if ch == 48 || ch == 57 then
          let n := (rest.takeWhile (· == ch)).length
          if (rest.drop n).head?.any digit then lit ()
          -- nextStdChunk consumes the whole run. stdFracSecond stores
          -- only its low 12 bits for appendNano (#505).
          else tok (1 + n) (fracText ns (n % 4096) (ch == 57) c)
        else lit ()
      | none => lit ()
    else lit ()

end TimeFmt

/-- Format the whole part and omit trailing zeros from the fraction. -/
private def durationDecimal (whole remainder : Int) (precision : Nat) : List UInt8 :=
  let digits := TimeFmt.appendInt remainder precision
  let fraction := (digits.reverse.dropWhile (· == 48)).reverse
  TimeFmt.appendInt whole 1 ++ (if fraction.isEmpty then [] else 46 :: fraction)

/-- The text of `d.String()`, such as "1m30s". -/
def durationText (d : Int64) : GoString :=
  let ns : Int := d.toInt.natAbs
  let sign := if d < 0 then [45] else []
  let body :=
    if ns == 0 then TimeFmt.str "0s"
    else if ns < 1000 then TimeFmt.appendInt ns 1 ++ TimeFmt.str "ns"
    else if ns < 1000000 then
      durationDecimal (ns / 1000) (ns % 1000) 3 ++ TimeFmt.str "µs"
    else if ns < 1000000000 then
      durationDecimal (ns / 1000000) (ns % 1000000) 6 ++ TimeFmt.str "ms"
    else
      let seconds := ns / 1000000000
      let minutes := seconds / 60
      let hours := minutes / 60
      let h := if hours == 0 then [] else TimeFmt.appendInt hours 1 ++ TimeFmt.str "h"
      let m := if minutes == 0 then [] else TimeFmt.appendInt (minutes % 60) 1 ++ TimeFmt.str "m"
      h ++ m ++ durationDecimal (seconds % 60) (ns % 1000000000) 9 ++ TimeFmt.str "s"
  GoString.ofBytes (sign ++ body)


/-- The text of `t.Format(layout)` (see `TimeFmt.run`). -/
def Time.format (t : Time) (layout : GoString) : GoString :=
  let (y, mo, d) := t.civil
  GoString.ofBytes (TimeFmt.run y mo d (t.secOfDay / 3600) ((t.secOfDay % 3600) / 60) (t.secOfDay % 60)
    (t.ns % 1000000000) t.weekday t.yearDay (layout.data.size + 1) layout.data.toList)

/-- The value of `time.Parse(layout, value)`: `opaque`. The model does not parse. -/
opaque parseTimeValue : GoString → GoString → Time := fun a0 a1 => placeholderOn "parseTimeValue" (a0, a1) fun _ => {}

/-- The error of `time.Parse(layout, value)`: `opaque`. -/
opaque parseTimeError : GoString → GoString → Option Err := fun a0 a1 => placeholderOn "parseTimeError" (a0, a1) fun _ => none

/-- The value of `time.ParseDuration(s)`: `opaque`. -/
opaque parseDurationValue : GoString → Int64 := fun a0 => placeholderOn "parseDurationValue" a0 fun _ => 0

/-- The error of `time.ParseDuration(s)`: `opaque`. -/
opaque parseDurationError : GoString → Option Err := fun a0 => placeholderOn "parseDurationError" a0 fun _ => none

/-- Go 1.24.11 [Time.Add](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1166-L1188)
and [addSec](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L192-L214).
Go normalizes the fraction before checking the signed seconds since year one.
Underflow sets the seconds to -MaxInt64, while an exact MinInt64 is valid. -/
def Time.addNs (t : Time) (delta : Int) : Time :=
  let n := t.ns + delta
  let sec := (n - zeroTimeNs) / 1000000000
  let frac := n % 1000000000
  if sec > 9223372036854775807 then
    {ns := zeroTimeNs + 9223372036854775807 * 1000000000 + frac}
  else if sec < -9223372036854775808 then
    {ns := zeroTimeNs - 9223372036854775807 * 1000000000 + frac}
  else {ns := n}

theorem Time.addNs_in_range (t : Time) (delta : Int)
    (lo : -timeLimit ≤ t.ns + delta) (hi : t.ns + delta ≤ timeLimit) :
    (t.addNs delta).ns = t.ns + delta := by
  unfold Time.addNs zeroTimeNs
  simp only [timeLimit_eq] at *
  split <;> try omega
  split <;> first | rfl | omega

/-- Outside the supported calendar range Go uses wrapping machine arithmetic.
Keep every input to the opaque result, since different normalizations may
have the same mathematical timestamp before overflow. -/
opaque extremeDate : Int → Int → Int → Int → Int → Int → Int → Time :=
  fun a0 a1 a2 a3 a4 a5 a6 => placeholderOn "extremeDate" (a0, a1, a2, a3, a4, a5, a6) fun _ => default

/-- A trillion bounds each field independently so a carry during normalization
cannot overflow a Go int even if large fields cancel each other. -/
def calendarTime (y mo d h mi s ns : Int) : Time :=
  let n := dateNs y mo d h mi s ns
  if [y, mo, d, h, mi, s, ns].all (fun x => x.natAbs ≤ 1000000000000) &&
      -timeLimit < n && n < timeLimit then {ns := n}
  else extremeDate y mo d h mi s ns

theorem ofInt_toInt_small (n : Int) (h1 : -9223372036854775808 ≤ n) (h2 : n < 9223372036854775808) :
    (Int64.ofInt n).toInt = n := by
  have h : Int64.size = 18446744073709551616 := by decide
  rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- `t.Round(d)`: `t` if `d <= 0`, else `t` rounded to the nearest multiple of `d` since the
zero time, halves up. -/
def Time.roundTo (t : Time) (d : Int64) : Time :=
  if d ≤ 0 then t else
    let r := (t.ns - zeroTimeNs) % d.toInt
    if r + r < d.toInt then t.addNs (-r) else t.addNs (d.toInt - r)

/-- `d.Round(m)`: `d` rounded to the nearest multiple of `m`, halves away from zero. It stays at
the limits of `Duration` if the result does not fit. -/
def Duration.roundTo (d m : Int64) : Int64 :=
  if m ≤ 0 then d else
    if d.toInt < 0 then
      let r := (-d.toInt) % m.toInt
      if r + r < m.toInt then Int64.ofInt (d.toInt + r)
      else if -9223372036854775808 ≤ d.toInt - m.toInt + r then Int64.ofInt (d.toInt - m.toInt + r) else Int64.minValue
    else
      let r := d.toInt % m.toInt
      if r + r < m.toInt then Int64.ofInt (d.toInt - r)
      else if d.toInt + m.toInt - r ≤ 9223372036854775807 then Int64.ofInt (d.toInt + m.toInt - r) else Int64.maxValue

namespace Std

/-- Go `d.Nanoseconds()`.
Status: exact.
[Go 1.24.11, time/time.go:1068](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1068) -/
def durationNanoseconds (d : Int64) : GoM Int64 := pure d

@[spec] theorem durationNanoseconds_spec (d : Int64) :
    ⦃ True ⦄ durationNanoseconds d ⦃ fun r => r = d ⦄ := by
  vcgen [durationNanoseconds]

/-- Go `d.Microseconds()`.
Status: exact.
[Go 1.24.11, time/time.go:1071](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1071) -/
def durationMicroseconds (d : Int64) : GoM Int64 := pure (d / 1000)

@[spec] theorem durationMicroseconds_spec (d : Int64) :
    ⦃ True ⦄ durationMicroseconds d ⦃ fun r => r = d / 1000 ⦄ := by
  vcgen [durationMicroseconds]

/-- Go `d.Milliseconds()`.
Status: exact.
[Go 1.24.11, time/time.go:1074](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1074) -/
def durationMilliseconds (d : Int64) : GoM Int64 := pure (d / 1000000)

@[spec] theorem durationMilliseconds_spec (d : Int64) :
    ⦃ True ⦄ durationMilliseconds d ⦃ fun r => r = d / 1000000 ⦄ := by
  vcgen [durationMilliseconds]

/-- Go `d.Seconds()`: `float64(sec) + float64(nsec)/1e9`, as the Go source has it.
Status: exact.
[Go 1.24.11, time/time.go:1086–1090](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1086-L1090) -/
def durationSeconds (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 1000000000) + Int64.toFloat (d % 1000000000) / Float.ofInt 1000000000)

@[spec] theorem durationSeconds_spec (d : Int64) :
    ⦃ True ⦄ durationSeconds d
    ⦃ fun r => r = Int64.toFloat (d / 1000000000) + Int64.toFloat (d % 1000000000) / Float.ofInt 1000000000 ⦄ := by
  vcgen [durationSeconds]

/-- Go `d.Minutes()`.
Status: exact.
[Go 1.24.11, time/time.go:1093–1097](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1093-L1097) -/
def durationMinutes (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 60000000000) + Int64.toFloat (d % 60000000000) / Float.ofInt 60000000000)

@[spec] theorem durationMinutes_spec (d : Int64) :
    ⦃ True ⦄ durationMinutes d
    ⦃ fun r => r = Int64.toFloat (d / 60000000000) + Int64.toFloat (d % 60000000000) / Float.ofInt 60000000000 ⦄ := by
  vcgen [durationMinutes]

/-- Go `d.Hours()`.
Status: exact.
[Go 1.24.11, time/time.go:1100–1104](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1100-L1104) -/
def durationHours (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 3600000000000) + Int64.toFloat (d % 3600000000000) / Float.ofInt 3600000000000)

@[spec] theorem durationHours_spec (d : Int64) :
    ⦃ True ⦄ durationHours d
    ⦃ fun r => r = Int64.toFloat (d / 3600000000000) + Int64.toFloat (d % 3600000000000) / Float.ofInt 3600000000000 ⦄ := by
  vcgen [durationHours]

/-- Go `d.Abs()`: the minimum value gives the maximum.
Status: exact.
[Go 1.24.11, time/time.go:1154–1163](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1154-L1163) -/
def durationAbs (d : Int64) : GoM Int64 :=
  pure (if d ≥ 0 then d else if d == Int64.minValue then Int64.maxValue else -d)

@[spec] theorem durationAbs_spec (d : Int64) :
    ⦃ True ⦄ durationAbs d
    ⦃ fun r => r = (if d ≥ 0 then d else if d == Int64.minValue then Int64.maxValue else -d) ⦄ := by
  vcgen [durationAbs]

/-- Go `d.Truncate(m)`: `d` if `m <= 0`, else `d` rounded toward zero to a multiple of `m`.
Status: exact.
[Go 1.24.11, time/time.go:1108–1113](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1108-L1113) -/
def durationTruncate (d m : Int64) : GoM Int64 := pure (if m ≤ 0 then d else d - d % m)

@[spec] theorem durationTruncate_spec (d m : Int64) :
    ⦃ True ⦄ durationTruncate d m ⦃ fun r => r = (if m ≤ 0 then d else d - d % m) ⦄ := by
  vcgen [durationTruncate]

/-- Go `d.String()`.
Status: exact.
[Go 1.24.11, time/time.go:943–1024](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L943-L1024) -/
def durationString (d : Int64) : GoM GoString := pure (durationText d)

@[spec] theorem durationString_spec (d : Int64) :
    ⦃ True ⦄ durationString d ⦃ fun r => r = durationText d ⦄ := by
  vcgen [durationString]

/-- Go `t.Sub(u)`: the difference, at the limits of `Duration` if it is out of range.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:1194–1208](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1194-L1208) -/
def timeSub (t u : Time) : GoM Int64 := pure (clampDuration (t.ns - u.ns))

@[spec] theorem timeSub_spec (t u : Time) :
    ⦃ True ⦄ timeSub t u
    ⦃ fun r => r = clampDuration (t.ns - u.ns) ∧ (u.ns ≤ t.ns → 0 ≤ r.toInt) ∧ (t.ns ≤ u.ns → r.toInt ≤ 0) ∧
        (-9223372036854775808 ≤ t.ns - u.ns → t.ns - u.ns ≤ 9223372036854775807 → r.toInt = t.ns - u.ns) ⦄ := by
  vcgen [timeSub]
  all_goals (simp only [clampDuration_toInt]; omega)

/-- Go `t.Add(d)` on wall time.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:1166–1188](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1166-L1188) -/
def timeAdd (t : Time) (d : Int64) : GoM Time := pure (t.addNs d.toInt)

@[spec] theorem timeAdd_spec (t : Time) (d : Int64) :
    ⦃ True ⦄ timeAdd t d
    ⦃ fun r => r = t.addNs d.toInt ∧
        (-timeLimit ≤ t.ns + d.toInt → t.ns + d.toInt ≤ timeLimit → r.ns = t.ns + d.toInt) ⦄ := by
  vcgen [timeAdd]
  apply Time.addNs_in_range <;> assumption

/-- Go `t.Before(u)`.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:277–284](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L277-L284) -/
def timeBefore (t u : Time) : GoM Bool := pure (decide (t.ns < u.ns))

@[spec] theorem timeBefore_spec (t u : Time) :
    ⦃ True ⦄ timeBefore t u ⦃ fun r => r = decide (t.ns < u.ns) ⦄ := by
  vcgen [timeBefore]

/-- Go `t.After(u)`.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:267–274](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L267-L274) -/
def timeAfter (t u : Time) : GoM Bool := pure (decide (t.ns > u.ns))

@[spec] theorem timeAfter_spec (t u : Time) :
    ⦃ True ⦄ timeAfter t u ⦃ fun r => r = decide (t.ns > u.ns) ⦄ := by
  vcgen [timeAfter]

/-- Go `t.Equal(u)`: the same instant.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:312–317](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L312-L317) -/
def timeEqual (t u : Time) : GoM Bool := pure (decide (t.ns = u.ns))

@[spec] theorem timeEqual_spec (t u : Time) :
    ⦃ True ⦄ timeEqual t u ⦃ fun r => r = decide (t.ns = u.ns) ⦄ := by
  vcgen [timeEqual]

/-- Go `t.IsZero()`.
Status: exact.
[Go 1.24.11, time/time.go:262–264](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L262-L264) -/
def timeIsZero (t : Time) : GoM Bool := pure (decide (t.ns = zeroTimeNs))

@[spec] theorem timeIsZero_spec (t : Time) :
    ⦃ True ⦄ timeIsZero t ⦃ fun r => r = decide (t.ns = zeroTimeNs) ⦄ := by
  vcgen [timeIsZero]

/-- Go `t.Unix()`: whole seconds since the epoch, rounded down (`/` on `Int` rounds down for a positive divisor).
Status: exact for representable epoch counts.
[Go 1.24.11, time/time.go:1425–1427](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1425-L1427) -/
def timeUnix (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns / 1000000000))

@[spec] theorem timeUnix_spec (t : Time) :
    ⦃ True ⦄ timeUnix t ⦃ fun r => r = Int64.ofInt (t.ns / 1000000000) ⦄ := by
  vcgen [timeUnix]

/-- Go `t.UnixMilli()`.
Status: exact for representable epoch counts.
[Go 1.24.11, time/time.go:1434–1436](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1434-L1436) -/
def timeUnixMilli (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns / 1000000))

@[spec] theorem timeUnixMilli_spec (t : Time) :
    ⦃ True ⦄ timeUnixMilli t ⦃ fun r => r = Int64.ofInt (t.ns / 1000000) ⦄ := by
  vcgen [timeUnixMilli]

/-- Go `t.UnixMicro()`: microseconds since the epoch, rounded down.
Status: exact for representable epoch counts.
[Go 1.24.11, time/time.go:1443–1445](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1443-L1445) -/
def timeUnixMicro (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns / 1000))

@[spec] theorem timeUnixMicro_spec (t : Time) :
    ⦃ True ⦄ timeUnixMicro t ⦃ fun r => r = Int64.ofInt (t.ns / 1000) ⦄ := by
  vcgen [timeUnixMicro]

/-- Go `t.UnixNano()`: wraps around for an instant that `int64` nanoseconds cannot hold, as Go does.
Status: exact for representable epoch counts.
[Go 1.24.11, time/time.go:1453–1455](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1453-L1455) -/
def timeUnixNano (t : Time) : GoM Int64 := pure (Int64.ofInt t.ns)

@[spec] theorem timeUnixNano_spec (t : Time) :
    ⦃ True ⦄ timeUnixNano t ⦃ fun r => r = Int64.ofInt t.ns ⦄ := by
  vcgen [timeUnixNano]

/-- Go `time.Unix(sec, nsec)`. It panics if the instant is out of the range of the model.
Status: UTC assumption within the stated range.
[Go 1.24.11, time/time.go:1648–1659](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1648-L1659) -/
def timeFromUnix (sec nsec : Int64) : GoM Time :=
  if -timeLimit < sec.toInt * 1000000000 + nsec.toInt ∧ sec.toInt * 1000000000 + nsec.toInt < timeLimit
  then pure { ns := sec.toInt * 1000000000 + nsec.toInt }
  else throw (.panic "time out of the range of the model")

@[spec] theorem timeFromUnix_spec (sec nsec : Int64) :
    ⦃ -timeLimit < sec.toInt * 1000000000 + nsec.toInt ∧ sec.toInt * 1000000000 + nsec.toInt < timeLimit ⦄
    timeFromUnix sec nsec ⦃ fun r => r.ns = sec.toInt * 1000000000 + nsec.toInt ⦄ := by
  vcgen [timeFromUnix]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `time.UnixMilli(msec)`. Every `int64` millisecond count fits the model's range.
Status: UTC assumption within the stated range.
[Go 1.24.11, time/time.go:1663–1665](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1663-L1665) -/
def timeFromUnixMilli (msec : Int64) : GoM Time := pure { ns := msec.toInt * 1000000 }

@[spec] theorem timeFromUnixMilli_spec (msec : Int64) :
    ⦃ True ⦄ timeFromUnixMilli msec ⦃ fun r => r.ns = msec.toInt * 1000000 ⦄ := by
  vcgen [timeFromUnixMilli]

/-- Go `time.UnixMicro(usec)`. Every `int64` microsecond count fits the model's range.
Status: UTC assumption within the stated range.
[Go 1.24.11, time/time.go:1669–1671](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1669-L1671) -/
def timeFromUnixMicro (usec : Int64) : GoM Time := pure { ns := usec.toInt * 1000 }

@[spec] theorem timeFromUnixMicro_spec (usec : Int64) :
    ⦃ True ⦄ timeFromUnixMicro usec ⦃ fun r => r.ns = usec.toInt * 1000 ⦄ := by
  vcgen [timeFromUnixMicro]

/-- Converting an epoch count in either subsecond unit back to the
same unit preserves the entire signed range, including negative counts. -/
theorem timeUnixMilli_roundTrip (ms : Int64) :
    (timeFromUnixMilli ms >>= timeUnixMilli) = pure ms := by
  simp [timeFromUnixMilli, timeUnixMilli]

theorem timeUnixMicro_roundTrip (us : Int64) :
    (timeFromUnixMicro us >>= timeUnixMicro) = pure us := by
  simp [timeFromUnixMicro, timeUnixMicro]

/-- The value of `time.Since(t)` at a tick. The model does not know it. -/
opaque sinceValue : Nat → Time → Int64 := fun k _ => placeholderAt "sinceValue" k fun _ => 0

/-- The value of `time.Until(t)` at a tick. The model does not know it. -/
opaque untilValue : Nat → Time → Int64 := fun k _ => placeholderAt "untilValue" k fun _ => 0

/-- Go `time.Since(t)`. The clock is not known: the value is `opaque`, so a proof cannot
show that it is 0, and each call has a new tick.
Status: havoc, one opaque reading per tick.
[Go 1.24.11, time/time.go:1223–1229](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1223-L1229) -/
def timeSince (t : Time) : GoIO Int64 := do return sinceValue (← World.fresh) t

theorem timeSince_run (t : Time) (w : World) :
    (timeSince t).run w = .ok (sinceValue w.tick t, { tick := w.tick + 1 }) := rfl

@[spec] theorem timeSince_spec (t : Time) : ⦃ fun _ => True ⦄ timeSince t ⦃ fun _ _ => True ⦄ := by
  vcgen [timeSince, World.fresh]

/-- Go `time.Until(t)`.
Status: havoc, one opaque reading per tick.
[Go 1.24.11, time/time.go:1233–1239](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1233-L1239) -/
def timeUntil (t : Time) : GoIO Int64 := do return untilValue (← World.fresh) t

theorem timeUntil_run (t : Time) (w : World) :
    (timeUntil t).run w = .ok (untilValue w.tick t, { tick := w.tick + 1 }) := rfl

@[spec] theorem timeUntil_spec (t : Time) : ⦃ fun _ => True ⦄ timeUntil t ⦃ fun _ _ => True ⦄ := by
  vcgen [timeUntil, World.fresh]

/-- Go `time.Sleep(d)`.
Status: assumes return, no scheduling or elapsed time.
[Go 1.24.11, time/sleep.go:11–14](https://github.com/golang/go/blob/go1.24.11/src/time/sleep.go#L11-L14) -/
def timeSleep (_d : Int64) : GoM Unit := pure ()

@[spec] theorem timeSleep_spec (d : Int64) : ⦃ True ⦄ timeSleep d ⦃ fun r => r = () ⦄ := by
  vcgen [timeSleep]


/-- Go `t.Year()`.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:813–817](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L813-L817) -/
def timeYear (t : Time) : GoM Int64 := pure (Int64.ofInt t.civil.1)

@[spec] theorem timeYear_spec (t : Time) : ⦃ True ⦄ timeYear t ⦃ fun r => r = Int64.ofInt t.civil.1 ⦄ := by
  vcgen [timeYear]

/-- Go `t.Month()`: 1 to 12.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:820–824](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L820-L824) -/
def timeMonth (t : Time) : GoM Int64 := pure (Int64.ofInt t.civil.2.1)

@[spec] theorem timeMonth_spec (t : Time) :
    ⦃ True ⦄ timeMonth t ⦃ fun r => r.toInt = t.civil.2.1 ∧ 1 ≤ r.toInt ∧ r.toInt ≤ 12 ⦄ := by
  have hm : 1 ≤ t.civil.2.1 ∧ t.civil.2.1 ≤ 12 := civilFromDays_month _
  have h2 := ofInt_toInt_small t.civil.2.1 (by omega) (by omega)
  vcgen [timeMonth]
  all_goals omega

/-- Go `t.Day()`: 1 to 31.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:827–831](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L827-L831) -/
def timeDay (t : Time) : GoM Int64 := pure (Int64.ofInt t.civil.2.2)

@[spec] theorem timeDay_spec (t : Time) :
    ⦃ True ⦄ timeDay t ⦃ fun r => r.toInt = t.civil.2.2 ∧ 1 ≤ r.toInt ∧ r.toInt ≤ 31 ⦄ := by
  have hm : 1 ≤ t.civil.2.2 ∧ t.civil.2.2 ≤ 31 := civilFromDays_day _
  have h2 := ofInt_toInt_small t.civil.2.2 (by omega) (by omega)
  vcgen [timeDay]
  all_goals omega

theorem secOfDay_range (t : Time) : 0 ≤ t.secOfDay ∧ t.secOfDay < 86400 := by
  unfold Time.secOfDay nsPerDay; omega

/-- Go `t.Hour()`: 0 to 23.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:881–883](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L881-L883) -/
def timeHour (t : Time) : GoM Int64 := pure (Int64.ofInt (t.secOfDay / 3600))

@[spec] theorem timeHour_spec (t : Time) :
    ⦃ True ⦄ timeHour t ⦃ fun r => r.toInt = t.secOfDay / 3600 ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 23 ⦄ := by
  have hs := secOfDay_range t
  have h2 := ofInt_toInt_small (t.secOfDay / 3600) (by omega) (by omega)
  vcgen [timeHour]
  all_goals omega

/-- Go `t.Minute()`: 0 to 59.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:886–888](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L886-L888) -/
def timeMinute (t : Time) : GoM Int64 := pure (Int64.ofInt ((t.secOfDay % 3600) / 60))

@[spec] theorem timeMinute_spec (t : Time) :
    ⦃ True ⦄ timeMinute t ⦃ fun r => r.toInt = (t.secOfDay % 3600) / 60 ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 59 ⦄ := by
  have hs := secOfDay_range t
  have h2 := ofInt_toInt_small ((t.secOfDay % 3600) / 60) (by omega) (by omega)
  vcgen [timeMinute]
  all_goals omega

/-- Go `t.Second()`: 0 to 59.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:891–893](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L891-L893) -/
def timeSecond (t : Time) : GoM Int64 := pure (Int64.ofInt (t.secOfDay % 60))

@[spec] theorem timeSecond_spec (t : Time) :
    ⦃ True ⦄ timeSecond t ⦃ fun r => r.toInt = t.secOfDay % 60 ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 59 ⦄ := by
  have hs := secOfDay_range t
  have h2 := ofInt_toInt_small (t.secOfDay % 60) (by omega) (by omega)
  vcgen [timeSecond]
  all_goals omega

/-- Go `t.Nanosecond()`: 0 to 999999999.
Status: exact.
[Go 1.24.11, time/time.go:897–899](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L897-L899) -/
def timeNanosecond (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns % 1000000000))

@[spec] theorem timeNanosecond_spec (t : Time) :
    ⦃ True ⦄ timeNanosecond t ⦃ fun r => r.toInt = t.ns % 1000000000 ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 999999999 ⦄ := by
  have h2 := ofInt_toInt_small (t.ns % 1000000000) (by omega) (by omega)
  vcgen [timeNanosecond]
  all_goals omega

/-- Normalize a negative or oversized nanosecond field. The Unix
second uses floor division and the remaining fraction is nonnegative. -/
theorem timeFromUnix_parts (sec nsec : Int64)
    (h : -timeLimit < sec.toInt * 1000000000 + nsec.toInt ∧
         sec.toInt * 1000000000 + nsec.toInt < timeLimit) :
    (do let t ← timeFromUnix sec nsec
        return (← timeUnix t, ← timeNanosecond t)) =
      (pure (Int64.ofInt (sec.toInt + nsec.toInt / 1000000000),
             Int64.ofInt (nsec.toInt % 1000000000)) : GoM (Int64 × Int64)) := by
  have hs : (sec.toInt * 1000000000 + nsec.toInt) / 1000000000 =
      sec.toInt + nsec.toInt / 1000000000 := by omega
  have hn : (sec.toInt * 1000000000 + nsec.toInt) % 1000000000 =
      nsec.toInt % 1000000000 := by omega
  simp only [timeFromUnix, ite_eq_left h]
  simp [timeUnix, timeNanosecond, hs, hn]

/-- Go `t.Weekday()`: 0 for Sunday to 6.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:834–836](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L834-L836) -/
def timeWeekday (t : Time) : GoM Int64 := pure (Int64.ofInt t.weekday)

@[spec] theorem timeWeekday_spec (t : Time) :
    ⦃ True ⦄ timeWeekday t ⦃ fun r => r.toInt = t.weekday ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 6 ⦄ := by
  have hw : 0 ≤ t.weekday ∧ t.weekday < 7 := by unfold Time.weekday; omega
  have h2 := ofInt_toInt_small t.weekday (by omega) (by omega)
  vcgen [timeWeekday]
  all_goals omega

/-- Go `t.YearDay()`.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:903–906](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L903-L906) -/
def timeYearDay (t : Time) : GoM Int64 := pure (Int64.ofInt t.yearDay)

@[spec] theorem timeYearDay_spec (t : Time) :
    ⦃ True ⦄ timeYearDay t ⦃ fun r => r = Int64.ofInt t.yearDay ⦄ := by
  vcgen [timeYearDay]

/-- Go `t.Date()`: the year, the month and the day.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:808–810](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L808-L810) -/
def timeDate (t : Time) : GoM (Int64 × Int64 × Int64) :=
  pure (Int64.ofInt t.civil.1, Int64.ofInt t.civil.2.1, Int64.ofInt t.civil.2.2)

@[spec] theorem timeDate_spec (t : Time) :
    ⦃ True ⦄ timeDate t
    ⦃ fun (y, m, d) => y = Int64.ofInt t.civil.1 ∧ m.toInt = t.civil.2.1 ∧ 1 ≤ m.toInt ∧ m.toInt ≤ 12 ∧
        d.toInt = t.civil.2.2 ∧ 1 ≤ d.toInt ∧ d.toInt ≤ 31 ⦄ := by
  have hm : 1 ≤ t.civil.2.1 ∧ t.civil.2.1 ≤ 12 := civilFromDays_month _
  have hd : 1 ≤ t.civil.2.2 ∧ t.civil.2.2 ≤ 31 := civilFromDays_day _
  have h2 := ofInt_toInt_small t.civil.2.1 (by omega) (by omega)
  have h3 := ofInt_toInt_small t.civil.2.2 (by omega) (by omega)
  vcgen [timeDate]
  all_goals first | rfl | omega

/-- Go `t.Clock()`: the hour, the minute and the second.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:866–868](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L866-L868) -/
def timeClock (t : Time) : GoM (Int64 × Int64 × Int64) :=
  pure (Int64.ofInt (t.secOfDay / 3600), Int64.ofInt ((t.secOfDay % 3600) / 60), Int64.ofInt (t.secOfDay % 60))

@[spec] theorem timeClock_spec (t : Time) :
    ⦃ True ⦄ timeClock t
    ⦃ fun (h, m, s) => h.toInt = t.secOfDay / 3600 ∧ 0 ≤ h.toInt ∧ h.toInt ≤ 23 ∧
        m.toInt = (t.secOfDay % 3600) / 60 ∧ 0 ≤ m.toInt ∧ m.toInt ≤ 59 ∧
        s.toInt = t.secOfDay % 60 ∧ 0 ≤ s.toInt ∧ s.toInt ≤ 59 ⦄ := by
  have hs := secOfDay_range t
  have h1 := ofInt_toInt_small (t.secOfDay / 3600) (by omega) (by omega)
  have h2 := ofInt_toInt_small ((t.secOfDay % 3600) / 60) (by omega) (by omega)
  have h3 := ofInt_toInt_small (t.secOfDay % 60) (by omega) (by omega)
  vcgen [timeClock]
  all_goals omega

/-- Go `time.Date(year, month, day, hour, min, sec, nsec, loc)`. A field out of range goes into
the next (`dateNs`). Extreme dates are opaque.
Status: UTC normalization, havoc for extreme fields or dates.
[Go 1.24.11, time/time.go:1727–1766](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1727-L1766) -/
def timeDateNew (y mo d h mi s ns : Int64) (_loc : Location) : GoM Time :=
  pure (calendarTime y.toInt mo.toInt d.toInt h.toInt mi.toInt s.toInt ns.toInt)

@[spec] theorem timeDateNew_spec (y mo d h mi s ns : Int64) (loc : Location) :
    ⦃ True ⦄ timeDateNew y mo d h mi s ns loc
    ⦃ fun r => r = calendarTime y.toInt mo.toInt d.toInt h.toInt mi.toInt s.toInt ns.toInt ⦄ := by
  vcgen [timeDateNew]

/-- Outside the calendar range the source date itself may have wrapped.
Keep the original instant and the offsets as separate inputs. -/
opaque extremeAddDate : Time → Int64 → Int64 → Int64 → Time :=
  fun a0 a1 a2 a3 => placeholderOn "extremeAddDate" (a0, a1, a2, a3) fun _ => default

def addDateValue (t : Time) (y mo d : Int64) : Time :=
  if -timeLimit < t.ns ∧ t.ns < timeLimit then
    calendarTime (t.civil.1 + y.toInt) (t.civil.2.1 + mo.toInt) (t.civil.2.2 + d.toInt)
      (t.secOfDay / 3600) ((t.secOfDay % 3600) / 60) (t.secOfDay % 60) (t.ns % 1000000000)
  else extremeAddDate t y mo d

/-- Go `t.AddDate(years, months, days)` under the UTC assumption.
Status: UTC normalization, havoc for extreme fields or dates.
[Go 1.24.11, time/time.go:1258–1262](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1258-L1262) -/
def timeAddDate (t : Time) (y mo d : Int64) : GoM Time := pure (addDateValue t y mo d)

@[spec] theorem timeAddDate_spec (t : Time) (y mo d : Int64) :
    ⦃ True ⦄ timeAddDate t y mo d ⦃ fun r => r = addDateValue t y mo d ⦄ := by
  vcgen [timeAddDate]

/-- Go `t.Truncate(d)`: `t` if `d <= 0`, else `t` rounded down to a multiple of `d` since the
zero time.
Status: exact.
[Go 1.24.11, time/time.go:1775–1782](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1775-L1782) -/
def timeTruncate (t : Time) (d : Int64) : GoM Time :=
  pure (if d ≤ 0 then t else t.addNs (-((t.ns - zeroTimeNs) % d.toInt)))

@[spec] theorem timeTruncate_spec (t : Time) (d : Int64) :
    ⦃ True ⦄ timeTruncate t d
    ⦃ fun r => r = if d ≤ 0 then t else t.addNs (-((t.ns - zeroTimeNs) % d.toInt)) ⦄ := by
  vcgen [timeTruncate]

/-- Go `t.Round(d)`.
Status: exact.
[Go 1.24.11, time/time.go:1792–1802](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1792-L1802) -/
def timeRound (t : Time) (d : Int64) : GoM Time := pure (t.roundTo d)

@[spec] theorem timeRound_spec (t : Time) (d : Int64) :
    ⦃ True ⦄ timeRound t d ⦃ fun r => r = t.roundTo d ∧ (d ≤ 0 → r = t) ⦄ := by
  vcgen [timeRound]
  rename_i h0; simp [Time.roundTo, h0]

/-- Go `d.Round(m)`.
Status: exact.
[Go 1.24.11, time/time.go:1127–1149](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1127-L1149) -/
def durationRound (d m : Int64) : GoM Int64 := pure (Duration.roundTo d m)

@[spec] theorem durationRound_spec (d m : Int64) :
    ⦃ True ⦄ durationRound d m ⦃ fun r => r = Duration.roundTo d m ∧ (m ≤ 0 → r = d) ⦄ := by
  vcgen [durationRound]
  rename_i h0; simp [Duration.roundTo, h0]

/-- Go `t.UTC()`, `t.Local()` and `t.In(loc)`: the model has no time zones.
Status: exact.
[Go 1.24.11, time/time.go:1361–1364](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1361-L1364) -/
def timeUTC (t : Time) : GoM Time := pure t

@[spec] theorem timeUTC_spec (t : Time) : ⦃ True ⦄ timeUTC t ⦃ fun r => r = t ⦄ := by
  vcgen [timeUTC]

/-- Go `t.Local()`.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:1367–1370](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1367-L1370) -/
def timeLocal (t : Time) : GoM Time := pure t

@[spec] theorem timeLocal_spec (t : Time) : ⦃ True ⦄ timeLocal t ⦃ fun r => r = t ⦄ := by
  vcgen [timeLocal]

/-- Go `t.In(loc)`.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/time.go:1377–1383](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L1377-L1383) -/
def timeIn (t : Time) (_loc : Location) : GoM Time := pure t

@[spec] theorem timeIn_spec (t : Time) (loc : Location) : ⦃ True ⦄ timeIn t loc ⦃ fun r => r = t ⦄ := by
  vcgen [timeIn]

/-- Go `t.Compare(u)`: -1, 0 or +1.
Status: wall time only, no monotonic readings.
[Go 1.24.11, time/time.go:288–305](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L288-L305) -/
def timeCompare (t u : Time) : GoM Int64 := pure (if t.ns < u.ns then -1 else if t.ns > u.ns then 1 else 0)

@[spec] theorem timeCompare_spec (t u : Time) :
    ⦃ True ⦄ timeCompare t u
    ⦃ fun r => r = (if t.ns < u.ns then -1 else if t.ns > u.ns then 1 else 0) ⦄ := by
  vcgen [timeCompare]

/-- Go `t.Format(layout)`.
Status: assumes UTC with no other zones.
[Go 1.24.11, time/format.go:639–651](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L639-L651) -/
def timeFormat (t : Time) (layout : GoString) : GoM GoString := pure (t.format layout)

@[spec] theorem timeFormat_spec (t : Time) (layout : GoString) :
    ⦃ True ⦄ timeFormat t layout ⦃ fun r => r = t.format layout ⦄ := by
  vcgen [timeFormat]

/-- Go `t.UTC().String()`. UTC clears the monotonic clock reading.
Status: exact for the supported UTC receiver.
[Go 1.24.11, time/format.go:546–573](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L546-L573) -/
def timeString (t : Time) : GoM GoString :=
  timeFormat t (GoString.ofString "2006-01-02 15:04:05.999999999 -0700 MST")

@[spec] theorem timeString_spec (t : Time) :
    ⦃ True ⦄ timeString t
    ⦃ fun r => r = t.format (GoString.ofString "2006-01-02 15:04:05.999999999 -0700 MST") ⦄ := by
  vcgen [timeString, timeFormat]

/-- Go `time.Parse(layout, value)`. The model does not parse: the value and the error are
`opaque` functions of the layout and the text.
Status: havoc for both result and error.
[Go 1.24.11, time/format.go:1023–1031](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L1023-L1031) -/
def timeParse (layout value : GoString) : GoM (Time × Option Err) :=
  pure (parseTimeValue layout value, parseTimeError layout value)

@[spec] theorem timeParse_spec (layout value : GoString) :
    ⦃ True ⦄ timeParse layout value
    ⦃ fun (t, e) => t = parseTimeValue layout value ∧ e = parseTimeError layout value ⦄ := by
  vcgen [timeParse]

/-- Go `time.ParseDuration(s)`: `opaque`, as `time.Parse`.
Status: havoc for both result and error.
[Go 1.24.11, time/format.go:1621–1718](https://github.com/golang/go/blob/go1.24.11/src/time/format.go#L1621-L1718) -/
def timeParseDuration (s : GoString) : GoM (Int64 × Option Err) :=
  pure (parseDurationValue s, parseDurationError s)

@[spec] theorem timeParseDuration_spec (s : GoString) :
    ⦃ True ⦄ timeParseDuration s ⦃ fun (d, e) => d = parseDurationValue s ∧ e = parseDurationError s ⦄ := by
  vcgen [timeParseDuration]

/-- Go `m.String()` of a `time.Month`: the name, or `%!Month(n)` out of range.
Status: exact.
[Go 1.24.11, time/time.go:338–345](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L338-L345) -/
def monthString (m : Int64) : GoM GoString :=
  pure (if 1 ≤ m.toInt ∧ m.toInt ≤ 12 then GoString.ofString (TimeFmt.monthName m.toInt)
    else GoString.ofString ("%!Month(" ++ toString m.toUInt64.toNat ++ ")"))

@[spec] theorem monthString_spec (m : Int64) :
    ⦃ True ⦄ monthString m
    ⦃ fun r => r = (if 1 ≤ m.toInt ∧ m.toInt ≤ 12 then GoString.ofString (TimeFmt.monthName m.toInt)
      else GoString.ofString ("%!Month(" ++ toString m.toUInt64.toNat ++ ")")) ⦄ := by
  vcgen [monthString]

/-- Go `d.String()` of a `time.Weekday`: the name, or `%!Weekday(n)` out of range.
Status: exact.
[Go 1.24.11, time/time.go:361–368](https://github.com/golang/go/blob/go1.24.11/src/time/time.go#L361-L368) -/
def weekdayString (d : Int64) : GoM GoString :=
  pure (if 0 ≤ d.toInt ∧ d.toInt ≤ 6 then GoString.ofString (TimeFmt.dayName d.toInt)
    else GoString.ofString ("%!Weekday(" ++ toString d.toUInt64.toNat ++ ")"))

@[spec] theorem weekdayString_spec (d : Int64) :
    ⦃ True ⦄ weekdayString d
    ⦃ fun r => r = (if 0 ≤ d.toInt ∧ d.toInt ≤ 6 then GoString.ofString (TimeFmt.dayName d.toInt)
      else GoString.ofString ("%!Weekday(" ++ toString d.toUInt64.toNat ++ ")")) ⦄ := by
  vcgen [weekdayString]

end Std

end Go2Lean
