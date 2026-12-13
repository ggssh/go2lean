// Package timefuncs has dates, formats and rounding of time.Time, for go2lean
// issue #60. The model has no time zones, so each time is in UTC.
package timefuncs

import "time"

// Stamp gives the RFC 3339 text of the Unix time sec.
//
//lean:ensures true
func Stamp(sec int32) string {
	return time.Unix(int64(sec), 0).UTC().Format(time.RFC3339)
}

// Layouts gives t in each common layout.
//
//lean:ensures true
func Layouts(t time.Time) []string {
	return []string{
		t.Format(time.RFC3339),
		t.Format(time.RFC3339Nano),
		t.Format(time.RFC1123),
		t.Format(time.RFC1123Z),
		t.Format(time.RFC822),
		t.Format(time.RFC850),
		t.Format(time.ANSIC),
		t.Format(time.UnixDate),
		t.Format(time.Kitchen),
		t.Format(time.Stamp),
		t.Format(time.DateTime),
		t.Format(time.DateOnly),
		t.Format(time.TimeOnly),
	}
}

// UTCString gives the debug text of t in UTC.
//
//lean:ensures true
func UTCString(t time.Time) string {
	return t.UTC().String()
}

// Custom gives t with a layout that is not a constant.
//
//lean:ensures true
func Custom(t time.Time, layout string) string {
	return t.Format(layout)
}

// Fields gives the fields of t.
//
//lean:ensures true
func Fields(t time.Time) (int, int, int, int, int, int, int, int) {
	return t.Year(), int(t.Month()), t.Day(), t.Hour(), t.Minute(), t.Second(), t.Nanosecond(), int(t.Weekday())
}

// Ranges says that the fields of each time are in their ranges.
//
//lean:ensures result
func Ranges(t time.Time) bool {
	m, d, h, mi, sec, ns, wd := int(t.Month()), t.Day(), t.Hour(), t.Minute(), t.Second(), t.Nanosecond(), int(t.Weekday())
	return m >= 1 && m <= 12 && d >= 1 && d <= 31 && h >= 0 && h < 24 && mi >= 0 && mi < 60 &&
		sec >= 0 && sec < 60 && ns >= 0 && ns < 1000000000 && wd >= 0 && wd < 7
}

// MonthDate gives the first of the month, for the year, the month and the day of a date;
// a month or a day out of range goes into the next.
//
//lean:ensures true
func MonthDate(year int16, month int8, day int8) time.Time {
	return time.Date(int(year), time.Month(month), int(day), 0, 0, 0, 0, time.UTC)
}

// DateParts gives the date of t as the year, the month and the day.
//
//lean:ensures result1 >= 1 && result1 <= 12 && result2 >= 1 && result2 <= 31
func DateParts(t time.Time) (int, int, int) {
	y, m, d := t.Date()
	return y, int(m), d
}

// ClockParts gives the time of day of t.
//
//lean:ensures result0 >= 0 && result0 < 24 && result1 >= 0 && result1 < 60 && result2 >= 0 && result2 < 60
func ClockParts(t time.Time) (int, int, int) {
	return t.Clock()
}

// NextMonth gives the date of t one month later (a day that the month does not have goes into the next).
//
//lean:ensures true
func NextMonth(t time.Time) time.Time {
	return t.AddDate(0, 1, 0)
}

// AddDays gives t, n days later.
//
//lean:ensures true
func AddDays(t time.Time, n int16) time.Time {
	return t.AddDate(0, 0, int(n))
}

// StartOfDay gives the first instant of the day of t.
//
//lean:ensures true
func StartOfDay(t time.Time) time.Time {
	return t.Truncate(24 * time.Hour)
}

// Nearest gives t rounded to the nearest d.
//
//lean:ensures true
func Nearest(t time.Time, d time.Duration) time.Time {
	return t.Round(d)
}

// Quantize gives the duration d rounded to the nearest m.
//
//lean:ensures m <= 0 ==> result == d
func Quantize(d, m time.Duration) time.Duration {
	return d.Round(m)
}

// IsWeekend tells if t is on a Saturday or a Sunday.
//
//lean:ensures true
func IsWeekend(t time.Time) bool {
	switch t.Weekday() {
	case time.Saturday, time.Sunday:
		return true
	}
	return false
}

// IsLeapDay tells if t is on the 29th of February.
//
//lean:ensures true
func IsLeapDay(t time.Time) bool {
	return t.Month() == time.February && t.Day() == 29
}

// Names gives the name of the month and of the weekday of t.
//
//lean:ensures true
func Names(t time.Time) (string, string) {
	return t.Month().String(), t.Weekday().String()
}

// Order says if t is before u (-1), the same (0) or after (+1).
//
//lean:ensures result >= -1 && result <= 1
func Order(t, u time.Time) int {
	return t.Compare(u)
}

// Zones gives t in UTC, in the local zone and in a given zone: the model has one zone.
//
//lean:ensures true
func Zones(t time.Time, loc *time.Location) (time.Time, time.Time, time.Time) {
	return t.UTC(), t.Local(), t.In(loc)
}

// EpochSeconds gives the Unix time of 1970-01-01 00:00:00 UTC.
//
//lean:ensures result == 0
func EpochSeconds() int64 {
	return time.Date(1970, time.January, 1, 0, 0, 0, 0, time.UTC).Unix()
}

// UnixMilliRoundTrip converts milliseconds to a time and back.
//
//lean:ensures result == ms
func UnixMilliRoundTrip(ms int64) int64 {
	return time.UnixMilli(ms).UnixMilli()
}

// UnixMicroRoundTrip converts microseconds to a time and back.
//
//lean:ensures result == us
func UnixMicroRoundTrip(us int64) int64 {
	return time.UnixMicro(us).UnixMicro()
}

// UnixUnits gives the milliseconds and microseconds since the Unix epoch.
//
//lean:ensures true
func UnixUnits(t time.Time) (int64, int64) {
	return t.UnixMilli(), t.UnixMicro()
}
