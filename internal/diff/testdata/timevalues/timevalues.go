// Package timevalues exercises calendar normalization, duration boundaries
// and the packed fractional width used by the layout scanner.
package timevalues

import (
	"strings"
	"time"
)

// Width tests both separators and both fractional directives at the point
// where Go's 12-bit width wraps. A suffix must follow the full token.
//
//lean:ensures true
func Width(ns int32) (string, string, string, string) {
	t := time.Unix(0, int64(ns)).UTC()
	z := strings.Repeat("0", 4096)
	n := strings.Repeat("9", 4096)
	return t.Format("." + z + "x"), t.Format("," + n + "x"),
		t.Format("," + z + "0x"), t.Format("." + n + "9x")
}

//lean:ensures true
func Names(n int) (string, string) {
	return time.Month(n).String(), time.Weekday(n).String()
}

//lean:ensures true
func Duration(d time.Duration) (string, int64, int64, int64, int64) {
	return d.String(), d.Nanoseconds(), d.Round(2).Nanoseconds(),
		d.Truncate(7).Nanoseconds(), d.Abs().Nanoseconds()
}

//lean:ensures true
func Normalized(s int32, ns int64) (int64, int, int64, int64) {
	t := time.Unix(int64(s), ns).UTC()
	return t.Unix(), t.Nanosecond(), t.UnixMilli(), t.UnixMicro()
}

//lean:ensures true
func Calendar(y int16, m, d int8) (int64, int64, int) {
	t := time.Date(int(y), time.Month(m), int(d), -1, 62, 61, -1, time.UTC)
	u := t.AddDate(-1, 13, 2)
	return t.Unix(), u.Unix(), u.Nanosecond()
}

// ReadClock leaves both readings opaque. Check only what Abs guarantees
// for every duration, including the most negative signed value.
//
//diff:holds r0 >= 0 && r1 >= 0
//lean:ensures true
func ReadClock(t time.Time) (int64, int64) {
	time.Sleep(0)
	return time.Since(t).Abs().Nanoseconds(), time.Until(t).Abs().Nanoseconds()
}
