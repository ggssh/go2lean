// Package clock has time.Duration and time.Time, for go2lean issue #60. A
// Duration is an int64 of nanoseconds, so its arithmetic is exact, with
// wrap-around as in Go. A Time is an instant: Add, Sub and the comparisons
// are exact too. time.Now() gives a value that the model does not know, and
// so do time.Since and time.Until: a proof about a function that measures
// time is about what it does with the value.
package clock

import "time"

// Default is the timeout when none is set.
const Default = 30 * time.Second

// Backoff gives the wait before attempt number attempt: 100 ms, doubled for
// each attempt, to at most 6.4 s.
//
//lean:ensures 100000000 <= result && result <= 6400000000
func Backoff(attempt int) time.Duration {
	if attempt < 0 {
		attempt = 0
	}
	if attempt > 6 {
		attempt = 6
	}
	d := 100 * time.Millisecond
	//lean:invariant 0 <= i && i <= attempt && 100000000 <= d && d <= 6400000000
	//lean:decreases attempt - i
	for i := 0; i < attempt; i++ {
		if d <= 3200000000 {
			d *= 2
		}
	}
	return d
}

// Millis gives the whole milliseconds of d.
//
//lean:ensures result == int64(d) / 1000000
func Millis(d time.Duration) int64 {
	return d.Milliseconds()
}

// Micros gives the whole microseconds of d.
//
//lean:ensures result == int64(d) / 1000
func Micros(d time.Duration) int64 {
	return d.Microseconds()
}

// Secs gives d in seconds. The proof knows no float value.
//
//lean:ensures true
func Secs(d time.Duration) float64 {
	return d.Seconds()
}

// Mins gives d in minutes, and Hrs in hours.
//
//lean:ensures true
func Mins(d time.Duration) float64 {
	return d.Minutes()
}

// Hrs gives d in hours.
//
//lean:ensures true
func Hrs(d time.Duration) float64 {
	return d.Hours()
}

// Elapsed gives the time from start to end, or 0 if end is before start.
//
//lean:ensures result >= 0
func Elapsed(start, end time.Time) time.Duration {
	if end.Before(start) {
		return 0
	}
	return end.Sub(start)
}

// Deadline gives the instant after timeout from now.
//
//lean:ensures true
func Deadline(now time.Time, timeout time.Duration) time.Time {
	return now.Add(timeout)
}

// Expired tells if the deadline is not after now.
//
//lean:ensures true
func Expired(deadline, now time.Time) bool {
	return !deadline.After(now)
}

// SameInstant tells if two times are the same instant.
//
//lean:ensures true
func SameInstant(a, b time.Time) bool {
	return a.Equal(b)
}

// Age gives the Unix time of t, or -1 for the zero time.
//
//lean:ensures true
func Age(t time.Time) int64 {
	if t.IsZero() {
		return -1
	}
	return t.Unix()
}

// Stamp gives the Unix time of the instant sec seconds after the epoch. The
// requires lines state the range of an int32, so that the proof knows it: the
// model of time.Unix panics for an instant beyond 2^62 seconds.
//
//lean:requires -2147483648 <= sec && sec <= 2147483647
//lean:ensures result == int64(sec)
func Stamp(sec int32) int64 {
	return time.Unix(int64(sec), 0).Unix()
}

// Gap gives the time from the instant b to the instant a, both in seconds
// after the epoch.
//
//lean:requires -2147483648 <= a && a <= 2147483647 && -2147483648 <= b && b <= 2147483647
//lean:ensures int64(result) == (int64(a)-int64(b))*1000000000
func Gap(a, b int32) time.Duration {
	return time.Unix(int64(a), 0).Sub(time.Unix(int64(b), 0))
}

// Order gives -1, 0 or 1 as the instant a is before, the same as, or after b.
//
//lean:requires -2147483648 <= a && a <= 2147483647 && -2147483648 <= b && b <= 2147483647
//lean:ensures a < b ==> result == -1
//lean:ensures a == b ==> result == 0
//lean:ensures a > b ==> result == 1
func Order(a, b int32) int {
	ta, tb := time.Unix(int64(a), 0), time.Unix(int64(b), 0)
	if ta.Before(tb) {
		return -1
	}
	if ta.Equal(tb) {
		return 0
	}
	return 1
}

// Shift gives the Unix time of the instant that is d after sec seconds.
//
//lean:requires -2147483648 <= sec && sec <= 2147483647
//lean:ensures true
func Shift(sec int32, d time.Duration) int64 {
	return time.Unix(int64(sec), 0).Add(d).Unix()
}

// Epoch tells if the instant sec seconds after the epoch is the zero time
// (January 1, year 1), and whether it is after the year 2000.
//
//lean:requires -2147483648 <= sec && sec <= 2147483647
//lean:ensures true
func Epoch(sec int32) (bool, bool) {
	t := time.Unix(int64(sec), 0)
	return t.IsZero(), t.After(time.Unix(946684800, 0))
}

// Half gives half of d, rounded toward zero, and 0 for a negative d.
//
//lean:ensures 0 <= result
//lean:ensures d >= 0 ==> result <= d
func Half(d time.Duration) time.Duration {
	if d < 0 {
		return 0
	}
	return d / 2
}

// Whole gives d without its part under a second.
//
//lean:ensures true
func Whole(d time.Duration) time.Duration {
	return d.Truncate(time.Second)
}

// Magnitude gives the length of d, whatever its sign.
//
//lean:ensures result >= 0
func Magnitude(d time.Duration) time.Duration {
	return d.Abs()
}

// Measure gives the time that work takes. The proof knows no value.
//
//lean:requires returns(work())
//lean:ensures true
func Measure(work func() int) time.Duration {
	start := time.Now()
	_ = work()
	return time.Since(start)
}

// Describe gives the text of d, such as "1m30s".
//
//lean:ensures true
func Describe(d time.Duration) string {
	return d.String()
}
