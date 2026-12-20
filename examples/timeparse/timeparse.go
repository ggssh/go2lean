// Package timeparse uses time.Parse and time.ParseDuration. The model leaves
// the results opaque. The differential test checks defaults, error paths and
// rounding on Go's results.
package timeparse

import "time"

// Deadline parses an RFC 3339 text and gives its Unix time, or 0 if the text is not valid.
//
//diff:holds s != "" || r0 == 0
//lean:ensures true
func Deadline(s string) int64 {
	t, err := time.Parse(time.RFC3339, s)
	if err != nil {
		return 0
	}
	return t.Unix()
}

// Timeout parses a duration such as "1m30s", or gives the default if the text is not valid.
//
//diff:holds s != "" || r0 == def
//lean:ensures true
func Timeout(s string, def time.Duration) time.Duration {
	d, err := time.ParseDuration(s)
	if err != nil {
		return def
	}
	return d
}

// Span gives the time between two dates of the form 2006-01-02.
//
//diff:holds (r1 == nil || r0 == 0) && ((from != "" && to != "") || r1 != nil)
//lean:ensures true
func Span(from, to string) (time.Duration, error) {
	a, err := time.Parse(time.DateOnly, from)
	if err != nil {
		return 0, err
	}
	b, err := time.Parse(time.DateOnly, to)
	if err != nil {
		return 0, err
	}
	return b.Sub(a), nil
}

// Rounded parses a duration and rounds it to the minute.
//
//diff:holds (s != "" || r0 == 0) && (r0 % time.Minute == 0 || r0 == math.MaxInt64 || r0 == math.MinInt64)
//lean:ensures true
func Rounded(s string) time.Duration {
	d, err := time.ParseDuration(s)
	if err != nil {
		return 0
	}
	return d.Round(time.Minute)
}
