// Package errortext makes error messages observable as strings.
package errortext

import (
	"errors"
	"fmt"
	"net/url"
	"strconv"
)

//lean:ensures true
func Format(s string, v int, b bool) string {
	return fmt.Errorf("bad %s: %d %% %t", s, v, b).Error()
}

//lean:ensures true
func Parse(s string) string {
	_, err := strconv.ParseUint(s+"!", 10, 8)
	if err != nil {
		return err.Error()
	}
	return ""
}

//lean:ensures true
func Escape(s string) string {
	_, err := url.PathUnescape("%!" + s)
	if err != nil {
		return err.Error()
	}
	return ""
}

//lean:ensures true
func BadBytes() string {
	_, err := strconv.Atoi("\xff\n\x00\t\u2028\"\\\U00010000")
	if err != nil {
		return err.Error()
	}
	return ""
}

//lean:ensures true
func Prefix(b []byte) string {
	return fmt.Errorf("invalid urn prefix: %q", b).Error()
}

type EscapeError string

func (e EscapeError) Error() string { return "invalid URL escape " + strconv.Quote(string(e)) }

type InvalidHostError string

func (e InvalidHostError) Error() string {
	return "invalid character " + strconv.Quote(string(e)) + " in host name"
}

//lean:ensures true
func NamedText(s string, host bool) string {
	var err error
	if host {
		err = InvalidHostError(s)
	} else {
		err = EscapeError(s)
	}
	return err.Error()
}

//lean:ensures true
func NamedAs(s string, host bool) (string, bool) {
	var err error = EscapeError(s)
	if host {
		err = InvalidHostError(s)
	}
	wrapped := errors.Join(err)
	var out EscapeError
	ok := errors.As(wrapped, &out)
	return string(out), ok
}

//lean:ensures true
func NamedAssertion(s string, host bool) (string, bool) {
	var value any = EscapeError(s)
	if host {
		value = InvalidHostError(s)
	}
	err, ok := value.(error)
	if !ok {
		return "", false
	}
	out, ok := err.(EscapeError)
	return string(out), ok
}
