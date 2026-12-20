// Package errortext makes error messages observable as strings.
package errortext

import (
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
