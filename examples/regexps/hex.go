package regexps

import "regexp"

// HexMatches exercises fixed-width escapes, ranges and braced Unicode runes.
//
//lean:ensures true
func HexMatches(s string) bool {
	ok, _ := regexp.MatchString(`[\x41-\x{5a}]|\x{00E9}|\x{1F600}|\x00`, s)
	return ok
}
