package regexps

import "regexp"

// WhereBytes gives the byte offsets of the first match, or nil.
//
//lean:ensures len(result) == 0 || len(result) == 2
func WhereBytes(pattern string, b []byte) []int {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.FindIndex(b)
}
