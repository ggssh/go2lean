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

// GroupOffsets gives the first match and its capture offsets, plus the group count.
//
//lean:ensures len(result0) == 0 || len(result0) == 2*(result1+1)
func GroupOffsets(pattern string, b []byte) ([]int, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, 0
	}
	return re.FindSubmatchIndex(b), re.NumSubexp()
}
