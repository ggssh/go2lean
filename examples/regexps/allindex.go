package regexps

import "regexp"

// AllOffsets compares successive byte offsets on byte and string inputs.
// With groups, each row also contains a pair for every capture.
//
//lean:ensures len(result0) == len(result1)
func AllOffsets(pattern string, b []byte, n int, groups bool) ([][]int, [][]int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, nil
	}
	if groups {
		return re.FindAllSubmatchIndex(b, n), re.FindAllStringSubmatchIndex(string(b), n)
	}
	return re.FindAllIndex(b, n), re.FindAllStringIndex(string(b), n)
}
