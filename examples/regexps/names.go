package regexps

import "regexp"

// Capture returns the name at slot i and the first index for key.
//
//lean:ensures result1 >= -1
func Capture(pattern, key string, i int) (string, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", -1
	}
	names := re.SubexpNames()
	index := re.SubexpIndex(key)
	if i < 0 || i >= len(names) {
		return "", index
	}
	return names[i], index
}

// NameCount includes the slot for the whole match.
//
//lean:ensures result0 == result1 + 1
func NameCount(pattern string) (int, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return 0, -1
	}
	return len(re.SubexpNames()), re.NumSubexp()
}

// DuplicateCapture exercises both naming syntaxes in the differential test.
// The first x is nested inside an unnamed group.
//
//lean:ensures result1 >= -1
func DuplicateCapture(i int) (string, int) {
	return Capture("((?P<x>a))(?<x>b)(?:c)(?<tail>d)", "x", i)
}
