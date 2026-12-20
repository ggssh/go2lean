package regexps

import "regexp"

// MarkRuns replaces runs of a with the literal text "$1" and empty matches
// with "|". The callback emits at most two bytes per match. The input bound
// keeps len(s) + 2*(len(s)+1) within the signed 64-bit range.
//
//lean:requires len(s) <= 3074457345618258601
//lean:ensures len(result) <= 3*len(s)+2
func MarkRuns(s string) string {
	return regexp.MustCompile("(a*)").ReplaceAllStringFunc(s, func(m string) string {
		if len(m) == 0 {
			return "|"
		}
		return "$1"
	})
}
