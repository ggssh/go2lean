package regexps

import "regexp"

// AllGroups returns each match with its groups and an independent match count.
//
//lean:ensures len(result0) == result1
func AllGroups(pattern, s string, n int) ([][]string, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, 0
	}
	return re.FindAllStringSubmatch(s, n), len(re.FindAllString(s, n))
}
