// Package regexpcaptures checks capture contents, offsets and error cases.
package regexpcaptures

import "regexp"

// First includes a missing optional group and a malformed byte. Empty strings
// and [-1, -1] distinguish the two representations of missing groups.
//
//lean:ensures true
func First(s string) (string, []string, []int, []int) {
	re := regexp.MustCompile(`(ab)?(é|.)`)
	t := s + "\xff"
	return re.FindString(t), re.FindStringSubmatch(t), re.FindStringIndex(t), re.FindStringSubmatchIndex(t)
}

// Repeated checks zero-width matches between UTF-8 runes and at EOF.
//
//lean:ensures true
func Repeated(s string, n int) ([]string, [][]string, []string) {
	re := regexp.MustCompile(`(a*)`)
	t := "aé" + s + "\xff"
	return re.FindAllString(t, n), re.FindAllStringSubmatch(t, n), re.Split(t, n)
}

// Pattern exercises direct MatchString success and the dynamic error path.
//
//lean:ensures true
func Pattern(s string, bad bool) (bool, bool, bool, string) {
	p := "(ab)?é"
	if bad {
		p = "["
	}
	ok, err := regexp.MatchString(p, s)
	_, e := regexp.Compile(p)
	return ok, err == nil, e == nil, regexp.QuoteMeta("[]{}()*?+.^$|\\\xff" + s)
}
