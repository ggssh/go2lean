package regexpzero

import "regexp"

// A limit of zero returns nil before Go needs a compiled program.
func Strings(s string) int {
	var re *regexp.Regexp
	return len(re.FindAllString(s, 0)) + len(re.FindAllStringIndex(s, 0)) +
		len(re.FindAllStringSubmatch(s, 0)) + len(re.FindAllStringSubmatchIndex(s, 0))
}

func Indices(b []byte) int {
	var re *regexp.Regexp
	return len(re.FindAllIndex(b, 0)) + len(re.FindAllSubmatchIndex(b, 0))
}

// Nonzero limits still dereference the nil receiver and panic.
//
//lean:may_panic
func Nonzero(s string) int {
	var re *regexp.Regexp
	return len(re.FindAllString(s, -1))
}
