package regexpreject

import "regexp"

func Fold(s string) bool {
	re := regexp.MustCompile(`(?i)abc`)
	return re.MatchString(s)
}

func Unicode(s string) bool {
	re, _ := regexp.Compile(`\p{L}+`)
	return re.MatchString(s)
}

func Posix(s string) bool {
	ok, _ := regexp.MatchString(`[[:alpha:]]`, s)
	return ok
}

func Nil(re *regexp.Regexp, s string) bool {
	m := re.FindStringSubmatch(s)
	return m == nil
}

func EscapeNames(re *regexp.Regexp) []string { return re.SubexpNames() }

func ChangeNames(re *regexp.Regexp) {
	names := re.SubexpNames()
	names[0] = "bad"
}
