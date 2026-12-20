package regexplongestreject

import "regexp"

var global = regexp.MustCompile(`a+`)

func Param(re *regexp.Regexp) { re.Longest() }

func Global() { global.Longest() }

func Alias(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	other := re
	re.Longest()
	return other.FindString(s)
}

func Passed(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	re.Longest()
	return helper(re, s)
}

func helper(re *regexp.Regexp, s string) string { return re.FindString(s) }

func Closure(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	f := func() string { return re.FindString(s) }
	re.Longest()
	return f()
}

type T struct{ re *regexp.Regexp }

func Field(t *T) { t.re.Longest() }

func Returned() *regexp.Regexp {
	re := regexp.MustCompile(`a(|b)`)
	re.Longest()
	return re
}

func Deferred(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	defer re.Longest()
	return re.FindString(s)
}

func Value(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	f := re.Longest
	f()
	return re.FindString(s)
}

func Flags(s string) bool {
	re := regexp.MustCompile(`(?i)a`)
	return re.MatchString(s)
}

func Unicode(s string) bool {
	re := regexp.MustCompile(`\pL`)
	return re.MatchString(s)
}
