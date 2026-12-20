// Package regexps has regexp, for go2lean issue #70. A *regexp.Regexp is a
// value that the model knows: the pattern and its syntax tree. The matching
// functions are trusted functions of the pattern and the text, which the
// differential test compares with Go on many patterns and texts. The proofs
// are shallow: no function panics, and a slice of groups is empty or has
// NumSubexp + 1 elements.
package regexps

import (
	"regexp"
	"strconv"
)

// Valid tells if the text is a regular expression.
//
//lean:ensures true
func Valid(pattern string) bool {
	_, err := regexp.Compile(pattern)
	return err == nil
}

// Matches tells if the pattern matches the text.
//
//lean:ensures true
func Matches(pattern, s string) bool {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return false
	}
	return re.MatchString(s)
}

// MatchesDirect uses regexp.MatchString.
//
//lean:ensures true
func MatchesDirect(pattern, s string) bool {
	ok, err := regexp.MatchString(pattern, s)
	return ok && err == nil
}

// First gives the first match, or "".
//
//lean:ensures true
func First(pattern, s string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return ""
	}
	return re.FindString(s)
}

// Groups gives the match and its groups.
//
//lean:ensures true
func Groups(pattern, s string) []string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.FindStringSubmatch(s)
}

// GroupCount gives the number of groups of a pattern, or -1.
//
//lean:ensures true
func GroupCount(pattern string) int {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return -1
	}
	return re.NumSubexp()
}

// GroupsOK says that Groups has the right length.
//
//lean:ensures result
func GroupsOK(pattern, s string) bool {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return true
	}
	m := re.FindStringSubmatch(s)
	return len(m) == 0 || len(m) == re.NumSubexp()+1
}

// Where gives the start and the end of the first match.
//
//lean:ensures true
func Where(pattern, s string) []int {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.FindStringIndex(s)
}

// WhereGroups gives the positions of the match and its groups.
//
//lean:ensures true
func WhereGroups(pattern, s string) []int {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.FindStringSubmatchIndex(s)
}

// All gives the first n matches (all if n is negative).
//
//lean:ensures true
func All(pattern, s string, n int) []string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.FindAllString(s, n)
}

// Replace gives the text with the matches replaced by the first group in angle brackets.
//
//lean:requires len(s) < 536870912
//lean:ensures true
func Replace(pattern, s string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return s
	}
	return re.ReplaceAllString(s, "<$1>")
}

// ReplaceBraces uses the form ${1} and $$.
//
//lean:requires len(s) < 536870912
//lean:ensures true
func ReplaceBraces(pattern, s string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return s
	}
	return re.ReplaceAllString(s, "${1}x$$")
}

// ReplaceLiteral replaces the matches with text that has a dollar.
//
//lean:requires len(s) < 1073741824
//lean:ensures true
func ReplaceLiteral(pattern, s string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return s
	}
	return re.ReplaceAllLiteralString(s, "$1")
}

// Quote gives the text as a pattern that matches only it.
//
//lean:requires len(s) < 1000
//lean:ensures len(result) <= 2*len(s)
func Quote(s string) string {
	return regexp.QuoteMeta(s)
}

// QuotedMatches checks that a quoted text matches itself.
//
//lean:requires len(s) < 1000
//lean:ensures true
func QuotedMatches(s string) bool {
	re, err := regexp.Compile("^" + regexp.QuoteMeta(s) + "$")
	if err != nil {
		return true
	}
	return re.MatchString(s)
}

// Source gives the pattern back.
//
//lean:ensures true
func Source(pattern string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return ""
	}
	return re.String()
}

// Version splits a version such as v1.20.3 into its three numbers.
//
//lean:may_panic
//lean:ensures true
func Version(s string) (string, string, string, bool) {
	re := regexp.MustCompile(`^v?(\d+)\.(\d+)\.(\d+)$`)
	m := re.FindStringSubmatch(s)
	if len(m) != 4 {
		return "", "", "", false
	}
	return m[1], m[2], m[3], true
}

// Named uses a named group.
//
//lean:requires len(s) < 536870912
//lean:ensures true
func Named(s string) string {
	re, err := regexp.Compile(`(?P<key>[a-z]+)=(?P<val>[0-9]*)`)
	if err != nil {
		return ""
	}
	return re.ReplaceAllString(s, "${val}:${key}")
}

// pattern gives the pattern number i of the table of Battery.
//
//lean:ensures true
func pattern(i int) string {
	switch i {
	case 0:
		return `a+`
	case 1:
		return `^(a|b)*c`
	case 2:
		return `(\d+)\.(\d+)`
	case 3:
		return `[^a-c]+`
	case 4:
		return `\bx\w*`
	case 5:
		return `(?:ab)?(c)`
	case 6:
		return `a{2,3}?`
	case 7:
		return `(a*)*b`
	case 8:
		return `(a|ab)(c|bcd)(d*)`
	case 9:
		return `x*`
	case 10:
		return `^$`
	case 11:
		return `(?P<n>o+)(e)?`
	case 12:
		return `.`
	case 13:
		return `\s+|,`
	case 14:
		return `b*?c`
	case 15:
		return `(a+?)(b?)`
	case 16:
		return `\Bb`
	case 17:
		return `\141+[\142-\143]\0?`
	case 18:
		return `(?P<n>a+)|(?P<n>b+)`
	}
	return `[a-c-]+`
}

// text gives the text number j of the table of Battery.
//
//lean:ensures len(result) <= 10
func text(j int) string {
	switch j {
	case 0:
		return "abcd"
	case 1:
		return "ab"
	case 2:
		return "aabbcc"
	case 3:
		return "xo e oo xx"
	case 4:
		return "1.2 3.45 x"
	case 5:
		return "abab bcd"
	case 6:
		return ""
	case 7:
		return "a,b  c"
	case 8:
		return "\u00e9a\xffb"
	}
	return "bbbc aaab"
}

// Battery runs a table of patterns on a table of texts and on s, and gives what each one finds.
//
//lean:may_panic
//lean:requires len(s) < 536870912
//lean:ensures true
func Battery(s string) []string {
	var out []string
	//lean:invariant 0 <= k && k <= 308 && len(out) <= 8*k && len(s) < 536870912
	//lean:decreases 308 - k
	for k := 0; k < 308; k++ {
		re, err := regexp.Compile(pattern(k / 11))
		t := s
		if k%11 != 10 {
			t = text(k % 11)
		}
		if err == nil {
			out = append(out, re.FindString(t))
			out = append(out, re.ReplaceAllString(t, "[$0]"))
			m := re.FindStringSubmatch(t)
			out = append(out, strconv.Itoa(len(m)))
			if len(m) > 0 {
				out = append(out, m[len(m)-1])
			}
			all := re.FindAllString(t, -1)
			out = append(out, strconv.Itoa(len(all)))
			if len(all) > 0 {
				out = append(out, all[len(all)-1])
			}
			idx := re.FindStringSubmatchIndex(t)
			if len(idx) > 0 {
				out = append(out, strconv.Itoa(idx[0]))
				out = append(out, strconv.Itoa(idx[len(idx)-1]))
			}
		}
	}
	return out
}

// Octal uses the octal escapes of Go: \12 is a newline, and \0 is the byte 0.
//
//lean:requires len(s) < 536870912
//lean:ensures true
func Octal(s string) string {
	re := regexp.MustCompile(`a\12?b|[\0-\07]+|\101`)
	return re.ReplaceAllString(s, "<$0>")
}

// SameName has two groups with one name: ${n} is the first of them that
// took part in the match.
//
//lean:requires len(s) < 536870912
//lean:ensures true
func SameName(s string) string {
	re := regexp.MustCompile(`(?P<n>a+)|(?P<n>b+)`)
	return re.ReplaceAllString(s, "<${n}>")
}

// limitPattern gives the pattern number i of the table of Limits: patterns
// near the limits of Go. Go gives an error for a pattern that is too large,
// and the model must give one too.
//
//lean:ensures true
func limitPattern(i int) string {
	switch i {
	case 0:
		return `(a{10}){100}`
	case 1:
		return `(a{10}){101}`
	case 2:
		return `((a{2}){2}){250}`
	case 3:
		return `((a{2}){2}){251}`
	case 4:
		return `((a{40}){0}){30}`
	case 5:
		return `((a{40}){0,}){30}`
	case 6:
		return `((a{40}){1}){30}`
	case 7:
		return `(a{2}|b{3}){333}`
	case 8:
		return `(a{2}|b{3}){334}`
	case 9:
		return `(?:a{2}){501}`
	case 10:
		return `[{(]{2}(a){1000}`
	case 11:
		return `\({2}(a{2}){501}`
	case 12:
		return `(a{1000}){1000}`
	case 13:
		return `(a{0,}){1000}`
	case 14:
		return `(?P<x>a)(?P<x>b)`
	case 15:
		return `\8`
	case 16:
		return `\1`
	case 17:
		return `\18`
	case 18:
		return `\17`
	case 19:
		return `(x{1000}){0}`
	case 20:
		return `(x{1000}){1}`
	case 21:
		return `(x{1000}){2}`
	case 22:
		return `(x{0,1000}){1,}`
	case 23:
		return `(x{0,1000}){2,}`
	}
	return `[\0-\777]`
}

// Limits tells, for each pattern of the table of limitPattern, if it compiles.
//
//lean:ensures true
func Limits() []bool {
	var out []bool
	//lean:invariant 0 <= i && i <= 25 && len(out) == i
	//lean:decreases 25 - i
	for i := 0; i < 25; i++ {
		_, err := regexp.Compile(limitPattern(i))
		out = append(out, err == nil)
	}
	return out
}

// Split gives at most n fields for a nonnegative limit.
//
//lean:ensures n >= 0 ==> len(result) <= n
func Split(pattern, s string, n int) []string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	return re.Split(s, n)
}

// SplitEmpty separates runes, including invalid UTF-8 bytes.
//
//lean:ensures true
func SplitEmpty(s string, n int) []string {
	return regexp.MustCompile("").Split(s, n)
}

// SplitZero returns before reading the receiver, even when it is nil.
//
//lean:ensures len(result) == 0
func SplitZero(s string) []string {
	var re *regexp.Regexp
	return re.Split(s, 0)
}

// MatchBytes compares the byte and string methods on the same input.
//
//lean:ensures result0 == result1
func MatchBytes(pattern string, b []byte) (bool, bool) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return false, false
	}
	return re.Match(b), re.MatchString(string(b))
}

// IsSHA checks the shape of a full commit ID.
//
//lean:ensures true
func IsSHA(s string) bool {
	return regexp.MustCompile("^[0-9A-Fa-f]{40}$").MatchString(s)
}

// IsSSH exercises an optional group and a lazy repetition in one literal.
//
//lean:ensures true
func IsSSH(s string) bool {
	return regexp.MustCompile("^(ssh://)?([^/:]*?)@[^@]+$").MatchString(s)
}
