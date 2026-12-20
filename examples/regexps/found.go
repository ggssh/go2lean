package regexps

import "regexp"

// FoundBytes compares Find on bytes with FindString on the same text. In Go
// the result of Find is a view of b; the function only reads it.
//
//lean:ensures true
func FoundBytes(pattern string, b []byte) (string, string) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", ""
	}
	return string(re.Find(b)), re.FindString(string(b))
}

// FoundAllBytes compares FindAll on bytes with FindAllString on the same text:
// the number of matches, and a hash of their bytes.
//
//lean:ensures true
func FoundAllBytes(pattern string, b []byte, n int) (int, int, int, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return 0, 0, 0, 0
	}
	cnt, h := 0, 0
	for _, m := range re.FindAll(b, n) {
		cnt++
		for _, c := range m {
			h = h*31 + int(c)
		}
		h = h*31 + 1000
	}
	cnt2, h2 := 0, 0
	for _, m := range re.FindAllString(string(b), n) {
		cnt2++
		//lean:invariant 0 <= i && i <= len(m)
		//lean:decreases len(m) - i
		for i := 0; i < len(m); i++ {
			h2 = h2*31 + int(m[i])
		}
		h2 = h2*31 + 1000
	}
	return cnt, h, cnt2, h2
}

// FoundSubmatchBytes compares FindSubmatch on bytes with FindStringSubmatch.
//
//lean:ensures true
func FoundSubmatchBytes(pattern string, b []byte) (int, int, int, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return 0, 0, 0, 0
	}
	cnt, h := 0, 0
	for _, m := range re.FindSubmatch(b) {
		cnt++
		for _, c := range m {
			h = h*31 + int(c)
		}
		h = h*31 + 1000
	}
	cnt2, h2 := 0, 0
	for _, m := range re.FindStringSubmatch(string(b)) {
		cnt2++
		//lean:invariant 0 <= i && i <= len(m)
		//lean:decreases len(m) - i
		for i := 0; i < len(m); i++ {
			h2 = h2*31 + int(m[i])
		}
		h2 = h2*31 + 1000
	}
	return cnt, h, cnt2, h2
}

// FoundAllSubmatchBytes compares FindAllSubmatch on bytes with FindAllStringSubmatch.
//
//lean:ensures true
func FoundAllSubmatchBytes(pattern string, b []byte, n int) (int, int, int, int) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return 0, 0, 0, 0
	}
	cnt, h := 0, 0
	for _, row := range re.FindAllSubmatch(b, n) {
		cnt++
		for _, m := range row {
			for _, c := range m {
				h = h*31 + int(c)
			}
			h = h*31 + 1000
		}
		h = h*31 + 2000
	}
	cnt2, h2 := 0, 0
	for _, row := range re.FindAllStringSubmatch(string(b), n) {
		cnt2++
		for _, m := range row {
			//lean:invariant 0 <= i && i <= len(m)
			//lean:decreases len(m) - i
			for i := 0; i < len(m); i++ {
				h2 = h2*31 + int(m[i])
			}
			h2 = h2*31 + 1000
		}
		h2 = h2*31 + 2000
	}
	return cnt, h, cnt2, h2
}

// LongestMatch finds the first match with leftmost-first or, after Longest,
// leftmost-longest preference, and with its groups.
//
//lean:ensures true
func LongestMatch(pattern, s string, longest bool) (string, []string) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", nil
	}
	if longest {
		re.Longest()
	}
	return re.FindString(s), re.FindStringSubmatch(s)
}

// LongestAll runs the searches that read the preference of the regexp.
//
//lean:ensures true
func LongestAll(pattern, s string) ([]string, []int, bool) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, nil, false
	}
	re.Longest()
	re.Longest()
	return re.FindAllString(s, -1), re.FindStringSubmatchIndex(s), re.MatchString(s)
}

// posixPattern gives the pattern number i of PosixClasses.
//
//lean:ensures true
func posixPattern(i int) string {
	switch i {
	case 0:
		return `[[:alnum:]]+`
	case 1:
		return `[[:alpha:]]+`
	case 2:
		return `[[:ascii:]]+`
	case 3:
		return `[[:blank:]]+`
	case 4:
		return `[[:cntrl:]]+`
	case 5:
		return `[[:digit:]]+`
	case 6:
		return `[[:graph:]]+`
	case 7:
		return `[[:lower:]]+`
	case 8:
		return `[[:print:]]+`
	case 9:
		return `[[:punct:]]+`
	case 10:
		return `[[:space:]]+`
	case 11:
		return `[[:upper:]]+`
	case 12:
		return `[[:word:]]+`
	case 13:
		return `[[:xdigit:]]+`
	case 14:
		return `[[:^alpha:]]+`
	case 15:
		return `[^[:space:]x]+`
	case 16:
		return `[a[:digit:]-]+`
	}
	return `[[:upper:][:^lower:]]+`
}

// PosixClasses finds the matches of the ASCII classes of POSIX in s, in
// leftmost-first and in leftmost-longest mode.
//
//lean:ensures true
func PosixClasses(i int, s string) ([]string, []string) {
	re, err := regexp.Compile(posixPattern(i))
	if err != nil {
		return nil, nil
	}
	first := re.FindAllString(s, -1)
	re.Longest()
	return first, re.FindAllString(s, -1)
}

// longestPattern gives the pattern number i of LongestTable.
//
//lean:ensures true
func longestPattern(i int) string {
	switch i {
	case 0:
		return `a|ab`
	case 1:
		return `(a|ab)(c|bcd)(d*)`
	case 2:
		return `a*?`
	case 3:
		return `(a+?)(b?)`
	case 4:
		return `(a|b)*?c`
	case 5:
		return `a(|b)`
	case 6:
		return `[[:alpha:]]+?[[:digit:]]*`
	case 7:
		return `(a*)(a|ab)*`
	case 8:
		return `(?:x|xy)+?(z?)`
	}
	return `\b(\w+?)(\w*)\b`
}

// LongestTable compares the first match, with groups and offsets, in the default mode and
// after Longest, on a table of patterns that prefer different matches.
//
//lean:ensures true
func LongestTable(i int, s string) ([]string, []int, []string, []int) {
	re, err := regexp.Compile(longestPattern(i))
	if err != nil {
		return nil, nil, nil, nil
	}
	a, b := re.FindStringSubmatch(s), re.FindStringSubmatchIndex(s)
	re.Longest()
	return a, b, re.FindStringSubmatch(s), re.FindStringSubmatchIndex(s)
}
