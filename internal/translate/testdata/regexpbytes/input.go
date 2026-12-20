package regexpbytes

import "regexp"

// The byte searches and Longest (issue #545). The results of Find, FindAll,
// FindSubmatch and FindAllSubmatch are views of the input in Go: here they
// are only read.

func FirstWord(b []byte) int {
	re := regexp.MustCompile(`[[:alpha:]]+`)
	return len(re.Find(b))
}

func Words(b []byte) int {
	re := regexp.MustCompile(`[[:^space:][:punct:]]+`)
	n := 0
	for _, w := range re.FindAll(b, -1) {
		n += len(w)
	}
	return n
}

func Pair(b []byte) int {
	re := regexp.MustCompile(`([[:digit:]]+)=([[:xdigit:]]*)`)
	m := re.FindSubmatch(b)
	if len(m) != 3 {
		return -1
	}
	return len(m[1]) + len(m[2])
}

func AllPairs(b []byte) int {
	re := regexp.MustCompile(`(\w+)=(\w*)`)
	n := 0
	for _, m := range re.FindAllSubmatch(b, 2) {
		n += len(m[1])
	}
	return n
}

func Prefer(s string) string {
	re := regexp.MustCompile(`a(|b)`)
	re.Longest()
	return re.FindString(s)
}

func Compiled(p, s string) (string, error) {
	re, err := regexp.Compile(p)
	if err != nil {
		return "", err
	}
	re.Longest()
	re.Longest()
	return re.FindString(s), nil
}
