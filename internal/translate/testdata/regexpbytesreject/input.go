package regexpbytesreject

import "regexp"

func Nil(re *regexp.Regexp, b []byte) bool {
	return re.Find(b) == nil
}

func Return(re *regexp.Regexp, b []byte) []byte {
	return re.Find(b)
}

func Write(re *regexp.Regexp, b []byte) int {
	m := re.Find(b)
	b[0] = 'x'
	return len(m)
}

func WriteCapture(re *regexp.Regexp, b []byte) int {
	m := re.FindSubmatch(b)
	if len(m) > 1 && len(m[1]) > 0 {
		m[1][0] = 'x'
	}
	return len(b)
}

func Append(re *regexp.Regexp, b []byte) int {
	m := re.Find(b)
	m = append(m, 'x')
	return len(b) + len(m)
}

func Shallow(re *regexp.Regexp, b []byte) int {
	m := re.FindAll(b, -1)
	m2 := m
	m2[0][0] = 'x'
	return len(m)
}

func Cap(re *regexp.Regexp, b []byte) int {
	return cap(re.Find(b))
}

func Stored(re *regexp.Regexp, b []byte) [][]byte {
	return [][]byte{re.Find(b)}
}
