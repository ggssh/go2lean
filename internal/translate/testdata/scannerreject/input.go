package scannerreject

import (
	"bufio"
	"bytes"
	"io"
	"os"
	"strings"
)

func Stdin() int {
	sc := bufio.NewScanner(os.Stdin)
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func Named(r io.Reader) int {
	sc := bufio.NewScanner(r)
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func NamedReader(s string) int {
	r := strings.NewReader(s)
	sc := bufio.NewScanner(r)
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func SharedBytes(b []byte) int {
	sc := bufio.NewScanner(bytes.NewReader(b))
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func Param(sc *bufio.Scanner) int {
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func Passed(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	return count(sc)
}

func count(sc *bufio.Scanner) int { return 0 }

func Returned(s string) *bufio.Scanner {
	sc := bufio.NewScanner(strings.NewReader(s))
	return sc
}

func Copy(s string) string {
	sc := bufio.NewScanner(strings.NewReader(s))
	other := sc
	other.Scan()
	return sc.Text()
}

func Split(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	sc.Split(bufio.ScanWords)
	n := 0
	for sc.Scan() {
		n++
	}
	return n
}

func Buffer(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	sc.Buffer(make([]byte, 10), 100)
	return 0
}

func KeepBytes(s string) []byte {
	sc := bufio.NewScanner(strings.NewReader(s))
	var last []byte
	for sc.Scan() {
		last = sc.Bytes()
	}
	return last
}

func WriteBytes(s string) string {
	sc := bufio.NewScanner(strings.NewReader(s))
	sc.Scan()
	sc.Bytes()[0] = 'x'
	return sc.Text()
}

func InCondition(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	n := 0
	for sc.Scan() && n < 3 {
		n++
	}
	return n
}

func Zero() bool {
	var sc bufio.Scanner
	return sc.Scan()
}

func Closure(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	f := func() bool { return sc.Scan() }
	n := 0
	for f() {
		n++
	}
	return n
}

type T struct{ sc *bufio.Scanner }

func Field(t *T) bool { return t.sc.Scan() }

func Discard(s string) {
	bufio.NewScanner(strings.NewReader(s))
}
