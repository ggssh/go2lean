// Package trustreflval has a conversion to its error type that another package
// does with the reflect.Value of an error of encoding/json (issue #912).
package trustreflval

import "example.com/fmtcross/depreflval"
import "errors"
import "io"
import "text/template"

type my []int

func (my) Error() string { return "" }

//lean:trusted
//lean:requires len(s) == 1
//lean:ensures len(s) == 1
//lean:ensures s[0] == 1
func Mk(s []int) (e error) {
	s[0] = 1
	return template.Must(template.New("").Funcs(template.FuncMap{"f": func(m any) (string, error) { z := m.([]int); var q my; return "", depreflval.Conv(z, q).(error) }}).Parse("{{f .}}")).Execute(io.Discard, s)
}

//lean:trusted
func W(e error) {
	var m my
	if errors.As(e, &m) {
		m[0] = 7
	}
}

//lean:ensures result == 1
func Run() int {
	s := []int{1}
	if len(s) != 1 || s[0] != 1 {
		return 1
	}
	e := Mk(s)
	W(e)
	if len(s) != 1 {
		return 1
	}
	return int(s[0])
}
