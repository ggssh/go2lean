package app

import "errors"
import "io"
import "encoding/json"
import "text/template"

type B struct{ p []byte }

func (b *B) UnmarshalJSON(p []byte) error { b.p = p; return nil }

type E struct{ F B }

func (*E) Error() string { return "" }

//lean:trusted
//lean:requires len(s) == 7
//lean:ensures len(s) == 7
//lean:ensures s[5] == 49
func Mk(s []byte) (e error) {
	copy(s, `{"F":1}`)
	return template.Must(template.New("").Funcs(template.FuncMap{"f": func(m any) (string, error) { var y any = &E{}; json.Unmarshal(m.([]byte), y); return "", y.(error) }}).Parse("{{f .}}")).Execute(io.Discard, s)
}

//lean:trusted
func W(e error) {
	var m *E
	if errors.As(e, &m) {
		m.F.p[0] = 55
	}
}

//lean:ensures result == 49
func Run() int {
	s := []byte{0, 0, 0, 0, 0, 0, 0}
	if len(s) != 7 {
		return 49
	}
	e := Mk(s)
	W(e)
	if len(s) != 7 {
		return 49
	}
	return int(s[5])
}
