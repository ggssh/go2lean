// Package embok: a type that embeds a value has a method that cannot panic.
package embok

type In struct{ S string }

func (i In) Error() string { return i.S }

//lean:trusted
func mk() error {
	type W struct{ In }
	return &W{}
}

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
