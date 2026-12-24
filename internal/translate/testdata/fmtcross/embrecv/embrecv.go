// Package embrecv: a type local to a function embeds a nil pointer, and its method has a pointer receiver.
package embrecv

type In struct{ S string }

func (i *In) Error() string { return i.S }

//lean:trusted
func mk() error {
	type W struct{ *In }
	return W{}
}

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
