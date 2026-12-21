package errormethodsets

import "errors"

var ErrSentinel = errors.New("sentinel")

type Mixed struct{}

func (Mixed) Error() string { return "mixed" }

func (*Mixed) Unwrap() error { return ErrSentinel }

type Text string

func (Text) Error() string { return "text" }

func (*Text) Unwrap() error { return ErrSentinel }

func Value() (bool, bool) {
	var err error = Mixed{}
	return errors.Is(err, ErrSentinel), errors.Unwrap(err) == nil
}

func Pointer() (bool, bool, bool) {
	var err error = &Mixed{}
	var target *Mixed
	ok := errors.As(err, &target)
	return errors.Is(err, ErrSentinel), errors.Unwrap(err) == ErrSentinel, ok && target != nil
}

func TextValue() (bool, bool) {
	var err error = Text("text")
	return errors.Is(err, ErrSentinel), errors.Unwrap(err) == nil
}
