package errorfwrap

import (
	"errors"
	"fmt"
	"io"
)

// In Go these wrap the operand: the flags, the width and the precision
// change the text, not the wrapping.
func Flags(err error) []error {
	return []error{
		fmt.Errorf("%w", err),
		fmt.Errorf("%5w", err),
		fmt.Errorf("%-w", err),
		fmt.Errorf("%+w", err),
		fmt.Errorf("% w", err),
		fmt.Errorf("%0w", err),
		fmt.Errorf("%.2w", err),
		fmt.Errorf("%.w", err),
		fmt.Errorf("%5.2w", err),
	}
}

// %w %w wraps both. The extra operand does not change the wrapping of the
// first %w.
func Several(a, b error) []error {
	return []error{
		fmt.Errorf("%w %w", a, b),
		fmt.Errorf("%d: %w", 1, a),
		fmt.Errorf("%%w %w", a),
	}
}

// The operand of %w is evaluated once, and after the earlier operands.
var trace []int

func pick(n int, err error) error {
	trace = append(trace, n)
	return err
}

func Once() error {
	return fmt.Errorf("%v %w %v", pick(1, io.EOF), pick(2, io.EOF), pick(3, io.EOF))
}

func Is() bool {
	return errors.Is(fmt.Errorf("%.2w", io.EOF), io.EOF)
}
