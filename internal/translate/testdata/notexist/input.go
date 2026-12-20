package notexist

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
)

var ErrGone = errors.New("gone")

func Sentinel() bool { return os.IsNotExist(os.ErrNotExist) }

func FsSentinel() bool { return os.IsNotExist(fs.ErrNotExist) }

func Own() bool { return os.IsNotExist(ErrGone) }

func Wrapped() bool { return os.IsNotExist(fmt.Errorf("open: %w", fs.ErrNotExist)) }

func New() bool { return os.IsNotExist(errors.New("x")) }

func Nil() bool { return os.IsNotExist(nil) }

func Local() bool {
	err := fmt.Errorf("x %d", 1)
	return os.IsNotExist(err)
}

func Joined() bool { return os.IsNotExist(errors.Join(os.ErrNotExist, ErrGone)) }
