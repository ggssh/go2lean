package notexistreject

import (
	"errors"
	"os"
)

func File(name string) bool {
	_, err := os.ReadFile(name)
	return os.IsNotExist(err)
}

func Param(err error) bool { return os.IsNotExist(err) }

func Changed() bool {
	err := errors.New("x")
	err = os.ErrNotExist
	return os.IsNotExist(err)
}

func Call(name string) bool { return os.IsNotExist(open(name)) }

func open(name string) error {
	_, err := os.Stat(name)
	return err
}
