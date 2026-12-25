// Package lastok prints errors that only the function has (issue #1046), in a
// program that can write an error of the standard library with reflect, and that
// has an Error method that can run forever.
package lastok

import (
	"errors"
	"fmt"
	"io/fs"
	"log"
	"os"
	"path/filepath"
	"strconv"

	"example.com/fmtcross/deplast"
)

type Bad struct{ X int }

func (b Bad) Error() string {
	for b.X != 0 {
		b.X -= 2
	}
	return "bad"
}

//lean:ensures true
func Mkdir(name string) error {
	if err := os.MkdirAll(name, 0o755); err != nil && !errors.Is(err, fs.ErrExist) {
		return fmt.Errorf("failed to create %q: %w", name, err)
	}
	return nil
}

//lean:ensures true
func StatAll(names []string) error {
	for _, name := range names {
		_, err := os.Stat(name)
		if err != nil {
			return fmt.Errorf("failed to stat %q: %w", name, err)
		}
	}
	return nil
}

// Again uses one variable for two errors, and only the second one is unknown.
//
//lean:ensures true
func Again(name string, other error) (string, error) {
	_, err := os.Stat(name)
	if err != nil {
		return fmt.Sprintf("no file: %v", err), nil
	}
	err = other
	return "", err
}

//lean:ensures true
func Branches(s string) string {
	var err error
	out := fmt.Sprint(err)
	n, err := strconv.Atoi(s)
	if n > 9 && err != nil {
		return "very large"
	}
	if n > 3 {
		out += "large"
	} else if err == nil {
		out += "small"
	} else {
		switch {
		case n == 0:
			out += fmt.Sprintf("%v", (err))
		default:
			out += err.Error()
		}
	}
	return out
}

//lean:ensures true
func Init(s string) string {
	switch n, err := strconv.Atoi(s); n {
	case 0:
		return fmt.Sprint(err)
	}
	return ""
}

//lean:ensures true
func Wrap(s string) string {
	_, err := strconv.Atoi(s)
	err = fmt.Errorf("a: %w", err)
	err = fmt.Errorf("b: %w", err)
	log.Println(err)
	return fmt.Sprint(err)
}

//lean:ensures true
func Dep(s string, n int) string {
	if err := deplast.Check(n); err != nil {
		return fmt.Sprint(err)
	}
	return ""
}

// Clauses gives the variable another value in each clause.
//
//lean:ensures true
func Clauses(n int, s string, other error) string {
	_, err := strconv.Atoi(s)
	switch n {
	case 0:
		err = other
	case 1:
		return fmt.Sprint(err)
	}
	if err != nil {
		return "error"
	}
	return ""
}

// parse returns the error before the use in the second print.
func parse(s string) (int, error) {
	n, err := strconv.Atoi(s)
	if n > 5 {
		return n, err
	}
	fmt.Println(err)
	return 0, fmt.Errorf("parse: %w", err)
}

//lean:ensures true
func Parse(s string) string {
	_, err := parse(s)
	return fmt.Sprint(err)
}

//lean:trusted
func open(name string) error { return deplast.Open(name) }

//lean:trusted
func stat(name string) error { return deplast.Stat(name) }

// walk has the shape of a function that watches the files of a directory.
//
//lean:trusted
func walk(root string) error {
	return filepath.Walk(root, func(path string, info fs.FileInfo, err error) error {
		if err != nil {
			return err
		}
		if err := os.Chmod(path, 0o755); err != nil {
			return fmt.Errorf("failed to change %q: %w", path, err)
		}
		return nil
	})
}

//lean:trusted
func walkDir(root string) error {
	return filepath.WalkDir(root, func(_ string, _ fs.DirEntry, err error) error { return err })
}

//lean:ensures true
func Walk(root string) string {
	a, b, c, d := walk(root), walkDir(root), open(root), stat(root)
	return fmt.Sprint(a) + fmt.Sprint(b) + fmt.Sprint(c) + fmt.Sprint(d)
}
