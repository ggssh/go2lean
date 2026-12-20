// Package osfiles has files, the environment, flags, a logger and sync.Once,
// for go2lean issue #59. The model does not know the files, the environment
// or the flags: each is an input that a proof cannot use, and what a function
// writes is not in the model. So a proof is about what the function returns.
//
// A function that takes an io.Writer is not in the differential test
// (go2lean run-diff): it changes files or the state of the process, or it
// reads a value that the model cannot know (os.Args). The functions that
// read only a name that no file has, and the environment of a test, give the
// same result in Go and in the model.
package osfiles

import (
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"sync"
	"time"
)

// Exists tells if the file or directory name can be read.
//
//lean:ensures true
func Exists(name string) bool {
	_, err := os.Stat(name)
	return err == nil
}

// Kind gives -1 if name has no information, 1 for a directory and 0 for
// another file.
//
//lean:ensures -1 <= result && result <= 1
func Kind(name string) int {
	fi, err := os.Stat(name)
	if err != nil {
		return -1
	}
	if fi.IsDir() {
		return 1
	}
	return 0
}

// SizeOf gives the size of the file name, or def if it has no information.
//
//lean:ensures true
func SizeOf(name string, def int64) int64 {
	fi, err := os.Stat(name)
	if err != nil {
		return def
	}
	return fi.Size()
}

// Lines counts the new lines in the file name, or gives -1 if it cannot be
// read.
//
//lean:ensures result >= -1
func Lines(name string) int {
	data, err := os.ReadFile(name)
	if err != nil {
		return -1
	}
	n := 0
	//lean:invariant 0 <= n && n <= iterations()
	for _, b := range data {
		if b == '\n' {
			n++
		}
	}
	return n
}

// Opens tells if name can be opened for reading. The file is closed by
// defer.
//
//lean:ensures true
func Opens(name string) bool {
	f, err := os.Open(name)
	if err != nil {
		return false
	}
	defer f.Close()
	return true
}

// ReadLen gives the number of bytes that r gives, or -1 if it fails. An io.Reader that the
// program supplies has no model (its Read can panic, issue #593), so ReadLen is trusted.
//
//lean:trusted
//lean:may_panic
//lean:ensures result >= -1
func ReadLen(r io.Reader) int {
	data, err := io.ReadAll(r)
	if err != nil {
		return -1
	}
	return len(data)
}

// Fill reads some bytes of f into buf and gives the count: between 0 and
// len(buf). The length of buf does not change.
//
//lean:ensures 0 <= result && result <= len(buf)
//lean:ensures len(buf) == len(old(buf))
func Fill(f *os.File, buf []byte) int {
	n, err := f.Read(buf)
	if err != nil {
		return 0
	}
	return n
}

// Retry tries to open name up to three times, and gives the number of the
// try that worked, or 0. A second open of a file can work when the first did
// not, so each call of Opens is a new input (issue #138).
//
//lean:ensures 0 <= result && result <= 3
func Retry(name string) int {
	//lean:invariant 0 <= i && i <= 3
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ {
		if Opens(name) {
			return i + 1
		}
	}
	return 0
}

// ReadN reads r into buf up to n times, and gives the number of bytes. Each
// Read gives a new count, at most len(buf).
//
// An io.Reader that the program supplies has no model (its Read can panic, issue #593), so
// ReadN is trusted.
//
//lean:trusted
//lean:may_panic
//lean:requires 0 <= n && n <= 1000 && len(buf) <= 1000
//lean:ensures 0 <= result && result <= 1000000
func ReadN(r io.Reader, buf []byte, n int) int {
	total := 0
	for i := 0; i < n; i++ {
		k, err := r.Read(buf)
		if err != nil {
			break
		}
		total += k
	}
	return total
}

// Copy copies the file src to dst, and reports each step to w.
//
//lean:ensures true
//lean:may_panic
func Copy(w io.Writer, dst, src string) error {
	in, err := os.Open(src)
	if err != nil {
		return err
	}
	defer in.Close()
	out, err := os.Create(dst)
	if err != nil {
		return err
	}
	defer out.Close()
	io.Copy(out, in)
	fmt.Fprintf(w, "copied %s\n", src)
	return out.Sync()
}

// Save writes data to the file name in a new directory dir.
//
//lean:requires len(dir) < 1000000 && len(name) < 1000000
//lean:ensures true
//lean:may_panic
func Save(w io.Writer, dir, name string, data []byte) error {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	io.WriteString(w, "saving\n")
	return os.WriteFile(dir+"/"+name, data, 0o644)
}

// Tidy removes the file name and gives the directory.
//
//lean:ensures true
//lean:may_panic
func Tidy(w io.Writer, name string) (string, error) {
	if err := os.Remove(name); err != nil {
		return "", err
	}
	fmt.Fprintln(w, "removed", name)
	return os.Getwd()
}

// EnvOr gives the environment variable key if it is set and not empty, and
// def if not.
//
//lean:ensures len(result) > 0 || len(def) == 0
func EnvOr(key, def string) string {
	if v, ok := os.LookupEnv(key); ok && v != "" {
		return v
	}
	return def
}

// Export sets a variable. The model has no state for the environment, so a
// function that sets a variable does not read one.
//
//lean:requires len(key) < 1000000
//lean:ensures true
//lean:may_panic
func Export(w io.Writer, key, value string) error {
	fmt.Fprintln(w, "export", key)
	if err := os.Setenv(key, value); err != nil {
		return err
	}
	return os.Unsetenv(key + "_OLD")
}

// Args writes the arguments of the program to w and counts the variables of
// the environment.
//
//lean:ensures result >= 0
//lean:may_panic
func Args(w io.Writer) int {
	fmt.Fprintln(w, os.Args)
	return len(os.Environ())
}

// FirstArg gives the first argument that is not a flag, or def.
//
//lean:ensures true
func FirstArg(def string) string {
	if flag.NArg() > 0 {
		return flag.Arg(0)
	}
	return def
}

// Configure defines the flags of the program, reads them and writes a
// summary to w.
//
//lean:may_panic
//lean:ensures true
func Configure(w io.Writer) (string, int) {
	var name string
	var count int
	var verbose bool
	var wait time.Duration
	flag.StringVar(&name, "name", "world", "who")
	flag.IntVar(&count, "count", 1, "how many")
	flag.BoolVar(&verbose, "verbose", false, "print more")
	flag.DurationVar(&wait, "wait", time.Second, "how long")
	limit := flag.Duration("limit", time.Minute, "the limit")
	flag.Parse()
	if verbose && *limit > wait {
		fmt.Fprintln(w, name, count, len(flag.Args()))
	}
	return name, count
}

// NewLogger makes a logger that writes to w.
//
//lean:requires len(prefix) < 1000000
//lean:ensures true
func NewLogger(w io.Writer, prefix string) *log.Logger {
	log.SetFlags(0)
	log.SetPrefix("osfiles: ")
	l := log.New(w, prefix, log.LstdFlags|log.Lshortfile)
	l.SetFlags(log.LstdFlags)
	l.SetPrefix(prefix + ": ")
	return l
}

// Warn writes a warning with l and with the default logger.
//
//lean:ensures true
func Warn(l *log.Logger, msg string) {
	l.Printf("warning: %s", msg)
	l.Println("warning", msg)
	l.Print(msg)
	log.Println("warning", msg)
}

// Positive gives n. The logger panics if n is not positive, which the
// contract permits with may_panic.
//
//lean:may_panic
//lean:ensures result == n && n > 0
func Positive(l *log.Logger, n int) int {
	if n <= 0 {
		l.Panicf("not positive: %d", n)
	}
	return n
}

// Nonzero gives n, and stops the program with the logger if n is 0. The
// package function log.Panic stops it if n is negative.
//
//lean:may_panic
//lean:ensures result == n && n > 0
func Nonzero(l *log.Logger, n int) int {
	if n == 0 {
		l.Fatalf("zero")
	}
	if n < 0 {
		log.Panic("negative")
	}
	return n
}

// Cache has a value that is made once.
type Cache struct {
	once sync.Once
	n    int
}

// Warm makes the cache ready the first time, and does nothing after: the
// count does not change.
//
//lean:requires c != nil
//lean:ensures c != nil && c.n == lean_old(c.n)
func (c *Cache) Warm() {
	c.once.Do(func() {})
}

// WarmTwice calls Warm two times.
//
//lean:requires c != nil
//lean:ensures c.n == lean_old(c.n)
func (c *Cache) WarmTwice() {
	c.Warm()
	c.Warm()
}
