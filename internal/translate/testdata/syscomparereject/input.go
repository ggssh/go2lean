// Package syscomparereject compares writers, readers, files and loggers: the model
// has no nil and no address of them (Kit internal/terminal.go).
package syscomparereject

import (
	"io"
	"log"
	"os"
)

func WriterNil(w io.Writer) bool { return w == nil }

func NilReader(r io.Reader) bool { return nil != r }

func Stdout(w io.Writer) bool { return w == os.Stdout }

func StdoutFirst(w io.Writer) bool { return os.Stdout != w }

func Writers(w, v io.Writer) bool { return w != v }

func FileNil(f *os.File) bool { return f != nil }

func Files(f *os.File) bool { return f == os.Stdin }

func LoggerNil(l *log.Logger) bool { return nil == l }
