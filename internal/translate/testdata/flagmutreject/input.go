package flagmutreject

import (
	"flag"
	"fmt"
)

var global int

func Exit(args []string) int {
	fs := flag.NewFlagSet("t", flag.ExitOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	fs.Parse(args)
	return n
}

func Param(args []string, n *int) {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	fs.IntVar(n, "n", 1, "")
	fs.Parse(args)
}

func Global(args []string) {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	fs.IntVar(&global, "n", 1, "")
	fs.Parse(args)
}

func Int64(args []string) int64 {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int64
	fs.Int64Var(&n, "n", 1, "")
	fs.Parse(args)
	return n
}

func Twice(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var a, b int
	fs.IntVar(&a, "a", 1, "")
	fs.IntVar(&a, "b", 1, "")
	fs.Parse(args)
	return a + b
}

func Write(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	n = 5
	fs.Parse(args)
	return n
}

func Alias(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	p := &n
	fs.Parse(args)
	return *p
}

func Closure(args []string) func() int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	fs.Parse(args)
	return func() int { return n }
}

func ErrText(args []string) string {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	if err := fs.Parse(args); err != nil {
		return err.Error()
	}
	return ""
}

func ErrEscape(args []string) error {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	err := fs.Parse(args)
	fmt.Println(n)
	return err
}

func ArgsWrite(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	fs.Parse(args)
	args[0] = "x"
	return n
}

func Conditional(args []string, c bool) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	if c {
		fs.Parse(args)
	}
	return n
}

func SecondParse(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	fs.Parse(args)
	fs.Parse(args)
	return n
}

func Pass(fs *flag.FlagSet) { fs.Parse(nil) }

func Escapes(args []string) *flag.FlagSet {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	return fs
}

func UsageSet(args []string) {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	fs.Usage = func() {}
	fs.Parse(args)
}
func ArgsNilCap(args []string) (bool, int) {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 7, "")
	fs.Parse(args)
	return fs.Args() == nil, cap(fs.Args())
}
func ArgsAppend(args []string) []string {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 7, "")
	fs.Parse(args)
	return append(fs.Args(), "x")
}
