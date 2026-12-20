package flagmut

import (
	"errors"
	"flag"
)

// Parse stores the flags that it got before an error too.
func Run(args []string) (int, bool, string, int, bool) {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	var v bool
	var s string
	fs.IntVar(&n, "n", 3, "count")
	fs.BoolVar(&v, "v", false, "verbose")
	fs.StringVar(&s, "s", "x", "name")
	err := fs.Parse(args)
	if err != nil {
		return n, v, s, fs.NArg(), errors.Is(err, flag.ErrHelp)
	}
	return n, v, s, fs.NArg(), false
}

func InIf(args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	n := 1
	fs.IntVar(&n, "n", 7, "count")
	if err := fs.Parse(args); err != nil {
		return -n
	}
	return n + len(fs.Args())
}

func Defaults() int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 5, "count")
	return n
}
