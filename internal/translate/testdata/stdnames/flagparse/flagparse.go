// Package main calls the method Parse of a flag set, which is not flag.Parse:
// the flag n is not parsed (issue #841).
package main

import (
	"flag"
	"fmt"
)

func main() {
	n := flag.Int("n", 1, "")
	k := 0
	fs := flag.NewFlagSet("x", flag.ContinueOnError)
	fs.IntVar(&k, "k", 1, "")
	fs.Parse([]string{"-k=2"})
	fmt.Println(*n)
}
