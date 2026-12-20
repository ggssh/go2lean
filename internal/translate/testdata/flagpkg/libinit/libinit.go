package libinit

import "flag"

func init() {
	var x int
	flag.IntVar(&x, "n", 0, "")
}

func Id(x int) int { return x }
