package libb

import "flag"

func Register() {
	var x int
	flag.IntVar(&x, "n", 0, "")
}
