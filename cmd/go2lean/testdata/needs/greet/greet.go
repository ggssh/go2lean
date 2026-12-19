// Package greet has no contracts, so only go2lean needs -all looks at it.
package greet

import (
	"os"
	"strconv"
)

// Hello greets the user.
func Hello() string {
	return "hello " + strconv.Itoa(os.Getppid())
}

// Host gives the name of the host.
func Host() string {
	name, err := os.Hostname()
	if err != nil {
		return ""
	}
	return name
}
