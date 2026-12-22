package app

import "example.com/recursionpkg/lib"

//lean:may_panic
//lean:ensures result == 99
func Caller() int { return lib.Wrap(3) }

//lean:may_panic
func Fine(n int) int { return lib.Plain(n) }

func helper() int { return lib.Wrap(3) }

// ThroughHelper reaches the recursion of lib through a function of app.
//
//lean:may_panic
//lean:ensures result == 99
func ThroughHelper() int { return helper() }

//lean:may_panic
//lean:ensures result == 99
func ErrorText() int {
	_ = lib.New().Error()
	return 1
}

func NoPanic() int { return lib.Wrap(4) }
