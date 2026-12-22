package deep

import "example.com/recursionpkg/mid"

// ErrorText reaches the recursion of a package that it does not import.
//
//lean:may_panic
//lean:ensures result == 99
func ErrorText() int {
	_ = mid.New().Error()
	return 1
}
