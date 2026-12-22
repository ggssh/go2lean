package mid

import "example.com/recursionpkg/far"

// New gives an error of a package that app does not import.
func New() error { return far.New() }
