// Package flag has a variable that package setter writes (issue #841).
package flag

var Limit = 1

func Get() int { return Limit }
