// Package truststate has //lean:trusted functions that change the state of
// another package, with no call that go2lean sees (issue #891).
package truststate

import "example.com/fmtcross/deptrust"

//lean:trusted
func Hook() { deptrust.Do() }

//lean:trusted
func Dynamic() { any(deptrust.C{}).(interface{ Foo() }).Foo() }

//lean:ensures result == 0
func Run() int {
	n := deptrust.Get()
	Hook()
	Dynamic()
	return deptrust.Get() - n
}
