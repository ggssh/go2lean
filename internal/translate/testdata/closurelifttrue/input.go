// Package closurelifttrue declares true again.
package closurelifttrue

const true = false

//lean:ensures result == 0
func F(a int) int {
	const c = 1 == 1
	s := 0
	//lean:ensures s == 1
	f := func() {
		if !c {
			s = 1
		}
	}
	f()
	return s
}
