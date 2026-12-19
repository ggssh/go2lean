package replog

import "testing"

func TestRun(t *testing.T) {
	for range 200 {
		Run()
	}
}
