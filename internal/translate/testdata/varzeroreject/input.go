package varzeroreject

// A variable with no value is the zero value only if it is plain data that no
// function writes (issue #439).
var W [4]byte

var S []byte

var P *int

func Set() { W[0] = 1 }

func Use() int { return len(S) }

func Ptr() bool { return P == nil }
