// Package deporigin has functions and an interface with no model (issue #1048).
package deporigin

type Runner interface{ Run(x any) error }

// Send has no model: a channel does not translate.
func Send(x any) {
	c := make(chan any, 1)
	c <- x
}

func Kept(x any) int { return 1 }

type Box struct{ X any }

func (b Box) Send() { Send(b.X) }
