// Package chanloop prints a value of a local channel (issue #1047) in a loop with
// the shape of a scheduler. The channels do not translate, but the errors have
// none for the print.
package chanloop

import (
	"fmt"

	"example.com/fmtcross/depchan"
)

type Bad struct{ X int }

func (b Bad) Error() string {
	for b.X != 0 {
		b.X -= 2
	}
	return "bad"
}

func (b Bad) String() string { return b.Error() }

type childEvent string

// loop has the shape of a function that runs events.
//
//lean:ensures true
func Loop(names []string) error {
	events := make(chan any, 2*len(names)+3)
	pill := struct{}{}
	for _, name := range names {
		events <- name
	}
	go func() {
		defer func() { events <- pill }()
		events <- childEvent("a")
	}()
	put(events, len(names))
	if len(events) > cap(events) || events == nil {
		depchan.Drain(events)
	}
	for {
		select {
		case event := <-events:
			switch x := event.(type) {
			case struct{}:
				close(events)
				return nil
			case string:
				fmt.Println(x)
			default:
				return fmt.Errorf("unexpected event: %v", event)
			}
		}
	}
}

func put(c chan<- any, n int) {
	if n > 0 {
		put(c, n-1)
		c <- n
	}
}
