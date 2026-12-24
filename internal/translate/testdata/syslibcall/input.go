// Package syslibcall calls library functions that a concurrent program has no
// model for: each error names the function.
package syslibcall

import (
	"context"
	"net/http"
	"time"
)

//lean:system
func Calls() {
	ctx, cancel := context.WithCancel(context.Background())
	time.AfterFunc(time.Second, func() {
		time.Sleep(1)
	})
	go http.Get("")
	select {
	case <-ctx.Done():
	case <-time.After(1):
	}
	defer func() {
		time.Sleep(2)
	}()
	cancel()
}
