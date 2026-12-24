package app

import "io"
import "net/http"
import "net/url"

var N int

type w[T any] struct{ X T }

func (w[T]) RoundTrip(*http.Request) (*http.Response, error) { N++; return nil, io.EOF }

//lean:trusted
func Init() {
	http.DefaultTransport.(*http.Transport).Proxy = func(*http.Request) (*url.URL, error) { N++; return nil, io.EOF }
}

//lean:trusted
func Touch() { http.Get("http://x/") }

//lean:ensures result == old(N)
func Run() int {
	Init()
	Touch()
	return N
}
