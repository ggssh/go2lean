// Package unwrapdepput: it gives what Unwrap gives to a function.
package unwrapdepput

//lean:trusted
func Put[S any](e error, f func(S)) { f(e.(interface{ Unwrap() S }).Unwrap()) }
