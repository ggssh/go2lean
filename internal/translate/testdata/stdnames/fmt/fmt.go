// Package fmt has a method Sprintf (issue #841).
package fmt

type P struct{ K int }

//lean:ensures result == "local"
func (p P) Sprintf(format string, n int) string { return "local" }

//lean:ensures result == "local"
func F() string {
	var p P
	return p.Sprintf("%d", 7)
}
