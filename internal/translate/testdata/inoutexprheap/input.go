// Package inoutexprheap calls a function that writes an argument in an expression
// of a function that uses a variable of the package: the order of the two would
// count.
package inoutexprheap

var total int

func bump(p *int) int {
	*p++
	total += *p
	return *p
}

func Total(k int) int {
	x := k
	return total + bump(&x)
}
