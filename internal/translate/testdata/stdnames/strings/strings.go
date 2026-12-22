// Package strings has a type Builder (issue #841).
package strings

type Builder struct{ N int }

//lean:ensures result == 42
func (b *Builder) Len() int { return 42 }

//lean:ensures result == 42
func F() int {
	var b Builder
	return b.Len()
}
