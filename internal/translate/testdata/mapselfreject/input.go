// Package mapselfreject has maps of slices or maps that contain their own
// type: Lean cannot define them.
package mapselfreject

type M map[string]M

type R map[string][]R

type T struct {
	kids map[string][]T
	n    int
}

type P struct{ next map[string][]*P }

func Maps(m M, r R) int { return len(m) + len(r) }

func Struct(t T) int { return t.n }

func Pointer(p P) int { return len(p.next) }
