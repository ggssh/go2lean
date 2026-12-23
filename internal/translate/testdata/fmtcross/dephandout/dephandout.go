// Package dephandout has generic functions, and //lean:trusted ones among
// them that make a value of the type parameter (issue #867).
package dephandout

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

type Box[T any] struct{ V T }

//lean:trusted
func Get[T any](v any) T { x, _ := v.(T); return x }

func Via[T any]() T { return Get[T](1) }

//lean:trusted
func (b Box[T]) Get() T { return b.V }

//lean:trusted
func Each[F any](f F) { any(f).(func(I))(S{1}) }

func Kept[T any](x T) T { return x }

//lean:ensures result <= 1
func Use(x I) int { return 1 }
