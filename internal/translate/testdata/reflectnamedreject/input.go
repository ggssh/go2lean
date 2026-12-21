package reflectnamedreject

import "reflect"

type Nominal struct{}
type Generic[T any] struct{}
type Number int

func unsupportedKinds(n Nominal, g *Generic[int], i *Number) {
	reflect.TypeOf(n)
	reflect.TypeOf(g)
	reflect.TypeOf(i)
}

func localType() reflect.Kind {
	type Nominal struct{}
	return reflect.TypeOf((*Nominal)(nil)).Elem().Kind()
}

func sideEffect() *Nominal { panic("must run") }

func new(_ struct{}) *Nominal { return sideEffect() }

var effect = reflect.TypeOf(sideEffect())
var shadowed = reflect.TypeOf(new(struct{}{}))
var wrongKind = reflect.TypeOf(1).Elem()
var invalid = reflect.TypeOf(nil).Elem()
var Exported = reflect.TypeOf((*Nominal)(nil))
var changed = reflect.TypeOf((*Nominal)(nil))
var changedDuringInit = reflect.TypeOf((*Nominal)(nil))
var boxed any = reflect.TypeOf((*Nominal)(nil))

func change() { changed = nil }
func init()   { changedDuringInit = nil }
