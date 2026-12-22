package reflecttag

import "reflect"

func Get(tag reflect.StructTag, key string) string { return tag.Get(key) }

func Converted(tag string, key string) string { return reflect.StructTag(tag).Get(key) }

func Local(key string) string {
	var zero reflect.StructTag
	const tag reflect.StructTag = `  skip:"\q" café:"\u263a" json:"field,omitempty"json:"duplicate"`
	return zero.Get(key) + tag.Get(key)
}

func Indirect(key string) string {
	tag := reflect.StructTag(`json:"field"`)
	p := &tag
	return p.Get(key)
}

func NilReceiver(key string) string {
	var p *reflect.StructTag
	return p.Get(key)
}

func ReceiverOperand(i int) string {
	return ([]reflect.StructTag{`json:"first"`, `json:"second"`})[i].Get("json")
}

func KeyOperand(i int) string {
	return reflect.StructTag(`json:"value"`).Get(([]string{"json", "xml"})[i])
}
