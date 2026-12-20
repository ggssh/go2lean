# Read-only reflection

The [metadata model](../lean/Go2Lean/Reflect.lean) and
[text operations](../lean/Go2Lean/ReflectText.lean) cover a limited
part of Go 1.24.11 reflection. Translator integration is tracked in
[#620](https://github.com/kitproj/go2lean/issues/620). The standard library
inventory counts only operations with translator dispatch.

## What the translator must preserve

Evaluate the argument exactly once, including any side effects and panics,
before projecting its type. Use the Go type after defaulting untyped
constants and resolving aliases. For example, `byte` and `uint8` share a
tag, and `int` and `int64` have distinct tags even on a 64-bit target.
Type equality is structural only for the supported builtins and unnamed
pointers, arrays, slices and maps. Array lengths must fit a Go int and
map keys must be comparable.

| Input | TypeOf | Value.IsValid | Value.Kind | Value.Type |
|---|---|---|---|---|
| nil interface | nil | false | Invalid | panics |
| typed nil `*int` | `*int` | true | Pointer | `*int` |
| typed nil `[]byte` | `[]uint8` | true | Slice | `[]uint8` |
| `int64(0)` | `int64` | true | Int64 | `int64` |

Calling a method of a nil Type panics. Type.Elem requires an array, map,
pointer or slice in this subset. Type.Key requires a map and Type.Len
requires an array. Type.Name returns the builtin name or an empty string
for an unnamed composite. Type.PkgPath is empty for this domain.

## Rejection boundaries

Reject unknown dynamic types, user-defined types and unsupported nested
types. A static interface type alone cannot determine its dynamic type.
A reflected Value stores only its type metadata. It must never escape to
an observer that can compare values, inspect or change the payload, test
addressability or nilness, dereference a pointer, or recover the original
interface. In particular, knowing the type of a pointer supports Type.Elem
but gives no information about the result of Value.Elem. Panic text and
stack traces are outside the contract.

The [metadata tests](../internal/diff/reflect_metadata_test.go) compare
Go observations with Lean, including the typed nil and wrong-kind cases.
