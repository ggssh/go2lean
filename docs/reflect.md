# Reflection metadata and copied scalars

The [metadata model](../lean/Go2Lean/Reflect.lean) and
[text operations](../lean/Go2Lean/ReflectText.lean) cover a limited
part of Go 1.24.11 reflection. The translator dispatches to them since
[#620](https://github.com/kitproj/go2lean/issues/620): see "Reflect" in
[the subset](subset.md) for the forms that translate and the ones that are
errors. The standard library inventory counts only operations with
translator dispatch.

## What the translator must preserve

Evaluate the argument exactly once, including any side effects and panics,
before projecting its type. Use the Go type after defaulting untyped
constants and resolving aliases. For example, `byte` and `uint8` share a
tag, and `int` and `int64` have distinct tags even on a 64-bit target.
Type equality uses structural identity for builtins and unnamed pointers,
arrays, slices and maps. A concrete pointer can also point to a
package-scope, non-generic named struct or interface of a library package.
The package import path and declared name identify the pointed-to type.
Its `String` uses the package name and declared name, so two types can
have the same display text and different identities. A type declared in
the current package requires a known Go import path from the package
being translated. Array lengths must
fit a Go int and map keys must be comparable.

| Input | TypeOf | Value.IsValid | Value.Kind | Value.Type |
|---|---|---|---|---|
| nil interface | nil | false | Invalid | panics |
| typed nil `*int` | `*int` | true | Pointer | `*int` |
| typed nil `[]byte` | `[]uint8` | true | Slice | `[]uint8` |
| `int64(0)` | `int64` | true | Int64 | `int64` |

Calling a method of a nil Type panics. Type.Elem requires an array, map,
pointer or slice in this subset. Type.Key requires a map and Type.Len
requires an array. Type.Name returns the declared or builtin name and is empty for an
unnamed composite. Type.PkgPath carries the import path of a named
declaration and is empty for builtins and unnamed composites.

A closed `TypeOf` operand may also have the type of a package-scope
non-generic named struct or scalar, or an unnamed pointer, slice, array
or map involving those types. A composite descriptor may contain the
empty interface, as in `TypeOf(map[string]any{})` or
`TypeOf(new(any)).Elem()`. The empty interface has kind Interface, the
display text `interface {}`, and empty name and package path.

An unexported package variable that no code writes or takes the address of
can have a closed `TypeOf` initializer. The operand can be a constant,
untyped nil, a conversion of untyped nil, the builtin `new(T)`, an empty
composite literal or the address of one, provided its metadata is
represented. A direct `.Elem()` is also supported when
`TypeOf` has a concrete pointer operand. These expressions have no
observable effects or panics, so the translator emits a type descriptor
directly. Ordinary operands still run with their effects and panics.


## Copied scalars

`Bool`, `Int` and `Uint` accept copied values of the matching Go kinds and
panic on the invalid Value or the wrong kind. The integer getters sign-extend
or zero-extend the original width. `String` returns the original bytes for
string values, `<invalid Value>` for the zero Value and `<T Value>` for other
represented types. Local package-scope named scalars preserve their declared
name and runtime import path, with the kind of the underlying scalar. Float
payloads and open-world boxing remain outside this stage. A known immutable
package initializer can box an inert operand before calling `TypeOf`.

## Local struct fields

A restricted set of field metadata and live scalar operations lowers to
ordinary Go field access. The permitted receiver, lifetime, index and
evaluation rules are documented with [tracked local fields](reflect-fields.md).

## Rejection boundaries

Unknown dynamic types and unsupported defined or nested type shapes are
rejected. A static interface operand alone cannot determine its dynamic
type. An immediate conversion to an empty interface preserves the dynamic
type of its operand. For example, `reflect.ValueOf(any(int8(3)))` keeps the
`int8` type, and the operand runs once before reflection. Private, package-local
helpers can take modeled Values or Types when every use of the helper is a
direct call. Other entries and function values have an unchecked caller
boundary.

The named interface descriptor is the static element of a concrete
pointer and has no method or field metadata.
A reflected Value stores its type identity and the payload of a represented
boolean, integer or string copied by ValueOf. It cannot escape to
an observer that can compare values, change the payload, test
addressability or nilness, dereference a pointer, or recover the original
interface. In particular, knowing the type of a pointer supports Type.Elem
but gives no information about the result of Value.Elem. Panic text and
stack traces are outside the contract.

The [metadata tests](../internal/diff/reflect_metadata_test.go) compare
Go observations with Lean, including the typed nil and wrong-kind cases.
The [translated probes](../internal/diff/testdata/reflectmeta/reflectmeta.go)
(`TestReflectMeta`) compare translated programs with Go through `run-diff`:
every supported kind, byte and rune, untyped constants, typed nils, the nil
interface, the zero Value and Type, nested composites, every Kind.String
value of a byte and large ones, type identity, switches, and the panics of
Value.Type, the nil Type and Elem, Key and Len. They also check nominal
identity across packages with equal display names, immutable initializers,
and the effects of evaluating concrete pointer operands.

## Tag strings

The [tag scanner](../lean/Go2Lean/ReflectTag.lean) models direct calls to
`reflect.StructTag.Get` and `Lookup` on string values. It follows Go 1.24.11, including
byte-level key validation, escaped quote scanning and decoding only the
first matched literal. `Lookup` reports a successful decode even for an
empty value. A missing key or malformed input that stops the scan returns
the empty string and `false`. `Get` returns the string component. Tests
compare all possible single-byte key names, representative malformed and
escaped literals, and translated calls. [Tag comparison tests](../internal/translate/leanmatrix/reflect_tag_test.go)
