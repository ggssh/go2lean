# Decoder reflection design

We propose a reflection model for decoder calls whose inputs and storage
the translator can track. Start with type metadata passed between translated
functions, then add scalar payloads, then add live struct field access. Keep
the external boundary closed until the translator can account for the values
a Go caller can supply. This proposal is the decision requested in the
[coordination thread](https://github.com/kitproj/go2lean/pull/312#issuecomment-7937517995)
and [#754](https://github.com/kitproj/go2lean/issues/754).

## Demand in the pinned survey

`stdinventory` on Go 1.24.11, linux/amd64, with cgo disabled reproduces
6,133 direct standard-library call sites in the 25 pinned modules. `reflect`
accounts for 1,729 sites. Of those, 748 target a mapping, the inventory marks
697 restricted, and 51 count toward the README bar. The other 981 target
unmapped declarations. The bar is 3,839 of 6,133 (62.59%), which leaves 1,068
more sites to reach 4,907 and meet the 80% MVP bar. Keep that denominator and
the existing counting rule. Even accepting every currently restricted mapped
reflection call would bring the bar only to 4,536 of 6,133 (73.96%).
[Survey and reproduction commands](../cmd/stdinventory/USAGE.md) ·
[MVP bar](https://github.com/kitproj/go2lean/issues/255)

A per-site count on those same non-test sources found 607 reflection calls in
`pelletier/go-toml/v2` v2.4.3, 404 in `mitchellh/mapstructure` v1.5.0, 267 in
`yaml.v3` v3.0.1, 212 in `BurntSushi/toml` v1.6.0, and 108 in `envconfig`
v1.4.0. Together they account for 1,598 of the 1,729 sites. The following
counts describe the whole survey and group calls by declaration. A call can
need several stages to translate. To reproduce a module total, run the same
inventory with only that module's `-survey` argument.

| Demand | Sites | What the pinned code does |
|---|---:|---|
| `ValueOf`, `TypeOf` and currently mapped observation methods | 748, of which 697 are restricted | `mapstructure.DecodeHookExec` accepts `Value` arguments and dispatches through callbacks. Pelletier TOML passes `Value` and `Type` through decoder helpers. `Value.Type` alone accounts for 224 calls. |
| `Value.Elem`, `Indirect`, `Value.IsNil` | 184 | YAML's `prepare` walks pointers, allocates missing values and probes unmarshal methods. |
| `Value.Bool`, `Int`, `Uint`, `Float`, `String` | 102 | `mapstructure` reads scalar inputs and converts according to their kinds. |
| `Type.NumField`, `Type.Field`, `Value.NumField`, `Value.Field`, `StructTag.Get`, `StructTag.Lookup` | 65 | `envconfig.gatherInfo` pairs each field with its metadata and retains field handles for later use. |
| `Value.SetBool`, `SetInt`, `SetUint`, `SetFloat`, `SetString` | 77 | `envconfig.processField` writes decoded values after checking for custom decoders. |
| `Value.Interface`, `Type.Implements`, `Value.Addr`, `Value.Set`, `reflect.New` | 265 | Pelletier TOML's `unmarshalerOf` checks concrete and pointer method sets. YAML creates values and invokes unmarshaling methods on them. |

These are demand counts. The current inventory checks concrete constructors,
methods chained from them, and a restricted set of package initializers. It
does not trace local bindings or function calls, so the restricted sites include
receivers the current translator may already be able to follow. Independently,
each decoder can still hit unsupported operations outside `reflect`.
[Inventory receiver check](../cmd/stdinventory/scan.go)

## Model and entry boundary

Today `reflect.Type` is `Option Reflect.Ty`, with `none` for a nil `Type`.
`reflect.Value` holds only an optional type descriptor. These representations
are sufficient for their current metadata observations. An arbitrary caller
can supply types outside `Ty`, a zero `Value`, an addressable field, or a read-only
field with the same type as a settable one. A proof over the current `Ty` or
`Value` domain cannot establish anything about all those Go arguments.
[Metadata model](../lean/Go2Lean/Reflect.lean) ·
[Existing boundary checks](../internal/translate/reflect.go)

Keep `Type` as optional metadata and use canonical Go type identity for equality,
switches and admitted type keys. Resolve aliases and default untyped constants.
Represent a supported named type by its declaration identity and keep the
underlying shape for `Kind` and other observations. `int` and `int64` stay
distinct. Two packages with the same display name can define distinct types.
Keep display text and field descriptors separate from identity, and use the
same descriptor whenever a type comes from `TypeOf`, `Value.Type` or another
type's field or element. Describe named field types by identity so field data
can refer back to a type without recursively expanding it. Leave local and
instantiated generic declared types and unnamed struct identity outside the
first implementation.

Track the observations each use requires. A metadata-only value can remain on
the current representation while only `IsValid`, `Kind` and `Type` observe it.
For richer uses, represent the zero `Value`, a typed copied value, or a live
location with the existing type descriptor and access permissions. Derive
the type descriptor from the copied payload or location type. A metadata-only
value must fail translation if it reaches a payload or access operation. The
translator must also reject a use if it cannot account for the needed capability
across a merge, nested value, helper result or call boundary.

### 1. Caller-supplied metadata inside translated code

Admit direct calls to translated helpers when the call graph and argument
origins establish that every `Type` or metadata-only `Value` reaching the
parameter, receiver or result comes from a modeled constructor, operation or
zero value. Start with local bindings and direct, statically resolved,
package-local helpers. Extend this to package-local methods only once their
direct callers and any escapes through method values or interfaces are checked.
An exported helper reached at a known direct call may later have a specialized
translation under the same check. Its unrestricted Go entry point still needs
its own sound input model. Keep the checks for external reflection parameters,
exported storage, function values and callbacks until their input domains can
be enforced. Apply the same rule when a pointer, struct, container or function
signature carries a reflection value indirectly.

Recognize concrete represented operands first. For an `any` operand, accept
only origins for which every possible dynamic type and payload is accounted
for. Reuse represented cases of the existing package-local `GoAny` sum where
it is already correct for the call, preserving a nil interface separately from
a boxed typed nil. Keep unknown origins rejected, including calls from arbitrary
Go callers of `any`-based decoder APIs. A generic `other` tag would lose the
type identity and method behavior these callers can observe. Evaluate ordinary
operands and receivers once in Go order,
including when only their type is used. Keep the current closed initializer
rule for immutable metadata.
[Dynamic-value encoding](../internal/translate/dyn.go) ·
[Current observations](reflect.md)

### 2. Copied scalar payloads

Support `ValueOf` and `Bool`, `Int`, `Uint` and `String` for copied values of
already represented scalar types, including named scalar types once their
identity is preserved. Use the existing scalar models to implement Go's
widths, sign extension and unsigned widening. Wrong-kind numeric or boolean
getters panic, including on a zero `Value`. `Value.String` returns string
payload bytes for string kinds, `<invalid Value>` for the zero `Value`, and
Go's `<T Value>` format for other admitted kinds. Use the existing float
conversion and observation rules for `Float` only after checking the precise
`float32` widening, signed-zero and NaN boundaries. Keep unsupported float
observations rejected in the meantime.

Reuse `GoAny` for `Interface()` only when the payload can be boxed losslessly
into a case the same call graph already models, with the original type
identity and ordinary Go copy semantics. A zero `Value` or one derived from an
unexported field panics on `Interface()`. A settable scalar field boxed into
`any` yields the current scalar value at that call. Carrying a pointer, slice
or map through `Interface()` can retain aliases and needs a separate check.
No blanket `Interface()` mapping follows from adding scalar payloads.

### 3. Struct metadata and live scalar fields

Generate direct field descriptors from `go/types` for represented
package-scope struct declarations. Support `Type.NumField`, `Type.Field(i)`,
`Value.NumField`, `Value.Field(i)`, and the `StructField` data used by the first
probes (`Name`, `Type`, `Tag` and `PkgPath`). Use Go field order and export
status. Preserve struct tag bytes and Go 1.24.11 `Get` and `Lookup` behavior,
including the distinction between a missing tag and a present empty value.
Reject unmodeled `StructField` members and promoted or embedded field lookup
paths initially. Keep Go's wrong-kind and out-of-range panics.

Start with scalar fields of represented structs copied by value or reachable
through one concrete pointer backed by an existing checked owner or typed heap
reference. An addressable `Value.Field(i)` refers to a typed path on that root.
Capture the actual root and the selected field once at field selection, then
load on each read and write back to the same storage on each set. A Go write
through an ordinary alias must be visible through a saved reflected field. A
reflective write must be visible through the root and through every supported
alias. A field of a copied struct is itself a copy for this scalar subset.
Do not allow a path if the ownership analysis cannot establish either shared
heap identity or safe writeback. Keep the first live handles local or in
checked direct helper calls. Storing one in a slice or a long-lived object,
returning it to arbitrary callers, and capturing it in a closure each need
escape and lifetime support before acceptance.

Implement pointer `Elem`, `Indirect` and pointer `IsNil` for these roots.
A typed nil pointer still has a type, kind and `IsNil() == true`. Its
`Value.Elem` and `Indirect` give the invalid `Value`, while its `Type.Elem`
still returns a type. `Indirect` returns a non-pointer input unchanged.
`Value.IsNil` on the zero `Value` or a non-nilable kind panics. Defer `IsNil`
on other nilable kinds until their representations preserve the needed
distinctions. For example, the current slice model merges nil and empty.

Track addressability separately from the read-only status imposed by an
unexported field. `CanAddr` can be true for a field whose `CanSet` and
`CanInterface` are false. The zero `Value` gives false for `CanAddr` and
`CanSet` and panics for `CanInterface`. Implement scalar setters only where
the width conversion, permission checks and write target match Go. A wrong-kind
or impermissible setter panics. `Addr` requires exposing a real alias and is a
separate extension. For the initial field tranche, defer general `Set`, `New`,
deref through interface values, pointer chains and `FieldByIndex`. In
particular, a nested nil pointer is allocated only if the Go program actually
executes an allocation and stores the pointer.
[Ownership and heap design](design/shared-memory.md) ·
[Heap model](../lean/Go2Lean/Heap.lean)

## Acceptance and remaining decisions

- Prove specs for normal returns and required panics within each admitted
  domain. For live fields prove that reads see current storage and that a
  successful write changes the designated field and preserves other storage.
  Run `make test`, including the axiom check. Use an independent soundness
  review before merging changes to caller or alias guards.
- Compare adjacent Go and Lean implementations with `run-diff` using ordinary
  scalar results, panic observations and post-write values visible to Go
  callers. Include equal-named types from different packages, aliases and
  distinct named scalars, nil interface versus typed nil pointer, zero `Value`,
  wrong kinds and indices, signed and unsigned narrow values, missing and empty
  tags, and exported and unexported fields. Check that evaluation happens once,
  including side effects and panic. Test a copied struct after a source write,
  two views of a live field, ordinary writes between reflected reads, a root
  pointer reassigned after selection, and a reflected write followed by an
  ordinary read. Assert that unsupported escapes and input origins are rejected.
  Use the existing metadata probes as regressions. [Probe suite](../internal/diff/testdata/reflectmeta/reflectmeta.go)
- Measure each slice of implementation with the unchanged pinned inventory
  and `go2lean needs -all` on the five modules above. Where possible, prove and
  compare a representative translated helper chain, beginning with metadata
  through direct calls and an envconfig-shaped scalar-field round trip. Record
  the count of sites that meet the implemented operand and receiver guards,
  functions that now translate, and the remaining reasons. Keep restricted or
  unclassified sites restricted, even if a new declaration has some supported
  calls. Update the status rows, subset, trust and README alongside the
  corresponding implementation. Counts can overlap across requirements, and
  the proposal claims zero newly supported calls.
- The first live helper test will show whether current ownership and heap
  summaries can carry a field path. Confirm available hooks for closed call
  specialization, interface boxing, alias checking and differential tests
  before relaxing any guards. Coordinate translator-core and `internal/diff`
  changes on the Claude claim. The phase can land for local or heap-backed
  roots while cross-package roots and retained handles remain restricted.

The decoder entry points still need a plan for unrestricted `any`,
`Value` and `Type` arguments. Common later blockers include pointer allocation,
embedded fields, slice and map mutations and iteration, `Implements`,
`AssignableTo`, custom unmarshaler and hook callbacks, and type construction.
`mapstructure.DecodeHookExec`, YAML's `prepare` and Pelletier TOML's
`unmarshalerOf` are useful tests for where the boundary falls. Revisit them
after the first stages have measured results. Until then, reject unsupported
observations at translation. A fixed opaque result or a made-up storage update
could let a proof assume correlations or frame properties that Go does not
guarantee. No havoc, arbitrary runtime panic, fake default or trusted wrapper
is part of the proposal.

## Alternatives

Extending metadata alone through local bindings and direct calls is a useful
first increment and can improve the signal from the inventory. It leaves the
scalar values and mutable fields required by the pinned code out of scope.
Modeling just a particular decoder API with generated field code could be
smaller for one schema and format. It would need its own behavior and coverage
evidence and would bypass the shared operations the pinned modules use.
An open-world reflection runtime would need Go type descriptors, interface
method sets, reference identity and aliasing for arbitrarily shaped inputs.
The current ownership, heap and dynamic-value models give a smaller starting
point for a subset that can be tested and proved in the normal translation
pipeline. Approve that subset first and reassess scope after the measured
field tests.
