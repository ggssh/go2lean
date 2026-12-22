# Tracked local reflection fields

The decoder reflection design supports immediate metadata and live scalar
fields for a closed local shape. The rules below keep the
lowering within Go's ordinary field semantics.

Use `reflect.ValueOf(&local).Elem().Field(i)` on a named package-scope struct
declared in the current package, with a compile-time index for a direct field. The matching
`reflect.Indirect(reflect.ValueOf(&local))` form selects the same root.
A statement can set a Boolean, integer or string field with the corresponding
setter. A complete assignment RHS or a single return value can read the field
with its matching getter. Named fields must have supported predeclared scalar
types. A narrow integer setter applies Go's normal truncation.

A short declaration can hold a live handle if every use reads or updates the
same field in the same function, the handle is never reassigned, and the root
binding remains visible. Two such handles refer to the same storage. A write
through either handle is visible to later ordinary reads and reflected reads.
Addressability and the private field restrictions are checked separately.
Closures, arbitrary pointer roots, retained handles outside the local region,
and concurrent packages are excluded.

Direct `NumField` calls and `Name`, `Tag` and `PkgPath` observations of a
constant field use the declaration already checked by Go. A direct `Type`
observation can also use a known scalar type when its exact Go type name
is in scope. An executable's private field path and inherited foreign private field
paths remain unsupported. An immediate `ValueOf` of a concrete pointer can
test nilness using the Go pointer representation. Validity of the immediate
`Elem` or `Indirect` of such a pointer is the same non-nil test. The rewrite never folds a
reflection operation inside an array `len` or `cap` operand, because folding
could suppress another operation that Go evaluates.

The package is type checked again after rewriting. A recheck failure leaves
the original Go source for the ordinary rejection checks. For example, an
address-only metadata observation that was the last use of a local can make
that local unused after rewriting. Unrestricted `reflect.Value` and
`reflect.Type` inputs, dynamically selected field indices, general
`StructField` descriptors, copied struct snapshots and field addresses remain
outside the admitted subset.
