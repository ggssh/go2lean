# Using Go2Lean from another Lake project

You can prove facts about Go values and operations directly in Lean. This
example proves that reading the first byte of any nonempty Go string succeeds,
even if its bytes are invalid UTF-8. It needs Lean and Lake only.

## Pin the library

In a new directory, create `lean-toolchain` with this single line.

```text
leanprover/lean4:v4.36.0
```

Create `lakefile.toml` as follows. In an existing project, add just the
`[[require]]` block. The library lives under `lean/`. The root Lake project
builds the repository's examples.

```toml
name = "bytecheck"
defaultTargets = ["ByteCheck"]

[[require]]
name = "go2lean"
git = "https://github.com/kitproj/go2lean"
rev = "4dbee3148827d74e9255f74f78873253eb068136"
subDir = "lean"

[[lean_lib]]
name = "ByteCheck"
```

Save the following as `ByteCheck.lean`.

```lean
import Go2Lean.Str

open Go2Lean Std.WP

#eval (GoString.ofList [0xff, 0x41]).get 0
#eval (GoString.ofList [0xff, 0x41]).get 2

theorem first_byte (s : GoString) :
    ⦃ 0 < s.size ⦄ s.get 0 ⦃ fun b => b = s.at! 0 ⦄ := by
  simpa using GoString.get_spec s 0

#print axioms first_byte
```

Run `lake update` to fetch the dependency and `lake build` to check the
example. Commit `lake-manifest.json` with your project. The first evaluation
returns `Except.ok 255`. The second returns a panic because index 2 is past
the end. The proof uses the precondition of `GoString.get_spec` to rule out
that panic at index 0. The axiom report lists `propext`, `Classical.choice`
and `Quot.sound`.

## Choose a representation

All the names below are in `Go2Lean`. Use `import Go2Lean` for the library
or import individual modules, as the example does.

| Go value | Lean type and guarantees |
|---|---|
| `string` | [`GoString`](../lean/Go2Lean/Str.lean) stores immutable bytes. `size` counts bytes as a `Nat` below 2⁶³, and `len` returns the same count as a `GoInt`. Indexing returns a byte. Ranging decodes invalid UTF-8 as U+FFFD one byte at a time. |
| `[]T` | [`Slice α`](../lean/Go2Lean/Slice.lean) stores elements and a proof that the length is below 2⁶³. Updates return a new value. This type alone carries no shared backing array, capacity or nil flag. See the [ownership rules](subset.md) before reasoning about aliases. |
| Integers | [`GoInt` and `GoUint`](../lean/Go2Lean/Int.lean) are `Int64` and `UInt64`. Fixed widths use `Int8` through `Int64` and `UInt8` through `UInt64`. Arithmetic wraps at the type's width. Use `.toInt` or `.toNat` to state mathematical bounds. Use [`goDiv` and `goMod`](../lean/Go2Lean/Ops.lean) for Go's panic on a zero divisor. |
| `map[K]V` | [`GoMap K V`](../lean/Go2Lean/Map.lean) has unique keys and fewer than 2⁶³ entries. `get?` distinguishes absence from a stored zero. A nil map is empty and writing to it panics. Use `order_perm` to reason about iteration independently of entry order. |
| A computation returning `T` | [`GoM α`](../lean/Go2Lean/Monad.lean) is `Except GoError α`. A panic or exit stops the computation. An ordinary Go `error` is a return value, represented by `Option Err`. A successful triple like `first_byte` proves both the postcondition and absence of a panic or exit under its precondition. |

## Check what a proof covers

The kernel checks the Lean theorem. Applying it to Go also depends on the
translation and the fidelity of each operation. Read the operation's doc
comment and specification at your pinned revision. The [trust guide](trust.md)
lists model-specific limitations, and the [supported subset](subset.md)
describes the translator's boundaries.

| Status | How to use it |
|---|---|
| Exact | The model computes the Go result within its stated domain. Check preconditions such as index bounds or totality of a callback. |
| Havoc | The result can be any value consistent with the stated constraints. For example, a proof cannot predict the next external input from a previous one. |
| Assumption | The model makes a choice Go permits, such as an iteration order for a map. Check that your argument holds for every permitted choice. Inspect the axiom report for any additional trusted contracts. |
| Rejected | The translator declines this operation. Run `go tool go2lean needs -all ./...` in the Go project to locate unsupported uses. |

The [standard library inventory](../cmd/stdinventory/USAGE.md) lists registered
models and the scope of their fidelity assessments. `go2lean needs` lists the havoc and assumption models that the translated code reaches, and shows the status of a library call with no model (a helper with no dispatch yet, "not yet", is not a supported call). The axiom check lists the same rows that a proof reaches ([#304](https://github.com/kitproj/go2lean/issues/304); the registry is `internal/libstatus/status.tsv`). An unlabelled definition or a passing comparison test
alone gives no guarantee of exactness. In particular, a proof of a length
bound need not establish the contents of the result.

## Names and upgrades

Use the core types above, their named operations and their specification
theorems as the interface at your pin. Keep dependencies on implementation
details such as array fields, parser helpers, generated `Go2Lean.Gen.*`
declarations and tactic internals out of reusable proofs where possible.
There is no blanket guarantee that names or theorem statements stay
unchanged across revisions.

To upgrade, choose a release tag or commit, set `rev` and copy the
[`lean/lean-toolchain`](../lean/lean-toolchain) from that same revision.
Run `lake update go2lean`, rebuild and review the axiom reports. Lean's
experimental `Std.WP`, `vcgen` and loop syntax can change between toolchains.
If you also generate Lean from Go, use the library revision matching the
translator. A release build of `go2lean init` pins its release tag.
