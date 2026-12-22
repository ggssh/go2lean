# go2lean

`go2lean` puts proofs around your Go code, so that a coding agent can change it without breaking what you specified.

You write the specification as `//lean:` comments next to the code you already have. The file stays ordinary Go. `go2lean` translates each function into Lean 4, and Lean checks a proof of its contract for every input. Run `go2lean check` in CI, and a change that breaks a contract fails the build.

## Why use it

Agents write code faster than anyone can review it, and tests only check the inputs someone thought of. A proof covers all of them. Put contracts on the code where a bug is costly and the inputs are hard to enumerate: parsers, validators, authorization checks, schedulers, concurrency. Then let the agent work.

- **Works on the Go you have.** You don't rewrite anything in a proof language or a special dialect of Go. Slices, maps, loops, interfaces, closures, generics and errors translate as they are, and so does much of the standard library. `go2lean needs ./...` lists what doesn't yet.
- **Contracts are Go expressions.** `check` tries a proof for each contract, and it often succeeds with no Lean written at all. When it doesn't, [docs/agents.md](docs/agents.md) gives the agent the workflow.
- **No panics, no infinite loops.** Unless a function is marked `//lean:may_panic`, its proof also shows that it never divides by zero, indexes out of range, dereferences nil or fails a type assertion. It also shows that every loop terminates.
- **Concurrency.** For `//lean:system` programs, go2lean proves deadlock freedom, the absence of data races, your `//lean:always` invariants (and optionally termination) over *every* interleaving of goroutines, channels, `select`s, `WaitGroup`s, mutexes and shared variables.
- **Counterexamples.** When a contract is false, `go2lean refute` takes the input that breaks it, runs it in Go and in Lean, and proves that the contract fails. The agent gets a reproducible bug to fix, not a vague proof failure.
- **Weak contracts show up.** An agent can write a contract that says too little, and it proves as easily as a good one. `go2lean mutate` changes the code in small ways and lists the changes that the contract doesn't catch.
- **Honest about trust.** An axiom check lists every assumption a proof rests on: each `//lean:trusted` function and each library model. `sorry` is rejected, so an agent can't skip a proof.

go2lean has found real bugs in [Kit](https://github.com/kitproj/kit) this way.

## Use it as a guardrail

Add `go tool go2lean check ./...` to CI, with [elan](https://github.com/leanprover/elan) installed. `check` fails when any proof fails, so a pull request whose code breaks a contract can't merge.

`check` also fails when the contracts differ from `contracts.lock`, so an agent can't get a proof through by changing the contract. Run `go tool go2lean lock ./...` once and commit `contracts.lock`. It holds the text of each `//lean:requires`, `ensures`, `always`, `may_panic`, `trusted` and `weak` line, and the body of each `//lean:trusted` function. `check` then lists each change with its Go position. It lets through a change to the `requires` and `ensures` lines when the new contract is at least as strong as the locked one, which Lean proves (a weaker precondition, or more promises, or an equivalent rewording), and fails on any other change: a weaker or different contract, a removed contract or function, a function that becomes `//lean:trusted` or `//lean:may_panic`, a changed signature, or a changed trusted body. A new contract is reported and doesn't fail the build. `//lean:invariant` and `//lean:decreases` are not locked: they help the proof, and the proof is still checked.

A person accepts a change by running `go2lean lock` again and committing the file. Add a CODEOWNERS rule, `contracts.lock @your-team`, and require code owner review, so that an agent can't accept its own change. See [docs/agents.md](docs/agents.md#the-contract-lock). `check -no-lock` turns the comparison off for local work.

## Example

```go
// Isqrt returns the integer square root of n.
//
//lean:requires n >= 0
//lean:ensures  result >= 0 && result*result <= n && n < (result+1)*(result+1)
func Isqrt(n int) int {
	r := 0
	//lean:invariant 0 <= r && r*r <= n
	//lean:decreases n - r
	for r+1 <= n/(r+1) {
		r++
	}
	return r
}
```

```sh
go tool go2lean check ./...
```

This proves that the result is correct and that nothing overflows. It also proves that there is no division by zero and that the loop terminates. You don't write a proof by hand.

## Install

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
go tool go2lean init        # make a Lake project next to go.mod
go tool go2lean check ./...
```

You need [elan](https://github.com/leanprover/elan) for Lean. Binaries for Linux and macOS are on the [releases](https://github.com/kitproj/go2lean/releases) page. A go2lean binary can't read code for a newer minor version of Go than the one it was built with. `go tool go2lean` always uses your module's Go, so it avoids this.

## Commands

```sh
go2lean check ./...                          # translate, then build and check the proofs
go2lean needs ./...                          # list library calls with no model and unsupported constructs
go2lean refute ./mypkg.F 0 '"a"' '[]int{1}'  # prove that F's contract is false for this input
go2lean mutate ./mypkg                       # change the code, and list the changes the contracts miss
go2lean run-diff ./mypkg                     # run Go and the Lean model on the same inputs
go2lean explore ./mypkg                      # search concurrent programs for a deadlock, a panic, a data race or a false //lean:always
go2lean gen ./mypkg                          # translate only; add a proof stub per new function
```

## What it supports, and what is left

The bars are rough estimates of how much everyday Go code in each area go2lean handles today. Code it can't translate yet can go behind a `//lean:trusted` contract. `go2lean needs ./...` lists what your own code uses, and [docs/subset.md](docs/subset.md) has the details.

| Area | Progress | Supported | Still to do |
|---|---|---|---|
| Core language | `█████████░` 90% | integers, booleans, strings, structs, arrays, slices, maps, `if`/`switch`/`for`/`range`, methods, named types, generics, interfaces, `any` with type switches, `defer`, `panic`, recursion with `//lean:decreases` | recursion through a function value or an interface method, of generic functions, and in functions that read an input, use the heap or change package state ([#745](https://github.com/kitproj/go2lean/issues/745)); `s == nil` for a slice, a nil channel, and more types in `any` ([#135](https://github.com/kitproj/go2lean/issues/135)); a map with an interface key (`map[any]V`) is an error ([#340](https://github.com/kitproj/go2lean/issues/340)); a struct with a blank field (`_ int`) is an error ([#341](https://github.com/kitproj/go2lean/issues/341)); `slices.Equal`, `Contains`, `Index`, `Compact` and `maps.Equal` on elements with a pointer or an interface, and `slices.Clone`, `Concat`, `Repeat`, `Collect` and `maps.Clone` on elements with a slice, map, pointer or interface, are errors (the model has no pointer identity and copies deeply: [#517](https://github.com/kitproj/go2lean/issues/517), [#519](https://github.com/kitproj/go2lean/issues/519)); slice capacity: a slice expression past the length, up to the capacity, is an error in a `//lean:may_panic` function and in a function that it uses, and a panic in the model elsewhere ([#400](https://github.com/kitproj/go2lean/issues/400), [#407](https://github.com/kitproj/go2lean/issues/407); to return as Go does: [#412](https://github.com/kitproj/go2lean/issues/412)) |
| Errors | `█████████░` 90% | `error` values, `fmt.Errorf` with `%w` (a malformed `%w` is rejected), `errors.Is`/`As`/`Join`/`Unwrap`, local struct and named string error types | the rest of [#40](https://github.com/kitproj/go2lean/issues/40) |
| Functions as values | `████████░░` 80% | closures, function values in structs, slices, arrays and maps, method values, `f == nil` and `f != nil` (nil is `none`, and a call of it panics), `sort`/`slices` functions that take a function (with `MaxFunc`, `MinFunc`, `IsSortedFunc`, `EqualFunc`, `CompareFunc`, `CompactFunc`, `BinarySearchFunc`, `sort.SliceIsSorted`, `sort.Find`, `sort.Reverse`, `sort.IntSlice`, `sort.StringSlice`, `sort.IsSorted`, `maps.EqualFunc` and `maps.DeleteFunc`), and `range` over `slices.All`, `slices.Values`, `maps.All`, `maps.Keys`, `maps.Values` and `strings.SplitSeq`, `SplitAfterSeq`, `FieldsSeq`, `FieldsFuncSeq` | the rest of [#45](https://github.com/kitproj/go2lean/issues/45); a sort with a less or cmp function (or a use of a function that sorts with one) is an error in a `//lean:may_panic` function, because the model calls the function on each pair of elements ([#668](https://github.com/kitproj/go2lean/issues/668)); `iter.Seq` as a type and an iterator that you write (#68), `slices.Backward`, `slices.Chunk`, `strings.Lines` |
| Pointers and shared state | `██████░░░░` 60% | pointers with one owner (lists, trees), returning a full slice of an owned array and copying into one behind an owned pointer, heap for `//lean:heap` types with frames and `old()`, package variables that change (including an `io.Reader` assigned from `crypto/rand.Reader` or a reader variable, with `//lean:may_panic` on functions that read it), direct sequential calls that carry state across packages of the same module and pass only values ([#598](https://github.com/kitproj/go2lean/issues/598)), `run-diff` and `refute` with pointer inputs (aliases, nil, shared tails, owned slices of pointers; no cycles) | pointer keys outside the heap, heap in closures and goroutines, heap types from other packages, inputs with a cycle, an array or a map of pointers, or a slice that nodes share; direct access to another package’s variables, reference-bearing arguments or results in cross-package heap calls, an array of a package written through `a[:]`, `copy`, and a mutex ([#489](https://github.com/kitproj/go2lean/issues/489), [#134](https://github.com/kitproj/go2lean/issues/134)) ([#90](https://github.com/kitproj/go2lean/issues/90), [#134](https://github.com/kitproj/go2lean/issues/134)) |
| Concurrency | `████████░░` 85% | goroutines, `go func() { … }()`, channels, `select`, calls of functions and methods, `WaitGroup`, `Mutex`, `RWMutex`, `sync.Once`; shared memory: pointers to integers, structs with locks, variables that a function literal changes, `sync/atomic`; values: strings, structs, arrays, slices and maps, with one owner each; deadlock freedom, no data race, termination and `//lean:always` invariants (with `forall`) over all interleavings; `panic` as an assertion | `context`, `time.After`, `range` over a map and string operations in a concurrent program, more states (a few thousand today), and liveness with fairness ([plan](docs/design/tla.md)); `sync.Map` across goroutines ([#148](https://github.com/kitproj/go2lean/issues/148)) |
| Standard library | `██████░░░░` [63.36%](cmd/stdinventory/USAGE.md) | common `strings` and `bytes` operations including Unicode 17 casing and simple folding, `strconv` (with `Unquote`, `UnquoteChar`, `CanBackquote`, `QuotedPrefix`, and an exact `Quote` and the other quote functions), `fmt` (including a plain `%d` of a named integer in `Sprintf` and the exact text of `fmt.Sprintf("%v", err)` and `"key %q: %v"` for an ordinary error), `bufio.ScanBytes`, `bufio.ScanLines`, `bufio.ScanRunes`, `bufio.ScanWords`, the default `bufio.Scanner` of a new `strings.NewReader` or `bytes.NewReader` (`Scan`, `Text`, `Bytes`, `Err`), `os.IsNotExist` of `nil`, sentinels and errors that the model makes, `sort`, `slices` ([value equality and sharing restrictions](docs/trust.md), with `Max`, `Min`, `IsSorted`, `BinarySearch`, `Compare`, `Compact`, `Concat`, `Repeat`, `Replace`, `Grow`, `Clip` and direct range loops over `slices.Backward`), `maps` (with `Equal`, `EqualFunc` and `DeleteFunc`), `slices.Collect`, `Sorted`, `SortedFunc` and `SortedStableFunc` of `maps.Keys`, `maps.Values` and `slices.Values`, `cmp` (with `Less`), `unicode` (with `IsPunct`, `IsSymbol`, `IsControl`, `IsGraphic`, `IsMark`, `IsTitle` and `ToTitle`), `utf8`, `unicode/utf16.DecodeRune`, `math/bits`, `math/big.Int` through an owned `*big.Int` (`big.NewInt`, and `Set`, `SetInt64`, `Abs`, `Add`, `Sub`, `Mul`, `Div`, `DivMod`, `Sign`, `Cmp`, `IsInt64`, `Int64` and `String`, and `%d` of a `*big.Int` in `fmt.Sprintf`, with the restrictions of [docs/subset.md](docs/subset.md)), `path`, `path/filepath` (pure functions, [bounded joins](docs/subset.md) only, and `Abs`), the `encoding/binary` byte orders, `encoding/hex`, `database/sql/driver.Value` with the supported dynamic types of `any`, `time`, `os`, `io.ReadFull` (also into a part of a named array, including reads from the `crypto/rand.Reader` input), `net.Interfaces` as an input with read-only fields, `flag` (including read-only `FlagSet` methods and `Lookup` metadata, and registration and `Parse` of a local `ContinueOnError` set, including `Var` with an owned named string and identity callbacks), `log`, `regexp`, `net/url` functions, `html.EscapeString`, `http.CanonicalHeaderKey`, `strings` and `bytes` rune searches (`IndexRune`, `IndexAny`, `LastIndexAny`), `CutPrefix` and `CutSuffix`, `SplitAfter` and `SplitAfterN`, `strconv.AppendInt`, `AppendUint` and `AppendBool`, the `bytes` versions of `Cut`, `SplitN`, `Replace`, `ToValidUTF8`, `Map` and the `…Func` searches and trims, `bytes.Buffer` reads with `UnreadByte` and `UnreadRune`, and `Buffer.Grow` as an input with a fresh tick per call ([#482](https://github.com/kitproj/go2lean/issues/482)), `strings.Reader` and `bytes.Reader` with `UnreadByte`, `UnreadRune`, `Seek`, `ReadAt`, `WriteTo` and `Reset`, hexadecimal regexp escapes, and `Regexp.SubexpNames`, `Regexp.SubexpIndex`, `Regexp.Match`, `Regexp.FindIndex`, `Regexp.FindSubmatchIndex`, `Regexp.FindAllStringSubmatch`, all four `Regexp.FindAll…Index` methods, POSIX ASCII character classes, read-only byte `Regexp.Find`, `FindAll`, `FindSubmatch` and `FindAllSubmatch`, `Regexp.Longest` on a local variable, `Regexp.Split`, `Regexp.ReplaceAll`, `Regexp.ReplaceAllLiteral`, `Regexp.ReplaceAllStringFunc`, `URL.ResolveReference`, `URL.JoinPath` and `URL.Redacted`; read-only `net.IP`, `net.IPMask` and `*net.IPNet` (`net.ParseIP`, `ParseCIDR`, `IPv4Mask`, `IP.String`, `IP.To4`, `IPMask.String`, `IPNet.String`: no literals, writes, conversions or pointers, [#608](https://github.com/kitproj/go2lean/issues/608)); the first `Read` of a `csv.Reader` on a new `strings.Reader` (the error only against nil and `io.EOF`) and `csv.Writer` `Write` and `Flush` on a local `bytes.Buffer` ([#609](https://github.com/kitproj/go2lean/issues/609)); `url.ParseQuery`, `URL.Query` and `url.Values` through `Get`, `Has`, `Encode`, `Set`, `Add` and `Del` (no index, range, `delete`, element literal or pointer: [#475](https://github.com/kitproj/go2lean/issues/475)); `json.Marshal` of a plain `string`, `map[string]string` or a value with a [supported local `MarshalText` method](docs/subset.md#json-text-marshaling), and `json.Unmarshal` into a local `string` or a fresh local `map[string]string` or `[]string` ([restrictions](docs/subset.md), [#475](https://github.com/kitproj/go2lean/issues/475)); the counts and errors of writes to an opaque writer (`Write`, `WriteString`, `io.WriteString`, `io.Copy`, `fmt.Fprint`, `fmt.Fprintln`, `fmt.Fprintf`, which can panic, also when the results are dropped) `log` and `Logger` output (`Print*`, `Fatal*`, `Panic*`, with writer panics), `Logger.Writer`, `log.Writer`, and `Logger.Flags`, `Logger.Prefix`, `log.Flags`, `log.Prefix` and `flag.NFlag`; `time.Duration.String`, Unix milliseconds and microseconds, `t.UTC().String()`; `float64` operations and selected `math` functions, including the trigonometric and hyperbolic functions, `Cbrt`, `Hypot`, `Signbit`, `Copysign`, `Frexp`, `Ldexp`, `Modf`, `Nextafter`, `Remainder`, `FMA`, `Pow10`, `RoundToEven`, `Erf`, `Gamma`, the Bessel functions, and the rest of `math`, and the IEEE bit patterns of non-NaN `float64` and `float32` values; read-only `reflect` type metadata and copied Boolean, integer and string payloads (`ValueOf` and `TypeOf` of an operand of a predeclared type, an unnamed pointer, slice, array or map of them, or a concrete pointer to a package-scope non-generic named struct or interface of a library package, including known empty-interface boxes, direct calls to private metadata helpers and closed `TypeOf` of named structs and composites with static interface components, and [tracked local struct fields](docs/reflect-fields.md), `Value.IsValid`, `Kind`, `Type`, `Type.Kind`, `Elem`, `Key`, `Len`, `Name`, `String`, `PkgPath`, `Kind.String`, and `==` of `Type`s: [docs/subset.md](docs/subset.md), [#620](https://github.com/kitproj/go2lean/issues/620), [#688](https://github.com/kitproj/go2lean/issues/688)); `reflect.StructTag.Get` and `Lookup` on tag strings | more models ([#139](https://github.com/kitproj/go2lean/issues/139), [#60](https://github.com/kitproj/go2lean/issues/60)); the rest of `regexp` and `net/url` ([#148](https://github.com/kitproj/go2lean/issues/148)); the rest of `math/big`; `io.Reader`/`io.Writer`; the rest of `reflect`: payloads, struct fields, other defined type shapes, and a `Type` or `Value` supplied by a caller |
| Multi-package programs | `████░░░░░░` 45% | calls between packages of the same module; `gen`, `check` and `refute` of one package translate the packages that it imports; a use of a type or a function that the other package leaves out of its model is an error with the reason; the sentinels of another package (`errors.Is(err, a.ErrX)`, `err == a.ErrX`), and its other constant package-level variables in the model (a proof that needs their values is by hand); a package-level variable that another package of the module writes is not a constant of the model ([#721](https://github.com/kitproj/go2lean/issues/721)), and `gen` names the exported variables that a model takes as constants | the methods of a struct with one field that does not translate ([#146](https://github.com/kitproj/go2lean/issues/146)); `go_verify` that unfolds the constant variables of another package; a variable bound to a function that changes state ([#781](https://github.com/kitproj/go2lean/issues/781)); an error variable of another package whose value is another sentinel, which rejects its whole package ([#784](https://github.com/kitproj/go2lean/issues/784)); third-party modules, with models shared by their owners ([#78](https://github.com/kitproj/go2lean/issues/78)) |
| Tooling | `████████░░` 80% | `init -migrate` (moves the proofs of the `lean/` layout of v0.4.0 and earlier), `check`, `needs`, `refute`, `mutate`, `run-diff`, `explore`, the axiom check (it lists the havoc and assumption models that the proofs reach), `needs` (it lists the same for the translated code, and the status of a library call with no model), `lock` and `contracts.lock` (a changed contract fails `check`, unless Lean proves it at least as strong), and the Unicode version of the models (17.0.0, Go 1.27.4): `check` and `run-diff` say when a result depends on it and the `go` command has another ([docs/trust.md](docs/trust.md)) | the stronger-contract check for methods, named types, pointers, inputs, generics and `//lean:always` ([#300](https://github.com/kitproj/go2lean/issues/300) closes the common case, [#352](https://github.com/kitproj/go2lean/issues/352) is the rest; those still need a new lock); `mutate` for `//lean:system` programs, and the weak contracts it finds in the examples ([#186](https://github.com/kitproj/go2lean/issues/186)); library cases of opaque models in `run-diff` ([#318](https://github.com/kitproj/go2lean/issues/318), [#761](https://github.com/kitproj/go2lean/issues/761), a rest of [#660](https://github.com/kitproj/go2lean/issues/660)), kernel limits in `check` ([#149](https://github.com/kitproj/go2lean/issues/149)) |

To be good enough for most services and CLIs, the main gaps are shared pointers, packages of other modules, and `io` streams.

The [standard library inventory](cmd/stdinventory/USAGE.md) counts direct call sites with a registered mapping. In 25 survey modules, 4,979 of 6,133 calls target such a declaration. The bar excludes 1,079 restricted `reflect` calls and 14 restricted `flag.FlagSet.Var` calls, leaving 3,886 calls (63.36%). The bar includes two restricted `hash.Hash.Write` calls. The scan misses most other unsupported argument shapes, so the bar is an upper bound. The [stateful library audit](docs/stateful-models.md) lists the restrictions. The other bars remain estimates.

## Documentation

- [Tutorial](docs/tutorial.md): verify your first functions, step by step.
- [Contracts](docs/contracts.md): the `//lean:` comments and the expression language.
- [Using the Lean library](docs/library.md) in another Lake project.
- [Supported Go](docs/subset.md): what translates, and the rules for shared memory.
- [Trust](docs/trust.md): what a proof means, and what you must trust.
- [Using go2lean with an agent](docs/agents.md): the workflow for adding contracts and fixing proofs. `init`, `help` and a failing `check` link to it.
- [llms.txt](llms.txt): an index of these docs for coding agents, in the llms.txt format.
- [Contributing](CONTRIBUTING.md): the repository layout, and how to build and test.
- [The corpus](corpus/README.md): proofs on popular Go modules at pinned versions (so far `google/uuid`: `Parse` never panics).
- [PLAN.md](PLAN.md): the design and the roadmap.

## Licence

MIT. See [LICENSE](LICENSE).
