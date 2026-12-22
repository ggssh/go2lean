# Stateful library models

This audit tracks [#60](https://github.com/kitproj/go2lean/issues/60) and [#139](https://github.com/kitproj/go2lean/issues/139).
A model in Lean can be used by a translated Go program only once the translator recognizes the call.
See [the Go subset](subset.md) for the supported calls and [the trust assumptions](trust.md) for the limits of their proofs.

## Helpers for pflag and logging

These helpers are ready for translator integration. The inventory counts a
call once its dispatch is implemented.

- [NetIP](../lean/Go2Lean/NetIP.lean), [NetIPText](../lean/Go2Lean/NetIPText.lean)
  and [NetCIDR](../lean/Go2Lean/NetCIDR.lean) cover IPv4, IPv6, masks and
  network prefixes (#608). A successful `ParseIP` returns 16 bytes.
  `To4` can share storage with the original address. Use the result read-only
  or transfer ownership. Restrict nil checks to results whose empty slice
  can only be nil. The model cannot distinguish identities of separately
  allocated network pointers or parse errors.
- [CsvRead](../lean/Go2Lean/CsvRead.lean) and [CsvWrite](../lean/Go2Lean/CsvWrite.lean)
  cover the default CSV settings in pflag's `readAsCSV` and `writeAsCSV`
  (#609). Read the first record from known bytes and inspect the fields,
  nil error and EOF. Malformed records can return completed fields.
  Write one record to a new, exclusively owned buffer, flush and then
  observe its bytes. A caller that removes the final newline can use
  `Csv.trim_record`. Embedded CRLF is normalized on read, so callers
  cannot assume a byte-for-byte round trip.
- [LogInputs](../lean/Go2Lean/LogInputs.lean) offers `Result` variants of
  the package and logger print, fatal and panic methods (#606). Each call
  takes a fresh input. A writer can panic or exit before a fatal call exits
  with code 1 or a panic call raises the formatted message. Ordinary write
  errors are ignored. A proof must exclude observable mutations by the
  writer or formatting callbacks.

## What a call can change

| Area | What the model records | Limits and remaining work |
|---|---|---|
| `bytes.Buffer` and `strings.Builder` | [State.lean](../lean/Go2Lean/State.lean) returns the updated value with the results of each write. Buffer reads consume bytes. | A view from `Bytes` cannot be used where an alias would observe a write. Buffer capacity and `ReadFrom` remain open. |
| Time and duration | [Time.lean](../lean/Go2Lean/Time.lean) models instants and duration arithmetic. The clock reads a fresh input. | Zone and monotonic-clock details are restricted. |
| Floating point | [Float.lean](../lean/Go2Lean/Float.lean) models both widths and selected math operations. | A proof cannot rely on the compiled stand-in for an opaque operation. |
| Readers and writers | [Os.lean](../lean/Go2Lean/Os.lean) models `Read`, `io.ReadFull` and `io.ReadAll` of an opaque reader as `GoIO` outcomes (`readerReadResult`, `readerReadFullResult`, `ioReadAllResult`), which can panic or exit and give a fresh count, error and buffer ([#623](https://github.com/kitproj/go2lean/pull/623)). `Read` can overwrite all the bytes as scratch space. | An opaque sink has no observable identity. Counts and errors of writes, formatting and copies are tracked separately in [#455](https://github.com/kitproj/go2lean/issues/455). |
| Files and errors | [Errors.lean](../lean/Go2Lean/Errors.lean) keeps the identity of the common `io/fs` sentinels and their `os` aliases. | [NotExist.lean](../lean/Go2Lean/NotExist.lean) tests the sentinel or one recognized OS wrapper. Directory reads remain open. File metadata and process calls are tracked in [#249](https://github.com/kitproj/go2lean/issues/249). |
| Buffered input | [Bufio.lean](../lean/Go2Lean/Bufio.lean) models direct split operations. | [Scanner.lean](../lean/Go2Lean/Scanner.lean) covers immutable known bytes with default ScanLines. Custom buffers and split functions, token aliases and general readers are excluded. |
| Flags | [FlagSet.lean](../lean/Go2Lean/FlagSet.lean) handles read-only flag sets. [FlagMutation.lean](../lean/Go2Lean/FlagMutation.lean) handles local registration and parsing. [LogInputs.lean](../lean/Go2Lean/LogInputs.lean) adds the package-level count. | The translator checks ownership and accepts `FlagSet.Var` when the destination and callbacks behave like a built-in string flag. General `flag.Value` callbacks, `flag.Var` and custom usage handlers remain open. |
| Synchronization | `sync.Once.Do` records whether the callback has run. | `OnceFunc`, `OnceValue` and mutex misuse across calls need separate work. |

## Logger and flag inputs

[LogInputs.lean](../lean/Go2Lean/LogInputs.lean) supplies the Lean side of `Flags`, `Prefix` and `Writer` on a non-nil logger and on the standard logger, plus `flag.NFlag` with a non-nil `flag.CommandLine`.
Each operation consumes one tick of `World` under the input model of [#138](https://github.com/kitproj/go2lean/issues/138). This lets a setter, another alias or another goroutine change the result between calls.
A proof cannot infer that a getter returns the value just set.

- `Flags` sign-extends the signed 32-bit word used by Go 1.24.11. The prefix can be any Go string.
- `Writer` gives an opaque output sink. The translator must reject uses that depend on its identity, nil status, dynamic type or aliasing with readable state.
- `flag.NFlag` counts explicitly set names. Repeating a flag contributes one name. Positional arguments and unset defaults do not contribute.

[The regression test](../internal/diff/loginputs_test.go) checks the sequence of seven input ticks, observed flag words at the 32-bit boundaries and a repeated command-line flag with two positional arguments. It supplies observed values directly to the model, independently of Go translator dispatch.

## Library helpers and their assumptions

The helpers below do not by themselves make a Go program translate. The inventory
counts a mapping only once the translator dispatches the relevant call. The
conditions on inputs and observable state are part of the model.

| File in `lean/Go2Lean` | Scope and prerequisites |
|---|---|
| [Os.lean](../lean/Go2Lean/Os.lean) | For opaque readers, `readerReadResult`, `readerReadFullResult` and `ioReadAllResult` allow panic or exit. Empty `ReadFull` skips the reader. Direct `Read` still calls it. Dispatch is pending (#595). |
| [Heap.lean](../lean/Go2Lean/Heap.lean) | `Heap.liftPackage` projects a callee's state and writes it back on return. All views share one world. The translator generates a single slot for each reachable store or global across import paths for direct sequential calls with value arguments and results (#598). |
| [WriterResults.lean](../lean/Go2Lean/WriterResults.lean) | Opaque writer, formatting and copy results use fresh inputs. Calls may stop, return a partial count or report an error. The translator uses this model for opaque writes, copy, `Fprintf`, `Fprint` and `Fprintln` (#589). A concrete buffer or reader needs its own state transitions. |
| [Json.lean](../lean/Go2Lean/Json.lean) | Marshal a plain string with default HTML escaping, or unmarshal into a non-nil, uniquely owned string. Observe only whether the error is nil. Structs and custom codecs need separate dispatch. |
| [FlagMutation.lean](../lean/Go2Lean/FlagMutation.lean) | On a fresh `ContinueOnError` set, `Std.flagMutIntVar`, `flagMutBoolVar` and `flagMutStringVar` return the immediate default assignment and the updated `FlagSet`. Use distinct local destinations without intervening writes. After every `flagMutParse`, including failures, write back each value with `flagMutInt`, `flagMutBool` or `flagMutString`. Only nil and `flag.ErrHelp` tests are supported. Diagnostics must finish normally and be unobservable. Dispatch is pending in #475. |
| [UrlValues.lean](../lean/Go2Lean/UrlValues.lean) | Query parsing, ordered values and encoding under Go 1.24.11 rules. Mutations require exclusive access to the map and nested slices. |
| [FilepathAbs.lean](../lean/Go2Lean/FilepathAbs.lean) | On Unix an absolute path is cleaned directly. Relative paths use one working-directory input, including possible failure. |
| [RegexpFunc.lean](../lean/Go2Lean/RegexpFunc.lean) | Callback replacement requires a total function with no observable side effects and inherits the regexp syntax and matcher limits. |

In [EveryOther](../examples/scanners/scanners.go), each iteration calls
`Scan` twice. The first success consumes input and the second call cannot
increase it. A retry after EOF fails again. A retry after a new
`ErrTooLong` can return the retained prefix (`Scanner.retry_iff`).

For [MarkRuns](../examples/regexps/callback.go), `Re.callbackBytes_length`
bounds the result by `n + (n + 1) * m` bytes for an input of `n` bytes and
at most `m` bytes per replacement. The extra position allows an empty match
at the end. The bound must fit in a signed 64-bit integer.

The URL port also implements `(*URL).ResolveReference` and `(*URL).JoinPath`.
For a successful parse, `urlParse_spec` bounds the escaped path by three
times the input length. For a literal, `Url.joinPathSize_le` accounts for
both `RawPath` and `Path`. The [Join and JoinLiteral proofs](../examples/urls/urls_proofs.lean)
combine these bounds with the lengths of the elements to prove the size
is below `2^63`.

The package function `url.JoinPath` has different malformed-escape behavior
across Go versions. The method model does not establish support for that call.

## JSON text methods

[JsonText.lean](../lean/Go2Lean/JsonText.lean) composes the string codec with
a translated text method. For UUID the value passed to the JSON library
must select the text method, with no higher-priority JSON method. A
non-nil receiver is read-only for marshal. Unmarshal writes back the
exclusively owned scalar, array or struct even when its callback returns
an error. JSON null skips that callback and leaves such a value unchanged.
The callback cannot modify or retain the input bytes. Proofs can observe
whether the error is nil. Dispatch is tracked in #449 and #475.

## Whole units in go-humanize

[DecimalUnits.lean](../lean/Go2Lean/DecimalUnits.lean) proves that the first
floating-point parse of a formatted uint64 succeeds, and that reading the
same digits as a uint64 recovers the exact integer. A rounded float never
enters the integer multiplication. [WholeUnits.lean](../lean/Go2Lean/WholeUnits.lean)
proves the high and low words of the generated `bits.Mul64`.

[BigInt.lean](../lean/Go2Lean/BigInt.lean) models the integer operations
used in the package's separate large-number helpers (#615). Read the
operands before replacing the owned destination. The remainder destination
of `DivMod` must be separate. Division by zero panics and `Int64` requires
a representable value. The library also supplies `SetInt64`, `Add`, `Sub`,
`String` and plain `%d` for future dispatch. Both decimal conversions take
an optional receiver. A nil pointer prints `<nil>`. Append literal suffixes
such as `" B"` with `GoString.concat`. These lemmas cover arithmetic steps. A proof of
the full `ParseBytes` function also needs its translated loop and unit table.

## Owned standard hashes

[HashState.lean](../lean/Go2Lean/HashState.lean) describes the API used by
`google/uuid` for name-based identifiers. It records the algorithm and bytes
written since the last reset. `Sum` preserves that state and appends an opaque
digest to its destination. The size is known. The proofs establish no property
of the digest contents.

The intended callers own a non-nil standard MD5 or SHA-1 instance. They cannot
observe spare capacity or alias a destination across writes. The model excludes
custom implementations, BoringCrypto and FIPS-only execution. Translating these
interface calls requires [#449](https://github.com/kitproj/go2lean/issues/449).
