# github.com/google/uuid v1.6.0

The headline theorems, written in [#255](https://github.com/kitproj/go2lean/issues/255) before the work started:

| Theorem | Status |
|---|---|
| `Parse` never panics | **Proved**: `Parse.correct` (and `ParseBytes.correct`) |
| `Parse(u.String()) == u` with no error | **Proved** by `parse_string` for every 16-byte UUID |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`Parse` never panics, on any string.** The contract also says that a nil error means one of the four lengths that `Parse` accepts:

  ```go
  //lean:ensures result1 == nil ==> (len(s) == 32 || len(s) == 36 || len(s) == 38 || len(s) == 45)
  func Parse(s string) (UUID, error)
  ```

  The proof covers every path: the four lengths, the `urn:uuid:` prefix (`strings.EqualFold`), the `{…}` form, the 32 hex digits, the dashes, and the 16 pairs at the offsets `0, 2, 4, …, 34`, with the 256-entry table `xvalues` behind `xtob`. It reaches two functions of the package, `Parse` and `xtob`; none is trusted.
- **Formatting and parsing round-trip for every UUID.** The theorem
  `parse_string` composes the generated Go functions directly. It assumes
  only the size of a Go UUID (16 bytes). The proof reduces the writes of
  `encodeHex` on symbolic bytes, checks the generated `xtob` lookup for
  all 256 byte values and follows the parser through its 16 iterations.
  The result is the original UUID with a nil error.
- **`Validate` never panics, on any string**, with the same condition on a nil error.
- **`UUID.Value` returns the canonical UUID string and a nil error.**
  The theorem is `value_canonical`. The contract `NullUUID.Value.correct`
  gives a nil SQL value exactly when `Valid` is false and a nil error in
  both cases.
- With no contract but the default one (the function does not panic): `xtob`, `IsInvalidLengthError`, `invalidLengthError.Error`, `Domain.String`, `Variant.String`, `Time.UnixTime` and `EnableRandPool`; `UUID.Domain`, `UUID.Version` and `UUID.Variant` with `//lean:requires len(uuid) == 16`, which every `UUID` satisfies (in the model an array is a slice, so its length is a fact to state). `Must` and `MustParse` panic by design: they have `//lean:may_panic`, and their proofs only say that they return a value when they do not panic.

`run-diff` made 1,080 calls on Go 1.24.11. Go and Lean agreed on all 892
comparable results. Another 188 calls reached an unknown reader or
formatting result. Its random strings rarely have a length that `Parse`
accepts. The 13 inputs in `probes.txt` exercise the accepted forms,
upper case, bad digits and a bad dash through `refute`.

## The contracts

`contracts.patch` adds only comments. Besides the two contracts above:

- an invariant on each loop of `Parse` and `Validate` (the length of `s`, and of `uuid`), and the `//lean:decreases` that the `for` loop of `Validate` needs;
- `ParseBytes` has the contract of `Parse` (a nil error means one of the four lengths), an invariant on each loop and the `//lean:decreases 32 - i` of its `for` loop; its proof is `uuid_vcs` again. `UUID.UnmarshalText` and `NullUUID.UnmarshalText` follow from it, with `//lean:requires uuid != nil` and `nu != nil`;
- `//lean:requires len(uuid) == 16` on `Domain`, `Version`, `Variant`, `ID`, `Time` and `ClockSequence`;
- `//lean:may_panic` on `Must`, `MustParse` and `NewRandomFromReader`. The supplied reader can panic (#593). It is outside the round-trip proof.
- `encodeHex` has `//lean:requires len(dst) >= 36 && len(uuid) == 16` and keeps the length of `dst`; `String` has `//lean:requires len(uuid) == 16` and `//lean:ensures len(result) == 36`; `UUIDs.Strings` requires that each UUID has 16 bytes (the model of an array is a slice).
- The two `Value` methods require a 16-byte UUID and return a nil error.
  `UUID.Value` returns a string. `NullUUID.Value` returns a non-nil value
  exactly when `Valid` is true.

`proofs.lean` has the proofs of `Parse` and `Validate` by hand: `go_verify` does not know the size of the array literals (`[16]int{0, 2, …}` and `UUID{}`), or that each offset of the literal is at most 34. Each of those is a lemma there, proved by `rfl` or `decide`. The two proofs take about a minute each.

## What is left

Generation covers 30 of 71 functions, including `UUID.Value` and
`NullUUID.Value`. Both use the empty interface model for `database/sql/driver.Value`.
Seven library mappings remain in `needs -all`:

- `crypto/md5.New`, `crypto/sha1.New`, `hash.Hash`, `hash.Hash.Reset` and
  `hash.Hash.Sum`. A model of owned standard hashes exists. The Go call
  path needs dispatch and state propagation through `NewHash`, whose
  public interface parameter can also hold a custom implementation.
- `encoding/json.Marshal` and `encoding/json.Unmarshal`. The calls in
  `NullUUID` need JSON text method dispatch. The marshal callback returns
  the slice of a local array, and the invalid `NullUUID` branch returns
  the package's `jsonNull` slice. Unmarshal writes through `&nu.UUID`
  and returns its error to the caller. The literal `null` clears the
  receiver. With surrounding JSON whitespace it takes the JSON library path,
  which keeps `UUID` and sets `Valid` to true.

Other functions need support for mutable package variables with mutexes,
array comparison and recursion.

The standard library models cover reads from `crypto/rand.Reader` and
`net.Interfaces()`. `NewRandom` still depends on the mutable `rander` and
pool state. `getHardwareInterface` needs the mutable `interfaces` cache
and a comparison of that slice with `nil`.
