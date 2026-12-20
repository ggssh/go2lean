# github.com/google/uuid v1.6.0

The headline theorems, written in [#255](https://github.com/kitproj/go2lean/issues/255) before the work started:

| Theorem | Status |
|---|---|
| `Parse` never panics | **Proved**: `Parse.correct` (and `ParseBytes.correct`) |
| `Parse(u.String()) == u` with no error | Not yet: `UUID.String` and `encodeHex` translate and are proved to keep the lengths (36 bytes); the contract that gives the bytes of `String`, and the one of `Parse`, are not written |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`Parse` never panics, on any string.** The contract also says that a nil error means one of the four lengths that `Parse` accepts:

  ```go
  //lean:ensures result1 == nil ==> (len(s) == 32 || len(s) == 36 || len(s) == 38 || len(s) == 45)
  func Parse(s string) (UUID, error)
  ```

  The proof covers every path: the four lengths, the `urn:uuid:` prefix (`strings.EqualFold`), the `{…}` form, the 32 hex digits, the dashes, and the 16 pairs at the offsets `0, 2, 4, …, 34`, with the 256-entry table `xvalues` behind `xtob`. It reaches two functions of the package, `Parse` and `xtob`; none is trusted.
- **`Validate` never panics, on any string**, with the same condition on a nil error.
- With no contract but the default one (the function does not panic): `xtob`, `IsInvalidLengthError`, `invalidLengthError.Error`, `Domain.String`, `Variant.String`, `Time.UnixTime` and `EnableRandPool`; `UUID.Domain`, `UUID.Version` and `UUID.Variant` with `//lean:requires len(uuid) == 16`, which every `UUID` satisfies (in the model an array is a slice, so its length is a fact to state). `Must` and `MustParse` panic by design: they have `//lean:may_panic`, and their proofs only say that they return a value when they do not panic.

`run-diff` makes 840 calls with no difference. Its random strings almost never have a length that `Parse` accepts, so `probes.txt` runs 13 more inputs through `refute`: valid UUIDs in each form, upper case, bad digits, a bad dash. 11 give the same result in Go and in Lean; 2 are not compared, because the model of the text of `fmt.Errorf` and `fmt.Sprintf` is a placeholder there (see `docs/trust.md`).

## The contracts

`contracts.patch` adds only comments. Besides the two contracts above:

- an invariant on each loop of `Parse` and `Validate` (the length of `s`, and of `uuid`), and the `//lean:decreases` that the `for` loop of `Validate` needs;
- `ParseBytes` has the contract of `Parse` (a nil error means one of the four lengths), an invariant on each loop and the `//lean:decreases 32 - i` of its `for` loop; its proof is `uuid_vcs` again. `UUID.UnmarshalText` and `NullUUID.UnmarshalText` follow from it, with `//lean:requires uuid != nil` and `nu != nil`;
- `//lean:requires len(uuid) == 16` on `Domain`, `Version`, `Variant`, `ID`, `Time` and `ClockSequence`;
- `//lean:may_panic` on `Must` and `MustParse`;
- `encodeHex` has `//lean:requires len(dst) >= 36 && len(uuid) == 16` and keeps the length of `dst`; `String` has `//lean:requires len(uuid) == 16` and `//lean:ensures len(result) == 36`; `UUIDs.Strings` requires that each UUID has 16 bytes (the model of an array is a slice).

`proofs.lean` has the proofs of `Parse` and `Validate` by hand: `go_verify` does not know the size of the array literals (`[16]int{0, 2, …}` and `UUID{}`), or that each offset of the literal is at most 34. Each of those is a lemma there, proved by `rfl` or `decide`. The two proofs take about a minute each.

## What is left

- **The round trip.** `encoding/hex.Encode` is modelled and `UUID.String` translates (`encodeHex` and `String` keep the lengths: `len(result) == 36`). What is left is a contract on `String` that gives its bytes (the hex digits of the 16 bytes with dashes at 8, 13, 18 and 23) and a contract on `Parse` that gives the bytes of the UUID it reads.
- **The rest of the package** (`go2lean needs -all`): 24 of its 71 functions translate (`io.ReadFull`, `crypto/rand.Reader` and `encoding/hex.Encode` are modelled; `encodeHex`, `String` and `UUIDs.Strings` are proved). The others need models of `crypto/md5`, `crypto/sha1`, `encoding/json`, `database/sql/driver`, `net.Interfaces` and `os.Getuid`; or they use a package variable that a function changes together with a mutex (#134), a `[6]byte` comparison, `f(g())` with a multi-value `g`, a method with a pointer receiver on a value, or recursion (`Scan`).
