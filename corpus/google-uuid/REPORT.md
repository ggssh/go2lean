# Draft: report to google/uuid

A draft for a maintainer of go2lean to post upstream (#255: a clean bill of health is reported too). Not filed. Before filing: check that the round trip is still open here, and update the list of theorems.

---

**Title:** No panics in `Parse` or `Validate` on any input: a machine-checked proof for v1.6.0

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/google/uuid` **v1.6.0** as part of a small corpus of popular modules, and found **no bug**. This issue is a report of what was proved, so that it is on record; there is nothing to fix, and you can close it.

**What is proved**, for every input, with the Lean kernel:

1. `Parse(s)` does not panic, for any string `s`, and when its error is `nil`, `len(s)` is 32, 36, 38 or 45.
2. `Validate(s)` does not panic, for any string `s`, with the same condition on a `nil` error.
3. `xtob`, `IsInvalidLengthError`, `invalidLengthError.Error`, `Domain.String`, `Variant.String`, `Time.UnixTime`, `EnableRandPool`, and `UUID.Domain`, `UUID.Version` and `UUID.Variant` do not panic.

"Does not panic" covers each index and slice expression (including the 256-entry `xvalues` table and the 16 offsets of the dashed form). Each proof also shows that each loop ends.

**How.** The contracts are comments, in a patch over v1.6.0; the code is not changed. The proofs and the patch are in [`corpus/google-uuid`](https://github.com/kitproj/go2lean/tree/main/corpus/google-uuid) of the go2lean repository, and `make corpus` checks them again. No function is assumed correct without a proof (no `//lean:trusted` contract). Besides the proofs, the Lean model and the Go code were run on the same inputs (560 random calls, and 11 chosen UUID strings in each form) with no difference.

**What the proofs do not cover:**

- The round trip `Parse(u.String()) == u` is not proved yet: it needs a model of `encoding/hex.Encode` in go2lean.
- `ParseBytes`, the generators (`New`, `NewRandom`, `NewV7` and the others), `NewMD5`/`NewSHA1`, the node and clock state, and the SQL and JSON methods are not covered: go2lean cannot translate them yet. `MustParse` and `Must` panic by design, so there is no such theorem for them.
- The proofs are about a Lean model of the Go code. They trust go2lean's translation, and its models of the standard library functions that `Parse` calls (`strings.EqualFold`, `errors.New`, `fmt.Errorf`); [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted. Floats and `recover` do not occur in this code.

This is a result about one version, v1.6.0, not a guarantee about the package or later versions.

Thank you for the package.
