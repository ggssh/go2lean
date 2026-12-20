# Moving URL and regexp models to Go source

## URL escaping

`std/url` uses the table and output switch from
[Go 1.27.4 net/url](https://github.com/golang/go/blob/go1.27.4/src/net/url/url.go#L184-L249).
`escapeByte` returns one byte or a three-byte percent escape. `escapeString`
concatenates these strings in input order. This keeps arbitrary bytes intact
and makes the scratch array unnecessary. Concatenation can take quadratic
time, so the copy is for verification on small inputs.

The Lean kernel checks `escapeByte_eq` for all 256 byte values in both
modes against `Url.escape [c]`. The loop proof bounds the output between
one and three bytes per input byte for inputs up to floor((2^63−1)/3)
bytes. `escapeString_eq` also proves equality of the complete
byte sequence under that bound. The loop invariant identifies the
accumulator with the escape of the consumed prefix. The corollaries
`escapeString_query_eq` and `escapeString_pathSegment_eq` relate the
generated loop to `Std.urlQueryEscape` and `Std.urlPathEscape`. Calls from
user programs still use those wrappers in `lean/Go2Lean/Url.lean`.

Run `go test ./std/url` to check the generated source and compare the Go
copy with `url.PathEscape` and `url.QueryEscape` on every single byte,
invalid UTF-8, mixed strings, and lengths around Go's 64-byte buffer.
The decoder test compares every two-byte suffix of a percent triplet with
`url.PathUnescape`. Regenerate with `go run ./cmd/go2lean gen -lib ./std/url`.

## Remaining URL dependencies

To reproduce the source checks, put Go 1.27.4's `encoding_table.go` in a
temporary Go module with a `package url` file and the lines indicated below
from [url.go](https://github.com/golang/go/blob/go1.27.4/src/net/url/url.go).
Run `go run ./cmd/go2lean needs -all <module-directory>` from this repository.

- For escaping, include lines 56, 78–82 and 184–249. The translator rejects
  `t = buf[:required]` in a function writing a slice and the string-to-slice
  copy `copy(t, s)`. The copy in this repository omits both optimizations.
- For unescaping, import `strconv` and `strings` and include lines 56–183.
  The two loops need termination measures. All four error returns use
  `EscapeError` or `InvalidHostError`, named string types. The translator
  accepts local struct errors here, so these returns need support for
  named string errors (#40). The proof will also need to carry the first
  pass's validation of percent triplets into the second pass.
- For parsing, `parseHost` calls `netip.ParseAddr` at line 599 and consults
  the `internal/godebug` setting `urlstrictcolons` at line 621. A module
  outside the Go tree cannot import that internal package. A source copy
  needs an explicit configuration input or a documented fixed setting.
  Query handling also needs `Values`, a map of slices (line 892), and the
  query parameter limit (line 958).

## Regexp

The [Go 1.24.11 matcher](https://github.com/golang/go/blob/go1.24.11/src/regexp/exec.go#L14-L45)
stores pointers to threads in its queues. Each thread has an instruction
pointer and a mutable slice of capture positions. `machine.step` advances
threads between queues and `machine.add` recursively follows instructions,
temporarily modifying captures and restoring them. A translation needs
shared identities and a frame for which captures and queues change (#90).
It must also account for the visited entries that terminate the recursion.

The matcher dispatches to one-pass execution, backtracking or the main
machine in `doExecute`. Each uses pooled state (`onePassPool`,
`bitStatePool`, `matchPool`). A source copy could replace the pools with
fresh workspaces after proving that reuse preserves results. Translating
only the main machine would still require a proof that it agrees with the
other paths and a translation of the program emitted by `regexp/syntax`.
