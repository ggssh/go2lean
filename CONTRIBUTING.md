# Contributing

## Layout

| Path | What it is |
|---|---|
| `cmd/go2lean` | The command: `init`, `gen`, `check`, `lock`, `needs`, `run-diff`, `explore`, `refute` and `mutate` |
| `internal/translate` | The translator, and its golden tests in `testdata/` |
| `internal/diff` | The differential test (`run-diff`), and `refute` |
| `internal/mutate` | The mutants of a Go function, for `mutate` |
| `internal/translate/leanmatrix` | The test of the names that are Lean tokens (issue #364): a model with each token in each position must build in Lean. `lean/scripts/DumpTokens.lean` lists the tokens |
| `internal/golden` | The golden test harness for the translator |
| `examples/` | Go examples with `//lean:` contracts |
| `lean/Go2Lean/` | The Lean library: the `GoM` monad, Go integers and operations, slices, pointers, the `go_verify` tactic, and the concurrency model (`Conc.lean`) |
| `examples/<dir>/<pkg>_gen.lean` | The Lean model of each example, made by the translator |
| `examples/<dir>/<pkg>_proofs.lean` | The proofs of its contracts |
| `lakefile.toml`, `lean-toolchain` | The Lake project of this Go module, which builds the Lean files of the examples. It requires the library in `lean/` |
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three, or if a contract has no proof |
| `corpus/` | Popular Go modules at pinned versions, with contracts as patches and proofs ([corpus/README.md](corpus/README.md)). `make corpus` checks them; it is not a part of `make test` |
| `scripts/corpus.sh` | The runner of `make corpus` |
| `scripts/golean-corpus.sh`, `corpus/golean/pass.txt` | The runner of `make golean-corpus` (issue #301): the programs of [OathTech/golean](https://github.com/OathTech/golean) (Apache-2.0, fetched at a pinned commit, not copied), compared with `go run` by `run-diff`, and the list of those that agree. Slow; not a part of `make test` |
| `scripts/goose-semantics.sh`, `corpus/goose/pass.txt` | The runner of `make goose-semantics` (issue #302): the semantics tests of [goose-lang/goose](https://github.com/goose-lang/goose) (MIT, `testdata/examples/semantics`, fetched at a pinned commit, not copied), checked with `go test` and compared with `go run` by `run-diff`, and the list of the files that agree. Not a part of `make test` |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` (of the library in `lean/`, and of the examples at the root) and the axiom check. CI runs the same checks. A Go test checks that the models `examples/*/*_gen.lean` are up to date with the Go examples.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.

To check one example of this repository:

```sh
go run ./cmd/go2lean check ./examples/numbers
```

To translate a copy of a standard library package in `std/` into the library: `go run ./cmd/go2lean gen -lib ./std/utf8`.

