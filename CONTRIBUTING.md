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
| `scripts/golean-corpus.sh`, `corpus/golean/pass.txt`, `corpus/golean/unknown.txt` | The runner of `make golean-corpus` (issue #301): the programs of [OathTech/golean](https://github.com/OathTech/golean) (Apache-2.0, fetched at a pinned commit, not copied), compared with `go run` by `run-diff`, and the lists of those that agree (`pass.txt`) and of those that agree-unknown (`unknown.txt`: no call differs, but some results are of an opaque model, such as the text of `fmt.Errorf`, and run-diff did not compare them). A program that differs only in functions that the corpus itself declares nondeterministic (lane `membership`, feature `nondet` in `cases.tsv`, such as `maps/range-first-key`) is `nondeterministic`, not `differ`. Slow; not a part of `make test` |
| `scripts/goose-semantics.sh`, `corpus/goose/pass.txt` | The runner of `make goose-semantics` (issue #302): the semantics tests of [goose-lang/goose](https://github.com/goose-lang/goose) (MIT, `testdata/examples/semantics`, fetched at a pinned commit, not copied), checked with `go test` and compared with `go run` by `run-diff`, and the list of the files that agree. Not a part of `make test` |
| `.github/workflows/nightly-corpus.yml`, `scripts/corpus-regress.sh` | The nightly job (and `workflow_dispatch`, not on a pull request): `make golean-corpus`, `make goose-semantics` and `make corpus`, one job each. It fails if a program in `corpus/golean/pass.txt` or `corpus/goose/pass.txt` no longer agrees, and lists them |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` (of the library in `lean/`, and of the examples at the root) and the axiom check. CI runs the same checks. A Go test checks that the models `examples/*/*_gen.lean` are up to date with the Go examples.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.

### The nightly corpus job

`.github/workflows/nightly-corpus.yml` runs every night (03:17 UTC) and on request (Actions, "Nightly corpus", Run workflow; or `gh api -X POST repos/kitproj/go2lean/actions/workflows/nightly-corpus.yml/dispatches -f ref=main`). It has three jobs: `golean-corpus` (about 12 minutes of translation, with the cold Lake build on top), `goose-semantics` and `google-uuid` (`make corpus`). They use the same Go and elan setup as `ci.yml`, with the pinned commits of the scripts, and have explicit timeouts. A suite fails if its script fails, and the first two also fail if a program listed in `corpus/golean/pass.txt` or `corpus/goose/pass.txt` is not `agree` any more: `scripts/corpus-regress.sh` prints each one with its status and detail, and the job keeps `results.tsv` as an artifact. To run the same check locally: `GOOSE_OUT=/tmp/g make goose-semantics && scripts/corpus-regress.sh goose corpus/goose/pass.txt /tmp/g/results.tsv`.

The statuses are `agree`, `agree-unknown`, `differ` and `not translated`. A program with results that the model does not know is never counted as `agree`: `pass.txt` is what the model gets right (completeness), `unknown.txt` must not turn into `differ` or `not translated`, and a `differ` is the unsound translation (soundness). A regression is a candidate unsound translation or a lost model: file an issue (step 1 of PLAN.md if the translation is unsound). When a change makes more programs agree, run the runner with `--update` and commit the new `pass.txt` in the same PR. Programs that agree and are not listed are only reported.

To check one example of this repository:

```sh
go run ./cmd/go2lean check ./examples/numbers
```

To translate a copy of a standard library package in `std/` into the library: `go run ./cmd/go2lean gen -lib ./std/utf8`.

