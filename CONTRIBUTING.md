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
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three, or if a contract has no proof; lists the havoc and assumption models of `internal/libstatus/status.tsv` that the proofs reach |
| `corpus/` | Popular Go modules at pinned versions, with contracts as patches and proofs ([corpus/README.md](corpus/README.md)). `make corpus` checks them; it is not a part of `make test` |
| `scripts/corpus.sh` | The runner of `make corpus` |
| `scripts/needs-survey.sh` | The baseline of the needs loop: runs `go2lean needs -all ./...` on the 25 pinned survey modules of `cmd/stdinventory/USAGE.md` (the same download and preparation) and writes the raw output of each, `places.tsv` and `summary.tsv` (each gap: owner `translator` or `library`, places, modules affected; rank by modules, then places) and `failures.tsv`. A demand signal for the translator and the standard library models, not a proof about those modules. About 2 to 4 minutes (the first run downloads the modules). Not a part of `make test`; output goes to `needs-survey.out/` (ignored) |
| `scripts/golean-corpus.sh`, `corpus/golean/pass.txt`, `corpus/golean/unknown.txt` | The runner of `make golean-corpus` (issue #301): the programs of [OathTech/golean](https://github.com/OathTech/golean) (Apache-2.0, fetched at a pinned commit, not copied), compared with `go run` by `run-diff`, and the lists of those that agree (`pass.txt`) and of those that agree-unknown (`unknown.txt`: no call differs, but some results are of an opaque model, such as the text of `fmt.Errorf`, and run-diff did not compare them). A program that differs only in functions that the corpus itself declares nondeterministic (lane `membership`, feature `nondet` in `cases.tsv`, such as `maps/range-first-key`) is `nondeterministic`, not `differ`. Slow; not a part of `make test` |
| `scripts/goose-semantics.sh`, `corpus/goose/pass.txt` | The runner of `make goose-semantics` (issue #302): the semantics tests of [goose-lang/goose](https://github.com/goose-lang/goose) (MIT, `testdata/examples/semantics`, fetched at a pinned commit, not copied), checked with `go test` and compared with `go run` by `run-diff`, and the list of the files that agree. Not a part of `make test` |
| `corpus/golean/coverage.tsv`, `corpus/goose/coverage.tsv` | The per-model coverage baselines (issue #441): for each std model (`Std.sprintOther`), the calls of the corpus that reached it, that `run-diff` compared with Go, that reached an opaque value (unknown: not compared) and that differed, summed over all the programs. See "Per-model coverage" below |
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

### Per-model coverage

`run-diff -coverage-tsv f.tsv` writes, for each std model that the package reaches, the columns `model reached compared unknown differed` (`-coverage` prints the same). `reached = compared + unknown + differed`: a call that reached an opaque value is `unknown` and is never counted as compared, even if its result happens to equal Go's. The corpus runners write one file for each program, and add them with `go2lean coverage -write coverage.tsv f.tsv...` (that command also prints the table, and with `-baseline` compares).

`scripts/corpus-regress.sh`, in the nightly job, compares the sum with `coverage.tsv` beside `pass.txt` and fails if a model that compared calls in the baseline compares fewer now (it became opaque, or the programs that reach it are not translated any more, or no longer reach it), or if a model has a call that differs and the baseline has none. More compared calls only print `coverage improved`. Together with `pass.txt` (a listed program stays `agree`, so it has no unknown result) and `unknown.txt` (stays `agree` or `agree-unknown`, never `differ`), this keeps completeness and soundness visible. The counts are exact for the pinned commit, `-cases 40` and seed 1.

To accept a loss on purpose (a model made opaque because its Go behaviour is not modelled yet; say so in the PR and link the issue): run `scripts/golean-corpus.sh --update` or `scripts/goose-semantics.sh --update` and commit the new `coverage.tsv` in the same PR. To record a gain, do the same.

To check one example of this repository:

```sh
go run ./cmd/go2lean check ./examples/numbers
```

To translate a copy of a standard library package in `std/` into the library: `go run ./cmd/go2lean gen -lib ./std/utf8`.

