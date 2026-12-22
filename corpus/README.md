# The corpus: proofs on popular Go modules

Item 4 of [#255](https://github.com/kitproj/go2lean/issues/255), which is after the MVP (the "After MVP (GA)" section, the release that adds common third-party libraries): a fixed list of popular Go modules, each at a pinned version, each with headline theorems that were chosen before the work on the module started. `make corpus` runs them all.

## Run it

```sh
make corpus                                   # all modules
./scripts/corpus.sh corpus/google-uuid        # one module (build lean/ first)
CORPUS_WORK=/tmp/corpus make corpus           # keep the scratch modules
```

For each module, `scripts/corpus.sh`:

1. fetches the module at its pinned version (`go mod download`) and copies it to a scratch directory;
2. checks that `contracts.patch` adds or removes only Go comment lines in `.go` files, and applies it, so the code of the library does not change;
3. makes the Lake project (`go2lean init`, with the library in `lean/` of this checkout) and puts `proofs.lean` in place as `<pkg>_proofs.lean`;
4. runs `go2lean check` (translation, the build, the axiom check), `run-diff`, `needs -all`, and `refute` on each input of `probes.txt`, whose Go and Lean results must be the same;
5. prints a summary: the theorems and contracts checked, the `//lean:trusted` list, the differences that `run-diff` found, the probes, the `needs -all` counts, and the share of the functions that `gen` translates (item 3 of #255).

The exit status is 1 if a module fails: a proof, the axiom check, a difference in `run-diff` or in a probe, or a patch that changes code.

## A module

| File | What it is |
|---|---|
| `module.txt` | `path@version` |
| `contracts.patch` | The `//lean:` contracts, as a patch over the pinned version: comment lines only |
| `proofs.lean` | The proof file, with the proofs written by hand. (Not named `*_proofs.lean`, so that the axiom check of this repository does not take it as a proof of an example.) |
| `probes.txt` | Inputs for `refute`, one call on each line, for the paths that the random inputs of `run-diff` do not reach |
| `README.md` | The headline theorems, what is proved, the blockers |
| `REPORT.md` | The draft of the upstream report: the bugs found, or a clean bill of health. A maintainer files it; agents do not |

The rules are those of #255: the library's code is not changed; `//lean:trusted` is allowed but listed, and it holds at most 10% of the functions that a theorem reaches; a bug is not a reason to drop a theorem.

## Status

| Module | Version | Headline theorems | Status |
|---|---|---|---|
| [`google/uuid`](google-uuid/README.md) | v1.6.0 | `Parse` never panics: **proved**. `Parse(u.String()) == u`: **proved** with nil error | both proved |
| `Masterminds/semver` | | `Compare` is a total order; `NewVersion` never panics | not started |
| `hashicorp/go-version` | | the same order properties | not started |
| `dustin/go-humanize` | | `ParseBytes` never panics; it round-trips on whole units | not started |
| `spf13/pflag` | | parsing never panics; the last value of a flag wins | not started |
| `tidwall/gjson` | | `Valid` never panics; `Get` on valid JSON stays in bounds | not started |

Limits of the script: one package at the root of the module; the comment check reads the lines of the patch, so a `//` line inside a raw string literal would pass it (none of the patches has one). The nightly corpus workflow runs this check.
