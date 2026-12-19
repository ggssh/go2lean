# go2lean and Rattle: a comparison

*December 2026. Sources: the go2lean repository, and the README, `rattle/README.md` and `rattle/docs/THREAT_MODEL.md` of [anthropics/rattle](https://github.com/anthropics/rattle). Rattle's guide, skills and AnTT documentation were not read, so claims about what Rattle lacks are only about those three documents.*

## Summary

go2lean and Rattle have the same aim: to prove code correct without the programmer leaving their language. They take opposite routes to it.

- **go2lean** takes Go code that already exists, translates it into Lean 4 models, and proves contracts written as `//lean:` comments. The file stays ordinary Go, and the Go toolchain builds it.
- **Rattle** is a new Rust-like language with its own compiler, its own proof assistant (AnTT, a cubical type theory, not Lean), and a verified x86 backend. Its proofs are about the compiler's MIR, and the backend proves that it preserves that meaning down to machine code.

Rattle is stronger in **depth**: its trust base is smaller, and its guarantees reach the machine code. go2lean is stronger in **reach**: it verifies real code you already have, and its tools turn a failed proof into a concrete bug. Both trust the step from source text to semantic model, and Rattle's own audit found that step to be where most bugs are.

## Side by side

| | go2lean | Rattle |
|---|---|---|
| Source | Plain Go; specs in `//lean:` comments | A Rust dialect; specs are AnTT terms in `requires`/`ensures` |
| Prover | Lean 4 | AnTT, its own proof assistant (it also checks a translation of nearly all of Mathlib) |
| What is proved about | A Lean model of each Go function | The MIR, which has fully defined semantics, and the generated machine code |
| Main trusted gap | The translator (Go to Lean) | The front end (source to MIR) |
| How that gap is checked | Golden tests that must build; `run-diff`, which runs Go and the Lean model on the same inputs; a test that `run-diff` finds a defect put in on purpose | Comparison with an independent compiler, fuzzing, and audits by AI agents, which found "dozens of bugs in the front end". The README says it "silently miscompiles some programs" |
| Compiler and runtime | The Go toolchain, trusted | A verified O3 backend; the x86 and Linux models are tested, not proved |
| What a proof guarantees | The contract holds, no panics, loops terminate; for `//lean:system` programs, no deadlock over all interleavings | No undefined behaviour for any input and thread schedule, and the contract; a program can still abort when the stack or heap runs out |
| Concurrency | Goroutines, channels, `WaitGroup`, `Mutex`; deadlock freedom over all interleavings | No undefined behaviour under any schedule; liveness is an open question |
| Counterexamples | `refute` proves that a contract is false for a concrete input, run in Go and in Lean | Not described |
| Escape hatch | `//lean:trusted` and library models, each listed by the axiom check | Foreign-function contracts become axioms ("one false axiom voids every guarantee") |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` | None of its own; proofs can't add axioms |
| Cost to start | `go get -tool`, elan, then `check` in minutes | Bazel, and a bootstrap of 4 to 6 hours on 12 cores with 32 GiB; x86-64 Linux with AVX2 only |
| Ecosystem | Any Go module; other modules are a gap ([#78](https://github.com/kitproj/go2lean/issues/78), [#146](https://github.com/kitproj/go2lean/issues/146)) | A monorepo driven by Bazel; no package registry |
| Status | In active development; MIT | "Research preview. Not maintained and not accepting contributions."; Apache-2.0; one public commit |

## What go2lean can learn from Rattle

1. **Check the translator against an independent semantics.** Rattle compared its front end with an independent compiler, and that is how it found its worst bugs. `run-diff` compares Go with the `Go2Lean` model that the translator also uses, so an error the two share stays hidden from the proofs. It is only caught when the compiled model differs from Go on an input that `run-diff` tries. A small reference semantics of Go, written apart from the `Go2Lean` library, would be a second, independent check. A start that covers only integers and slices would already help.
2. **Audit the translator with agents.** Rattle had AI agents "attack and audit nearly all of" its code. go2lean can do the same: ask an agent for a Go program where `check` passes but Go behaves differently, and turn each one it finds into a golden test and an issue. AGENTS.md already makes an unsound translation the highest priority, and this is a way to find them.
3. **List how a contract can mislead.** Rattle's threat model lists its known holes, for example that "`Some LIMIT` in a pattern binds a new variable and matches any `Some`". The section "Known limits of the model" in `docs/trust.md` lists where the model differs from Go. It doesn't list the ways that a contract that is proved can still say less than its author meant. Go has its own cases worth checking and, where real, writing down: a contract about a name that `:=` shadows, and a `requires` that is false for every input, which makes each `ensures` true.
4. **Ship agent skills, not only documents.** Rattle gives agents two skills in the Agent Skills format. The workflow in `docs/agents.md` and the index in `llms.txt` could become an installable skill too.
5. **Name the toolchain in the trust base.** Rattle lists each part of its trusted base. The table in `docs/trust.md` begins at the Lean kernel and doesn't say that the Go compiler and runtime are trusted to run the code as the model says. One more row would close that gap.
6. **Not this: no axioms.** Rattle allows no axioms of its own. go2lean uses `Classical.choose` in the model (`GoMap.order`, for the order of `range` over a map), so dropping `Classical.choice` isn't cheap. Lean's three standard axioms are a reasonable base, and the axiom check already holds it.

## What Rattle can learn from go2lean

1. **Adoption without a rewrite.** Rattle lists "incremental adoption from other ecosystems" as an open question. go2lean's answer: contracts are comments, the file stays valid source, and `//lean:trusted` lets one function be verified inside code that isn't.
2. **Refutation, not only failure.** When a contract is false, `go2lean refute` takes the input that breaks it, runs it in both worlds, and proves the contract false. A failed proof becomes a reproducible bug.
3. **Differential testing that users run.** `run-diff` is a command, and CI runs it on every example. Rattle's fuzzing of its backend against the MIR interpreter seems to be for its own tests, not a tool its users get.
4. **Deadlock freedom now.** Rattle proves no undefined behaviour under any schedule, and lists liveness as open. go2lean proves deadlock freedom over every interleaving of small `//lean:system` programs. A bounded search over interleavings is a practical first step.
5. **A short first loop.** A first `go2lean check` takes minutes. Rattle's takes a 4 to 6 hour bootstrap and Bazel. A prebuilt toolchain, or a mode that checks contracts without the verified backend, would let more people try it.
6. **Report progress honestly.** go2lean keeps a table of rough coverage for each area, with the open issues linked. Rattle says that "the language and standard library are incomplete" and points to the "What is missing" section of its guide. A table of estimates on the front page would help readers judge whether it fits their code.

## Next steps for go2lean

The three most concrete items from the first list:

- an independent reference semantics for a small part of Go, to compare with the translator;
- an agent audit routine that looks for unsound translations;
- a list in `docs/trust.md` of the ways a proved contract can mislead, and a row for the Go toolchain in its trust table.
