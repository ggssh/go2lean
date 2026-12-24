# Using go2lean with an agent

This guide is for a coding agent, or a person, who adds contracts and proofs to Go code. `go2lean init`, `go2lean help` and a failing `go2lean check` all link to it. If you are new to go2lean, start with [the tutorial](tutorial.md). The contract language is in [contracts.md](contracts.md).

## The workflow

1. **Set up once.** Run `go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest`, then `go tool go2lean init`.
2. **Choose what to verify.** Pick small functions where a bug is costly: parsing, validation, authorization checks, arithmetic on sizes and offsets, state machines. Don't start with the whole program.
3. **Check what go2lean can translate.** Run `go tool go2lean needs ./...` (see below) before you write proofs.
4. **Write the contract from the intent, not from the code.** Base it on the doc comment, the documentation or the tests. A contract copied from the code proves nothing. Start with `//lean:requires` and `//lean:ensures`. Add a `//lean:invariant` and a `//lean:decreases` to each `for` loop, and a `//lean:decreases` to the doc comment of each function that calls itself.
5. **Run `go tool go2lean check ./...`.** The default proof often succeeds with no change.
6. **When a proof fails, find out why** (see below). The contract can be wrong, the code can be wrong, or the proof can need help.
7. **When you think the code is wrong, prove it** with `go2lean refute` (see below), and report the input.
8. **When the proofs pass, test the contracts** with `go2lean mutate` (see below), and strengthen the ones that say too little.
9. **Stop when the checklist at the end is done.**

## Before you write proofs

Before you start, and after you add contracts, run `go tool go2lean needs ./...`. It lists all the library calls with no model and the unsupported constructs in the code that the contracts reach, at one time. It also looks inside a construct that go2lean rejects as a whole (a goroutine, a `select`, a `switch` in a `//lean:system` program, a label, a deferred function literal), so the calls in its body are in the list too. Plan the trusted functions (see below) from this list before you write proofs. It also lists the library models that the translated code uses and that are not exact (a *havoc*: the value is unknown, or an *assumption*: one behaviour that Go permits, or a bound), and a call with no model shows its status: "not yet" means the library has a helper that no translation uses, so the call is not supported. After `check`, the axiom check lists the same models that your proofs reach: a proof holds under them.

## When a proof fails

1. Read the build output. `check` names the Go function and the line in the proof file. The Lean error above it shows the condition that `go_verify` could not prove: the hypotheses, and the goal under `⊢`.
2. Decide what is wrong. If the condition is false, the contract or the code is wrong: correct the one that does not agree with the intent. If the condition is true but needs a fact about the earlier iterations, add a `//lean:invariant`. If the condition is true and follows from the hypotheses, write the proof by hand.
3. To write a proof by hand, change `go_verify [F]` in the proof file to `vcgen [F]` and `all_goals go_auto`. Then add a `case vcN => …` for each condition that stays. The build output gives the name `vcN`. See steps 3 and 4 of [docs/tutorial.md](docs/tutorial.md).
4. Never use `sorry` to make a failure go away. The axiom check rejects it.

## When go2lean cannot translate the code

1. Read the error. It gives the Go position and the reason, and the steps that follow. For example:

   ```
   port.go:12:9: strings.Replace has no model in go2lean v0.5.0
       Upgrade go2lean: go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest. If it is still missing, add a 👍 to its issue: https://github.com/kitproj/go2lean/issues/41
   ```

   Do the steps: a newer version can have the model. A 👍 on the issue, or a new issue, tells the project which models to add next.
2. Look for the construct in [docs/subset.md](docs/subset.md). It shows what is supported, and the rules for shared memory.
3. Do not change working production code only to make it translate.
4. Put the code that go2lean cannot translate in a small function, and give it `//lean:trusted` and a contract. A trusted contract is an axiom: go2lean does not prove it. The axiom check lists each trusted contract, so a person can review it.

## When a contract is false

If a proof fails and you suspect a bug, find an input that breaks the contract. Run it with `refute`:

```sh
$ go tool go2lean refute ./mathx.Clamp 0 5 1
Clamp(0, 5, 1)
  Lean: 5
  Go:   5
  The contract of Clamp is false for this input: Lean proved Clamp.refuted : ¬ Clamp.spec, by decide.
```

- The arguments are Go literals, one for each parameter, with the receiver first. A string needs shell quotes: `'"abc"'`.
- `refute` runs the input in Go and in the Lean model, and then proves that the contract fails. The result is a reproducible finding, not a guess.
- A parameter that is a pointer to a `//lean:heap` type is `nil`, `&T{...}`, or a node that you named with `-cell`, so that two pointers can be one node: `go tool go2lean refute -cell 'c=&Counter{N: 5}' ./pkg.Add2 c c`. `run-diff` makes such heaps itself, with aliases, nil pointers and shared tails (no cycles).
- If `refute` says the input "is not a counterexample", the contract holds for that input. Try another input, or look again at the proof.
- If it says "Cannot decide", the call reaches a model whose value Lean doesn't know, such as a `//lean:trusted` function or `time.ParseDuration`.
- Decide what the input means. Either the code has a bug (fix the code, or report it), or the contract is too strong (fix the contract). Don't weaken a contract only so that it proves: the contract states the intent.
- `-keep` writes the theorem to a file that you can attach to a bug report.

## When the proof passes: is the contract strong enough?

A proof shows that the code meets its contract. It doesn't show that the contract says enough. `//lean:ensures true` proves for almost any code. So after `check` passes, run `mutate`:

```sh
$ go tool go2lean mutate ./numbers
numbers: 3 functions with a proved contract, 18 mutants: 12 killed, 5 survived, 1 probably equivalent
  numbers/numbers.go:25: the contract of IsPrime still proves when:
    numbers/numbers.go:27:7: `n < 2` becomes `n <= 2`
    numbers/numbers.go:33:3: `if n%i == 0 { return false }` is deleted
    numbers/numbers.go:33:6: `if n%i == 0` becomes `if !(n%i == 0)`
    numbers/numbers.go:33:10: `n%i == 0` becomes `n%i != 0`
    numbers/numbers.go:37:9: `return true` becomes `return false`
```

- `mutate` makes mutants of each function with a proved contract. A mutant is a copy with one small change: `<` for `<=`, `+` for `-`, an index one more, an `if` condition negated, a statement deleted, or a result that is the zero value. It runs your proofs on the model of each mutant. It doesn't change your files.
- A mutant that fails its proof is **killed**. That is the good result: the contract tells the mutant from your code.
- A mutant that still proves **survived**. The contract holds for code that does something else, so it doesn't say what your code does. Read the change, then add the `//lean:ensures` line that the mutant breaks. In the example, the contract of `IsPrime` doesn't say when the result is true.
- A survivor that gives the same results as your code in Go, on the inputs of `run-diff`, is **probably equivalent**. `mutate` counts it and doesn't list it (`-v` does). The inputs are random, so look at the list when the count is high: a real survivor can hide there.
- Some survivors are fine. A contract that only promises "no panic" lets every mutant that doesn't panic survive. Keep such a contract only when it is the intent. Then add `//lean:weak` with the reason to the function, as `//lean:weak only the absence of a panic matters`. `mutate` stops testing that contract, and a reviewer sees that it is weak on purpose. Don't use it to hide a survivor that you could kill with one more `//lean:ensures` line.
- Each mutant costs one run of the proofs of the package. Use `-run '^IsPrime$'` for one function and `-max` for fewer mutants. The default is 10 mutants for each function. A proof that runs out of time counts as killed.
- `mutate` exits with 1 when a mutant survived, and `-json` prints each mutant with its status.
- It skips `//lean:trusted` functions and `//lean:system` programs.

Strengthen the contract from the intent, as in step 4. Don't copy the code into the contract to kill a mutant.

## The contract lock

`check` fails when the code breaks its contract, and also when a contract differs from `contracts.lock`. The lock is next to `go.mod`, and a person makes it with `go tool go2lean lock ./...` and commits it. It holds, for each function with a contract, its signature and the text of each `//lean:requires`, `ensures`, `always`, `may_panic`, `trusted` and `weak` line, and the hash of the body of each `//lean:trusted` function. `//lean:invariant` and `//lean:decreases` are not locked.

`check` lists each difference with its Go position:

- a `requires` or `ensures` line that is changed, added or removed: `check` accepts it if the new contract is at least as strong as the locked one (see below), and otherwise the build fails;
- a function or contract that is gone, a changed signature, a changed `//lean:always` line, or a function that is now `//lean:trusted`, `//lean:may_panic` or `//lean:weak`: the build fails;
- a changed body of a `//lean:trusted` function: the build fails, because its proofs rest on it;
- a contract on a function that had none, or on a new function: a note, and the build passes.

A new contract is at least as strong as the locked one when `old.requires → new.requires` and `old.requires ∧ new.ensures → old.ensures`. Then code that meets the new contract meets the old one, so nothing that a caller relied on breaks. `check` puts the old lines back in the package as it is now, translates both, states the two implications in Lean about the parameters and the result (not the body), and tries `omega`, `simp_all` and `grind`. So these pass without a new lock: a weaker `requires`, a new `ensures` line, an `ensures` line that implies the old one, a rewording, and `//lean:may_panic` removed. These fail: a stronger `requires`, a deleted or weaker `ensures`, a different contract, `//lean:may_panic` or `//lean:trusted` added. `check` says which implication it could not prove, and prints the Lean statement.

The check can reject a stronger contract by mistake. It never accepts a weaker one: when it cannot compare two contracts, they count as weaker. It compares only a function whose parameters and results are basic types, slices, arrays and maps, with no type parameters, pointers or inputs (not a method, nor a named type: such a type can change while its name stays), and whose contracts name only parameters, results and quantified variables (not a constant, a `//lean:def` function or an imported package: its value can change). Any other function needs a new lock from a person, as before. `//lean:invariant` and `//lean:decreases` are ignored. A `//lean:trusted` function is locked as it is: any change needs a new lock.

If the tactics fail on an implication that is true, you can prove it by hand. Put the theorem that `check` prints (`F.lock_requires` or `F.lock_ensures`) in `<pkg>_proofs.lean`. `check` uses it, and rejects it if it has `sorry` or an axiom other than the three standard ones. This is a proof that the contract is stronger, so it is not a re-lock: a person need not approve it, but a reviewer will see the proof. The lock keeps the old contract. A later change is compared with it, not with the contract in the code.

**Never re-lock your own change.** If `check` fails on the lock, the contract is what you changed. Put the contract back, and fix the code or the proof. If the contract really is wrong, stop and tell a person what you want to change and why: they run `go2lean lock` and commit the file. Do not run `go2lean lock`, edit `contracts.lock` or use `-no-lock` to make `check` pass; `-no-lock` is for a person's local work, and CI should not use it. A CODEOWNERS rule makes a person approve each change to the file:

```
contracts.lock @your-team
```

(and turn on "Require review from Code Owners" for the protected branch). Without a lock file, `check` says so and passes. `go2lean lock` with some packages keeps the entries of the others.

## Choosing trusted boundaries

`//lean:trusted` turns a function's contract into an axiom: go2lean does not translate or prove the body. Use it only:

- for code that go2lean can't translate yet, such as I/O, a library with no model, or a construct that `needs` lists;
- around the smallest function that holds such code, so the logic around it is still proved;
- with a contract that is obviously true of the body, such as a range of results or the absence of a panic. Don't use it for the behaviour you most want to prove.

Each trusted contract shows up in the axiom check. Say which ones there are when you report the work, because a person must accept each of them.

## When the work is done

The work is done when all of these are true:

- `go tool go2lean check ./...` exits with status 0.
- The axiom check prints `checked N theorems, 0 with sorry or other axioms` and `checked N contracts, 0 without a proof`. If it prints `the proofs trust these contracts (//lean:trusted)`, each item in the list is a contract that a person must accept.
- `go tool go2lean mutate` lists no survivor that you can't explain. Report the ones you keep, with the reason.
- The generated Lean is up to date. CI can run `go tool go2lean gen ./...` and then `git diff --exit-code`.

`lake build` alone is not sufficient: it passes when a proof has `sorry`.
