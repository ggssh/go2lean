# Design: doing the job of TLA+

Status: proposed. Steps 1 to 4 are started (`PLAN.md` 8.68, 8.69, 8.71 and 8.75): invariants, `select`, calls, shared memory, the data race check and values are done. The other steps are not agreed yet.

## 1. The problem

Alex uses two tools today: TLA+ for the design of a concurrent system, and go2lean for the Go code. He wants one. go2lean cannot replace TLA+ yet, and this plan says what to build so that it can for most of his specs.

`//lean:system` programs already have the core of a model checker. The translator makes a state machine (`lean/Go2Lean/Conc.lean`), compiled code finds every reachable state, and the Lean kernel checks the result. Five things are missing:

| # | TLA+ has | go2lean has |
|---|---|---|
| G1 | Invariants that you write (`[]P`) | Only "no deadlock, no panic" |
| G2 | Nondeterminism: a choice of the next action, an environment that fails | Only the choice of the schedule. No `select` |
| G3 | State that the processes share | Goroutines share channels, `WaitGroup` and `Mutex` only |
| G4 | Liveness with fairness for systems that run forever (`P ~> Q`, `WF`, `SF`) | Liveness only for programs that end |
| G5 | TLC checks millions of states. Sets, sequences and records as values | Hundreds of states. Integers and booleans |

Section 5 of `PLAN.md` planned G1, G3 and G4 from the start. M6 and M7 left them out (sections 8.7 and 8.8).

## 2. The proposal in short

Write the spec in Go. A node is a goroutine, the network is a channel, and a lost message or a crash is a branch of a `select`. A `//lean:system` function starts the nodes and the environment, as a TLA+ `Init` does. Properties are `//lean:` comments on that function.

This gives something that TLA+ does not have. The harness can start the real `worker` function, so the proof is about the code that ships. A TLA+ spec is a second copy of the design, and nothing checks that the Go code follows it.

Keep the design of M6 and M7 for every step: one instruction language, one interpreter, a certificate that untrusted code computes, and one soundness theorem for each kind of property. No step adds an axiom.

## 3. The steps

Each step has an exit test, as the milestones in `PLAN.md` do. The order puts the cheap steps first, and each step is useful without the ones after it.

### Step 1: invariants (G1). Small. Done

- `//lean:always <expr>` on the `//lean:system` function. The expression uses the variables of that function, `len(ch)` and `cap(ch)`.
- A `panic` call in a goroutine is an instruction that sets `panicked`. So `if !ok { panic("…") }` is an assertion at one point of the code, and `S.safe` covers it with no new theorem.
- Lean: `Conc.Always sys P` says that `P` holds in each reachable state. `checkCert` takes a predicate and tests it on each entry. `cert_always` is the soundness theorem, and it is `cert_safe` with one more conjunct.
- `go2lean explore` prints the steps to a state that breaks the invariant, with the Go positions, as it does for a deadlock.
- Limit until step 3: the workers cannot write the variables of the system function, so an invariant can only talk about channels and the main goroutine.

Exit test: a bounded buffer with a producer and a consumer. `//lean:always len(buf) <= 2` is proved. With the capacity changed to 3, `explore` prints the trace.

As built: `examples/pipeline` has the conditions `got + len(in) + len(out) <= 3` and `0 <= got && got <= 3`, and a `panic` that checks the order. `internal/explore/testdata/pipelinebad` has a false condition and `unordered` a panic that a schedule reaches.

### Step 2: `select`, calls and choice (G2). Medium. `select` and calls done

- `select` with send cases, receive cases and `default`. One instruction, `Instr.select`, holds the cases. Each ready case is a successor, so `select` is also the way to write a choice: `select { case <-drop: … case out <- m: … }`.
- Calls of functions of the package in a system program. `Proc` gets a stack of frames in place of one `fid`, `pc` and `locals`. Recursion needs a depth limit, and going past it is an error state.
- `ctx.Done()` of a `context.WithCancel` is a channel that `cancel()` closes. `time.After` is a channel that can be ready at any time. These two cover most `select` statements in real Go.
- `sync.RWMutex` and `sync.Once`, which the sequential model already has.
- Local-step fusion (PLAN 8.7) stays valid, because a `select` is a visible step.

Exit test: a worker pool with cancellation. The harness cancels at a point that `select` chooses, and `S.safe` proves that no schedule and no cancellation point deadlocks.

As built: `examples/cancel`, with a `done` channel in place of a `context`. `select` and calls with results are done, and a function that calls itself is an error in place of a depth limit. Concurrent `sync.RWMutex` has a checked example in `examples/rwmutex` (#711). Left: `ctx.Done()` and `cancel()` (#358) and timers (#710).

### Step 3: shared memory and data races (G3). Medium to large. Done

- A variable of the system function that a goroutine reaches (through a pointer argument or a closure) is a cell in `St.shared`. A read or a write of a cell is a visible step.
- Struct fields are one cell each. This closes "field writes in goroutines" in the README table.
- A data race is a bad state: two goroutines whose next instructions use the same cell, at least one writes it, and they are not both atomic operations. `S.safe` then proves that the program has no race. This is the rule of PLAN section 5: a Go program with a race has no defined behaviour, so no other proof about it means anything.
- `sync/atomic` operations on a cell are steps that the race rule skips. This is the concurrent half of #148.
- The cost is state. Each access is a new point where the schedule can switch. Measure the examples before and after, and do step 5 next if they grow past what the kernel can check.

Exit test: a counter with a mutex is proved race free, with `//lean:always` on its value. The same counter with no mutex gives a race trace from `explore`. Two-phase commit with shared state for the resource managers is proved consistent.

As built: `examples/shared` is the counter (181 states), `internal/explore/testdata/counterbad` is the counter with no lock, and `examples/twophase` is two-phase commit (662 states, with a failure that can come at each moment). The step also has `go func() { … }()`, methods with a pointer receiver and `sync/atomic`, because shared memory in Go code comes with them. An atomic operation and a plain write of the same variable are a race: the first draft of this plan said that they are not. Variables of the package are not cells yet (issue #134). The cost in states is as expected: two-phase commit takes about a minute for its three proofs, so step 5 comes before larger examples.

### Step 4: values (G5, the second half). Medium

TLA+ specs use sets, sequences and records. The model has `Int`.

- Strings and named constants become integers when the translator runs (interning). A proof cannot tell the difference, because the system subset has no string operations.
- A struct value is one local for each field.
- Slices and maps with a bound: `make([]T, 0, n)` and `map[K]V` with keys of a finite type. The state holds a `List Int`. An `append` past the bound is an error state, so the bound is checked and not assumed.
- Not planned: unbounded data, and sets of sets.

Exit test: a model of a replicated log with three nodes, where each log is a slice with a bound of 3. An invariant says that two committed logs agree on their common prefix.

As built: the model has nested values (`Conc.Val`: an integer or a list of values), so a struct, an array, a slice and a map are each one value, as a record, a sequence and a function are in TLA+. This is not the "one local for each field" and `List Int` of the plan above: nested values make `[3][]int` and a slice of structs work with no new instructions. `//lean:always` has `forall i < n :: cond`. `examples/replog` is the exit test: three nodes, the logs in a `[3][]int`, messages that are structs, and three invariants (a node commits only what it has; two nodes agree on what both have committed; an entry that the leader has committed is on a follower too). `internal/explore/testdata/replogbad` is a leader that counts a late ack: `explore` finds the commit with no majority in 4 seconds.

Not as planned:

- There is no bound and no error state for `append`. A slice grows as an integer does, and the search stops at its limit of states if the program has no bound of its own.
- The proofs of `examples/replog` are for a log of 1 entry (544 states, about 2 minutes for the four proofs). With 2 entries the program has 6029 states: `explore` checks them in 2.5 minutes, and the kernel proof was not tried. The exit test asked for 3. This is the limit that step 5 is for.
- Slices and maps have one owner: the translator rejects each copy, and `slices.Clone` and `maps.Clone` are the way to copy. A shared slice is one cell, so the race check is coarser than Go's for elements.
- Not done: sets as a type (a `map[K]bool` does the job), `range` over a map, `cap`, `copy`, `append(a, b...)`, string operations other than `==`, and a struct value with a method that has a value receiver.

### Step 5: scale (G5, the first half). Large

Known numbers: the mutex example has 250 states and takes about 3 seconds, and the pool has 228 states. TLC users expect millions.

1. **Measure first.** Find where `decide +kernel` spends its time on a certificate of 10,000 states. `List` lookups by index are the likely cost, and a certificate in order (each entry lists the successors by index, checked with a binary tree or `Array` literals) is the likely fix.
2. **`explore` for the large runs.** It is compiled code, so it can go far past the kernel. Give it a hash set for the visited states and a `-depth` flag. Its answer is "no bug found in N states", and the output says plainly that this is a test and not a proof.
3. **Reductions that are proved once.** Symmetry: goroutines that run the same function with the same arguments can be swapped, so the certificate holds one state for each class. A theorem in `Conc.lean` proves that a property that does not name a goroutine holds for all states if it holds for the classes.
4. **Proofs for all sizes.** A model checker proves three workers. For "any number of workers", the user writes an inductive invariant (`Init → Inv`, `Inv ∧ Next → Inv'`), as PLAN section 5 says. Generate the stub and the two goals. TLC cannot do this at all. TLAPS can.

Not this: `native_decide`. It is fast, but it adds the axiom `Lean.ofReduceBool` and trusts the Lean compiler, and the axiom check in `make test` exists to refuse that.

Exit test: a proof of a system with at least 100,000 states in under a minute, and an `explore` run of 10 million states. Both numbers are targets to confirm after the measurement in item 1.

### Step 6: liveness with fairness (G4). Large

This is the hardest step, and the one where TLA+ is strongest.

- `//lean:eventually <expr>` and `//lean:leads_to <p> <q>` on the system function. A program with these does not need `//lean:terminates`, so a server loop can have them.
- The definitions change. `Conc.Eventually` is an inductive type over all the steps of a state, which is right only with no fairness. The new definitions are over runs (`Nat → St`): a run is fair if a goroutine that can step from some point on does step (weak fairness). `LeadsTo` says that each fair run from a `P` state reaches a `Q` state. The old `Terminates` and `lock_leadsTo` stay and get a proof that they imply the new form.
- The certificate gives each state where `Q` does not hold a rank and a helpful goroutine. The kernel checks four things for each such state: the helpful goroutine can step; its steps go to a lower rank or to `Q`; the other steps do not raise the rank; a step that keeps the rank keeps the helpful goroutine. One theorem, `cert_leadsTo`, proves that this is enough. This is the lattice rule of Lamport and of Manna and Pnueli, and it is complete for finite systems under weak fairness.
- Compiled code finds the ranks from the strongly connected components of the states without `Q`. If a fair cycle is there, `explore` prints it as a lasso: the steps to the cycle, then the cycle.
- Strong fairness is necessary for a `Lock` or a channel operation that is ready again and again but not all the time. `//lean:fair strong` asks for it, and the rank check gets one more case.

**Trust.** Fairness is a claim about the Go scheduler, and the Go specification does not make it. `sync.Mutex` has a starvation mode that hands the lock over after 1 ms, and the runtime preempts a goroutine that runs for long. Add a row to `docs/trust.md` that says which fairness each proof assumes. TLA+ has the same gap: `WF` in a spec is also an assumption about the real system.

Exit test: a server loop that never ends, with a client goroutine. `//lean:leads_to sent replied` is proved. A second version with a starved client gives a lasso from `explore`.

## 4. How to keep it sound

Each step changes the interpreter in `Conc.lean`, and the interpreter is trusted: a wrong `select` rule proves wrong things. Two checks, both in `make test`:

- **A differential test for schedules.** Run each system example in Go many times with `-race` and random `runtime.Gosched` points. Each final state must be one that the model reaches, and Go must not report a race or a deadlock that the model says cannot happen. This is `run-diff` for concurrent programs.

  As built (#986): `go2lean run-diff` does this for each `//lean:system` function, and `TestSystems` for all the examples and test programs. The delays are at each statement, and one or two statements of the run can be slow (each pair in turn). Go does not find a deadlock when the race detector is on, so half of the runs have it off. On its first day the test found that a `range` whose body changes the loop variable, a `range` over a string, `i, xs[i] = …`, `_ = <-ch` and integer overflow were wrong in the model.
- **Seeded defects.** For each new property kind, an example with the bug put in on purpose (as `examples/pooldeadlock` is for deadlocks) must fail, with the trace in a golden file.

## 5. What this does not replace

Keep TLA+ for these, or decide that you do not need them:

- **Refinement.** TLA+ can prove that one spec implements another. Nothing here does.
- **Unbounded data and real time.** The model is finite, and `time.After` is "at any time".
- **A design with no code.** The Go harness is cheap to write when the nodes exist. For a first sketch of a protocol on a whiteboard, TLA+ or PlusCal is still less text.
- **The real network.** Channels in one process model it. The model is as good as the harness, as a TLA+ spec is as good as its `Next`.

## 6. Order, and the README table

| Step | Closes | Size | README "Concurrency" after it |
|---|---|---|---|
| 1 Invariants | G1 | small | 70%: no new Go construct |
| 2 `select`, calls, choice | G2 | medium | 75% with `select` and calls; review again with `context` |
| 3 Shared memory, races | G3 | medium to large | review upward, and close the open-issue cell for field writes |
| 4 Values | G5 | medium | review |
| 5 Scale | G5 | large | no change: more programs fit, the constructs are the same |
| 6 Fairness, liveness | G4 | large | review |

After steps 1 to 3, go2lean can check the safety specs that most people write in TLA+, for small sizes. After step 5 the sizes are realistic. After step 6 the liveness specs work too. Stop and review after step 3: port one of Alex's real TLA+ specs to a Go harness, and let what fails there set the order of steps 4 to 6.

File one issue for each step when this plan is agreed. `docs/subset.md` lists G1 to G4 today as "not in an issue yet".

## 7. Open items for Alex

1. Which of your TLA+ specs should be the acceptance test? One with a liveness property is the most useful.
2. Is "the spec is a Go harness" right for you, or do you also want a spec with no Go code behind it?
3. For large systems, is "`explore` found no bug in 10 million states" enough, or must each result be a kernel proof?
