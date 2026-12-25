/-
The default proof tactic.
-/
import Go2Lean.Slice
import Go2Lean.DivMod
import Go2Lean.Ptr
import Go2Lean.GoSpec
import Go2Lean.Funcs
import Go2Lean.Heap
import Go2Lean.Defers

open Lean Elab Tactic in
/-- `go_nodeep tac` runs `tac`. If `tac` reaches the maximum recursion depth,
the goals stay as they were and `go_nodeep` fails as a tactic fails, so that
`first` goes on to the next step (issue #114). `first` and `try` do not catch
this error by themselves: without `go_nodeep`, one step that reaches the
limit stops `go_verify`, and Lean shows "maximum recursion depth has been
reached" and not the goals. -/
elab "go_nodeep " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun ex => do
    unless ex.isMaxRecDepth do throw ex
    s.restore (restoreInfo := true)
    throwError "go_nodeep: the step reached the maximum recursion depth"

open Lean Meta Elab Tactic in
/-- Split each hypothesis `a ∨ b` of `g`, at most `fuel` times. -/
partial def goSplitOrs (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  if fuel = 0 then return [g]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Or 2 then
      let gs ← g.cases d.fvarId
      return (← gs.toList.mapM fun s => goSplitOrs (fuel - 1) s.mvarId).flatten
  return [g]

open Lean Elab Tactic in
/-- `go_cases_or` makes a goal for each case of the hypotheses `a ∨ b`, such as
`s = "running" ∨ s = "stalled"` from a `case` with two values, so that
`simp_all` can put each value in the other facts. It splits at most 6
hypotheses on each path. -/
elab "go_cases_or" : tactic => liftMetaTactic (goSplitOrs 6)

/-- After `go_nowrap`, a Go `/` or `%` (truncating) on a value that is not
negative is the Lean `/` or `%`, which `go_divmod` knows. -/
macro "go_tmod" : tactic => `(tactic| (try simp (disch := omega) only
  [Int.tmod_eq_emod_of_nonneg, Int.tdiv_eq_ediv_of_nonneg] at *))

/-- Remove `True` parts that the other steps leave, because `omega` does not
read them. -/
macro "go_clean" : tactic => `(tactic| (try simp only [and_true, true_and, iff_true, true_iff,
  not_false_eq_true, iff_self] at *))

/-- `go_auto` tries the automatic steps of `go_verify` on the main goal. If
they do not prove it, the goal stays as it was, for a proof by hand. -/
macro "go_auto" : tactic => `(tactic| (
  first
    | go_nodeep (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_square <;> go_nowrap <;>
        go_tmod <;> go_divmod <;> go_clean <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_nowrap <;> go_tmod <;> go_divmod <;>
        go_inst <;> go_nowrap <;> go_clean <;> omega)
    | go_nodeep (go_norm <;> simp_all <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;>
        ((repeat' apply And.intro) <;> first | go_nodeep assumption | omega))
    | go_nodeep (go_norm <;> simp_all <;> done)
    | go_nodeep (go_norm <;> go_cases_or <;> simp_all <;> done)
    | go_nodeep (go_norm <;> go_subst_toInt <;> grind)
    | go_nodeep grind
    | skip))

open Lean Elab Tactic Meta in
/-- `go_has_defers` fails if the goal does not have the deferred calls of a loop
(`Go2Lean.DefersOk`): the other goals do not pay for `go_defers`. -/
elab "go_has_defers" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? (·.isConstOf ``Go2Lean.DefersOk)).isSome do
    throwError "no deferred calls of a loop in the goal"

/-- `go_defers` proves a condition of a loop that defers calls: each new call
does not panic, by its spec, and `go_auto` proves the other parts. -/
macro "go_defers" : tactic => `(tactic| (
  go_has_defers
  try simp only [Std.WP.Variant.evalsTo_ofMeasure, Std.WP.Assertion.NondetFun.evalsTo_pure,
    Std.WP.Variant.evalsBelow_ofMeasure_nat, Lean.Order.meet_prop_eq_and, Lean.Order.meet_apply,
    Lean.Order.CompleteLattice.ofProp_apply, Lean.Order.CompleteLattice.ofProp_prop_eq,
    Go2Lean.defersOk_nil, Go2Lean.defersOk_cons] at *
  (repeat' apply And.intro)
  try any_goals first
    | with_reducible apply Go2Lean.noPanic_goM
    | with_reducible apply Go2Lean.noPanic_goIO
  all_goals first
    | assumption
    | (vcgen <;> (go_auto; done))
    | (go_auto; done)))

/-- `go_vcs` tries the automatic steps of `go_verify` on each verification
condition, and fails with a message on the first one that it cannot
prove. -/
macro "go_vcs" : tactic => `(tactic| (
  all_goals first
    | go_nodeep go_defers
    | go_nodeep (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_square <;> go_nowrap <;>
        go_tmod <;> go_divmod <;> go_clean <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_nowrap <;> go_tmod <;> go_divmod <;>
        go_inst <;> go_nowrap <;> go_clean <;> omega)
    | go_nodeep (go_norm <;> simp_all <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;> omega)
    | go_nodeep (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;>
        ((repeat' apply And.intro) <;> first | go_nodeep assumption | omega))
    | go_nodeep (go_norm <;> simp_all <;> done)
    | go_nodeep (go_norm <;> go_cases_or <;> simp_all <;> done)
    | go_nodeep (go_norm <;> go_subst_toInt <;> grind)
    | go_nodeep grind
    | go_nodeep bv_decide
    | ((first | go_nodeep go_norm | skip) <;> fail "go_verify could not prove this condition. \
        Write its proof by hand in the proof file, or correct the contract or the code.")))

/-- `go_verify` is the default proof of a generated specification.
It makes the verification conditions with `vcgen`, and then tries `go_int`
(integers, with `omega`), `grind`, and last `bv_decide` (bit vectors, with a
SAT solver) on each one.

`omega` and `grind` make proofs that the Lean kernel checks. A `bv_decide`
proof also trusts the compiled SAT proof checker: it adds a native axiom, and
`go2lean check` rejects it unless you permit it. Its use is to find
counterexamples. -/
macro "go_verify" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  vcgen [$defs,*]
  all_goals (try go_nodeep go_fn_inst)
  go_vcs))

/-- `go_verify_heap` is the default proof of the contract of a function in
`HeapM` (issue #90), after `intro` of the parameters and of the heap `h0` at
the call: the facts of the precondition about `h0` are the hypothesis
`go_pre` (`Heap.triple_at`), and `go_mem` names the hypotheses of each
verification condition and closes the paths whose branch condition is
false, before the steps of `go_verify`. The names in `[…]` are the function
and the `//lean:def` definitions of its contract: they are unfolded. -/
macro "go_verify_heap" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply Go2Lean.Heap.triple_at
  intro go_pre
  vcgen [$defs,*]
  all_goals (try go_nodeep go_fn_inst)
  all_goals go_mem
  all_goals (try (simp only [Go2Lean.Heap.Post.def, $defs,*] at *))
  go_vcs))
