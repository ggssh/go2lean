/-
Proofs of the contracts of package stack.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.stack.stack_gen

open Go2Lean Std.WP

namespace examples.stack

theorem New.correct : New.spec := by
  intro h0
  go_verify_heap [New]
go_spec New.correct

theorem Stack.Push.correct : Stack.Push.spec := by
  intro s v
  intro h0
  go_verify_heap [Stack.Push, Stack.peeks]
go_spec Stack.Push.correct

theorem Stack.Pop.correct : Stack.Pop.spec := by
  intro s
  intro h0
  go_verify_heap [Stack.Pop]
go_spec Stack.Pop.correct

theorem Stack.Len.correct : Stack.Len.spec := by
  intro s
  intro h0
  go_verify_heap [Stack.Len]
go_spec Stack.Len.correct

/-- A pointer input for a refutation (#90). Push changes the length of
a freshly allocated stack. Its result is Unit, so checking the result
alone would miss this counterexample. -/
theorem Stack.Push.refute_unchanged_length :
    ¬ (∀ (s : Option (Ref Stack)) (v : Int64) (h0 : Mem),
      ⦃ fun h => h = h0 ∧ (s ≠ none ∧ (Heap.at! h s).n.toInt < 1000000) ⦄ Stack.Push s v
      ⦃ fun _ h => (Heap.at! h s).n = (Heap.at! h0 s).n ∧
        (h.world = h0.world ∧ h.heapStack.next = h0.heapStack.next) ⦄) := by
  intro h
  let a := (default : Store Stack).alloc {}
  exact HeapM.not_triple_state (h (some a.1) 42) { heapStack := a.2 }
    (by decide +revert) (by decide +revert)

end examples.stack
