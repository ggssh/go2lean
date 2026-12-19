/-
Proofs of the contracts of package counters.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.counters.counters_gen

open Go2Lean Std.WP

namespace examples.counters

theorem Next.correct : Next.spec := by
  intro h0
  go_verify_heap [Next]
go_spec Next.correct

theorem Calls.correct : Calls.spec := by
  intro h0
  go_verify_heap [Calls]
go_spec Calls.correct

theorem Drain.correct : Drain.spec := by
  intro h0
  go_verify_heap [Drain]
go_spec Drain.correct

theorem Double.correct : Double.spec := by
  intro n
  intro h0
  go_verify_heap [Double]
go_spec Double.correct

theorem Forget.correct : Forget.spec := by
  intro h0
  go_verify_heap [Forget]
go_spec Forget.correct

theorem SetLimit.correct : SetLimit.spec := by
  intro name v
  intro h0
  go_verify_heap [SetLimit]
go_spec SetLimit.correct

theorem Limit.correct : Limit.spec := by
  intro name
  intro h0
  go_verify_heap [Limit]
go_spec Limit.correct

theorem Push.correct : Push.spec := by
  intro v
  intro h0
  go_verify_heap [Push]
go_spec Push.correct

theorem Peek.correct : Peek.spec := by
  intro h0
  go_verify_heap [Peek]
go_spec Peek.correct

/-- Even allowing a panic, Next cannot promise to return the old count.
Checking that claim needs no decision procedure for equality of stores. -/
theorem Next.refute_old_count :
    ¬ (∀ h0 : Mem,
      ⦃ fun h => h = h0 ∧ h.calls.toInt < 1000000 ⦄ Next
      ⦃ fun result h => (result = h0.calls ∧ result = h.calls) ∧
        (h.world = h0.world ∧ h.heapNode = h0.heapNode); fun _ => True ⦄) := by
  intro h
  exact HeapM.not_triple_state_mayPanic h { calls := 7 } (by decide) (by decide)

end examples.counters
