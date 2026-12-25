/-
The deferred calls of a loop (issue #928).

A `defer` statement in a loop can run any number of times, so the model has a
list of the calls that it deferred, the last one first: `df := d :: df`. Each
call is a term of the monad of the function, with the values that its arguments
have at the `defer`. `runDefers` runs the list at the return, as Go does.

In a function that must not panic, the invariant of the loop says that no call
of the list panics (`DefersOk`). A function with `//lean:may_panic` uses
`runDefersMayPanic`, whose spec asks nothing.
-/
import Go2Lean.Funcs

open Std.WP

namespace Go2Lean

/-- Run the deferred calls of a loop, the last one first. -/
def runDefers {m : Type → Type} [Monad m] : List (m Unit) → m Unit
  | [] => pure ()
  | d :: ds => do
    let _ ← d
    runDefers ds

/-- `runDefers` in a function with `//lean:may_panic`. -/
def runDefersMayPanic {m : Type → Type} [Monad m] (ds : List (m Unit)) : m Unit := runDefers ds

/-- A deferred call does not panic, in each world. -/
class NoPanicMonad (m : Type → Type) where
  noPanic : m Unit → Prop

instance : NoPanicMonad GoM := ⟨fun d => ⦃ True ⦄ d ⦃ fun _ => True ⦄⟩
instance : NoPanicMonad GoIO := ⟨fun d => ⦃ fun _ => True ⦄ d ⦃ fun _ _ => True ⦄⟩

/-- No call of the list panics. -/
def DefersOk {m : Type → Type} [NoPanicMonad m] (ds : List (m Unit)) : Prop :=
  ∀ d ∈ ds, NoPanicMonad.noPanic d

@[simp, go_simp] theorem defersOk_nil {m : Type → Type} [NoPanicMonad m] :
    DefersOk ([] : List (m Unit)) = True := by simp [DefersOk]

@[simp, go_simp] theorem defersOk_cons {m : Type → Type} [NoPanicMonad m] (d : m Unit) (ds : List (m Unit)) :
    DefersOk (d :: ds) = (NoPanicMonad.noPanic d ∧ DefersOk ds) := by simp [DefersOk]

theorem noPanic_goM {d : GoM Unit} (h : ⦃ True ⦄ d ⦃ fun _ => True ⦄) : NoPanicMonad.noPanic d := h

theorem noPanic_goIO {d : GoIO Unit} (h : ⦃ fun _ => True ⦄ d ⦃ fun _ _ => True ⦄) :
    NoPanicMonad.noPanic d := h

@[spec] theorem runDefers_goM (ds : List (GoM Unit)) :
    ⦃ DefersOk ds ⦄ runDefers ds ⦃ fun _ => True ⦄ := by
  induction ds with
  | nil => vcgen [runDefers]
  | cons d ds ih =>
    apply Std.triple_of
    intro h
    rw [defersOk_cons] at h
    obtain ⟨v, hv, _⟩ := GoM.ok_of_triple h.1 trivial
    obtain ⟨u, hu, _⟩ := GoM.ok_of_triple ih h.2
    exact ⟨u, by rw [runDefers, hv]; exact hu, trivial⟩

@[spec] theorem runDefers_goIO (ds : List (GoIO Unit)) :
    ⦃ fun _ => DefersOk ds ⦄ runDefers ds ⦃ fun _ _ => True ⦄ := by
  induction ds with
  | nil => vcgen [runDefers]
  | cons d ds ih =>
    by_cases h : DefersOk (d :: ds)
    · rw [defersOk_cons] at h
      have hd : ⦃ fun _ => True ⦄ d ⦃ fun _ _ => True ⦄ := h.1
      have hs := h.2
      vcgen [runDefers, hd, ih]
      all_goals assumption
    · exact ⟨fun _ hw => absurd hw h⟩

@[spec] theorem runDefersMayPanic_goM (ds : List (GoM Unit)) :
    ⦃ True ⦄ runDefersMayPanic ds ⦃ fun _ => True; fun _ => True ⦄ := GoM.triple_true _

@[spec] theorem runDefersMayPanic_goIO (ds : List (GoIO Unit)) :
    ⦃ fun _ => True ⦄ runDefersMayPanic ds ⦃ fun _ _ => True; fun _ => True ⦄ := by
  constructor
  intro w _
  have h : ⦃ True ⦄ (runDefersMayPanic ds).run w ⦃ fun _ => True; fun _ => True ⦄ := GoM.triple_true _
  exact h.le_wp trivial

end Go2Lean
