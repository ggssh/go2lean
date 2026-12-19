/-
Proofs of the contracts of package twophase.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.twophase.twophase_gen

open Go2Lean Std.WP

namespace examples.twophase

set_option maxRecDepth 100000 in
/-- No reachable state of the program that Run starts is deadlocked or panicked or has a data race. -/
theorem Run.safe : Conc.Safe Run.system :=
  Conc.cert_safe _ (conc_cert% Run.system) false (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Every execution of the program that Run starts, in every schedule, ends with each
goroutine at its end. -/
theorem Run.terminates : Conc.Terminates Run.system :=
  Conc.cert_terminates _ (conc_cert% Run.system) (by decide +kernel)

/-- A goroutine that waits at a Lock gets the lock: it does not wait there forever. -/
theorem Run.locksGranted (i : Nat) :
    Conc.LeadsTo Run.system (fun s => Conc.waitingLock Run.system s i)
      (fun s => ¬ Conc.waitingLock Run.system s i) :=
  Conc.lock_leadsTo _ Run.terminates i

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `!(s.a == committed && s.b == aborted) && !(s.a == aborted && s.b == committed)`. -/
theorem Run.always_1 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_1 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

end examples.twophase
