/-
Proofs of the contracts of package rwmutex.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.rwmutex.rwmutex_gen

open Go2Lean Std.WP

namespace examples.rwmutex

set_option maxRecDepth 100000 in
/-- No reachable state of the program that Run starts is deadlocked or panicked or has a data race. -/
theorem Run.safe : Conc.Safe Run.system :=
  Conc.cert_safe _ (conc_cert% Run.system) false (by decide +kernel)

end examples.rwmutex
