/-
Proofs of the contracts of package pipeline.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.pipeline.pipeline_gen

open Go2Lean Std.WP

namespace examples.pipeline

set_option maxRecDepth 100000 in
/-- No reachable state of the program that Run starts is deadlocked or panicked. -/
theorem Run.safe : Conc.Safe Run.system :=
  Conc.cert_safe _ (conc_cert% Run.system) false (by decide +kernel)

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `got + len(in) + len(out) <= 3`. -/
theorem Run.always_1 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_1 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `0 <= got && got <= 3`. -/
theorem Run.always_2 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_2 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

end examples.pipeline
