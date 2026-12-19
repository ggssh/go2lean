/-
Proofs of the contracts of package replog.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.replog.replog_gen

open Go2Lean Std.WP

namespace examples.replog

set_option maxRecDepth 100000 in
/-- No reachable state of the program that Run starts is deadlocked or panicked or has a data race. -/
theorem Run.safe : Conc.Safe Run.system :=
  Conc.cert_safe _ (conc_cert% Run.system) false (by decide +kernel)

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `forall i < 3 :: c.commit[i] <= len(c.logs[i]) && len(c.logs[i]) <= commands`. -/
theorem Run.always_1 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_1 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `forall i < 3 :: forall j < 3 :: forall k < c.commit[i] :: k >= c.commit[j] || c.logs[i][k] == c.logs[j][k]`. -/
theorem Run.always_2 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_2 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- In each reachable state of the program that Run starts: `forall k < c.commit[0] :: len(c.logs[1]) > k || len(c.logs[2]) > k`. -/
theorem Run.always_3 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_3 s = true) :=
  Conc.cert_always _ (conc_cert% Run.system) false _ (by decide +kernel) (by decide +kernel)

end examples.replog
