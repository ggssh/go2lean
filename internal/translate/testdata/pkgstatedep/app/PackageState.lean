import app.app_gen
open Go2Lean Std.WP

example : app.BumpAndRead.run' {} = .ok 7 := by rfl
example : app.AddNext.run' {} = .ok 14 := by rfl
example (v : Int64) : (app.RoundTrip v).run' {} = .ok v := by rfl
example (h : app.Mem) :
    app.Ticks.run h = .ok ((), { h with world := { tick := h.world.tick + 3 } }) := by
  rfl

example (h : app.Mem) : app.Fail.run h = .error (.panic "from lib") := by rfl

set_option experimental.vcgen true in
theorem bumpAndRead_spec : app.BumpAndRead.spec := by
  intro h0
  go_verify_heap [app.BumpAndRead, app.next, left.Next, lib.Inc, right.Read, lib.Count]

#print axioms bumpAndRead_spec
