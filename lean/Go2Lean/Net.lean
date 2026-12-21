/-
The part of net used by google/uuid to choose a hardware address (#279).
The operating system supplies a new table or an error on each call. The
model does not expose the zone cache or the identity of backing arrays.
-/
import Go2Lean.Str

open Std.WP

namespace Go2Lean

/-- Go [`net.Interface`](https://github.com/golang/go/blob/go1.24.11/src/net/interface.go#L42-L50).
Status: exact for field reads. [`net.HardwareAddr`](https://github.com/golang/go/blob/go1.24.11/src/net/mac.go#L10)
is a byte slice. As for other slices, the model identifies nil and empty.
The type itself permits a zero index even though assigned indices start at one. -/
structure NetInterface where
  index : Int64 := 0
  mtu : Int64 := 0
  name : GoString := default
  hardwareAddr : Slice UInt8 := default
  flags : UInt64 := 0
  deriving Inhabited

/-- Status: havoc. The error includes the wrapping done by the net package. -/
opaque interfaceTable : Nat → Except Err (Slice NetInterface) :=
  fun k => placeholderAt "interfaceTable" k fun _ => .ok default

namespace Std

/-- The two possible returns of [`net.Interfaces`](https://github.com/golang/go/blob/go1.24.11/src/net/interface.go#L113-L122).
Status: exact given the system result. Go discards the table on failure. -/
def interfaceResult : Except Err (Slice NetInterface) → Slice NetInterface × Option Err
  | .ok table => (table, none)
  | .error err => (default, some err)

/-- Go [`net.Interfaces`](https://github.com/golang/go/blob/go1.24.11/src/net/interface.go#L113-L122).
Status: havoc. Each call consumes one input, even on failure. -/
def netInterfaces : GoIO (Slice NetInterface × Option Err) := do
  return interfaceResult (interfaceTable (← World.fresh))

theorem netInterfaces_run (w : World) :
    netInterfaces.run w = .ok (interfaceResult (interfaceTable w.tick), {tick := w.tick + 1}) := rfl

@[spec] theorem netInterfaces_spec :
    ⦃ fun _ => True ⦄ netInterfaces
    ⦃ fun (table, err) _ => err ≠ none → table.data.size = 0 ⦄ := by
  vcgen [netInterfaces, World.fresh]
  rename_i w
  cases interfaceTable w.tick <;> simp [interfaceResult]

end Std
end Go2Lean
