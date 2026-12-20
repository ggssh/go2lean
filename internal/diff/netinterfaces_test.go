package diff

import (
	"fmt"
	"net"
	"path/filepath"
	"strings"
	"testing"
)

// TestNetInterfaces injects the same table on both sides. A real call to
// net.Interfaces could see a different machine or a change between calls.
// Check the name and address selection used by google/uuid (#279).
func TestNetInterfaces(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Net
open Go2Lean

example (e : Err) : Std.interfaceResult (.error e) = (default, some e) := rfl

def pick (xs : Slice NetInterface) (name : GoString) : Option (GoString × List UInt8) :=
  let (table, _) := Std.interfaceResult (.ok xs)
  let found := table.data.toList.find? fun x =>
    x.hardwareAddr.data.size >= 6 && (name == default || x.name == name)
  found.map fun x => (x.name, x.hardwareAddr.data.toList)

`)
	table := []net.Interface{
		{Name: "lo"},
		{Name: "short", HardwareAddr: net.HardwareAddr{1, 2, 3, 4, 5}},
		{Name: "eth0", HardwareAddr: net.HardwareAddr{0, 1, 2, 3, 4, 255}},
		{Name: "eth1", HardwareAddr: net.HardwareAddr{8, 7, 6, 5, 4, 3, 2, 1}},
	}
	bytes := func(addr []byte) string {
		return strings.ReplaceAll(fmt.Sprint(addr), " ", ", ")
	}
	var entries []string
	for _, x := range table {
		entries = append(entries, fmt.Sprintf("{ name := GoString.ofList %s, hardwareAddr := Slice.ofList %s }", bytes([]byte(x.Name)), bytes(x.HardwareAddr)))
	}
	for n := 0; n <= len(table); n++ {
		fmt.Fprintf(&src, "def table%d : Slice NetInterface := Slice.ofList [%s]\n", n, strings.Join(entries[:n], ", "))
		for _, name := range []string{"", "short", "eth0", "eth1", "missing"} {
			want := "none"
			for _, x := range table[:n] {
				if len(x.HardwareAddr) >= 6 && (name == "" || x.Name == name) {
					want = fmt.Sprintf("some (GoString.ofList %s, %s)", bytes([]byte(x.Name)), bytes(x.HardwareAddr))
					break
				}
			}
			fmt.Fprintf(&src, "example : pick table%d (GoString.ofList %s) = %s := by decide\n", n, bytes([]byte(name)), want)
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net.Interfaces: %v\n%s", err, out)
	}
}
