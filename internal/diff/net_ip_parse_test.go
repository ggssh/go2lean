package diff

import (
	"fmt"
	"net"
	"path/filepath"
	"strings"
	"testing"
)

// TestNetParseIP compares all 16 bytes, including the prefix for IPv4,
// and checks that invalid inputs give none and an empty slice.
func TestNetParseIP(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.NetIP
open Go2Lean

def agrees (s : GoString) (want : Option GoString) : Bool :=
  match Std.netParseIP s with
  | .ok ip =>
    let expected := want.map fun v => v.data.toList
    NetIP.parse s == expected && ip.data.toList == expected.getD []
  | .error _ => false

`)
	inputs := []string{
		"", ".", "..", "0", "10", "127.1", "127.0.0", "0.0.0.0", "127.0.0.1",
		"1.2.3.4", "192.0.2.1", "255.255.255.255", "256.0.0.1", "0.0.0.256",
		"0.00.0.0", "01.2.3.4", "0xff.0.0.0", "+1.2.3.4", "1..2.3", ".1.2.3",
		"1.2.3.", "1.2.3.4.", "1.2.3.4.5", "1.2.3.4:80", " 1.2.3.4", "1.2.3.4\n",
		":", "::", ":::", "::::", ":1", "1:", "::1", "1::", "1::2", "1:::2",
		"::1:", "1::2::3", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8:9",
		"1:2:3:4:5:6:7:8::", "1:2:3:4:5:6:7::8", "1:2:3:4:5:6:7::",
		"::ffff:192.0.2.1", "::192.0.2.1", "2001:0DB8:abCD::F", "fe80::1%eth0", "::%",
		"::00000", "::10000", "::0x20", "[::1]", "::1/64", "::\xff", "1.2.3.4\x00",
		"1:2:3:4:5:6:192.0.2.1", "1:2:3:4:5:192.0.2.1", "1:2:3:4:5:6::192.0.2.1",
		"1:2:3:4:5::192.0.2.1", "1:2:3:4:5:6:7:192.0.2.1", "192.0.2.1::", "1:192.0.2.1::",
		"::ffff:192.0.02.1", "0:0:0:0:0:ffff:192.0.2.1", "::1.2.3.4:5",
		"ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255", "ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.2550",
	}
	for _, input := range inputs {
		want := "none"
		if ip := net.ParseIP(input); ip != nil {
			want = "(some " + stringValue(string(ip)).leanLit + ")"
		}
		fmt.Fprintf(&src, "-- %q\n#guard agrees %s %s\n", input, stringValue(input).leanLit, want)
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net.ParseIP: %v\n%s", err, out)
	}
}
