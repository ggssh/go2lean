package diff

import (
	"fmt"
	"net"
	"path/filepath"
	"strings"
	"testing"
)

// Verify Go's dotted IPv4, RFC 5952 IPv6, malformed address and mask formatting.
// To4 may share backing storage, so this test observes only its bytes.
func TestNetIPText(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.NetIPText
open Go2Lean Go2Lean.Std

def observe (ip : Slice UInt8) : GoM (GoString × Slice UInt8 × GoString) := do
  return (← netIPString ip, ← netIPTo4 ip, ← netIPMaskString ip)

def check (ip : Slice UInt8) (want : GoString × Slice UInt8 × GoString) : IO Unit := do
  match observe ip with
  | .ok got =>
    unless got == want do
      throw (IO.userError s!"IP {repr ip}: got {repr got}, want {repr want}")
  | .error err => throw (IO.userError s!"IP {repr ip}: {repr err}")

def main : IO Unit := do
`)
	ips := []net.IP{
		nil, {}, {0xab}, {0, 0xfe, 0xff}, make(net.IP, 15), make(net.IP, 17),
		{0, 9, 10, 99}, {100, 191, 200, 255}, net.IPv4(127, 0, 0, 1),
	}
	for _, s := range []string{
		"::", "::1", "1::", "2001:db8::1", "1:0:2:3:4:5:6:7",
		"1:0:0:2:0:0:3:4", "1:0:0:2:0:0:0:3", "0:0:1:2:3:4:0:0",
		"f:10:ff:100:fff:1000:abcd:ffff", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff",
		"::ffff:192.0.2.1", "::192.0.2.1", "::fffe:192.0.2.1", "1::ffff:192.0.2.1",
	} {
		ip := net.ParseIP(s)
		if ip == nil {
			t.Fatalf("bad input %q", s)
		}
		ips = append(ips, ip)
	}
	lit := func(b []byte) string {
		return "(.ofList " + strings.ReplaceAll(fmt.Sprint(b), " ", ", ") + ")"
	}
	for _, ip := range ips {
		fmt.Fprintf(&src, "  check %s (%s, %s, %s)\n", lit(ip), lit([]byte(ip.String())),
			lit(ip.To4()), lit([]byte(net.IPMask(ip).String())))
	}
	for _, m := range [][4]byte{{}, {255, 255, 240, 0}, {128, 1, 254, 42}} {
		want := net.IPv4Mask(m[0], m[1], m[2], m[3])
		fmt.Fprintf(&src, "  match netIPv4Mask %d %d %d %d with\n", m[0], m[1], m[2], m[3])
		fmt.Fprintf(&src, "  | .ok got => unless got == %s do throw (IO.userError s!\"IPv4Mask: {repr got}\")\n", lit(want))
		src.WriteString("  | .error e => throw (IO.userError (reprStr e))\n")
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
