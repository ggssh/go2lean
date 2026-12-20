package diff

import (
	"fmt"
	"net"
	"path/filepath"
	"strings"
	"testing"
)

// TestNetCIDR checks the returned host address, network address, mask,
// nilness, error fields and text. Comparing only String would miss the
// 16-byte network that a mapped IPv6 literal can print as IPv4.
func TestNetCIDR(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.NetCIDR
open Go2Lean

def asBytes (s : GoString) : Slice UInt8 := ⟨s.data, s.size_lt⟩

def parsed (s ip addr mask text : GoString) : Bool :=
  match Std.netParseCIDR s with
  | .ok (host, some n, none) =>
    host.data == ip.data && n.IP.data == addr.data && n.Mask.data == mask.data &&
      (Std.netIPNetString (some n)).toOption == some text
  | _ => false

def failed (s msg : GoString) : Bool :=
  match Std.netParseCIDR s with
  | .ok (host, none, some (.val "net.ParseError" true [.str ty, .str raw] [] text none)) =>
    host.size == 0 && ty == GoString.ofString "CIDR address" && raw == s && text == msg
  | _ => false
`)
	lit := func(s string) string { return stringValue(s).leanLit }
	check := func(input string) {
		t.Helper()
		host, n, err := net.ParseCIDR(input)
		if err != nil {
			if host != nil || n != nil {
				t.Fatalf("non-nil address or network with error for %q", input)
			}
			fmt.Fprintf(&src, "#guard failed %s %s\n", lit(input), lit(err.Error()))
			return
		}
		fmt.Fprintf(&src, "#guard parsed %s %s %s %s %s\n",
			lit(input), lit(string(host)), lit(string(n.IP)), lit(string(n.Mask)), lit(n.String()))
	}
	for i := 0; i <= 128; i++ {
		if i <= 32 {
			check(fmt.Sprintf("192.0.2.143/%d", i))
		}
		check(fmt.Sprintf("2001:db8:aaaa:5555:ffff::1234/%d", i))
	}
	for _, s := range []string{
		"::ffff:192.0.2.143/95", "::ffff:c000:28f/96", "::ffff:192.0.2.143/120",
		"::ffff:192.0.2.143/128", "::/000", "192.0.2.1/00024", "::1/0128",
		"", "/", "0.0.0.0", "/0", "192.0.2.1/", "1.2.3.4/33", "::/129", "::/-1",
		"::/+1", "::/128 ", "::/0/0", "::/99999999999999999", "fe80::1%eth0/64",
		"1.02.3.4/32", "::/\x00", "\xff/3", "1.2.3.4/255.255.0.0",
	} {
		check(s)
	}

	// Networks that ParseCIDR would never construct.
	v4 := net.IP{192, 0, 2, 143}
	v6 := net.ParseIP("2001:db8::1")
	for _, n := range []*net.IPNet{
		nil, {}, {IP: net.IP{1}, Mask: net.IPMask{255}},
		{IP: v4}, {IP: v4, Mask: net.IPMask{255, 0, 255}},
		{IP: v4, Mask: net.IPMask{255, 0, 255, 0}},
		{IP: v4, Mask: net.CIDRMask(120, 128)},
		{IP: net.ParseIP("192.0.2.143"), Mask: net.CIDRMask(24, 32)},
		{IP: v6, Mask: net.CIDRMask(32, 32)},
		{IP: v6, Mask: net.IPMask{0xff, 0x7f, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}},
	} {
		recv := "none"
		if n != nil {
			recv = fmt.Sprintf("(some ⟨asBytes %s, asBytes %s⟩)", lit(string(n.IP)), lit(string(n.Mask)))
		}
		fmt.Fprintf(&src, "#guard (Std.netIPNetString %s).toOption == some %s\n", recv, lit(n.String()))
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net.ParseCIDR and IPNet.String: %v\n%s", err, out)
	}
}
