package p

import "net"

func Lit() string { return net.IP{1, 2, 3, 4}.String() }

func Conv(b []byte) string { return net.IP(b).String() }

func ToBytes(s string) []byte {
	ip := net.ParseIP(s)
	return ip
}

func Write(s string) string {
	ip := net.ParseIP(s)
	ip[0] = 9
	return ip.String()
}

func Sub(s string) string {
	ip := net.ParseIP(s)
	return net.IP(ip[:4]).String()
}

func Param(ip net.IP) bool { return ip == nil }

func Copied(s string) bool {
	ip := net.ParseIP(s)
	jp := ip
	jp = net.IP{}
	return jp == nil
}

func Ptr(p *net.IP) { *p = nil }

func Field(s string) {
	_, n, _ := net.ParseCIDR(s)
	n.IP = nil
}

func Mk() net.IPMask { return make(net.IPMask, 4) }

func Cpy(s string, b []byte) {
	ip := net.ParseIP(s)
	copy(ip, b)
}

func Lit2() *net.IPNet { return &net.IPNet{} }

func Ptr2(s string) *net.IP { ip := net.ParseIP(s); return &ip }
