package p

import "net"

// Canon gives the text of an address, or "" if s is not one.
func Canon(s string) string {
	ip := net.ParseIP(s)
	if ip == nil {
		return ""
	}
	return ip.String()
}

func Is4(s string) bool {
	ip := net.ParseIP(s)
	return ip != nil && ip.To4() != nil
}

func Last(s string) int {
	ip := net.ParseIP(s)
	if len(ip) == 0 {
		return -1
	}
	return int(ip[len(ip)-1])
}

func MaskText(a, b, c, d byte) string {
	return net.IPv4Mask(a, b, c, d).String()
}

func Network(s string) (string, string) {
	ip, n, err := net.ParseCIDR(s)
	if err != nil {
		return "", err.Error()
	}
	return ip.String() + " " + n.String(), n.Mask.String()
}

func Bad(s string) bool {
	_, n, err := net.ParseCIDR(s)
	return err != nil || n == nil
}
