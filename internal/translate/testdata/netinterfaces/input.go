package netinterfaces

import "net"

// The first interface that has a hardware address of 6 bytes or more.
func Hardware(name string) (string, []byte) {
	ifs, err := net.Interfaces()
	if err != nil {
		return "", nil
	}
	for _, i := range ifs {
		if len(i.HardwareAddr) >= 6 && (name == "" || name == i.Name) {
			return i.Name, i.HardwareAddr
		}
	}
	return "", nil
}

func Count() int {
	ifs, _ := net.Interfaces()
	n := 0
	for _, i := range ifs {
		if i.Index > 0 && i.MTU >= 0 {
			n++
		}
	}
	return n
}

func IsUp(i *net.Interface) bool {
	return i != nil && i.Flags&net.FlagUp != 0
}

//lean:requires i != nil
//lean:ensures result == i.Flags
func ReadFlags(i *net.Interface) net.Flags {
	return i.Flags
}

func DefaultInterface() net.Interface {
	return net.Interface{Name: "lo", MTU: 1500, Flags: net.FlagLoopback}
}
