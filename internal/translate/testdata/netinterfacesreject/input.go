package netinterfacesreject

import "net"

// Identity of the table: two calls give two tables, and the model has no nil slice.
func Nil() bool {
	ifs, _ := net.Interfaces()
	return ifs == nil
}

func SameAddr() bool {
	a, _ := net.Interfaces()
	b, _ := net.Interfaces()
	return &a[0] == &b[0]
}

// A write through the hardware address: another name for the table can see it in Go.
func Write() {
	ifs, _ := net.Interfaces()
	ifs[0].HardwareAddr[0] = 1
}

func Set() {
	ifs, _ := net.Interfaces()
	ifs[0].Name = "x"
}

func Alias() byte {
	ifs, _ := net.Interfaces()
	h := ifs[0].HardwareAddr
	ifs2 := ifs
	ifs2[0].HardwareAddr[0] = 9
	return h[0]
}

func SetThroughPointer(i *net.Interface) {
	i.Name = "x"
}
