package fmtpureunsafe

import (
	"fmt"
	"unsafe"
)

// A read through an unsafe.Pointer can fault ("unexpected fault address"),
// a fatal error that fmt does not recover: such a String is not pure.

type C struct{ U uintptr }

func (c C) String() string {
	p := (*[1]byte)(unsafe.Pointer(c.U))
	return string(p[:])
}

func Show(c C) int {
	fmt.Println(c)
	return 1
}
